---
name: lean-ci-memory-precommit
description: >-
  Pre-commit memory-safety checklist for computation-heavy Lean 4 proofs that
  compile locally but OOM or stack-overflow in clean CI builds. Focuses on the
  major Lean 4 memory and stack pitfalls (MetaM whnf unfolding of huge powers,
  shifts, or defs; reduce; rfl double traversal; unbarriered async decide +kernel
  bursts; Linux 8 MiB main-thread stack traps; global maxHeartbeats / huge
  maxRecDepth; giant hex literals; dev .olean cache masking), paired with a
  focused static precheck script and a memory-walled full-file compile gate.
---

# 提交前 Lean 4 内存安全检查（常见内存/栈大坑）

**原则：静态扫描只拦截最致命的常见内存/栈大坑，最终以"无 dev `.olean` 缓存的整文件内存墙实编"为准。**

## 0. 快速流程

```text
1. python -B scripts/precheck.py FILE.lean                                   # 秒级静态扫描，不启动 Lean
2. python -B scripts/mem_gate.py FILE.lean --threads 16 --cap-gib 16         # 整文件、内存墙实编
3. python -B scripts/mem_gate.py FILE.lean --threads 1  --cap-gib 16         # 低并发/单线程回退时长验证（可选）
```

通过线（`mem_gate.py` 自动判定）：`rc=0`、`errs=0`、`PeakCommit <= 85% 上限`、`wall <= 90% 时限`。

依赖：`pip install psutil`；`mem_gate.py` / `lean_gate.py` 使用 Windows Job Object 内存墙，默认自动查找 `lean` 与项目根（`lean-toolchain` / `lakefile.*`），也可用环境变量 `LEAN_BIN`、`LEAN_ROOT` 覆盖。

## 1. 常见 Lean 4 内存与栈大坑

### 1) MetaM 展开大幂与大移位（最容易瞬间 OOM）

编译日志中的 `warning: exponent N exceeds the threshold 256, exponentiation operation was not evaluated` 是 Lean 的保护机制：Meta 层（`whnf`、`simp`、`norm_num`、`omega`、`decide`）拒绝对大指数求值，让项保持符号形式；内核（`decide +kernel`）走 GMP，不受此阈值影响。

- **绝不 `set_option exponentiation.threshold`**：放开后 Meta 会把 `2^N` 直接物化进 `m_whnf_cache`，瞬间 OOM。
- **闭常量 `1 <<< N` / `Nat.shiftLeft 1 N`（大 `N`）不要放进 `def` / `abbrev` 体**：移位不受 `exponentiation.threshold` 保护，Meta 展开该 `def` 时会直接算出来。改成带参数的 `def pow2 (k : Nat) := 1 <<< k`，仅由内核求值消费。
- **大幂 `b ^ N` 保持符号形式**：写泛化引理并在最后一步实例化；拆幂用显式一步 `rw [pow_succ]` / `rw [pow_add]`，不要用 `simp [pow_succ]` 或 `norm_num`；不要把含大幂的目标直接交给 `simp` / `norm_num` / `omega` / 普通 `decide`，重计算只走 `decide +kernel`（或先 `generalize hX : (2 ^ N) = X at *`）。

### 2) MetaM `whnf` 透明展开大 `def`（`m_whnf_cache` 暴涨）

- 对大型计算 `def`，直接喂给 `simp`、`congr`、`convert`、`dsimp`、`omega`、`nlinarith` 或 `show bigDef.field = _ from rfl`，会触发 `isDefEq` 透明展开并撑爆 `m_whnf_cache`。
- **避坑写法**：
  - 进入 tactic 前先 `generalize h : bigDef = x at *` 抽象成变量；
  - 优先用 `simp only [...]`、`rw`、显式 `congrArg`，避免裸 `simp` / `congr` / `convert`；
  - `unfold` 含大量 `let` 绑定的定义后，用 `extract_lets` 而不是 `dsimp`。

### 3) `reduce; rfl` 双遍历物化（`m_whnf_cache` 暴涨）

- Mathlib 的 `by reduce; rfl`（`skipProofs=false`）会做双遍历并缓存大量归约中间项。
- **避坑写法**：纯布尔/等式验证直接用 `by decide +kernel`；确需物化时改用 `by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce; try exact rfl`。

### 4) 大批量 `decide +kernel` 无同步栅栏（多线程异步突发 OOM）

- Lean 4 的 `theorem` 内核检查是**异步**的，耗时与内存会堆积到下一个 `inductive`/`structure`/`def` 同步点；多线程下大量重 `decide +kernel` 同时积压容易在 CI 容器里突发 OOM。
- **避坑写法**：每隔一批重 `decide +kernel` 定理，放一个浅层 `PLift` 同步栅栏（例如 `def barrier : PLift (P₁ ∧ ... ∧ Pₖ) := ⟨⟨h₁, ..., hₖ⟩⟩`，只引用已证定理），强制排空异步队列。

### 5) 主线程 8 MiB 栈溢出（`Elab.async false` 与重 `PLift`）

- Linux 主线程默认只有 8 MiB 栈（`--tstack` 只作用于 worker 线程）；`def`/`abbrev`（含 `PLift`）在主线程同步 elab。
- **避坑写法**：
  - 禁用 `set_option Elab.async false`（它会关掉 worker，把全部 elab 压回主线程）；
  - 重计算放进 `theorem ... := by decide +kernel` 的 worker，不要直接在 `def ... : PLift ...` 的定义体里跑 `decide +kernel` 或 `reduce`。

### 6) 失控 `whnf` 被全局选项掩盖（裸 `maxHeartbeats` / 超大 `maxRecDepth`）

- 文件级 `set_option maxHeartbeats N` 会放任整个文件的 `whnf` 退化；过大的 `maxRecDepth` 会把本该早停的递归展开变成栈溢出。
- **避坑写法**：`maxHeartbeats` 仅用 `set_option maxHeartbeats N in` 局部修饰单个声明；不要盲目调大 `maxRecDepth`。

### 7) 超大单 `Nat` 位宽与巨型字面量

- 单个 `Nat` 接近 `LEAN_NAT_MAX_SIZE`（`2^30 - 64` 位）或硬编码超大 `0x...` 十六进制字面量，会导致峰值内存和 `.olean` 体积暴涨。
- **避坑写法**：大位宽计算按块拆分；大表改由内核计算，不要硬编码巨型 hex 字面量。

### 8) 本地 `.olean` 缓存掩盖整文件峰值

- 分模块开发时，已编译的 `.olean` 缓存会让 elab 与 kernel 峰值错开；CI 单文件从头编译且容器禁 swap 时峰值会叠加。
- **避坑写法**：提交前跑无 dev `.olean` 缓存的整文件内存墙实编；若 CI 内存紧张或支持 OOM 后单线程重编，补测一次 `--threads 1`。

## 2. 症状速查

| 症状 | 优先排查 |
|---|---|
| 本机能过、CI 超时或 OOM | 是否依赖了本地 `.olean` 缓存；跑 `mem_gate.py` 并加测 `--threads 1` |
| 编译到某个 `theorem` 内存突然飙升 | 该定理里的 `simp`/`congr`/`dsimp`/`convert` 展开了大 `def`，或写了 `reduce; rfl` |
| 内存一路爬高不回落 | 大批 `decide +kernel` 缺少浅层 `PLift` 同步栅栏 |
| `Stack overflow detected` / exit 2 | `Elab.async false`、在 `PLift`/`def` 里跑重计算、或过大的 `maxRecDepth` |
| 大量 `exponent N exceeds the threshold` 警告 | 正常保护，保持符号形式；确认没有 `set_option exponentiation.threshold` |

## 3. 脚本清单

- `scripts/precheck.py`：静态扫描最致命的常见内存/栈大坑（`exponentiation.threshold`、闭常量大移位/大幂、`Elab.async false`、重 `PLift`、`reduce; rfl`、无栅栏的批量 `decide +kernel`、裸文件级 `maxHeartbeats`、超大 `maxRecDepth`、巨型 hex 字面量）。
- `scripts/mem_gate.py` + `scripts/lean_gate.py`：Windows Job Object 内存墙实编，输出 `wall / PeakPWS / PeakCommit / axioms`，按上限与时限返回退出码。

