# Agent tool workflows

Operational recipes for the offline toolkit. Every command below is copy-pasteable and
was run against this repository; the outputs shown are real, not illustrative.

## 1. From a module name to delivery fragments

Picking a local pure-Mathlib module and turning it into `goldbach-proofs` delivery
fragments is a two-step pipeline. The order is not negotiable: fragments must be
exported **dependencies first, target last**, because each fragment is typechecked
against the fragments that precede it.

### Step 1 — ask the catalog for the dependency order

```bash
python3 scripts/plan_fragments.py --module FejerSamplingKit
```

Real output:

```json
["FareySobolevKit", "FejerSamplingKit"]
```

Read the array as an **export plan**, not an unordered set:

- **Index order is the export order.** `FareySobolevKit` (index `0`) is a dependency of
  `FejerSamplingKit` (index `1`).
- **The requested target is always last.**
- **Shared ancestors appear exactly once**, at their earliest position — so you can pass
  the array through verbatim without deduplicating.
- `Mathlib` and `Mathlib.*` never appear: they are the external library, not local nodes.

The tool prints the plan to stdout as a single JSON array and sends diagnostics to
stderr only; any error exits non-zero. It does **not** write files.

### Step 2 — hand the plan to the fragment tool

Pass each element of the array as its own `--module` flag, **in array order**, and give
an explicit `--out` directory:

```bash
python3 scripts/to_delivery_fragment.py \
    --module FareySobolevKit \
    --module FejerSamplingKit \
    --out build/fragments
```

Real output:

```
[OK]   FareySobolevKit.lean (1460 lines)
[OK]   FejerSamplingKit.lean (386 lines)

Summary: 2/2 passed
```

Resulting layout — **one file per module, named `<CatalogId>.lean`, flat inside the
output directory** (no per-module subdirectories):

```
build/fragments/
├── FareySobolevKit.lean      # dependency, 1460 lines
└── FejerSamplingKit.lean     # target, 386 lines
```

### One-liner for scripting

Because the plan is JSON on stdout, the two steps compose directly:

```bash
python3 scripts/plan_fragments.py --module FejerSamplingKit \
  | python3 -c 'import json,sys; print(" ".join("--module "+m for m in json.load(sys.stdin)))' \
  | xargs python3 scripts/to_delivery_fragment.py --out build/fragments
```

Keep the array order if you script this yourself: reordering it (for example by sorting
alphabetically) will fail, because `FareySobolevKit` must be exported before
`FejerSamplingKit`.

## 2. Local acceptance checks

These are the same commands CI runs (see `.github/workflows/main-guard.yml`):

```bash
python3 scripts/check_tool_catalog.py        # catalog schema + offline consistency
python3 -m unittest discover -s tests -v     # toolkit unit tests (186 tests)
python3 .github/scripts/main_guard.py        # static security & Lean integrity guard
```

Run all three before opening a PR; the PR body should quote their output.

## 3. Related entry points

| Script | Purpose |
| --- | --- |
| `scripts/plan_fragments.py` | module name → dependency-first export order (JSON) |
| `scripts/to_delivery_fragment.py` | export fragments for one or more modules |
| `scripts/assemble_module.py` | assemble exported fragments into a single task file |
| `scripts/check_tool_catalog.py` | validate `docs/tool_catalog.json` |
| `scripts/tool_catalog.py` | offline catalog query helper |
