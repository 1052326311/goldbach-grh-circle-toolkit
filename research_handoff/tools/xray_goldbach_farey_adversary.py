import math
import numpy as np

# X-RAY EXPERIMENT FOR WORLD B / WORLD C (SIGNED MINOR-ARC CANCELLATION OF BINARY GOLDBACH):
# Compare TRUE primes Lambda(n) vs the EXACT GOLDBACH PARITY ADVERSARY f_adv(n) = Lambda(n)*(1 + liouville(N - n))
# across dyadic Farey denominator shells q in [2^(k-1), 2^k] up to Q = floor(sqrt(N))!
#
# This literally reveals WHERE in Farey denominator space q in [1, sqrt(N)]:
#   1. True primes achieve their sqrt(N)*log(N) signed minor-arc cancellation;
#   2. The parity adversary hides its lethal -S(N)*N negative minor-arc conspiracy!

def compute_primes_and_liouville(N):
    # Smallest prime factor sieve up to N
    spf = np.arange(N + 1, dtype=np.int32)
    for i in range(2, int(N ** 0.5) + 1):
        if spf[i] == i:
            spf[i * i :: i] = i
    # Von Mangoldt (primes only, cleanly) and Liouville lambda(n) = (-1)^{Omega(n)}
    lam = np.zeros(N + 1, dtype=np.float64)
    liouv = np.ones(N + 1, dtype=np.int8)
    liouv[0] = 0
    for n in range(2, N + 1):
        p = spf[n]
        liouv[n] = -liouv[n // p]
        if p == n:
            lam[n] = math.log(n)
    return lam, liouv

def build_farey_shell_assignment(M_fft, Q):
    # Assign every FFT frequency k/M_fft (k=0..M_fft-1) to its UNIQUE Farey arc of order Q:
    # A rational a/q (1 <= q <= Q, gcd(a,q)=1) owns points closest in Farey mediant order.
    # Exact fast construction: enumerate all Farey fractions a/q (q <= Q), sort by a/q,
    # mediant between a1/q1 and a2/q2 is (a1+a2)/(q1+q2)!
    fracs = []
    for q in range(1, Q + 1):
        for a in range(q):
            if math.gcd(a, q) == 1:
                fracs.append((a / q, a, q))
    fracs.sort()
    # Add wrap-around 1/1 at end
    n_f = len(fracs)
    # Assign FFT grid index k to unique Farey fraction a/q
    q_of_k = np.zeros(M_fft, dtype=np.int32)
    for idx in range(n_f):
        _, a1, q1 = fracs[idx]
        if idx + 1 < n_f:
            _, a2, q2 = fracs[idx + 1]
        else:
            a2, q2 = 1, 1
        # Mediant between idx and idx+1
        med_right = (a1 + a2) / (q1 + q2)
        if idx == 0:
            _, a0, q0 = fracs[-1]
            # Wrap-around mediant between (q0-1)/q0 and 1/1 is (a0+1)/(q0+1) = (2q0)/(q0+1)? Wait: a0=Q-1, q0=Q -> med = Q/(Q+1)
            med_left = 1.0 - 1.0 / (Q + 1)
            # Arc for 0/1 is [0, 1/(Q+1)) union [1 - 1/(Q+1), 1)
            r_idx = int(math.floor(med_right * M_fft))
            l_idx = int(math.ceil(med_left * M_fft))
            q_of_k[: r_idx + 1] = q1
            q_of_k[l_idx:] = q1
        else:
            _, a0, q0 = fracs[idx - 1]
            med_left = (a0 + a1) / (q0 + q1)
            l_idx = int(math.floor(med_left * M_fft)) + 1
            r_idx = int(math.floor(med_right * M_fft))
            if r_idx >= l_idx:
                q_of_k[l_idx : r_idx + 1] = q1
    return q_of_k

N = 1 << 17  # 131072 (even!)
M_fft = 1 << 19  # 524288 (4x oversampled)
Q = int(math.isqrt(N))  # 362

print(f"=== X-RAY FAREY SHELL AUDIT: N = {N} (2^17), Q = sqrt(N) = {Q}, M_fft = {M_fft} ===")
lam, liouv = compute_primes_and_liouville(N)
q_of_k = build_farey_shell_assignment(M_fft, Q)

# Construct adversary f_adv(n) = lam(n) * (1 + liouv(N - n)) for 1 <= n < N
f_true = np.zeros(M_fft, dtype=np.float64)
f_true[1:N] = lam[1:N]

f_adv = np.zeros(M_fft, dtype=np.float64)
for n in range(1, N):
    if lam[n] > 0:
        f_adv[n] = lam[n] * (1.0 + liouv[N - n])

# Verify exact Goldbach convolutions in physical space!
R_true = float(np.sum(f_true[1:N] * f_true[N - 1 : 0 : -1]))
R_adv  = float(np.sum(f_adv[1:N] * f_adv[N - 1 : 0 : -1]))
# True singular series S(N) for N = 2^17: only prime factor is 2 -> S(N) = 2 * C_2 = 1.3203236!
C2 = 0.6601618158468696
S_N = 2.0 * C2
print(f"Exact R_true(N) = {R_true:11.1f}  (Hardy-Littlewood S(N)*N = {S_N * N:11.1f}, ratio = {R_true/(S_N*N):.4f})")
print(f"Exact R_adv(N)  = {R_adv:11.1f}  (IDENTICALLY ZERO!!)")

# FFTs: S[k] = sum f(n) e(-n k / M_fft)
# Then R(N) = (1/M_fft) sum_k S[k]^2 e(+N k / M_fft)  (exact!)
S_true = np.fft.fft(f_true)
S_adv  = np.fft.fft(f_adv)
ks = np.arange(M_fft)
phase = np.exp(2j * np.pi * (N * ks % M_fft) / M_fft)

int_true = np.real((S_true ** 2) * phase) / M_fft
int_adv  = np.real((S_adv ** 2) * phase) / M_fft
L2_true  = (np.abs(S_true) ** 2) / M_fft
L2_adv   = (np.abs(S_adv) ** 2) / M_fft

# Exact Ramanujan singular series contribution per q: mu(q)^2 * c_q(N) / phi(q)^2 * N
# For N = 2^17: gcd(q, N) = 1 if q odd, 2 if 2|q (for squarefree q)!
# c_q(N) = mu(q / gcd(q, N)) * phi(q) / phi(q / gcd(q, N))
# Wait: for squarefree q:
#   - q odd: c_q(2^17) = mu(q)  -> mu(q)^2 c_q(N) / phi(q)^2 = mu(q) / phi(q)^2
#   - q = 2*r (r odd squarefree): gcd = 2 -> c_q(2^17) = mu(r) * phi(2r)/phi(r) = mu(r) = -mu(q) -> mu(q)^2 c_q / phi^2 = +mu(r)/phi(r)^2!
# Wait: check q=1: +1; q=2: +1 -> sum = 2.0; q=3: -1/4, q=6: -1/4 -> sum = 2*(1 - 1/4) = 1.5! EXACT!!
def sing_term_pow2(q):
    # factor q
    t = q; mu = 1; phi = q
    p = 2
    while p * p <= t:
        if t % p == 0:
            t //= p
            if t % p == 0: return 0.0
            mu = -mu; phi = phi // p * (p - 1)
        p += 1
    if t > 1:
        mu = -mu; phi = phi // t * (t - 1)
    if q % 2 == 0:
        cq = -mu  # since gcd(q, 2^17) = 2, mu(q/2) = -mu(q), phi(q)/phi(q/2) = 1
    else:
        cq = mu
    return cq / (phi * phi)

shells = [(1, 2), (3, 4), (5, 8), (9, 16), (17, 32), (33, 64), (65, 128), (129, 256), (257, Q)]
print(f"\n{'Shell q':>10s} | {'SingTerm':>9s} | {'TRUE signed':>11s} {'TRUE L2':>10s} {'|sgn|/L2':>8s} | {'ADV signed':>11s} {'ADV L2':>10s} {'sgn/L2':>8s} | {'ADV - TRUE':>11s}")
print("-" * 108)
tot_s = tot_t = tot_a = tot_l2t = tot_l2a = 0.0
for lo, hi in shells:
    mask = (q_of_k >= lo) & (q_of_k <= hi)
    st = sum(sing_term_pow2(q) for q in range(lo, hi + 1)) * N
    vt = float(np.sum(int_true[mask]))
    va = float(np.sum(int_adv[mask]))
    lt = float(np.sum(L2_true[mask]))
    la = float(np.sum(L2_adv[mask]))
    tot_s += st; tot_t += vt; tot_a += va; tot_l2t += lt; tot_l2a += la
    print(f"[{lo:3d},{hi:3d}] | {st:9.0f} | {vt:11.0f} {lt:10.0f} {abs(vt)/lt:8.4f} | {va:11.0f} {la:10.0f} {va/la:8.4f} | {va - vt:11.0f}")
print("-" * 108)
print(f"{'TOTAL':>10s} | {tot_s:9.0f} | {tot_t:11.0f} {tot_l2t:10.0f} {abs(tot_t)/tot_l2t:8.4f} | {tot_a:11.0f} {tot_l2a:10.0f} {tot_a/tot_l2a:8.4f} | {tot_a - tot_t:11.0f}")

# ALSO check the EXACT Fourier correlation of T_N(alpha) = S_adv(alpha) - S_true(alpha) = sum Lambda(n) liouv(N-n) e(n alpha)!
# Note: S_adv^2 = S_true^2 + 2 S_true * T_N + T_N^2!
# WHICH of (2 S_true * T_N) vs (T_N^2) carries the -S(N)*N negative signal?!
T_N = S_adv - S_true
cross = np.real(2.0 * S_true * T_N * phase) / M_fft
quad  = np.real((T_N ** 2) * phase) / M_fft
print("\n=== DECOMPOSING THE ADVERSARY CONSPIRACY: S_adv^2 - S_true^2 = 2*S*T_N + T_N^2 ===")
print(f"{'Shell q':>10s} | {'2*S*T_N':>11s} | {'T_N^2':>11s} | {'Total diff':>11s} | {'L2(T_N)':>10s}")
print("-" * 66)
for lo, hi in shells:
    mask = (q_of_k >= lo) & (q_of_k <= hi)
    c_v = float(np.sum(cross[mask]))
    q_v = float(np.sum(quad[mask]))
    lt_v = float(np.sum(np.abs(T_N[mask]) ** 2) / M_fft)
    print(f"[{lo:3d},{hi:3d}] | {c_v:11.0f} | {q_v:11.0f} | {c_v+q_v:11.0f} | {lt_v:10.0f}")
print("-" * 66)
print(f"{'TOTAL':>10s} | {float(np.sum(cross)):11.0f} | {float(np.sum(quad)):11.0f} | {float(np.sum(cross+quad)):11.0f} | {float(np.sum(np.abs(T_N)**2)/M_fft):10.0f}")
