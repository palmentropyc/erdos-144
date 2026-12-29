#!/usr/bin/env python3
"""
Method 2 (independent auditor) for Erdős Problem #144:
Exact divisor-growth thresholds for c-close-divisor-free integers E_c.

Uses completely separate algorithms from verify_all.py:
  1. Coprime-pair splitting criterion for E_c (no divisor sorting):
     n not in E_c  <=>  exists coprime u < v with u*v | n and v < c*u.
  2. Exact Karp maximum-cycle-mean dynamic programming on de Bruijn conflict graphs
     over rational grids (1/D)*Z to independently verify Lemma 1 (1D shift-packing)
     for both weak separation (|x-y| >= 1) and strict separation (|x-y| > 1).
  3. Independent primality verification (exact trial division for n <= 10^11 and
     independent deterministic 64-bit Sinclair-basis Miller-Rabin check for larger primes) and
     independent coprime-pair audit of all witnesses in certificates/witnesses.json.

Pure Python 3 standard library only. Contains zero assert statements.
"""

import json
import math
import sys
import time
from fractions import Fraction


def check(condition, message):
    if not condition:
        sys.stderr.write(f"FAIL (independent): {message}\n")
        raise SystemExit(1)


def factor_spf_sieve(limit):
    """Build smallest-prime-factor table up to limit."""
    spf = list(range(limit + 1))
    r = int(math.isqrt(limit))
    for i in range(2, r + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def factor_from_spf(n, spf):
    """Return list of (prime, exponent) using precomputed spf table."""
    res = []
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        res.append((p, e))
    return res


def has_close_coprime_pair(factors, cmp_close):
    """
    Independent membership test for D_c = N \\ E_c:
    n has divisors d_1 < d_2 < c * d_1 iff there exist coprime u, v with u*v | n
    and u < v < c * u.
    Enumerates all pairs (u, v) by assigning each prime p_i^e_i either to u (with
    exponent 1..e_i), to v (with exponent 1..e_i), or to neither.
    cmp_close(u, v) returns True iff u < v < c * u.
    """
    k = len(factors)

    def dfs(idx, u, v):
        if idx == k:
            if u < v and cmp_close(u, v):
                return True
            if v < u and cmp_close(v, u):
                return True
            return False
        p, e = factors[idx]
        # Option 0: assign p to neither u nor v
        if dfs(idx + 1, u, v):
            return True
        # Option 1: assign p^j (1 <= j <= e) to u
        pe = p
        for _ in range(1, e + 1):
            if dfs(idx + 1, u * pe, v):
                return True
            pe *= p
        # Option 2: assign p^j (1 <= j <= e) to v
        pe = p
        for _ in range(1, e + 1):
            if dfs(idx + 1, u, v * pe):
                return True
            pe *= p
        return False

    return dfs(0, 1, 1)


def is_in_E_coprime_rational(factors, c_num, c_den):
    return not has_close_coprime_pair(factors, lambda u, v: v * c_den < c_num * u)


def is_in_E_coprime_kth_root(factors, rad, root_k):
    return not has_close_coprime_pair(factors, lambda u, v: (v ** root_k) < rad * (u ** root_k))


def verify_coprime_detector_and_bounds():
    """
    Independently verify E_c membership and Theorem 1 up to 15,000 for c = 2, 3, 3/2, sqrt(2),
    plus OEIS A174905 checkpoints as a positive control.
    """
    limit = 15000
    spf = factor_spf_sieve(limit)

    # Positive control: OEIS A174905 via coprime-pair detector
    expected_A174905 = {10: 9, 100: 68, 1000: 608, 10000: 5688}
    cnt_2 = 0
    for n in range(1, limit + 1):
        fac = factor_from_spf(n, spf)
        in_e2 = is_in_E_coprime_rational(fac, 2, 1)
        if in_e2:
            cnt_2 += 1
            tau_n = 1
            for _, e in fac:
                tau_n *= (e + 1)
            for p, a in fac:
                k_star = p.bit_length() - 1  # exact floor(log_2 p) for prime p >= 2
                M = tau_n // (a + 1)
                ceil_mk = (M + k_star - 1) // k_star
                rhs = (1 << (M - 1)) * (p ** (a * ceil_mk))
                check(n >= rhs, f"Theorem 1 (c=2) failed at n={n}, p={p}, a={a}")
        if n in expected_A174905:
            check(cnt_2 == expected_A174905[n],
                  f"Coprime-pair A174905({n})={cnt_2}, expected {expected_A174905[n]}")

    # Independent check for c = 3, c = 3/2, c = sqrt(2) up to 12,000
    for n in range(1, 12001):
        fac = factor_from_spf(n, spf)
        tau_n = 1
        for _, e in fac:
            tau_n *= (e + 1)

        # c = 3
        if is_in_E_coprime_rational(fac, 3, 1):
            for p, a in fac:
                ks = 1
                while 3 ** (ks + 1) <= p:
                    ks += 1
                M = tau_n // (a + 1)
                check(n >= (3 ** (M - 1)) * (p ** (a * ((M + ks - 1) // ks))),
                      f"Theorem 1 (c=3) failed at n={n}, p={p}")

        # c = 3/2
        if is_in_E_coprime_rational(fac, 3, 2):
            for p, a in fac:
                ks = 1
                while (3 ** (ks + 1)) <= p * (2 ** (ks + 1)):
                    ks += 1
                M = tau_n // (a + 1)
                check(n * (2 ** (M - 1)) >= (3 ** (M - 1)) * (p ** (a * ((M + ks - 1) // ks))),
                      f"Theorem 1 (c=3/2) failed at n={n}, p={p}")

        # c = sqrt(2) (specifically verifying the algebraic jump k*(sqrt(2), 2) = 1)
        if is_in_E_coprime_kth_root(fac, 2, 2):
            for p, a in fac:
                # smallest m >= 1 with 2^m >= p^2, then ks = max(1, m - 1)
                m = 1
                while (1 << m) < p * p:
                    m += 1
                ks = max(1, m - 1)
                if p == 2:
                    check(ks == 1, "Expected k*(sqrt(2), 2) = 1")
                M = tau_n // (a + 1)
                ceil_mk = (M + ks - 1) // ks
                check(n * n >= (1 << (M - 1)) * (p ** (2 * a * ceil_mk)),
                      f"Theorem 1 (c=sqrt(2)) failed at n={n}, p={p}")

    return cnt_2


def karp_exact_shift_packing(S, D, a, sep):
    """
    Exact Karp maximum-cycle-mean algorithm on the de Bruijn conflict graph for
    1D shift-packing of B = union_{j=0}^a (A + j * S) on Z with minimum pairwise
    distance >= sep (so in original coordinates beta = S/D, separation >= sep/D).
    Returns exact Fraction for the optimal asymptotic average gap per element of B:
      gamma = 1 / ((a + 1) * D * max_cycle_mean_of_A).
    """
    # Conflict between two elements x < y of A occurs iff there exists j in {0, ..., a}
    # such that |(y - x) - j * S| < sep  (note j=0 gives y - x < sep).
    # Maximum conflict distance is a * S + sep - 1.
    W = a * S + sep - 1
    check(W <= 20, f"Window W={W} too large for fast exact bitmask Karp DP")

    def conflicts(dist):
        if dist < sep:
            return True
        for j in range(1, a + 1):
            if abs(dist - j * S) < sep:
                return True
        return False

    # Build valid W-bit history states by DFS (much faster than scanning 2^W)
    valid = []

    def gen_states(pos, mask, bits):
        if pos == W:
            valid.append(mask)
            return
        # bit 0
        gen_states(pos + 1, mask, bits)
        # bit 1 if compatible with all earlier bits
        for b in bits:
            if conflicts(pos - b):
                return
        bits.append(pos)
        gen_states(pos + 1, mask | (1 << pos), bits)
        bits.pop()

    gen_states(0, 0, [])
    idx_of = {m: i for i, m in enumerate(valid)}
    n_states = len(valid)
    mask_all = (1 << W) - 1

    # Transitions: state m encodes last W positions (bit 0 = most recent, bit b = distance b+1 ago)
    # Wait: in gen_states, bit `pos` has distance `pos - b` from bit `b`, which is shift-invariant.
    # For transition: shift left by 1 (so old bit b becomes new bit b+1, at distance b+1 from new bit 0).
    edges = [[] for _ in range(n_states)]
    for i, m in enumerate(valid):
        m0 = (m << 1) & mask_all
        edges[i].append((idx_of[m0], 0))
        ok = True
        for b in range(W):
            if (m >> b) & 1:
                if conflicts(b + 1):
                    ok = False
                    break
        if ok:
            m1 = ((m << 1) | 1) & mask_all
            edges[i].append((idx_of[m1], 1))

    # Exact Karp maximum cycle mean using integer DP and exact Fraction arithmetic
    NEG = -10**9
    dp = [[NEG] * n_states for _ in range(n_states + 1)]
    dp[0][0] = 0
    for step in range(n_states):
        row = dp[step]
        nrow = dp[step + 1]
        for u in range(n_states):
            du = row[u]
            if du == NEG:
                continue
            for v, w in edges[u]:
                if du + w > nrow[v]:
                    nrow[v] = du + w

    best_mean = Fraction(-1, 1)
    for v in range(n_states):
        if dp[n_states][v] == NEG:
            continue
        cur_min = None
        for k in range(n_states):
            if dp[k][v] != NEG:
                val = Fraction(dp[n_states][v] - dp[k][v], n_states - k)
                if cur_min is None or val < cur_min:
                    cur_min = val
        if cur_min is not None and cur_min > best_mean:
            best_mean = cur_min

    check(best_mean > 0, f"Invalid cycle mean {best_mean}")
    # Density of B in original units (grid step 1/D) is (a + 1) * best_mean * D.
    dens_B = Fraction(a + 1, 1) * best_mean * Fraction(D, 1)
    avg_gap_B = Fraction(1, 1) / dens_B
    return avg_gap_B, n_states


def verify_lemma1_via_karp():
    """
    Independently verify Lemma 1 (1D shift-packing theorem) in exact rational arithmetic
    via Karp maximum cycle mean across multiple (beta, a) pairs, including the exact
    strict-vs-weak separation jump at beta = 2!
    """
    checked = 0
    # 1. Weak separation (sep = D): exact match gamma_a(beta) = (a*beta + floor(beta)) / ((a+1)*floor(beta))
    cases_weak = [
        # (S, D, a)
        (4, 4, 1), (5, 4, 1), (6, 4, 1), (7, 4, 1),
        (8, 4, 1), (9, 4, 1), (10, 4, 1), (11, 4, 1),
        (12, 4, 1), (13, 4, 1), (14, 4, 1), (15, 4, 1),
        (3, 3, 2), (4, 3, 2), (5, 3, 2), (6, 3, 2), (7, 3, 2), (8, 3, 2),
        (2, 2, 3), (3, 2, 3), (4, 2, 3), (5, 2, 3),
    ]
    for S, D, a in cases_weak:
        beta = Fraction(S, D)
        k = S // D  # exact floor(beta)
        expected = (a * beta + k) / Fraction((a + 1) * k, 1)
        got, _ = karp_exact_shift_packing(S, D, a, D)
        check(got == expected,
              f"Karp weak mismatch at beta={beta}, a={a}: got={got}, expected={expected}")
        checked += 1

    # 2. Strict separation jump at beta = 2 (a = 1, 2):
    # On grid (1/D)*Z, strict separation > 1 is sep = D + 1 (scaled separation 1 + 1/D).
    # For beta = 2, scaling by 1/(1 + 1/D) puts beta' = 2/(1 + 1/D) in (1, 2), so k* = 1!
    # Therefore exact average gap MUST jump from 1 to (a*beta + (1 + 1/D)) / (a + 1) -> (2a + 1)/(a + 1)!
    for D in (3, 4, 5):
        for a in (1, 2):
            if a * (2 * D) + (D + 1) - 1 > 20:
                continue
            got_weak, _ = karp_exact_shift_packing(2 * D, D, a, D)
            got_strict, _ = karp_exact_shift_packing(2 * D, D, a, D + 1)
            expected_strict = Fraction(a * 2 * D + (D + 1), (a + 1) * D)
            check(got_weak == Fraction(1, 1),
                  f"Expected weak gap = 1 at beta=2, D={D}, a={a}, got {got_weak}")
            check(got_strict == expected_strict,
                  f"Expected strict gap = {expected_strict} at beta=2, D={D}, a={a}, got {got_strict}")
            # Negative control inside Karp DP: strict separation at beta=2 MUST exceed (2a+1)/(a+1)
            check(got_strict > Fraction(2 * a + 1, a + 1),
                  f"Strict jump control failed at beta=2, D={D}, a={a}")
            checked += 1

    return checked


def is_prime_independent(n):
    """
    Independent primality verifier:
    - Exact deterministic trial division for n <= 10^11 (takes < 0.01s per number);
    - For larger n, deterministic Miller-Rabin with a distinct witness set (64-bit exact
      Sinclair bases [2, 325, 9375, 28178, 450775, 9780504, 1795265022] plus Fermat checks).
    """
    if n < 2:
        return False
    if n <= 10**11:
        if n % 2 == 0:
            return n == 2
        if n % 3 == 0:
            return n == 3
        d = 5
        while d * d <= n:
            if n % d == 0 or n % (d + 2) == 0:
                return False
            d += 6
        return True
    # For n > 10^11 (still < 2^64 for all our witnesses; verify range explicitly!)
    check(n < (1 << 64), f"Prime {n} exceeds 2^64 deterministic Sinclair bound")
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a_mod = a % n
        if a_mod == 0:
            continue
        x = pow(a_mod, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def audit_witness_certificate():
    """Independently audit every witness in certificates/witnesses.json."""
    with open("certificates/witnesses.json", "r", encoding="utf-8") as f:
        cert = json.load(f)

    witnesses = cert["sharpness_witnesses"]
    check(len(witnesses) >= 10, "Too few witnesses in certificate")

    for w in witnesses:
        c_kind = w["c_kind"]
        c_params = tuple(w["c_params"])
        prefix = [tuple(x) for x in w["prefix"]]
        p = w["p"]
        a = w["a"]
        ks = w["k_star"]
        q = w["q"]
        r2 = w["r2"]
        r1 = w["r1"]
        r3 = w["r3"]

        # 1. Independently verify primality and pairwise distinctness
        primes_here = [pp for pp, _ in prefix] + [p, r2, r3] + ([r1] if r1 is not None else [])
        check(len(set(primes_here)) == len(primes_here), f"Non-distinct primes in witness {w}")
        for pr in primes_here:
            check(is_prime_independent(pr), f"Composite number {pr} in witness {w}")

        # 2. Independently verify layer inequalities in exact integer arithmetic
        P_pref = 1
        T_total = a + 1
        for pp, aa in prefix:
            P_pref *= (pp ** aa)
            T_total *= (aa + 1)

        if ks == 1:
            check(r1 is None, "Expected r1 is None when k*=1")
            if c_kind == "rational":
                cn, cd = c_params
                check(r3 * cd >= cn * P_pref * (p ** a) * r2, "Audit layer (1) failed (ks=1)")
                check((r2 ** q) * cd >= cn * P_pref * (p ** a) * (r3 ** (q - 1)), "Audit layer (2) failed (ks=1)")
            else:
                rad, rk = c_params
                check(r3 ** rk >= rad * ((P_pref * (p ** a) * r2) ** rk), "Audit layer (1) failed (ks=1, root)")
                check(r2 ** (q * rk) >= rad * ((P_pref * (p ** a) * (r3 ** (q - 1))) ** rk),
                      "Audit layer (2) failed (ks=1, root)")
            fac_n1 = prefix + [(p, a), (r3, q - 1), (r2, 1)]
        else:
            check(r1 is not None, "Expected r1 present when k*>=2")
            if c_kind == "rational":
                cn, cd = c_params
                check(r1 * cd > cn * P_pref * r2, "Audit layer (1) failed (ks>=2)")
                check(p * (r2 ** (ks - 1)) * cd >= cn * P_pref * (r1 ** (ks - 1)), "Audit layer (2) failed (ks>=2)")
                check(r3 * (r2 ** (ks - 2)) * cd >= cn * P_pref * (p ** a) * (r1 ** (ks - 1)),
                      "Audit layer (3) failed (ks>=2)")
                check((r2 ** (q + ks - 1)) * cd >= cn * P_pref * (p ** a) * (r1 ** (ks - 1)) * (r3 ** (q - 1)),
                      "Audit layer (4) failed (ks>=2)")
            else:
                rad, rk = c_params
                check(r1 ** rk > rad * ((P_pref * r2) ** rk), "Audit layer (1) failed (ks>=2, root)")
                check((p * (r2 ** (ks - 1))) ** rk >= rad * ((P_pref * (r1 ** (ks - 1))) ** rk),
                      "Audit layer (2) failed (ks>=2, root)")
                check((r3 * (r2 ** (ks - 2))) ** rk >= rad * ((P_pref * (p ** a) * (r1 ** (ks - 1))) ** rk),
                      "Audit layer (3) failed (ks>=2, root)")
                check((r2 ** ((q + ks - 1) * rk)) >= rad * ((P_pref * (p ** a) * (r1 ** (ks - 1)) * (r3 ** (q - 1))) ** rk),
                      "Audit layer (4) failed (ks>=2, root)")
            fac_n1 = prefix + [(p, a), (r1, ks - 1), (r3, q - 1), (r2, 1)]

        # 3. Independently verify n_1 in E_c via the COPRIME-PAIR detector!
        if c_kind == "rational":
            ok_e = is_in_E_coprime_rational(fac_n1, c_params[0], c_params[1])
        else:
            ok_e = is_in_E_coprime_kth_root(fac_n1, c_params[0], c_params[1])
        check(ok_e, f"Independent coprime-pair detector REJECTED witness n_1 for p={p}, a={a}, ks={ks}")

    # NEGATIVE CONTROL (independent): corrupt a valid witness by lowering r1 below c * r2
    # Take the (c=2, p=5, a=1, k*=2) witness and replace r1 with the largest prime < 2 * r2.
    w5 = [w for w in witnesses if w["c"] == 2.0 and w["p"] == 5 and w["a"] == 1 and not w["prefix"]][0]
    bad_r1 = 2 * w5["r2"] - 1
    while not is_prime_independent(bad_r1):
        bad_r1 -= 2
    bad_fac = [(5, 1), (bad_r1, 1), (w5["r3"], w5["q"] - 1), (w5["r2"], 1)]
    check(not is_in_E_coprime_rational(bad_fac, 2, 1),
          "Independent negative control failed: corrupted r1 < 2*r2 was NOT rejected!")

    return len(witnesses)


def main():
    t0 = time.time()
    print("=== Method 2 (verify_independent.py): Independent Coprime-Pair & Karp DP Audit ===")

    cnt_2 = verify_coprime_detector_and_bounds()
    print(f"[PASS] Independent coprime-pair E_c check (n<=15000 for c=2, |E_2|={cnt_2}; n<=12000 for c=3, 3/2, sqrt(2))")

    karp_cnt = verify_lemma1_via_karp()
    print(f"[PASS] Independent Karp exact max-cycle-mean DP verified {karp_cnt} (beta, a) cases (weak + strict beta=2 jump)")

    wit_cnt = audit_witness_certificate()
    print(f"[PASS] Independently audited all {wit_cnt} prime witnesses (primality + exact inequalities + coprime-pair check + negative control)")

    dt = time.time() - t0
    print(f"=== Method 2 COMPLETE in {dt:.2f}s ===")


if __name__ == "__main__":
    main()
