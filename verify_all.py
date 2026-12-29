#!/usr/bin/env python3
"""
Method 1 (direct arithmetic & constructive verifier) for Erdős Problem #144:
Exact divisor-growth thresholds for c-close-divisor-free integers E_c.

Pure Python 3 standard library only. Contains zero assert statements.
All exact inequalities are checked in exact integer arithmetic.
"""

import json
import math
import os
import sys
import time
from fractions import Fraction


def check(condition, message):
    if not condition:
        sys.stderr.write(f"FAIL: {message}\n")
        raise SystemExit(1)


def prime_factorization(n):
    """Return list of (prime, exponent) pairs for n >= 1."""
    factors = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            factors.append((d, e))
        d = 3 if d == 2 else d + 2
    if n > 1:
        factors.append((n, 1))
    return factors


def all_divisors_from_factors(factors):
    """Return sorted list of all positive divisors of n from its factorization."""
    divs = [1]
    for p, e in factors:
        cur = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                cur.append(d * pe)
            pe *= p
        divs = cur
    divs.sort()
    return divs


def is_in_E_rational(divs, c_num, c_den):
    """Check d_{i+1} / d_i >= c_num / c_den for sorted divisors in exact integers."""
    for i in range(len(divs) - 1):
        if divs[i + 1] * c_den < c_num * divs[i]:
            return False
    return True


def is_in_E_kth_root(divs, rad, root_k):
    """Check (d_{i+1} / d_i)^root_k >= rad (i.e., c = rad^(1/root_k)) in exact integers."""
    for i in range(len(divs) - 1):
        if divs[i + 1] ** root_k < rad * (divs[i] ** root_k):
            return False
    return True


def k_star_rational(c_num, c_den, p):
    """Compute k*(c, p) = max(1, ceil(log_c p) - 1) exactly for rational c = c_num/c_den > 1 and prime p >= c."""
    # Check p == c first
    if p * c_den == c_num:
        return 1
    # Since p is prime and c is rational > 1, p = c^k with k >= 2 is impossible:
    # if p * c_den^k = c_num^k with gcd(c_num, c_den) = 1, then c_den = 1 and p = c_num^k, impossible for prime p.
    # Thus log_c(p) is never an integer >= 2; k* = floor(log_c(p)) = largest k >= 1 with c^k <= p.
    k = 1
    while (c_num ** (k + 1)) <= p * (c_den ** (k + 1)):
        k += 1
    return k


def k_star_kth_root(rad, root_k, p):
    """Compute k*(c, p) = max(1, ceil(log_c p) - 1) exactly for c = rad^(1/root_k) > 1 and prime p >= c."""
    # c^m <= p  <=>  rad^m <= p^root_k.
    # c^m < p   <=>  rad^m <  p^root_k.
    # ceil(log_c p) is the smallest integer m >= 1 with rad^m >= p^root_k.
    target = p ** root_k
    if rad == target:
        return 1
    m = 1
    pow_rad = rad
    while pow_rad < target:
        m += 1
        pow_rad *= rad
    return max(1, m - 1)


def is_prime_mr(n):
    """Deterministic Miller-Rabin for n < 3.3e24 (first 12 prime bases) plus trial division."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime_strict(x_int):
    """Return smallest prime strictly greater than integer x_int."""
    cand = max(2, x_int + 1)
    if cand == 2:
        return 2
    if cand % 2 == 0:
        cand += 1
    while not is_prime_mr(cand):
        cand += 2
    return cand


def verify_integer_c_exhaustive(c, limit):
    """
    Exhaustively check Theorem 1 and Theorem 2 for integer c >= 2 and all 1 <= n <= limit.
    Returns count of E_c elements and list of exact equality cases.
    """
    count_E = 0
    checked_pairs = 0
    eq_cases_by_prime = {}
    is_c_prime = is_prime_mr(c)

    for n in range(1, limit + 1):
        fac = prime_factorization(n)
        divs = all_divisors_from_factors(fac)
        if not is_in_E_rational(divs, c, 1):
            continue
        count_E += 1
        tau_n = len(divs)
        for p, a in fac:
            check(p >= c, f"n={n} in E_{c} has prime factor p={p} < c")
            k_star = k_star_rational(c, 1, p)
            M = tau_n // (a + 1)
            ceil_M_k = (M + k_star - 1) // k_star
            rhs = (c ** (M - 1)) * (p ** (a * ceil_M_k))
            check(n >= rhs, f"Theorem 1 violated for c={c}, n={n}, p={p}, a={a}: {n} < {rhs}")
            checked_pairs += 1
            if n == rhs:
                eq_cases_by_prime.setdefault((p, a), []).append((n, M, k_star))
                # Verify Theorem 2 characterization on this equality case
                if is_c_prime and p > c:
                    # Must be n = c^(M-1) * p^a with 1 <= M <= k_star
                    check(1 <= M <= k_star and n == (c ** (M - 1)) * (p ** a),
                          f"Theorem 2 unexpected equality for prime c={c}, p={p}, a={a}: n={n}")
                else:
                    # Must be n = p^a (M = 1)
                    check(M == 1 and n == p ** a,
                          f"Theorem 2 unexpected equality for c={c}, p={p}, a={a}: n={n}")

    # Also verify that EVERY predicted equality case <= limit actually appeared!
    for p in range(c, limit + 1):
        if not is_prime_mr(p):
            continue
        k_star = k_star_rational(c, 1, p)
        max_j = (k_star - 1) if (is_c_prime and p > c) else 0
        a = 1
        while (p ** a) <= limit:
            for j in range(max_j + 1):
                cand = (c ** j) * (p ** a)
                if cand <= limit:
                    recorded = [row[0] for row in eq_cases_by_prime.get((p, a), [])]
                    check(cand in recorded,
                          f"Theorem 2 predicted equality n={cand} (c={c}, p={p}, a={a}) missing")
            a += 1

    return count_E, checked_pairs


def verify_irrational_root_c(rad, root_k, target_p, limit):
    """
    Exhaustively check Theorem 1 for c = rad^(1/root_k) (e.g. sqrt(2), sqrt(3), 2^(1/3))
    across all 1 <= n <= limit, specifically checking the algebraic jump at target_p = rad.
    """
    count_E = 0
    checked_target = 0
    k_star_target = k_star_kth_root(rad, root_k, target_p)
    check(k_star_target == root_k - 1,
          f"Expected k*({rad}^(1/{root_k}), {target_p}) = {root_k - 1}, got {k_star_target}")

    for n in range(1, limit + 1):
        fac = prime_factorization(n)
        divs = all_divisors_from_factors(fac)
        if not is_in_E_kth_root(divs, rad, root_k):
            continue
        count_E += 1
        tau_n = len(divs)
        for p, a in fac:
            check(p ** root_k >= rad, f"n={n} in E_c has p={p} < c")
            ks = k_star_kth_root(rad, root_k, p)
            M = tau_n // (a + 1)
            ceil_M_k = (M + ks - 1) // ks
            # n >= c^(M-1) * p^(a * ceil(M/ks))  <=>  n^root_k >= rad^(M-1) * p^(root_k * a * ceil(M/ks))
            lhs = n ** root_k
            rhs = (rad ** (M - 1)) * (p ** (root_k * a * ceil_M_k))
            check(lhs >= rhs,
                  f"Theorem 1 violated for c={rad}^(1/{root_k}), n={n}, p={p}, a={a}: {lhs} < {rhs}")
            if p == target_p:
                checked_target += 1
                # Also verify strict inequality whenever M >= 2 (since rad^(1/root_k) is irrational!)
                if M >= 2:
                    check(lhs > rhs, f"Expected strict inequality for irrational c at n={n}, M={M}")
    return count_E, checked_target


def verify_rational_c_and_block_locking():
    """
    1. Exhaustive check for c = 3/2 up to 25,000, including exact equality witness n = 6.
    2. Exhaustive check of Lemma 2 (Block-Locking Equivalence):
       p^a * m in E_c <=> m in E_{c * p^a} for p <= c^2.
    3. Exhaustive check of Theorem 4 (Iterated Block-Locking Tower) for multi-prime prefixes.
    """
    # 1. Rational c = 3/2
    c_num, c_den = 3, 2
    eq6_seen = False
    for n in range(1, 25001):
        fac = prime_factorization(n)
        divs = all_divisors_from_factors(fac)
        if not is_in_E_rational(divs, c_num, c_den):
            continue
        tau_n = len(divs)
        for p, a in fac:
            ks = k_star_rational(c_num, c_den, p)
            M = tau_n // (a + 1)
            ceil_M_k = (M + ks - 1) // ks
            lhs = n * (c_den ** (M - 1))
            rhs = (c_num ** (M - 1)) * (p ** (a * ceil_M_k))
            check(lhs >= rhs, f"Theorem 1 violated for c=3/2, n={n}, p={p}, a={a}")
            if n == 6 and p == 2 and a == 1:
                check(lhs == rhs, "Expected exact equality at c=3/2, n=6, p=2, a=1")
                eq6_seen = True
    check(eq6_seen, "Exact equality witness n=6 for c=3/2 was not encountered")

    # 2. Lemma 2 (Block-Locking Equivalence)
    # 2a. c = 2, p in {2, 3}, a in {1, 2}
    for p in (2, 3):
        for a in (1, 2):
            c_new = 2 * (p ** a)
            for m in range(1, 12001):
                if m % p == 0:
                    continue
                divs_m = all_divisors_from_factors(prime_factorization(m))
                in_new = is_in_E_rational(divs_m, c_new, 1)
                divs_n = all_divisors_from_factors(prime_factorization((p ** a) * m))
                in_old = is_in_E_rational(divs_n, 2, 1)
                check(in_old == in_new,
                      f"Lemma 2 failed for c=2, p={p}, a={a}, m={m}: {in_old} vs {in_new}")

    # 2b. Irrational boundary p = c^2: c = sqrt(2), p = 2, a in {1, 2}
    # c * 2^a = sqrt(2) * 2^a = sqrt(2 * 4^a)
    for a in (1, 2):
        rad_new = 2 * (4 ** a)
        for m in range(1, 8001, 2):
            divs_m = all_divisors_from_factors(prime_factorization(m))
            in_new = is_in_E_kth_root(divs_m, rad_new, 2)
            divs_n = all_divisors_from_factors(prime_factorization((2 ** a) * m))
            in_old = is_in_E_kth_root(divs_n, 2, 2)
            check(in_old == in_new,
                  f"Lemma 2 (p=c^2) failed for c=sqrt(2), p=2, a={a}, m={m}")

    # 3. Theorem 4 (Iterated Block-Locking Tower) for c = 2
    towers = [
        [(2, 1), (5, 1)],           # D = 10, c1 = 4, k2* = 1
        [(3, 1), (7, 1)],           # D = 21, c1 = 6, k2* = 1
        [(3, 1), (31, 1)],          # D = 93, c1 = 6, k2* = 1
        [(3, 1), (37, 1)],          # D = 111, c1 = 6, k2* = 2 (cliff!)
        [(3, 1), (7, 1), (43, 1)],  # D = 903, c2 = 42, k3* = 1
        [(2, 1), (5, 1), (23, 1)],  # D = 230, c2 = 20, k3* = 1
    ]
    tower_hits = {}
    for seq in towers:
        c_prev = 2
        D = 1
        T = 1
        for p, a in seq[:-1]:
            check(c_prev <= p <= c_prev * c_prev, f"Prefix prime {p} out of locking range for {c_prev}")
            c_prev *= (p ** a)
            D *= (p ** a)
            T *= (a + 1)
        ps, as_ = seq[-1]
        check(ps >= c_prev, f"Final prime {ps} < {c_prev}")
        D *= (ps ** as_)
        T *= (as_ + 1)
        ks = k_star_rational(c_prev, 1, ps)
        hits = 0
        # Check all multiples n = D * m' <= 60000 with gcd(m', prod p_j) = 1
        primes_used = [p for p, _ in seq]
        for m_prime in range(1, 60000 // D + 1):
            if any(m_prime % p == 0 for p in primes_used):
                continue
            n = D * m_prime
            divs = all_divisors_from_factors(prime_factorization(n))
            if not is_in_E_rational(divs, 2, 1):
                continue
            hits += 1
            M_prime = len(divs) // T
            ceil_val = (M_prime + ks - 1) // ks
            # n >= (1/2) * c_prev^M_prime * ps^(as_ * ceil(M_prime / ks))
            rhs_twice = (c_prev ** M_prime) * (ps ** (as_ * ceil_val))
            check(2 * n >= rhs_twice,
                  f"Theorem 4 violated for D={D}, n={n}: 2n={2*n} < {rhs_twice}")
        check(hits > 0, f"No E_2 multiples found for tower D={D}")
        tower_hits[D] = hits
    return tower_hits


def verify_divisor_structure_exact(c_kind, c_params, prime_exps):
    """
    Exact check that n = prod p_j^{e_j} belongs to E_c by checking the layered
    separation criterion directly AND (when tau(n) <= 4000) by checking all sorted divisors!
    """
    # Compute tau(n)
    tau = 1
    for _, e in prime_exps:
        tau *= (e + 1)
    check(tau <= 20000, f"tau too large for direct full-divisor check: {tau}")
    divs = all_divisors_from_factors(prime_exps)
    if c_kind == "rational":
        c_num, c_den = c_params
        return is_in_E_rational(divs, c_num, c_den)
    elif c_kind == "kth_root":
        rad, root_k = c_params
        return is_in_E_kth_root(divs, rad, root_k)
    else:
        raise SystemExit(f"Unknown c_kind: {c_kind}")


def build_sharpness_witness(c_float, c_kind, c_params, p, a, ks, q, target_tol, prefix_primes=()):
    """
    Construct concrete primes r_2, (r_1 if ks>=2), r_3 realizing Theorem 3 / Theorem 4:
        n_N = (prod prefix) * p^a * r_1^(ks-1) * r_3^(q-1) * r_2^N.
    Verifies:
      1. Primality and pairwise distinctness of all primes;
      2. Exact algebraic layer-separation conditions (which prove n_N in E_c for ALL N >= 1!);
      3. Direct full-divisor verification for N = 2 (in exact integer arithmetic!);
      4. Asymptotic limit r_2^(1 / (T * ks * q)) is within target_tol of Lambda*.
    """
    c_eff = c_float
    T_prefix = 1
    for pp, aa in prefix_primes:
        c_eff *= (pp ** aa)
        T_prefix *= (aa + 1)
    T_total = T_prefix * (a + 1)

    beta = math.log(p) / math.log(c_eff)
    lambda_star = ((c_eff ** ks) * (p ** a)) ** (1.0 / (T_total * ks))

    # Choose concrete prime r_2 slightly above ((c_eff^ks * p^a) * margin)^q
    # We need exact integer/rational verification of the layer inequalities for ALL N >= 1!
    # Pick r_2 large enough so prime gaps near r_2 are tiny relative to r_2.
    # For ks == 1:
    #   Need: r_3 / r_2 >= c_eff * p^a (strictly > if irrational, >= if rational; we require > for safety)
    #   and:  r_2 / r_3^(q-1) * ... wait: exact condition for ALL N >= 1 is:
    #     (1) r_3 >= c_eff * p^a * r_2 * (1 + tiny)  -> Delta_3 > a*beta + 1
    #     (2) r_2 >= c_eff * p^a * (r_3 / r_2)^(q - 1)  <=>  r_2^q >= c_eff * p^a * r_3^(q - 1)
    #         Check! log_c r_2 - ((q-1) Delta_3 + a*beta) >= 1  <=>  r_2^q >= c_eff * p^a * r_3^(q-1)!!
    # For ks >= 2:
    #   Need:
    #     (1) r_1 > c_eff * r_2                                    (Delta_1 > 1)
    #     (2) p * r_2^(ks - 1) >= c_eff * r_1^(ks - 1)             (beta - (ks-1)*Delta_1 >= 1)
    #     (3) r_3 * r_2^(ks - 2) >= c_eff * p^a * r_1^(ks - 1)     (Delta_3 - a*beta - (ks-1)*Delta_1 >= 1)
    #     (4) r_2^(q + ks - 1) >= c_eff * p^a * r_1^(ks - 1) * r_3^(q - 1)  (L - Phi_max >= 1)
    # EVERY SINGLE ONE OF THESE IS AN EXACT INTEGER INEQUALITY!!

    # Choose r_2 around max(10^8, (c_eff^ks * p^a)^q) with small safety factor
    base_factor = (c_eff ** ks) * (p ** a)
    # Safety factor per block: small enough to hit target_tol, big enough for prime gaps
    margin = 1.0 + min(0.0005, target_tol / (10.0 * lambda_star))
    min_r2 = max(10**7, p + 10)
    for pp, _ in prefix_primes:
        min_r2 = max(min_r2, pp + 10)

    # Ensure q is large enough that base_factor^q >= min_r2
    q_use = q
    while (base_factor * margin) ** q_use < min_r2:
        q_use += 1

    r2 = next_prime_strict(int((base_factor * margin) ** q_use))
    used_primes = {p} | {pp for pp, _ in prefix_primes}
    check(r2 not in used_primes and is_prime_mr(r2), "r2 invalid")

    if ks == 1:
        r1 = None
        r3_target = int(math.ceil(r2 * c_eff * (p ** a) * (1.0 + 1e-6)))
        r3 = next_prime_strict(r3_target)
        check(r3 > r2 and r3 not in used_primes and is_prime_mr(r3), "r3 invalid")
        # Exact verification of inequalities (1) and (2) for ALL N >= 1!
        # Let c_eff = c * P where P = prod pp^aa
        P_pref = 1
        for pp, aa in prefix_primes:
            P_pref *= (pp ** aa)
        if c_kind == "rational":
            c_num, c_den = c_params
            # c_eff = (c_num * P_pref) / c_den
            # (1) r_3 >= c_eff * p^a * r_2  <=>  r_3 * c_den >= c_num * P_pref * p^a * r_2
            check(r3 * c_den >= c_num * P_pref * (p ** a) * r2, "Exact layer cond (1) failed (ks=1)")
            # (2) r_2^q >= c_eff * p^a * r_3^(q-1)  <=>  (r_2^q) * c_den >= c_num * P_pref * p^a * r_3^(q-1)
            check((r2 ** q_use) * c_den >= c_num * P_pref * (p ** a) * (r3 ** (q_use - 1)),
                  "Exact layer cond (2) failed (ks=1)")
        else:
            rad, root_k = c_params
            # c_eff^root_k = rad * P_pref^root_k
            # (1) r_3^root_k >= rad * P_pref^root_k * (p^a * r_2)^root_k
            check((r3 ** root_k) >= rad * ((P_pref * (p ** a) * r2) ** root_k),
                  "Exact layer cond (1) failed (ks=1, root)")
            # (2) r_2^(q*root_k) >= rad * (P_pref * p^a * r_3^(q-1))^root_k
            check((r2 ** (q_use * root_k)) >= rad * ((P_pref * (p ** a) * (r3 ** (q_use - 1))) ** root_k),
                  "Exact layer cond (2) failed (ks=1, root)")
        sample_fac = list(prefix_primes) + [(p, a), (r3, q_use - 1), (r2, 2)]
    else:
        # ks >= 2: pick r1 slightly above c_eff * r2
        r1_target = int(math.ceil(r2 * c_eff * (1.0 + 1e-7)))
        r1 = next_prime_strict(r1_target)
        check(r1 > r2 and r1 not in used_primes and is_prime_mr(r1), "r1 invalid")
        # pick r3 slightly above c_eff * p^a * r1^(ks-1) / r2^(ks-2)
        r3_float = c_eff * (p ** a) * ((r1 / r2) ** (ks - 1)) * r2 * (1.0 + 1e-7)
        r3 = next_prime_strict(int(math.ceil(r3_float)))
        check(r3 > r1 and r3 not in used_primes and is_prime_mr(r3), "r3 invalid")
        P_pref = 1
        for pp, aa in prefix_primes:
            P_pref *= (pp ** aa)
        if c_kind == "rational":
            c_num, c_den = c_params
            # (1) r1 > c_eff * r2
            check(r1 * c_den > c_num * P_pref * r2, "Exact layer cond (1) failed (ks>=2)")
            # (2) p * r2^(ks-1) >= c_eff * r1^(ks-1)
            check(p * (r2 ** (ks - 1)) * c_den >= c_num * P_pref * (r1 ** (ks - 1)),
                  "Exact layer cond (2) failed (ks>=2)")
            # (3) r3 * r2^(ks-2) >= c_eff * p^a * r1^(ks-1)
            check(r3 * (r2 ** (ks - 2)) * c_den >= c_num * P_pref * (p ** a) * (r1 ** (ks - 1)),
                  "Exact layer cond (3) failed (ks>=2)")
            # (4) r2^(q + ks - 1) >= c_eff * p^a * r1^(ks-1) * r3^(q-1)
            check((r2 ** (q_use + ks - 1)) * c_den >= c_num * P_pref * (p ** a) * (r1 ** (ks - 1)) * (r3 ** (q_use - 1)),
                  "Exact layer cond (4) failed (ks>=2)")
        else:
            rad, root_k = c_params
            # (1) r1^root_k > rad * (P_pref * r2)^root_k
            check((r1 ** root_k) > rad * ((P_pref * r2) ** root_k),
                  "Exact layer cond (1) failed (ks>=2, root)")
            # (2) (p * r2^(ks-1))^root_k >= rad * (P_pref * r1^(ks-1))^root_k
            check(((p * (r2 ** (ks - 1))) ** root_k) >= rad * ((P_pref * (r1 ** (ks - 1))) ** root_k),
                  "Exact layer cond (2) failed (ks>=2, root)")
            # (3) (r3 * r2^(ks-2))^root_k >= rad * (P_pref * p^a * r1^(ks-1))^root_k
            check(((r3 * (r2 ** (ks - 2))) ** root_k) >= rad * ((P_pref * (p ** a) * (r1 ** (ks - 1))) ** root_k),
                  "Exact layer cond (3) failed (ks>=2, root)")
            # (4) (r2^(q + ks - 1))^root_k >= rad * (P_pref * p^a * r1^(ks-1) * r3^(q-1))^root_k
            check((r2 ** ((q_use + ks - 1) * root_k)) >= rad * ((P_pref * (p ** a) * (r1 ** (ks - 1)) * (r3 ** (q_use - 1))) ** root_k),
                  "Exact layer cond (4) failed (ks>=2, root)")
        sample_fac = list(prefix_primes) + [(p, a), (r1, ks - 1), (r3, q_use - 1), (r2, 2)]

    # Direct full-divisor check for N = 2 (sanity check on concrete integer!)
    check(verify_divisor_structure_exact(c_kind, c_params, sample_fac),
          f"Direct divisor check failed for N=2 witness (p={p}, a={a}, ks={ks})")

    achieved_lim = r2 ** (1.0 / (T_total * ks * q_use))
    gap = achieved_lim - lambda_star
    check(gap >= 0.0 and gap < target_tol,
          f"Witness gap out of bounds: achieved={achieved_lim:.8f}, lambda*={lambda_star:.8f}, gap={gap:.8f}")

    return {
        "c": c_float,
        "c_kind": c_kind,
        "c_params": list(c_params),
        "prefix": [list(x) for x in prefix_primes],
        "p": p,
        "a": a,
        "k_star": ks,
        "q": q_use,
        "r2": r2,
        "r1": r1,
        "r3": r3,
        "lambda_star": round(lambda_star, 10),
        "achieved_limit": round(achieved_lim, 10),
        "gap": round(gap, 10),
    }


def verify_controls(witnesses):
    """Run explicit positive controls and negative controls (must fail for the right reason)."""
    # POSITIVE CONTROL 1: Known OEIS A174905 checkpoints (matching bs6wca)
    expected_A174905 = {10: 9, 100: 68, 1000: 608, 10000: 5688}
    cnt = 0
    for n in range(1, 10001):
        divs = all_divisors_from_factors(prime_factorization(n))
        if is_in_E_rational(divs, 2, 1):
            cnt += 1
        if n in expected_A174905:
            check(cnt == expected_A174905[n],
                  f"Positive control A174905({n})={cnt}, expected {expected_A174905[n]}")

    # POSITIVE CONTROL 2: Unconstrained odd integers in E_2 with P^-(n) >= 1000 approach base 2.0
    # n_N = r1^b * r2^N with b = 15, r2 slightly above 2^16 * 1.001, r1 slightly above 2 * r2
    b = 15
    r2_odd = next_prime_strict(int((2 ** (b + 1)) * 1.01))
    r1_odd = next_prime_strict(2 * r2_odd)
    check(r2_odd >= 1000 and r2_odd % 2 == 1 and r1_odd % 2 == 1, "Odd control primes invalid")
    # Exact condition: r1 > 2*r2 AND r2^(b+1) >= 2 * r1^b (so L - b*Delta_1 >= 1)
    # Wait: let's pick r2 = next_prime(2^(b+1) * 1.01) -> r2^(b+1) / r1^b ~ r2 / 2^b ~ 2 * 1.01 > 2!
    check(r1_odd > 2 * r2_odd and (r2_odd ** (b + 1)) >= 2 * (r1_odd ** b),
          "Odd unconstrained layer condition failed")
    check(verify_divisor_structure_exact("rational", (2, 1), [(r1_odd, b), (r2_odd, 2)]),
          "Direct divisor check failed for odd unconstrained witness")
    odd_lim = r2_odd ** (1.0 / (b + 1))
    check(2.0 < odd_lim < 2.002, f"Odd unconstrained limit {odd_lim} not close to 2.0")

    # NEGATIVE CONTROL 1: Block-locking MUST FAIL above c^2 (c = 2, p = 5 > 4)
    # Witness: n = 5 * 11 * 23 = 1265 in E_2, while m = 11 * 23 = 253 NOT in E_10!
    divs_1265 = all_divisors_from_factors(prime_factorization(1265))
    divs_253 = all_divisors_from_factors(prime_factorization(253))
    check(is_in_E_rational(divs_1265, 2, 1) and (not is_in_E_rational(divs_253, 10, 1)),
          "Negative control NC1 failed: expected 1265 in E_2 and 253 not in E_10")

    # NEGATIVE CONTROL 2: Strengthening k*(2, 5) = 2 to false k = 1 MUST FAIL
    # Witness: n = 2 * 5 = 10 in E_2 has M = 2; false k = 1 bound gives 2^(2-1) * 5^2 = 50 > 10!
    divs_10 = all_divisors_from_factors(prime_factorization(10))
    check(is_in_E_rational(divs_10, 2, 1) and (10 < (2 ** 1) * (5 ** 2)),
          "Negative control NC2 failed: expected n=10 to refute false k=1 bound for (c=2, p=5)")

    # NEGATIVE CONTROL 3: Strengthening asymptotic base Lambda*(2, 5, 1) = 20^(1/4) by +1e-3 MUST FAIL
    w_2_5 = [w for w in witnesses if w["c"] == 2.0 and w["p"] == 5 and w["a"] == 1 and not w["prefix"]][0]
    false_base = (20.0 ** 0.25) + 1e-3
    check(w_2_5["achieved_limit"] < false_base,
          f"Negative control NC3 failed: witness limit {w_2_5['achieved_limit']} did not beat {false_base}")

    # NEGATIVE CONTROL 4: Discontinuity at c = sqrt(2):
    # At c = sqrt(2), Lambda*(sqrt(2), 2, 1) = 2^(3/4) ~= 1.6817928.
    # Just below sqrt(2), at c = 1414/1000 = 1.414, k*(1.414, 2) = 2, and our witness MUST beat 2^(3/4)!
    w_below = build_sharpness_witness(1.414, "rational", (1414, 1000), 2, 1, 2, 6, 0.01)
    check(w_below["achieved_limit"] < (2.0 ** 0.75) - 0.2,
          f"Negative control NC4 failed: c=1.414 witness {w_below['achieved_limit']} did not drop below 2^(3/4)")

    return {
        "A174905_checkpoints": expected_A174905,
        "odd_unconstrained_witness": {"b": b, "r2": r2_odd, "r1": r1_odd, "limit": round(odd_lim, 8)},
        "nc1_block_locking_failure": {"n": 1265, "m": 253, "in_E2": True, "m_in_E10": False},
        "nc2_false_k1_refutation": {"n": 10, "false_rhs": 50},
        "nc3_false_base_refutation": {"false_base": round(false_base, 8), "witness_limit": w_2_5["achieved_limit"]},
        "nc4_sqrt2_jump_below": w_below,
    }


def main():
    t0 = time.time()
    print("=== Method 1 (verify_all.py): Exact Arithmetic & Constructive Verification ===")

    # 1. Exhaustive integer c checks (Theorems 1 & 2)
    c2_cnt, c2_pairs = verify_integer_c_exhaustive(2, 60000)
    print(f"[PASS] c=2 exhaustive (n<=60000): |E_2|={c2_cnt}, checked {c2_pairs} (n,p^a) pairs, Theorem 2 equality exact")

    c3_cnt, c3_pairs = verify_integer_c_exhaustive(3, 30000)
    print(f"[PASS] c=3 exhaustive (n<=30000): |E_3|={c3_cnt}, checked {c3_pairs} (n,p^a) pairs, Theorem 2 equality exact")

    c4_cnt, c4_pairs = verify_integer_c_exhaustive(4, 30000)
    print(f"[PASS] c=4 (composite) exhaustive (n<=30000): |E_4|={c4_cnt}, checked {c4_pairs} pairs, Theorem 2 equality exact")

    # 2. Irrational algebraic-jump thresholds c = p^(1/k)
    s2_cnt, s2_tgt = verify_irrational_root_c(2, 2, 2, 50000)
    print(f"[PASS] c=sqrt(2) exhaustive (n<=50000): |E_sqrt(2)|={s2_cnt}, checked {s2_tgt} even elements (k*=1 jump)")

    s3_cnt, s3_tgt = verify_irrational_root_c(3, 2, 3, 40000)
    print(f"[PASS] c=sqrt(3) exhaustive (n<=40000): |E_sqrt(3)|={s3_cnt}, checked {s3_tgt} mults of 3 (k*=1 jump)")

    cb2_cnt, cb2_tgt = verify_irrational_root_c(2, 3, 2, 40000)
    print(f"[PASS] c=2^(1/3) exhaustive (n<=40000): |E_2^(1/3)|={cb2_cnt}, checked {cb2_tgt} even elements (k*=2 jump)")

    # 3. Rational c=3/2, Lemma 2 (block-locking), Theorem 4 (iterated tower)
    tower_hits = verify_rational_c_and_block_locking()
    print(f"[PASS] c=3/2 (n<=25000, n=6 equality), Lemma 2 (p=2,3 and p=c^2), Theorem 4 towers: {tower_hits}")

    # 4. Concrete prime realizations for Theorem 3 & Theorem 4
    witness_specs = [
        # (c_float, c_kind, c_params, p, a, ks, q, tol, prefix)
        (2.0, "rational", (2, 1), 2, 1, 1, 12, 0.002, ()),
        (2.0, "rational", (2, 1), 3, 1, 1, 10, 0.002, ()),
        (2.0, "rational", (2, 1), 3, 2, 1, 8,  0.002, ()),
        (2.0, "rational", (2, 1), 5, 1, 2, 6,  0.0005, ()),
        (2.0, "rational", (2, 1), 5, 2, 2, 5,  0.001, ()),
        (2.0, "rational", (2, 1), 7, 1, 2, 6,  0.001, ()),
        (2.0, "rational", (2, 1), 11, 1, 3, 5, 0.001, ()),
        (2.0, "rational", (2, 1), 13, 1, 3, 5, 0.001, ()),
        (2.0, "rational", (2, 1), 17, 1, 4, 4, 0.001, ()),
        (math.sqrt(2.0), "kth_root", (2, 2), 2, 1, 1, 16, 0.002, ()),
        (2.0 ** (1.0 / 3.0), "kth_root", (2, 3), 2, 1, 2, 12, 0.002, ()),
        # Theorem 4 multi-prime cliff at c=2: 3*31 (k*=1) vs 3*37 (k*=2)
        (2.0, "rational", (2, 1), 31, 1, 1, 4, 0.002, ((3, 1),)),
        (2.0, "rational", (2, 1), 37, 1, 2, 3, 0.002, ((3, 1),)),
        (2.0, "rational", (2, 1), 7, 1, 1, 5, 0.002, ((3, 1),)),
    ]
    witnesses = []
    for spec in witness_specs:
        w = build_sharpness_witness(*spec)
        witnesses.append(w)
        pref_str = f"prefix={w['prefix']} " if w["prefix"] else ""
        print(f"  [WITNESS] c={w['c']:.4f} {pref_str}p={w['p']}^{w['a']} (k*={w['k_star']}): "
              f"Lambda*={w['lambda_star']:.6f}, achieved={w['achieved_limit']:.6f} (gap={w['gap']:.2e})")

    # 5. Positive & Negative Controls
    controls = verify_controls(witnesses)
    print("[PASS] All 2 positive controls and 4 negative controls passed cleanly")

    # Save certificate
    os.makedirs("certificates", exist_ok=True)
    cert = {
        "exhaustive": {
            "c2_n60000": {"count_E": c2_cnt, "checked_pairs": c2_pairs},
            "c3_n30000": {"count_E": c3_cnt, "checked_pairs": c3_pairs},
            "c4_n30000": {"count_E": c4_cnt, "checked_pairs": c4_pairs},
            "sqrt2_n50000": {"count_E": s2_cnt, "checked_even": s2_tgt},
            "sqrt3_n40000": {"count_E": s3_cnt, "checked_mult3": s3_tgt},
            "cbrt2_n40000": {"count_E": cb2_cnt, "checked_even": cb2_tgt},
            "tower_hits_n60000": {str(k): v for k, v in tower_hits.items()},
        },
        "sharpness_witnesses": witnesses,
        "controls": controls,
    }
    with open("certificates/witnesses.json", "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2)

    dt = time.time() - t0
    print(f"=== Method 1 COMPLETE in {dt:.2f}s ===")


if __name__ == "__main__":
    main()
