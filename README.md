# Erdős Problem #144 — Exact Divisor-Growth Thresholds for Close-Divisor-Free Integers

The original density-$1$ question of Erdős Problem #144 was proved by Maier and Tenenbaum (1984). This repository provides self-contained, hand-proved all-$n$ extremal theorems on the exception set $E_c = \{n \ge 1 : \text{no divisors } d_1 < d_2 < c\,d_1\}$ (OEIS A174905 at $c = 2$):

- **Theorem 1 (Exact Finite Bound):** For every real $c > 1$, prime $p \ge c$, integer $a \ge 1$, and $n = p^a m \in E_c$ ($p \nmid m$, $M = \tau(m)$), $n \ge c^{M-1} p^{a\lceil M/k^*(c,p)\rceil} \ge c^{-1}\Lambda^*(c,p,a)^{\tau(n)}$, where $k^*(c,p) = \max(1,\lceil\log_c p\rceil - 1)$ and $\Lambda^*(c,p,a) = (c^{k^*}p^a)^{1/((a+1)k^*)}$.
- **Theorem 2 (Exact Equality Classification):** Complete characterization of all equality cases for integer $c \ge 2$.
- **Theorem 3 & Corollary 3.1 (Asymptotic Sharpness & Algebraic Jumps):** $\liminf_{n\in E_c, p^a\parallel n, \tau(n)\to\infty} n^{1/\tau(n)} = \Lambda^*(c,p,a)$, exhibiting right-continuous upward jump discontinuities at every irrational root $c = p^{1/k}$ ($k \ge 2$), contrasted with Proposition 0 ($\liminf n^{1/\tau(n)} = c$ for $P^-(n) \ge B$).
- **Theorem 4 (Iterated Block-Locking Tower):** Exact non-asymptotic bound and $\liminf n^{1/\tau(n)}$ for multi-prime prefixes $D = p_1^{a_1}\cdots p_s^{a_s} \parallel n$ with $p_j \le c_{j-1}^2$ ($j < s$).

## Files and Reproduction

- `PROOF.md`: complete self-contained proofs, prior-art references, and limitations.
- `body.md`: concise summary (< 6000 characters).
- `verify_all.py` and `verify_independent.py`: two separately written pure-Python (stdlib only, zero `assert`) verifiers with positive and negative controls, generating `certificates/witnesses.json`.
- `run_all.sh`: reproduces all checks cleanly and writes logs to `logs/` (runtime ~1.1 s).
- `NOTES.md`: prior-art search log, candidate screening, and audit notes.

## Use of AI

This work (proofs, exposition, and verification scripts) was drafted by Google Gemini in Antigravity at Daniel Seijo's request and verified with two independent Python scripts. It has not been reviewed by a human mathematician.
