## Status

**Partial all-$n$ extremal result (proved by hand); does not alter or re-prove Erdős Problem #144.** The printed question of Erdős #144 — that almost all positive integers have two divisors $d_1 < d_2 < 2d_1$ (and $d_1 < d_2 < c d_1$ for every $c > 1$) — was proved by Maier and Tenenbaum (1984). We claim no new solution to #144 and no new density estimate.

Repository: https://github.com/palmentropyc/erdos-144

## Statement

For real $c > 1$, let $E_c := \{n \in \mathbb{Z}_{\ge 1} : \text{no divisors } d_1, d_2 \mid n \text{ satisfy } d_1 < d_2 < c\,d_1\}$ (OEIS A174905 for $c = 2$), and let $\tau(n)$ be the divisor count. Trivially, every $n \in E_c$ obeys $n \ge c^{\tau(n)-1}$, i.e., $\tau(n) \le \log_c(cn)$. What is the exact minimum base $\liminf n^{1/\tau(n)}$ and the exact finite lower bound on $n$ in terms of $\tau(n)$ when a prime power $p^a \parallel n$ (or a multi-prime prefix $D \parallel n$) is prescribed?

## Known

- Erdős and Hall (1979) proved density $0$ for divisors with $d_1 < d_2 < d_1(1+(\log n)^{-\beta})$ when $\beta > \log 3 - 1$.
- Maier and Tenenbaum (1984) proved density $1$ for $\beta < \log 3 - 1$, settling Erdős #144 for every fixed $c > 1$ (formalized in Lean 4 in `plby/lean-proofs`).
- Prior MathMining submissions on #144: **bs6wca** (David Balsa, VERIFIED 2026-12-26) computed $|E_2 \cap [1,10^8]| = 49{,}640{,}234$ (extended to $10^9$ in `Aleznox/erdos-144`, 2026-12-29); **9uokp7** (Iban Ameztoy, VERIFIED 2026-12-28) constructed $N = mpq$ with unique minimal close-pair divisor $H = pqab$ and close-pair count $\tau(k/H)$.
- Searches on DataCite, OpenAlex, GitHub, and OEIS found no prior statement of the prime-power divisor-growth threshold $\Lambda^*(c,p,a)$ or its algebraic jumps below.

## Result

For real $c > 1$, prime $p \ge c$, and integer $a \ge 1$, put
$$k^*(c,p) := \max\bigl(1,\; \lceil \log_c p \rceil - 1\bigr), \qquad \Lambda^*(c,p,a) := \bigl(c^{k^*(c,p)}\, p^a\bigr)^{\frac{1}{(a+1)k^*(c,p)}}.$$

1. **Unconstrained baseline (Proposition 0):** For every $c > 1$ and $B \ge 1$, $\liminf_{n \in E_c,\, P^-(n)\ge B,\, \tau(n)\to\infty} n^{1/\tau(n)} = c$. In particular, odd integers in $E_2$ still approach base $2$.
2. **Exact all-$n$ lower bound (Theorem 1):** For every $n = p^a m \in E_c$ ($p \nmid m$, $M = \tau(m) = \tau(n)/(a+1)$),
   $$n \ge c^{M-1}\, p^{\,a\lceil M/k^*(c,p)\rceil} \ge \frac{1}{c}\,\Lambda^*(c,p,a)^{\tau(n)}, \qquad \tau(n) \le \frac{\log(cn)}{\log \Lambda^*(c,p,a)}.$$
   Whenever $p \neq c$, $a \mapsto \Lambda^*(c,p,a)$ is strictly increasing with $\Lambda^*(c,p,1) > c$, so every $n \in E_c$ with $p \mid n$ obeys $n \ge c^{-1}\Lambda^*(c,p,1)^{\tau(n)}$.
3. **Equality classification (Theorem 2):** For integer $c \ge 2$, equality $n = c^{M-1} p^{a\lceil M/k^*(c,p)\rceil}$ holds iff either ($c$ is prime, $p > c$, and $n = c^j p^a$ with $0 \le j \le \lfloor \log_c p \rfloor - 1$) or ($c = p$ or $c$ is composite, and $n = p^a$).
4. **Asymptotic sharpness & algebraic jumps (Theorem 3, Corollary 3.1):** For all real $c > 1$, primes $p \ge c$, and $a \ge 1$,
   $$\liminf_{\substack{n \in E_c,\; p^a \parallel n \\ \tau(n) \to \infty}} n^{1/\tau(n)} = \Lambda^*(c,p,a).$$
   For fixed $(p,a)$, $c \mapsto \Lambda^*(c,p,a)$ is non-decreasing and right-continuous with an exact upward jump at every irrational root $c_k = p^{1/k}$ ($k \ge 2$): $\lim_{c\to c_k^-}\Lambda^* = c_k$ while $\Lambda^*(c_k,p,a) = c_k\, p^{\frac{a}{(a+1)k(k-1)}}$ (e.g., at $c = \sqrt{2}, p = 2, a = 1$, jumping from $\sqrt{2}$ to $2^{3/4}$). At $c = 2$, $\Lambda^*(2,p,1)$ oscillates ($2, \sqrt{6}, 20^{1/4}, 28^{1/4}, 88^{1/6}, \dots$) with limit $2$.
5. **Iterated Block-Locking Tower (Lemma 2, Theorem 4):** For $c \le p \le c^2$ (including $p = c^2$ by irrationality of $\sqrt{p}$), $p^a m \in E_c \iff m \in E_{cp^a}$ ($p \nmid m$). Iterating with $c_0=c$, $c_j=c\prod_{i\le j} p_i^{a_i}$, $T=\tau(D)$, $k_s^*=k^*(c_{s-1},p_s)$ gives the exact finite bound and $\liminf n^{1/\tau(n)} = (c_{s-1}^{k_s^*} p_s^{a_s})^{1/(T k_s^*)}$ for any prefix $D = \prod_{j=1}^s p_j^{a_j} \parallel n$ with $c_{j-1} \le p_j \le c_{j-1}^2$ ($j < s$) and $p_s \ge c_{s-1}$ (at $c = 2$, dropping from $186^{1/4} \approx 3.693$ for $3\cdot 31 \parallel n$ to $1332^{1/8} \approx 2.458$ for $3\cdot 37 \parallel n$).

## Method

Taking base-$c$ logarithms reduces $n = p^a m \in E_c$ to $1$-separation of $B = \bigcup_{j=0}^a (A + j\beta)$ ($\beta = \log_c p$). A short shift-folding argument (Lemma 1) proves $|A \cap [t, t + a\beta + k^*)| \le k^*$ for all $t$, using irrationality of $p^{1/k}$ ($k \ge 2$) to upgrade weak to strict $1$-separation at $c = p^{1/k}$; telescoping yields Theorem 1. Layered 3- and 4-prime families $n_N = p^a r_1^{k^*-1} r_3^{q-1} r_2^N$ (via the Prime Number Theorem) prove Theorems 3 and 4(3).

## How to check

Run `sh run_all.sh` (~1.3 s, pure Python 3 stdlib, zero `assert`):
- `verify_all.py`: exact integer checks of Theorems 1–2 up to $60{,}000$ ($c = 2, 3, 4, 3/2, \sqrt{2}, \sqrt{3}, 2^{1/3}$), Lemma 2, Theorem 4, 14 prime sharpness witnesses (`certificates/witnesses.json`, gaps $10^{-5}$–$10^{-4}$), 2 positive controls (A174905 checkpoints, odd $P^-(n) \ge 1000$ witness), and 4 negative controls (including $c = 1.414 < \sqrt{2}$ refuting $2^{3/4}$).
- `verify_independent.py`: independent coprime-pair $E_c$ detector, exact Karp max-cycle-mean DP (`fractions.Fraction`) checking Lemma 1 on 27 cases (weak + strict $\beta = 2$ jump), and independent primality/layer audit of all 14 witnesses plus a corrupted-prime negative control.

## What is not ours

Maier–Tenenbaum (1984), Erdős–Hall (1979), the Prime Number Theorem, OEIS A005279/A174905, and prior MathMining submissions `bs6wca` and `9uokp7`. Drafted by Google Gemini in Antigravity at Daniel Seijo's request and verified with two independent Python scripts; not reviewed by a human mathematician.
