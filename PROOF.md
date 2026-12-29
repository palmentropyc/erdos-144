# Erdős Problem #144 — Exact Divisor-Growth Thresholds and Algebraic Jump Discontinuities for Close-Divisor-Free Integers

> **Status notice.** The printed question of Erdős Problem #144 — whether the set of positive integers having two divisors $d_1 < d_2 < 2 d_1$ (and more generally $d_1 < d_2 < c d_1$ for every $c > 1$) has natural density $1$ — was proved by Maier and Tenenbaum (1984). We claim no new solution to Erdős #144 and no new density estimate. This note proves a self-contained family of exact all-$n$ extremal divisor-growth theorems for the exception set $E_c$ of integers without $c$-close divisors.

---

## 1. Definitions, Context, and Prior Work

For any real number $c > 1$, let
$$E_c := \bigl\{\, n \in \mathbb{Z}_{\ge 1} : \text{there are no divisors } d_1, d_2 \mid n \text{ with } d_1 < d_2 < c\, d_1 \,\bigr\}$$
denote the set of *$c$-close-divisor-free* (or *$c$-separated-divisor*) positive integers, and let $D_c := \mathbb{Z}_{\ge 1} \setminus E_c$ be its complement. Writing the positive divisors of $n$ in strictly increasing order $1 = d_1 < d_2 < \dots < d_{\tau(n)} = n$, where $\tau(n)$ is the number of positive divisors of $n$, we have
$$n \in E_c \quad \Longleftrightarrow \quad d_{i+1} \ge c\, d_i \quad \text{for every } 1 \le i \le \tau(n) - 1.$$
For $c = 2$, $D_2$ is OEIS A005279 and $E_2$ is OEIS A174905.

### Prior work and credit
- **Erdős and Hall (1979)** (*The propinquity of divisors*, Bull. London Math. Soc. 11, 304–307) proved that the set of integers having divisors $d_1 < d_2 < d_1(1 + (\log n)^{-\beta})$ has natural density $0$ whenever $\beta > \log 3 - 1$.
- **Maier and Tenenbaum (1984)** (*On the set of divisors of an integer*, Invent. Math. 76, 121–128) resolved Erdős Problem #144 by proving that $D_c$ has natural density $1$ for every fixed $c > 1$, and indeed that the shrinking-gap set with $\beta < \log 3 - 1$ has density $1$. The formal statement is recorded in Google DeepMind's Formal Conjectures (`FormalConjectures/ErdosProblems/144.lean`), and a Lean 4 formalization of the density-$1$ theorem appears in `plby/lean-proofs`.
- **Existing submissions on Erdős Problem a Day / MathMining for #144:**
  - Submission **bs6wca** (David Balsa, VERIFIED 2026-12-26) computed the exact exception census $|E_2 \cap [1, 10^8]| = 49{,}640{,}234$ (and repository `Aleznox/erdos-144`, 2026-12-29, extends this census to $10^9$).
  - Submission **9uokp7** (Iban Ameztoy, VERIFIED 2026-12-28) constructed integers $N = mpq$ (for $m$ whose $m^2$ is $4$-separated and coprime $a \ge b$ with $ab \mid m$) having a unique divisibility-minimal divisor $H = pqab \in D_2$, with close-pair count $\tau(k/H)$ for divisors $k \mid N$.

### Baseline bound and motivation
Multiplying the inequalities $d_{i+1} \ge c\, d_i$ for $1 \le i \le \tau(n) - 1$ yields the elementary universal bound
$$n \ge c^{\tau(n) - 1}, \qquad \text{equivalently} \qquad \tau(n) \le \frac{\log(c n)}{\log c}, \qquad \text{for every } n \in E_c.$$
When $c = 2$, equality holds for every power of $2$ ($n = 2^a$). One might guess that forbidding $2$ (restricting to odd integers in $E_2$), or forbidding all small primes, would force a strictly larger exponential base than $c$. Proposition 0 below shows that this is **false** when no prime factor is pinned: for every $c > 1$ and every threshold $B \ge 1$, integers $n \in E_c$ with least prime factor $P^-(n) \ge B$ still approach the baseline growth rate $n^{1/\tau(n)} \to c$.

In stark contrast, **Theorems 1–4** show that prescribing **any single fixed prime power** $p^a \parallel n$ (with $p \neq c$) imposes an **exact, strictly larger optimal base** $\Lambda^*(c, p, a) > c$ for $n^{1/\tau(n)}$ (and thus a strict constant-factor drop in the maximum possible divisor count $\tau(n)/\log_c n$), governed by a piecewise-algebraic sawtooth law with **exact jump discontinuities at every irrational root $c = p^{1/k}$ ($k \ge 2$)**, and extending recursively via an **Iterated Block-Locking Tower** to arbitrary multi-prime prefixes $p_1^{a_1} \cdots p_s^{a_s} \parallel n$ with $p_j \le c_{j-1}^2$ ($j < s$).

---

## 2. Main Results

For any real $c > 1$ and any prime $p \ge c$, define the **effective packing block size**
$$k^*(c, p) := \max\!\bigl(1,\; \lceil \log_c p \rceil - 1\bigr) = \begin{cases} 1, & \text{if } p = c, \\ \lfloor \log_c p \rfloor, & \text{if } \log_c p \notin \mathbb{Z}, \\ \log_c p - 1, & \text{if } \log_c p \in \mathbb{Z}_{\ge 2}, \end{cases}$$
and for every integer $a \ge 1$, define the **exact divisor-growth threshold**
$$\Lambda^*(c, p, a) := \bigl(c^{k^*(c, p)}\, p^a\bigr)^{\frac{1}{(a+1)\, k^*(c, p)}}.$$
(Note that if $n \in E_c$ and $p \mid n$, then $1 < p$ are divisors of $n$, so $p \ge c$ holds automatically.)

### Proposition 0 (Unconstrained baseline sharpness with large prime factors — proved by hand)
For every real $c > 1$ and every real $B \ge 1$,
$$\liminf_{\substack{n \in E_c,\; P^-(n) \ge B \\ \tau(n) \to \infty}} n^{1/\tau(n)} = c.$$

### Theorem 1 (Exact finite lower bound for prescribed prime power — proved by hand)
Let $c > 1$ be real, let $p \ge c$ be a prime, and let $a \ge 1$ be an integer. For every $n \in E_c$ satisfying $p^a \parallel n$, write $n = p^a m$ with $p \nmid m$ and $M := \tau(m) = \frac{\tau(n)}{a + 1}$. Then
$$n \;\ge\; c^{M - 1}\, p^{\,a \lceil M / k^*(c, p) \rceil} \;\ge\; \frac{1}{c}\, \Lambda^*(c, p, a)^{\tau(n)},$$
and equivalently
$$\tau(n) \;\le\; \frac{\log(c n)}{\log \Lambda^*(c, p, a)} \;=\; \frac{(a + 1)\, k^*(c, p)}{k^*(c, p) + a \log_c p}\cdot \log_c(c n).$$
Moreover, if $p \neq c$ then $a \mapsto \Lambda^*(c, p, a)$ is strictly increasing on $\mathbb{Z}_{\ge 1}$ with $\Lambda^*(c, p, 1) > c$ (whereas $\Lambda^*(p, p, a) = p$ for all $a \ge 1$). Consequently, for every $n \in E_c$ divisible by $p$,
$$n \;\ge\; \frac{1}{c}\, \Lambda^*(c, p, 1)^{\tau(n)} \;=\; \frac{1}{c}\, \bigl(c^{k^*(c, p)}\, p\bigr)^{\frac{\tau(n)}{2 k^*(c, p)}}.$$

### Theorem 2 (Complete classification of equality cases for integer $c \ge 2$ — proved by hand)
Let $c \ge 2$ be an integer, let $p \ge c$ be a prime, and let $a \ge 1$ be an integer. An integer $n = p^a m \in E_c$ ($p \nmid m$, $M = \tau(m)$) achieves exact equality $n = c^{M - 1} p^{a \lceil M / k^*(c, p) \rceil}$ in Theorem 1 if and only if:
1. $c$ is prime, $p > c$, and $n = c^j p^a$ for some integer $0 \le j \le \lfloor \log_c p \rfloor - 1$ (giving exactly $\lfloor \log_c p \rfloor$ equality cases for each $a \ge 1$); or
2. $c = p$ is prime, or $c \ge 4$ is composite, and $n = p^a$ (unique equality case for each $a \ge 1$).

*(Remark on non-integer rational $c$.)* When $c \in \mathbb{Q} \setminus \mathbb{Z}$, nontrivial equality cases with $M \ge 2$ can occur when the denominator of $c$ divides $p^{a \lceil M / k^* \rceil}$; for example, at $c = 3/2$, $p = 2$, $a = 1$, $k^*(3/2, 2) = 1$, the integer $n = 6 = 2 \cdot 3 \in E_{3/2}$ has $M = 2$ and satisfies $(3/2)^{2-1} \cdot 2^{1 \cdot 2} = 6 = n$.

### Theorem 3 (Asymptotic exactness and algebraic jump discontinuities — proved by hand)
For every real $c > 1$, every prime $p \ge c$, and every integer $a \ge 1$,
$$\liminf_{\substack{n \in E_c,\; p^a \parallel n \\ \tau(n) \to \infty}} n^{1/\tau(n)} \;=\; \Lambda^*(c, p, a) \;=\; \bigl(c^{k^*(c, p)}\, p^a\bigr)^{\frac{1}{(a+1)\, k^*(c, p)}},$$
and consequently
$$\liminf_{\substack{n \in E_c,\; p \mid n \\ \tau(n) \to \infty}} n^{1/\tau(n)} \;=\; \Lambda^*(c, p, 1) \;=\; \bigl(c^{k^*(c, p)}\, p\bigr)^{\frac{1}{2 k^*(c, p)}}.$$

**Corollary 3.1 (Right-continuous jump discontinuities at irrational roots).** Fix a prime $p$ and an integer $a \ge 1$. As a function of $c \in (1, p]$, $\Lambda^*(c, p, a)$ is non-decreasing, continuous on every interval $(p^{1/(k+1)}, p^{1/k})$ ($k \ge 1$), and right-continuous at every algebraic threshold $c_k := p^{1/k}$ ($k \ge 2$), with an **exact upward jump discontinuity** at $c_k$:
$$\lim_{c \to c_k^-} \Lambda^*(c, p, a) = c_k = p^{1/k}, \qquad \Lambda^*(c_k, p, a) = \lim_{c \to c_k^+} \Lambda^*(c, p, a) = c_k \cdot p^{\frac{a}{(a+1)\, k(k-1)}} > c_k.$$
For example, at $p = 2, a = 1$:
- At $c = \sqrt{2}$ ($k = 2$): $\lim_{c \to \sqrt{2}^-} \Lambda^*(c, 2, 1) = \sqrt{2} \approx 1.41421$, while $\Lambda^*(\sqrt{2}, 2, 1) = 2^{3/4} \approx 1.68179$ (a jump factor of $2^{1/4}$).
- At $c = 2^{1/3}$ ($k = 3$): $\lim_{c \to (2^{1/3})^-} \Lambda^*(c, 2, 1) = 2^{1/3} \approx 1.25992$, while $\Lambda^*(2^{1/3}, 2, 1) = 2^{5/12} \approx 1.33484$.

**Corollary 3.2 (Sawtooth profile at $c = 2$).** For Erdős #144 ($c = 2$), every fixed odd prime $p$ satisfies $\Lambda^*(2, p, 1) = \sqrt{2\, p^{1/\lfloor \log_2 p \rfloor}} \in (2, 2\sqrt{2})$, oscillating non-monotonically with $p$:
- $p = 2$: $2.00000$; $p = 3$: $\sqrt{6} \approx 2.44949$; $p = 5$: $20^{1/4} \approx 2.11474$; $p = 7$: $28^{1/4} \approx 2.30033$; $p = 11$: $88^{1/6} \approx 2.10902$; $p = 13$: $104^{1/6} \approx 2.16856$; $p = 17$: $272^{1/8} \approx 2.01521$,
while $\lim_{p \to \infty} \Lambda^*(2, p, 1) = 2$.

### Theorem 4 (Iterated Block-Locking Tower — proved by hand)
Let $c > 1$ be real, let $s \ge 1$, and let $p_1^{a_1}, \dots, p_s^{a_s}$ ($a_j \ge 1$) be powers of pairwise distinct primes. Define recursively
$$c_0 := c, \qquad c_j := c \prod_{i=1}^j p_i^{a_i} \quad (1 \le j \le s - 1).$$
Assume the prefix locking conditions $c_{j-1} \le p_j \le c_{j-1}^2$ for every $1 \le j \le s - 1$, and $p_s \ge c_{s-1}$ (with no upper bound on $p_s$). Set $D := \prod_{j=1}^s p_j^{a_j}$, $T := \tau(D) = \prod_{j=1}^s (a_j + 1)$, and $k_s^* := k^*(c_{s-1}, p_s)$. Then:
1. *(Exact prefix equivalence)* For every integer $m \ge 1$ with $\gcd(m, p_1 \cdots p_{s-1}) = 1$,
   $$p_1^{a_1} \cdots p_{s-1}^{a_{s-1}} m \in E_c \quad \Longleftrightarrow \quad m \in E_{c_{s-1}}.$$
2. *(Exact finite lower bound)* For every $n \in E_c$ with $D \parallel n$, writing $n = D m'$ and $M' := \tau(m') = \tau(n)/T$,
   $$n \;\ge\; \frac{1}{c}\, c_{s-1}^{M'}\, p_s^{\, a_s \lceil M' / k_s^* \rceil} \;\ge\; \frac{1}{c} \bigl(c_{s-1}^{k_s^*}\, p_s^{a_s}\bigr)^{\frac{\tau(n)}{T k_s^*}}.$$
3. *(Asymptotic exactness)*
   $$\liminf_{\substack{n \in E_c,\; D \parallel n \\ \tau(n) \to \infty}} n^{1/\tau(n)} \;=\; \bigl(c_{s-1}^{k_s^*}\, p_s^{a_s}\bigr)^{\frac{1}{T k_s^*}}.$$

For example, at $c = 2$ with $p_1 = 3, a_1 = 1$ ($c_1 = 6$, locking boundary $c_1^2 = 36$), the threshold for $3 p_2 \parallel n$ drops sharply across $p_2 = 36$:
- $D = 3 \cdot 31 = 93$ ($k_2^* = 1$): $\liminf n^{1/\tau(n)} = 186^{1/4} \approx 3.69299$;
- $D = 3 \cdot 37 = 111$ ($k_2^* = 2$): $\liminf n^{1/\tau(n)} = 1332^{1/8} \approx 2.45789$.

---

## 3. Proofs

### 3.1. Lemma 1 (1D Shift-Packing Lemma)

**Lemma 1.** *Let $a \ge 1$ be an integer, let $\beta \ge 1$ be real, and let $A \subset \mathbb{R}$ be a finite nonempty set such that the $(a + 1)$ translates $A + j\beta$ ($0 \le j \le a$) are pairwise disjoint. Put $B := \bigcup_{j=0}^a (A + j\beta)$.*
1. *(Weak $1$-separation)* *If $|x - y| \ge 1$ for all distinct $x, y \in B$, then with $k := \lfloor \beta \rfloor \ge 1$, every half-open interval $[t, t + a\beta + k)$ ($t \in \mathbb{R}$) contains at most $k$ elements of $A$.*
2. *(Strict $1$-separation)* *If $|x - y| > 1$ for all distinct $x, y \in B$, then $\beta > 1$ and, with $k' := \lceil \beta \rceil - 1 \ge 1$, every half-open interval $[t, t + a\beta + k')$ ($t \in \mathbb{R}$) contains at most $k'$ elements of $A$.*

*Proof.* We give a unified proof for both parts. In part (2), picking any $x_0 \in A$, the points $x_0 \in A$ and $x_0 + \beta \in A + \beta$ are distinct elements of $B$, so $\beta = |(x_0 + \beta) - x_0| > 1$, whence $\lceil \beta \rceil \ge 2$ and $k' := \lceil \beta \rceil - 1 \ge 1$ satisfies $k' < \beta \le k' + 1$. In part (1), $k := \lfloor \beta \rfloor \ge 1$ satisfies $k \le \beta < k + 1$.

Let $\kappa := k$ in part (1) and $\kappa := k'$ in part (2). Suppose for contradiction that there exists $t \in \mathbb{R}$ such that $|A \cap [t, t + a\beta + \kappa)| \ge \kappa + 1$. Let $a_1 := \min(A \cap [t, t + a\beta + \kappa))$. Since $a_1 \ge t$, every element of $A \cap [t, t + a\beta + \kappa)$ lies in $[a_1, a_1 + a\beta + \kappa)$. Replacing $A$ by $A' := A - a_1$ (which preserves disjointness of the translates and all pairwise distances in $B' := B - a_1$), we have $0 \in A'$ and the subset $S := A' \cap [0, a\beta + \kappa)$ has cardinality $|S| \ge \kappa + 1$.

Partition $S$ into the $a + 1$ pairwise disjoint sets
$$S_j := S \cap [j\beta,\; (j + 1)\beta) \quad (0 \le j \le a - 1), \qquad S_a := S \cap [a\beta,\; a\beta + \kappa),$$
and define the shifted sets
$$T_j := \{\, x - j\beta : x \in S_j \,\} \qquad (0 \le j \le a).$$
We claim that $T_j \subseteq [0, \kappa)$ for every $0 \le j \le a$:
- For $j = a$ and $x \in S_a$: $a\beta \le x < a\beta + \kappa$ immediately gives $0 \le x - a\beta < \kappa$.
- For $0 \le j \le a - 1$ and $x \in S_j$: we have $x \ge j\beta$ (so $x - j\beta \ge 0$) and $x < (j + 1)\beta$. Since $0 \in A'$ and $1 \le j + 1 \le a$, the point $(j + 1)\beta = 0 + (j + 1)\beta$ lies in $A' + (j + 1)\beta \subseteq B'$, whereas $x \in A' \subseteq B'$. Because $A'$ and $A' + (j + 1)\beta$ are disjoint, $x \neq (j + 1)\beta$.
  - Under weak $1$-separation (part 1): $(j + 1)\beta - x \ge 1$, so $x - j\beta \le \beta - 1 < (k + 1) - 1 = k = \kappa$.
  - Under strict $1$-separation (part 2): $(j + 1)\beta - x > 1$, so $x - j\beta < \beta - 1 \le (k' + 1) - 1 = k' = \kappa$.

Next we verify that the points of $U := \bigcup_{j=0}^a T_j$ are pairwise $1$-separated and arise from distinct elements of $S$ without collision. Take any two distinct elements $x \in S_i$ and $y \in S_j$ with $0 \le i \le j \le a$, and set $u := x - i\beta \in T_i$ and $v := y - j\beta \in T_j$.
- If $i = j$, then $x \neq y$ in $A' \subseteq B'$, so $|u - v| = |x - y| \ge 1$.
- If $i < j$, then $1 \le j - i \le a$, so $x + (j - i)\beta \in A' + (j - i)\beta \subseteq B'$ while $y \in A' \subseteq B'$. By disjointness of $A'$ and $A' + (j - i)\beta$, these two elements of $B'$ are distinct, hence
  $$|u - v| = |(x - i\beta) - (y - j\beta)| = |(x + (j - i)\beta) - y| \ge 1.$$

In particular $u \neq v$, so the sets $T_0, \dots, T_a$ are pairwise disjoint and $|U| = \sum_{j=0}^a |S_j| = |S| \ge \kappa + 1$. Thus $U$ is a $1$-separated subset of $[0, \kappa)$ of size at least $\kappa + 1$. Ordering its $\kappa + 1$ smallest elements as $0 \le u_1 < u_2 < \dots < u_{\kappa+1} < \kappa$ gives $u_{\kappa+1} \ge u_1 + \kappa \ge \kappa$, contradicting $u_{\kappa+1} < \kappa$. $\blacksquare$

---

### 3.2. Proof of Theorem 1

Let $n = p^a m \in E_c$ with $p \nmid m$ and $M = \tau(m) = \tau(n)/(a + 1) \ge 1$. Since $1$ and $p$ divide $n \in E_c$, we have $p \ge c$, so $\beta := \log_c p \ge 1$. Define
$$A := \{\, \log_c d : d \mid m \,\}, \qquad B := \{\, \log_c e : e \mid n \,\} = \bigcup_{j=0}^a (A + j\beta).$$
By unique prime factorization, $p^i d_1 = p^j d_2$ ($d_1, d_2 \mid m$) implies $i = j$ and $d_1 = d_2$, so the translates $A + j\beta$ ($0 \le j \le a$) are pairwise disjoint and $|A| = M$, $|B| = (a + 1) M = \tau(n)$. Because $n \in E_c$, every pair of distinct divisors $e_1 < e_2$ of $n$ satisfies $e_2 / e_1 \ge c$, i.e., $|\log_c e_2 - \log_c e_1| \ge 1$; thus $B$ is weakly $1$-separated.

We verify that Lemma 1 applies with block size $k^* := k^*(c, p) = \max(1, \lceil \beta \rceil - 1)$ in all cases:
- **Case 1 ($\beta = 1$, i.e., $p = c$, or $\beta \notin \mathbb{Z}$):** Then $k^* = \lfloor \beta \rfloor \ge 1$, so Lemma 1(1) yields $|A \cap [t, t + a\beta + k^*)| \le k^*$ for all $t \in \mathbb{R}$.
- **Case 2 ($\beta = k \in \mathbb{Z}_{\ge 2}$, i.e., $c = p^{1/k}$ with $k \ge 2$):** We first verify that $c = p^{1/k}$ is irrational. Indeed, if $p^{1/k} = u/v$ with coprime positive integers $u, v$, then $p v^k = u^k$, whence $v^k \mid u^k$, so $v = 1$ and $p = u^k$, contradicting primality of $p$ for $k \ge 2$. Therefore no rational ratio $e_2 / e_1$ of distinct divisors $e_1 < e_2$ of $n$ can equal $c$, so $e_2 / e_1 > c$ strictly for all $e_1 < e_2 \mid n$. Hence $B$ is *strictly* $1$-separated, and Lemma 1(2) yields $|A \cap [t, t + a\beta + k^*)| \le k^*$ with $k^* = \lceil k \rceil - 1 = k - 1$ for all $t \in \mathbb{R}$.

Now sort $A$ as $0 = x_1 < x_2 < \dots < x_M = \log_c m$. Write $M = q k^* + r$ with $q \in \mathbb{Z}_{\ge 0}$ and $1 \le r \le k^*$, so $q + 1 = \lceil M / k^* \rceil$.
- For each $s \in \{0, 1, \dots, q - 1\}$, the $k^* + 1$ points $x_{1 + s k^*} < \dots < x_{1 + (s+1) k^*}$ of $A$ cannot all lie in $[x_{1 + s k^*},\; x_{1 + s k^*} + a\beta + k^*)$, so
  $$x_{1 + (s+1) k^*} - x_{1 + s k^*} \;\ge\; a\beta + k^*.$$
- Summing over $s = 0, \dots, q - 1$ gives $x_{1 + q k^*} = x_{1 + q k^*} - x_1 \ge q(a\beta + k^*)$.
- Because $A \subseteq B$ is $1$-separated, $x_{i+1} - x_i \ge 1$ for each $i$, so $x_M - x_{1 + q k^*} \ge r - 1$.

Combining these estimates with $\log_c n = \log_c m + a\beta = x_M + a\beta$, we obtain
$$\log_c n \;\ge\; q(a\beta + k^*) + (r - 1) + a\beta \;=\; (q + 1)\, a\beta + (q k^* + r) - 1 \;=\; \lceil M / k^* \rceil\, a\beta + M - 1.$$
Exponentiating base $c$ yields
$$n \;\ge\; c^{M - 1}\, p^{\, a \lceil M / k^* \rceil}.$$
Using $\lceil M / k^* \rceil \ge M / k^* = \frac{\tau(n)}{(a + 1) k^*}$ gives
$$n \;\ge\; c^{M - 1}\, p^{\, a M / k^*} \;=\; \frac{1}{c}\, \bigl(c^{k^*} p^a\bigr)^{M / k^*} \;=\; \frac{1}{c}\, \Lambda^*(c, p, a)^{\tau(n)}.$$
Taking logarithms gives $\tau(n) \le \frac{\log(c n)}{\log \Lambda^*(c, p, a)}$.

Finally, observe that
$$\log_c \Lambda^*(c, p, a) = \frac{k^* + a\beta}{(a + 1) k^*} = 1 + \frac{a}{a + 1}\left(\frac{\beta}{k^*} - 1\right).$$
When $p = c$, $\beta = k^* = 1$, so $\Lambda^*(p, p, a) = p$ for all $a \ge 1$. When $p > c$, we have $\beta > k^*$ strictly (in Case 1 because $\beta \notin \mathbb{Z}$ gives $\beta > \lfloor \beta \rfloor = k^*$; in Case 2 because $\beta = k > k - 1 = k^*$). Hence $\frac{\beta}{k^*} - 1 > 0$, so $a \mapsto \Lambda^*(c, p, a)$ is strictly increasing for $a \ge 1$ and $\Lambda^*(c, p, 1) > c$. Thus every $n \in E_c$ with $p \mid n$ satisfies $p^a \parallel n$ for some $a \ge 1$, giving $n \ge \frac{1}{c} \Lambda^*(c, p, a)^{\tau(n)} \ge \frac{1}{c} \Lambda^*(c, p, 1)^{\tau(n)}$. $\blacksquare$

---

### 3.3. Proof of Theorem 2

Let $c \ge 2$ be an integer, $p \ge c$ be prime, and $a \ge 1$. Since $p$ is prime and $c \ge 2$ is an integer, $p = c^k$ is impossible for $k \ge 2$, so $k^* := k^*(c, p) = \lfloor \log_c p \rfloor \ge 1$. Suppose $n = p^a m \in E_c$ ($p \nmid m$, $M = \tau(m)$) satisfies
$$p^a m = c^{M - 1}\, p^{\, a \lceil M / k^* \rceil}. \tag{1}$$

- **Case 1 ($p \mid c$).** Since $p \ge c$ and $p \mid c$, we have $p = c$ (so $c$ is prime and $k^* = 1$). Then (1) becomes $p^a m = p^{(a+1)M - 1}$. Because $p \nmid m$, we must have $m = 1$, $M = 1$, and $n = p^a$. Conversely, $n = p^a \in E_p$ trivially satisfies (1).
- **Case 2 ($p \nmid c$).** Comparing the $p$-adic valuation $v_p$ of both sides of (1) gives $a = a \lceil M / k^* \rceil$, hence $\lceil M / k^* \rceil = 1$, i.e., $1 \le M \le k^*$. Substituting into (1) gives $m = c^{M - 1}$.
  - If $M = 1$, then $m = 1$ and $n = p^a \in E_c$ satisfies (1).
  - If $M \ge 2$, we require $\tau(c^{M - 1}) = M$. Writing $c = \prod_{i=1}^t q_i^{e_i}$ in prime factorization ($t \ge 1$, $e_i \ge 1$), we have $\tau(c^{M - 1}) = \prod_{i=1}^t (e_i(M - 1) + 1)$.
    - If $c$ is **composite**, either $t \ge 2$ (giving $\tau(c^{M-1}) \ge M^2 > M$) or $t = 1$ and $e_1 \ge 2$ (giving $\tau(c^{M-1}) \ge 2M - 1 > M$). Hence no solution with $M \ge 2$ exists when $c$ is composite.
    - If $c$ is **prime** (and $p > c$), then $\tau(c^{M-1}) = M$ holds for every $1 \le M \le k^* = \lfloor \log_c p \rfloor$, giving $n = c^{M-1} p^a = c^j p^a$ with $j = M - 1 \in \{0, \dots, \lfloor \log_c p \rfloor - 1\}$. It remains to check that every such $n = c^j p^a$ lies in $E_c$. Because $p$ is prime and $p > c$, we have $p > c^{k^*} \ge c^{j+1}$. The divisors of $c^j p^a$ in strictly increasing order are
      $$1 < c < \dots < c^j < p < c p < \dots < c^j p < \dots < p^a < \dots < c^j p^a,$$
      since $c^j p^r < p^{r+1}$ follows from $c^j < c^{j+1} < p$. Consecutive ratios within a block equal $c$, and consecutive ratios between blocks equal $p / c^j > c^{j+1} / c^j = c$. Hence $c^j p^a \in E_c$ and satisfies (1). $\blacksquare$

---

### 3.4. Proofs of Proposition 0, Theorem 3, and Corollary 3.1

We use the Prime Number Theorem in the following standard form: *for every $\eta > 0$, there exists $X_0(\eta) > 0$ such that for every real $X \ge X_0(\eta)$, the open interval $(X, (1 + \eta) X)$ contains at least one prime.*

#### Proof of Proposition 0
The lower bound $n^{1/\tau(n)} \ge c^{1 - 1/\tau(n)} \to c$ is immediate from $n \ge c^{\tau(n) - 1}$. For the upper bound, fix any $B \ge 1$ and $\varepsilon > 0$. Set $\delta := \varepsilon / 3 > 0$ and $\eta := c^\delta - 1 > 0$. Choose an integer $b \ge 1$ large enough that
$$X_2 := c^{(b + 1)(1 + 2\delta)} \;\ge\; \max(B,\; X_0(\eta)) \qquad \text{and} \qquad \frac{\delta}{b + 1} < \delta.$$
Pick a prime $r_2 \in (X_2, (1 + \eta) X_2)$ and a prime $r_1 \in (c\, r_2, (1 + \eta) c\, r_2)$. Then $B \le r_2 < r_1$ are distinct primes with
$$1 < \Delta_1 := \log_c(r_1 / r_2) < 1 + \delta \qquad \text{and} \qquad (b + 1)(1 + 2\delta) < \log_c r_2 < (b + 1)(1 + 2\delta) + \delta.$$
In particular $\log_c r_2 > (b + 1)\Delta_1$. For every $N \ge 1$, set $n_N := r_1^b r_2^N$. Then $P^-(n_N) = r_2 \ge B$ and $\tau(n_N) = (b + 1)(N + 1) \to \infty$. Every divisor $d = r_1^i r_2^j$ ($0 \le i \le b$, $0 \le j \le N$) satisfies $\log_c d = (i + j)\log_c r_2 + i \Delta_1$. Put $S(d) := i + j$. For distinct divisors $d, d'$:
- If $S(d) = S(d')$, then $i \neq i'$ (otherwise $j = j'$ and $d = d'$), so $|\log_c(d'/d)| = |i' - i| \Delta_1 \ge \Delta_1 > 1$.
- If $S(d) < S(d')$, then $\log_c(d'/d) \ge \log_c r_2 - b \Delta_1 > (b + 1)\Delta_1 - b\Delta_1 = \Delta_1 > 1$.

Thus $n_N \in E_c$ for every $N \ge 1$, and
$$\lim_{N \to \infty} \frac{\log_c n_N}{\tau(n_N)} = \frac{\log_c r_2}{b + 1} < 1 + 2\delta + \frac{\delta}{b + 1} < 1 + \varepsilon.$$
Since $\varepsilon > 0$ was arbitrary, $\liminf n^{1/\tau(n)} \le c$. $\blacksquare$

#### Proof of Theorem 3
The lower bound $\liminf_{n \in E_c, p^a \parallel n, \tau(n) \to \infty} n^{1/\tau(n)} \ge \Lambda^*(c, p, a)$ follows immediately from Theorem 1, since $c^{-1/\tau(n)} \to 1$ as $\tau(n) \to \infty$. For the upper bound, fix any $\varepsilon > 0$ and any real threshold $B_0 \ge p$ (allowing us to keep all auxiliary primes strictly above $B_0$, which we will also use in Theorem 4). Write $\beta := \log_c p \ge 1$ and $k^* := k^*(c, p)$.

- **Case 1 ($k^* = 1$).** Set $\delta := \varepsilon / 4 > 0$ and $\eta := c^\delta - 1 > 0$. Choose an integer $q \ge 1$ large enough that
  $$X_2 := c^{q(a\beta + 1 + 2\delta)} \;\ge\; \max(B_0,\; X_0(\eta)).$$
  Pick a prime $r_2 \in (X_2, (1 + \eta) X_2)$, and set $X_3 := r_2\, c^{a\beta + 1 + \delta} > r_2 \ge X_0(\eta)$; pick a prime $r_3 \in (X_3, (1 + \eta) X_3)$. Then $B_0 < r_2 < r_3$ are distinct primes (in particular $p < r_2 < r_3$), and setting $\Delta_3 := \log_c(r_3 / r_2)$ gives
  $$a\beta + 1 + \delta < \Delta_3 < a\beta + 1 + 2\delta, \qquad q(a\beta + 1 + 2\delta) < \log_c r_2 < q(a\beta + 1 + 2\delta) + \delta.$$
  In particular $\log_c r_2 > q \Delta_3$. For each integer $N \ge 1$, define
  $$n_N := p^a\, r_3^{q - 1}\, r_2^N.$$
  Then $p^a \parallel n_N$ and $\tau(n_N) = (a + 1)\, q\, (N + 1) \to \infty$. Every divisor $d = p^t r_3^u r_2^v$ ($0 \le t \le a$, $0 \le u \le q - 1$, $0 \le v \le N$) satisfies
  $$\log_c d = S(d)\, \log_c r_2 + \Phi(u, t), \qquad S(d) := u + v, \qquad \Phi(u, t) := u\Delta_3 + t\beta.$$
  In lexicographic order on $(u, t) \in \{0, \dots, q-1\} \times \{0, \dots, a\}$:
  - increasing $t$ by $1$ adds $\beta \ge 1$;
  - passing from $(u, a)$ to $(u + 1, 0)$ adds $\Delta_3 - a\beta > 1 + \delta > 1$.
  Hence distinct pairs $(u, t) \neq (u', t')$ satisfy $|\Phi(u', t') - \Phi(u, t)| \ge 1$, and
  $$0 \le \Phi(u, t) \le \Phi(q - 1, a) = (q - 1)\Delta_3 + a\beta = q\Delta_3 - (\Delta_3 - a\beta) < q\Delta_3 - 1.$$
  Therefore, for any two distinct divisors $d, d'$ of $n_N$:
  - if $S(d) = S(d')$, then $(u, t) \neq (u', t')$ (else $v = S(d) - u = v'$ and $d = d'$), so $|\log_c(d'/d)| = |\Phi(u', t') - \Phi(u, t)| \ge 1$;
  - if $S(d) < S(d')$, then $\log_c(d'/d) \ge \log_c r_2 - \Phi(q - 1, a) > q\Delta_3 - (q\Delta_3 - 1) = 1$.
  Thus $n_N \in E_c$ for all $N \ge 1$, and
  $$\lim_{N \to \infty} \frac{\log_c n_N}{\tau(n_N)} = \frac{\log_c r_2}{(a + 1) q} < \frac{a\beta + 1 + 2\delta + \delta/q}{a + 1} \le \frac{a\beta + 1}{a + 1} + \frac{3\delta}{2} < \log_c \Lambda^*(c, p, a) + \varepsilon.$$

- **Case 2 ($k^* \ge 2$).** As noted in the proof of Theorem 1, $k^* \ge 2$ implies $\gamma := \beta - k^* > 0$ strictly. Set $\delta := \min\!\bigl(\frac{\varepsilon}{4},\; \frac{\gamma}{4 k^*}\bigr) > 0$ and $\eta := c^\delta - 1 > 0$. Choose an integer $q \ge 1$ large enough that
  $$X_2 := c^{q(a\beta + k^* + 2 k^* \delta)} \;\ge\; \max(B_0,\; X_0(\eta)).$$
  Pick primes:
  - $r_2 \in (X_2, (1 + \eta) X_2)$;
  - $r_1 \in (X_1, (1 + \eta) X_1)$ where $X_1 := r_2 c > r_2 \ge X_0(\eta)$;
  - $r_3 \in (X_3, (1 + \eta) X_3)$ where $X_3 := r_2 c^{a\beta + k^* + k^*\delta}$.
  Since $a \ge 1$ and $\beta > k^* \ge 2$, we have $a\beta + k^* + k^*\delta > 4 + 2\delta > 1 + \delta$, so $X_3 > (1 + \eta) X_1 > r_1$; hence $B_0 < r_2 < r_1 < r_3$ are pairwise distinct primes (all distinct from $p$). Setting $\Delta_1 := \log_c(r_1 / r_2)$ and $\Delta_3 := \log_c(r_3 / r_2)$ yields:
  $$1 < \Delta_1 < 1 + \delta, \qquad a\beta + k^* + k^*\delta < \Delta_3 < a\beta + k^* + (k^* + 1)\delta < a\beta + k^* + 2 k^* \delta,$$
  $$q(a\beta + k^* + 2 k^*\delta) < \log_c r_2 < q(a\beta + k^* + 2 k^*\delta) + \delta.$$
  In particular $\log_c r_2 > q \Delta_3$. For each integer $N \ge 1$, define
  $$n_N := p^a\, r_1^{k^* - 1}\, r_3^{q - 1}\, r_2^N.$$
  Then $p^a \parallel n_N$ and $\tau(n_N) = (a + 1)\, k^*\, q\, (N + 1) \to \infty$. Every divisor $d = p^t r_1^i r_3^u r_2^v$ ($0 \le t \le a$, $0 \le i \le k^* - 1$, $0 \le u \le q - 1$, $0 \le v \le N$) satisfies
  $$\log_c d = S(d)\, \log_c r_2 + \Phi(u, t, i), \qquad S(d) := i + u + v, \qquad \Phi(u, t, i) := u\Delta_3 + t\beta + i\Delta_1.$$
  Check consecutive steps of $\Phi(u, t, i)$ in lexicographic order on $\{0, \dots, q-1\} \times \{0, \dots, a\} \times \{0, \dots, k^*-1\}$:
  1. $(u, t, i) \to (u, t, i + 1)$ increases $\Phi$ by $\Delta_1 > 1$.
  2. $(u, t, k^* - 1) \to (u, t + 1, 0)$ increases $\Phi$ by
     $$\beta - (k^* - 1)\Delta_1 > \beta - (k^* - 1)(1 + \delta) = 1 + \gamma - (k^* - 1)\delta > 1 + \frac{3\gamma}{4} > 1.$$
  3. $(u, a, k^* - 1) \to (u + 1, 0, 0)$ increases $\Phi$ by
     $$\Delta_3 - a\beta - (k^* - 1)\Delta_1 > (k^* + k^*\delta) - (k^* - 1)(1 + \delta) = 1 + \delta > 1.$$
  Hence distinct triples $(u, t, i) \neq (u', t', i')$ satisfy $|\Phi(u', t', i') - \Phi(u, t, i)| > 1$, and
  $$0 \le \Phi(u, t, i) \le \Phi(q - 1, a, k^* - 1) = q\Delta_3 - \bigl(\Delta_3 - a\beta - (k^* - 1)\Delta_1\bigr) < q\Delta_3 - 1.$$
  For any two distinct divisors $d, d'$ of $n_N$:
  - if $S(d) = S(d')$, then $(u, t, i) \neq (u', t', i')$ (else $v = S(d) - i - u = v'$ and $d = d'$), so $|\log_c(d'/d)| > 1$;
  - if $S(d) < S(d')$, then $\log_c(d'/d) \ge \log_c r_2 - \Phi(q - 1, a, k^* - 1) > q\Delta_3 - (q\Delta_3 - 1) = 1$.
  Therefore $n_N \in E_c$ for all $N \ge 1$, and
  $$\lim_{N \to \infty} \frac{\log_c n_N}{\tau(n_N)} = \frac{\log_c r_2}{(a + 1) k^* q} < \frac{a\beta + k^*}{ (a + 1) k^*} + \frac{(2 k^* + 1)\delta}{(a + 1) k^*} < \log_c \Lambda^*(c, p, a) + \frac{3}{2}\delta < \log_c \Lambda^*(c, p, a) + \varepsilon.$$

Since $\varepsilon > 0$ was arbitrary, both cases yield $\liminf n^{1/\tau(n)} \le \Lambda^*(c, p, a)$, proving the first identity of Theorem 3. The second identity follows immediately from Theorem 1 (which shows $\Lambda^*(c, p, 1) \le \Lambda^*(c, p, a)$ for all $a \ge 1$) and the $a = 1$ case of the first identity. $\blacksquare$

#### Proof of Corollary 3.1
Fix a prime $p$ and $a \ge 1$. For $k \ge 1$ and $c \in (p^{1/(k+1)}, p^{1/k})$, we have $k < \log_c p < k + 1$, so $k^*(c, p) = k$ is constant and $\Lambda^*(c, p, a) = (c^k p^a)^{\frac{1}{(a+1)k}}$ is continuous and strictly increasing in $c$. For any $k \ge 2$, let $c_k := p^{1/k}$:
- As $c \to c_k^-$, $c$ stays in $(p^{1/(k+1)}, c_k)$ where $k^*(c, p) = k$, so $\Lambda^*(c, p, a) \to (c_k^k p^a)^{\frac{1}{(a+1)k}} = (p^{a+1})^{\frac{1}{(a+1)k}} = p^{1/k} = c_k$.
- At $c = c_k$, $\log_{c_k} p = k \in \mathbb{Z}_{\ge 2}$, so $k^*(c_k, p) = k - 1$, giving
  $$\Lambda^*(c_k, p, a) = \bigl(p^{\frac{k - 1}{k} + a}\bigr)^{\frac{1}{(a+1)(k-1)}} = p^{\frac{1}{k} + \frac{a}{(a+1) k (k-1)}} = c_k \cdot p^{\frac{a}{(a+1) k (k-1)}}.$$
- As $c \to c_k^+$, $c$ lies in $(c_k, p^{1/(k-1)})$ where $k^*(c, p) = k - 1$, so $\Lambda^*(c, p, a) = (c^{k-1} p^a)^{\frac{1}{(a+1)(k-1)}} \to \Lambda^*(c_k, p, a)$.
Because $\Lambda^*$ is strictly increasing on each open interval and jumps upward at every $c_k$, it is non-decreasing on $(1, p]$. $\blacksquare$

---

### 3.5. Lemma 2 and Proof of Theorem 4

**Lemma 2 (Block-Locking Equivalence).** *Let $c > 1$ be real, let $p$ be a prime with $c \le p \le c^2$, and let $a \ge 1$ be an integer. For every integer $m \ge 1$ with $p \nmid m$,*
$$p^a m \in E_c \quad \Longleftrightarrow \quad m \in E_{c p^a}.$$

*Proof.* ($\Leftarrow$) Suppose $m \in E_{c p^a}$, and let $p^i d_1 < p^j d_2$ be any two distinct divisors of $p^a m$ ($0 \le i, j \le a$, $d_1, d_2 \mid m$).
- If $d_1 = d_2$, then $i < j$ and $(p^j d_2)/(p^i d_1) = p^{j - i} \ge p \ge c$.
- If $d_1 < d_2$, then $d_2 \ge c p^a d_1$, so $(p^j d_2)/(p^i d_1) \ge c p^{a + j - i} \ge c$ since $i \le a$ and $j \ge 0$.
- If $d_1 > d_2$, then $d_1 \ge c p^a d_2$, whence $p^i d_1 \ge c p^{a + i} d_2 > p^j d_2$ (since $c > 1$ and $a + i \ge j$), contradicting $p^i d_1 < p^j d_2$.
Hence $p^a m \in E_c$.

($\Rightarrow$) Suppose $p^a m \in E_c$ and $p \le c^2$. Let $d_1 < d_2$ be any two distinct divisors of $m$. First suppose for contradiction that $d_2 < p^a d_1$. Since $d_1 < d_2 < p^a d_1$ and $p \nmid d_2$, $d_2$ cannot equal $p^j d_1$ for any $j \ge 1$; hence there is a unique $j \in \{0, 1, \dots, a - 1\}$ with $p^j d_1 < d_2 < p^{j+1} d_1$. Since $p^j d_1, d_2, p^{j+1} d_1$ all divide $p^a m \in E_c$, we must have $d_2 / (p^j d_1) \ge c$ and $(p^{j+1} d_1) / d_2 \ge c$. Multiplying yields $p \ge c^2$. If $p < c^2$ this is a contradiction; if $p = c^2$ then equality holds in both inequalities, giving $d_2 / (p^j d_1) = c = \sqrt{p}$, which is impossible because the left-hand side is rational while $\sqrt{p}$ is irrational for every prime $p$.

Therefore $d_2 > p^a d_1$ (equality impossible since $p \nmid d_2$). Because $p^a d_1$ and $d_2$ are distinct divisors of $p^a m \in E_c$, we conclude $d_2 \ge c p^a d_1$. Hence $m \in E_{c p^a}$. $\blacksquare$

#### Proof of Theorem 4
Part (1) follows by applying Lemma 2 inductively $s - 1$ times to $p_1^{a_1}, \dots, p_{s-1}^{a_{s-1}}$, using $c_{j-1} \le p_j \le c_{j-1}^2$ at step $j$ ($1 \le j \le s - 1$).

For part (2), let $n \in E_c$ with $D \parallel n$, and write $n = P m$ where $P := \prod_{j=1}^{s-1} p_j^{a_j}$ and $m = p_s^{a_s} m'$ with $\gcd(m, p_1 \cdots p_{s-1}) = 1$ and $p_s \nmid m'$. By part (1), $m \in E_{c_{s-1}}$. Applying Theorem 1 to $m \in E_{c_{s-1}}$ with $p_s^{a_s} \parallel m$ and $M' = \tau(m') = \tau(n)/T$ gives
$$m \;\ge\; c_{s-1}^{M' - 1}\, p_s^{\, a_s \lceil M' / k_s^* \rceil}.$$
Multiplying by $P$ and using $P / c_{s-1} = 1 / c$ yields
$$n = P m \;\ge\; \frac{1}{c}\, c_{s-1}^{M'}\, p_s^{\, a_s \lceil M' / k_s^* \rceil} \;\ge\; \frac{1}{c}\, \bigl(c_{s-1}^{k_s^*}\, p_s^{a_s}\bigr)^{M' / k_s^*} \;=\; \frac{1}{c}\, \bigl(c_{s-1}^{k_s^*}\, p_s^{a_s}\bigr)^{\frac{\tau(n)}{T k_s^*}}.$$

For part (3), apply the construction in the proof of Theorem 3 at threshold $c_{s-1}$ and prime power $p_s^{a_s}$, choosing the lower bound $B_0 := \max(p_1, \dots, p_s)$ so that every auxiliary prime ($r_2$, $r_1$, $r_3$) exceeds $\max(p_1, \dots, p_s)$ and is therefore coprime to $p_1 \cdots p_s$. This yields a sequence $m_N \in E_{c_{s-1}}$ with $p_s^{a_s} \parallel m_N$, $\gcd(m_N, p_1 \cdots p_{s-1}) = 1$, $\tau(m_N) \to \infty$, and $\lim_{N \to \infty} m_N^{1/\tau(m_N)} < \Lambda^*(c_{s-1}, p_s, a_s)\, c_{s-1}^\varepsilon$. By part (1), $n_N := P m_N \in E_c$ satisfies $D \parallel n_N$ and $\tau(n_N) = \frac{T}{a_s + 1} \tau(m_N)$, hence
$$\lim_{N \to \infty} n_N^{1/\tau(n_N)} = \lim_{N \to \infty} m_N^{\frac{a_s + 1}{T \tau(m_N)}} < \bigl(\Lambda^*(c_{s-1}, p_s, a_s)\, c_{s-1}^\varepsilon\bigr)^{\frac{a_s + 1}{T}}.$$
Letting $\varepsilon \to 0$ gives $\liminf n^{1/\tau(n)} \le \Lambda^*(c_{s-1}, p_s, a_s)^{\frac{a_s + 1}{T}} = (c_{s-1}^{k_s^*} p_s^{a_s})^{\frac{1}{T k_s^*}}$, matching part (2). $\blacksquare$

---

## 4. Independent Computational Verification

All theorems above are proved by hand. Two separately written pure-Python (standard library only, zero `assert` statements) verification scripts cross-check every bound, equality classification, block-locking equivalence, algebraic jump, and explicit prime realization (`sh run_all.sh`, runtime ~1.1 s):

1. **`verify_all.py` (Method 1 — direct divisor enumeration and exact integer arithmetic):**
   - Exhaustively checks Theorems 1 and 2 across all $n \le 60{,}000$ for $c = 2$ ($32{,}869$ elements of $E_2$, $66{,}846$ pairs $(n, p^a)$), $n \le 30{,}000$ for $c = 3$ and composite $c = 4$, and $n \le 25{,}000$ for rational $c = 3/2$ (including the exact equality witness $n = 6$).
   - Exhaustively checks Theorem 1 at the irrational algebraic-jump thresholds $c = \sqrt{2}$ ($n \le 50{,}000$, $12{,}465$ even elements with $k^* = 1$), $c = \sqrt{3}$ ($n \le 40{,}000$), and $c = 2^{1/3}$ ($n \le 40{,}000$, $12{,}199$ even elements with $k^* = 2$) in exact integer power inequalities.
   - Exhaustively checks Lemma 2 ($c = 2, p \in \{2, 3\}$ and boundary $c = \sqrt{2}, p = 2$) and Theorem 4 across six multi-prime towers up to $n = 60{,}000$.
   - Constructs 14 concrete prime families $(p, r_1, r_2, r_3)$ (saved in `certificates/witnesses.json`), checks in exact integer arithmetic that the layer-separation inequalities hold for all $N \ge 1$ and directly verifies full sorted divisors at $N = 2$, approaching $\Lambda^*$ within $1.25 \times 10^{-5}$ to $1.0 \times 10^{-4}$ (including the $c = \sqrt{2}$ jump to $2^{3/4} \approx 1.68179$, the $c = 2^{1/3}$ jump to $2^{5/12} \approx 1.33484$, and the $3 \cdot 31$ vs $3 \cdot 37$ cliff from $3.69299$ down to $2.45789$).
   - **Positive controls:** reproduces exact OEIS A174905 counts at $10, 10^2, 10^3, 10^4$ ($9, 68, 608, 5688$) and constructs an explicit odd witness ($P^-(n) \ge 1000$) approaching $2.000$ within $0.002$.
   - **Negative controls (all fail as required):** (NC1) block-locking fails at $c = 2, p = 5 > 2^2$ via $n = 1265 \in E_2$ with $253 \notin E_{10}$; (NC2) false $k = 1$ bound for $(c = 2, p = 5)$ fails at $n = 10$; (NC3) strengthening $\Lambda^*(2, 5, 1)$ by $+10^{-3}$ is refuted by our concrete prime witness; (NC4) lowering $c$ from $\sqrt{2}$ to $1.414 < \sqrt{2}$ drops $n^{1/\tau(n)}$ below $1.45 < 2^{3/4}$, demonstrating the discontinuity at $\sqrt{2}$.

2. **`verify_independent.py` (Method 2 — coprime-pair splitting & exact Karp max-cycle-mean DP):**
   - Independently detects $E_c$ without sorting divisors via the coprime-pair criterion ($n \notin E_c \iff \exists$ coprime $u < v$ with $uv \mid n$ and $v < cu$), verifying Theorem 1 and A174905 checkpoints up to $15{,}000$.
   - Independently verifies Lemma 1 in exact rational arithmetic (`fractions.Fraction`) by running Karp's exact maximum-cycle-mean algorithm on de Bruijn conflict graphs over rational grids $\frac{1}{D}\mathbb{Z}$ across 27 parameter sets $(a \in \{1, 2, 3\})$, confirming both the weak formula $\frac{a\beta + \lfloor \beta \rfloor}{(a+1)\lfloor \beta \rfloor}$ and the exact strict-separation jump from $1$ to $\frac{2a+1}{a+1} + \frac{1}{(a+1)D}$ at $\beta = 2$.
   - Independently audits primality (exact trial division up to $10^{11}$ and distinct deterministic 64-bit Sinclair bases above $10^{11}$), exact layer inequalities, and coprime-pair membership at $N = 1$ for all 14 witnesses in `certificates/witnesses.json`, plus a negative control corrupting $r_1$ below $2 r_2$ which the coprime-pair detector rejects.

---

## 5. Limits and Open Directions

- **No impact on density:** These results characterize extremal divisor growth within the zero-density exception set $E_c$; they do not provide a new proof or quantitative refinement of Maier–Tenenbaum's density theorem for Erdős #144.
- **Dependence on the Prime Number Theorem:** Theorems 1, 2, and Lemma 2 are completely elementary (requiring only unique factorization). Proposition 0, Theorem 3, and Theorem 4(3) use the Prime Number Theorem to guarantee primes in $(X, (1+\eta)X)$ for arbitrarily small $\eta > 0$.
- **Composite divisors outside the block-locking regime:** Theorem 4 settles the exact value of $\liminf_{n \in E_c, D \parallel n} n^{1/\tau(n)}$ whenever the prefix primes $p_1, \dots, p_{s-1}$ satisfy $p_j \le c_{j-1}^2$. Determining the exact infimum when two or more prescribed primes exceed the locking threshold (for example, $c = 2$ and $D = 5 \cdot 11 = 55$, where $5 > 2^2$) leads to a two-dimensional shift-packing problem for $A + \{0, \beta_1, \beta_2, \beta_1 + \beta_2\}$ that remains open.
