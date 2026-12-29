# Research Notes and Prior-Art Log — Erdős Problem #144

## 1. Initial Screening of Assigned Candidates (2026-12-29)

All four assigned 3-point prize candidates were screened via `ops/mm.py`, `ops/status.py`, `COUNTED.md`, `ops/rev.py`, `FormalConjectures/ErdosProblems/N.lean`, `erdosproblemaday.com/problem/N`, `ops/ghtree.py`, `ops/hexagrep.py`, `ops/nistal.txt`, and `ops/prior.py`:

- **#143 ($500, solved, 1 counted partial `r4xwgc`):**
  - Koukoulopoulos, Lamzouri, and Lichtman (arXiv:2502.09539) proved $\sum_{a<x, a\in A} 1/a = o(\log x)$ and $\liminf |A \cap [1,x]|/x = 0$.
  - Mattia Apicella (2026-10-26, Zenodo 23676536, `mapice/erdos-143-candidate-disproof`) constructed a rational counterexample to $\sum 1/(a \log a) < \infty$.
  - Yi Yu (2026-12-01/02, Zenodo 24753187) established nonresonance criteria for convergence.
  - Submission `r4xwgc` (2026-12-28) proved a finite $x = 5/2$ threshold on $[x, 324nx]$.
  - *Assessment:* Elementary bound $|A \cap (1, X]| \le \lfloor (X+1)/2 \rfloor$ was too short (5 lines), and Behrend's bound $\ll \log n / \sqrt{\log\log n}$ resisted direct perturbation constructions.

- **#123 ($250, proved Lean, 2 counted partials `lu1ngs`, `3u1hwx`):**
  - Main conjecture proved by Snyder / GPT-5.6 and formalized in Lean (`plby/lean-proofs`); Hou–Shakov–Kudeba studied antichain subset sums in short intervals.
  - `3u1hwx` computed exact largest non-representable thresholds for 6 triples; `lu1ngs` proved a conditional theorem with a fixed cap on the third exponent.
  - *Assessment:* Crowded literature (Erdős–Lewin 1996, Ma–Chen 2016, Chen–Yu 2023, Hou–Shakov–Kudeba); less crisp all-$n$ structural gap than #144.

- **#13 ($100, proved Lean, 2 counted partials `fb1owm`, `4fd3sy`):**
  - Solved by Bedert (arXiv:2301.07065); upper-half counting and exact small-$N$ values already covered by Poletti (Zenodo 24943248), `4fd3sy`, and `fb1owm`.
  - *Assessment:* Tightening `fb1owm`'s $k \ge 6d+6$ bound to $4d+j$ would be a direct refinement of a submission from the previous day; #144 offered a completely independent, deeper all-$n$ theorem.

- **#144 ($250, proved Lean, 2 counted partials `9uokp7`, `bs6wca`) — SELECTED:**
  - Solved by Maier and Tenenbaum (1984); Formal Conjectures lists `erdos_144`, `strong`, `maier_tenenbaum`, and `erdos_hall` all as `research solved`.
  - Existing MathMining submissions:
    - `bs6wca` (David Balsa, VERIFIED 2026-12-26): exact census $|E_2 \cap [1, 10^8]| = 49{,}640{,}234$ (and repo `Aleznox/erdos-144`, 2026-12-29, extends census to $10^9$: $486{,}317{,}085$).
    - `9uokp7` (Iban Ameztoy, VERIFIED 2026-12-28): construction of $N = mpq$ with a unique divisibility-minimal close-pair divisor $H = pqab$ and close-pair count $\tau(k/H)$.
  - Neither submission nor the literature addressed the exact extremal divisor-growth threshold $\Lambda^*(c, p, a)$ for $E_c$ under a prescribed prime power $p^a \parallel n$.

## 2. Prior-Art Queries and Exact Outcomes (for #144 and Exact Results)

All queries executed on 2026-12-29:

1. `python3 ops/mm.py 144` -> `144 | open for partials | counted partials: 2 | set aside: 0`.
2. `python3 ops/status.py 144` -> `144 | status: solved | claim: proved | updated 2026-10-08 | claims 2: 1964_01_01_erdos, 1984_02_01_maier_tenenbaum`.
3. `python3 ops/ghtree.py 144` -> hits only in `grandchallenge/MATH-PROGRAMME` (`editorial/0144.md`), `rjwalters/lean-genius` (`Erdos144Problem.lean`), `plby/lean-proofs` (`Erdos144.lean` + modules for Maier–Tenenbaum), and unrelated `144` in `plasma-ai/erdos` (Sidon sets) and `s-vlaude-netizen/math` (`part_144.txt`).
4. `sh ops/ghprior.sh 144` -> repos: `Aleznox/erdos-144` (2026-12-29, census to $10^9$; checked README and branches: `main` only), `davidbp87-droid/erdos-144-close-divisors-census-1e8` (2026-12-25, `bs6wca`; branches: `main` only), `vibemathing/problem-erdosproblems-144`. Code: `google-deepmind/formal-conjectures` and `plby/lean-proofs`.
5. `sh ops/ghname.sh 'Maier Tenenbaum' 'Erdos Hall' 'close divisors' 'A174905' 'A005279' 'lacunary divisors'` ->
   - `Maier Tenenbaum`: 0 hits.
   - `Erdos Hall`: 20 hits (other Erdős–Hall problems #697, #1179, Hall matching certificates; none on #144 extremal $\tau(n)$).
   - `close divisors`: `davidbp87-droid/erdos-144-close-divisors-census-1e8`, `lean4human/...NaturalDensityOneForCloseDivisors`, `haoruilee/jsp-000364-lean` (#449), plus unrelated divisor-sum code.
   - `A174905`, `A005279`, `lacunary divisors`: 0 hits.
6. `gh api -X GET search/issues -f q='erdos 144'` and `q='close divisors repo:1337isnot1337/solved-conjectures'` -> only Formal Conjectures PR #11768 (linking Erdős–Hall) and status issue #10728; 0 hits in `1337isnot1337/solved-conjectures` for #144.
7. `python3 -I ops/hexagrep.py '143|123|144|\b13\b' 'primitive|d-complete|propinquity|forbidden.*triple|dividing.*sum'` -> 33 unrelated hits, 0 on #144.
8. `grep -iE "\b(143|123|144|13)\b|primitive|d-complete|propinquity|forbidden.*triple" ops/nistal.txt` -> 3 unrelated hits, 0 on #144.
9. `python3 -I ops/prior.py 'Erdős Problem 144'` -> 24 DataCite records (none on #144 divisor-growth bounds) and 10 recent OpenAlex works (none on #144).
10. `python3 -I ops/prior.py 'close divisors' 'Maier Tenenbaum divisors' 'propinquity of divisors' 'A174905'` -> OpenAlex surfaced Zenodo 25703133 (*A Poisson limit for the closest divisor ratios of a random integer*, Ian D'Ambrosio, 2026-12-27; inspected metadata via Zenodo API: probabilistic Poisson limit for random integers, completely distinct from our deterministic extremal theorem on $E_c$).
11. `python3 -I ops/dcs.py 'descriptions.description:"A174905"' 'descriptions.description:"close divisor"' 'descriptions.description:"Maier-Tenenbaum"'` -> 0 hits for `A174905`, 0 hits for `close divisor`, 4 hits for `Maier-Tenenbaum` (Kevin Ford arXiv:1908.00378, Luan Borges Fernandes Zenodo 23938501, Ian D'Ambrosio Zenodo 25703134; none related to extremal $\tau(n)$ in $E_c$).
12. `python3 -I ops/dcs.py 'descriptions.description:"propinquity of divisors"' 'descriptions.description:"Erdos Problem 144"' 'descriptions.description:"Erdős Problem 144"'` -> 0, 0, 0 hits.
13. Web searches (`"no two divisors" "2d" OR "A174905" maximum number of divisors tau(n)`, `"A174905" OR "A005279" "tau(n)" OR "d(n)"`, `"1-separated" "A + beta" packing density`) -> OEIS definitions of A174905/A005279 and Maier–Tenenbaum 1984 only; no prior statement of $\Lambda^*(c, p, a)$, Lemma 1's shift-folding bound, or the irrational-root jump discontinuities.

## 3. Mathematical Audit Trail, Catches, and Doubts

- **Initial hypothesis corrected (odd $n \in E_2$):** We first asked whether odd integers in $E_2$ must satisfy $n^{1/\tau(n)} \ge \sqrt{6} \approx 2.4495$. Direct exploration quickly found $n = 29095 = 5 \cdot 11 \cdot 23^2 \in E_2$ with $n^{1/\tau(n)} \approx 2.355 < \sqrt{6}$, and then $5 \cdot 11 \cdot 23^c$ approaching $23^{1/4} \approx 2.190$, and finally $4127^{10} \cdot 2063^c$ approaching $2.0013$. This led directly to Proposition 0 (unconstrained odd / $P^-(n) \ge B$ integers still achieve base $c$) and to isolating the true invariant: fixing a *specific* prime power $p^a \parallel n$.
- **Critical catch 1 (irrational-root boundary $c = p^{1/k}$ for $k \ge 2$):** In an early draft of Theorem 3, using $k = \lfloor \log_c p \rfloor$ failed when $\beta = \log_c p = k \in \mathbb{Z}_{\ge 2}$, because $(k - 1)(1 + \varepsilon_1) > k - 1 = \beta - 1$ prevented the prime construction from separating blocks. Checking why revealed that $p^{1/k}$ is always irrational for prime $p$ and $k \ge 2$, which upgrades weak $1$-separation to strict $1$-separation in Lemma 1 and replaces $k$ by $k^*(c, p) = \max(1, \lceil \log_c p \rceil - 1) = k - 1$ — both raising the lower bound and making the prime construction succeed, producing the exact jump discontinuity in Corollary 3.1.
- **Critical catch 2 (left vs. right continuity at $c_k = p^{1/k}$):** Initially we misread the direction of the jump as left-continuous. Checking monotonicity ($c_1 < c_2 \implies E_{c_2} \subseteq E_{c_1} \implies \Lambda^*(c_1) \le \Lambda^*(c_2)$) immediately caught the sign: for $c < c_k$, $\log_c p > k$ so $k^* = k$ and $\lim_{c\to c_k^-} \Lambda^* = c_k$, while for $c \ge c_k$ near $c_k$, $k^* = k - 1$, so $\Lambda^*$ is **right-continuous** and jumps *upward* at $c_k$. Verified computationally via NC4 ($c = 1.414 < \sqrt{2}$ achieves $< 1.45 < 2^{3/4}$) and via the Karp DP strict-vs-weak test at $\beta = 2$.
- **Critical catch 3 (equality cases for rational $c$):** Theorem 2 was restricted to integer $c \ge 2$ after noticing that for $c = 3/2, p = 2, a = 1, M = 2$, $n = 6 = 2 \cdot 3 \in E_{3/2}$ achieves exact equality $(3/2)^1 \cdot 2^2 = 6$ because the denominator $2$ cancels a factor of $p = 2$. Documented explicitly as a remark in `PROOF.md`.
- **Honest doubt / open extension:** For composite $D = p_1 p_2$ where BOTH primes exceed $c^2$ (e.g., $c = 2, D = 5 \cdot 11$), the exact value of $\liminf_{n \in E_c, D \parallel n} n^{1/\tau(n)}$ is not settled by Lemma 1 alone (it requires 2D shift-packing of $A + \{0, \beta_1, \beta_2, \beta_1 + \beta_2\}$). We state this boundary explicitly in Section 5 of `PROOF.md`.
