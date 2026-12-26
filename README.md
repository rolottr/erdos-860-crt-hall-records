# Erdős Problem #860 — Explicit Verified Finite CRT Hall-Obstruction Lower Bounds ($n \le 503$ and Explicit Instances Above $3n$ and $4n$)

## Problem Statement and Status

Let $p_1 < p_2 < \dots$ be the sequence of primes. Following Formal Conjectures (`Erdos860.h`), $h(n)$ is the least integer $L \ge 1$ such that for every integer $m \ge 1$, the open interval $(m, m + L)$ — i.e., the $W = L - 1$ consecutive integers $\{m + 1, \dots, m + W\}$ — contains distinct integers $a_1, \dots, a_{\pi(n)}$ with $p_i \mid a_i$ for every prime $p_i \le n$.

**Erdős Problem #860 asks for the asymptotic order of $h(n)$ and remains OPEN.** Asymptotic growth past $3n$ and $4n$ (indeed, $h(n)/n \to \infty$) is **already known** from **Erdős & Selfridge (1980)** and **Ruzsa (1982)**. This repository's contribution consists strictly of **explicit verified finite instances** — concrete Chinese Remainder Theorem (CRT) Hall-obstruction witnesses certifying unconditional finite lower bounds on $h(n)$ — not an asymptotic breakthrough.

## Prior Frontier and Credits

- **Known asymptotic growth past $3n$ and $4n$:** **Erdős & Selfridge (1980)** proved $h(n) \ge (3 - o(1)) n$ and **Ruzsa (1982)** proved $h(n) / n \to \infty$ (hence $h(n) > 3n$, $h(n) > 4n$, and $h(n) > c n$ for every constant $c$ already hold asymptotically). **Erdős & Pomerance (1980)** established $h(n) \ll n^{3/2} / (\log n)^{1/2}$, and recent preprints by **Korsky (2026)** and **Chen & Korsky (2026)** further sharpen the asymptotic upper and lower bounds.
- **Exact finite values:** `backlands420/erdos-860-exact-values` and `backlands420/erdos-860-exact-values-127` (with independent confirmation at $n = 101$ by `davidbp87-droid/erdos-860-h101-exact`) certified exact $h(n)$ for every $n \le 127$ (reaching $h(113) = h(127) = 292$, peak ratio $h(113)/113 \approx 2.5841$) and reported $h(131) \ge 310$.
- Related OEIS sequences: **A048670** and **A058989**.

## Explicit Verified Finite Instances

Using an exact Hall-obstruction dual formulation (finding a residue assignment $r_p \in \{1, \dots, p\}$ for a subset of primes $S \subseteq \mathbb{P}_{\le n}$ whose combined hit set $T = \bigcup_{p \in S} \{r_p + k p \le W\}$ satisfies $|T| < |S|$, optimized via incremental simulated annealing for small primes and $k$-layer CRT constructions paired with exact Dinic max-flow closure for large primes), we certify **<!-- const:total_witnesses -->76<!-- /const --> explicit finite witnesses** in [`data/witnesses_860.json`](data/witnesses_860.json):

1. **Exact baseline reproduction (`n = 101..127`):** All <!-- const:baseline_count -->6<!-- /const --> published exact values of `backlands420` ($h(101)=214$, $h(103)=220$, $h(107)=h(109)=250$, $h(113)=h(127)=292$) are matched identically.
2. **All <!-- const:small_open_primes_count -->65<!-- /const --> consecutive primes `n = <!-- const:small_open_min_n -->131<!-- /const -->..<!-- const:small_open_max_n -->503<!-- /const -->`:** Explicit CRT Hall-obstruction lower-bound instances for every prime past $n = 127$, climbing from $h(131) \ge 310$ and $h(139) \ge 322$ up to **$h(<!-- const:small_open_max_n -->503<!-- /const -->) \ge <!-- const:small_open_max_h_lb -->1402<!-- /const -->$**, reaching a local ratio peak of **$h(<!-- const:small_peak_ratio_n -->467<!-- /const -->) \ge <!-- const:small_peak_ratio_h_lb -->1330<!-- /const -->$ ($h(n)/n \ge <!-- const:small_peak_ratio -->2.847966<!-- /const -->$)**.
3. **Explicit finite instances realizing $h(n) > 3n, 3.5n, 3.8n, 4n, 4.35n$** *(explicit finite realizations of the asymptotic growth past $3n$ and $4n$ already known from Erdős–Selfridge and Ruzsa)*:

| Explicit Instance | Prime $n$ | Certified Lower Bound $h(n) \ge$ | Ratio $h(n)/n \ge$ | Hall Set $\|S\|$ | Hit Set $\|T\|$ | Explicit $m$ Reconstructed |
|---|---:|---:|---:|---:|---:|:---:|
| Explicit instance $> 3n$ | **<!-- const:m3_n -->3967<!-- /const -->** | **<!-- const:m3_h_lb -->11902<!-- /const -->** | **<!-- const:m3_ratio -->3.000252<!-- /const -->** | <!-- const:m3_S -->88<!-- /const --> | <!-- const:m3_T -->87<!-- /const --> | Yes (exact big-int CRT) |
| Explicit instance $> 3.5n$ | **<!-- const:m35_n -->10007<!-- /const -->** | **<!-- const:m35_h_lb -->35025<!-- /const -->** | **<!-- const:m35_ratio -->3.50005<!-- /const -->** | <!-- const:m35_S -->100<!-- /const --> | <!-- const:m35_T -->99<!-- /const --> | Yes (exact big-int CRT) |
| Explicit instance $> 3.8n$ | **<!-- const:m38_n -->50021<!-- /const -->** | **<!-- const:m38_h_lb -->190080<!-- /const -->** | **<!-- const:m38_ratio -->3.800004<!-- /const -->** | <!-- const:m38_S -->184<!-- /const --> | <!-- const:m38_T -->171<!-- /const --> | Yes (exact big-int CRT) |
| Explicit instance $> 4n$ | **<!-- const:m4_n -->579011<!-- /const -->** | **<!-- const:m4_h_lb -->2316045<!-- /const -->** | **<!-- const:m4_ratio -->4.000002<!-- /const -->** | <!-- const:m4_S -->6916<!-- /const --> | <!-- const:m4_T -->6906<!-- /const --> | By CRT (distinct primes) |
| Explicit instance at $10^6$ ($> 4.35n$) | **<!-- const:peak_n -->1000003<!-- /const -->** | **<!-- const:peak_h_lb -->4353576<!-- /const -->** | **<!-- const:peak_ratio -->4.353563<!-- /const -->** | <!-- const:peak_S -->7432<!-- /const --> | <!-- const:peak_T -->7431<!-- /const --> | By CRT (distinct primes) |

## Dual Independent Verification

Every witness is verified with **zero solver trust** by two completely independent implementations:

1. **Primary verifier (`verify.py`, pure Python 3 stdlib, `< 1 s`):** Deterministic Miller–Rabin primality test (exact for all $p < 3.4 \times 10^{14}$), exact hit-offset union $T$, Hall inequality $|T| < |S|$, exact baseline check on $n = 101..127$, and explicit big-integer CRT reconstruction of $m \ge 1$ with direct integer divisibility verification on $\{m + 1, \dots, m + W\}$ for all **<!-- const:crt_explicit_reconstructed -->74<!-- /const -->** witnesses with $|S| \le 200$ (including all 65 small primes and the $3n$, $3.5n$, and $3.8n$ milestones).
2. **Independent C++17 verifier (`src/verify_independent.cpp`):** Uses deterministic trial division primality and independent JSON parsing + hit-set counting across all <!-- const:total_witnesses -->76<!-- /const --> witnesses (`data/witnesses_860.json` SHA-256: `<!-- const:data_sha256 -->8123967e7b4dd94375c4faab495a8db645fdbde04d54af4d30d6063306e2aaaa<!-- /const -->`).

## Reproduce

```sh
python3 verify.py
python3 verify.py --self-test
python3 verify.py --planted-fault   # exits with code 10 and prints VIOLATION:
g++ -O3 -std=c++17 -o verify_independent src/verify_independent.cpp && ./verify_independent data/witnesses_860.json
```
