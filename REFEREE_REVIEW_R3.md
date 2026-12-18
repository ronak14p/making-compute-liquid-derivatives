# Independent cross-family referee report, round 3

**Making Compute Liquid — Cheapest-to-Deliver GPU Futures, Non-Storable Pricing Corridors, and Run-Proof Clearing**

Verdict: REQUEST_CHANGES
Blockers: 2

The four targeted Lean results check out. Two release claims still need correction. Section 8 drops affordability in its zero-cost clause, and a new Python regression case uses floating-point payoff comparisons. Neither affects the validity of the Lean proofs or the numerical outcome of the new witness.

Reviewed manifest SHA-256 `c1f78bf92e2975422d232baa43333a76db944d4b047fbab16f87c60a40e6d986`. Lean paths below are relative to `LiquidComputeDerivatives/`.

## Required corrections

### 1. Retain affordability at zero inventory cost

In `main.tex:1456–1461`, PDF p. 21, the phrase “and at all basket sizes when κ = 0” modifies “solvent joint participation.” Theorem 6.11(c) and `MarketMaking.lean:774–791` guarantee threshold equality at all sizes. Affordability still has to hold at the chosen size. Section 6 states this correctly.

Take λ = ν = 1, δ = 4, ρ = 1/4, κ = 0 and b = 1. For every finite n ≥ 1, Lₙ = Tₙ = 1 + δₙ/4 > 1. At n = 2 the edge is 2 and net benefit is 1/2. A joint quote must reach 1 to break even. The highest affordable quote earns −2 on volume 4, and exclusion requires h ≥ 2. I checked both the absence of a solvent joint quote and the failure of `Liquid 2 2 2 0 (1/2)` in Lean. The supplied Python predicate also returns frozen at each size from 1 to 40.

Suggested replacement for the parenthesis in Section 8:

> A solvent joint quote exists exactly when κ < (1 − α)δₙ and Tₙ(κ) ≤ b. At κ = 0 the strict inventory bound holds at every size, so joint participation still requires Tₙ(0) ≤ b.

When applying this criterion after margin funding, use b − φM in place of b, as in Proposition 7.5.

### 2. Restore exact arithmetic in the common-price regression

At `verify.py:1414`, `liquid_brute(6, 2, ...)` passes two Python integers. In `quote_grid` at lines 723–734, `inf / (inf + lam)` evaluates to the float 0.25. The spread candidate 1.5, its offsets and two midpoints introduce floats into 8 of 36 quotes. For example, the quote 1.4896907216494846 yields profit −6.020618556701031. The volume and profit predicates at lines 710–741 actually evaluate these candidates. The result is still frozen.

This contradicts the arithmetic guarantees in `verify.py:13–15`, `README.md:50–53` and `main.tex:1516–1520`, and affects the exact-rational description in the abstract and citation metadata. Directly calling the shipped grid and counting float quotes and payoffs reproduces both counts. An instrumented full run found three float divisions at lines 725 and 733 and eight float payoffs, all in this case.

Change only the first two arguments at line 1414 to `Fr(6), Fr(2)`. I tested that substitution in memory. All 144,499 executed divisions in the script then returned fractions, all 36 quotes were exact, and all 29,176 assertions passed unchanged. No package source was edited.

## R2 verification

| Item | Assessment | Independent evidence |
|---|---|---|
| 1. Unified economy | Resolved mathematically | `Synthesis.lean:326–579`, `main.tex:1367–1419`, PDF p. 20 and `verify.py:1370–1418` use two grades, four uniform Boolean states and pᵢ = θᵢ(8 + εᵢ). Enumeration gives settlements (4, 4, 4, 12), F = 6, maximum absolute move 6, conditional means 8 and 4 for either grade, directional edges 2 and expected basis 2. The common-price example is separate. |
| 2. Equality and participation | Section 6 resolved, Section 8 needs correction 1 | `MarketMaking.lean:123–134, 602–613, 697–716`, `main.tex:1113–1163`, `verify.py:1005–1014, 1058–1074`. Equality gives L₂ = T₂ = 2 with volume 2 and profit 2 at h = 2, exclusively hedgers. With ρ = 1/4 and pooled and fragmented costs 2 and 3, both weak bounds fail yet 7/2 < 5 and b = 5/2 lies in [5/2, 4). I confirmed both cases in Lean. The necessity claim is gone. |
| 3. Optimal breadth | Resolved | `MarketMaking.lean:822–935`, `main.tex:1191–1226, 1462–1469, 1647–1650`, `verify.py:1102–1155`. For κ, ρ > 0, geometric decay gives a first tail size n*. Lean proves strict domination of every later size. Minimizing Lₙ therefore reduces to 1 through n*. Part (iii) gives L₁ = 15/4, L₂ = 14/5, L₃ = 59/20. Entry at n* = 3 freezes trading despite T₃ < T₂. The ρ = 0 tail is flat. |
| 4. Same-margin preservation | Resolved | `Synthesis.lean:269–300`, `main.tex:1337–1353`, `verify.py:1320–1351`. The first conjunct quantifies over every real M and preserves that M. The second derives existence from the original frontier. Only the current basket needs the weak bound. The proof uses Lₙ₊₁ ≤ Tₙ₊₁ ≤ Tₙ = Lₙ. |

For Proposition 7.7, coverage, run threshold and cap are 6, 11/2 and 6. The two stressed residuals exhaust capital 3. Worst unilateral gain is −1/2. At the unique margin 6, net benefit 1 funds h = 1 with volume 8 and zero profit. The exported statement proves uniqueness of support. I separately checked the parenthetical margin values and that specific joint quote in Lean through standard input.

All three R2 editorial refinements are present. Physical survival is restricted to [0,1] and carry loss uses ϑF < S₀R (`main.tex:384–393, 573–580`). Strict growth on the uncapped range retains wγ > 0 and wγσ < 1 (lines 703–743). The dilution proof counts the all-dear label vector even at δ = 0, and distinguishes signed identities from the minimum interpretation for δ ≥ 0 (lines 982–1033).

## Independent technical record

- CPU only, supplied environment and niceness 15. Incremental `lake build` exited 0 with 8,712 jobs, zero errors and zero warnings under Lean 4.33.1. An initial write guard prevented Git from opening the null device. Allowing that device restored dependency detection while keeping the shared packages write-protected.
- `audit.py` exited 0, PASS (100%). I intercepted only its final log write via Python runpy. All 10,883 bytes matched the existing log. Six Lean files, 71 declarations, zero forbidden hits, duplicate names, compilation problems or axiom failures. A separate query in trace order returned exactly `propext`, `Classical.choice` and `Quot.sound` for each of 71 theorems.
- Unmodified `python3 verify.py` exited 0 under Python 3.14.8 with 29,176 assertions across 71/71 names, minimum 36 per name and zero failures. Correction 2 qualifies the arithmetic claim.
- All 71 module and identifier pairs agree across Lean, TeX and the PDF table. All 47 numbered result groups match in order. The 25-page PDF and supplied log have zero overfull or underfull boxes reported, undefined references or citations, double-question placeholders or requested internal leak matches. All 22 citation keys agree with the bibliography. Citation YAML parsed and the author, title, date and licenses agree with the package.
- `sha256sum -c SHA256SUMS.txt` passed 16/16. Both supplied logs retained their original hashes. I did not retypeset or change release artifacts. After the two local corrections, regenerate the PDF and checksums and rerun the release checks.
