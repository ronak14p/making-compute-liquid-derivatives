# Independent cross-family referee report, round 4

**Making Compute Liquid — Cheapest-to-Deliver GPU Futures, Non-Storable Pricing Corridors, and Run-Proof Clearing**

Verdict: APPROVE
Blockers: 0

Both R3 findings resolved. All requested release checks passed for manifest SHA-256 `f6c0e73c14f08a048d4ea8b7f7f6ab38677cdf54c5d82e8ea7439b769ecaf574`.

## R3 verification

| Finding | Result | Independent evidence |
|---|---|---|
| Section 8 affordability | Resolved | `main.tex:1456–1464` and `main.pdf` p. 21 require κ < (1 − α)δₙ together with Tₙ(κ) ≤ b, using b − φM after margin funding. At κ = 0 the strict inventory bound holds at every size. The text explicitly retains Tₙ(0) ≤ b or, after funding, Tₙ(0) ≤ b − φM. |
| Exact common-price arithmetic | Resolved | `verify.py:1407–1408, 1414` passes `Fr(6), Fr(2)` to the volume, profit and liquidity functions. All 36 common-price quotes and their profits were exact fractions. The market remains frozen. |

The affordability statement agrees with `joint_quote_iff` and `pooling_zero_inventory_exact` in `MarketMaking.lean:126–134, 779–791`. For the R3 example with λ = ν = 1, δ = 4, ρ = 1/4 and κ = 0, Tₙ(0) = 1 + δₙ/4 > 1 at every finite size. For n = 1 through 40, the quote search found no solvent trade at b = 1 or just below Tₙ(0), and found one at equality.

## Independent release checks

- `lake build` exited 0. The incremental build completed 8,712 jobs with 0 warnings and 0 errors.
- `audit.py` exited 0 and reported PASS (100%). All six Lean files compiled cleanly. There were 0 forbidden tokens and 0 duplicate names. Each of 71/71 theorem reports listed exactly `propext`, `Classical.choice` and `Quot.sound`. The audit ran via Python runpy with its final log write intercepted in memory. All 10,883 bytes matched the existing `lean_check.log`.
- Unmodified `python3 verify.py` exited 0 with 29,176 checks across 71/71 theorems, at least 36 checks per theorem and 0 failures. A separate in-memory run monitored arithmetic results and comparisons. All 144,499 executed divisions returned `fractions.Fraction`, with 0 floats observed and all 29,176 checks passing.
- All 71 unique Lean file and theorem pairs matched the TeX and PDF tables exactly. The 47 numbered result groups matched in order.
- `main.log` and the 25-page PDF text extracted with `pdftotext` in both default and layout modes yielded 0 overfull or underfull box reports, 0 undefined references or citations, 0 double-question placeholders and 0 matches for the requested internal identifiers, paths, hostnames or IP range. All 57 referenced labels resolved and all 22 citation keys matched the bibliography.
- `sha256sum -c SHA256SUMS.txt` passed 16/16 entries.

Checks ran CPU-only under the supplied environment at niceness 15. A filesystem write guard protected the package during the build, audit and verifier runs. The supplied PDF and logs were checked as delivered. Only this report was written.
