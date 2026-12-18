# Making Compute Liquid: Cheapest-to-Deliver GPU Futures, Non-Storable Pricing Corridors, and Run-Proof Clearing

**Author:** Ronak Patel (Avon Labs) — December 17, 2026

This repository contains the manuscript, the Lean 4 formalization and a companion
exact-rational test suite for a market-design analysis of standardized GPU compute futures.
The paper proves exact theorems on four structural obstacles to physically deliverable,
centrally cleared, secondary-traded compute contracts:

1. **Fungibility** — conversion-factor baskets into a Compute Index Unit, the
   cheapest-to-deliver (CTD) selection rule, the expiry no-arbitrage price, sharp basis
   bounds and the necessary-and-sufficient calibration condition.
2. **Non-storable pricing** — failure of the cash-and-carry upper bound under perishability,
   the no-arbitrage forward corridor, sharp capped-call and capped-put bounds, the scarcity
   premium as a capacity call, forward-to-spot ratio bounds and physical-versus-cash parity.
3. **Clearing** — default-waterfall conservation and seniority, zero-contagion and Cover-d
   thresholds, wrong-way-risk amplification and capped-loss margin spiral, limited-liability
   incentive compatibility and the run-proof margin of the supplier delivery game.
4. **Market making** — the joint-participation spread floor, the exact liquidity-breakdown
   threshold allowing informed-order exclusion, the pre-expiry liquidity window, information
   dilution under CTD settlement (both independent and dependent fair binary grade labels) and
   exact standardization pooling thresholds with positive-cost exclusion-tail reversals.
5. **Synthesis** — at a supplied contract price, a conditional feasibility frontier and
   trilemma in the per-contract margin uniting Cover-d survivor protection, run-proof delivery
   and pooled liquidity, accompanied by a tight rational witness and a unified two-grade,
   four-state witness deriving calibrated CTD pricing, no-arbitrage forward pricing, stress
   coverage, diluted insider edge and expected basis from the same modeled costs.

## Contents

| Path | Description |
|------|-------------|
| `main.tex`, `main.pdf` | Manuscript (25 pages) with a complete 71-theorem formalization traceability table |
| `LiquidComputeDerivatives.lean` | Library root |
| `LiquidComputeDerivatives/Fungibility.lean` | CTD baskets, calibration, basis bounds (14 theorems) |
| `LiquidComputeDerivatives/NonStorable.lean` | Corridors, option bounds, capacity call, parity (16 theorems) |
| `LiquidComputeDerivatives/Clearing.lean` | Waterfall, Cover-d, wrong-way risk, delivery game (14 theorems) |
| `LiquidComputeDerivatives/MarketMaking.lean` | Spread floor, breakdown, information dilution, pooling (21 theorems) |
| `LiquidComputeDerivatives/Synthesis.lean` | Conditional compute-liquidity frontier and witnesses (6 theorems) |
| `audit.py` | Forbidden-token scan, warning-free compilation check, `#print axioms` audit |
| `verify.py` | Seeded exact-rational (`fractions.Fraction`) instance and regression test suite |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Lean build configuration (Lean 4.33.1, Mathlib v4.33.1) |
| `CITATION.cff`, `LICENSE`, `SHA256SUMS.txt` | Citation metadata, licenses, release checksums |

## Results at a glance

- **71 Lean theorems** across five modules (14 + 16 + 14 + 21 + 6); zero unproved steps, zero
  custom axioms, zero compiler warnings. Universal proof of all formal statements is provided
  by Lean 4, and every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
- **29,176 exact-rational checks** in `verify.py`, evaluating seeded random, boundary,
  counterexample-regime and tight-witness instances associated with all 71 declarations
  (at least 36 assertions per declaration, integer random draws only, zero floating-point
  operations, zero failures).

## Reproduction

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain in `lean-toolchain`
is selected automatically), Python 3.9 or later (standard library only) and
[Tectonic](https://tectonic-typesetting.github.io/) for the manuscript.

```bash
# 1. Build the Lean library (fetches Mathlib on first use; `lake exe cache get` speeds this up)
lake build

# 2. Audit: forbidden tokens, zero warnings, axioms of every theorem (writes lean_check.log)
python3 audit.py

# 3. Seeded exact-rational test suite (exits 0 iff every check passes)
python3 verify.py

# 4. Typeset the manuscript
tectonic main.tex

# 5. Verify release checksums
sha256sum -c SHA256SUMS.txt
```

Expected output of step 2:

```
SUMMARY: files=6 theorems=71 forbidden_hits=0 compile_problems=0 axiom_failures=0 duplicate_names=0 count_in_range=True -> PASS (100%)
```

Expected last lines of step 3:

```
theorems covered: 71   total checks: 29176   min per theorem: 36   failures: 0
section names match the 71 Lean theorem names
ALL CHECKS PASSED
```

## Traceability

Section 10 of the manuscript maps every numbered lemma, proposition, theorem and corollary
to the Lean file and theorem identifier(s) that formalize it. The 71 identifiers in the table
match the Lean declarations character for character.

## License

The manuscript (`main.tex`, `main.pdf`) is licensed under CC BY 4.0. The Lean and Python
code is licensed under the MIT License. See `LICENSE`.

## Citation

See `CITATION.cff`.
