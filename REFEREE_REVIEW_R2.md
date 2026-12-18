# Independent cross-family referee report, round 2

**Making Compute Liquid — Cheapest-to-Deliver GPU Futures, Non-Storable Pricing Corridors, and Run-Proof Clearing**

Verdict: REQUEST_CHANGES
Blockers: 4

The build, axiom audit, seeded tests, PDF checks and release hashes pass. The conditional margin frontier and its tight rational witness check out. Four corrections remain for the paper’s economic claims and the promised statement-level correspondence. I found no failed Lean proof. Line numbers refer to the reviewed package, with Lean module names relative to `LiquidComputeDerivatives/`.

## Required corrections

### 1. The joint witness combines incompatible descriptions of the same basket

See `main.tex:68–71, 162–169, 1065–1075, 1286–1300, 1320–1351`, `Synthesis.lean:19–22, 95–101, 198–216, 317–352`, `MarketMaking.lean:45–50, 69–85`, `verify.py:1335–1354`, README and citation abstract.

Proposition 7.7 correctly conjoins a calibrated pricing example with a separate `Supports` calculation. The claim that this exhibits one economy satisfying all four blocks goes further. The arbitrary grade type has no cardinality link to the market’s fixed n = 2. Even choosing exactly two grades leaves a contradiction if the delivery prices and the informed signals describe the same settlement.

* At both states every calibrated unit cost equals s, so every grade minus the minimum is identically zero. Relative to 6, the grade shocks are (−4,−4) and (+4,+4) with equal weights. The all-dear probability is 1/2. Proposition 6.8 gives edge 4 and basis 0.
* The witness uses independent fair labels with all-dear probability 1/4, edge 2 and basis 2. Two equiprobable states cannot realize the four equiprobable label pairs. The Python test checks the pricing and market predicates separately, even sampling grade counts from 1 through 5.
* The discrepancy changes the result. After funding at M = 4, benefit is 5/4. With the common-price shocks, the exact floor is min(4/4 + 1/2, 4) = 3/2. At the highest affordable quote h = 5/4, profit is 6(3/4) + 2(−13/4) = −2. Lower quotes earn less and higher quotes lose hedgers. The market freezes. The separate independent-label calculation yields net benefit 1 and a solvent quote h = 1. I checked both `Liquid` outcomes in Lean.

Either describe this as two examples sharing F and the cap and remove the single-economy claim throughout, or exhibit a consistent basket, price process and signal law. If the shocks are at a different date, explicitly model the link or state that the secondary inputs are exogenous and compatibility is unproved. Tie the grade count to n and derive edge and basis from the same modeled costs before claiming a joint witness. State the spot-price assumption pᵢ = θᵢs explicitly in 7.7. The current Lean existential also leaves the two numerical state prices and weights implicit in the proof.

### 2. Equality of the two thresholds does not imply joint participation

See `main.tex:856–875, 1080–1095, 1111–1137, 1303–1315, 1388–1392`, `MarketMaking.lean:125–127, 601–605, 696–703` and `Synthesis.lean:266–275`.

Theorem 6.2 correctly requires h < δ for informed orders. The weak inventory inequalities in Theorem 6.10(c) correctly identify when the cost formulas are exact, but the text and docstrings call them non-exclusion conditions. At λ = ν = 1, δ = 4, n = 2 and κₚ = 1, the diluted edge and joint floor are both 2. With net benefit 2, every h < 2 loses money. At h = 2 volume is 2, profit is 2 and only hedgers trade. Lean confirms liquidity and the nonexistence of a solvent joint quote.

The “only when” at lines 1128–1132 also fails. Keep these masses, δ and n, set ρ = 1/4, κₚ = 2, κ_f = 3 and b = 5/2. The cost comparison succeeds (7/2 < 5), the actual interval [5/2, 4) is nonempty, and this b transitions via exclusion. Both inventory bounds fail.

Keep the weak inequalities for threshold equality. For a solvent joint quote require strict inventory inequality and affordability of the joint floor. Describe the bounds as sufficient for reducing the interval test to the cost comparison. Delete the necessity claim. The fixed-benefit criterion in 6.10(b) is sound.

### 3. The proposed stopping rule can freeze trading

See `main.tex:1166–1192, 1388–1397, 1574–1576` and `MarketMaking.lean:821–831`.

Take λ = ν = 1, δ = 4, κ = 7/4, ρ = 2/5 < α = 1/2 and b = 14/5. The first n with δₙ ≤ κ is 3. Yet L₂ = 14/5 and L₃ = 59/20 > b, even though T₃ < T₂. At n = 2 the hedger-only h = 2 earns 1/2 on volume 2. At n = 3 net benefit is 8/5 < κ. Trading freezes on the step into the tail. Independent state enumeration and Lean evaluation reproduce the reversal.

Proposition 6.12(a) controls steps starting inside the tail. For κ > 0 and ρ > 0, minimize the exact Lₙ over sizes from 1 through the first size satisfying δₙ ≤ κ. An optimum occurs in this finite set and can precede its last element. Keep ρ > 0 explicit in the strict-growth and approach-from-below prose. At ρ = 0 the tail is flat. State a design objective and avoid implying that the first tail size is universally optimal.

### 4. Proposition 7.5 promises stronger formal coverage than its declaration exports

See `main.tex:1303–1317, 1432–1458, 1545`, `Synthesis.lean:272–291` and `verify.py:1290–1304`.

The paper takes any supporting M and preserves it after adding a grade. The Lean conclusion only supplies some M supporting the larger basket. It contains neither the initial margin as an argument nor a conclusion relating old and new margins. Python tests the original cap. The mathematical argument is sound. I independently compiled the stronger statement through Lean standard input using the existing proof from the threshold comparison onward. Quantify over M, assume the original `Supports` at M, and conclude the enlarged market’s `Supports` at M. Alternatively, label preservation of the same margin as a paper corollary and limit the formal correspondence claim to existence.

## R1 verification matrix

| R1 | Assessment | Evidence and exact replay |
|---|---|---|
| 1. Pricing domains | Resolved | 4.2, 4.4 and 4.5 match `NonStorable.lean:65–115, 166–240`. Equal endpoints at 1 allow q = 1/2 but fail the strict hypothesis. Constant 2 at F = 3/2 gives a sure 1/2 and lacks both endpoints. Closed-corridor attainment permits zero weights. |
| 2. Storage | Resolved for R1 | 4.1 and 4.8 separate reverse carry and weak pricing. Full survival at spot 2, R = F = 1 earns −1. The singleton [1,1] gives ratio 1. See the domain note below. |
| 3. Stress and suppliers | Resolved | 5.2 and 5.8–5.9 impose σ ≥ 0, nonempty pure-strategy play and η ≥ 0 for dominance. At N = 0, S₀ = 2, F = 1, Π = η = 0 the deviation tests are vacuous, outside the domain. Equality still permits universal default. |
| 4. Spread | Local result resolved | 6.2–6.3 match `joint_quote_iff` and `liquid_iff`. At λ = ν = 1, δ = κ = 2, b = 3, h = 2 gives volume 1 and profit 0 below A = 3. The downstream boundary language needs correction 2. |
| 5. Expiry | Resolved | 6.4 and `expiry_liquid_window` use actual liquidity, whole periods and conditional hazard. With δ = b = 2, ℓ = 4, a = 1/2 and equal masses, costs 4, 2, 1 give frozen, liquid, liquid. The cutoff is 1, inclusive. Faster arrivals preserve liquidity with other inputs fixed. |
| 6. Transition | Partial | 6.10 and the unconditional cost lemma pass the R1 example. Costs 4 and 5 give identical exact floors of 4 and no separating b. Correction 2 concerns the new interpretation. |
| 7. Limiting cost | Partial | 6.11–6.12 separate Tₙ and Lₙ. At ρ = 1/4, κ = 1, b = 7/4 the thresholds at n = 1, 3, 4 are 3, 7/4, 15/8. At ρ = 3/5, κ = 2 they fall from 4 to 16/5. The conclusion still needs correction 3. |
| 8. Dependence | Resolved for R1 | 6.5–6.8 separate labels from values and allow a fair observed marginal. The correlated (3,1,1,3)/8 law at δ = 4 gives directional edges 3 and basis 1. Independence supplies the geometric rate. |
| 9. Survivors | Resolved | 7.1–7.3 now include k and all default sets of size at most d. In the old stress-3 case at M = 15/4 and b = 13/8, gain is −1/4 and two residuals total 3/8 ≤ 1. The new stress 7/2 gives 11/8 > 1. A capital breach can mean an unfunded loss when G = 0. |
| 10. Synthesis | Partial | F = 11 still supports M = 4 but exceeds the cap 10. The frontier now explicitly takes F as given. Base and replacement prices are distinct, and linear clearing respects the cap exactly when A ≤ BK + cap. The new joint claim needs correction 1. |
| 11. Verification | Resolved | Section 10 distinguishes universal proofs from seeded assertions, finite searches and comparative statics. The run reproduces the counts. The expiry grid ends at 80, the Tₙ search at 79 and the witness uses 60 positive decrements. |

## Editorial and boundary checks

The motivation now distinguishes cash-index trading from physical delivery, preemption protection and rapid resale. The scarcity superlative is gone. The capped collateral model explicitly identifies the old extrapolation. At w = 1/2 and γσ = 2, the uncapped retained fraction vanishes while the capped one is 1/2.

Three local wording refinements remain. At `main.tex:574–575` use ϑF < S₀R for a carry loss, or restrict the survival fraction to [0,1]. The written algebra allows ϑ = 2, S₀ = 3, R = 1, F = 2, which earns 1. At lines 704 and 737 retain 5.5(b)(iii)’s positive wγ and positive retained fraction for strict superlinearity. At lines 999–1013 count the all-dear label vector instead of saying only one vector yields +δ at δ = 0. The signed formulas extend to negative δ, while their minimum-settlement interpretation requires δ ≥ 0 as in 6.5.

The tight witness has L₂ = 5/4 and (coverage, run, cap) = (4, 7/2, 4). At M = 4 the two stressed defaults exhaust capital 1, worst default gain is −1/2 and h = 1 earns zero on volume 8 with the stipulated independent-label inputs. A positive benefit decrement ε lowers the cap to 4 − 10ε. At σ = 2 and b = 8/5, cap = run = 7/2 and worst gain is zero, so strict dominance fails.

## Independent technical record

All commands ran inside the lane with the supplied environment, CPU only, under niceness 15. The reviewed `SHA256SUMS.txt` has SHA-256 `ba1b32b78f76d63e7b813f764df7be8b6e3b19cc65f5a9927caa72aa16c5efe1`.

* Lean 4.33.1 and Mathlib v4.33.1. Incremental `lake build` exited 0 with 8,712 jobs, zero warnings and zero errors.
* `audit.py` exited 0 via Python `runpy` with only the final log write intercepted. All 10,883 generated bytes matched the existing log. Six files, 71 theorems, zero forbidden hits, compilation problems, axiom failures or duplicate names, PASS (100%). A separate source scan and `lake env lean --stdin` query returned all 71 names in trace order, each with exactly `propext`, `Classical.choice` and `Quot.sound`.
* `python3 verify.py` exited 0 under Python 3.14.8 with 27,087 assertions, minimum 36 per name and zero failures. An in-memory replay instrumented all 136,576 executed Python division expressions in the script. Every result was a Fraction. The suite tests state payoffs, mixtures, subset losses, unilateral deviations, Boolean minima and profit/volume directly. Candidate grids include analytical points. I separately enumerated the indicated grade laws and checked affordability at the highest hedger quote. Profit increases up to that quote, jumping upward when informed orders exit, and a higher quote cannot trade solvently. Additional Lean examples ran through standard input with exit 0.
* All 47 numbered results (20 theorems, 23 propositions, three lemmas, one corollary) match the trace groups in order. Definition 7.1 was checked separately. All 71 module/name pairs occur exactly once in the source table and agree with the Lean and Python inventories. The PDF contains all result headings and identifiers. This is full identifier coverage, with statement-level qualifications in corrections 1 and 4. The five module counts are 14, 16, 14, 21 and 6 in paper order.
* `main.log` and the supplied PDF agree on 24 pages. Log and `pdftotext main.pdf -` checks found zero overfull horizontal or vertical boxes, undefined references or citations, double-question-mark placeholders or requested internal leak matches. All 22 citation keys match the bibliography. The release text files also passed the leak scan. Both existing logs retained their hashes. I did not retypeset the paper.
* `sha256sum -c SHA256SUMS.txt` passed 16/16. The manifest covers the exact release inventory apart from itself and the specified exclusions. The citation YAML parsed successfully. Title, author, affiliation, date, MIT software license and CC BY 4.0 manuscript license agree. README and citation counts reproduce. Their joint-witness descriptions share the scope issue above.

After correction, regenerate the PDF and checksums together and repeat the checks against that package.
