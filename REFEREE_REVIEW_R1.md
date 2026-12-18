# Independent referee report, round 1

**Making Compute Liquid — Cheapest-to-Deliver GPU Futures, Non-Storable Pricing Corridors, and Run-Proof Clearing**

Verdict: REQUEST_CHANGES
Blockers: 11

## Assessment

The Lean library builds cleanly. The proofs of the CTD selection rule, the option bounds, the delivery game and the conditional margin frontier have real mathematical content. The main publication problem is how the manuscript interprets the proved statements. In particular, a pooled contract can trade profitably at a spread that excludes informed orders. The paper's own definition of liquidity allows this outcome. It overturns several design prescriptions, including the claimed impossibility below the limiting cost. The explicit margin witness survives the audit.

I count one blocker per distinct correction below, grouping repeated occurrences. Paths for Lean modules are relative to `LiquidComputeDerivatives/`. All numerical counterexamples use the paper's own payoff rules. I evaluated the quote, expiry, pooling and margin examples independently with exact fractions.

## Required corrections

### 1. Restore the domain of the pricing corridors

`main.tex:118–122, 372–387, 408–429, 436–441`. Compare `NonStorable.lean:82–84, 116–117, 167–170, 194–197, 237–242`.

Theorem 4.2(c) omits `hmv` from `forward_corridor_exact`. The strict endpoint inequality in (b) is local to that item. At lower bound = upper bound = F = 1, the convex representation holds with q = 1/2 while the strict interval is empty. The proof divides by zero. The introduction also drops attainability of both endpoints from `forward_noArb_iff`. If the only spot is 2 in [1,3], F = 3/2 is interior and buying the forward earns 1/2 for sure.

Require distinct endpoints in (c) and carry the endpoint hypothesis into the summary of (b). Keep the weak expectation bound in (a). State explicitly that 4.4(c) takes F in the closed corridor, as `call_corridor_attained` does. The two-endpoint mixture used in the proof needs this. Carry the bounded spot, distinct endpoints, strike interval and F = E[S] into 4.5. The resulting attainment claims concern existence of a distribution, with zero weights allowed. They do not certify absence of arbitrage on every fixed state space.

### 2. Remove the universal arbitrage claim about storage

`main.tex:347–363, 484–501`, Proposition 4.8 and its interpretation. Compare `NonStorable.lean:41–62, 388–406`.

The ratio bound is correct. The claim that its lower endpoint would be an arbitrage for **any** storable good has the carry direction wrong. With full survival, gross rate 1, spot 2 and forward 1, buying and storing earns −1. A market with no spot borrowing or short sales and deterministic terminal spot 1 offers no profitable reverse trade. Storability alone does not create that trade. Even the degenerate interval [1,1] is allowed in 4.8.

Delete the universal claim or specify a strictly positive price gap and the separate reverse-carry assumptions and payoffs. Distinguish attaining F at the lower bound in a weak pricing model from 4.2(b), where that price admits arbitrage if both distinct endpoints are possible.

### 3. State the stress and supplier domains before using them

`main.tex:161–164, 558–569, 675–718`. Compare `Clearing.lean:116–118, 334–335, 356–358, 384–387, 413–415, 432–435`.

Theorem 5.2(b) needs σ ≥ 0 to use both endpoint shocks. Theorems 5.9 and 5.10 require a nonempty supplier type. The first explicit N ≥ 1 in the synthesis at line 934 comes too late. With no suppliers the two constant profiles coincide, every deviation condition is vacuous and both are Nash for every penalty. For example S₀ = 2, F = 1 and Π = 0 contradict the stated necessity in 5.9(a). The same empty game invalidates the necessity of the strict bound in 5.10 with η = 0.

Specify nonnegative stress radii, integer counts and a positive supplier count for the game. Identify the Boolean profiles as pure strategies. The two weak endpoints in 5.9 and the strict inequality in 5.10 are correct on that domain. Preserve the strict excess when describing the cascade increment at lines 722–723.

### 4. Correct the two-group spread argument

`main.tex:758–785`, Theorems 6.2–6.3. Compare `MarketMaking.lean:23–32, 84–86, 105–155`.

Write A = αδ + κ. A solvent quote serving **both** groups exists exactly when A ≤ b **and** A < δ. The proof claims A ≤ b suffices for that kind of quote and uses h = b when A ≥ δ. Such a quote excludes the informed. With λ = ν = 1, δ = κ = 2 and b = 3, A = 3 and no h < 2 can break even. At h = 2 the hedger trades, volume is 1 and profit is zero, even though h < A. This also refutes an unconditional reading of the spread floor at lines 769–770.

Confine the floor to joint participation. Follow the case split in `liquid_iff`. When δ ≤ A ≤ b, use h = b explicitly as a hedger-only quote. Keep the displayed disjunction in 6.3. It is correct.

### 5. The expiry cutoff can be wrong even when the market freezes at expiry

`main.tex:795–814, 1067–1068`, Proposition 6.4. Compare `MarketMaking.lean:180–186` and `verify.py:771–780`.

`expiry_liquidity_window` proves a cutoff for h₀ + κ(τ) ≤ b. Neither that statement nor its Python test uses `Liquid`. Let λ = ν = 1, δ = b = 2, h₀ = 1, ℓ = 4 and a = 1/2. At τ = 0, 1, 2 costs are 4, 2, 1. The displayed test first succeeds at τ = 2. Actual trading is already feasible at τ = 1 by h = 2 with positive volume and zero profit. The market is frozen at τ = 0 as claimed in the premise of the interpretation.

Add b < δ when identifying this cutoff with actual liquidity for h₀ = αδ, or use κ(τ) ≤ b when b ≥ δ. Specify integer periods, the arrival hazard conditional on still being unmatched, and that τ = τ* is on the liquid side. Restrict the statement about thinner markets to a specified change in the arrival process with other parameters fixed.

### 6. Comparing two costs does not establish the existence of a transition interval

`main.tex:56–60, 873–903`, Theorem 6.8. Compare `MarketMaking.lean:464–478` and `verify.py:859–874`.

Part (b) requires b < δ. Thus under its pooled inventory restriction a nonempty interval of admissible benefits requires

    T_n(κ_p) < min(δ, αδ + κ_f).

The discussion at lines 899–903 uses only the second upper bound. Take λ = ν = 1, δ = 4, n = 2, ρ = 1, κ_p = 1 and κ_f = 3. The pooled inventory restriction holds with equality. The two costs are 4 and 5, so (c)'s comparison passes. No b < 4 can pay 4. Even without the restriction on b, both actual thresholds are 4 because the fragmented market admits exclusion. There is no transition interval. At a fixed b even a nonempty interval is insufficient unless b belongs to it.

Correct the abstract, interpretation and Lean docstring to distinguish cost reduction, interval existence and actual transition. Part (c)'s algebra is valid generally, but `standardization_pooling` packages it under `hb` and `hreg`. Extract the comparison as an unconditional lemma or give (c) the same hypotheses and adjust the traceability claim. A direct algebraic proof in the paper alone does not give an unrestricted Lean declaration.

### 7. The limiting cost is not a lower bound on actual liquidity

`main.tex:905–925, 1061–1068, 1085–1088, 1219–1223`, Theorem 6.9. Compare `MarketMaking.lean:105–107, 398–404, 436–438, 507–509` and `verify.py:876–885`.

The theorem correctly describes T_n. From `liquid_iff`, the exact gross benefit threshold for the pooled contract is

    L_n = ρ(δ − δ_n) + min(αδ_n + κ, max(δ_n, κ)).

For λ = ν = 1, δ = 4, ρ = 1/4, κ = 1, n = 3, take b = 7/4. Here δ_n = 1, the net benefit is 1, and h = 1 serves hedgers at zero profit. Yet b < ρδ + κ = 2 and T₃ = 9/4. The single-grade market is frozen. At n = 4 the true threshold rises to 15/8 and the same market freezes again. Thus adding a grade can hurt despite ρ < α. Conversely with δ = 4, α = 1/2, ρ = 3/5 and κ = 2, L₁ = 4 and L₂ = 16/5. Pooling can help despite ρ > α.

Replace the global impossibility and optimal-breadth claims with statements about affordability of T_n, or prove them for the actual threshold where warranted. The caveat in Section 9 already recognizes the logical problem. Apply it throughout. For fixed positive κ the small-cost hypothesis eventually fails as δ_n tends to zero. It cannot justify an unrestricted limit argument. Add regression tests using the actual profit and volume predicates.

### 8. Independence is unnecessary for the one-for-one identity

`main.tex:818–842, 859–861, 1076–1079`. Compare `MarketMaking.lean:48–55, 272–273, 298–302, 369–371`.

The limitation says the identity linking lost edge and expected basis is specific to independent symmetric shocks. Keep fair binary marginals and allow dependence. Let p be the probability that every grade is dear. The minimum has mean −δ + 2δp. Given a particular dear grade, the all-dear probability is 2p. Given a cheap grade it is zero. Each directional edge is therefore 2δp, and expected basis is δ − 2δp. For two grades with joint probabilities (3/8, 1/8, 1/8, 3/8) in the order (++,+−,−+,−−), the shocks are correlated and the identity still holds with edge 3δ/4 and basis δ/4.

Remove the necessity claim. Independence supplies p = 2⁻ⁿ and the geometric rate. Distinguish the Boolean signal from the numerical shock if allowing δ = 0 in Lemma 6.5. The numerical events then coincide.

### 9. The frontier leaves survivor exposure undetermined

`main.tex:535–556, 937–942, 965–977` and `Synthesis.lean:76–85, 126–134`, Theorem 7.3.

`Market.Supports` sets the defaulter contribution to zero and requires zero uncovered stress loss. It has no CCP capital or survivor fund parameter. In Section 5 positive uncovered loss can stop at CCP capital. The last sentence of 7.3 and its Lean docstring give a stronger conclusion than the displayed equivalence.

Use Proposition 7.4's parameters with b = 13/8. Then M_cap = 15/4 < 4 = M_cov. At M = 15/4 the worst default gain is −1/4 and h = 1 has volume 8 and profit zero. The residual is 3/16 per stressed contract. With k = 1 even two such losses are covered without any survivor payment. The frontier fails, delivery is dominant and trading remains possible.

Replace the survivor alternative with a positive residual beyond the defaulter’s posted resources. If actual survivor exposure is intended, incorporate the capital and default-set test of Section 5 and prove the modified frontier.

### 10. Narrow the four-block feasibility claim

`main.tex:60–61, 139–141, 367–370, 448–465, 929–943, 1017–1032, 1214–1223`. Compare `Synthesis.lean:24–54, 72–85, 92–124, 131–140, 223–229`.

The master equivalence takes F as an input. It enforces neither an expiry CTD price nor consistency with a bounded spot distribution or calibrated grades. The calibrated-corridor proposition is a separate result. For instance, changing only F from 6 to 11 in the witness preserves regularity, coverage and liquidity and relaxes the run requirement. M = 4 still supports the market by Definition 7.1, although F exceeds the cap 10 and cannot be the mean of any spot bounded by 10. Likewise, the linear scarcity model alone gives no upper bound on A − BK. The game caps the base spot, allowing the post-impact spot to exceed that cap.

Describe the result as conditional feasibility of three constraints at a supplied contract price. State which pricing and calibration conditions are externally imposed. Clarify the cap on the base spot versus the replacement price and when the linear scarcity model is compatible with the corridor. If claiming joint existence, include the missing compatibility predicates and prove a joint witness. Keep both frontier inequalities with their distinct boundary conventions.

### 11. Correct the scope of the independent verification claim

`main.tex:62–63, 142–146, 1094–1108` and `verify.py:2–7, 538, 549, 613, 777–780, 839, 883–885, 952–988, 995–1004`.

The suite performs genuine exact arithmetic on examples. It cannot independently re-derive every quantified theorem by brute force. For instance, the expiry grid stops at 399, the basket search at 79 and the witness test samples 60 positive decrements. Some checks under a theorem name concern additional comparative statics. The total counts calls to `check`, including multiple assertions on one instance. Four random branch selections use floating-point probabilities, so the script's absolute statement about floating point is also inaccurate. The economic payoff comparisons inspected use integers and fractions.

Describe the suite as seeded exact-rational tests of instances associated with all 67 declarations. Attribute universal proof to Lean and distinguish proved results from informal implications. Qualify the floating-point statement or use integer draws for branch selection. Retain the reported counts only for a run that reproduces them.

## Independent verification record

The reviewed `SHA256SUMS.txt` itself has SHA-256 `3392371b8d9bd4b797cc9e708021219f82900b19b0e32d853983c8f425e9d614`. The checks used the supplied environment, CPU only, at niceness 15. I preserved the workspace's pre-existing logs.

- Lean reported version 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Lake pins Mathlib v4.33.1. `lake build` exited 0 with `Build completed successfully (8712 jobs).` There were zero warnings and zero errors. This was an incremental build. The audit also ran the compiler separately on the root and all five source modules.
- `audit.py` always writes `lean_check.log`. To honor the single-file write constraint I executed the script as `__main__` via Python `runpy`, intercepting only its final `Path.write_text` in memory. The entire generated log equaled the existing log byte for byte. The script exited 0. Its summary was

```text
SUMMARY: files=6 theorems=67 forbidden_hits=0 compile_problems=0 axiom_failures=0 duplicate_names=0 count_in_range=True -> PASS (100%)
```

- I independently searched the complete project Lean tree outside `.lake/`. Six files, 67 distinct theorems, zero additional lemmas, and zero hits for the specified placeholders, trust escapes, extern declarations, `implemented_by` or `sorryAx`. An independent `lake env lean --stdin` run generated from the source declarations returned 67 results in order. All 67 had exactly `propext`, `Classical.choice`, `Quot.sound`. I found no inconsistent premise set used to manufacture a substantive conclusion and no disguised assumption of a main result. The count includes short auxiliary facts and algebraic identities. It should not be read as a count of equally deep economic contributions.
- `python3 verify.py` exited 0. All 67 test labels matched the Lean names. The smallest group contained 36 assertions. The final output was

```text
theorems covered: 67   total checks: 18079   failures: 0
ALL CHECKS PASSED
```

### Statement and proof review

The trace table at `main.tex:1127–1197` has 67 module/name pairs, each correct character for character and used once. Its 44 named groups match the source labels and result types in order. The PDF text contains all 44 result headings and all 67 identifiers. These are 20 theorems, 19 propositions, four lemmas and one corollary, plus Definition 7.1 checked separately. The following records the mathematical comparison, subject to the corrections above.

| Paper and module | Coverage and boundary checks |
|---|---|
| 3.1–3.4, `Fungibility.lean:38–130` | Finite minimum, weighted lower bound, positive support including ties, both expiry quantifiers, basket inclusion, strict insertion and zero option value agree. The expiry interpretation uses the stated common valuation of delivery. |
| 3.5–3.10, `Fungibility.lean:136–316` | Evaluations at 1 and 2 identify slope and friction. Positive price preserves ordering. The hedge uses positive denominators. The switch is pairwise with a tie at the reference. The ±e Boolean witness attains 2e for arbitrary e ≥ 0. The miscalibration bound uses s ≥ e in the correct direction. |
| 4.1–4.5, `NonStorable.lean:41–271` | Positive survival yields an explicit profit-one witness. Strict no-arbitrage uses both endpoint states. The call hedge has the right sign in all three portfolios. The three-mass construction separates coincident bounds before dividing by their difference. Parity gives the put bound. |
| 4.6–4.10, `NonStorable.lean:277–464` | The supply cases, strict scarcity indicator, zero expansion, finite differences and ratio equality agree. The marginal statement is a right derivative at atoms. Physical/cash spreads give the stated asymmetric signs. Calendar prices use a product law that may assign zero mass. |
| 5.1–5.6, `Clearing.lean:47–302` | Conservation and seniority follow from sequential truncation. Nonnegative summands control arbitrary subsets. The proof constructs a set of exactly d defaults. Only the solvency version permits d = 0. Survivor contributions require a positive sum. Wrong-way coverage fails at the critical product 1 for positive exposure. The minimal passing posting tests haircut necessity. |
| 5.7–5.10, `Clearing.lean:309–436` | A collectible penalty equal to margin suffices at the cap. Other defaults exclude the deviator. The all-default profile attains the worst case. At penalty equality universal default remains a best response profile. Strict dominance yields the unique pure equilibrium. |
| 6.1–6.4, `MarketMaking.lean:71–209` | The Bayes ratios simplify with denominator 1/2. The two participation tests differ at equality. The full liquidity disjunction and the geometric cutoff as a scalar inequality are sound. |
| 6.5–6.9, `MarketMaking.lean:212–532` | Minimum settlement is proved from the Boolean model. A coordinate flip counts half the states. The unique all-dear vector gives the conditional means and expected basis. The small-cost converse includes equality. Strict monotonicity of T_n vanishes at ρ = α. The limiting inequality for T_n is strict. |
| 7.1–7.6, `Synthesis.lean:72–240` | The definition expands to three independent constraints. The interval and its nonemptiness have the correct open run boundary and closed cap. Pool expansion uses only sufficiency at the new size. The separate calibrated result reduces each cost to s and then applies the expectation bound. |

**Independent witness check.** With the stated parameters, α = 1/4, δ₂ = 2, basis = 2 and T₂ = 5/4. At b = 33/20 the coverage, run and upper thresholds are respectively 4, 7/2 and 4. At M = 4 the uncovered loss is zero and the largest default gain is −1/2. The net benefit after funding and basis is 1. At h = 1 the two masses 6 and 2 yield volume 8 and profit 6(1 − 1/2) + 2(1 − 2 − 1/2) = 0. Every positive benefit decrement ε lowers the cap to 4 − 10ε. As a separate strict-boundary check, change σ to 2 and b to 8/5. The cap and run threshold then coincide at 7/2. Coverage passes and trading breaks even, but worst default gain is zero and there is no supporting margin.

**Python independence.** The suite samples mixes, compares state payoffs to bounds, explicitly checks distribution masses and moments, simulates sequential absorption, enumerates default subsets and compares unilateral deviations using unnormalized payoffs. It enumerates Boolean shocks, computes minima directly, and tests quote volume and profit. The quote grid includes the predicted floor as well as b, δ, κ and neighboring points. It evaluates payoffs directly at the candidate quotes. The seeded market generator includes a regularity constraint and the witness fields match the Lean constants. These are useful independent tests within the limits in finding 11.

### Bibliography, production and scope

- All 22 bibliography keys are cited, with no missing keys. I checked the works in `main.tex:1227–1297` against publication and bibliographic records. I found no fictitious reference or material author, title, year, venue or pagination error. In particular the journal version of [Cont](https://spiral.imperial.ac.uk/entities/publication/f81adaeb-141c-4f90-9214-0a7caddd049a), the [Pirrong series number](https://www.isda.org/a/omDDE/isdadiscussion-ccp-pirrong.pdf), the quality-option references [Gay and Manaster](https://www.sciencedirect.com/science/article/pii/0304405X84900047) and [Kane and Marcus](https://onlinelibrary.wiley.com/doi/10.1002/fut.3990060206), and the [Lean conference chapter](https://link.springer.com/chapter/10.1007/978-3-030-79876-5_37) check out.
- `main.log` and `main.pdf` both indicate 19 pages. Zero overfull horizontal or vertical boxes, undefined references, undefined citations or double-question-mark placeholders. I inspected the existing log and extracted PDF text without retypesetting. The requested leak expression gave zero matches in PDF text and project sources and documentation. Expanded local-path and host checks found no release leak.
- `sha256sum -c SHA256SUMS.txt` passed for 16 of 16 files. The manifest exactly covers the release inventory apart from itself. Dependency caches, Python caches, local environment, logs and referee reports are excluded. `README.md` has the correct file counts, reproduction commands and headline run totals. `CITATION.cff` parses as YAML and agrees on attribution, title and date. `LICENSE` and the citation metadata agree on CC BY 4.0 for the paper and MIT for the software.
- The work is confined to rental futures, conversion and delivery, non-storable pricing, default waterfalls, supplier incentives and secondary liquidity. I found no hardware investment or depreciation model, procurement brokerage or SLA allocation model, or equity-market monoculture analysis. This is a content check against the specified boundaries. I did not inspect sibling workspaces.

### Additional editorial advice

Qualify the market motivation at `main.tex:41–43, 68–75`. An [exchange operator announcement](https://perpetuals.com/perpetuals-com-and-compute-desk-bring-benchmark-settled-gpu-compute-futures-to-an-eu-regulated-trading-venue.html) reports December 2026 trading in cash-settled GPU rental index contracts. [CME's product description](https://www.cmegroup.com/markets/energy/power/compute-futures.html) also distinguishes rental indices. These examples do not establish physical deliverability, market depth or rapid resale. Specify which of those properties motivates the paper and support or remove the scarcity superlative.

At `main.tex:612–638` identify the linear collateral specification as a stress extrapolation. With 0 < w < 1 its critical point requires γσ = 1/w > 1. If collateral losses are capped at 100%, the cash share remains and the singularity disappears. The Lean algebra is valid for the stated linear model.

After correction, regenerate the paper and manifest together, repeat the build, axiom, numerical and PDF checks, and recheck the counterexamples above against the corrected economic interpretations.
