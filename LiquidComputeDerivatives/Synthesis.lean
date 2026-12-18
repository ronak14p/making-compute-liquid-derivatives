import LiquidComputeDerivatives.Fungibility
import LiquidComputeDerivatives.NonStorable
import LiquidComputeDerivatives.Clearing
import LiquidComputeDerivatives.MarketMaking

/-!
# Unified compute-liquidity synthesis

The four building blocks interact through one instrument: the per-contract margin `M`.
Margin must be large enough that the simultaneous default of any `d` members is absorbed
by the defaulters' margin (after wrong-way collateral losses) and the clearinghouse's own
capital `k`, and to make delivery strictly dominant for every supplier at every base spot
price up to the cap; but margin is costly to fund, and its funding cost `φ M` is subtracted
from the hedging benefit that must reach the exact liquidity threshold of the pooled
contract.  This file proves the exact feasibility interval and frontier, the trilemma that
holds when the frontier fails, sharpness through explicit rational witnesses, a sufficient
condition under which pooling expands the frontier, and the calibrated-corridor synthesis.

The contract price `F`, the spot cap `v` and the stress shock `σ` are *inputs* of `Market`:
the frontier is a conditional feasibility statement at a supplied contract price and does
not by itself assert that this price is arbitrage-free or that the basket is calibrated.
`joint_liquidity_witness` exhibits a single two-grade, four-state economy in which the
calibrated grade spot prices, the CTD expiry settlement price, the arbitrage-free forward
price `F`, the maximum stress move `σ`, the diluted insider edge, the expected basis, and
tight `Supports` feasibility all hold simultaneously from the same modeled costs.
-/

namespace LiquidComputeDerivatives

open Finset

/-- Parameters of a standardized compute futures market. -/
structure Market where
  /-- stress price shock per contract -/
  σ : ℝ
  /-- share of margin posted in compute-correlated collateral -/
  w : ℝ
  /-- loss rate of that collateral in the default state -/
  β : ℝ
  /-- clearinghouse capital standing ahead of the survivors' guaranty fund -/
  k : ℝ
  /-- number of simultaneous member defaults the design must cover -/
  d : ℕ
  /-- cap on the base spot price, reached when cluster capacity binds -/
  v : ℝ
  /-- contract (futures) price, taken as given -/
  F : ℝ
  /-- supplier franchise value lost on default -/
  V : ℝ
  /-- replacement-cost markup above the base spot price, per other defaulting supplier -/
  η : ℝ
  /-- uninformed hedger mass per grade -/
  lam : ℝ
  /-- informed trader mass per grade -/
  inf : ℝ
  /-- single-grade informed edge -/
  δ : ℝ
  /-- perishable-inventory cost per trade -/
  c : ℝ
  /-- hedging benefit per trade -/
  b : ℝ
  /-- hedgers' basis aversion -/
  ρ : ℝ
  /-- funding cost per unit of margin -/
  φ : ℝ
  /-- number of grades pooled into the CTD-settled contract -/
  n : ℕ

namespace Market

/-- Margin needed for Cover-`d` protection of the survivors after wrong-way collateral
losses, net of the clearinghouse capital `k` spread over `d` defaulters. -/
noncomputable def coverReq (μ : Market) : ℝ := (μ.σ - μ.k / μ.d) / (1 - μ.w * μ.β)

/-- Margin that must be strictly exceeded for delivery to be dominant with `N` suppliers. -/
noncomputable def runReq (μ : Market) (N : ℕ) : ℝ := μ.v - μ.F - μ.V + μ.η * ((N : ℝ) - 1)

/-- Exact gross-benefit threshold of the pooled contract (spread or exclusion pricing,
inventory, basis) before margin funding. -/
noncomputable def cost (μ : Market) : ℝ :=
  pooledThreshold (advShare μ.lam μ.inf) μ.ρ μ.δ μ.c μ.n

/-- Largest margin whose funding cost hedgers can still afford. -/
noncomputable def marginCap (μ : Market) : ℝ := (μ.b - μ.cost) / μ.φ

/-- Standing regularity conditions. -/
def Regular (μ : Market) : Prop :=
  μ.w * μ.β < 1 ∧ 0 ≤ μ.η ∧ 0 < μ.lam ∧ 0 < μ.inf ∧ 0 < μ.δ ∧ 0 ≤ μ.c ∧ 0 < μ.φ ∧
    1 ≤ μ.n ∧ 0 ≤ μ.k ∧ 1 ≤ μ.d

/-- The margin level `M` supports a liquid, default-free market with member set `ι` (with
member guaranty-fund contributions consolidated into `M`, i.e., `g = 0`):
(i) whenever at most `d` members default at the stress loss, the loss left after their
wrong-way-impaired margin is absorbed by the clearinghouse capital `k`, so no residual
reaches survivor resources or an unfunded shortfall; (ii) delivering is strictly dominant
for every supplier at every base spot price up to the cap; and (iii) the pooled CTD-settled
contract is liquid net of the margin funding cost. -/
def Supports (μ : Market) (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℝ) : Prop :=
  (∀ D : Finset ι, D.card ≤ μ.d →
      residual (fun _ => μ.σ) (fun _ => M * (1 - μ.w * μ.β)) (fun _ => 0) D ≤ μ.k) ∧
    (∀ S₀ : ℝ, S₀ ≤ μ.v → ∀ (prof : ι → Bool) (i : ι),
      defaultGain S₀ μ.η μ.F (M + μ.V) prof i < 0) ∧
    Liquid (μ.n * μ.lam) (μ.n * μ.inf) (poolEdge μ.δ μ.n) μ.c
      ((μ.b - μ.φ * M) - μ.ρ * poolBasis μ.δ μ.n)

end Market

/-- **Feasible margin interval, condition by condition.** At a supplied contract price:
survivor protection under any `d` simultaneous defaults holds if and only if the margin
reaches the coverage requirement; delivery is strictly dominant at every base spot price up
to the cap if and only if the margin strictly exceeds the run-proof requirement; the pooled
contract is liquid net of margin funding if and only if the margin does not exceed the
hedgers' margin cap.  Hence a margin level supports the market if and only if it lies in
`[coverReq, marginCap]` and strictly above `runReq`. -/
theorem design_margin_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Market} (hμ : μ.Regular) (hd : μ.d ≤ Fintype.card ι) (M : ℝ) :
    ((∀ D : Finset ι, D.card ≤ μ.d →
          residual (fun _ => μ.σ) (fun _ => M * (1 - μ.w * μ.β)) (fun _ => 0) D ≤ μ.k) ↔
        μ.coverReq ≤ M) ∧
      ((∀ S₀ : ℝ, S₀ ≤ μ.v → ∀ (prof : ι → Bool) (i : ι),
          defaultGain S₀ μ.η μ.F (M + μ.V) prof i < 0) ↔
        μ.runReq (Fintype.card ι) < M) ∧
      (Liquid (μ.n * μ.lam) (μ.n * μ.inf) (poolEdge μ.δ μ.n) μ.c
          ((μ.b - μ.φ * M) - μ.ρ * poolBasis μ.δ μ.n) ↔ M ≤ μ.marginCap) ∧
      (μ.Supports ι M ↔
        μ.coverReq ≤ M ∧ μ.runReq (Fintype.card ι) < M ∧ M ≤ μ.marginCap) := by
  obtain ⟨hwβ, hη, hlam, hinf, hδ, hc, hφ, hn, hk, hd1⟩ := hμ
  have hpos : 0 < 1 - μ.w * μ.β := by linarith
  have h1 : (∀ D : Finset ι, D.card ≤ μ.d →
      residual (fun _ => μ.σ) (fun _ => M * (1 - μ.w * μ.β)) (fun _ => 0) D ≤ μ.k) ↔
      μ.coverReq ≤ M := by
    refine (cover_d_zero_contagion_iff (ι := ι) (by omega) hd hk).trans ?_
    unfold Market.coverReq
    rw [div_le_iff₀ hpos]
    constructor <;> intro h <;> linarith
  have h2 : (∀ S₀ : ℝ, S₀ ≤ μ.v → ∀ (prof : ι → Bool) (i : ι),
      defaultGain S₀ μ.η μ.F (M + μ.V) prof i < 0) ↔ μ.runReq (Fintype.card ι) < M := by
    unfold Market.runReq
    constructor
    · intro h
      have := (run_proof_iff (ι := ι) hη).mp (h μ.v le_rfl)
      linarith
    · intro h S₀ hS
      apply (run_proof_iff (ι := ι) hη).mpr
      linarith
  have h3 : Liquid (μ.n * μ.lam) (μ.n * μ.inf) (poolEdge μ.δ μ.n) μ.c
      ((μ.b - μ.φ * M) - μ.ρ * poolBasis μ.δ μ.n) ↔ M ≤ μ.marginCap := by
    rw [(pooled_liquid_iff_exact (b := μ.b - μ.φ * M) (ρ := μ.ρ) hn hlam hinf hδ hc).1]
    unfold Market.marginCap Market.cost
    rw [le_div_iff₀ hφ]
    constructor <;> intro h <;> linarith
  refine ⟨h1, h2, h3, ?_⟩
  unfold Market.Supports
  rw [h1, h2, h3]

/-- **Compute-liquidity frontier and trilemma (master theorem).** At a supplied contract
price, a margin level that makes the standardized CTD-settled market simultaneously
Cover-`d` safe for survivors, run-proof and liquid exists if and only if the hedgers' margin
cap weakly exceeds the coverage requirement and strictly exceeds the run-proof requirement.
When the frontier is violated, every margin level fails in at least one of three named ways:
some set of at most `d` defaulters leaves a residual loss strictly exceeding the
clearinghouse capital `k` (reaching survivor guaranty resources or an unfunded shortfall),
or universal default is a pure-strategy equilibrium of the delivery game at the cap price,
or the market is not liquid. -/
theorem compute_liquidity_frontier {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Market} (hμ : μ.Regular) (hd : μ.d ≤ Fintype.card ι) :
    ((∃ M : ℝ, μ.Supports ι M) ↔
        μ.coverReq ≤ μ.marginCap ∧ μ.runReq (Fintype.card ι) < μ.marginCap) ∧
      (¬ (μ.coverReq ≤ μ.marginCap ∧ μ.runReq (Fintype.card ι) < μ.marginCap) →
        ∀ M : ℝ,
          (∃ D : Finset ι, D.card ≤ μ.d ∧
              μ.k < residual (fun _ => μ.σ) (fun _ => M * (1 - μ.w * μ.β)) (fun _ => 0) D) ∨
            IsDeliveryNash μ.v μ.η μ.F (M + μ.V) (fun _ : ι => true) ∨
            ¬ Liquid (μ.n * μ.lam) (μ.n * μ.inf) (poolEdge μ.δ μ.n) μ.c
              ((μ.b - μ.φ * M) - μ.ρ * poolBasis μ.δ μ.n)) := by
  refine ⟨⟨?_, ?_⟩, fun hfail M => ?_⟩
  · rintro ⟨M, hM⟩
    obtain ⟨h1, h2, h3⟩ := (design_margin_iff hμ hd M).2.2.2.mp hM
    exact ⟨le_trans h1 h3, lt_of_lt_of_le h2 h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨μ.marginCap, (design_margin_iff hμ hd _).2.2.2.mpr ⟨h1, h2, le_rfl⟩⟩
  · obtain ⟨h1, -, h3, -⟩ := design_margin_iff (ι := ι) hμ hd M
    by_cases hc1 : μ.coverReq ≤ M
    · by_cases hc2 : μ.runReq (Fintype.card ι) < M
      · right
        right
        rw [h3]
        intro hc3
        exact hfail ⟨le_trans hc1 hc3, lt_of_lt_of_le hc2 hc3⟩
      · right
        left
        rw [(delivery_game_equilibria (ι := ι)).2.1]
        unfold Market.runReq at hc2
        push Not at hc2
        linarith
    · left
      rw [← h1] at hc1
      push Not at hc1
      exact hc1

/-- The explicit rational market used to show that the frontier is tight. -/
noncomputable def witnessMarket (b : ℝ) : Market where
  σ := 7 / 2
  w := 1 / 2
  β := 1 / 2
  k := 1
  d := 2
  v := 10
  F := 6
  V := 1
  η := 1 / 2
  lam := 3
  inf := 1
  δ := 4
  c := 1 / 2
  b := b
  ρ := 1 / 8
  φ := 1 / 10
  n := 2

/-- **Sharpness of the frontier.** In the explicit rational market with two members,
Cover-2 protection and hedging benefit `33/20`, the frontier binds with equality: the unique
supporting margin is `M = 4`, and for every `ε > 0` the market with benefit `33/20 - ε`
has no supporting margin at all. -/
theorem frontier_tight_witness :
    (∀ M : ℝ, (witnessMarket (33 / 20)).Supports (Fin 2) M ↔ M = 4) ∧
      ∀ ε : ℝ, 0 < ε → ¬ ∃ M : ℝ, (witnessMarket (33 / 20 - ε)).Supports (Fin 2) M := by
  have hreg : ∀ b : ℝ, (witnessMarket b).Regular := by
    intro b
    unfold Market.Regular witnessMarket
    norm_num
  have hdw : ∀ b : ℝ, (witnessMarket b).d ≤ Fintype.card (Fin 2) := by
    intro b
    unfold witnessMarket
    simp
  have hcover : ∀ b : ℝ, (witnessMarket b).coverReq = 4 := by
    intro b
    unfold Market.coverReq witnessMarket
    norm_num
  have hrun : ∀ b : ℝ, (witnessMarket b).runReq (Fintype.card (Fin 2)) = 7 / 2 := by
    intro b
    unfold Market.runReq witnessMarket
    simp
    norm_num
  have hcost : ∀ b : ℝ, (witnessMarket b).cost = 5 / 4 := by
    intro b
    unfold Market.cost witnessMarket pooledThreshold exactFloor advShare poolEdge poolBasis
    norm_num [min_def, max_def]
  have hcap : ∀ b : ℝ, (witnessMarket b).marginCap = (b - 5 / 4) * 10 := by
    intro b
    unfold Market.marginCap
    rw [hcost]
    show (b - 5 / 4) / (1 / 10) = (b - 5 / 4) * 10
    ring
  constructor
  · intro M
    rw [(design_margin_iff (hreg _) (hdw _) M).2.2.2, hcover, hrun, hcap]
    constructor
    · rintro ⟨h1, -, h3⟩
      norm_num at h3
      linarith
    · rintro rfl
      norm_num
  · intro ε hε
    rw [(compute_liquidity_frontier (hreg _) (hdw _)).1, hcover, hcap]
    rintro ⟨h1, -⟩
    linarith

/-- **Pooling expands the frontier (margin preservation and existence).** Suppose basis
aversion does not exceed the informed share (`ρ ≤ α`) and, at the current basket size, the
threshold-equality bound `c ≤ (1 - α) · 2δ/2ⁿ` holds (`L_n = T_n`).  Then every margin level
`M` that supports the market at `n` grades continues to support the market at `n + 1`
grades; in particular, any market on the feasible side of the frontier remains supportable
after one more grade is added to the CTD basket.  Without the threshold-equality hypothesis
the conclusion can fail (`pooled_threshold_tail`, `pooling_exclusion_witness`). -/
theorem pooling_expands_frontier {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Market} (hμ : μ.Regular) (hd : μ.d ≤ Fintype.card ι)
    (hρα : μ.ρ ≤ advShare μ.lam μ.inf)
    (hreg : μ.c ≤ (1 - advShare μ.lam μ.inf) * poolEdge μ.δ μ.n) :
    (∀ M : ℝ, μ.Supports ι M → ({ μ with n := μ.n + 1 } : Market).Supports ι M) ∧
      ((μ.coverReq ≤ μ.marginCap ∧ μ.runReq (Fintype.card ι) < μ.marginCap) →
        ∃ M : ℝ, ({ μ with n := μ.n + 1 } : Market).Supports ι M) := by
  have hpres : ∀ M : ℝ, μ.Supports ι M → ({ μ with n := μ.n + 1 } : Market).Supports ι M := by
    intro M hM
    obtain ⟨-, -, hlam, hinf, hδ, hc, -, hn, -, -⟩ := hμ
    obtain ⟨h1, h2, h3⟩ := hM
    refine ⟨h1, h2, ?_⟩
    have hex := pooled_liquid_iff_exact (b := μ.b - μ.φ * M) (ρ := μ.ρ) hn hlam hinf hδ hc
    have hcost : pooledCost (advShare μ.lam μ.inf) μ.ρ μ.δ μ.c μ.n ≤ μ.b - μ.φ * M := by
      rw [← hex.2.2.mpr hreg]
      exact hex.1.mp h3
    have hmono : ¬ pooledCost (advShare μ.lam μ.inf) μ.ρ μ.δ μ.c μ.n <
        pooledCost (advShare μ.lam μ.inf) μ.ρ μ.δ μ.c (μ.n + 1) := by
      rw [(pooling_monotone_iff (c := μ.c) hδ μ.n).2]
      exact not_lt.mpr hρα
    exact (pooled_liquid_iff (b := μ.b - μ.φ * M) (ρ := μ.ρ) (Nat.le_add_left 1 μ.n)
      hlam hinf hδ hc).1 (by linarith [not_lt.mp hmono])
  refine ⟨hpres, fun hfront => ?_⟩
  obtain ⟨M, hM⟩ := (compute_liquidity_frontier hμ hd).1.mpr hfront
  exact ⟨M, hpres M hM⟩

/-- **Calibrated-corridor synthesis.** If conversion factors equal true throughput and
grade prices are quality-proportional with a common CIU price `s ω ∈ [m, v̄]`, then in every
state every grade is cheapest to deliver, every delivery mix costs exactly the CIU price
(the delivery option is worthless), and the CTD-settled futures price under any pricing
measure lies in the non-storable corridor `[m, v̄]`. -/
theorem calibrated_corridor_synthesis {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {π s : Ω → ℝ} {m v : ℝ} (hπ : IsPricing π)
    (hs : ∀ ω, m ≤ s ω ∧ s ω ≤ v) :
    (∀ ω i, IsCTD (unitCost (fun i => θ i * s ω) θ fun _ => 0) i) ∧
      (∀ ω (wt : ι → ℝ), IsMix wt →
        mixCost (unitCost (fun i => θ i * s ω) θ fun _ => 0) wt = s ω) ∧
      m ≤ expect π s ∧ expect π s ≤ v := by
  have hcost : ∀ ω i, unitCost (fun i => θ i * s ω) θ (fun _ => 0) i = s ω := by
    intro ω i
    unfold unitCost
    have := ne_of_gt (hθ i)
    field_simp
    ring
  refine ⟨fun ω i j => ?_, fun ω wt hwt => ?_, forward_corridor hπ hs⟩
  · rw [hcost, hcost]
  · unfold mixCost
    simp_rw [hcost]
    rw [← Finset.sum_mul, hwt.2, one_mul]

/-- The explicit two-grade rational market used for the unified four-block witness:
on the four equiprobable label states `ω : Fin 2 → Bool`, grade `i` has calibrated per-CIU
spot cost `8 + gradeShock 4 ω i ∈ {4, 12}`, giving CTD corridor `[4, 12]` (`v = 12`),
expected CTD price `F = 6`, maximum mark-to-market shock `σ = 6`, diluted insider edge `2`,
expected basis `2`, and unique supporting margin `M = 6`. -/
noncomputable def jointWitnessMarket : Market where
  σ := 6
  w := 1 / 2
  β := 1 / 2
  k := 3
  d := 2
  v := 12
  F := 6
  V := 1
  η := 1 / 2
  lam := 3
  inf := 1
  δ := 4
  c := 1 / 2
  b := 37 / 20
  ρ := 1 / 8
  φ := 1 / 10
  n := 2

/-- **Unified four-block witness on a two-grade, four-state economy.** Let the deliverable
basket be `Fin 2` (`card = jointWitnessMarket.n = 2`) with positive throughputs `θ i > 0`,
calibrated conversion factors `c = θ` and zero friction `f = 0`.  On the four-state label
space `Ω = (Fin 2 → Bool)` with explicit uniform measure `π ω = 1 / 4` and explicit grade
spot rental prices `p ω i = θ i * (8 + gradeShock 4 ω i)`, let `d ω i` be grade `i`'s
per-CIU delivery cost and `S ω` the basket's CTD settlement cost.  Then simultaneously:
(1) `Fintype.card (Fin 2) = jointWitnessMarket.n`, `d ω i = 8 + gradeShock 4 ω i`,
`S ω = 8 + ctdShock 4 ω`, no delivery mix costs less than `S ω`, and every grade's realized
basis `d ω i - S ω` lies in `[0, 2δ]`;
(2) `π` is a pricing measure, `S ω ∈ [4, 12]` with both endpoints `4` and `v = 12` attained,
`expect π S = 6 = F`, `F = 6` admits no forward arbitrage on `Ω`, and every state's
mark-to-market shock satisfies `|S ω - F| ≤ σ = 6`;
(3) derived from the same modeled costs `d` and `S` under `π`, each grade's insider has
directional edge `poolEdge δ n = 2` in both directions and each grade's hedger has expected
basis `poolBasis δ n = 2`; and
(4) `M = 6` is the unique margin supporting `jointWitnessMarket` with two members. -/
theorem joint_liquidity_witness {θ : Fin 2 → ℝ} (hθ : ∀ i, 0 < θ i) :
    let π : (Fin 2 → Bool) → ℝ := fun _ => 1 / 4
    let p : (Fin 2 → Bool) → Fin 2 → ℝ :=
      fun ω i => θ i * (8 + gradeShock jointWitnessMarket.δ ω i)
    let d : (Fin 2 → Bool) → Fin 2 → ℝ := fun ω => unitCost (p ω) θ (fun _ => 0)
    let S : (Fin 2 → Bool) → ℝ := fun ω => ctdCost Finset.univ Finset.univ_nonempty (d ω)
    Fintype.card (Fin 2) = jointWitnessMarket.n ∧
      (∀ ω i, d ω i = 8 + gradeShock jointWitnessMarket.δ ω i) ∧
      (∀ ω, S ω = 8 + ctdShock jointWitnessMarket.δ ω) ∧
      (∀ ω (wt : Fin 2 → ℝ), IsMix wt → S ω ≤ mixCost (d ω) wt) ∧
      (∀ ω i, 0 ≤ d ω i - S ω ∧ d ω i - S ω ≤ 2 * jointWitnessMarket.δ) ∧
      IsPricing π ∧
      (∀ ω, 4 ≤ S ω ∧ S ω ≤ jointWitnessMarket.v) ∧
      S (fun _ => false) = 4 ∧
      S (fun _ => true) = jointWitnessMarket.v ∧
      expect π S = jointWitnessMarket.F ∧
      (¬ ∃ a : ℝ, (∀ ω, 0 ≤ a * (S ω - jointWitnessMarket.F)) ∧
        ∃ ω, 0 < a * (S ω - jointWitnessMarket.F)) ∧
      (∀ ω, |S ω - jointWitnessMarket.F| ≤ jointWitnessMarket.σ) ∧
      (∀ g : Fin 2, avgGiven g true S - expect π S =
        poolEdge jointWitnessMarket.δ jointWitnessMarket.n) ∧
      (∀ g : Fin 2, expect π S - avgGiven g false S =
        poolEdge jointWitnessMarket.δ jointWitnessMarket.n) ∧
      (∀ g : Fin 2, expect π (fun ω => d ω g - S ω) =
        poolBasis jointWitnessMarket.δ jointWitnessMarket.n) ∧
      (∀ M : ℝ, jointWitnessMarket.Supports (Fin 2) M ↔ M = 6) := by
  intro π p d S
  have hδ : jointWitnessMarket.δ = 4 := rfl
  have hn : jointWitnessMarket.n = 2 := rfl
  have hv : jointWitnessMarket.v = 12 := rfl
  have hF : jointWitnessMarket.F = 6 := rfl
  have hσ : jointWitnessMarket.σ = 6 := rfl
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hd : ∀ ω i, d ω i = 8 + gradeShock 4 ω i := by
    intro ω i
    show unitCost (p ω) θ (fun _ => 0) i = 8 + gradeShock 4 ω i
    unfold unitCost p
    rw [hδ]
    have := ne_of_gt (hθ i)
    field_simp
    ring
  have hS : ∀ ω, S ω = 8 + ctdShock 4 ω := by
    intro ω
    show Finset.univ.inf' Finset.univ_nonempty (d ω) = 8 + ctdShock 4 ω
    have hdω : d ω = fun i => 8 + gradeShock 4 ω i := funext (hd ω)
    rw [hdω, ctdShock_eq_inf (ι := Fin 2) (by norm_num : (0 : ℝ) ≤ 4) ω]
    apply le_antisymm
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (gradeShock 4 ω)
      calc Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 => 8 + gradeShock 4 ω i)
          ≤ 8 + gradeShock 4 ω k :=
            Finset.inf'_le (fun i : Fin 2 => 8 + gradeShock 4 ω i) (Finset.mem_univ k)
        _ = 8 + Finset.univ.inf' Finset.univ_nonempty (gradeShock 4 ω) := by rw [← hk]
    · rw [Finset.le_inf'_iff]
      intro i hi
      have := Finset.inf'_le (gradeShock 4 ω) hi
      linarith
  have hctd_ex : ∀ ω, ∃ k : Fin 2, IsCTD (d ω) k ∧ d ω k = S ω := by
    intro ω
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (d ω)
    refine ⟨k, fun j => ?_, hk.symm⟩
    rw [← hk]
    exact Finset.inf'_le (d ω) (Finset.mem_univ j)
  have hmix : ∀ ω (wt : Fin 2 → ℝ), IsMix wt → S ω ≤ mixCost (d ω) wt := by
    intro ω wt hwt
    obtain ⟨k, hk, hkS⟩ := hctd_ex ω
    rw [← hkS]
    exact mixCost_ge_of_isCTD hwt hk
  have hbas : ∀ ω i, 0 ≤ d ω i - S ω ∧ d ω i - S ω ≤ 2 * jointWitnessMarket.δ := by
    intro ω i
    obtain ⟨k, hk, hkS⟩ := hctd_ex ω
    refine ⟨by have := hk i; linarith, ?_⟩
    rw [hd ω i, hS ω, hδ]
    unfold gradeShock ctdShock
    split_ifs <;> norm_num
  have hπ : IsPricing π := by
    refine ⟨fun _ => by unfold π; norm_num, ?_⟩
    unfold π
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcard,
      nsmul_eq_mul]
    norm_num
  have hexp_avg : ∀ f : (Fin 2 → Bool) → ℝ, expect π f = avgAll f := by
    intro f
    unfold expect avgAll π
    rw [hcard, ← Finset.mul_sum]
    ring
  have hSbnd : ∀ ω, 4 ≤ S ω ∧ S ω ≤ jointWitnessMarket.v := by
    intro ω
    rw [hS ω, hv]
    unfold ctdShock
    split_ifs <;> norm_num
  have hSlo : S (fun _ => false) = 4 := by
    rw [hS]
    unfold ctdShock
    rw [if_neg (by intro h; have := h 0; exact Bool.noConfusion this)]
    norm_num
  have hShi : S (fun _ => true) = jointWitnessMarket.v := by
    rw [hS, hv]
    unfold ctdShock
    rw [if_pos (fun _ => rfl)]
    norm_num
  have hexpS : expect π S = jointWitnessMarket.F := by
    rw [hexp_avg, hF]
    have h1 : avgAll S = 8 + avgAll (ctdShock (ι := Fin 2) 4) := by
      unfold avgAll
      simp_rw [hS]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, hcard, nsmul_eq_mul]
      norm_num
      ring
    rw [h1, (ctd_informed_edge (ι := Fin 2) 4 0).1, hcard]
    unfold poolEdge
    norm_num
  have hnoArb : ¬ ∃ a : ℝ, (∀ ω, 0 ≤ a * (S ω - jointWitnessMarket.F)) ∧
      ∃ ω, 0 < a * (S ω - jointWitnessMarket.F) := by
    rw [hF]
    exact (forward_noArb_iff (m := 4) (v := 12) (F := 6) (by norm_num)
      (fun ω => by simpa [hv] using hSbnd ω) (ωm := fun _ => false) (ωv := fun _ => true)
      hSlo (by simpa [hv] using hShi)).mpr ⟨by norm_num, by norm_num⟩
  have hshock : ∀ ω, |S ω - jointWitnessMarket.F| ≤ jointWitnessMarket.σ := by
    intro ω
    rw [hS ω, hF, hσ]
    unfold ctdShock
    split_ifs <;> norm_num
  have hgiven_shift : ∀ (g : Fin 2) (s : Bool),
      avgGiven g s S = 8 + avgGiven g s (ctdShock 4) := by
    intro g s
    have hct := card_coord_true (ι := Fin 2) g
    rw [hcard] at hct
    have hcf : (Finset.univ.filter fun ω : Fin 2 → Bool => ω g = s).card = 2 := by
      cases s
      · have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 2 → Bool))) (fun ω : Fin 2 → Bool => ω g = true)
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcard] at htot
        have heq : (Finset.univ.filter fun ω : Fin 2 → Bool => ω g = false) =
            Finset.univ.filter fun ω : Fin 2 → Bool => ¬ ω g = true := by
          ext ω; simp
        rw [heq]
        omega
      · omega
    unfold avgGiven
    simp_rw [hS]
    rw [Finset.sum_add_distrib, Finset.sum_const, hcf, hcard, nsmul_eq_mul]
    norm_num
    ring
  have hedge_up : ∀ g : Fin 2, avgGiven g true S - expect π S =
      poolEdge jointWitnessMarket.δ jointWitnessMarket.n := by
    intro g
    rw [hgiven_shift g true, hexp_avg]
    have h1 : avgAll S = 8 + avgAll (ctdShock (ι := Fin 2) 4) := by
      unfold avgAll
      simp_rw [hS]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, hcard, nsmul_eq_mul]
      norm_num
      ring
    rw [h1, hδ, hn]
    have he1 := (ctd_informed_edge (ι := Fin 2) 4 g).2.1
    rw [hcard] at he1
    linarith
  have hedge_dn : ∀ g : Fin 2, expect π S - avgGiven g false S =
      poolEdge jointWitnessMarket.δ jointWitnessMarket.n := by
    intro g
    rw [hgiven_shift g false, hexp_avg]
    have h1 : avgAll S = 8 + avgAll (ctdShock (ι := Fin 2) 4) := by
      unfold avgAll
      simp_rw [hS]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, hcard, nsmul_eq_mul]
      norm_num
      ring
    rw [h1, hδ, hn]
    have he2 := (ctd_informed_edge (ι := Fin 2) 4 g).2.2
    rw [hcard] at he2
    linarith
  have hebasis : ∀ g : Fin 2, expect π (fun ω => d ω g - S ω) =
      poolBasis jointWitnessMarket.δ jointWitnessMarket.n := by
    intro g
    rw [hexp_avg, hδ, hn]
    have hdiff : (fun ω : Fin 2 → Bool => d ω g - S ω) =
        fun ω => gradeShock 4 ω g - ctdShock 4 ω := by
      funext ω
      rw [hd ω g, hS ω]
      ring
    rw [hdiff]
    have he3 := ctd_expected_basis (ι := Fin 2) 4 g
    rw [hcard] at he3
    exact he3
  have hsupp : ∀ M : ℝ, jointWitnessMarket.Supports (Fin 2) M ↔ M = 6 := by
    have hreg : jointWitnessMarket.Regular := by
      unfold Market.Regular jointWitnessMarket
      norm_num
    have hdw : jointWitnessMarket.d ≤ Fintype.card (Fin 2) := by
      unfold jointWitnessMarket
      simp
    have hcov : jointWitnessMarket.coverReq = 6 := by
      unfold Market.coverReq jointWitnessMarket
      norm_num
    have hrun : jointWitnessMarket.runReq (Fintype.card (Fin 2)) = 11 / 2 := by
      unfold Market.runReq jointWitnessMarket
      simp
      norm_num
    have hcap : jointWitnessMarket.marginCap = 6 := by
      unfold Market.marginCap Market.cost jointWitnessMarket pooledThreshold exactFloor advShare
        poolEdge poolBasis
      norm_num [min_def, max_def]
    intro M
    rw [(design_margin_iff hreg hdw M).2.2.2, hcov, hrun, hcap]
    constructor
    · rintro ⟨h1, -, h3⟩
      linarith
    · rintro rfl
      norm_num
  exact ⟨by rw [hcard, hn], fun ω i => by rw [hd ω i, hδ], fun ω => by rw [hS ω, hδ], hmix,
    hbas, hπ, hSbnd, hSlo, hShi, hexpS, hnoArb, hshock, hedge_up, hedge_dn, hebasis, hsupp⟩

end LiquidComputeDerivatives
