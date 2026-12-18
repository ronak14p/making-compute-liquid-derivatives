import Mathlib

/-!
# Secondary market-making, adverse selection and the standardization pooling theorem

A competitive market maker quotes a half-spread `h` around the prior value of a perishable
compute contract.  Uninformed hedgers (mass `lam`, hedging benefit `b`) trade when `h ≤ b`;
informed traders (mass `inf`, private edge `δ` from demand / release shocks) trade when
`h < δ`; every trade costs the market maker `c` in expected expiry-perishable inventory
loss.  A market is `Liquid` when some quote attracts volume without losing money; such a
quote may serve both groups (adverse-selection pricing) or hedgers only (a spread that
prices the informed out).  This file proves the Glosten–Milgrom quotes, the spread floor
under joint participation, the exact liquidity threshold `exactFloor`, the pre-expiry
liquidity window, the information-dilution identities for cheapest-to-deliver settlement
(under independence and under arbitrary dependence with fair marginals), and the pooling
results.  Statements about `pooledCost` concern the cost bound `T_n`; statements about
`pooledThreshold` and `Liquid` concern the actual threshold `L_n` (the two thresholds
coincide when `c ≤ (1 - α) · 2δ/2ⁿ`, whereas a solvent quote serving both groups requires
the strict bound `c < (1 - α) · 2δ/2ⁿ` together with affordability of `T_n`).
-/

namespace LiquidComputeDerivatives

open Finset

variable {ι : Type*}

/-- Market-maker profit rate at half-spread `h`, with endogenous participation. -/
noncomputable def mmProfit (lam inf δ c b h : ℝ) : ℝ :=
  (if h ≤ b then lam * (h - c) else 0) + (if h < δ then inf * (h - δ - c) else 0)

/-- Trading volume at half-spread `h`. -/
noncomputable def mmVolume (lam inf δ b h : ℝ) : ℝ :=
  (if h ≤ b then lam else 0) + (if h < δ then inf else 0)

/-- The market is liquid if some quote attracts volume without losing money. -/
def Liquid (lam inf δ c b : ℝ) : Prop :=
  ∃ h : ℝ, 0 < mmVolume lam inf δ b h ∧ 0 ≤ mmProfit lam inf δ c b h

/-- Informed share of order flow. -/
noncomputable def advShare (lam inf : ℝ) : ℝ := inf / (inf + lam)

/-- Expected perishable-inventory loss per trade with `τ` periods to expiry: an offsetting
order arrives each period with probability `a`; unmatched inventory loses `ℓ` at expiry. -/
noncomputable def perishCost (a ℓ : ℝ) (τ : ℕ) : ℝ := (1 - a) ^ τ * ℓ

/-- Idiosyncratic per-CIU shock of grade `g` in state `ω` (`true` = dear, `false` = cheap). -/
noncomputable def gradeShock (δ : ℝ) (ω : ι → Bool) (g : ι) : ℝ := if ω g = true then δ else -δ

/-- Shock to a CTD-settled pooled contract: the cheapest grade's shock. -/
noncomputable def ctdShock [Fintype ι] (δ : ℝ) (ω : ι → Bool) : ℝ :=
  if ∀ g, ω g = true then δ else -δ

/-- Unconditional mean over independent fair grade shocks. -/
noncomputable def avgAll [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ ω, f ω) / 2 ^ Fintype.card ι

/-- Mean conditional on grade `g`'s shock being `s` (an insider's information). -/
noncomputable def avgGiven [Fintype ι] [DecidableEq ι] (g : ι) (s : Bool)
    (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω g = s), f ω) / (2 ^ Fintype.card ι / 2)

/-- Exact liquidity threshold of a single market: the cheaper of adverse-selection pricing
`α δ + c` (both groups trade) and exclusion pricing `max δ c` (hedgers only). -/
noncomputable def exactFloor (α δ c : ℝ) : ℝ := min (α * δ + c) (max δ c)

/-- Probability that every grade is dear under the joint law `π` of the grade labels. -/
noncomputable def allDearProb [Fintype ι] [DecidableEq ι] (π : (ι → Bool) → ℝ) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ∀ j, ω j = true), π ω

/-- Informed edge in a CTD-settled contract pooling `n` grades. -/
noncomputable def poolEdge (δ : ℝ) (n : ℕ) : ℝ := 2 * δ / 2 ^ n

/-- Expected basis of a single-grade hedger against a CTD-settled pool of `n` grades. -/
noncomputable def poolBasis (δ : ℝ) (n : ℕ) : ℝ := δ * (1 - 2 / 2 ^ n)

/-- Cost bound `T_n` of the pooled contract for a hedger with basis aversion `ρ`:
adverse-selection spread, inventory cost and basis cost.  It is an upper bound on the actual
threshold `pooledThreshold`, with equality iff `c ≤ (1 - α) · 2δ/2ⁿ`. -/
noncomputable def pooledCost (α ρ δ c : ℝ) (n : ℕ) : ℝ :=
  α * poolEdge δ n + c + ρ * poolBasis δ n

/-- Exact gross-benefit threshold `L_n` of the pooled contract: basis cost plus the exact
liquidity threshold at the diluted edge. -/
noncomputable def pooledThreshold (α ρ δ c : ℝ) (n : ℕ) : ℝ :=
  ρ * poolBasis δ n + exactFloor α (poolEdge δ n) c

/-- **Glosten–Milgrom quotes.** If the value is `μ ± δ` with equal probability, a share `α`
of traders is informed and the rest buy or sell with equal probability, then the value
conditional on a buy is `μ + α δ` and conditional on a sale is `μ - α δ`. -/
theorem glosten_milgrom_quotes (α μ δ : ℝ) :
    (1 / 2 * (α + (1 - α) / 2) * (μ + δ) + 1 / 2 * ((1 - α) / 2) * (μ - δ)) /
          (1 / 2 * (α + (1 - α) / 2) + 1 / 2 * ((1 - α) / 2)) = μ + α * δ ∧
      (1 / 2 * ((1 - α) / 2) * (μ + δ) + 1 / 2 * (α + (1 - α) / 2) * (μ - δ)) /
          (1 / 2 * ((1 - α) / 2) + 1 / 2 * (α + (1 - α) / 2)) = μ - α * δ := by
  have h1 : 1 / 2 * (α + (1 - α) / 2) + 1 / 2 * ((1 - α) / 2) = (1 / 2 : ℝ) := by ring
  have h2 : 1 / 2 * ((1 - α) / 2) + 1 / 2 * (α + (1 - α) / 2) = (1 / 2 : ℝ) := by ring
  rw [h1, h2]
  constructor <;> · field_simp; ring

/-- **Spread floor under joint participation.** At a quote at which both hedgers and
informed traders trade (`h ≤ b` and `h < δ`), the market maker breaks even if and only if the
half-spread is at least the adverse-selection component `α δ` plus the perishable-inventory
cost `c`.  The floor does not apply to quotes that price the informed out. -/
theorem spread_floor_iff {lam inf δ c b h : ℝ} (hlam : 0 < lam) (hinf : 0 < inf)
    (hb : h ≤ b) (hδ : h < δ) :
    0 ≤ mmProfit lam inf δ c b h ↔ advShare lam inf * δ + c ≤ h := by
  have hsum : 0 < inf + lam := by linarith
  unfold mmProfit advShare
  rw [if_pos hb, if_pos hδ]
  have key : lam * (h - c) + inf * (h - δ - c) =
      (inf + lam) * (h - (inf / (inf + lam) * δ + c)) := by
    field_simp
    ring
  rw [key]
  constructor
  · intro h0
    have := (mul_nonneg_iff_of_pos_left hsum).mp h0
    linarith
  · intro h0
    exact mul_nonneg hsum.le (by linarith)

/-- **Existence of a jointly served break-even quote.** A quote at which both groups trade
and the market maker does not lose exists if and only if the floor `α δ + c` is within the
hedging benefit *and* strictly below the informed edge. -/
theorem joint_quote_iff {lam inf δ c b : ℝ} (hlam : 0 < lam) (hinf : 0 < inf) :
    (∃ h : ℝ, h ≤ b ∧ h < δ ∧ 0 ≤ mmProfit lam inf δ c b h) ↔
      advShare lam inf * δ + c ≤ b ∧ advShare lam inf * δ + c < δ := by
  constructor
  · rintro ⟨h, hb, hd, hp⟩
    have := (spread_floor_iff hlam hinf hb hd).mp hp
    exact ⟨le_trans this hb, lt_of_le_of_lt this hd⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, h2, (spread_floor_iff hlam hinf h1 h2).mpr le_rfl⟩

/-- **Exact liquidity-breakdown threshold.** The market is liquid if and only if either the
adverse-selection-inclusive spread `α δ + c` is within the hedging benefit `b`, or hedgers
value trade enough (`b ≥ δ` and `b ≥ c`) to pay a spread that prices the informed out. -/
theorem liquid_iff {lam inf δ c b : ℝ} (hlam : 0 < lam) (hinf : 0 < inf) (hδ : 0 < δ)
    (hc : 0 ≤ c) :
    Liquid lam inf δ c b ↔ advShare lam inf * δ + c ≤ b ∨ (δ ≤ b ∧ c ≤ b) := by
  have hsum : 0 < inf + lam := by linarith
  have hα0 : 0 ≤ advShare lam inf := div_nonneg hinf.le hsum.le
  constructor
  · rintro ⟨h, hvol, hprof⟩
    by_cases hb : h ≤ b
    · by_cases hd : h < δ
      · left
        exact le_trans ((spread_floor_iff hlam hinf hb hd).mp hprof) hb
      · right
        push Not at hd
        unfold mmProfit at hprof
        rw [if_pos hb, if_neg (not_lt.mpr hd), add_zero] at hprof
        have := (mul_nonneg_iff_of_pos_left hlam).mp hprof
        exact ⟨le_trans hd hb, by linarith⟩
    · exfalso
      by_cases hd : h < δ
      · unfold mmProfit at hprof
        rw [if_neg hb, if_pos hd, zero_add] at hprof
        have := (mul_nonneg_iff_of_pos_left hinf).mp hprof
        linarith
      · unfold mmVolume at hvol
        rw [if_neg hb, if_neg hd, add_zero] at hvol
        exact lt_irrefl _ hvol
  · rintro (h1 | ⟨h1, h2⟩)
    · by_cases hd : advShare lam inf * δ + c < δ
      · refine ⟨advShare lam inf * δ + c, ?_, ?_⟩
        · unfold mmVolume
          rw [if_pos h1, if_pos hd]
          linarith
        · exact (spread_floor_iff hlam hinf h1 hd).mpr le_rfl
      · push Not at hd
        have hbδ : ¬ b < δ := not_lt.mpr (le_trans hd h1)
        refine ⟨b, ?_, ?_⟩
        · unfold mmVolume
          rw [if_pos le_rfl, if_neg hbδ]
          linarith
        · unfold mmProfit
          rw [if_pos le_rfl, if_neg hbδ, add_zero]
          have : 0 ≤ advShare lam inf * δ := mul_nonneg hα0 hδ.le
          exact mul_nonneg hlam.le (by linarith)
    · have hbδ : ¬ b < δ := not_lt.mpr h1
      refine ⟨b, ?_, ?_⟩
      · unfold mmVolume
        rw [if_pos le_rfl, if_neg hbδ]
        linarith
      · unfold mmProfit
        rw [if_pos le_rfl, if_neg hbδ, add_zero]
        exact mul_nonneg hlam.le (by linarith)

/-- **Comparative statics of the joint-participation spread floor.** The joint-participation
break-even half-spread `α δ + c` is strictly increasing in the informed mass and in the
informed edge, and strictly decreasing in uninformed (hedger) liquidity. -/
theorem spread_floor_mono {lam inf δ c : ℝ} (hlam : 0 < lam) (hinf : 0 < inf) (hδ : 0 < δ) :
    (∀ inf' : ℝ, inf < inf' → advShare lam inf * δ + c < advShare lam inf' * δ + c) ∧
      (∀ δ' : ℝ, δ < δ' → advShare lam inf * δ + c < advShare lam inf * δ' + c) ∧
      (∀ lam' : ℝ, lam < lam' → advShare lam' inf * δ + c < advShare lam inf * δ + c) := by
  have hsum : 0 < inf + lam := by linarith
  unfold advShare
  refine ⟨fun inf' h => ?_, fun δ' h => ?_, fun lam' h => ?_⟩
  · have hsum' : 0 < inf' + lam := by linarith
    have : inf / (inf + lam) < inf' / (inf' + lam) := by
      rw [div_lt_div_iff₀ hsum hsum']
      nlinarith
    nlinarith
  · have : 0 < inf / (inf + lam) := div_pos hinf hsum
    nlinarith
  · have hsum' : 0 < inf + lam' := by linarith
    have : inf / (inf + lam') < inf / (inf + lam) := by
      rw [div_lt_div_iff₀ hsum' hsum]
      nlinarith
    nlinarith

/-- **Liquidity threshold in floor form.** The market is liquid if and only if the hedging
benefit reaches `exactFloor = min (α δ + c) (max δ c)`. -/
theorem liquid_iff_floor {lam inf δ c b : ℝ} (hlam : 0 < lam) (hinf : 0 < inf) (hδ : 0 < δ)
    (hc : 0 ≤ c) : Liquid lam inf δ c b ↔ exactFloor (advShare lam inf) δ c ≤ b := by
  rw [liquid_iff hlam hinf hδ hc]
  unfold exactFloor
  rw [min_le_iff, max_le_iff]

/-- **Pre-expiry liquidity window.** With `τ` whole periods to expiry the inventory cost is
`perishCost a ℓ τ = (1 - a) ^ τ * ℓ`.  Let `h₀ = α δ` if `b < δ` (the informed cannot be
priced out) and `h₀ = 0` if `b ≥ δ` (they can).  If `h₀ < b < h₀ + ℓ`, so the market is
liquid without inventory cost and frozen at expiry, then there is a critical time
`τs ≥ 1` such that the market is `Liquid` exactly when at least `τs` periods remain
(`τ = τs` is on the liquid side).  Moreover a higher per-period offset probability keeps
every liquid date liquid, so the cutoff weakly falls. -/
theorem expiry_liquid_window {lam inf δ a ℓ b : ℝ} (hlam : 0 < lam) (hinf : 0 < inf)
    (hδ : 0 < δ) (ha : 0 < a ∧ a < 1) (hℓ : 0 < ℓ)
    (h1 : (if b < δ then advShare lam inf * δ else 0) < b)
    (h2 : b < (if b < δ then advShare lam inf * δ else 0) + ℓ) :
    (∃ τs : ℕ, 0 < τs ∧ ∀ τ : ℕ, (Liquid lam inf δ (perishCost a ℓ τ) b ↔ τs ≤ τ)) ∧
      ∀ (a' : ℝ) (τ : ℕ), a ≤ a' → a' < 1 →
        Liquid lam inf δ (perishCost a ℓ τ) b → Liquid lam inf δ (perishCost a' ℓ τ) b := by
  classical
  have hsum : 0 < inf + lam := by linarith
  have hαδ : 0 ≤ advShare lam inf * δ := mul_nonneg (div_nonneg hinf.le hsum.le) hδ.le
  -- actual liquidity reduces to a scalar test on the inventory cost
  have key : ∀ a₀ : ℝ, 0 ≤ 1 - a₀ → ∀ τ : ℕ,
      (Liquid lam inf δ (perishCost a₀ ℓ τ) b ↔
        (if b < δ then advShare lam inf * δ else 0) + perishCost a₀ ℓ τ ≤ b) := by
    intro a₀ ha₀ τ
    have hκ : 0 ≤ perishCost a₀ ℓ τ := mul_nonneg (pow_nonneg ha₀ τ) hℓ.le
    rw [liquid_iff hlam hinf hδ hκ]
    by_cases hbδ : b < δ
    · rw [if_pos hbδ]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact h
        · exact absurd hbδ (not_lt.mpr h)
      · exact Or.inl
    · rw [if_neg hbδ, zero_add]
      push Not at hbδ
      constructor
      · rintro (h | ⟨-, h⟩)
        · linarith
        · exact h
      · exact fun h => Or.inr ⟨hbδ, h⟩
  generalize (if b < δ then advShare lam inf * δ else 0) = A at h1 h2 key
  have hr0 : 0 ≤ 1 - a := by linarith [ha.2]
  have hr1 : 1 - a < 1 := by linarith [ha.1]
  constructor
  · have hex : ∃ τ : ℕ, A + perishCost a ℓ τ ≤ b := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr h1) hℓ) hr1
      refine ⟨n, ?_⟩
      unfold perishCost
      rw [lt_div_iff₀ hℓ] at hn
      linarith
    have hmono : ∀ τ τ' : ℕ, τ ≤ τ' → A + perishCost a ℓ τ ≤ b →
        A + perishCost a ℓ τ' ≤ b := by
      intro τ τ' hττ' h
      unfold perishCost at h ⊢
      have := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1.le hττ') hℓ.le
      linarith
    refine ⟨Nat.find hex, ?_, fun τ => ?_⟩
    · rw [Nat.pos_iff_ne_zero]
      intro h0
      have h3 := Nat.find_spec hex
      rw [h0] at h3
      unfold perishCost at h3
      rw [pow_zero, one_mul] at h3
      linarith
    · rw [key a hr0 τ]
      exact ⟨fun h => Nat.find_min' hex h, fun h => hmono _ _ h (Nat.find_spec hex)⟩
  · intro a' τ haa' ha'1 hliq
    have hr0' : 0 ≤ 1 - a' := by linarith
    rw [key a' hr0' τ]
    rw [key a hr0 τ] at hliq
    have hpow : (1 - a') ^ τ ≤ (1 - a) ^ τ := pow_le_pow_left₀ hr0' (by linarith) τ
    have := mul_le_mul_of_nonneg_right hpow hℓ.le
    unfold perishCost at hliq ⊢
    linarith

/-- **CTD settlement is the minimum of the grade shocks.** -/
theorem ctdShock_eq_inf [Fintype ι] [Nonempty ι] {δ : ℝ} (hδ : 0 ≤ δ) (ω : ι → Bool) :
    ctdShock δ ω = Finset.univ.inf' Finset.univ_nonempty (gradeShock δ ω) := by
  unfold ctdShock
  by_cases hall : ∀ g, ω g = true
  · rw [if_pos hall]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro g _
      unfold gradeShock
      rw [if_pos (hall g)]
    · obtain ⟨g⟩ := ‹Nonempty ι›
      have := Finset.inf'_le (gradeShock δ ω) (Finset.mem_univ g)
      unfold gradeShock at this
      rw [if_pos (hall g)] at this
      exact this
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨g, hg⟩ := hall
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro j _
      unfold gradeShock
      split_ifs <;> linarith
    · have := Finset.inf'_le (gradeShock δ ω) (Finset.mem_univ g)
      unfold gradeShock at this
      rw [if_neg hg] at this
      exact this

/-- Exactly half of the shock states have grade `g` dear. -/
theorem card_coord_true [Fintype ι] [DecidableEq ι] (g : ι) :
    2 * (Finset.univ.filter fun ω : ι → Bool => ω g = true).card = 2 ^ Fintype.card ι := by
  have hflip : (Finset.univ.filter fun ω : ι → Bool => ω g = true).card =
      (Finset.univ.filter fun ω : ι → Bool => ¬ ω g = true).card := by
    apply Finset.card_nbij' (fun ω => Function.update ω g false)
      (fun ω => Function.update ω g true)
    · intro ω _
      simp
    · intro ω _
      simp
    · intro ω hω
      have hω' : ω g = true := by simpa using hω
      funext j
      by_cases hj : j = g
      · subst hj
        simp [hω']
      · simp [Function.update_of_ne hj]
    · intro ω hω
      have hω' : ω g = false := by simpa using hω
      funext j
      by_cases hj : j = g
      · subst hj
        simp [hω']
      · simp [Function.update_of_ne hj]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ι → Bool)))
    (fun ω : ι → Bool => ω g = true)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at htot
  omega

/-- **Information dilution under CTD settlement (independent fair labels).** The
CTD-settled contract is dear only when every grade is dear, so its mean shock is
`-δ + 2δ / 2ⁿ`; an insider who knows whether one grade is dear or cheap has an edge of
exactly `2δ / 2ⁿ` in a contract settled on the cheapest of `n` grades, whichever way the
news points: the edge halves with every grade added to the basket. -/
theorem ctd_informed_edge [Fintype ι] [DecidableEq ι] (δ : ℝ) (g : ι) :
    avgAll (ctdShock (ι := ι) δ) = -δ + poolEdge δ (Fintype.card ι) ∧
      avgGiven g true (ctdShock δ) - avgAll (ctdShock (ι := ι) δ) =
        poolEdge δ (Fintype.card ι) ∧
      avgAll (ctdShock (ι := ι) δ) - avgGiven g false (ctdShock δ) =
        poolEdge δ (Fintype.card ι) := by
  have hmean : avgAll (ctdShock (ι := ι) δ) = -δ + poolEdge δ (Fintype.card ι) := by
    unfold avgAll poolEdge
    have hpow : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
    have hrew : ∀ ω : ι → Bool,
        ctdShock δ ω = -δ + 2 * δ * (if ∀ g, ω g = true then 1 else 0) := by
      intro ω
      unfold ctdShock
      split_ifs <;> ring
    have hone : (Finset.univ.filter fun ω : ι → Bool => ∀ g, ω g = true).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨fun _ => true, ?_⟩
      ext ω
      simp [funext_iff]
    have hsum : ∑ ω : ι → Bool, ctdShock δ ω = -δ * 2 ^ Fintype.card ι + 2 * δ := by
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole, hone,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      ring
    rw [hsum]
    field_simp
  have hpow : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have hcard := card_coord_true (ι := ι) g
  have hcardR : ((Finset.univ.filter fun ω : ι → Bool => ω g = true).card : ℝ) =
      2 ^ Fintype.card ι / 2 := by
    have : (2 : ℝ) * ((Finset.univ.filter fun ω : ι → Bool => ω g = true).card : ℝ) =
        2 ^ Fintype.card ι := by exact_mod_cast hcard
    linarith
  have hcardF : ((Finset.univ.filter fun ω : ι → Bool => ω g = false).card : ℝ) =
      2 ^ Fintype.card ι / 2 := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ι → Bool))) (fun ω : ι → Bool => ω g = true)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at htot
    have heq : (Finset.univ.filter fun ω : ι → Bool => ω g = false) =
        Finset.univ.filter fun ω : ι → Bool => ¬ ω g = true := by
      ext ω
      simp
    rw [heq]
    have h2 : ((Finset.univ.filter fun ω : ι → Bool => ω g = true).card : ℝ) +
        ((Finset.univ.filter fun ω : ι → Bool => ¬ ω g = true).card : ℝ) =
        2 ^ Fintype.card ι := by exact_mod_cast htot
    linarith
  have hone : (Finset.univ.filter fun ω : ι → Bool => ∀ j, ω j = true).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨fun _ => true, ?_⟩
    ext ω
    simp [funext_iff]
  -- conditional sum given the grade is dear
  have hT : ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω g = true), ctdShock δ ω =
      -δ * (2 ^ Fintype.card ι / 2) + 2 * δ := by
    have hrew : ∀ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω g = true),
        ctdShock δ ω = -δ + 2 * δ * (if ∀ j, ω j = true then 1 else 0) := by
      intro ω _
      unfold ctdShock
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
      Finset.sum_boole, Finset.filter_filter, nsmul_eq_mul, hcardR]
    have hsame : (Finset.univ.filter fun ω : ι → Bool => ω g = true ∧ ∀ j, ω j = true) =
        Finset.univ.filter fun ω : ι → Bool => ∀ j, ω j = true := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h g, h⟩⟩
    rw [hsame, hone]
    push_cast
    ring
  -- conditional sum given the grade is cheap
  have hF : ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω g = false), ctdShock δ ω =
      -δ * (2 ^ Fintype.card ι / 2) := by
    have hrew : ∀ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω g = false),
        ctdShock δ ω = -δ := by
      intro ω hω
      have hω' : ω g = false := by simpa using hω
      unfold ctdShock
      rw [if_neg]
      intro hall
      rw [hall g] at hω'
      exact Bool.noConfusion hω'
    rw [Finset.sum_congr rfl hrew, Finset.sum_const, nsmul_eq_mul, hcardF]
    ring
  refine ⟨hmean, ?_⟩
  unfold avgGiven
  rw [hT, hF, hmean]
  unfold poolEdge
  constructor <;> · field_simp; ring

/-- **Expected basis of a single-grade hedger.** Against a contract settled on the cheapest
of `n` grades, the expected basis of any one grade is `δ (1 - 2 / 2ⁿ)`. -/
theorem ctd_expected_basis [Fintype ι] [DecidableEq ι] (δ : ℝ) (g : ι) :
    avgAll (fun ω : ι → Bool => gradeShock δ ω g - ctdShock δ ω) =
      poolBasis δ (Fintype.card ι) := by
  have hmean := (ctd_informed_edge (ι := ι) δ g).1
  have hpow : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have hcard := card_coord_true (ι := ι) g
  have hcardR : (2 : ℝ) * ((Finset.univ.filter fun ω : ι → Bool => ω g = true).card : ℝ) =
      2 ^ Fintype.card ι := by exact_mod_cast hcard
  have hgrade : ∑ ω : ι → Bool, gradeShock δ ω g = 0 := by
    have hrew : ∀ ω : ι → Bool,
        gradeShock δ ω g = -δ + 2 * δ * (if ω g = true then 1 else 0) := by
      intro ω
      unfold gradeShock
      split_ifs <;> ring
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    linear_combination δ * hcardR
  unfold avgAll at hmean ⊢
  rw [Finset.sum_sub_distrib, hgrade, zero_sub, neg_div, hmean]
  unfold poolBasis poolEdge
  field_simp
  ring

/-- **Edge and basis under dependent grade labels.** Let `π` be any joint law of the grade
labels (weights summing to one) under which grade `g` is dear with probability one half, and
let `p = allDearProb π` be the probability that every grade is dear.  Then the CTD shock has
mean `-δ + 2 δ p`, an insider who knows grade `g`'s label has edge exactly `2 δ p` in either
direction, and the expected basis of grade `g` is `δ - 2 δ p`: the edge lost to pooling
equals the basis gained, with no independence assumption.  Independence supplies
`p = 2⁻ⁿ`. -/
theorem ctd_edge_basis_dependent [Fintype ι] [DecidableEq ι] (π : (ι → Bool) → ℝ) (δ : ℝ)
    (g : ι) (hsum : ∑ ω, π ω = 1)
    (hfair : ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω g = true), π ω = 1 / 2) :
    ∑ ω, π ω * ctdShock δ ω = -δ + 2 * δ * allDearProb π ∧
      (∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω g = true), π ω * ctdShock δ ω) /
            (1 / 2) - ∑ ω, π ω * ctdShock δ ω = 2 * δ * allDearProb π ∧
      ∑ ω, π ω * ctdShock δ ω -
          (∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω g = false), π ω * ctdShock δ ω) /
            (1 / 2) = 2 * δ * allDearProb π ∧
      ∑ ω, π ω * (gradeShock δ ω g - ctdShock δ ω) = δ - 2 * δ * allDearProb π := by
  have hrew : ∀ ω : ι → Bool,
      π ω * ctdShock δ ω = π ω * -δ + 2 * δ * (if ∀ j, ω j = true then π ω else 0) := by
    intro ω
    unfold ctdShock
    split_ifs <;> ring
  have hgrade : ∀ ω : ι → Bool,
      π ω * gradeShock δ ω g = π ω * -δ + 2 * δ * (if ω g = true then π ω else 0) := by
    intro ω
    unfold gradeShock
    split_ifs <;> ring
  -- mean of the CTD shock
  have hall : ∑ ω, π ω * ctdShock δ ω = -δ + 2 * δ * allDearProb π := by
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, ← Finset.mul_sum, ← Finset.sum_filter]
    unfold allDearProb
    ring
  -- conditional sum given the grade is dear
  have hT : ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω g = true), π ω * ctdShock δ ω =
      -δ * (1 / 2) + 2 * δ * allDearProb π := by
    rw [Finset.sum_congr rfl (fun ω _ => hrew ω), Finset.sum_add_distrib, ← Finset.sum_mul,
      hfair, ← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
    have hsame : (Finset.univ.filter fun ω : ι → Bool => ω g = true ∧ ∀ j, ω j = true) =
        Finset.univ.filter fun ω : ι → Bool => ∀ j, ω j = true := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h g, h⟩⟩
    rw [hsame]
    unfold allDearProb
    ring
  -- probability that the grade is cheap
  have heq : (Finset.univ.filter fun ω : ι → Bool => ¬ ω g = true) =
      Finset.univ.filter fun ω : ι → Bool => ω g = false := by
    ext ω
    simp
  have hfalse : ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω g = false), π ω = 1 / 2 := by
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι → Bool))
      (fun ω : ι → Bool => ω g = true) π
    rw [hfair, hsum, heq] at htot
    linarith
  -- conditional sum given the grade is cheap
  have hF : ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω g = false), π ω * ctdShock δ ω =
      -δ * (1 / 2) := by
    have hcheap : ∀ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω g = false),
        π ω * ctdShock δ ω = π ω * -δ := by
      intro ω hω
      have hω' : ω g = false := by simpa using hω
      unfold ctdShock
      rw [if_neg]
      intro hallω
      rw [hallω g] at hω'
      exact Bool.noConfusion hω'
    rw [Finset.sum_congr rfl hcheap, ← Finset.sum_mul, hfalse]
    ring
  -- mean of the grade's own shock
  have hG : ∑ ω, π ω * gradeShock δ ω g = 0 := by
    simp_rw [hgrade]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, ← Finset.mul_sum, ← Finset.sum_filter,
      hfair]
    ring
  refine ⟨hall, ?_, ?_, ?_⟩
  · rw [hT, hall]
    ring
  · rw [hF, hall]
    ring
  · simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hG, hall]
    ring

/-- **Pooled-market liquidity through the cost bound.** Pooling `n` grades into one
CTD-settled contract (with all grades' hedgers and insiders trading it) is liquid whenever
the cost bound `T_n = α · 2δ/2ⁿ + c + ρ · δ(1 - 2/2ⁿ)` is within the hedging benefit; and
the converse holds under the threshold-equality bound `c ≤ (1 - α) · 2δ/2ⁿ` (a solvent quote
serving both groups additionally requires strict inequality `c < (1 - α) · 2δ/2ⁿ`). -/
theorem pooled_liquid_iff {lam inf δ c b ρ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hlam : 0 < lam)
    (hinf : 0 < inf) (hδ : 0 < δ) (hc : 0 ≤ c) :
    (pooledCost (advShare lam inf) ρ δ c n ≤ b →
        Liquid (n * lam) (n * inf) (poolEdge δ n) c (b - ρ * poolBasis δ n)) ∧
      (c ≤ (1 - advShare lam inf) * poolEdge δ n →
        (Liquid (n * lam) (n * inf) (poolEdge δ n) c (b - ρ * poolBasis δ n) ↔
          pooledCost (advShare lam inf) ρ δ c n ≤ b)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hedge : 0 < poolEdge δ n := by
    unfold poolEdge
    positivity
  have hshare : advShare (n * lam) (n * inf) = advShare lam inf := by
    unfold advShare
    rw [← mul_add, mul_div_mul_left _ _ (ne_of_gt hn')]
  have hliq := liquid_iff (b := b - ρ * poolBasis δ n) (mul_pos hn' hlam) (mul_pos hn' hinf)
    hedge hc
  rw [hshare] at hliq
  constructor
  · intro h
    rw [hliq]
    left
    unfold pooledCost at h
    linarith
  · intro hreg
    rw [hliq]
    unfold pooledCost
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · linarith
      · have : advShare lam inf * poolEdge δ n + c ≤ poolEdge δ n := by linarith
        linarith
    · intro h
      left
      linarith

/-- **Exact pooled threshold.** The pooled CTD-settled market is liquid if and only if the
hedging benefit reaches `L_n = pooledThreshold`, with no restriction on the inventory cost.
The cost bound always dominates, `L_n ≤ T_n`, and the two thresholds coincide if and only if
`c ≤ (1 - α) · 2δ/2ⁿ` (at boundary equality `c = (1 - α) · 2δ/2ⁿ`, `T_n` is exact even though
the solvent quote `h = 2δ/2ⁿ` prices informed orders out). -/
theorem pooled_liquid_iff_exact {lam inf δ c b ρ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hlam : 0 < lam)
    (hinf : 0 < inf) (hδ : 0 < δ) (hc : 0 ≤ c) :
    (Liquid (n * lam) (n * inf) (poolEdge δ n) c (b - ρ * poolBasis δ n) ↔
        pooledThreshold (advShare lam inf) ρ δ c n ≤ b) ∧
      pooledThreshold (advShare lam inf) ρ δ c n ≤ pooledCost (advShare lam inf) ρ δ c n ∧
      (pooledThreshold (advShare lam inf) ρ δ c n = pooledCost (advShare lam inf) ρ δ c n ↔
        c ≤ (1 - advShare lam inf) * poolEdge δ n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hedge : 0 < poolEdge δ n := by
    unfold poolEdge
    positivity
  have hsum : 0 < inf + lam := by linarith
  have hα : 0 < advShare lam inf := div_pos hinf hsum
  have hshare : advShare (n * lam) (n * inf) = advShare lam inf := by
    unfold advShare
    rw [← mul_add, mul_div_mul_left _ _ (ne_of_gt hn')]
  have hliq := liquid_iff_floor (b := b - ρ * poolBasis δ n) (mul_pos hn' hlam)
    (mul_pos hn' hinf) hedge hc
  rw [hshare] at hliq
  have hαE : 0 < advShare lam inf * poolEdge δ n := mul_pos hα hedge
  refine ⟨?_, ?_, ?_⟩
  · rw [hliq]
    unfold pooledThreshold
    constructor <;> intro h <;> linarith
  · unfold pooledThreshold pooledCost exactFloor
    have := min_le_left (advShare lam inf * poolEdge δ n + c) (max (poolEdge δ n) c)
    linarith
  · unfold pooledThreshold pooledCost exactFloor
    constructor
    · intro h
      have h1 : min (advShare lam inf * poolEdge δ n + c) (max (poolEdge δ n) c) =
          advShare lam inf * poolEdge δ n + c := by linarith
      have h2 : advShare lam inf * poolEdge δ n + c ≤ max (poolEdge δ n) c := by
        rw [← h1]
        exact min_le_right _ _
      rcases le_max_iff.mp h2 with h3 | h3
      · linarith
      · linarith
    · intro h
      have h2 : advShare lam inf * poolEdge δ n + c ≤ max (poolEdge δ n) c :=
        le_trans (by linarith) (le_max_left _ _)
      rw [min_eq_left h2]
      ring

/-- **Monotonicity of the cost bound.** Widening the CTD basket by one grade strictly
lowers the cost bound `T_n` if and only if the informed share exceeds the hedgers' basis
aversion (`ρ < α`); it strictly raises it if and only if `α < ρ`.  This is a statement about
`T_n`, which coincides with the actual threshold iff `c ≤ (1 - α) · 2δ/2ⁿ`. -/
theorem pooling_monotone_iff {α ρ δ c : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (pooledCost α ρ δ c (n + 1) < pooledCost α ρ δ c n ↔ ρ < α) ∧
      (pooledCost α ρ δ c n < pooledCost α ρ δ c (n + 1) ↔ α < ρ) := by
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  have hdiff : pooledCost α ρ δ c n - pooledCost α ρ δ c (n + 1) = (α - ρ) * (δ / 2 ^ n) := by
    unfold pooledCost poolEdge poolBasis
    rw [pow_succ]
    field_simp
    ring
  have hpos : 0 < δ / 2 ^ n := div_pos hδ hpow
  constructor
  · constructor
    · intro h
      have h1 : 0 < (α - ρ) * (δ / 2 ^ n) := by linarith
      have := (mul_pos_iff_of_pos_right hpos).mp h1
      linarith
    · intro h
      have : 0 < (α - ρ) * (δ / 2 ^ n) := mul_pos (by linarith) hpos
      linarith
  · constructor
    · intro h
      have h1 : 0 < (ρ - α) * (δ / 2 ^ n) := by nlinarith
      have := (mul_pos_iff_of_pos_right hpos).mp h1
      linarith
    · intro h
      have : 0 < (ρ - α) * (δ / 2 ^ n) := mul_pos (by linarith) hpos
      nlinarith

/-- **Cost comparison (unconditional algebra).** The pooled cost bound lies strictly below
the fragmented joint-participation floor `α δ + c_f` if and only if the basis cost net of
the adverse-selection saving, `(ρ - α) · δ(1 - 2/2ⁿ)`, is strictly less than the inventory
saving `c_f - c_p`.  This compares two cost expressions; by itself it does not establish
that any benefit level separates a frozen fragmented market from a liquid pooled one. -/
theorem pooledCost_lt_fragmented_iff (α ρ δ cf cp : ℝ) (n : ℕ) :
    pooledCost α ρ δ cp n < α * δ + cf ↔ (ρ - α) * poolBasis δ n < cf - cp := by
  have hid : poolEdge δ n = δ - poolBasis δ n := by
    unfold poolEdge poolBasis
    ring
  unfold pooledCost
  rw [hid]
  constructor <;> intro h <;> nlinarith

/-- **Standardization pooling theorem.** For every benefit level `b`, the fragmented
single-grade market is frozen while the pooled CTD-settled market is liquid if and only if
`L_n(c_p) ≤ b < exactFloor α δ c_f`.  Hence a benefit level at which pooling moves the
market from frozen to liquid exists if and only if the pooled exact threshold lies strictly
below the fragmented exact threshold.  Under the sufficient threshold-equality bounds
`c_p ≤ (1 - α) · 2δ/2ⁿ` and `c_f ≤ (1 - α) δ`, interval existence reduces to the cost
comparison `(ρ - α) · δ(1 - 2/2ⁿ) < c_f - c_p`. -/
theorem standardization_pooling {lam inf δ cf cp ρ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hlam : 0 < lam) (hinf : 0 < inf) (hδ : 0 < δ) (hcf : 0 ≤ cf) (hcp : 0 ≤ cp) :
    (∀ b : ℝ, (¬ Liquid lam inf δ cf b ∧
          Liquid (n * lam) (n * inf) (poolEdge δ n) cp (b - ρ * poolBasis δ n)) ↔
        (pooledThreshold (advShare lam inf) ρ δ cp n ≤ b ∧
          b < exactFloor (advShare lam inf) δ cf)) ∧
      ((∃ b : ℝ, ¬ Liquid lam inf δ cf b ∧
          Liquid (n * lam) (n * inf) (poolEdge δ n) cp (b - ρ * poolBasis δ n)) ↔
        pooledThreshold (advShare lam inf) ρ δ cp n < exactFloor (advShare lam inf) δ cf) ∧
      (cp ≤ (1 - advShare lam inf) * poolEdge δ n → cf ≤ (1 - advShare lam inf) * δ →
        ((∃ b : ℝ, ¬ Liquid lam inf δ cf b ∧
            Liquid (n * lam) (n * inf) (poolEdge δ n) cp (b - ρ * poolBasis δ n)) ↔
          (ρ - advShare lam inf) * poolBasis δ n < cf - cp)) := by
  have hpt : ∀ b : ℝ, (¬ Liquid lam inf δ cf b ∧
        Liquid (n * lam) (n * inf) (poolEdge δ n) cp (b - ρ * poolBasis δ n)) ↔
      (pooledThreshold (advShare lam inf) ρ δ cp n ≤ b ∧
        b < exactFloor (advShare lam inf) δ cf) := by
    intro b
    rw [liquid_iff_floor hlam hinf hδ hcf,
      (pooled_liquid_iff_exact (b := b) (ρ := ρ) hn hlam hinf hδ hcp).1, not_le]
    exact and_comm
  have hex : (∃ b : ℝ, ¬ Liquid lam inf δ cf b ∧
        Liquid (n * lam) (n * inf) (poolEdge δ n) cp (b - ρ * poolBasis δ n)) ↔
      pooledThreshold (advShare lam inf) ρ δ cp n < exactFloor (advShare lam inf) δ cf := by
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨h1, h2⟩ := (hpt b).mp hb
      exact lt_of_le_of_lt h1 h2
    · intro h
      exact ⟨_, (hpt _).mpr ⟨le_rfl, h⟩⟩
  refine ⟨hpt, hex, fun hregp hregf => ?_⟩
  have hfloor : exactFloor (advShare lam inf) δ cf = advShare lam inf * δ + cf := by
    unfold exactFloor
    exact min_eq_left (le_trans (by linarith) (le_max_left _ _))
  rw [hex, ((pooled_liquid_iff_exact (b := 0) (ρ := ρ) hn hlam hinf hδ hcp).2.2).mpr hregp,
    hfloor]
  exact pooledCost_lt_fragmented_iff _ _ _ _ _ _

/-- **Eventual affordability of the cost bound.** When the informed share exceeds basis
aversion (`ρ < α`), some basket size makes the joint-participation cost `T_n` affordable if
and only if the hedging benefit strictly exceeds `ρ δ + c`.  This bounds `T_n`, not actual
liquidity: with a positive inventory cost the actual threshold can lie below `ρ δ + c`
(see `pooled_threshold_tail` and `pooling_exclusion_witness`). -/
theorem pooling_eventually_liquid_iff {α ρ δ c b : ℝ} (hδ : 0 < δ) (hρα : ρ < α) :
    (∃ n : ℕ, 1 ≤ n ∧ pooledCost α ρ δ c n ≤ b) ↔ ρ * δ + c < b := by
  have hform : ∀ n : ℕ, pooledCost α ρ δ c n = ρ * δ + c + (α - ρ) * (2 * δ) * (1 / 2) ^ n := by
    intro n
    have hpow : (0 : ℝ) < 2 ^ n := by positivity
    unfold pooledCost poolEdge poolBasis
    rw [one_div, inv_pow]
    field_simp
    ring
  have hK : 0 < (α - ρ) * (2 * δ) := mul_pos (by linarith) (by linarith)
  constructor
  · rintro ⟨n, -, h⟩
    rw [hform] at h
    have : 0 < (α - ρ) * (2 * δ) * (1 / 2) ^ n := mul_pos hK (by positivity)
    linarith
  · intro h
    have hε : 0 < (b - ρ * δ - c) / ((α - ρ) * (2 * δ)) := div_pos (by linarith) hK
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n + 1, Nat.le_add_left 1 n, ?_⟩
    rw [hform]
    rw [lt_div_iff₀ hK] at hn
    have h1 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    have h2 : (α - ρ) * (2 * δ) * (1 / 2) ^ (n + 1) ≤ (α - ρ) * (2 * δ) * (1 / 2) ^ n :=
      mul_le_mul_of_nonneg_left h1 hK.le
    linarith

/-- **Exact pooling with zero inventory cost.** When trades carry no inventory cost the cost
bound is the actual threshold at every basket size, so the pooling comparison is exact for
actual liquidity: the pooled market is liquid if and only if `T_n(0) ≤ b`; if `ρ < α` some
basket size is liquid if and only if `b > ρ δ`; and if `ρ ≤ α` liquidity at `n` grades is
preserved at `n + 1` grades. -/
theorem pooling_zero_inventory_exact {lam inf δ b ρ : ℝ} (hlam : 0 < lam) (hinf : 0 < inf)
    (hδ : 0 < δ) :
    (∀ n : ℕ, 1 ≤ n →
        (Liquid (n * lam) (n * inf) (poolEdge δ n) 0 (b - ρ * poolBasis δ n) ↔
          pooledCost (advShare lam inf) ρ δ 0 n ≤ b)) ∧
      (ρ < advShare lam inf →
        ((∃ n : ℕ, 1 ≤ n ∧
            Liquid (n * lam) (n * inf) (poolEdge δ n) 0 (b - ρ * poolBasis δ n)) ↔
          ρ * δ < b)) ∧
      (ρ ≤ advShare lam inf → ∀ n : ℕ, 1 ≤ n →
        Liquid (n * lam) (n * inf) (poolEdge δ n) 0 (b - ρ * poolBasis δ n) →
        Liquid ((n + 1 : ℕ) * lam) ((n + 1 : ℕ) * inf) (poolEdge δ (n + 1)) 0
          (b - ρ * poolBasis δ (n + 1))) := by
  have hsum : 0 < inf + lam := by linarith
  have hα1 : advShare lam inf ≤ 1 := by
    unfold advShare
    rw [div_le_one hsum]
    linarith
  have hexact : ∀ n : ℕ, 1 ≤ n →
      (Liquid (n * lam) (n * inf) (poolEdge δ n) 0 (b - ρ * poolBasis δ n) ↔
        pooledCost (advShare lam inf) ρ δ 0 n ≤ b) := by
    intro n hn
    have hedge : 0 < poolEdge δ n := by
      unfold poolEdge
      positivity
    exact (pooled_liquid_iff (b := b) (ρ := ρ) hn hlam hinf hδ le_rfl).2
      (mul_nonneg (by linarith) hedge.le)
  refine ⟨hexact, fun hρα => ?_, fun hρα n hn hliq => ?_⟩
  · have hev := pooling_eventually_liquid_iff (c := 0) (b := b) hδ hρα
    rw [add_zero] at hev
    rw [← hev]
    constructor
    · rintro ⟨n, hn, h⟩
      exact ⟨n, hn, (hexact n hn).mp h⟩
    · rintro ⟨n, hn, h⟩
      exact ⟨n, hn, (hexact n hn).mpr h⟩
  · have h1 := (hexact n hn).mp hliq
    have hmono : ¬ pooledCost (advShare lam inf) ρ δ 0 n <
        pooledCost (advShare lam inf) ρ δ 0 (n + 1) := by
      rw [(pooling_monotone_iff (c := 0) hδ n).2]
      exact not_lt.mpr hρα
    exact (hexact (n + 1) (Nat.le_add_left 1 n)).mpr (by linarith [not_lt.mp hmono])

/-- **Exclusion tail of the exact threshold.** Once the diluted edge has fallen to the
inventory cost (`2δ/2ⁿ ≤ c`), the actual pooled threshold is `ρ · δ(1 - 2/2ⁿ) + c`: hedgers
are served at an exclusion spread.  For `ρ > 0`, from that basket size on each additional
grade strictly *raises* the actual threshold (`L_n < L_m` for every `m > n`) while staying
strictly below `ρ δ + c` (for `ρ = 0` the tail is flat at `c`).  Thus for `ρ > 0` the
limiting cost `ρ δ + c` is approached strictly from below and is not a lower bound on actual
liquidity, and minimizing `L_k` over `k ≥ 1` reduces to sizes up to the first tail size
(though the optimum can precede that first tail size; see `pooling_exclusion_witness`). -/
theorem pooled_threshold_tail {α ρ δ c : ℝ} {n : ℕ} (hα : 0 ≤ α) (hδ : 0 < δ) (hρ : 0 < ρ)
    (htail : poolEdge δ n ≤ c) :
    pooledThreshold α ρ δ c n = ρ * poolBasis δ n + c ∧
      pooledThreshold α ρ δ c n < pooledThreshold α ρ δ c (n + 1) ∧
      pooledThreshold α ρ δ c (n + 1) < ρ * δ + c ∧
      ∀ m : ℕ, n < m → pooledThreshold α ρ δ c n < pooledThreshold α ρ δ c m := by
  have hbasis : ∀ k : ℕ, poolBasis δ k = δ - poolEdge δ k := by
    intro k
    unfold poolEdge poolBasis
    ring
  have hfloor : ∀ E : ℝ, 0 < E → E ≤ c → exactFloor α E c = c := by
    intro E hE hEc
    have hαE : 0 ≤ α * E := mul_nonneg hα hE.le
    unfold exactFloor
    rw [max_eq_right hEc]
    exact min_eq_right (by linarith)
  have hstep : ∀ k : ℕ, poolEdge δ k ≤ c →
      pooledThreshold α ρ δ c k = ρ * poolBasis δ k + c ∧
        pooledThreshold α ρ δ c k < pooledThreshold α ρ δ c (k + 1) ∧
        pooledThreshold α ρ δ c (k + 1) < ρ * δ + c ∧
        poolEdge δ (k + 1) ≤ c := by
    intro k hk
    have hedge : 0 < poolEdge δ k := by
      unfold poolEdge
      positivity
    have hhalf : poolEdge δ (k + 1) = poolEdge δ k / 2 := by
      unfold poolEdge
      ring
    have hk1 : poolEdge δ (k + 1) ≤ c := by linarith
    have hρE : 0 < ρ * poolEdge δ k := mul_pos hρ hedge
    have h0 : pooledThreshold α ρ δ c k = ρ * poolBasis δ k + c := by
      unfold pooledThreshold
      rw [hfloor _ hedge hk]
    have h1 : pooledThreshold α ρ δ c (k + 1) = ρ * poolBasis δ (k + 1) + c := by
      unfold pooledThreshold
      rw [hfloor _ (by rw [hhalf]; linarith) hk1]
    refine ⟨h0, ?_, ?_, hk1⟩
    · rw [h0, h1, hbasis k, hbasis (k + 1), hhalf]
      nlinarith
    · rw [h1, hbasis (k + 1), hhalf]
      nlinarith
  have hpe : ∀ m : ℕ, n ≤ m → poolEdge δ m ≤ c :=
    fun m hm => Nat.le_induction htail (fun k _ ih => (hstep k ih).2.2.2) m hm
  have hsn := hstep n htail
  refine ⟨hsn.1, hsn.2.1, hsn.2.2.1, fun m hm => ?_⟩
  exact Nat.le_induction hsn.2.1
    (fun k hk ih => lt_trans ih (hstep k (hpe k (Nat.le_of_succ_le hk))).2.1) m hm

/-- **Exclusion overturns naive breadth rules (explicit witnesses).**  With hedger and
informed masses `1` (so `α = 1/2`) and single-grade edge `4`:
(i) for `ρ = 1/4 < α`, inventory cost `1` and benefit `7/4 < ρ δ + c = 2`, the single-grade
market is frozen, the three-grade pool is liquid, and the four-grade pool is frozen again;
(ii) for `ρ = 3/5 > α`, inventory cost `2` and benefit `16/5`, the single-grade market is
frozen while the two-grade pool is liquid;
(iii) for `ρ = 2/5 < α`, inventory cost `7/4` and benefit `14/5`, `n = 3` is the first size
with `2δ/2ⁿ ≤ c` (`δ₂ = 2 > 7/4`, `δ₃ = 1 ≤ 7/4`), yet the two-grade pool is liquid while
stepping into `n = 3` already freezes trading. -/
theorem pooling_exclusion_witness :
    (¬ Liquid 1 1 4 1 (7 / 4) ∧
        Liquid ((3 : ℕ) * 1) ((3 : ℕ) * 1) (poolEdge 4 3) 1 (7 / 4 - 1 / 4 * poolBasis 4 3) ∧
        ¬ Liquid ((4 : ℕ) * 1) ((4 : ℕ) * 1) (poolEdge 4 4) 1
          (7 / 4 - 1 / 4 * poolBasis 4 4)) ∧
      (¬ Liquid 1 1 4 2 (16 / 5) ∧
        Liquid ((2 : ℕ) * 1) ((2 : ℕ) * 1) (poolEdge 4 2) 2
          (16 / 5 - 3 / 5 * poolBasis 4 2)) ∧
      (7 / 4 < poolEdge 4 2 ∧ poolEdge 4 3 ≤ 7 / 4 ∧
        Liquid ((2 : ℕ) * 1) ((2 : ℕ) * 1) (poolEdge 4 2) (7 / 4)
          (14 / 5 - 2 / 5 * poolBasis 4 2) ∧
        ¬ Liquid ((3 : ℕ) * 1) ((3 : ℕ) * 1) (poolEdge 4 3) (7 / 4)
          (14 / 5 - 2 / 5 * poolBasis 4 3)) := by
  have hα : advShare 1 1 = 1 / 2 := by
    unfold advShare
    norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [liquid_iff_floor (lam := 1) (inf := 1) (δ := 4) (c := 1) (b := 7 / 4) one_pos one_pos
      (by norm_num) (by norm_num), hα]
    unfold exactFloor
    norm_num [min_def, max_def]
  · rw [(pooled_liquid_iff_exact (lam := 1) (inf := 1) (δ := 4) (c := 1) (b := 7 / 4)
      (ρ := 1 / 4) (n := 3) (by norm_num) one_pos one_pos (by norm_num) (by norm_num)).1, hα]
    unfold pooledThreshold exactFloor poolEdge poolBasis
    norm_num [min_def, max_def]
  · rw [(pooled_liquid_iff_exact (lam := 1) (inf := 1) (δ := 4) (c := 1) (b := 7 / 4)
      (ρ := 1 / 4) (n := 4) (by norm_num) one_pos one_pos (by norm_num) (by norm_num)).1, hα]
    unfold pooledThreshold exactFloor poolEdge poolBasis
    norm_num [min_def, max_def]
  · rw [liquid_iff_floor (lam := 1) (inf := 1) (δ := 4) (c := 2) (b := 16 / 5) one_pos one_pos
      (by norm_num) (by norm_num), hα]
    unfold exactFloor
    norm_num [min_def, max_def]
  · rw [(pooled_liquid_iff_exact (lam := 1) (inf := 1) (δ := 4) (c := 2) (b := 16 / 5)
      (ρ := 3 / 5) (n := 2) (by norm_num) one_pos one_pos (by norm_num) (by norm_num)).1, hα]
    unfold pooledThreshold exactFloor poolEdge poolBasis
    norm_num [min_def, max_def]
  · unfold poolEdge
    norm_num
  · unfold poolEdge
    norm_num
  · rw [(pooled_liquid_iff_exact (lam := 1) (inf := 1) (δ := 4) (c := 7 / 4) (b := 14 / 5)
      (ρ := 2 / 5) (n := 2) (by norm_num) one_pos one_pos (by norm_num) (by norm_num)).1, hα]
    unfold pooledThreshold exactFloor poolEdge poolBasis
    norm_num [min_def, max_def]
  · rw [(pooled_liquid_iff_exact (lam := 1) (inf := 1) (δ := 4) (c := 7 / 4) (b := 14 / 5)
      (ρ := 2 / 5) (n := 3) (by norm_num) one_pos one_pos (by norm_num) (by norm_num)).1, hα]
    unfold pooledThreshold exactFloor poolEdge poolBasis
    norm_num [min_def, max_def]

end LiquidComputeDerivatives
