import Mathlib

/-!
# Arbitrage-free pricing of non-storable compute derivatives

An idle GPU-hour perishes instantly, so the cash-and-carry leg of the classical
cost-of-carry argument is unavailable.  What survives is (i) a no-arbitrage corridor
`[m, v̄]` pinned by the marginal cost `m` of running a GPU and the price ceiling `v̄`
reached when cluster capacity binds, (ii) sharp super-hedging and sub-hedging bounds for calls and
puts written on the capped spot, (iii) a capacity-call representation of the forward
scarcity premium, and (iv) a physical-versus-cash parity corridor set by delivery friction.
-/

namespace LiquidComputeDerivatives

open Finset

variable {Ω : Type*}

/-- Time-`T` profit of cash-and-carry: buy one compute-hour at `S₀` financed at gross rate
`R`, carry it (only a fraction `δ` survives), deliver the survivors into a forward at `F`. -/
def carryProfit (δ S₀ R F : ℝ) : ℝ := δ * F - S₀ * R

/-- A pricing (risk-neutral) measure on a finite state space. -/
def IsPricing [Fintype Ω] (π : Ω → ℝ) : Prop := (∀ ω, 0 ≤ π ω) ∧ ∑ ω, π ω = 1

/-- Expectation under the weights `π`. -/
def expect [Fintype Ω] (π X : Ω → ℝ) : ℝ := ∑ ω, π ω * X ω

/-- Competitive spot price of compute: linear inverse demand `a - b * Q`, hard capacity `K`,
marginal running cost `m`. -/
noncomputable def spotPrice (a b K m : ℝ) : ℝ := max m (a - b * K)

/-- Probability that the cluster is capacity-constrained (spot strictly above marginal
cost). -/
noncomputable def scarceProb [Fintype Ω] (π S : Ω → ℝ) (m : ℝ) : ℝ :=
  ∑ ω, π ω * (if m < S ω then 1 else 0)

/-- **Cost-of-carry and perishability.** With survival fraction `δ > 0`, cash-and-carry is
profitable exactly when the forward exceeds the perishability-adjusted carry bound
`S₀ R / δ`.  This cash-and-carry upper bound on the forward is vacuous (no forward price,
however high, makes carry profitable) if and only if the good is fully perishable.  The
statement concerns the upper (contango) side only: it says nothing about reverse carry,
which would require borrowing or short-selling the spot good. -/
theorem carry_bound_vacuous_iff {δ S₀ R : ℝ} (hδ : 0 ≤ δ) (hS : 0 < S₀) (hR : 0 < R) :
    (0 < δ → ∀ F : ℝ, (0 < carryProfit δ S₀ R F ↔ S₀ * R / δ < F)) ∧
      ((∀ F : ℝ, carryProfit δ S₀ R F ≤ 0) ↔ δ = 0) := by
  unfold carryProfit
  constructor
  · intro hpos F
    rw [div_lt_iff₀ hpos]
    constructor <;> intro h <;> linarith
  · constructor
    · intro h
      by_contra hne
      have h1 := h ((S₀ * R + 1) / δ)
      rw [mul_div_cancel₀ _ hne] at h1
      linarith
    · rintro rfl F
      have := mul_pos hS hR
      linarith

/-- **Forward corridor.** Under any pricing measure, the forward price of a spot confined
to `[m, v̄]` lies in `[m, v̄]`. -/
theorem forward_corridor [Fintype Ω] {π S : Ω → ℝ} {m v : ℝ} (hπ : IsPricing π)
    (hS : ∀ ω, m ≤ S ω ∧ S ω ≤ v) : m ≤ expect π S ∧ expect π S ≤ v := by
  simp only [expect]
  constructor
  · calc m = ∑ ω, π ω * m := by rw [← Finset.sum_mul, hπ.2, one_mul]
      _ ≤ ∑ ω, π ω * S ω :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hS ω).1 (hπ.1 ω)
  · calc ∑ ω, π ω * S ω ≤ ∑ ω, π ω * v :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hS ω).2 (hπ.1 ω)
      _ = v := by rw [← Finset.sum_mul, hπ.2, one_mul]

/-- **Fundamental theorem for the compute forward.** When the spot at delivery is confined
to `[m, v̄]` and both the slack price `m` and the capped price `v̄` are possible, a forward
price `F` admits no arbitrage (a position `a` with non-negative payoff `a * (S - F)` in
every state and positive payoff in some state) if and only if `m < F < v̄`.  Today's spot
plays no role. -/
theorem forward_noArb_iff {S : Ω → ℝ} {m v F : ℝ} (hmv : m < v)
    (hS : ∀ ω, m ≤ S ω ∧ S ω ≤ v) {ωm ωv : Ω} (hm : S ωm = m) (hv : S ωv = v) :
    (¬ ∃ a : ℝ, (∀ ω, 0 ≤ a * (S ω - F)) ∧ ∃ ω, 0 < a * (S ω - F)) ↔ m < F ∧ F < v := by
  constructor
  · intro h
    constructor
    · by_contra hFm
      push Not at hFm
      exact h ⟨1, fun ω => by have := (hS ω).1; linarith, ωv, by rw [hv]; linarith⟩
    · by_contra hFv
      push Not at hFv
      exact h ⟨-1, fun ω => by have := (hS ω).2; linarith, ωm, by rw [hm]; linarith⟩
  · rintro ⟨h1, h2⟩ ⟨a, hall, ω, hω⟩
    have ha1 := hall ωm
    have ha2 := hall ωv
    rw [hm] at ha1
    rw [hv] at ha2
    have hale : a ≤ 0 := by
      by_contra hc
      push Not at hc
      have : a * (m - F) < 0 := mul_neg_of_pos_of_neg hc (by linarith)
      linarith
    have hage : 0 ≤ a := by
      by_contra hc
      push Not at hc
      have : a * (v - F) < 0 := mul_neg_of_neg_of_pos hc (by linarith)
      linarith
    have ha0 : a = 0 := le_antisymm hale hage
    rw [ha0, zero_mul] at hω
    exact lt_irrefl _ hω

/-- **Exactness of the forward corridor.** A forward price is strictly inside the corridor
if and only if it is the mean of a full-support two-point pricing measure on the slack
price `m` and the capped price `v̄`. -/
theorem forward_corridor_exact {m v F : ℝ} (hmv : m < v) :
    (m < F ∧ F < v) ↔ ∃ q : ℝ, 0 < q ∧ q < 1 ∧ F = (1 - q) * m + q * v := by
  have hd : 0 < v - m := by linarith
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(F - m) / (v - m), div_pos (by linarith) hd, ?_, ?_⟩
    · rw [div_lt_one hd]
      linarith
    · field_simp
      ring
  · rintro ⟨q, hq0, hq1, rfl⟩
    constructor <;> nlinarith

/-- **Super-hedge of a capped call.** On the corridor `[m, v̄]`, a call struck at `X` is
dominated state by state by `(v̄ - X) / (v̄ - m)` forwards' worth of spot above `m`. -/
theorem call_superhedge {m v X S : ℝ} (hmv : m < v) (hX : m ≤ X ∧ X ≤ v)
    (hS : m ≤ S ∧ S ≤ v) : max (S - X) 0 ≤ (v - X) / (v - m) * (S - m) := by
  have hd : 0 < v - m := by linarith
  have hfrac : 0 ≤ (v - X) / (v - m) := div_nonneg (by linarith) hd.le
  apply max_le
  · have h1 : S - X = (v - X) / (v - m) * (S - m) - (X - m) * (v - S) / (v - m) := by
      field_simp
      ring
    have h2 : 0 ≤ (X - m) * (v - S) / (v - m) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
    linarith
  · exact mul_nonneg hfrac (by linarith)

/-- **Arbitrage outside the call corridor.** If the (forward-settled) call premium `C`
exceeds the chord bound, selling the call and buying `(v̄ - X) / (v̄ - m)` forwards earns a
strictly positive amount in every state; if `C` is below intrinsic forward value, buying the
call (and selling one forward when it is in the money) does. -/
theorem call_outside_corridor_arbitrage {m v X F C : ℝ} (hmv : m < v)
    (hX : m ≤ X ∧ X ≤ v) :
    ((v - X) * (F - m) / (v - m) < C →
        ∀ S, m ≤ S ∧ S ≤ v → 0 < C - max (S - X) 0 + (v - X) / (v - m) * (S - F)) ∧
      (C < 0 → ∀ S : ℝ, 0 < max (S - X) 0 - C) ∧
      (C < F - X → ∀ S : ℝ, 0 < max (S - X) 0 - C - (S - F)) := by
  refine ⟨fun hC S hS => ?_, fun hC S => ?_, fun hC S => ?_⟩
  · have h1 := call_superhedge hmv hX hS
    have h2 : (v - X) * (F - m) / (v - m) =
        (v - X) / (v - m) * (S - m) - (v - X) / (v - m) * (S - F) := by ring
    linarith
  · have := le_max_right (S - X) 0
    linarith
  · have := le_max_left (S - X) 0
    linarith

/-- **Capped-call corridor.** Under any pricing measure with forward `F` on a spot confined
to `[m, v̄]`, the forward-settled call value lies between intrinsic forward value and the
chord bound `(v̄ - X)(F - m) / (v̄ - m)`. -/
theorem call_corridor [Fintype Ω] {π S : Ω → ℝ} {m v X : ℝ} (hπ : IsPricing π)
    (hmv : m < v) (hX : m ≤ X ∧ X ≤ v) (hS : ∀ ω, m ≤ S ω ∧ S ω ≤ v) :
    max (expect π S - X) 0 ≤ expect π (fun ω => max (S ω - X) 0) ∧
      expect π (fun ω => max (S ω - X) 0) ≤ (v - X) * (expect π S - m) / (v - m) := by
  simp only [expect]
  refine ⟨max_le ?_ ?_, ?_⟩
  · have h1 : ∑ ω, π ω * S ω - X = ∑ ω, π ω * (S ω - X) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hπ.2, one_mul]
    rw [h1]
    exact Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (le_max_left _ _) (hπ.1 ω)
  · exact Finset.sum_nonneg fun ω _ => mul_nonneg (hπ.1 ω) (le_max_right _ _)
  · have h1 : (v - X) * (∑ ω, π ω * S ω - m) / (v - m) =
        ∑ ω, π ω * ((v - X) / (v - m) * (S ω - m)) := by
      have h2 : ∑ ω, π ω * S ω - m = ∑ ω, π ω * (S ω - m) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, hπ.2, one_mul]
      rw [h2, mul_div_right_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [h1]
    exact Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (call_superhedge hmv hX (hS ω)) (hπ.1 ω)

/-- **Sharpness of the call corridor.** Every premium between intrinsic forward value and
the chord bound is the call value under some pricing measure supported on the three spot
levels `m`, `F`, `v̄` with forward exactly `F`. -/
theorem call_corridor_attained {m v X F C : ℝ} (hmv : m < v) (hX : m ≤ X ∧ X ≤ v)
    (hF : m ≤ F ∧ F ≤ v) (hC : max (F - X) 0 ≤ C ∧ C ≤ (v - X) * (F - m) / (v - m)) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ a * m + b * F + c * v = F ∧
      a * max (m - X) 0 + b * max (F - X) 0 + c * max (v - X) 0 = C := by
  have hd : 0 < v - m := by linarith
  have hd' : v - m ≠ 0 := ne_of_gt hd
  set L := max (F - X) 0 with hL
  set U := (v - X) * (F - m) / (v - m) with hU
  have hmX : max (m - X) 0 = 0 := max_eq_right (by linarith)
  have hvX : max (v - X) 0 = v - X := max_eq_left (by linarith)
  have hLU : L ≤ U := le_trans hC.1 hC.2
  rw [hmX, hvX]
  rcases hLU.eq_or_lt with heq | hlt
  · refine ⟨0, 1, 0, le_refl _, zero_le_one, le_refl _, by ring, by ring, ?_⟩
    have : C = L := le_antisymm (by rw [heq]; exact hC.2) hC.1
    rw [this]
    ring
  · have hUL : 0 < U - L := by linarith
    have hUL' : U - L ≠ 0 := ne_of_gt hUL
    set t := (C - L) / (U - L) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hC.1]) hUL.le
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one hUL]
      linarith [hC.2]
    refine ⟨t * ((v - F) / (v - m)), 1 - t, t * ((F - m) / (v - m)),
      mul_nonneg ht0 (div_nonneg (by linarith) hd.le), by linarith,
      mul_nonneg ht0 (div_nonneg (by linarith) hd.le), ?_, ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      ring
    · have h1 : t * ((F - m) / (v - m)) * (v - X) = t * U := by
        rw [hU]
        ring
      have h2 : t * (U - L) = C - L := by
        rw [ht]
        field_simp
      rw [mul_zero, zero_add, h1]
      linarith

/-- **Put-call parity and the capped-put corridor.** Parity holds relative to the forward
(not the spot), so it survives perishability; together with the call corridor it yields the
sharp put corridor `max (X - F) 0 ≤ P ≤ (X - m)(v̄ - F) / (v̄ - m)`. -/
theorem put_corridor [Fintype Ω] {π S : Ω → ℝ} {m v X : ℝ} (hπ : IsPricing π)
    (hmv : m < v) (hX : m ≤ X ∧ X ≤ v) (hS : ∀ ω, m ≤ S ω ∧ S ω ≤ v) :
    expect π (fun ω => max (S ω - X) 0) - expect π (fun ω => max (X - S ω) 0) =
        expect π S - X ∧
      max (X - expect π S) 0 ≤ expect π (fun ω => max (X - S ω) 0) ∧
      expect π (fun ω => max (X - S ω) 0) ≤ (X - m) * (v - expect π S) / (v - m) := by
  have hd : 0 < v - m := by linarith
  have hd' : v - m ≠ 0 := ne_of_gt hd
  have hpar : expect π (fun ω => max (S ω - X) 0) - expect π (fun ω => max (X - S ω) 0) =
      expect π S - X := by
    simp only [expect]
    rw [← Finset.sum_sub_distrib]
    have h1 : ∑ ω, π ω * S ω - X = ∑ ω, π ω * (S ω - X) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hπ.2, one_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← mul_sub]
    congr 1
    rcases le_total (S ω) X with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  obtain ⟨hlo, hhi⟩ := call_corridor hπ hmv hX hS
  refine ⟨hpar, max_le ?_ ?_, ?_⟩
  · have := le_max_right (expect π S - X) 0
    linarith
  · have := le_max_left (expect π S - X) 0
    linarith
  · have h2 : (X - m) * (v - expect π S) / (v - m) =
        (v - X) * (expect π S - m) / (v - m) - (expect π S - X) := by
      field_simp
      ring
    linarith

/-- **Spot clearing under a hard capacity ceiling.** With linear inverse demand
`P = a - b * Q`, capacity `K`, and perishable supply offered whenever price covers marginal
cost `m`, the market-clearing price is unique and equals `max m (a - b * K)`; a scarcity
rent `P > m` can arise only at full utilization `Q = K`. -/
theorem spot_clearing_eq {a b K m P Q : ℝ} (hb : 0 < b) (hP : P = a - b * Q)
    (hclear : (Q = K ∧ m ≤ P) ∨ (Q < K ∧ P = m)) :
    P = spotPrice a b K m ∧ (m < P → Q = K) := by
  unfold spotPrice
  rcases hclear with ⟨hQK, hmP⟩ | ⟨hQK, hPm⟩
  · refine ⟨?_, fun _ => hQK⟩
    rw [hQK] at hP
    rw [← hP, max_eq_right hmP]
  · refine ⟨?_, fun h => absurd hPm (ne_of_gt h)⟩
    have : a - b * K < a - b * Q := by nlinarith
    rw [max_eq_left (by linarith), hPm]

/-- **The scarcity premium is a capacity call.** The forward premium over marginal cost
equals the value of a call on the demand intercept struck at the capacity-clearing level
`b * K + m`. -/
theorem scarcity_premium_is_capacity_call [Fintype Ω] {π a : Ω → ℝ} {b K m : ℝ}
    (hπ : IsPricing π) :
    expect π (fun ω => spotPrice (a ω) b K m) - m =
      expect π (fun ω => max (a ω - (b * K + m)) 0) := by
  simp only [expect, spotPrice]
  have h1 : ∑ ω, π ω * max m (a ω - b * K) - m = ∑ ω, π ω * (max m (a ω - b * K) - m) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hπ.2, one_mul]
  rw [h1]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  rcases le_total m (a ω - b * K) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring

/-- **Marginal value of capacity.** Adding `Δ ≥ 0` units of capacity lowers the forward
price by at least `b * Δ` times the post-expansion scarcity probability and at most `b * Δ`
times the pre-expansion scarcity probability. -/
theorem forward_capacity_sandwich [Fintype Ω] {π a : Ω → ℝ} {b K m Δ : ℝ}
    (hπ : IsPricing π) (hb : 0 < b) (hΔ : 0 ≤ Δ) :
    b * Δ * scarceProb π (fun ω => spotPrice (a ω) b (K + Δ) m) m ≤
        expect π (fun ω => spotPrice (a ω) b K m) -
          expect π (fun ω => spotPrice (a ω) b (K + Δ) m) ∧
      expect π (fun ω => spotPrice (a ω) b K m) -
          expect π (fun ω => spotPrice (a ω) b (K + Δ) m) ≤
        b * Δ * scarceProb π (fun ω => spotPrice (a ω) b K m) m := by
  have hbΔ : 0 ≤ b * Δ := mul_nonneg hb.le hΔ
  have key : ∀ A : ℝ,
      b * Δ * (if m < spotPrice A b (K + Δ) m then 1 else 0) ≤
          spotPrice A b K m - spotPrice A b (K + Δ) m ∧
        spotPrice A b K m - spotPrice A b (K + Δ) m ≤
          b * Δ * (if m < spotPrice A b K m then 1 else 0) := by
    intro A
    have hKΔ : A - b * (K + Δ) ≤ A - b * K := by nlinarith
    constructor
    · split_ifs with h
      · unfold spotPrice at h ⊢
        have h' : m < A - b * (K + Δ) := by
          rcases lt_max_iff.mp h with h | h
          · exact absurd h (lt_irrefl _)
          · exact h
        rw [max_eq_right h'.le, max_eq_right (by linarith)]
        nlinarith
      · unfold spotPrice
        have : max m (A - b * (K + Δ)) ≤ max m (A - b * K) := max_le_max le_rfl hKΔ
        linarith
    · split_ifs with h
      · unfold spotPrice at h ⊢
        have h' : m < A - b * K := by
          rcases lt_max_iff.mp h with h | h
          · exact absurd h (lt_irrefl _)
          · exact h
        rw [max_eq_right h'.le]
        have := le_max_right m (A - b * (K + Δ))
        nlinarith
      · unfold spotPrice at h ⊢
        push Not at h
        have h1 : A - b * K ≤ m := le_trans (le_max_right _ _) h
        rw [max_eq_left h1, max_eq_left (by linarith)]
        linarith
  simp only [expect, scarceProb]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun ω _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (key (a ω)).1 (hπ.1 ω)
    linarith
  · refine Finset.sum_le_sum fun ω _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (key (a ω)).2 (hπ.1 ω)
    linarith

/-- **Scarcity-premium bound.** The forward premium over marginal cost is at most the
scarcity probability times the maximal scarcity rent `v̄ - m`. -/
theorem scarcity_premium_le [Fintype Ω] {π S : Ω → ℝ} {m v : ℝ} (hπ : IsPricing π)
    (hS : ∀ ω, m ≤ S ω ∧ S ω ≤ v) :
    expect π S - m ≤ scarceProb π S m * (v - m) := by
  simp only [expect, scarceProb]
  have h1 : ∑ ω, π ω * S ω - m = ∑ ω, π ω * (S ω - m) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hπ.2, one_mul]
  rw [h1, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hπ.1 ω)
  by_cases h : m < S ω
  · rw [if_pos h, one_mul]
    linarith [(hS ω).2]
  · rw [if_neg h, zero_mul]
    push Not at h
    linarith

/-- **Sharp backwardation and contango bounds.** With spot and forward both confined to the
corridor `[m, v̄]`, `m > 0`, the forward-to-spot ratio lies in `[m / v̄, v̄ / m]`; maximal
backwardation `F / S₀ = m / v̄` is attained exactly when today's spot is at the cap and the
forward is at marginal cost. -/
theorem backwardation_bound {m v S₀ F : ℝ} (hm : 0 < m) (hS : m ≤ S₀ ∧ S₀ ≤ v)
    (hF : m ≤ F ∧ F ≤ v) :
    m / v ≤ F / S₀ ∧ F / S₀ ≤ v / m ∧ (F / S₀ = m / v ↔ F = m ∧ S₀ = v) := by
  have hS0 : 0 < S₀ := by linarith
  have hv : 0 < v := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hv hS0]
    nlinarith
  · rw [div_le_div_iff₀ hS0 hm]
    nlinarith
  · rw [div_eq_div_iff (ne_of_gt hS0) (ne_of_gt hv)]
    constructor
    · intro h
      have h1 : m * v ≤ F * v := mul_le_mul_of_nonneg_right hF.1 hv.le
      have h2 : m * S₀ ≤ m * v := mul_le_mul_of_nonneg_left hS.2 hm.le
      have h3 : F * v = m * v := by linarith
      have h4 : m * S₀ = m * v := by linarith
      exact ⟨mul_right_cancel₀ (ne_of_gt hv) h3, mul_left_cancel₀ (ne_of_gt hm) h4⟩
    · rintro ⟨rfl, rfl⟩
      ring

/-- **Physical-versus-cash parity corridor.** Let `κl` be the long's cost of taking and
reselling physical delivery and `κs` the short's cost of sourcing and making delivery.
Neither spread strategy (long physical / short cash-settled, or the reverse) earns a sure
profit in any spot state if and only if `-κl ≤ Fp - Fc ≤ κs`; in particular, with
frictionless delivery the two settlement styles must trade at the same price. -/
theorem physical_cash_parity_corridor {Fp Fc κl κs : ℝ} :
    ((∀ S : ℝ, (S - κl - Fp) + (Fc - S) ≤ 0 ∧ (Fp - S - κs) + (S - Fc) ≤ 0) ↔
        -κl ≤ Fp - Fc ∧ Fp - Fc ≤ κs) ∧
      (κl = 0 → κs = 0 →
        ((∀ S : ℝ, (S - κl - Fp) + (Fc - S) ≤ 0 ∧ (Fp - S - κs) + (S - Fc) ≤ 0) ↔
          Fp = Fc)) := by
  have key : (∀ S : ℝ, (S - κl - Fp) + (Fc - S) ≤ 0 ∧ (Fp - S - κs) + (S - Fc) ≤ 0) ↔
      -κl ≤ Fp - Fc ∧ Fp - Fc ≤ κs := by
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := h 0
      constructor <;> linarith
    · rintro ⟨h1, h2⟩ S
      constructor <;> linarith
  refine ⟨key, fun hl hs => ?_⟩
  rw [key, hl, hs]
  constructor
  · rintro ⟨h1, h2⟩
    linarith
  · rintro rfl
    constructor <;> linarith

/-- **Calendar-spread decoupling.** Compute delivered in two different slots is two
different goods: any pair of forward prices in the corridor is jointly consistent with a
single pricing measure, so no carry relation links the two delivery slots. -/
theorem calendar_decoupling {m v F₁ F₂ : ℝ} (hmv : m < v) (h₁ : m ≤ F₁ ∧ F₁ ≤ v)
    (h₂ : m ≤ F₂ ∧ F₂ ≤ v) :
    ∃ π : Bool × Bool → ℝ, IsPricing π ∧
      expect π (fun ω => if ω.1 then v else m) = F₁ ∧
      expect π (fun ω => if ω.2 then v else m) = F₂ := by
  have hd : 0 < v - m := by linarith
  have hd' : v - m ≠ 0 := ne_of_gt hd
  set q₁ := (F₁ - m) / (v - m) with hq₁
  set q₂ := (F₂ - m) / (v - m) with hq₂
  have hq₁0 : 0 ≤ q₁ := div_nonneg (by linarith) hd.le
  have hq₂0 : 0 ≤ q₂ := div_nonneg (by linarith) hd.le
  have hq₁1 : q₁ ≤ 1 := by rw [hq₁, div_le_one hd]; linarith
  have hq₂1 : q₂ ≤ 1 := by rw [hq₂, div_le_one hd]; linarith
  have e₁ : q₁ * (v - m) = F₁ - m := by rw [hq₁]; field_simp
  have e₂ : q₂ * (v - m) = F₂ - m := by rw [hq₂]; field_simp
  refine ⟨fun ω => (if ω.1 then q₁ else 1 - q₁) * (if ω.2 then q₂ else 1 - q₂), ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> simp <;> apply mul_nonneg <;> linarith
  · simp [Fintype.sum_prod_type]
    ring
  · unfold expect
    simp [Fintype.sum_prod_type]
    linear_combination e₁
  · unfold expect
    simp [Fintype.sum_prod_type]
    linear_combination e₂

end LiquidComputeDerivatives
