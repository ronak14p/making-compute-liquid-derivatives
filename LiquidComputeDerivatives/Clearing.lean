import Mathlib

/-!
# Clearinghouse margining, preemption default and default-waterfall stability

A central counterparty (CCP) clears standardized compute futures.  A defaulting member's
close-out loss `e` is absorbed in the order: the defaulter's initial margin `m`, the
defaulter's guaranty-fund contribution `g`, the CCP's skin-in-the-game `k`, and finally the
survivors' guaranty fund `G`.  This file proves the waterfall accounting and seniority
identities, exact zero-contagion and Cover-`d` sizing thresholds, the wrong-way-risk
amplification of margin posted in compute-correlated collateral, and the
incentive-compatibility bounds that deter strategic (preemption) delivery default,
including the run-proof margin of the supplier default game.
-/

namespace LiquidComputeDerivatives

open Finset

variable {ι : Type*}

/-- Loss left after the defaulter's own initial margin and guaranty-fund contribution. -/
noncomputable def uncovered (e m g : ℝ) : ℝ := max (e - m - g) 0

/-- Aggregate loss reaching mutualized resources when the members in `D` default. -/
noncomputable def residual (e m g : ι → ℝ) (D : Finset ι) : ℝ :=
  ∑ i ∈ D, uncovered (e i) (m i) (g i)

/-- Number of *other* suppliers that default in the profile `σ` (`true` = default). -/
def othersDefault [Fintype ι] [DecidableEq ι] (σ : ι → Bool) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => j ≠ i ∧ σ j = true).card

/-- Supplier `i`'s gain from defaulting rather than delivering: the spot price, pushed up by
`η` per other default through the CCP's replacement purchases, minus the contract price `F`
and the total default penalty `P` (forfeited collateral plus lost franchise value). -/
def defaultGain [Fintype ι] [DecidableEq ι] (S₀ η F P : ℝ) (σ : ι → Bool) (i : ι) : ℝ :=
  S₀ + η * (othersDefault σ i : ℝ) - F - P

/-- Pure-strategy Nash equilibrium of the delivery game (payoff from delivering normalized
to zero); a profile `σ : ι → Bool` assigns each supplier a pure action. -/
def IsDeliveryNash [Fintype ι] [DecidableEq ι] (S₀ η F P : ℝ) (σ : ι → Bool) : Prop :=
  ∀ i, (σ i = true → 0 ≤ defaultGain S₀ η F P σ i) ∧
    (σ i = false → defaultGain S₀ η F P σ i ≤ 0)

/-- **Waterfall conservation.** The five layers (defaulter margin, defaulter guaranty fund,
CCP skin-in-the-game, survivors' guaranty fund, unfunded shortfall) exactly exhaust the
close-out loss. -/
theorem waterfall_conservation {e m g k G : ℝ} (hg : 0 ≤ g) (hk : 0 ≤ k) (hG : 0 ≤ G) :
    min e m + min (max (e - m) 0) g + min (uncovered e m g) k +
        min (max (uncovered e m g - k) 0) G + max (uncovered e m g - k - G) 0 = e := by
  unfold uncovered
  rcases le_total e m with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith : e - m ≤ 0), min_eq_left hg,
      max_eq_right (by linarith : e - m - g ≤ 0), min_eq_left hk,
      max_eq_right (by linarith : (0 : ℝ) - k ≤ 0), min_eq_left hG,
      max_eq_right (by linarith : (0 : ℝ) - k - G ≤ 0)]
    ring
  · rw [min_eq_right h1, max_eq_left (by linarith : 0 ≤ e - m)]
    rcases le_total (e - m) g with h2 | h2
    · rw [min_eq_left h2, max_eq_right (by linarith : e - m - g ≤ 0), min_eq_left hk,
        max_eq_right (by linarith : (0 : ℝ) - k ≤ 0), min_eq_left hG,
        max_eq_right (by linarith : (0 : ℝ) - k - G ≤ 0)]
      ring
    · rw [min_eq_right h2, max_eq_left (by linarith : 0 ≤ e - m - g)]
      rcases le_total (e - m - g) k with h3 | h3
      · rw [min_eq_left h3, max_eq_right (by linarith : e - m - g - k ≤ 0), min_eq_left hG,
          max_eq_right (by linarith : e - m - g - k - G ≤ 0)]
        ring
      · rw [min_eq_right h3, max_eq_left (by linarith : 0 ≤ e - m - g - k)]
        rcases le_total (e - m - g - k) G with h4 | h4
        · rw [min_eq_left h4, max_eq_right (by linarith : e - m - g - k - G ≤ 0)]
          ring
        · rw [min_eq_right h4, max_eq_left (by linarith : 0 ≤ e - m - g - k - G)]
          ring

/-- **Waterfall seniority.** Survivors' mutualized funds are touched only after the
defaulter's margin, the defaulter's guaranty-fund contribution and the CCP's
skin-in-the-game are all fully exhausted. -/
theorem waterfall_seniority {e m g k G : ℝ} (hg : 0 ≤ g) (hk : 0 ≤ k)
    (h : 0 < min (max (uncovered e m g - k) 0) G) :
    min e m = m ∧ min (max (e - m) 0) g = g ∧ min (uncovered e m g) k = k := by
  have h1 : 0 < max (uncovered e m g - k) 0 := lt_of_lt_of_le h (min_le_left _ _)
  have h2 : k < uncovered e m g := by
    rcases lt_max_iff.mp h1 with h | h
    · linarith
    · exact absurd h (lt_irrefl _)
  unfold uncovered at h2 ⊢
  have h3 : 0 < e - m - g := by
    rcases lt_max_iff.mp (lt_of_le_of_lt hk h2) with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  have h4 : k < e - m - g := by
    rwa [max_eq_left h3.le] at h2
  refine ⟨min_eq_right (by linarith), ?_, ?_⟩
  · rw [max_eq_left (by linarith : 0 ≤ e - m), min_eq_right (by linarith)]
  · rw [max_eq_left h3.le, min_eq_right h4.le]

/-- **Zero contagion against every default set.** Survivors are never touched, whichever
set of members defaults, if and only if the CCP's skin-in-the-game covers the aggregate
uncovered loss of the whole membership. -/
theorem zero_contagion_all_iff [Fintype ι] (e m g : ι → ℝ) (k : ℝ) :
    (∀ D : Finset ι, residual e m g D ≤ k) ↔ residual e m g Finset.univ ≤ k := by
  constructor
  · intro h
    exact h Finset.univ
  · intro h D
    have hsub : residual e m g D ≤ residual e m g Finset.univ := by
      unfold residual
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
        fun i _ _ => le_max_right _ _
    linarith

/-- **Defaulter-pays initial margin under a common shock.** With positions `x i` marked
against a common compute-price shock `Δ ∈ [-σ, σ]`, no member's default ever reaches
mutualized resources if and only if each member's own prefunded resources cover its
position times the stress shock. -/
theorem defaulter_pays_iff (x m g : ι → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    (∀ Δ : ℝ, |Δ| ≤ σ → ∀ i, uncovered (-(x i) * Δ) (m i) (g i) = 0) ↔
      ∀ i, |x i| * σ ≤ m i + g i := by
  unfold uncovered
  constructor
  · intro h i
    rcases le_total 0 (x i) with hx | hx
    · have h1 := h (-σ) (by rw [abs_neg, abs_of_nonneg hσ]) i
      have h2 : -(x i) * -σ - m i - g i ≤ 0 := by
        have := le_max_left (-(x i) * -σ - m i - g i) 0
        linarith
      rw [abs_of_nonneg hx]
      linarith
    · have h1 := h σ (by rw [abs_of_nonneg hσ]) i
      have h2 : -(x i) * σ - m i - g i ≤ 0 := by
        have := le_max_left (-(x i) * σ - m i - g i) 0
        linarith
      rw [abs_of_nonpos hx]
      linarith
  · intro h Δ hΔ i
    apply max_eq_right
    have h1 : -(x i) * Δ ≤ |x i| * σ := by
      calc -(x i) * Δ ≤ |-(x i) * Δ| := le_abs_self _
        _ = |x i| * |Δ| := by rw [abs_mul, abs_neg]
        _ ≤ |x i| * σ := mul_le_mul_of_nonneg_left hΔ (abs_nonneg _)
    linarith [h i]

/-- **Cover-`d` zero-contagion margin threshold.** With symmetric members, survivors are
untouched by every simultaneous default of at most `d` members if and only if each member's
prefunded resources satisfy `m + g ≥ e - k / d`. -/
theorem cover_d_zero_contagion_iff [Fintype ι] {e m g k : ℝ} {d : ℕ} (hd : 0 < d)
    (hdn : d ≤ Fintype.card ι) (hk : 0 ≤ k) :
    (∀ D : Finset ι, D.card ≤ d →
        residual (fun _ => e) (fun _ => m) (fun _ => g) D ≤ k) ↔ e - k / d ≤ m + g := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hres : ∀ D : Finset ι, residual (fun _ => e) (fun _ => m) (fun _ => g) D =
      (D.card : ℝ) * uncovered e m g := by
    intro D
    unfold residual
    rw [Finset.sum_const, nsmul_eq_mul]
  have hu : 0 ≤ uncovered e m g := le_max_right _ _
  constructor
  · intro h
    have hcard : d ≤ (Finset.univ : Finset ι).card := by rw [Finset.card_univ]; exact hdn
    obtain ⟨D, -, hD⟩ := Finset.exists_subset_card_eq hcard
    have h1 := h D (le_of_eq hD)
    rw [hres, hD] at h1
    have h2 : e - m - g ≤ uncovered e m g := le_max_left _ _
    have h3 : (d : ℝ) * (e - m - g) ≤ k :=
      le_trans (mul_le_mul_of_nonneg_left h2 hd'.le) h1
    have h4 : e - m - g ≤ k / d := by
      rw [le_div_iff₀ hd']
      linarith
    linarith
  · intro h D hD
    rw [hres]
    have hD' : (D.card : ℝ) ≤ d := Nat.cast_le.mpr hD
    have h1 : (D.card : ℝ) * uncovered e m g ≤ (d : ℝ) * uncovered e m g :=
      mul_le_mul_of_nonneg_right hD' hu
    have h2 : (d : ℝ) * uncovered e m g ≤ k := by
      unfold uncovered
      rcases le_total (e - m - g) 0 with h0 | h0
      · rw [max_eq_right h0, mul_zero]
        exact hk
      · rw [max_eq_left h0]
        have h4 : e - m - g ≤ k / d := by linarith
        rw [le_div_iff₀ hd'] at h4
        linarith
    linarith

/-- **Cover-`d` guaranty-fund sizing.** With `n` symmetric members, prefunded resources
(the defaulters' margin and guaranty-fund contributions, the CCP's skin-in-the-game and the
survivors' guaranty fund) absorb every simultaneous default of at most `d` members if and
only if the per-member guaranty-fund contribution satisfies `n * g ≥ d * (e - m) - k`. -/
theorem cover_d_solvency_iff [Fintype ι] {e m g k : ℝ} {d : ℕ}
    (hdn : d ≤ Fintype.card ι) (hk : 0 ≤ k) (hg : 0 ≤ g) :
    (∀ D : Finset ι, D.card ≤ d →
        residual (fun _ => e) (fun _ => m) (fun _ => g) D ≤
          k + ((Fintype.card ι : ℝ) - D.card) * g) ↔
      (d : ℝ) * (e - m) - k ≤ (Fintype.card ι : ℝ) * g := by
  have hres : ∀ D : Finset ι, residual (fun _ => e) (fun _ => m) (fun _ => g) D =
      (D.card : ℝ) * uncovered e m g := by
    intro D
    unfold residual
    rw [Finset.sum_const, nsmul_eq_mul]
  have hu : 0 ≤ uncovered e m g := le_max_right _ _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdn' : (d : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hdn
  constructor
  · intro h
    have hcard : d ≤ (Finset.univ : Finset ι).card := by rw [Finset.card_univ]; exact hdn
    obtain ⟨D, -, hD⟩ := Finset.exists_subset_card_eq hcard
    have h1 := h D (le_of_eq hD)
    rw [hres, hD] at h1
    have h2 : e - m - g ≤ uncovered e m g := le_max_left _ _
    have h3 : (d : ℝ) * (e - m - g) ≤ (d : ℝ) * uncovered e m g :=
      mul_le_mul_of_nonneg_left h2 hd0
    linarith
  · intro h D hD
    rw [hres]
    have hD' : (D.card : ℝ) ≤ d := Nat.cast_le.mpr hD
    have hD0 : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
    unfold uncovered
    rcases le_total (e - m - g) 0 with h0 | h0
    · rw [max_eq_right h0, mul_zero]
      have : 0 ≤ ((Fintype.card ι : ℝ) - D.card) * g := mul_nonneg (by linarith) hg
      linarith
    · rw [max_eq_left h0]
      have h1 : (D.card : ℝ) * (e - m - g) ≤ (d : ℝ) * (e - m - g) :=
        mul_le_mul_of_nonneg_right hD' h0
      have h2 : ((d : ℝ) - D.card) * g ≥ 0 := mul_nonneg (by linarith) hg
      nlinarith

/-- **Bounded survivor liability.** Allocating the survivors' layer pro rata to
guaranty-fund contributions charges each survivor at most its own contribution, and the
charges add up to the layer. -/
theorem survivor_loss_le_contribution (g : ι → ℝ) (Sv : Finset ι) {H : ℝ}
    (hg : ∀ j ∈ Sv, 0 ≤ g j) (hG : 0 < ∑ j ∈ Sv, g j) (hH : 0 ≤ H) :
    (∀ j ∈ Sv, min H (∑ j ∈ Sv, g j) * (g j / ∑ j ∈ Sv, g j) ≤ g j) ∧
      ∑ j ∈ Sv, min H (∑ j ∈ Sv, g j) * (g j / ∑ j ∈ Sv, g j) = min H (∑ j ∈ Sv, g j) := by
  set G := ∑ j ∈ Sv, g j with hGdef
  have hmin0 : 0 ≤ min H G := le_min hH hG.le
  constructor
  · intro j hj
    have h1 : min H G * (g j / G) ≤ G * (g j / G) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg (hg j hj) hG.le)
    rw [mul_div_cancel₀ _ (ne_of_gt hG)] at h1
    exact h1
  · rw [← Finset.mul_sum, ← Finset.sum_div, ← hGdef, div_self (ne_of_gt hG), mul_one]

/-- **Wrong-way-risk amplification.** If a share `w` of posted collateral is
compute-correlated and loses a fraction `β` of its value in the default state, a nominal
posting `N` covers the exposure `e` if and only if `N ≥ e / (1 - w * β)`; the requirement
strictly exceeds the cash requirement whenever `w * β > 0`. -/
theorem wrongway_margin_iff {N w β e : ℝ} (h : w * β < 1) :
    (e ≤ N * (1 - w * β) ↔ e / (1 - w * β) ≤ N) ∧
      (0 < e → 0 < w * β → e < e / (1 - w * β)) := by
  have hpos : 0 < 1 - w * β := by linarith
  refine ⟨(div_le_iff₀ hpos).symm, fun he hwb => ?_⟩
  rw [lt_div_iff₀ hpos]
  nlinarith

/-- **Wrong-way margin spiral (capped stress extrapolation).** Let the compute-correlated
collateral lose `min (γ σ) 1` of its value (linear in the price shock `σ` that also drives
the exposure `x σ`, capped at total loss).  A covering nominal margin exists if and only if
`w < 1` or `γ σ < 1`: only a fully compute-collateralized posting (`w = 1`) can become
uncoverable, and it does so exactly when its collateral is wiped out.  With `w < 1` the
posting `x σ / (1 - w)` always covers, so the amplification is at most `1 / (1 - w)`.  On the
uncapped range `γ σ ≤ 1` the requirement per unit of shock is strictly increasing in the
shock size (the requirement is superlinear). -/
theorem wrongway_spiral {x w γ : ℝ} (hx : 0 < x) (hw : 0 ≤ w ∧ w ≤ 1) (hγ : 0 ≤ γ) :
    (∀ σ : ℝ, 0 < σ →
        ((∃ N : ℝ, 0 ≤ N ∧ x * σ ≤ N * (1 - w * min (γ * σ) 1)) ↔ (w < 1 ∨ γ * σ < 1))) ∧
      (w < 1 → ∀ σ : ℝ, 0 < σ →
        x * σ ≤ x * σ / (1 - w) * (1 - w * min (γ * σ) 1)) ∧
      ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → σ₁ < σ₂ → 0 < w * γ → γ * σ₂ ≤ 1 → w * γ * σ₂ < 1 →
        x / (1 - w * min (γ * σ₁) 1) < x / (1 - w * min (γ * σ₂) 1) := by
  refine ⟨fun σ hσ => ?_, fun hw1 σ hσ => ?_, fun σ₁ σ₂ h1 h12 hwγ hcap h2 => ?_⟩
  · have hγσ : 0 ≤ γ * σ := mul_nonneg hγ hσ.le
    have hmin0 : 0 ≤ min (γ * σ) 1 := le_min hγσ zero_le_one
    have hmin1 : min (γ * σ) 1 ≤ 1 := min_le_right _ _
    have hxσ : 0 < x * σ := mul_pos hx hσ
    constructor
    · rintro ⟨N, hN, hcov⟩
      by_contra hc
      push Not at hc
      obtain ⟨hc1, hc2⟩ := hc
      have hw1 : w = 1 := le_antisymm hw.2 hc1
      rw [hw1, min_eq_right hc2] at hcov
      linarith
    · intro h
      have hlt : w * min (γ * σ) 1 < 1 := by
        rcases h with h | h
        · nlinarith
        · have : min (γ * σ) 1 < 1 := lt_of_le_of_lt (min_le_left _ _) h
          nlinarith [hw.2]
      have hpos : 0 < 1 - w * min (γ * σ) 1 := by linarith
      refine ⟨x * σ / (1 - w * min (γ * σ) 1), div_nonneg hxσ.le hpos.le, ?_⟩
      rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
  · have hγσ : 0 ≤ γ * σ := mul_nonneg hγ hσ.le
    have hmin1 : min (γ * σ) 1 ≤ 1 := min_le_right _ _
    have hpos : 0 < 1 - w := by linarith
    have hxσ : 0 < x * σ := mul_pos hx hσ
    have h1 : 1 - w ≤ 1 - w * min (γ * σ) 1 := by nlinarith [hw.1]
    calc x * σ = x * σ / (1 - w) * (1 - w) := by rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
      _ ≤ x * σ / (1 - w) * (1 - w * min (γ * σ) 1) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hxσ.le hpos.le)
  · have hγpos : 0 < γ := by
      rcases hγ.eq_or_lt with h | h
      · rw [← h, mul_zero] at hwγ
        exact absurd hwγ (lt_irrefl _)
      · exact h
    have hcap1 : γ * σ₁ ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h12.le hγ) hcap
    rw [min_eq_left hcap1, min_eq_left hcap]
    have hlt : w * γ * σ₁ < w * γ * σ₂ := mul_lt_mul_of_pos_left h12 hwγ
    have hp2 : 0 < 1 - w * (γ * σ₂) := by linarith
    exact div_lt_div_of_pos_left hx hp2 (by linarith)

/-- **Haircut neutralization.** A CCP that credits compute-correlated collateral at a
haircut `η` is protected against its realized loss rate `β` for every posting that passes
the margin test if and only if the haircut is at least the realized loss rate. -/
theorem haircut_neutral_iff {w β η e : ℝ} (hw : 0 < w) (he : 0 < e) (hη : w * η < 1) :
    (∀ N : ℝ, 0 ≤ N → e ≤ N * (1 - w * η) → e ≤ N * (1 - w * β)) ↔ β ≤ η := by
  have hpos : 0 < 1 - w * η := by linarith
  constructor
  · intro h
    have h1 := h (e / (1 - w * η)) (div_nonneg he.le hpos.le)
      (by rw [div_mul_cancel₀ _ (ne_of_gt hpos)])
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos] at h1
    have h2 : 1 - w * η ≤ 1 - w * β := le_of_mul_le_mul_left h1 he
    have h3 : w * β ≤ w * η := by linarith
    exact le_of_mul_le_mul_left h3 hw
  · intro h N hN hcov
    have h1 : w * β ≤ w * η := mul_le_mul_of_nonneg_left h hw.le
    have h2 : N * (1 - w * η) ≤ N * (1 - w * β) :=
      mul_le_mul_of_nonneg_left (by linarith) hN
    linarith

/-- **Sharp incentive-compatible margin (limited liability).** A supplier who sold forward
at `F` and can divert capacity to a spot market paying up to the cap `v̄` loses at most its
posted collateral `M` and franchise value `V` by defaulting, whatever contractual penalty
`pen` is written.  Some penalty deters default in every spot state if and only if
`M ≥ v̄ - F - V`: contractual penalties cannot substitute for posted margin. -/
theorem ic_margin_sharp {v F V M : ℝ} :
    (∃ pen : ℝ, ∀ S : ℝ, S ≤ v → S - min pen M - V ≤ F) ↔ v - F - V ≤ M := by
  constructor
  · rintro ⟨pen, h⟩
    have h1 := h v le_rfl
    have h2 := min_le_right pen M
    linarith
  · intro h
    refine ⟨M, fun S hS => ?_⟩
    rw [min_self]
    linarith

/-- **Equilibria of the delivery game.** With at least one supplier and pure strategies:
universal delivery is a Nash equilibrium if and only if the penalty covers the unilateral
default temptation `S₀ - F`; universal default (a delivery run) is a Nash equilibrium if and
only if the penalty does not exceed the cascade-inflated temptation `S₀ + η (n - 1) - F`.
Hence both coexist exactly on the band `S₀ - F ≤ P ≤ S₀ + η (n - 1) - F`: a margin that is
individually incentive compatible can still allow a self-fulfilling delivery run. -/
theorem delivery_game_equilibria [Fintype ι] [DecidableEq ι] [Nonempty ι] {S₀ η F P : ℝ} :
    (IsDeliveryNash S₀ η F P (fun _ : ι => false) ↔ S₀ - F ≤ P) ∧
      (IsDeliveryNash S₀ η F P (fun _ : ι => true) ↔
        P ≤ S₀ + η * ((Fintype.card ι : ℝ) - 1) - F) ∧
      ((IsDeliveryNash S₀ η F P (fun _ : ι => false) ∧
          IsDeliveryNash S₀ η F P (fun _ : ι => true)) ↔
        S₀ - F ≤ P ∧ P ≤ S₀ + η * ((Fintype.card ι : ℝ) - 1) - F) := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have h0 : ∀ i : ι, othersDefault (fun _ : ι => false) i = 0 := by
    intro i
    unfold othersDefault
    simp
  have h1 : ∀ i : ι, (othersDefault (fun _ : ι => true) i : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    intro i
    unfold othersDefault
    have : (Finset.univ.filter fun j : ι => j ≠ i ∧ (fun _ : ι => true) j = true) =
        Finset.univ.erase i := by
      ext j
      simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub hcard, Nat.cast_one]
  have hno : IsDeliveryNash S₀ η F P (fun _ : ι => false) ↔ S₀ - F ≤ P := by
    unfold IsDeliveryNash defaultGain
    constructor
    · intro h
      obtain ⟨i⟩ := ‹Nonempty ι›
      have h2 := (h i).2 rfl
      rw [h0] at h2
      simp only [Nat.cast_zero, mul_zero, add_zero] at h2
      linarith
    · intro h i
      refine ⟨fun hc => absurd hc (by simp), fun _ => ?_⟩
      rw [h0]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      linarith
  have hall : IsDeliveryNash S₀ η F P (fun _ : ι => true) ↔
      P ≤ S₀ + η * ((Fintype.card ι : ℝ) - 1) - F := by
    unfold IsDeliveryNash defaultGain
    constructor
    · intro h
      obtain ⟨i⟩ := ‹Nonempty ι›
      have h2 := (h i).1 rfl
      rw [h1] at h2
      linarith
    · intro h i
      refine ⟨fun _ => ?_, fun hc => absurd hc (by simp)⟩
      rw [h1]
      linarith
  exact ⟨hno, hall, by rw [hno, hall]⟩

/-- **Run-proof penalty.** With at least one supplier, delivering is a strictly dominant
strategy for every supplier (whatever the others do) if and only if the penalty strictly
exceeds the cascade-inflated temptation `S₀ + η (n - 1) - F`. -/
theorem run_proof_iff [Fintype ι] [DecidableEq ι] [Nonempty ι] {S₀ η F P : ℝ}
    (hη : 0 ≤ η) :
    (∀ (σ : ι → Bool) (i : ι), defaultGain S₀ η F P σ i < 0) ↔
      S₀ + η * ((Fintype.card ι : ℝ) - 1) - F < P := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h2 := h (fun _ => true) i
    unfold defaultGain othersDefault at h2
    have : (Finset.univ.filter fun j : ι => j ≠ i ∧ (fun _ : ι => true) j = true) =
        Finset.univ.erase i := by
      ext j
      simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub hcard, Nat.cast_one] at h2
    linarith
  · intro h σ i
    unfold defaultGain
    -- at most all the other suppliers can default
    have hle : othersDefault σ i ≤ Fintype.card ι - 1 := by
      unfold othersDefault
      have hsub : (Finset.univ.filter fun j => j ≠ i ∧ σ j = true) ⊆ Finset.univ.erase i := by
        intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_erase.mpr ⟨hj.2.1, Finset.mem_univ j⟩
      have h3 := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h3
    have h1 : (othersDefault σ i : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
      have h2 : (othersDefault σ i : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
      rwa [Nat.cast_sub hcard, Nat.cast_one] at h2
    have h3 : η * (othersDefault σ i : ℝ) ≤ η * ((Fintype.card ι : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left h1 hη
    linarith

/-- **Uniqueness under a run-proof penalty.** If the penalty strictly exceeds the
cascade-inflated temptation, universal delivery is the unique pure-strategy Nash
equilibrium. -/
theorem run_proof_unique [Fintype ι] [DecidableEq ι] [Nonempty ι] {S₀ η F P : ℝ}
    (hη : 0 ≤ η) (h : S₀ + η * ((Fintype.card ι : ℝ) - 1) - F < P) (σ : ι → Bool) :
    IsDeliveryNash S₀ η F P σ ↔ σ = fun _ => false := by
  have hdom := (run_proof_iff hη).mpr h
  constructor
  · intro hN
    funext i
    by_contra hc
    have hi : σ i = true := by simpa using hc
    have h1 := (hN i).1 hi
    have h2 := hdom σ i
    linarith
  · rintro rfl i
    exact ⟨fun hc => absurd hc (by simp), fun _ => (hdom _ i).le⟩

end LiquidComputeDerivatives
