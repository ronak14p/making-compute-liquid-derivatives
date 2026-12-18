import Mathlib

/-!
# Quality-adjusted fungibility baskets and cheapest-to-deliver equivalence

Heterogeneous GPU grades `i : ι` are mapped into a standardized Compute Index Unit (CIU)
through exchange conversion factors `c i` (CIU credited per delivered GPU-hour of grade `i`).
Delivering one CIU through grade `i` costs `p i / c i + f i`, where `p i` is the spot rental
price of grade `i` and `f i` is the substitution friction (porting / interconnect penalty)
per CIU.  This file proves the cheapest-to-deliver (CTD) selection rule, the expiry
no-arbitrage price, delivery-basket monotonicity, basis-risk bounds, and the
necessary-and-sufficient conversion-factor calibration.
-/

namespace LiquidComputeDerivatives

open Finset

variable {ι : Type*}

/-- Cost of delivering one CIU through grade `i`: `1 / c i` GPU-hours at spot `p i`,
plus substitution friction `f i`. -/
noncomputable def unitCost (p c f : ι → ℝ) (i : ι) : ℝ := p i / c i + f i

/-- Grade `i` is cheapest to deliver for the per-CIU cost vector `d`. -/
def IsCTD (d : ι → ℝ) (i : ι) : Prop := ∀ j, d i ≤ d j

/-- A delivery mix: the share `w i` of the contract's CIU delivered through grade `i`. -/
def IsMix [Fintype ι] (w : ι → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- Cost of delivering one CIU through the mix `w`. -/
def mixCost [Fintype ι] (d w : ι → ℝ) : ℝ := ∑ i, w i * d i

/-- Cheapest per-CIU delivery cost inside a deliverable basket `S`. -/
noncomputable def ctdCost (S : Finset ι) (hS : S.Nonempty) (d : ι → ℝ) : ℝ := S.inf' hS d

/-- A cheapest-to-deliver grade always exists in a finite deliverable basket. -/
theorem exists_isCTD [Fintype ι] [Nonempty ι] (d : ι → ℝ) : ∃ i, IsCTD d i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image (Finset.univ : Finset ι) d Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

/-- **CTD lower bound.** No delivery mix is cheaper than delivering the CTD grade alone. -/
theorem mixCost_ge_of_isCTD [Fintype ι] {d w : ι → ℝ} {k : ι} (hw : IsMix w) (hk : IsCTD d k) :
    d k ≤ mixCost d w := by
  have h1 : ∑ i, w i * d k ≤ ∑ i, w i * d i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hk i) (hw.1 i)
  have h2 : ∑ i, w i * d k = d k := by rw [← Finset.sum_mul, hw.2, one_mul]
  unfold mixCost
  linarith

/-- **Exact CTD selection rule.** A delivery mix attains the cheapest delivery cost if and
only if every grade it uses is itself cheapest to deliver. -/
theorem mixCost_eq_iff_support_isCTD [Fintype ι] {d w : ι → ℝ} {k : ι} (hw : IsMix w) (hk : IsCTD d k) :
    mixCost d w = d k ↔ ∀ i, 0 < w i → IsCTD d i := by
  have hdiff : mixCost d w - d k = ∑ i, w i * (d i - d k) := by
    unfold mixCost
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hw.2, one_mul]
  have hnn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i * (d i - d k) := fun i _ =>
    mul_nonneg (hw.1 i) (sub_nonneg.mpr (hk i))
  constructor
  · intro h i hi j
    have hz : ∑ i, w i * (d i - d k) = 0 := by rw [← hdiff, h, sub_self]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz i (Finset.mem_univ i)
    have hik : d i - d k = 0 := by
      rcases mul_eq_zero.mp hi0 with h0 | h0
      · exact absurd h0 (ne_of_gt hi)
      · exact h0
    have := hk j
    linarith
  · intro h
    have hz : ∑ i, w i * (d i - d k) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases (hw.1 i).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · have h1 := h i h0 k
        have h2 := hk i
        have : d i - d k = 0 := by linarith
        rw [this, mul_zero]
    linarith

/-- **Expiry no-arbitrage price.** A final futures price `F` leaves neither the short
(sell the future, buy and deliver some grade) nor the long (who receives the grade chosen
by the short) a sure profit if and only if `F` equals the CTD cost. -/
theorem expiry_noArb_iff {d : ι → ℝ} {k : ι} (hk : IsCTD d k) (F : ℝ) :
    ((∀ i, F ≤ d i) ∧ ∃ i, d i ≤ F) ↔ F = d k := by
  constructor
  · rintro ⟨h1, i, hi⟩
    have := hk i
    have := h1 k
    linarith
  · rintro rfl
    exact ⟨hk, k, le_refl _⟩

/-- **Basket widening.** Enlarging the deliverable basket weakly lowers the futures price:
the short's delivery option is worth more in a wider basket. -/
theorem ctdCost_anti {S T : Finset ι} (hS : S.Nonempty) (hST : S ⊆ T) (d : ι → ℝ) :
    ctdCost T (hS.mono hST) d ≤ ctdCost S hS d := by
  unfold ctdCost
  rw [Finset.le_inf'_iff]
  intro i hi
  exact Finset.inf'_le d (hST hi)

/-- **Exact effect of admitting a grade.** Admitting grade `a` to the basket strictly
lowers the futures price if and only if `a` is strictly cheaper than the incumbent CTD. -/
theorem ctdCost_insert_lt_iff [DecidableEq ι] {S : Finset ι} (hS : S.Nonempty) (a : ι)
    (d : ι → ℝ) :
    ctdCost (insert a S) (Finset.insert_nonempty a S) d < ctdCost S hS d ↔
      d a < ctdCost S hS d := by
  unfold ctdCost
  rw [Finset.inf'_insert (H := hS), inf_lt_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (lt_irrefl _)
  · exact Or.inl

/-- **Delivery-option value.** Relative to any grade `j`, the short's option to deliver the
CTD instead is worth `d j - d k ≥ 0`, and it is worthless exactly when `j` is itself CTD. -/
theorem deliveryOption_zero_iff {d : ι → ℝ} {k : ι} (hk : IsCTD d k) (j : ι) :
    0 ≤ d j - d k ∧ (d j - d k = 0 ↔ IsCTD d j) := by
  refine ⟨sub_nonneg.mpr (hk j), ?_, ?_⟩
  · intro h i
    have := hk i
    linarith
  · intro h
    have h1 := h k
    have h2 := hk j
    linarith

/-- **Necessary and sufficient calibration.** Under quality-proportional spot prices
`p i = θ i * s`, the delivery option is worthless at every price level `s > 0` if and only
if conversion factors are proportional to true throughput *and* substitution frictions are
uniform across grades. -/
theorem calibration_iff (θ c f : ι → ℝ) :
    (∀ s : ℝ, 0 < s → ∀ i j, unitCost (fun i => θ i * s) c f i =
        unitCost (fun i => θ i * s) c f j) ↔
      ∀ i j, θ i / c i = θ j / c j ∧ f i = f j := by
  have key : ∀ (s : ℝ) (i : ι), unitCost (fun i => θ i * s) c f i = s * (θ i / c i) + f i := by
    intro s i
    unfold unitCost
    ring
  constructor
  · intro h i j
    have h1 := h 1 one_pos i j
    have h2 := h 2 two_pos i j
    rw [key, key] at h1 h2
    constructor <;> linarith
  · intro h s _ i j
    rw [key, key, (h i j).1, (h i j).2]

/-- **Gresham's law for compute.** With quality-proportional prices and uniform friction,
the CTD grade is the one with the smallest throughput-to-conversion ratio (the most
over-credited grade), at every price level; the delivery-option distortion between two
grades scales linearly with the price level. -/
theorem gresham_ctd (θ c : ι → ℝ) (f₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    (∀ i, IsCTD (unitCost (fun i => θ i * s) c fun _ => f₀) i ↔
        ∀ j, θ i / c i ≤ θ j / c j) ∧
      ∀ j k, unitCost (fun i => θ i * s) c (fun _ => f₀) j -
          unitCost (fun i => θ i * s) c (fun _ => f₀) k = s * (θ j / c j - θ k / c k) := by
  have key : ∀ i : ι, unitCost (fun i => θ i * s) c (fun _ => f₀) i = s * (θ i / c i) + f₀ := by
    intro i
    unfold unitCost
    ring
  refine ⟨fun i => ?_, fun j k => ?_⟩
  · unfold IsCTD
    constructor
    · intro h j
      have := h j
      rw [key, key] at this
      exact le_of_mul_le_mul_left (by linarith) hs
    · intro h j
      rw [key, key]
      have := mul_le_mul_of_nonneg_left (h j) hs.le
      linarith
  · rw [key, key]
    ring

/-- **Exact hedge ratio.** Under quality-proportional prices and no friction, a GPU-hour of
grade `j` is perfectly hedged at every price level by `h` CTD-settled futures if and only if
`h = θ j * c k / θ k` (true throughput divided by the CTD's throughput-to-conversion
ratio).  The naive exchange ratio `c j` is exact if and only if grade `j` has the same
calibration ratio as the CTD grade `k`. -/
theorem exact_hedge_ratio_iff {θ c : ι → ℝ} (j k : ι) (hθk : 0 < θ k) (hck : 0 < c k)
    (hcj : 0 < c j) (h : ℝ) :
    ((∀ s : ℝ, 0 < s → θ j * s - h * (θ k * s / c k) = 0) ↔ h = θ j * c k / θ k) ∧
      ((∀ s : ℝ, 0 < s → θ j * s - c j * (θ k * s / c k) = 0) ↔
        θ j / c j = θ k / c k) := by
  have hθk' : θ k ≠ 0 := ne_of_gt hθk
  have hck' : c k ≠ 0 := ne_of_gt hck
  have hcj' : c j ≠ 0 := ne_of_gt hcj
  constructor
  · constructor
    · intro hall
      have h1 := hall 1 one_pos
      rw [eq_div_iff hθk']
      field_simp at h1
      linarith
    · rintro rfl s _
      field_simp
      ring
  · constructor
    · intro hall
      have h1 := hall 1 one_pos
      rw [div_eq_div_iff hcj' hck']
      field_simp at h1
      linarith
    · intro hρ s _
      rw [div_eq_div_iff hcj' hck'] at hρ
      field_simp
      linarith [congrArg (fun x => x * s) hρ]

/-- **Basis-risk bound under calibration.** If each grade's per-CIU cost deviates from the
common CIU price `s` by an idiosyncratic premium `ε i` with `|ε i| ≤ e`, then the basis of
any grade against the CTD-settled future lies in `[0, 2e]`, any delivery-weighted index is
within `e` of the CIU price, and the index-to-future basis lies in `[0, 2e]`. -/
theorem basis_bound_calibrated [Fintype ι] {ε w : ι → ℝ} {s e : ℝ} {k : ι}
    (hε : ∀ i, |ε i| ≤ e) (hk : IsCTD (fun i => s + ε i) k) (hw : IsMix w) (j : ι) :
    (0 ≤ (s + ε j) - (s + ε k) ∧ (s + ε j) - (s + ε k) ≤ 2 * e) ∧
      |mixCost (fun i => s + ε i) w - s| ≤ e ∧
      (0 ≤ mixCost (fun i => s + ε i) w - (s + ε k) ∧
        mixCost (fun i => s + ε i) w - (s + ε k) ≤ 2 * e) := by
  have hj := abs_le.mp (hε j)
  have hkk := abs_le.mp (hε k)
  have hmix : mixCost (fun i => s + ε i) w - s = ∑ i, w i * ε i := by
    unfold mixCost
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw.2]
    ring
  have hup : ∑ i, w i * ε i ≤ e := by
    calc ∑ i, w i * ε i ≤ ∑ i, w i * e :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (abs_le.mp (hε i)).2 (hw.1 i)
      _ = e := by rw [← Finset.sum_mul, hw.2, one_mul]
  have hlo : -e ≤ ∑ i, w i * ε i := by
    calc -e = ∑ i, w i * (-e) := by rw [← Finset.sum_mul, hw.2, one_mul]
      _ ≤ ∑ i, w i * ε i :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (abs_le.mp (hε i)).1 (hw.1 i)
  have hge : s + ε k ≤ mixCost (fun i => s + ε i) w := mixCost_ge_of_isCTD hw hk
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have := hk j
    simp only at this
    linarith
  · linarith
  · rw [hmix]
    exact abs_le.mpr ⟨hlo, hup⟩
  · linarith
  · linarith

/-- **Tightness of the basis bound.** For every premium bound `e ≥ 0` there is a two-grade
basket in which the basis of the dear grade against the CTD-settled future is exactly
`2e`. -/
theorem basis_bound_tight (s e : ℝ) (he : 0 ≤ e) :
    ∃ ε : Bool → ℝ, (∀ i, |ε i| ≤ e) ∧ IsCTD (fun i => s + ε i) false ∧
      (s + ε true) - (s + ε false) = 2 * e := by
  refine ⟨fun b => if b then e else -e, ?_, ?_, ?_⟩
  · intro i
    cases i <;> simp [abs_of_nonneg he]
  · intro j
    cases j <;> simp
    linarith
  · simp
    ring

/-- **Basis decomposition under miscalibration.** If grade `i` costs `ρ i * (s + ε i)` per
CIU, where `ρ i = θ i / c i` is its calibration ratio and `|ε i| ≤ e ≤ s`, then the basis of
grade `j` against the CTD future is at most a calibration-distortion term
`(ρ j - ρ m) * s` plus an idiosyncratic term `(ρ j + ρ m) * e`, where `m` is the most
over-credited grade. -/
theorem basis_decomposition_bound {ρ ε : ι → ℝ} {s e : ℝ} {k m : ι}
    (hρ : ∀ i, 0 < ρ i) (hm : ∀ i, ρ m ≤ ρ i) (hε : ∀ i, |ε i| ≤ e) (hes : e ≤ s)
    (hk : IsCTD (fun i => ρ i * (s + ε i)) k) (j : ι) :
    0 ≤ ρ j * (s + ε j) - ρ k * (s + ε k) ∧
      ρ j * (s + ε j) - ρ k * (s + ε k) ≤ (ρ j - ρ m) * s + (ρ j + ρ m) * e := by
  have hj := abs_le.mp (hε j)
  have hkk := abs_le.mp (hε k)
  constructor
  · have := hk j
    simp only at this
    linarith
  · have h1 : ρ j * (s + ε j) ≤ ρ j * (s + e) :=
      mul_le_mul_of_nonneg_left (by linarith) (hρ j).le
    have h2 : ρ k * (s - e) ≤ ρ k * (s + ε k) :=
      mul_le_mul_of_nonneg_left (by linarith) (hρ k).le
    have h3 : ρ m * (s - e) ≤ ρ k * (s - e) :=
      mul_le_mul_of_nonneg_right (hm k) (by linarith)
    nlinarith

/-- **CTD switch at the reference price.** If two grades with different calibration ratios
`ρ i < ρ j` are equalized by friction at a reference CIU price `s₀`, then the equalization
holds at no other price: above `s₀` the over-credited grade `i` is strictly cheapest, below
`s₀` the other grade is. -/
theorem ctd_switch_at_reference {ρi ρj fi fj s₀ : ℝ} (hρ : ρi < ρj)
    (h₀ : ρi * s₀ + fi = ρj * s₀ + fj) (s : ℝ) :
    (ρi * s + fi < ρj * s + fj ↔ s₀ < s) ∧ (ρj * s + fj < ρi * s + fi ↔ s < s₀) := by
  have hd : (ρj * s + fj) - (ρi * s + fi) = (ρj - ρi) * (s - s₀) := by linarith
  have hpos : 0 < ρj - ρi := by linarith
  constructor
  · constructor
    · intro h
      have : 0 < (ρj - ρi) * (s - s₀) := by linarith
      have := (mul_pos_iff_of_pos_left hpos).mp this
      linarith
    · intro h
      have : 0 < (ρj - ρi) * (s - s₀) := mul_pos hpos (by linarith)
      linarith
  · constructor
    · intro h
      have : 0 < (ρj - ρi) * (s₀ - s) := by nlinarith
      have := (mul_pos_iff_of_pos_left hpos).mp this
      linarith
    · intro h
      have : 0 < (ρj - ρi) * (s₀ - s) := mul_pos hpos (by linarith)
      nlinarith

end LiquidComputeDerivatives
