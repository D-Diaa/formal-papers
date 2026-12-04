module

public import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional

import Mathlib.Analysis.BoundedVariation
import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic

/-!
# Structure and Jump Set of Two-Valued BV Functions

This module develops the structure theory for functions of bounded variation on a bounded open
interval `(a, b) ⊆ ℝ` taking values in a two-point set `{α, β}` almost everywhere: the essential
jump set `essJumpSet`, the two-valued BV predicate `MemTwoValuedBV`, existence and uniqueness of
the right-continuous representative, finiteness and alternating piecewise-constant partition
structure of the essential jump set, the exact total-variation counting formula, almost-everywhere
piecewise-constant characterization, and concrete positive and negative witnesses on `(0, 1)`.

## Main declarations

* `TwoValuedBV.essJumpSet`, `TwoValuedBV.essJumpSet_def`, `TwoValuedBV.mem_essJumpSet`,
  `TwoValuedBV.essJumpSet_subset`, `TwoValuedBV.essJumpSet_mono`, `TwoValuedBV.essJumpSet_empty`,
  `TwoValuedBV.essJumpSet_congr_ae_of_isOpen`, `TwoValuedBV.essJumpSet_congr_ae`,
`TwoValuedBV.essJumpSet_const`: the essential jump set of points admitting no approximate limit,
  with
  almost-everywhere invariance on open sets and intervals.
* `TwoValuedBV.MemTwoValuedBV`, `TwoValuedBV.memTwoValuedBV_def`, `TwoValuedBV.memTwoValuedBV_iff`,
  `TwoValuedBV.memTwoValuedBV_congr_ae`, `TwoValuedBV.memTwoValuedBV_const`,
  `TwoValuedBV.memTwoValuedBV_const_iff`, `TwoValuedBV.memTwoValuedBV_symm`: the predicate
  `BV((a, b); {α, β})` for functions of bounded variation taking values in `{α, β}` almost
  everywhere.
* `TwoValuedBV.exists_unique_rightContinuous_of_memTwoValuedBV`: existence and uniqueness on `(a,
  b)`
  of the `{α, β}`-valued right-continuous representative whose discontinuities are precisely
  `essJumpSet u (Set.Ioo a b)`.
* `TwoValuedBV.finite_essJumpSet_of_memTwoValuedBV`,
`TwoValuedBV.exists_strictMono_partition_of_memTwoValuedBV`: finiteness of the essential jump set
  and
  exact piecewise-constant alternating representation across `(a, b)`.
* `TwoValuedBV.totalVariationOn_eq_ncard_essJumpSet_of_memTwoValuedBV`,
  `TwoValuedBV.totalVariationOn_eq_two_mul_ncard_essJumpSet`: identification of distributional total
  variation with `|β - α|` times the cardinality of the essential jump set.
* `TwoValuedBV.memTwoValuedBV_piecewiseConst`, `TwoValuedBV.essJumpSet_piecewiseConst`: BV
  membership and
  essential jump set characterization for piecewise-constant alternating functions.
* `TwoValuedBV.memTwoValuedBV_Ioo_zero_one_step`, `TwoValuedBV.essJumpSet_Ioo_zero_one_step`,
`TwoValuedBV.totalVariationOn_Ioo_zero_one_step`,
  `TwoValuedBV.memTwoValuedBV_const_one_Ioo_zero_one`,
`TwoValuedBV.essJumpSet_const_one_Ioo_zero_one`,
  `TwoValuedBV.totalVariationOn_const_one_Ioo_zero_one`,
`TwoValuedBV.not_memTwoValuedBV_id_Ioo_zero_one`: active positive and negative witnesses on `(0,
  1)`.
-/

public section

open Set Filter Topology MeasureTheory TauCeti
open scoped ENNReal NNReal

namespace TwoValuedBV

/-! ### Essential jump set and two-valued BV predicate -/

section Definitions

/-- The **essential jump set** of `u : ℝ → ℝ` on `s : Set ℝ`: the points of `s` at which `u`
admits no approximate limit. -/
def essJumpSet (u : ℝ → ℝ) (s : Set ℝ) : Set ℝ :=
  { x ∈ s | ¬ ∃ c : ℝ, HasApproxTendstoAt u x c }

/-- Defining set-comprehension formula for `essJumpSet`. -/
theorem essJumpSet_def (u : ℝ → ℝ) (s : Set ℝ) :
    essJumpSet u s = { x ∈ s | ¬ ∃ c : ℝ, HasApproxTendstoAt u x c } := by rfl

/-- Membership characterization for `essJumpSet`. -/
@[simp, grind =] theorem mem_essJumpSet {u : ℝ → ℝ} {s : Set ℝ} {x : ℝ} :
    x ∈ essJumpSet u s ↔ x ∈ s ∧ ¬ ∃ c : ℝ, HasApproxTendstoAt u x c := by rfl

/-- The essential jump set in `s` is a subset of `s`. -/
theorem essJumpSet_subset (u : ℝ → ℝ) (s : Set ℝ) : essJumpSet u s ⊆ s := fun _ hx ↦ hx.1

/-- Monotonicity of `essJumpSet` in the domain set `s`. -/
theorem essJumpSet_mono (u : ℝ → ℝ) {s t : Set ℝ} (hst : s ⊆ t) :
    essJumpSet u s ⊆ essJumpSet u t := fun _ hx ↦ ⟨hst hx.1, hx.2⟩

/-- The essential jump set on the empty set is empty. -/
@[simp, grind =] theorem essJumpSet_empty (u : ℝ → ℝ) : essJumpSet u ∅ = ∅ := by
  ext x; simp

/-- Almost-everywhere congruence of `essJumpSet` on an open set `U ⊆ ℝ`. -/
theorem essJumpSet_congr_ae_of_isOpen {u₁ u₂ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (h : u₁ =ᵐ[volume.restrict U] u₂) : essJumpSet u₁ U = essJumpSet u₂ U := by
  ext x
  simp only [mem_essJumpSet, and_congr_right_iff]
  intro hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hball_ae : u₁ =ᵐ[volume.restrict (Metric.ball x δ)] u₂ :=
    ae_mono (Measure.restrict_mono hball le_rfl) h
  constructor
  · rintro hno ⟨c, hc⟩
    exact hno ⟨c, hc.congr_ae_ball hδ hball_ae.symm⟩
  · rintro hno ⟨c, hc⟩
    exact hno ⟨c, hc.congr_ae_ball hδ hball_ae⟩

/-- Almost-everywhere congruence of `essJumpSet` on an open interval `Set.Ioo a b`. -/
theorem essJumpSet_congr_ae {a b : ℝ} {u₁ u₂ : ℝ → ℝ}
    (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) :
    essJumpSet u₁ (Ioo a b) = essJumpSet u₂ (Ioo a b) :=
  essJumpSet_congr_ae_of_isOpen isOpen_Ioo h

/-- A constant function has empty essential jump set on every set `s ⊆ ℝ`. -/
@[simp] theorem essJumpSet_const (c : ℝ) (s : Set ℝ) : essJumpSet (fun _ ↦ c) s = ∅ := by
  ext x
  simp only [mem_essJumpSet, mem_empty_iff_false, iff_false, not_and, not_not]
  intro _
  exact ⟨c, isApproxContinuousAt_iff.mp (isApproxContinuousAt_of_continuousAt continuousAt_const)⟩

/-- Predicate `MemTwoValuedBV a b α β u` asserting that `u : ℝ → ℝ` belongs to `BV(a, b)` and takes
values in `{α, β}` almost everywhere on `(a, b)`. -/
def MemTwoValuedBV (a b α β : ℝ) (u : ℝ → ℝ) : Prop :=
  MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u ∧ ∀ᵐ x ∂volume.restrict (Ioo a b), u x = α ∨ u x = β

/-- Defining formula for `MemTwoValuedBV`. -/
theorem memTwoValuedBV_def (a b α β : ℝ) (u : ℝ → ℝ) :
    MemTwoValuedBV a b α β u ↔
      MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u ∧
        ∀ᵐ x ∂volume.restrict (Ioo a b), u x = α ∨ u x = β := by rfl

/-- Unfolded characterization of `MemTwoValuedBV` via integrability, finite total variation, and
almost-everywhere two-valuedness. -/
theorem memTwoValuedBV_iff {a b α β : ℝ} {u : ℝ → ℝ} :
    MemTwoValuedBV a b α β u ↔
      IntegrableOn u (Ioo a b) volume ∧ totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u < ∞ ∧
        ∀ᵐ x ∂volume.restrict (Ioo a b), u x = α ∨ u x = β := by
  rw [memTwoValuedBV_def, memBV_iff, and_assoc]; rfl

/-- A two-valued BV function belongs to `MemBV` on `(a, b)`. -/
theorem MemTwoValuedBV.memBV {a b α β : ℝ} {u : ℝ → ℝ} (hu : MemTwoValuedBV a b α β u) :
    MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u := hu.1

/-- A two-valued BV function is integrable on `(a, b)`. -/
theorem MemTwoValuedBV.integrableOn {a b α β : ℝ} {u : ℝ → ℝ} (hu : MemTwoValuedBV a b α β u) :
    IntegrableOn u (Ioo a b) volume := hu.1.integrableOn

/-- A two-valued BV function has finite distributional total variation on `(a, b)`. -/
theorem MemTwoValuedBV.totalVariationOn_lt_top {a b α β : ℝ} {u : ℝ → ℝ}
    (hu : MemTwoValuedBV a b α β u) :
    totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u < ∞ := hu.1.totalVariationOn_lt_top

/-- A two-valued BV function takes values in `{α, β}` almost everywhere on `(a, b)`. -/
theorem MemTwoValuedBV.ae_mem {a b α β : ℝ} {u : ℝ → ℝ} (hu : MemTwoValuedBV a b α β u) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), u x = α ∨ u x = β := hu.2

/-- Almost-everywhere congruence of `MemTwoValuedBV` on `(a, b)`. -/
theorem memTwoValuedBV_congr_ae {a b α β : ℝ} {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    MemTwoValuedBV a b α β u ↔ MemTwoValuedBV a b α β v := by
  rw [memTwoValuedBV_def, memTwoValuedBV_def,
    TauCeti.memBV_congr_ae (Ω := ⟨Ioo a b, isOpen_Ioo⟩) h]
  refine and_congr Iff.rfl ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · filter_upwards [hu, h] with x hx hxu; rwa [← hxu]
  · filter_upwards [hv, h] with x hx hxu; rwa [hxu]

/-- Any constant function taking value `α` or `β` belongs to `MemTwoValuedBV a b α β`. -/
theorem memTwoValuedBV_const {a b α β c : ℝ} (hc : c = α ∨ c = β) :
    MemTwoValuedBV a b α β (fun _ ↦ c) := by
  refine memTwoValuedBV_iff.mpr ⟨integrableOn_const (by simp), ?_, Eventually.of_forall fun _ ↦ hc⟩
  rw [totalVariationOn_const]; exact ENNReal.zero_lt_top

/-- On a nonempty open interval `(a, b)`, a constant function belongs to `MemTwoValuedBV a b α β`
if and only if its value is `α` or `β`. -/
theorem memTwoValuedBV_const_iff {a b α β c : ℝ} (hab : a < b) :
    MemTwoValuedBV a b α β (fun _ ↦ c) ↔ c = α ∨ c = β := by
  refine ⟨fun h ↦ ?_, memTwoValuedBV_const⟩
  have hpos : volume (Ioo a b) ≠ 0 := (isOpen_Ioo.measure_pos volume ⟨(a + b) / 2, by linarith,
    by linarith⟩).ne'
  obtain ⟨_, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos h.ae_mem
  exact hx

/-- Symmetry of `MemTwoValuedBV` in the two target values `α` and `β`. -/
theorem memTwoValuedBV_symm (a b α β : ℝ) (u : ℝ → ℝ) :
    MemTwoValuedBV a b α β u ↔ MemTwoValuedBV a b β α u := by
  simp only [memTwoValuedBV_def, or_comm]

end Definitions

/-! ### Structure theory and finite partition of two-valued BV functions -/

section StructureHelpers

private lemma eqOn_Ioo_of_rightContinuous_ae_eq {a b : ℝ} {v₁ v₂ : ℝ → ℝ}
    (hv₁ : ∀ x ∈ Ioo a b, ContinuousWithinAt v₁ (Ici x) x)
    (hv₂ : ∀ x ∈ Ioo a b, ContinuousWithinAt v₂ (Ici x) x)
    (hae : v₁ =ᵐ[volume.restrict (Ioo a b)] v₂) :
    Set.EqOn v₁ v₂ (Ioo a b) := by
  intro x hx
  by_contra hne
  set ε : ℝ := |v₁ x - v₂ x| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousWithinAt_iff.mp (hv₁ x hx) ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousWithinAt_iff.mp (hv₂ x hx) ε hε
  set r : ℝ := min b (x + min δ₁ δ₂)
  have hxr : x < r := lt_min hx.2 (by linarith [lt_min hδ₁ hδ₂])
  have hpos : volume (Ioo x r) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume ⟨(x + r) / 2, by linarith, by linarith⟩).ne'
  have hsub : Ioo x r ⊆ Ioo a b := fun z hz ↦
    ⟨hx.1.trans hz.1, hz.2.trans_le (min_le_left _ _)⟩
  obtain ⟨z, hz, hzeq⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos
      (ae_mono (Measure.restrict_mono hsub le_rfl) hae)
  have hz_dist : dist z x < δ₁ ∧ dist z x < δ₂ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
    have hzr : z < x + min δ₁ δ₂ := hz.2.trans_le (min_le_right _ _)
    exact ⟨by linarith [min_le_left δ₁ δ₂], by linarith [min_le_right δ₁ δ₂]⟩
  have hd₁ : dist (v₁ z) (v₁ x) < ε := h₁ hz.1.le hz_dist.1
  have hd₂ : dist (v₂ z) (v₂ x) < ε := h₂ hz.1.le hz_dist.2
  rw [hzeq, Real.dist_eq] at hd₁
  rw [Real.dist_eq] at hd₂
  have htri : |v₁ x - v₂ x| ≤ |v₂ z - v₁ x| + |v₂ z - v₂ x| := by
    rw [abs_sub_comm (v₂ z) (v₁ x)]; exact abs_sub_le (v₁ x) (v₂ z) (v₂ x)
  dsimp only [ε] at hd₁ hd₂
  linarith

private lemma mem_two_values_of_rightContinuous_ae {a b α β : ℝ} {g : ℝ → ℝ}
    (hg_rc : ∀ x ∈ Ioo a b, ContinuousWithinAt g (Ici x) x)
    (hg_ae : ∀ᵐ x ∂volume.restrict (Ioo a b), g x = α ∨ g x = β)
    {x : ℝ} (hx : x ∈ Ioo a b) : g x = α ∨ g x = β := by
  by_contra hne
  push Not at hne
  set ε : ℝ := min |g x - α| |g x - β|
  have hε : 0 < ε := lt_min (abs_pos.mpr (sub_ne_zero.mpr hne.1))
    (abs_pos.mpr (sub_ne_zero.mpr hne.2))
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp (hg_rc x hx) ε hε
  set r : ℝ := min b (x + δ)
  have hxr : x < r := lt_min hx.2 (lt_add_of_pos_right x hδ)
  have hpos : volume (Ioo x r) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume ⟨(x + r) / 2, by linarith, by linarith⟩).ne'
  have hsub : Ioo x r ⊆ Ioo a b := fun z hz ↦
    ⟨hx.1.trans hz.1, hz.2.trans_le (min_le_left _ _)⟩
  obtain ⟨z, hz, hzab⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos
      (ae_mono (Measure.restrict_mono hsub le_rfl) hg_ae)
  have hz_dist : dist z x < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
    linarith [hz.2, min_le_right b (x + δ)]
  have hdist : |g z - g x| < ε := by
    simpa only [Real.dist_eq] using hcont hz.1.le hz_dist
  rcases hzab with hza | hzb
  · rw [hza, abs_sub_comm] at hdist; linarith [min_le_left |g x - α| |g x - β|]
  · rw [hzb, abs_sub_comm] at hdist; linarith [min_le_right |g x - α| |g x - β|]

private lemma right_const_of_rightContinuous_twoValued {a b α β : ℝ} (hne : α ≠ β) {g : ℝ → ℝ}
    (hrc : ∀ x ∈ Ioo a b, ContinuousWithinAt g (Ici x) x)
    (hval : ∀ x ∈ Ioo a b, g x = α ∨ g x = β) {x : ℝ} (hx : x ∈ Ioo a b) :
    ∃ δ > 0, Ico x (x + δ) ⊆ Ioo a b ∧ ∀ y ∈ Ico x (x + δ), g y = g x := by
  have hε : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousWithinAt_iff.mp (hrc x hx) |α - β| hε
  refine ⟨min δ₁ (b - x), lt_min hδ₁ (sub_pos.mpr hx.2), fun y hy ↦ ⟨?_, ?_⟩, fun y hy ↦ ?_⟩
  · exact hx.1.trans_le hy.1
  · linarith [hy.2, min_le_right δ₁ (b - x)]
  · have hyIoo : y ∈ Ioo a b := ⟨hx.1.trans_le hy.1, by linarith [hy.2, min_le_right δ₁ (b - x)]⟩
    have hy_dist : dist y x < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      linarith [hy.2, min_le_left δ₁ (b - x)]
    have hlt : |g y - g x| < |α - β| := by
      simpa only [Real.dist_eq] using hcont hy.1 hy_dist
    rcases hval y hyIoo with hya | hyb <;> rcases hval x hx with hxa | hxb
    · rw [hya, hxa]
    · rw [hya, hxb] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [hyb, hxa, abs_sub_comm] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [hyb, hxb]

private lemma hasApproxTendstoAt_of_const_nhds {g : ℝ → ℝ} {x δ c : ℝ} (hδ : 0 < δ)
    (hc : ∀ y ∈ Metric.ball x δ, g y = c) : HasApproxTendstoAt g x c := by
  have hcont : ContinuousAt g x := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [hc y hy, hc x (Metric.mem_ball_self hδ), dist_self]
    exact hε
  rw [← hc x (Metric.mem_ball_self hδ)]
  exact isApproxContinuousAt_iff.mp (isApproxContinuousAt_of_continuousAt hcont)

private lemma not_hasApproxTendstoAt_of_jump {g : ℝ → ℝ} {x r c₁ c₂ : ℝ} (hr : 0 < r)
    (hne : c₁ ≠ c₂) (hleft : ∀ y ∈ Ioo (x - r) x, g y = c₁)
    (hright : ∀ y ∈ Ico x (x + r), g y = c₂) :
    ¬ ∃ c : ℝ, HasApproxTendstoAt g x c := by
  rintro ⟨c, hc⟩
  set ε : ℝ := |c₁ - c₂| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have htri : |c₁ - c₂| ≤ |c₁ - c| + |c₂ - c| := by
    rw [abs_sub_comm c₂ c]; exact abs_sub_le c₁ c c₂
  have hratio_ge : ∀ {V : Set ℝ} (hJ : ∀ {ρ : ℝ}, 0 < ρ → ρ < r →
      ∃ J ⊆ {z : ℝ | g z ∉ V} ∩ Metric.closedBall x ρ, volume J = ENNReal.ofReal ρ),
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (1 / 2 : ℝ≥0∞) ≤
        volume ({z : ℝ | g z ∉ V} ∩ Metric.closedBall x ρ) / volume (Metric.closedBall x ρ) := by
    intro V hJ
    filter_upwards [Ioo_mem_nhdsGT hr] with ρ ⟨hρ_pos, hρ_lt⟩
    obtain ⟨J, hJ_sub, hJ_vol⟩ := hJ hρ_pos hρ_lt
    have hρ_ne : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.mpr hρ_pos).ne'
    have hhalf : ENNReal.ofReal ρ / ENNReal.ofReal (2 * ρ) = (1 / 2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm (2 : ℝ≥0∞),
        ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hρ_ne) (Or.inl ENNReal.ofReal_ne_top),
        mul_right_comm (ENNReal.ofReal ρ)⁻¹ 2⁻¹ (ENNReal.ofReal ρ),
        ENNReal.inv_mul_cancel hρ_ne ENNReal.ofReal_ne_top, one_mul, one_div]
    calc
      (1 / 2 : ℝ≥0∞) = volume J / volume (Metric.closedBall x ρ) := by
        rw [hJ_vol, Real.volume_closedBall, hhalf]
      _ ≤ _ := ENNReal.div_le_div_right (measure_mono hJ_sub) _
  rcases le_or_gt ε |c₁ - c| with hc₁ | hc₁
  · have hge := hratio_ge (V := Metric.ball c ε) fun {ρ} hρ_pos _ ↦ by
      refine ⟨Ioo (x - ρ) x, fun z hz ↦ ⟨?_, ?_⟩, by rw [Real.volume_Ioo]; congr 1; ring⟩
      · simp only [Set.mem_ofPred_eq, Metric.mem_ball, Real.dist_eq, not_lt]
        rw [hleft z ⟨by linarith [hz.1], hz.2⟩]; exact hc₁
      · rw [Real.closedBall_eq_Icc]; exact ⟨hz.1.le, hz.2.le.trans (by linarith)⟩
    have hle0 : (1 / 2 : ℝ≥0∞) ≤ 0 :=
      ge_of_tendsto (hasApproxTendstoAt_iff.mp hc (Metric.ball c ε) (Metric.ball_mem_nhds c hε)) hge
    norm_num at hle0
  · have hc₂ : ε ≤ |c₂ - c| := by dsimp only [ε] at hc₁ ⊢; linarith
    have hge := hratio_ge (V := Metric.ball c ε) fun {ρ} hρ_pos hρ_lt ↦ by
      refine ⟨Ico x (x + ρ), fun z hz ↦ ⟨?_, ?_⟩, by rw [Real.volume_Ico, add_sub_cancel_left]⟩
      · simp only [Set.mem_ofPred_eq, Metric.mem_ball, Real.dist_eq, not_lt]
        rw [hright z ⟨hz.1, by linarith [hz.2, hρ_lt]⟩]; exact hc₂
      · rw [Real.closedBall_eq_Icc]; exact ⟨by linarith [hz.1], hz.2.le⟩
    have hle0 : (1 / 2 : ℝ≥0∞) ≤ 0 :=
      ge_of_tendsto (hasApproxTendstoAt_iff.mp hc (Metric.ball c ε) (Metric.ball_mem_nhds c hε)) hge
    norm_num at hle0

private lemma left_const_of_not_continuousAt {a b α β : ℝ} (hne : α ≠ β) {g : ℝ → ℝ}
    (hbv : BoundedVariationOn g (Ioo a b))
    (hrc : ∀ x ∈ Ioo a b, ContinuousWithinAt g (Ici x) x)
    (hval : ∀ x ∈ Ioo a b, g x = α ∨ g x = β)
    {x : ℝ} (hx : x ∈ Ioo a b) (hncont : ¬ ContinuousAt g x) :
    ∃ (l : ℝ) (r : ℝ), 0 < r ∧ l ∈ ({α, β} : Set ℝ) ∧ l ≠ g x ∧
      Ioo (x - r) (x + r) ⊆ Ioo a b ∧
      (∀ y ∈ Ioo (x - r) x, g y = l) ∧ (∀ y ∈ Ico x (x + r), g y = g x) := by
  obtain ⟨l, hl⟩ := hbv.exists_tendsto_left x
  have hnhds : 𝓝[Ioo a b ∩ Iio x] x = 𝓝[<] x := by
    rw [inter_comm]
    exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx))
  have hl_left : Tendsto g (𝓝[<] x) (𝓝 l) := hnhds ▸ hl
  have hl_mem : l = α ∨ l = β := by
    by_contra hnot
    push Not at hnot
    set ε : ℝ := min |l - α| |l - β|
    have hε : 0 < ε := lt_min (abs_pos.mpr (sub_ne_zero.mpr hnot.1))
      (abs_pos.mpr (sub_ne_zero.mpr hnot.2))
    obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl_left ε hε
    let y : ℝ := (max a (x - δ) + x) / 2
    have hmax_lt : max a (x - δ) < x := max_lt hx.1 (sub_lt_self x hδ)
    have hy_Ioo : y ∈ Ioo a b := by
      dsimp only [y]
      exact ⟨by linarith [le_max_left a (x - δ)], by linarith [hx.2]⟩
    have hy_lt : y < x := by dsimp only [y]; linarith
    have hy_dist : dist y x < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
      dsimp only [y]; linarith [le_max_right a (x - δ)]
    have hlt : |g y - l| < ε := by simpa only [Real.dist_eq] using hlim hy_lt hy_dist
    rcases hval y hy_Ioo with hya | hyb
    · rw [hya, abs_sub_comm] at hlt; linarith [min_le_left |l - α| |l - β|]
    · rw [hyb, abs_sub_comm] at hlt; linarith [min_le_right |l - α| |l - β|]
  have hε_ab : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ₁, hδ₁, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl_left |α - β| hε_ab
  obtain ⟨δ₂, hδ₂, _, hright_eq⟩ := right_const_of_rightContinuous_twoValued hne hrc hval hx
  set r : ℝ := min (min δ₁ (x - a)) (min δ₂ (b - x))
  have hr : 0 < r := lt_min (lt_min hδ₁ (sub_pos.mpr hx.1)) (lt_min hδ₂ (sub_pos.mpr hx.2))
  have hleft_sub : Ioo (x - r) x ⊆ Ioo a b := fun y hy ↦
    ⟨by linarith [hy.1, min_le_left (min δ₁ (x - a)) (min δ₂ (b - x)), min_le_right δ₁ (x - a)],
      hy.2.trans hx.2⟩
  have hleft_eq : ∀ y ∈ Ioo (x - r) x, g y = l := fun y hy ↦ by
    have hy_dist : dist y x < δ₁ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]
      linarith [hy.1, min_le_left (min δ₁ (x - a)) (min δ₂ (b - x)), min_le_left δ₁ (x - a)]
    have hlt : |g y - l| < |α - β| := by simpa only [Real.dist_eq] using hlim hy.2 hy_dist
    rcases hval y (hleft_sub hy) with hya | hyb <;> rcases hl_mem with hla | hlb
    · rw [hya, hla]
    · rw [hya, hlb] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [hyb, hla, abs_sub_comm] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [hyb, hlb]
  have hne_val : l ≠ g x := by
    intro heq
    apply hncont
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨r, hr, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy
    rcases lt_or_ge y x with hyx | hxy
    · rw [hleft_eq y ⟨by linarith [abs_lt.mp hy], hyx⟩, heq, dist_self]; exact hε
    · have hr_le : r ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
      rw [hright_eq y ⟨hxy, by linarith [(abs_lt.mp hy).2, hr_le]⟩, dist_self]; exact hε
  refine ⟨l, r, hr, hl_mem, hne_val, fun y hy ↦ ⟨?_, ?_⟩, hleft_eq, fun y hy ↦ ?_⟩
  · linarith [hy.1, min_le_left (min δ₁ (x - a)) (min δ₂ (b - x)), min_le_right δ₁ (x - a)]
  · linarith [hy.2, min_le_right (min δ₁ (x - a)) (min δ₂ (b - x)), min_le_right δ₂ (b - x)]
  · have hr2 : r ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
    exact hright_eq y ⟨hy.1, by linarith [hy.2]⟩

private lemma exists_rightContinuous_rep_memTwoValuedBV {a b α β : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : MemTwoValuedBV a b α β u) :
    ∃ ū : ℝ → ℝ,
      ū =ᵐ[volume.restrict (Ioo a b)] u ∧
      (∀ x ∈ Ioo a b, ContinuousWithinAt ū (Ici x) x) ∧
      eVariationOn ū (Ioo a b) = totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u ∧
      (∀ x ∈ Ioo a b, ū x = α ∨ ū x = β) := by
  obtain ⟨ū, hū_ae, hū_rc, hū_var⟩ :=
    exists_ae_eq_rightContinuous_eVariationOn_Ioo hab hu.integrableOn.locallyIntegrableOn
      hu.totalVariationOn_lt_top
  have hū_two_ae : ∀ᵐ x ∂volume.restrict (Ioo a b), ū x = α ∨ ū x = β := by
    filter_upwards [hū_ae, hu.ae_mem] with x hx hxab; rwa [hx]
  exact ⟨ū, hū_ae, hū_rc, hū_var,
    fun _ hx ↦ mem_two_values_of_rightContinuous_ae hū_rc hū_two_ae hx⟩

private lemma essJumpSet_iff_not_continuousAt_of_rightContinuous {a b α β : ℝ} {u ū : ℝ → ℝ}
    (hne : α ≠ β) (hū_ae : ū =ᵐ[volume.restrict (Ioo a b)] u)
    (hū_bv : BoundedVariationOn ū (Ioo a b))
    (hū_rc : ∀ x ∈ Ioo a b, ContinuousWithinAt ū (Ici x) x)
    (hū_val : ∀ x ∈ Ioo a b, ū x = α ∨ ū x = β) {x : ℝ} (hx : x ∈ Ioo a b) :
    x ∈ essJumpSet u (Ioo a b) ↔ ¬ ContinuousAt ū x := by
  rw [← essJumpSet_congr_ae hū_ae, mem_essJumpSet]
  refine ⟨fun ⟨_, hno⟩ hcont ↦ ?_, fun hncont ↦ ⟨hx, ?_⟩⟩
  · have hε : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hcont |α - β| hε
    obtain ⟨δ₂, hδ₂, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hx
    set δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    refine hno ⟨ū x, hasApproxTendstoAt_of_const_nhds hδ fun y hy ↦ ?_⟩
    have hyIoo : y ∈ Ioo a b := hsub (Metric.ball_subset_ball (min_le_right _ _) hy)
    have hlt : |ū y - ū x| < |α - β| := by
      simpa only [Real.dist_eq] using hball (Metric.ball_subset_ball (min_le_left _ _) hy)
    rcases hū_val y hyIoo with hya | hyb <;> rcases hū_val x hx with hxa | hxb
    · rw [hya, hxa]
    · rw [hya, hxb] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [hyb, hxa, abs_sub_comm] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [hyb, hxb]
  · obtain ⟨l, r, hr, _, hne_val, _, hleft, hright⟩ :=
      left_const_of_not_continuousAt hne hū_bv hū_rc hū_val hx hncont
    exact not_hasApproxTendstoAt_of_jump hr hne_val hleft hright

end StructureHelpers

section StructureMain

/-- **Existence and uniqueness of the right-continuous representative** of a two-valued BV function
on `(a, b)`: `ū` agrees almost everywhere with `u`, is right-continuous everywhere on `(a, b)`,
takes values strictly in `{α, β}`, and its discontinuity points on `(a, b)` are precisely
`essJumpSet u (Set.Ioo a b)`. -/
theorem exists_unique_rightContinuous_of_memTwoValuedBV {a b α β : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hne : α ≠ β) (hu : MemTwoValuedBV a b α β u) :
    ∃ ū : ℝ → ℝ,
      (ū =ᵐ[volume.restrict (Ioo a b)] u ∧
        (∀ x ∈ Ioo a b, ContinuousWithinAt ū (Ici x) x) ∧
        (∀ x ∈ Ioo a b, ū x = α ∨ ū x = β) ∧
        (∀ x ∈ Ioo a b, x ∈ essJumpSet u (Ioo a b) ↔ ¬ ContinuousWithinAt ū (Ioo a b) x) ∧
        (∀ x ∈ Ioo a b, x ∈ essJumpSet u (Ioo a b) ↔ ¬ ContinuousAt ū x)) ∧
      ∀ v : ℝ → ℝ, v =ᵐ[volume.restrict (Ioo a b)] u →
        (∀ x ∈ Ioo a b, ContinuousWithinAt v (Ici x) x) → Set.EqOn v ū (Ioo a b) := by
  obtain ⟨ū, hū_ae, hū_rc, hū_var, hū_val⟩ := exists_rightContinuous_rep_memTwoValuedBV hab hu
  have hū_bv : BoundedVariationOn ū (Ioo a b) := by
    rw [BoundedVariationOn, hū_var]; exact hu.totalVariationOn_lt_top.ne
  refine ⟨ū, ⟨hū_ae, hū_rc, hū_val, fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun v hv_ae hv_rc ↦ ?_⟩
  · rw [continuousWithinAt_iff_continuousAt (isOpen_Ioo.mem_nhds hx)]
    exact essJumpSet_iff_not_continuousAt_of_rightContinuous hne hū_ae hū_bv hū_rc hū_val hx
  · exact essJumpSet_iff_not_continuousAt_of_rightContinuous hne hū_ae hū_bv hū_rc hū_val hx
  · exact eqOn_Ioo_of_rightContinuous_ae_eq hv_rc hū_rc (hv_ae.trans hū_ae.symm)

end StructureMain

section PartitionAndVariationHelpers

private lemma edist_eq_ofReal_abs_sub_of_ne {α β x y : ℝ}
    (hx : x = α ∨ x = β) (hy : y = α ∨ y = β) (hne : x ≠ y) :
    edist x y = ENNReal.ofReal |β - α| := by
  rw [edist_dist, Real.dist_eq]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · rw [abs_sub_comm]
  · rfl
  · exact absurd rfl hne

private lemma strictMono_jump_variation_lower {a b α β : ℝ} (hne : α ≠ β) {g : ℝ → ℝ}
    (hbv : BoundedVariationOn g (Ioo a b))
    (hrc : ∀ x ∈ Ioo a b, ContinuousWithinAt g (Ici x) x)
    (hval : ∀ x ∈ Ioo a b, g x = α ∨ g x = β)
    {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t)
    (ht_mem : ∀ i : Fin m, t i ∈ Ioo a b) (ht_disc : ∀ i : Fin m, ¬ ContinuousAt g (t i)) :
    (m : ℝ≥0∞) * ENNReal.ofReal |β - α| ≤ eVariationOn g (Ioo a b) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hleft_ex : ∀ i : Fin m, ∃ l r : ℝ, 0 < r ∧ l ∈ ({α, β} : Set ℝ) ∧ l ≠ g (t i) ∧
      Ioo (t i - r) (t i + r) ⊆ Ioo a b ∧
      (∀ y ∈ Ioo (t i - r) (t i), g y = l) ∧ (∀ y ∈ Ico (t i) (t i + r), g y = g (t i)) :=
    fun i ↦ left_const_of_not_continuousAt hne hbv hrc hval (ht_mem i) (ht_disc i)
  choose l r hr hl_mem hl_ne hsub hleft _ using hleft_ex
  let y : Fin m → ℝ := fun i ↦
    (max (if h : (i : ℕ) = 0 then a else t ⟨i - 1, by omega⟩) (t i - r i) + t i) / 2
  have hy_bounds : ∀ i : Fin m,
      (if h : (i : ℕ) = 0 then a else t ⟨i - 1, by omega⟩) < y i ∧
        t i - r i < y i ∧ y i < t i := fun i ↦ by
    let lval : ℝ := if h : (i : ℕ) = 0 then a else t ⟨i - 1, by omega⟩
    have h1 : lval < t i := by
      dsimp only [lval]; split_ifs with hi
      · exact (ht_mem i).1
      · exact ht (by simp [Fin.lt_def]; omega)
    have h2 : t i - r i < t i := sub_lt_self _ (hr i)
    have hm_lt : max lval (t i - r i) < t i := max_lt h1 h2
    have hlt_y : max lval (t i - r i) < y i := by
      dsimp only [y, lval]; linarith
    have hy_lt : y i < t i := by
      dsimp only [y, lval]; linarith
    exact ⟨(le_max_left _ _).trans_lt hlt_y, (le_max_right _ _).trans_lt hlt_y, hy_lt⟩
  have hy_mem : ∀ i : Fin m, y i ∈ Ioo a b := fun i ↦ by
    have hyb := hy_bounds i
    refine ⟨?_, hyb.2.2.trans (ht_mem i).2⟩
    split_ifs at hyb with hi
    · exact hyb.1
    · exact (ht_mem _).1.trans hyb.1
  have hy_edist : ∀ i : Fin m, edist (g (t i)) (g (y i)) = ENNReal.ofReal |β - α| := fun i ↦ by
    have hyb := hy_bounds i
    rw [hleft i (y i) ⟨hyb.2.1, hyb.2.2⟩]
    exact edist_eq_ofReal_abs_sub_of_ne (hval (t i) (ht_mem i)) (hl_mem i) (hl_ne i).symm
  let p : ℕ → ℝ := fun k ↦
    if hk : k < 2 * m then
      if Even k then y ⟨k / 2, by omega⟩ else t ⟨k / 2, by omega⟩
    else t ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let q : ℕ → ℝ := fun k ↦ p (min k (2 * m - 1))
  have hp_lt : ∀ k, k + 1 < 2 * m → p k < p (k + 1) := fun k hk ↦ by
    have hk_lt : k < 2 * m := by omega
    dsimp only [p]
    simp only [hk_lt, hk, ↓reduceDIte]
    by_cases hev : Even k
    · have hnot : ¬ Even (k + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
      simp only [hev, hnot, ↓reduceIte]
      have hk2 : k % 2 = 0 := Nat.even_iff.mp hev
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      simp_rw [hdiv]
      exact (hy_bounds ⟨k / 2, by omega⟩).2.2
    · have hev1 : Even (k + 1) := Nat.even_add_one.mpr hev
      simp only [hev, hev1, ↓reduceIte]
      have hk2 : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      have hne0 : (k + 1) / 2 ≠ 0 := by omega
      have hyb := (hy_bounds ⟨(k + 1) / 2, by omega⟩).1
      simp only [hne0, ↓reduceDIte] at hyb
      convert hyb using 2
      ext; dsimp; omega
  have hq_mono : Monotone q := monotone_nat_of_le_succ fun k ↦ by
    dsimp only [q]
    rcases le_or_gt (2 * m - 1) k with hk | hk
    · rw [min_eq_right hk, min_eq_right (hk.trans (Nat.le_succ k))]
    · rw [min_eq_left hk.le, min_eq_left (Nat.succ_le_of_lt hk)]
      exact (hp_lt k (by omega)).le
  have hq_mem : ∀ k, q k ∈ Ioo a b := fun k ↦ by
    dsimp only [q, p]
    have hmin_lt : min k (2 * m - 1) < 2 * m := by omega
    simp only [hmin_lt, ↓reduceDIte]
    split_ifs
    · exact hy_mem _
    · exact ht_mem _
  have hvar := eVariationOn.sum_le (f := g) (s := Ioo a b) (n := 2 * m - 1) hq_mono hq_mem
  have hsum_even :
      (∑ i ∈ Finset.range m, edist (g (q (2 * i + 1))) (g (q (2 * i)))) ≤
        ∑ k ∈ Finset.range (2 * m - 1), edist (g (q (k + 1))) (g (q k)) := by
    rw [← Finset.sum_image (f := fun k ↦ edist (g (q (k + 1))) (g (q k)))
      (g := fun i ↦ 2 * i) (fun i _ j _ h ↦ by dsimp at h; omega)]
    refine Finset.sum_le_sum_of_subset ?_
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range] at hi ⊢; omega
  have hterm : ∀ i ∈ Finset.range m,
      edist (g (q (2 * i + 1))) (g (q (2 * i))) = ENNReal.ofReal |β - α| := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have he0 : q (2 * i) = y ⟨i, hi⟩ := by
      dsimp only [q, p]
      simp only [show min (2 * i) (2 * m - 1) = 2 * i by omega,
        show 2 * i < 2 * m by omega, ↓reduceDIte, even_two_mul i, ↓reduceIte]
      congr 1; ext; dsimp; omega
    have he1 : q (2 * i + 1) = t ⟨i, hi⟩ := by
      dsimp only [q, p]
      simp only [show min (2 * i + 1) (2 * m - 1) = 2 * i + 1 by omega,
        show 2 * i + 1 < 2 * m by omega, ↓reduceDIte,
        Nat.even_add_one.not.mpr (not_not.mpr (even_two_mul i)), ↓reduceIte]
      congr 1; ext; dsimp; omega
    rw [he0, he1]
    exact hy_edist ⟨i, hi⟩
  calc
    (m : ℝ≥0∞) * ENNReal.ofReal |β - α|
        = ∑ _i ∈ Finset.range m, ENNReal.ofReal |β - α| := by simp
    _ = ∑ i ∈ Finset.range m, edist (g (q (2 * i + 1))) (g (q (2 * i))) :=
          (Finset.sum_congr rfl hterm).symm
    _ ≤ ∑ k ∈ Finset.range (2 * m - 1), edist (g (q (k + 1))) (g (q k)) := hsum_even
    _ ≤ eVariationOn g (Ioo a b) := hvar

private lemma eqOn_of_isPreconnected_continuousOn_twoValued {α β : ℝ} (hne : α ≠ β)
    {K : Set ℝ} (hK : IsPreconnected K) {g : ℝ → ℝ} (hcont : ContinuousOn g K)
    (hval : ∀ x ∈ K, g x = α ∨ g x = β) :
    ∀ x ∈ K, ∀ y ∈ K, g x = g y := by
  let r : ℝ := |α - β| / 2
  have hr : 0 < r := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hdisj : Disjoint (Metric.ball α r) (Metric.ball β r) := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rw [Metric.mem_ball, Real.dist_eq] at hz₁ hz₂
    have htri : |α - β| ≤ |z - α| + |z - β| := by
      rw [abs_sub_comm z α]; exact abs_sub_le α z β
    dsimp only [r] at hz₁ hz₂
    linarith
  have hsub : g '' K ⊆ Metric.ball α r ∪ Metric.ball β r := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hval x hx with hxa | hxb
    · exact Or.inl (by rw [hxa]; exact Metric.mem_ball_self hr)
    · exact Or.inr (by rw [hxb]; exact Metric.mem_ball_self hr)
  rcases (hK.image g hcont).subset_or_subset Metric.isOpen_ball Metric.isOpen_ball hdisj hsub
    with hA | hB
  · intro x hx y hy
    have hx' : g x ∈ Metric.ball α r := hA ⟨x, hx, rfl⟩
    have hy' : g y ∈ Metric.ball α r := hA ⟨y, hy, rfl⟩
    have hgx : g x = α := (hval x hx).resolve_right fun hxb ↦
      hdisj.notMem_of_mem_left hx' (hxb ▸ Metric.mem_ball_self hr)
    have hgy : g y = α := (hval y hy).resolve_right fun hyb ↦
      hdisj.notMem_of_mem_left hy' (hyb ▸ Metric.mem_ball_self hr)
    rw [hgx, hgy]
  · intro x hx y hy
    have hx' : g x ∈ Metric.ball β r := hB ⟨x, hx, rfl⟩
    have hy' : g y ∈ Metric.ball β r := hB ⟨y, hy, rfl⟩
    have hgx : g x = β := (hval x hx).resolve_left fun hxa ↦
      hdisj.notMem_of_mem_right hx' (hxa ▸ Metric.mem_ball_self hr)
    have hgy : g y = β := (hval y hy).resolve_left fun hya ↦
      hdisj.notMem_of_mem_right hy' (hya ▸ Metric.mem_ball_self hr)
    rw [hgx, hgy]

private noncomputable def partitionIdx {N : ℕ} (t : Fin N → ℝ) (x : ℝ) : Fin (N + 1) :=
  ⟨(Finset.univ.filter fun k : Fin N ↦ t k ≤ x).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin N))⟩

private lemma partitionIdx_mono {N : ℕ} (t : Fin N → ℝ) : Monotone (partitionIdx t) := by
  intro x y hxy
  rw [Fin.le_def]
  dsimp only [partitionIdx]
  exact Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.trans hxy

private lemma partitionIdx_of_lt_first {N : ℕ} {t : Fin N → ℝ} (ht : StrictMono t)
    (hN : 0 < N) {x : ℝ} (hx : x < t ⟨0, hN⟩) : partitionIdx t x = 0 := by
  rw [Fin.ext_iff]
  change (Finset.univ.filter fun k : Fin N ↦ t k ≤ x).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hle
  have hk0 : t ⟨0, hN⟩ ≤ t k := ht.monotone (Nat.zero_le _)
  linarith

private lemma partitionIdx_of_Ico {N : ℕ} {t : Fin N → ℝ} (ht : StrictMono t) (i : Fin N)
    {b x : ℝ} (hx1 : t i ≤ x) (hx2 : x < if h : (i : ℕ) + 1 < N then t ⟨i + 1, h⟩ else b) :
    partitionIdx t x = i.succ := by
  rw [Fin.ext_iff]
  change (Finset.univ.filter fun k : Fin N ↦ t k ≤ x).card = (i : ℕ) + 1
  have hfilt : (Finset.univ.filter fun k : Fin N ↦ t k ≤ x) = Finset.Iic i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    constructor
    · intro hk
      by_contra hlt
      push Not at hlt
      have hsucc : (i : ℕ) + 1 < N := lt_of_le_of_lt hlt k.2
      simp only [hsucc, ↓reduceDIte] at hx2
      have hle : t ⟨(i : ℕ) + 1, hsucc⟩ ≤ t k := ht.monotone (by simp [Fin.le_def]; omega)
      linarith
    · intro hki
      exact (ht.monotone hki).trans hx1
  rw [hfilt, Fin.card_Iic]

private lemma partitionIdx_of_subinterval {N : ℕ} {t : Fin N → ℝ} (ht : StrictMono t)
    {a b : ℝ} (k : Fin (N + 1))
    {x : ℝ} (hx : x ∈ Ioo (if h : (k : ℕ) = 0 then a else t ⟨k - 1, by omega⟩)
      (if h : (k : ℕ) < N then t ⟨k, h⟩ else b)) :
    partitionIdx t x = k := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact Fin.ext (by omega)
    · simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceDIte, hN] at hx
      exact partitionIdx_of_lt_first ht hN hx.2
  · simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta] at hx
    exact partitionIdx_of_Ico ht i hx.1.le hx.2

private lemma eVariationOn_fin_univ {N : ℕ} (c : Fin (N + 1) → ℝ) :
    eVariationOn c Set.univ = ∑ i : Fin N, edist (c i.castSucc) (c i.succ) := by
  let u : ℕ → Fin (N + 1) := fun k ↦ ⟨min k N, by omega⟩
  have hu : Monotone u := fun _ _ h ↦ min_le_min_right N h
  have himg : u '' Iic N = Set.univ := by
    ext k
    simp only [mem_image, mem_Iic, mem_univ, iff_true]
    refine ⟨k.1, Nat.le_of_lt_succ k.2, ?_⟩
    ext; simp [u, Nat.le_of_lt_succ k.2]
  rw [← himg, eVariationOn.image_range_of_monotone c hu N,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ edist (c (u i)) (c (u (i + 1)))) N]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hu0 : u i = i.castSucc := by ext; simp [u, i.isLt.le]
  have hu1 : u (i + 1) = i.succ := by ext; simp [u, i.isLt]
  rw [hu0, hu1]

private lemma eVariationOn_comp_partitionIdx_le {N : ℕ} (t : Fin N → ℝ) (c : Fin (N + 1) → ℝ) :
    eVariationOn (fun x ↦ c (partitionIdx t x)) Set.univ ≤
      ∑ i : Fin N, edist (c i.castSucc) (c i.succ) := by
  refine (eVariationOn.comp_le_of_monotoneOn c (partitionIdx t)
    ((partitionIdx_mono t).monotoneOn _) (mapsTo_univ _ _)).trans_eq ?_
  exact eVariationOn_fin_univ c

end PartitionAndVariationHelpers

section StructureMain

/-- **Finiteness of the essential jump set** of a two-valued BV function on `(a, b)`. -/
theorem finite_essJumpSet_of_memTwoValuedBV {a b α β : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hne : α ≠ β) (hu : MemTwoValuedBV a b α β u) :
    (essJumpSet u (Ioo a b)).Finite := by
  obtain ⟨ū, hū_ae, hū_rc, hū_var, hū_val⟩ := exists_rightContinuous_rep_memTwoValuedBV hab hu
  have hū_bv : BoundedVariationOn ū (Ioo a b) := by
    rw [BoundedVariationOn, hū_var]; exact hu.totalVariationOn_lt_top.ne
  have hpos : 0 < |β - α| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨N, hN⟩ := exists_nat_gt ((eVariationOn ū (Ioo a b)).toReal / |β - α|)
  have hN_pos : 0 < N := by
    have hnn : 0 ≤ (eVariationOn ū (Ioo a b)).toReal / |β - α| :=
      div_nonneg ENNReal.toReal_nonneg hpos.le
    exact Nat.cast_pos.mp (hnn.trans_lt hN)
  have hlt_enn : eVariationOn ū (Ioo a b) < (N : ℝ≥0∞) * ENNReal.ofReal |β - α| := by
    have hlt_r : (eVariationOn ū (Ioo a b)).toReal < (N : ℝ) * |β - α| :=
      (div_lt_iff₀ hpos).mp hN
    rw [← ENNReal.ofReal_toReal hū_bv, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (Nat.cast_pos.mpr hN_pos) hpos)).mpr hlt_r
  by_contra hinf
  obtain ⟨s, hs_sub, hs_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq N
  let e := s.orderEmbOfFin hs_card
  have hlow := strictMono_jump_variation_lower hne hū_bv hū_rc hū_val e.strictMono
    (fun i ↦ essJumpSet_subset u (Ioo a b) (hs_sub (s.orderEmbOfFin_mem hs_card i)))
    (fun i ↦ (essJumpSet_iff_not_continuousAt_of_rightContinuous hne hū_ae hū_bv hū_rc hū_val
      (essJumpSet_subset u (Ioo a b) (hs_sub (s.orderEmbOfFin_mem hs_card i)))).mp
      (hs_sub (s.orderEmbOfFin_mem hs_card i)))
  exact absurd (hlow.trans_lt hlt_enn) (lt_irrefl _)

private lemma exists_mem_Ico_partition {b : ℝ} {N : ℕ} {t : Fin N → ℝ} (hN : 0 < N) {x : ℝ}
    (hge : t ⟨0, hN⟩ ≤ x) (hxb : x < b) :
    ∃ i : Fin N, x ∈ Ico (t i) (if h : (i : ℕ) + 1 < N then t ⟨i + 1, h⟩ else b) := by
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ t i ≤ x
  have hS_ne : S.Nonempty := ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩
  let i : Fin N := S.max' hS_ne
  have hi_le : t i ≤ x := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have hi_lt : x < if h : (i : ℕ) + 1 < N then t ⟨i + 1, h⟩ else b := by
    split_ifs with hi1
    · by_contra hge1; push Not at hge1
      have hmem1 : ⟨(i : ℕ) + 1, hi1⟩ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge1⟩
      have hle1 := Finset.le_max' S _ hmem1
      change (i : ℕ) + 1 ≤ (i : ℕ) at hle1; omega
    · exact hxb
  exact ⟨i, hi_le, hi_lt⟩

/-- **Finite partition structure** of a two-valued BV function on `(a, b)`: `essJumpSet u (Ioo a b)`
is enumerated by a strictly increasing tuple `s : Fin N → ℝ` (`N = (essJumpSet u (Ioo a b)).ncard`),
and the right-continuous representative `ū` is constant on `(a, s 0)` (or `(a, b)` when `N = 0`)
and on each `[s i, s (i + 1))` and `[s (N - 1), b)`, taking alternating values in `{α, β}` across
each jump point `s i`. -/
theorem exists_strictMono_partition_of_memTwoValuedBV {a b α β : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hne : α ≠ β) (hu : MemTwoValuedBV a b α β u) :
    ∃ (N : ℕ) (s : Fin N → ℝ) (ū : ℝ → ℝ) (c : Fin (N + 1) → ℝ),
      N = (essJumpSet u (Ioo a b)).ncard ∧
      StrictMono s ∧
      Set.range s = essJumpSet u (Ioo a b) ∧
      (∀ i : Fin N, s i ∈ Ioo a b) ∧
      ū =ᵐ[volume.restrict (Ioo a b)] u ∧
      (∀ x ∈ Ioo a b, ContinuousWithinAt ū (Ici x) x) ∧
      (∀ k : Fin (N + 1), c k = α ∨ c k = β) ∧
      (∀ i : Fin N, c i.castSucc ≠ c i.succ) ∧
      (∀ x ∈ Ioo a (if h : 0 < N then s ⟨0, h⟩ else b), ū x = c 0) ∧
      (∀ i : Fin N, ∀ x ∈ Ico (s i) (if h : (i : ℕ) + 1 < N then s ⟨i + 1, h⟩ else b),
        ū x = c i.succ) := by
  obtain ⟨ū, hū_ae, hū_rc, hū_var, hū_val⟩ := exists_rightContinuous_rep_memTwoValuedBV hab hu
  have hū_bv : BoundedVariationOn ū (Ioo a b) := by
    rw [BoundedVariationOn, hū_var]; exact hu.totalVariationOn_lt_top.ne
  have hfin : (essJumpSet u (Ioo a b)).Finite :=
    finite_essJumpSet_of_memTwoValuedBV hab hne hu
  let J_fin := hfin.toFinset
  let N : ℕ := (essJumpSet u (Ioo a b)).ncard
  have hcard : J_fin.card = N := (Set.ncard_eq_toFinset_card _ hfin).symm
  let e := J_fin.orderEmbOfFin hcard
  let s : Fin N → ℝ := fun i ↦ e i
  have hs_mono : StrictMono s := e.strictMono
  have hs_range : Set.range s = essJumpSet u (Ioo a b) := by
    change Set.range e = essJumpSet u (Ioo a b)
    rw [Finset.range_orderEmbOfFin, hfin.coe_toFinset]
  have hs_mem : ∀ i : Fin N, s i ∈ Ioo a b := fun i ↦
    essJumpSet_subset u (Ioo a b) (hs_range ▸ mem_range_self i)
  have hjump_iff : ∀ x ∈ Ioo a b, x ∈ essJumpSet u (Ioo a b) ↔ ¬ ContinuousAt ū x := fun _ hx ↦
    essJumpSet_iff_not_continuousAt_of_rightContinuous hne hū_ae hū_bv hū_rc hū_val hx
  let d₀ : ℝ := if h : 0 < N then s ⟨0, h⟩ else b
  have hd₀_gt : a < d₀ := by
    dsimp only [d₀]; split_ifs with hN
    · exact (hs_mem ⟨0, hN⟩).1
    · exact hab
  have hd₀_le : d₀ ≤ b := by
    dsimp only [d₀]; split_ifs with hN
    · exact (hs_mem ⟨0, hN⟩).2.le
    · exact le_rfl
  have hd₀_sub : Ioo a d₀ ⊆ Ioo a b := Ioo_subset_Ioo_right hd₀_le
  have hd₀_disj : Disjoint (Ioo a d₀) (essJumpSet u (Ioo a b)) := by
    rw [Set.disjoint_left]
    intro x hx hxJ
    rw [← hs_range] at hxJ
    obtain ⟨i, rfl⟩ := hxJ
    have hN : 0 < N := Fin.pos i
    have hx' : s i < s ⟨0, hN⟩ := by
      dsimp only [d₀] at hx; simp only [hN, ↓reduceDIte] at hx; exact hx.2
    exact absurd (hs_mono.monotone (Nat.zero_le _)) hx'.not_ge
  have hd₀_cont : ContinuousOn ū (Ioo a d₀) := fun x hx ↦
    (by_contra fun hnc ↦ Set.disjoint_left.mp hd₀_disj hx
      ((hjump_iff x (hd₀_sub hx)).mpr hnc)).continuousWithinAt
  have hd₀_const : ∀ x ∈ Ioo a d₀, ∀ y ∈ Ioo a d₀, ū x = ū y :=
    eqOn_of_isPreconnected_continuousOn_twoValued hne isPreconnected_Ioo hd₀_cont
      fun x hx ↦ hū_val x (hd₀_sub hx)
  let c₀ : ℝ := ū ((a + d₀) / 2)
  have hc₀_eq : ∀ x ∈ Ioo a d₀, ū x = c₀ := fun x hx ↦
    hd₀_const x hx ((a + d₀) / 2) ⟨by linarith, by linarith⟩
  have hIco_const : ∀ i : Fin N,
      ∀ x ∈ Ico (s i) (if h : (i : ℕ) + 1 < N then s ⟨i + 1, h⟩ else b), ū x = ū (s i) := by
    intro i x hx
    let rᵢ : ℝ := if h : (i : ℕ) + 1 < N then s ⟨i + 1, h⟩ else b
    have hrᵢ_le : rᵢ ≤ b := by
      dsimp only [rᵢ]; split_ifs with hi
      · exact (hs_mem ⟨i + 1, hi⟩).2.le
      · exact le_rfl
    have hIco_sub : Ico (s i) rᵢ ⊆ Ioo a b := fun y hy ↦
      ⟨(hs_mem i).1.trans_le hy.1, hy.2.trans_le hrᵢ_le⟩
    have hIoo_disj : Disjoint (Ioo (s i) rᵢ) (essJumpSet u (Ioo a b)) := by
      rw [Set.disjoint_left]
      intro z hz hzJ
      rw [← hs_range] at hzJ
      obtain ⟨j, rfl⟩ := hzJ
      have hij : i < j := hs_mono.lt_iff_lt.mp hz.1
      have hi1 : (i : ℕ) + 1 < N := lt_of_le_of_lt hij j.2
      have hle : s ⟨(i : ℕ) + 1, hi1⟩ ≤ s j := hs_mono.monotone (by simp [Fin.le_def]; omega)
      have hz2 : s j < s ⟨(i : ℕ) + 1, hi1⟩ := by
        dsimp only [rᵢ] at hz; simp only [hi1, ↓reduceDIte] at hz; exact hz.2
      linarith
    have hIco_cont : ContinuousOn ū (Ico (s i) rᵢ) := fun y hy ↦ by
      rcases hy.1.eq_or_lt with hy_eq | hlt
      · rw [← hy_eq]; exact (hū_rc (s i) (hs_mem i)).mono Ico_subset_Ici_self
      · exact (by_contra fun hnc ↦ Set.disjoint_left.mp hIoo_disj ⟨hlt, hy.2⟩
          ((hjump_iff y (hIco_sub hy)).mpr hnc)).continuousWithinAt
    have hconst := eqOn_of_isPreconnected_continuousOn_twoValued hne isPreconnected_Ico hIco_cont
      fun y hy ↦ hū_val y (hIco_sub hy)
    have hsi_mem : s i ∈ Ico (s i) rᵢ := ⟨le_rfl, by
      dsimp only [rᵢ]; split_ifs with hi
      · exact hs_mono (by simp [Fin.lt_def])
      · exact (hs_mem i).2⟩
    exact hconst x hx (s i) hsi_mem
  let c : Fin (N + 1) → ℝ := Fin.cons c₀ (fun i : Fin N ↦ ū (s i))
  have hc_mem : ∀ k : Fin (N + 1), c k = α ∨ c k = β := by
    refine Fin.cases ?_ (fun i ↦ ?_)
    · exact hū_val ((a + d₀) / 2) (hd₀_sub ⟨by linarith, by linarith⟩)
    · exact hū_val (s i) (hs_mem i)
  have hc_alt : ∀ i : Fin N, c i.castSucc ≠ c i.succ := fun i heq ↦ by
    apply (hjump_iff (s i) (hs_mem i)).mp (hs_range ▸ mem_range_self i)
    rw [Metric.continuousAt_iff]
    let rᵢ : ℝ := if h : (i : ℕ) + 1 < N then s ⟨i + 1, h⟩ else b
    have hsi_lt : s i < rᵢ := by
      dsimp only [rᵢ]; split_ifs with hi
      · exact hs_mono (by simp [Fin.lt_def])
      · exact (hs_mem i).2
    let lᵢ : ℝ := if h : (i : ℕ) = 0 then a else s ⟨i - 1, by omega⟩
    have hli_lt : lᵢ < s i := by
      dsimp only [lᵢ]; split_ifs with hi0
      · exact (hs_mem i).1
      · exact hs_mono (by simp [Fin.lt_def]; omega)
    have hleft_const : ∀ y ∈ Ioo lᵢ (s i), ū y = c i.succ := fun y hy ↦ by
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi_pos
      · have hy_mem : y ∈ Ioo a d₀ := by
          have hy_a : a < y := by
            dsimp only [lᵢ] at hy; simp only [hi0, ↓reduceDIte] at hy; exact hy.1
          have hy_d : y < d₀ := by
            dsimp only [d₀]; simp only [Fin.pos i, ↓reduceDIte]
            exact hy.2.trans_le (hs_mono.monotone (by simp [Fin.le_def, hi0]))
          exact ⟨hy_a, hy_d⟩
        have hcs : i.castSucc = 0 := Fin.ext hi0
        rw [hc₀_eq y hy_mem]; rw [hcs] at heq; simpa [c] using heq
      · let j : Fin N := ⟨i - 1, by omega⟩
        have hj_succ : j.succ = i.castSucc := Fin.ext (by dsimp [j]; omega)
        have hj_next : (j : ℕ) + 1 < N := by dsimp [j]; omega
        have hy_mem : y ∈ Ico (s j) (if h : (j : ℕ) + 1 < N then s ⟨j + 1, h⟩ else b) := by
          simp only [hj_next, ↓reduceDIte]
          have hne0 : (i : ℕ) ≠ 0 := by omega
          dsimp only [lᵢ] at hy; simp only [hne0, ↓reduceDIte] at hy
          refine ⟨hy.1.le, ?_⟩
          convert hy.2 using 2; ext; dsimp [j]; omega
        have h1 : c i.castSucc = ū (s j) := by rw [← hj_succ]; simp [c]
        have h2 : c i.succ = ū (s i) := by simp [c]
        rw [hIco_const j y hy_mem, ← h1, heq, h2]
    intro ε hε
    refine ⟨min (s i - lᵢ) (rᵢ - s i), lt_min (sub_pos.mpr hli_lt) (sub_pos.mpr hsi_lt),
      fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases lt_or_ge y (s i) with hy_lt | hy_ge
    · rw [hleft_const y ⟨by linarith [(abs_lt.mp hy).1, min_le_left (s i - lᵢ) (rᵢ - s i)],
        hy_lt⟩]
      simpa [c] using hε
    · rw [hIco_const i y ⟨hy_ge,
        by linarith [(abs_lt.mp hy).2, min_le_right (s i - lᵢ) (rᵢ - s i)]⟩, sub_self, abs_zero]
      exact hε
  refine ⟨N, s, ū, c, rfl, hs_mono, hs_range, hs_mem, hū_ae, hū_rc, hc_mem, hc_alt,
    fun x hx ↦ ?_, fun i x hx ↦ ?_⟩
  · simp only [c, Fin.cons_zero]; exact hc₀_eq x hx
  · simp only [c, Fin.cons_succ]; exact hIco_const i x hx

/-- **Exact total variation counting formula** for two-valued BV functions on `(a, b)`:
`TauCeti.totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u` equals
`ENNReal.ofReal |β - α| * (essJumpSet u (Ioo a b)).ncard`. -/
theorem totalVariationOn_eq_ncard_essJumpSet_of_memTwoValuedBV {a b α β : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hne : α ≠ β) (hu : MemTwoValuedBV a b α β u) :
    totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u =
      ENNReal.ofReal |β - α| * ((essJumpSet u (Ioo a b)).ncard : ℝ≥0∞) := by
  obtain ⟨N, s, ū, c, hN_eq, hs_mono, _, hs_mem, hū_ae, hū_rc, hc_mem, hc_alt,
    hc₀, hci⟩ := exists_strictMono_partition_of_memTwoValuedBV hab hne hu
  obtain ⟨g, hg_ae, hg_rc, hg_var, _⟩ := exists_rightContinuous_rep_memTwoValuedBV hab hu
  have hū_eq_g : Set.EqOn ū g (Ioo a b) :=
    eqOn_Ioo_of_rightContinuous_ae_eq hū_rc hg_rc (hū_ae.trans hg_ae.symm)
  have hū_var : eVariationOn ū (Ioo a b) = totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u := by
    rw [eVariationOn.congr hū_eq_g, hg_var]
  have hsum_eq : (∑ i : Fin N, edist (c i.castSucc) (c i.succ)) =
      ENNReal.ofReal |β - α| * (N : ℝ≥0∞) := by
    have hterm : ∀ i : Fin N, edist (c i.castSucc) (c i.succ) = ENNReal.ofReal |β - α| := fun i ↦
      edist_eq_ofReal_abs_sub_of_ne (hc_mem i.castSucc) (hc_mem i.succ) (hc_alt i)
    simp [Finset.sum_congr rfl fun i _ ↦ hterm i, mul_comm]
  have hū_eq_idx : Set.EqOn ū (fun x ↦ c (partitionIdx s x)) (Ioo a b) := fun x hx ↦ by
    rcases lt_or_ge x (if h : 0 < N then s ⟨0, h⟩ else b) with hlt | hge
    · rw [hc₀ x ⟨hx.1, hlt⟩]
      dsimp only
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact congrArg c (Fin.ext (by omega))
      · simp only [hN, ↓reduceDIte] at hlt
        rw [partitionIdx_of_lt_first hs_mono hN hlt]
    · rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [lt_self_iff_false, ↓reduceDIte] at hge; linarith [hx.2]
      · simp only [hN, ↓reduceDIte] at hge
        obtain ⟨i, hi_le, hi_lt⟩ := exists_mem_Ico_partition hN hge hx.2
        dsimp only
        rw [hci i x ⟨hi_le, hi_lt⟩, partitionIdx_of_Ico hs_mono i hi_le hi_lt]
  have hupper : eVariationOn ū (Ioo a b) ≤ ENNReal.ofReal |β - α| * (N : ℝ≥0∞) := by
    rw [eVariationOn.congr hū_eq_idx, ← hsum_eq]
    exact (eVariationOn.mono _ (subset_univ _)).trans (eVariationOn_comp_partitionIdx_le s c)
  have hlower : ENNReal.ofReal |β - α| * (N : ℝ≥0∞) ≤ eVariationOn ū (Ioo a b) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · let p : Fin (N + 1) → ℝ := Fin.cons ((a + s ⟨0, hN⟩) / 2) s
      have hp_mono : StrictMono p := by
        intro j
        refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro k <;>
          refine Fin.cases ?_ (fun k' ↦ ?_) k <;> intro hjk'
        · exact absurd hjk' (lt_irrefl _)
        · simp only [p, Fin.cons_zero, Fin.cons_succ]
          have h0 : (a + s ⟨0, hN⟩) / 2 < s ⟨0, hN⟩ := by linarith [(hs_mem ⟨0, hN⟩).1]
          exact h0.trans_le (hs_mono.monotone (Nat.zero_le _))
        · exact absurd hjk' (not_lt.mpr (Fin.zero_le j'.succ))
        · simp only [p, Fin.cons_succ]
          exact hs_mono (Fin.succ_lt_succ_iff.mp hjk')
      have hp_mem : ∀ k : Fin (N + 1), p k ∈ Ioo a b := by
        refine Fin.cases ?_ hs_mem
        simp only [p, Fin.cons_zero]
        exact ⟨by linarith [(hs_mem ⟨0, hN⟩).1], by linarith [(hs_mem ⟨0, hN⟩).2]⟩
      have hp_val : ∀ k : Fin (N + 1), ū (p k) = c k := by
        refine Fin.cases ?_ (fun i ↦ ?_)
        · simp only [p, Fin.cons_zero]
          refine hc₀ _ ⟨by linarith [(hs_mem ⟨0, hN⟩).1], ?_⟩
          simp only [hN, ↓reduceDIte]; linarith [(hs_mem ⟨0, hN⟩).1]
        · simp only [p, Fin.cons_succ]
          refine hci i _ ⟨le_rfl, ?_⟩
          split_ifs with hi1
          · exact hs_mono (by simp [Fin.lt_def])
          · exact (hs_mem i).2
      let q : ℕ → ℝ := fun k ↦ p ⟨min k N, by omega⟩
      have hq_mono : Monotone q := fun j k hjk ↦
        hp_mono.monotone (by simp [Fin.le_def, min_le_min_right N hjk])
      have hq_mem : ∀ k, q k ∈ Ioo a b := fun k ↦ hp_mem _
      have hsum_q : (∑ i ∈ Finset.range N, edist (ū (q (i + 1))) (ū (q i))) =
          ENNReal.ofReal |β - α| * (N : ℝ≥0∞) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i ↦ edist (ū (q (i + 1))) (ū (q i))) N, ← hsum_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hq0 : q i = p i.castSucc := by
          dsimp only [q]
          rw [show (⟨min (i : ℕ) N, by omega⟩ : Fin (N + 1)) = i.castSucc from
            Fin.ext (min_eq_left i.isLt.le)]
        have hq1 : q (i + 1) = p i.succ := by
          dsimp only [q]
          rw [show (⟨min ((i : ℕ) + 1) N, by omega⟩ : Fin (N + 1)) = i.succ from
            Fin.ext (min_eq_left i.isLt)]
        rw [hq0, hq1, hp_val, hp_val, edist_comm]
      exact hsum_q ▸ eVariationOn.sum_le hq_mono hq_mem
  rw [← hū_var, ← hN_eq]
  exact le_antisymm hupper hlower

/-- Specialization of `totalVariationOn_eq_ncard_essJumpSet_of_memTwoValuedBV` to
`BV((a, b); {-1, 1})`: `totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u` equals
`2 * ncard (essJumpSet u (Ioo a b))`. -/
theorem totalVariationOn_eq_two_mul_ncard_essJumpSet {a b : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : MemTwoValuedBV a b (-1) 1 u) :
    totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ u =
      2 * ((essJumpSet u (Ioo a b)).ncard : ℝ≥0∞) := by
  have h := totalVariationOn_eq_ncard_essJumpSet_of_memTwoValuedBV hab (by norm_num) hu
  rwa [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, abs_of_pos zero_lt_two, ENNReal.ofReal_ofNat] at h

end StructureMain

/-! ### Piecewise-constant alternating functions and active witnesses -/

section PiecewiseConstAndWitnesses

private lemma piecewiseConst_ae_eq_partitionIdx {a b : ℝ} {N : ℕ} {t : Fin N → ℝ}
    (ht : StrictMono t) {c : Fin (N + 1) → ℝ} {v : ℝ → ℝ}
    (hv : ∀ k : Fin (N + 1), ∀ x ∈ Ioo (if h : (k : ℕ) = 0 then a else t ⟨k - 1, by omega⟩)
      (if h : (k : ℕ) < N then t ⟨k, h⟩ else b), v x = c k) :
    v =ᵐ[volume.restrict (Ioo a b)] (fun x ↦ c (partitionIdx t x)) := by
  have hnull : volume (Set.range t) = 0 := (Set.finite_range t).measure_zero volume
  have hae_not : ∀ᵐ x ∂volume.restrict (Ioo a b), x ∉ Set.range t :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet, hae_not] with x hx hnt
  have hex_k : ∃ k : Fin (N + 1),
      x ∈ Ioo (if h : (k : ℕ) = 0 then a else t ⟨k - 1, by omega⟩)
        (if h : (k : ℕ) < N then t ⟨k, h⟩ else b) := by
    rcases lt_or_ge x (if h : 0 < N then t ⟨0, h⟩ else b) with hlt | hge
    · exact ⟨0, by simpa using ⟨hx.1, hlt⟩⟩
    · rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [lt_self_iff_false, ↓reduceDIte] at hge; linarith [hx.2]
      · simp only [hN, ↓reduceDIte] at hge
        obtain ⟨i, hi_le, hi_lt⟩ := exists_mem_Ico_partition hN hge hx.2
        have hi_ne : t i ≠ x := fun heq ↦ hnt ⟨i, heq⟩
        exact ⟨i.succ, by simpa using ⟨lt_of_le_of_ne hi_le hi_ne, hi_lt⟩⟩
  obtain ⟨k, hk⟩ := hex_k
  rw [hv k x hk, partitionIdx_of_subinterval ht k hk]

/-- A piecewise-constant function on `(a, b)` taking values in `{α, β}` on the open subintervals
of a strictly increasing partition `t` belongs to `MemTwoValuedBV a b α β`. -/
theorem memTwoValuedBV_piecewiseConst {a b α β : ℝ}
    {N : ℕ} {t : Fin N → ℝ} (ht : StrictMono t)
    {c : Fin (N + 1) → ℝ} (hc_mem : ∀ k : Fin (N + 1), c k = α ∨ c k = β)
    {v : ℝ → ℝ}
    (hv : ∀ k : Fin (N + 1), ∀ x ∈ Ioo (if h : (k : ℕ) = 0 then a else t ⟨k - 1, by omega⟩)
      (if h : (k : ℕ) < N then t ⟨k, h⟩ else b), v x = c k) :
    MemTwoValuedBV a b α β v := by
  let v₀ : ℝ → ℝ := fun x ↦ c (partitionIdx t x)
  have hv_ae : v =ᵐ[volume.restrict (Ioo a b)] v₀ := piecewiseConst_ae_eq_partitionIdx ht hv
  have hv₀_bv : BoundedVariationOn v₀ Set.univ := by
    rw [BoundedVariationOn]
    exact ((eVariationOn_comp_partitionIdx_le t c).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ (edist_ne_top _ _).lt_top)).ne
  have hv₀_memBV : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ v₀ := by
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
    exact memBV_iff.mpr ⟨hv₀_bv.integrable, hv₀_bv.totalVariationOn_lt_top _⟩
  have hv₀_two : MemTwoValuedBV a b α β v₀ :=
    ⟨hv₀_memBV, ae_restrict_of_ae (Eventually.of_forall fun x ↦ hc_mem (partitionIdx t x))⟩
  exact (memTwoValuedBV_congr_ae hv_ae).mpr hv₀_two

/-- The essential jump set of a piecewise-constant alternating function across
`a < t 0 < ... < t (N - 1) < b` equals `{t 0, ..., t (N - 1)}`. -/
theorem essJumpSet_piecewiseConst {a b : ℝ}
    {N : ℕ} {t : Fin N → ℝ} (ht : StrictMono t) (ht_mem : ∀ i : Fin N, t i ∈ Ioo a b)
    {c : Fin (N + 1) → ℝ} (hc_alt : ∀ i : Fin N, c i.castSucc ≠ c i.succ)
    {v : ℝ → ℝ}
    (hv : ∀ k : Fin (N + 1), ∀ x ∈ Ioo (if h : (k : ℕ) = 0 then a else t ⟨k - 1, by omega⟩)
      (if h : (k : ℕ) < N then t ⟨k, h⟩ else b), v x = c k) :
    essJumpSet v (Ioo a b) = Set.range t := by
  let v₀ : ℝ → ℝ := fun x ↦ c (partitionIdx t x)
  have hv_ae : v =ᵐ[volume.restrict (Ioo a b)] v₀ := piecewiseConst_ae_eq_partitionIdx ht hv
  rw [essJumpSet_congr_ae hv_ae]
  ext x
  simp only [mem_essJumpSet, mem_range]
  constructor
  · rintro ⟨hx, hno⟩
    by_contra hnt
    rcases lt_or_ge x (if h : 0 < N then t ⟨0, h⟩ else b) with hlt | hge
    · obtain ⟨δ, hδ, hball⟩ :=
        Metric.isOpen_iff.mp isOpen_Ioo x (⟨hx.1, hlt⟩ : x ∈ Ioo a _)
      refine hno ⟨c 0, hasApproxTendstoAt_of_const_nhds hδ fun y hy ↦ ?_⟩
      dsimp only [v₀]
      have hy_mem := hball hy
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact congrArg c (Fin.ext (by omega))
      · simp only [hN, ↓reduceDIte] at hy_mem
        rw [partitionIdx_of_lt_first ht hN hy_mem.2]
    · rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [lt_self_iff_false, ↓reduceDIte] at hge; linarith [hx.2]
      · simp only [hN, ↓reduceDIte] at hge
        obtain ⟨i, hi_le, hi_lt⟩ := exists_mem_Ico_partition hN hge hx.2
        have hi_ne : t i ≠ x := fun heq ↦ hnt ⟨i, heq⟩
        obtain ⟨δ, hδ, hball⟩ :=
          Metric.isOpen_iff.mp isOpen_Ioo x ⟨lt_of_le_of_ne hi_le hi_ne, hi_lt⟩
        refine hno ⟨c i.succ, hasApproxTendstoAt_of_const_nhds hδ fun y hy ↦ ?_⟩
        dsimp only [v₀]
        have hy_mem := hball hy
        rw [partitionIdx_of_Ico ht i hy_mem.1.le hy_mem.2]
  · rintro ⟨i, rfl⟩
    refine ⟨ht_mem i, ?_⟩
    let l_end : ℝ := if h : (i : ℕ) = 0 then a else t ⟨i - 1, by omega⟩
    let r_end : ℝ := if h : (i : ℕ) + 1 < N then t ⟨i + 1, h⟩ else b
    have hl_lt : l_end < t i := by
      dsimp only [l_end]; split_ifs with hi0
      · exact (ht_mem i).1
      · exact ht (by simp [Fin.lt_def]; omega)
    have hr_lt : t i < r_end := by
      dsimp only [r_end]; split_ifs with hi1
      · exact ht (by simp [Fin.lt_def])
      · exact (ht_mem i).2
    let r : ℝ := min (t i - l_end) (r_end - t i)
    have hr : 0 < r := lt_min (sub_pos.mpr hl_lt) (sub_pos.mpr hr_lt)
    refine not_hasApproxTendstoAt_of_jump hr (hc_alt i) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · have hy_lt : l_end < y := by linarith [hy.1, min_le_left (t i - l_end) (r_end - t i)]
      dsimp only [v₀]
      have hk : y ∈ Ioo (if h : (i.castSucc : ℕ) = 0 then a else t ⟨i.castSucc - 1, by omega⟩)
          (if h : (i.castSucc : ℕ) < N then t ⟨i.castSucc, h⟩ else b) := by
        simpa [l_end] using ⟨hy_lt, hy.2⟩
      rw [partitionIdx_of_subinterval ht i.castSucc hk]
    · have hy_lt : y < r_end := by linarith [hy.2, min_le_right (t i - l_end) (r_end - t i)]
      dsimp only [v₀]
      rw [partitionIdx_of_Ico ht i hy.1 hy_lt]

private lemma stepHalf_piecewise (k : Fin (1 + 1)) (x : ℝ)
    (hx : x ∈ Ioo (if _ : (k : ℕ) = 0 then (0 : ℝ) else (![1 / 2] : Fin 1 → ℝ) ⟨k - 1, by omega⟩)
      (if h : (k : ℕ) < 1 then (![1 / 2] : Fin 1 → ℝ) ⟨k, h⟩ else 1)) :
    (if x < 1 / 2 then (-1 : ℝ) else 1) = ![-1, 1] k := by
  fin_cases k <;> dsimp at hx ⊢ <;> split_ifs <;> first | rfl | linarith [hx.1, hx.2]

/-- Positive nontrivial witness on `(0, 1)`: the single-jump step function
`fun x ↦ if x < 1 / 2 then -1 else 1` belongs to `MemTwoValuedBV 0 1 (-1) 1`. -/
theorem memTwoValuedBV_Ioo_zero_one_step :
    MemTwoValuedBV 0 1 (-1) 1 (fun x : ℝ ↦ if x < 1 / 2 then -1 else 1) :=
  memTwoValuedBV_piecewiseConst (t := ![1 / 2])
    (fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _))
    (c := ![-1, 1]) (fun k ↦ by fin_cases k <;> simp) stepHalf_piecewise

/-- Positive nontrivial witness on `(0, 1)`: the essential jump set of
`fun x ↦ if x < 1 / 2 then -1 else 1` on `(0, 1)` is `{1 / 2}`. -/
theorem essJumpSet_Ioo_zero_one_step :
    essJumpSet (fun x : ℝ ↦ if x < 1 / 2 then (-1 : ℝ) else 1) (Ioo 0 1) = {1 / 2} := by
  have heq := essJumpSet_piecewiseConst (a := 0) (b := 1) (t := ![1 / 2])
    (fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _))
    (fun i ↦ by fin_cases i; exact ⟨by norm_num, by norm_num⟩)
    (c := ![-1, 1]) (fun i ↦ by fin_cases i; norm_num) stepHalf_piecewise
  rw [heq]; ext x; simp

/-- Positive nontrivial witness on `(0, 1)`: the distributional total variation of
`fun x ↦ if x < 1 / 2 then -1 else 1` on `(0, 1)` equals `2`. -/
theorem totalVariationOn_Ioo_zero_one_step :
    totalVariationOn volume ⟨Ioo 0 1, isOpen_Ioo⟩
      (fun x : ℝ ↦ if x < 1 / 2 then (-1 : ℝ) else 1) = 2 := by
  rw [totalVariationOn_eq_two_mul_ncard_essJumpSet zero_lt_one memTwoValuedBV_Ioo_zero_one_step,
    essJumpSet_Ioo_zero_one_step, Set.ncard_singleton, Nat.cast_one, mul_one]

/-- Positive zero-jump witness on `(0, 1)`: the constant function `1` belongs to
`MemTwoValuedBV 0 1 (-1) 1`. -/
theorem memTwoValuedBV_const_one_Ioo_zero_one :
    MemTwoValuedBV 0 1 (-1) 1 (fun _ : ℝ ↦ (1 : ℝ)) :=
  memTwoValuedBV_const (Or.inr rfl)

/-- Positive zero-jump witness on `(0, 1)`: the constant function `1` has empty essential jump
set on `(0, 1)`. -/
theorem essJumpSet_const_one_Ioo_zero_one :
    essJumpSet (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 1) = ∅ :=
  essJumpSet_const 1 (Ioo 0 1)

/-- Positive zero-jump witness on `(0, 1)`: the constant function `1` has zero distributional
total variation on `(0, 1)`. -/
theorem totalVariationOn_const_one_Ioo_zero_one :
    totalVariationOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
  rw [totalVariationOn_eq_two_mul_ncard_essJumpSet zero_lt_one
    memTwoValuedBV_const_one_Ioo_zero_one, essJumpSet_const_one_Ioo_zero_one, Set.ncard_empty,
    Nat.cast_zero, mul_zero]

/-- Negative witness on `(0, 1)`: the identity function `id` does not belong to
`MemTwoValuedBV 0 1 (-1) 1`. -/
theorem not_memTwoValuedBV_id_Ioo_zero_one :
    ¬ MemTwoValuedBV 0 1 (-1) 1 (id : ℝ → ℝ) := by
  intro hid
  have hpos : volume (Ioo (0 : ℝ) 1) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume ⟨1 / 2, by norm_num, by norm_num⟩).ne'
  obtain ⟨x, hxIoo, hxeq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos hid.ae_mem
  dsimp only [id] at hxeq
  rcases hxeq with h1 | h1 <;> linarith [hxIoo.1, hxIoo.2]

end PiecewiseConstAndWitnesses

end TwoValuedBV
