module

public import PaperLib.MeasureTheory.Covering.StrongDifferentiation.Defs

import PaperLib.MeasureTheory.Covering.IntervalSubcover
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Iterated Maximal Operators and the Zygmund `L(1 + log⁺ L)` Weak-Type Estimate

This module develops the one-dimensional uncentered Hardy–Littlewood maximal operator, strong planar
rectangle maximal operators, directional slicewise maximal operators, and the iterated weak-type
`L(1 + log⁺ L)` distribution inequality on `ℝ × ℝ`:

1. **One-dimensional uncentered maximal function**: `PaperLib.MeasureTheory.uncenteredMaximal1D`
   over half-open intervals `Set.Ico a b` containing `x`, equivalent open-interval (`Set.Ioo a b`)
   and rational-endpoint suprema, lower semicontinuity, Borel measurability, and the weak-type
   `(1, 1)` estimate `PaperLib.MeasureTheory.volume_uncenteredMaximal1D_gt_le` with constant `2`.
2. **Strong planar rectangle maximal operators**: `PaperLib.MeasureTheory.strongRectMaximalWithin`
   at diameter scale `η : ℝ≥0∞` and `PaperLib.MeasureTheory.strongRectMaximal`, scale monotonicity,
   scalar homogeneity, lower semicontinuity, Borel measurability, and oscillation domination
   `PaperLib.MeasureTheory.rectOscillation_le_strongRectMaximal_add`.
3. **Directional slicewise maximal operators**: `PaperLib.MeasureTheory.sliceMaximalFst` and
   `PaperLib.MeasureTheory.sliceMaximalSnd` on `ℝ × ℝ → ℝ≥0∞`, joint Borel measurability via
   rational open-interval suprema and Tonelli's theorem, and pointwise domination
   `PaperLib.MeasureTheory.strongRectMaximal_le_sliceMaximalSnd_sliceMaximalFst`.
4. **Zygmund `L(1 + log⁺ L)` weak-type distribution inequality**:
   `PaperLib.MeasureTheory.volume_strongRectMaximal_gt_le`,
   `PaperLib.MeasureTheory.volume_strongRectMaximalWithin_gt_le`, and
   `PaperLib.MeasureTheory.volume_strongRectMaximal_gt_le_of_memPlanarLLogL` with explicit
   constant `40`.

## Main declarations

* `PaperLib.MeasureTheory.uncenteredMaximal1D`,
  `PaperLib.MeasureTheory.uncenteredMaximal1D_eq_iSup_Ioo`,
  `PaperLib.MeasureTheory.uncenteredMaximal1D_eq_iSup_rat`,
  `PaperLib.MeasureTheory.lowerSemicontinuous_uncenteredMaximal1D`,
  `PaperLib.MeasureTheory.measurable_uncenteredMaximal1D`,
  `PaperLib.MeasureTheory.volume_uncenteredMaximal1D_gt_le`.
* `PaperLib.MeasureTheory.strongRectMaximalWithin`, `PaperLib.MeasureTheory.strongRectMaximal`,
  `PaperLib.MeasureTheory.strongRectMaximalWithin_mono`,
  `PaperLib.MeasureTheory.strongRectMaximalWithin_le_strongRectMaximal`,
  `PaperLib.MeasureTheory.strongRectMaximal_const_mul`,
  `PaperLib.MeasureTheory.lowerSemicontinuous_strongRectMaximalWithin`,
  `PaperLib.MeasureTheory.lowerSemicontinuous_strongRectMaximal`,
  `PaperLib.MeasureTheory.measurable_strongRectMaximal`,
  `PaperLib.MeasureTheory.rectOscillation_le_strongRectMaximal_add`.
* `PaperLib.MeasureTheory.sliceMaximalFst`, `PaperLib.MeasureTheory.sliceMaximalSnd`,
  `PaperLib.MeasureTheory.measurable_sliceMaximalFst`,
  `PaperLib.MeasureTheory.measurable_sliceMaximalSnd`,
  `PaperLib.MeasureTheory.measurable_sliceMaximalSnd_sliceMaximalFst`,
  `PaperLib.MeasureTheory.strongRectMaximal_le_sliceMaximalSnd_sliceMaximalFst`.
* `PaperLib.MeasureTheory.volume_strongRectMaximal_gt_le`,
  `PaperLib.MeasureTheory.volume_strongRectMaximalWithin_gt_le`,
  `PaperLib.MeasureTheory.volume_strongRectMaximal_gt_le_of_memPlanarLLogL`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Section 1: One-Dimensional Uncentered Hardy–Littlewood Maximal Function -/

section UncenteredMaximal1D

private lemma le_of_forall_inv_ofReal_mul_le {u : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hu_pos : ∀ k, 0 < u k) (hutend : Filter.Tendsto u Filter.atTop (𝓝 L))
    {I S : ℝ≥0∞} (hstep : ∀ k, (ENNReal.ofReal (u k))⁻¹ * I ≤ S) :
    (ENNReal.ofReal L)⁻¹ * I ≤ S := by
  by_cases hItop : I = ⊤
  · have h0 := hstep 0
    rw [hItop, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top), top_le_iff] at h0
    exact h0 ▸ le_top
  · have htend_inv : Filter.Tendsto (fun k ↦ (ENNReal.ofReal (u k))⁻¹)
        Filter.atTop (𝓝 (ENNReal.ofReal L)⁻¹) := by
      have hcongr : (fun k ↦ (ENNReal.ofReal (u k))⁻¹) = fun k ↦ ENNReal.ofReal (u k)⁻¹ :=
        funext fun k ↦ (ENNReal.ofReal_inv_of_pos (hu_pos k)).symm
      rw [hcongr, ← ENNReal.ofReal_inv_of_pos hL]
      exact ENNReal.tendsto_ofReal (hutend.inv₀ hL.ne')
    exact le_of_tendsto' (ENNReal.Tendsto.mul_const htend_inv (Or.inr hItop)) hstep

private noncomputable def ennrealMaximal1D (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a ≤ x) (_ : x < b),
    (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ u in Set.Ico a b, g u

private lemma ennrealMaximal1D_eq_iSup_Ioo (g : ℝ → ℝ≥0∞) (x : ℝ) :
    ennrealMaximal1D g x =
      ⨆ (a : ℝ) (b : ℝ) (_ : a < x) (_ : x < b),
        (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ u in Set.Ioo a b, g u := by
  refine le_antisymm (iSup₂_le fun a b ↦ iSup₂_le fun ha hb ↦ ?_)
    (iSup₂_le fun a b ↦ iSup₂_le fun ha hb ↦ ?_)
  · have hab : a < b := ha.trans_lt hb
    have hlim := (tendsto_const_nhds (x := b - a)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hlim
    refine le_of_forall_inv_ofReal_mul_le (u := fun k ↦ b - (a - 1 / ((k : ℝ) + 1)))
      (sub_pos.2 hab) (fun k ↦ by
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith [sub_pos.2 hab])
      (hlim.congr fun k ↦ by ring) (fun k ↦ ?_)
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have ha' : a - 1 / ((k : ℝ) + 1) < x := (sub_lt_self a hk).trans_le ha
    have hInt : ∫⁻ u in Set.Ico a b, g u ≤ ∫⁻ u in Set.Ioo (a - 1 / ((k : ℝ) + 1)) b, g u :=
      lintegral_mono_set fun u hu ↦ ⟨(sub_lt_self a hk).trans_le hu.1, hu.2⟩
    exact (mul_le_mul_right hInt _).trans
      (le_iSup₂_of_le (a - 1 / ((k : ℝ) + 1)) b (le_iSup₂_of_le ha' hb le_rfl))
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Ico]
    exact le_iSup₂_of_le a b (le_iSup₂_of_le ha.le hb le_rfl)

private lemma ennrealMaximal1D_eq_iSup_rat (g : ℝ → ℝ≥0∞) (x : ℝ) :
    ennrealMaximal1D g x =
      ⨆ (p : ℚ) (q : ℚ) (_ : (p : ℝ) < x) (_ : x < (q : ℝ)),
        (ENNReal.ofReal ((q : ℝ) - (p : ℝ)))⁻¹ * ∫⁻ u in Set.Ioo (p : ℝ) (q : ℝ), g u := by
  rw [ennrealMaximal1D_eq_iSup_Ioo]
  refine le_antisymm (iSup₂_le fun a b ↦ iSup₂_le fun ha hb ↦ ?_)
    (iSup₂_le fun p q ↦ iSup₂_le fun hp hq ↦
      le_iSup₂_of_le (p : ℝ) (q : ℝ) (le_iSup₂_of_le hp hq le_rfl))
  let J := {pq : ℚ × ℚ // a < (pq.1 : ℝ) ∧ (pq.1 : ℝ) < x ∧ x < (pq.2 : ℝ) ∧ (pq.2 : ℝ) < b}
  have hdir : Directed (· ⊆ ·) (fun pq : J ↦ Set.Ioo (pq.1.1 : ℝ) (pq.1.2 : ℝ)) := by
    rintro ⟨⟨p₁, q₁⟩, ha₁, hx₁, hq₁, hb₁⟩ ⟨⟨p₂, q₂⟩, ha₂, hx₂, hq₂, hb₂⟩
    refine ⟨⟨(min p₁ p₂, max q₁ q₂), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [Rat.cast_min]; exact lt_min ha₁ ha₂
    · rw [Rat.cast_min]; exact min_lt_iff.2 (.inl hx₁)
    · rw [Rat.cast_max]; exact lt_max_iff.2 (.inl hq₁)
    · rw [Rat.cast_max]; exact max_lt hb₁ hb₂
    · intro u hu; simp only [Rat.cast_min, Rat.cast_max, Set.mem_Ioo] at hu ⊢
      exact ⟨(min_le_left _ _).trans_lt hu.1, hu.2.trans_le (le_max_left _ _)⟩
    · intro u hu; simp only [Rat.cast_min, Rat.cast_max, Set.mem_Ioo] at hu ⊢
      exact ⟨(min_le_right _ _).trans_lt hu.1, hu.2.trans_le (le_max_right _ _)⟩
  have hunion : (⋃ pq : J, Set.Ioo (pq.1.1 : ℝ) (pq.1.2 : ℝ)) = Set.Ioo a b := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_Ioo]
    refine ⟨fun ⟨j, hpu, huq⟩ ↦ ⟨j.2.1.trans hpu, huq.trans j.2.2.2.2⟩, fun ⟨hau, hub⟩ ↦ ?_⟩
    obtain ⟨p, hap, hpux⟩ := exists_rat_btwn (lt_min hau ha)
    obtain ⟨q, huxq, hqb⟩ := exists_rat_btwn (max_lt hub hb)
    exact ⟨⟨(p, q), hap, hpux.trans_le (min_le_right _ _),
      (le_max_right _ _).trans_lt huxq, hqb⟩,
      hpux.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt huxq⟩
  rw [← hunion, setLIntegral_iUnion_of_directed g hdir, ENNReal.mul_iSup]
  refine iSup_le fun j ↦ ?_
  rcases j with ⟨⟨p, q⟩, hap, hpx, hxq, hqb⟩
  dsimp only at hap hpx hxq hqb ⊢
  have hinv_le : (ENNReal.ofReal (b - a))⁻¹ ≤ (ENNReal.ofReal ((q : ℝ) - (p : ℝ)))⁻¹ :=
    ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (by linarith))
  exact (mul_le_mul_of_nonneg_right hinv_le _root_.zero_le).trans
    (le_iSup₂_of_le p q (le_iSup₂_of_le hpx hxq le_rfl))

private lemma lowerSemicontinuous_ennrealMaximal1D (g : ℝ → ℝ≥0∞) :
    LowerSemicontinuous (ennrealMaximal1D g) := by
  have heq : ennrealMaximal1D g = fun x ↦ ⨆ (a : ℝ) (b : ℝ),
      (Set.Ioo a b).indicator
        (fun _ ↦ (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ u in Set.Ioo a b, g u) x := by
    ext x
    rw [ennrealMaximal1D_eq_iSup_Ioo]
    refine iSup_congr fun a ↦ iSup_congr fun b ↦ ?_
    by_cases hx : x ∈ Set.Ioo a b
    · rcases hx with ⟨ha, hb⟩; simp [ha, hb]
    · simp only [Set.mem_Ioo, not_and_or] at hx
      rcases hx with h | h <;> simp [h]
  rw [heq]
  exact lowerSemicontinuous_iSup fun a ↦ lowerSemicontinuous_iSup fun b ↦
    isOpen_Ioo.lowerSemicontinuous_indicator _root_.zero_le

private lemma volume_ennrealMaximal1D_gt_le (g : ℝ → ℝ≥0∞) {α : ℝ} (hα : 0 < α) :
    volume {x : ℝ | ENNReal.ofReal α < ennrealMaximal1D g x} ≤
      ENNReal.ofReal (2 / α) * ∫⁻ u, g u := by
  let U : Set ℝ := {x : ℝ | ENNReal.ofReal α < ennrealMaximal1D g x}
  have hU_open : IsOpen U :=
    (lowerSemicontinuous_ennrealMaximal1D g).isOpen_preimage (ENNReal.ofReal α)
  rw [hU_open.measurableSet.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKU ↦ iSup_le fun hKc ↦ ?_
  classical
  let J := {ab : ℝ × ℝ // volume (Set.Ioo ab.1 ab.2) ≤
    ENNReal.ofReal α⁻¹ * ∫⁻ u in Set.Ioo ab.1 ab.2, g u}
  have hcov : ∀ x ∈ U, ∃ j : J, x ∈ Set.Ioo j.1.1 j.1.2 := fun x hx ↦ by
    change ENNReal.ofReal α < ennrealMaximal1D g x at hx
    rw [ennrealMaximal1D_eq_iSup_Ioo] at hx; simp only [lt_iSup_iff] at hx
    rcases hx with ⟨a, b, ha, hb, hlt⟩
    have hL0 : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 (ha.trans hb))).ne'
    have hA0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
    have hmul1 : ENNReal.ofReal (b - a) * ENNReal.ofReal α ≤ ∫⁻ u in Set.Ioo a b, g u := by
      refine (mul_le_mul_right hlt.le _).trans_eq ?_
      rw [← mul_assoc, ENNReal.mul_inv_cancel hL0 ENNReal.ofReal_ne_top, one_mul]
    refine ⟨⟨(a, b), ?_⟩, ha, hb⟩
    rw [Real.volume_Ioo, ENNReal.ofReal_inv_of_pos hα]
    refine (mul_le_mul_right hmul1 (ENNReal.ofReal α)⁻¹).trans_eq' ?_
    rw [← mul_left_comm, ENNReal.inv_mul_cancel hA0 ENNReal.ofReal_ne_top, mul_one]
  obtain ⟨F, hKF⟩ := hKc.elim_finite_subcover (fun j : J ↦ Set.Ioo j.1.1 j.1.2)
    (fun _ ↦ isOpen_Ioo) fun x hxK ↦ Set.mem_iUnion.2 (hcov x (hKU hxK))
  obtain ⟨G, -, hG_union, hG_mult⟩ := exists_subset_biUnion_eq_and_card_le_two_Ioo F
    (fun j : J ↦ j.1.1) (fun j : J ↦ j.1.2)
  calc
    volume K ≤ ∑ j ∈ G, volume (Set.Ioo j.1.1 j.1.2) :=
      (measure_mono (hG_union ▸ hKF)).trans (measure_biUnion_finset_le G _)
    _ ≤ ENNReal.ofReal α⁻¹ * ∑ j ∈ G, ∫⁻ u in Set.Ioo j.1.1 j.1.2, g u :=
      (Finset.sum_le_sum fun j _ ↦ j.2).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal α⁻¹ * ((2 : ℕ) * ∫⁻ u, g u) := by
      gcongr
      simpa [Set.univ_inter, withDensity_apply _ measurableSet_Ioo,
        withDensity_apply _ MeasurableSet.univ] using
        sum_measure_inter_le_mul ((volume : Measure ℝ).withDensity g) G
          (fun j : J ↦ Set.Ioo j.1.1 j.1.2) (fun _ _ ↦ measurableSet_Ioo) Set.univ hG_mult
    _ = ENNReal.ofReal (2 / α) * ∫⁻ u, g u := by
      rw [Nat.cast_ofNat, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hα.le), inv_mul_eq_div]

private lemma ennrealMaximal1D_le_const {g : ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hg : ∀ u, g u ≤ C) (x : ℝ) :
    ennrealMaximal1D g x ≤ C := by
  refine iSup₂_le fun a b ↦ iSup₂_le fun ha hb ↦ ?_
  have hL0 : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 (ha.trans_lt hb))).ne'
  calc
    (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ u in Set.Ico a b, g u
        ≤ (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ _u in Set.Ico a b, C :=
      mul_le_mul_right (lintegral_mono hg) _
    _ = C * ((ENNReal.ofReal (b - a))⁻¹ * ENNReal.ofReal (b - a)) := by
      rw [setLIntegral_const, Real.volume_Ico]; ac_rfl
    _ = C := by rw [ENNReal.inv_mul_cancel hL0 ENNReal.ofReal_ne_top, mul_one]

private lemma ennrealMaximal1D_add_le {g₁ g₂ : ℝ → ℝ≥0∞} (hg₁ : Measurable g₁) (x : ℝ) :
    ennrealMaximal1D (fun u ↦ g₁ u + g₂ u) x ≤
      ennrealMaximal1D g₁ x + ennrealMaximal1D g₂ x := by
  refine iSup₂_le fun a b ↦ iSup₂_le fun ha hb ↦ ?_
  rw [lintegral_add_left hg₁, mul_add]
  exact add_le_add (le_iSup₂_of_le a b (le_iSup₂_of_le ha hb le_rfl))
    (le_iSup₂_of_le a b (le_iSup₂_of_le ha hb le_rfl))

private lemma lt_ennrealMaximal1D_indicator_of_two_mul_lt {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {β : ℝ≥0∞} (hβ : β ≠ ⊤) {x : ℝ} (hx : β + β < ennrealMaximal1D g x) :
    β < ennrealMaximal1D ({u : ℝ | β < g u}.indicator g) x := by
  let g_le : ℝ → ℝ≥0∞ := {u : ℝ | g u ≤ β}.indicator g
  let g_gt : ℝ → ℝ≥0∞ := {u : ℝ | β < g u}.indicator g
  have hdecomp : g = fun u ↦ g_le u + g_gt u := by
    ext u
    by_cases hle : g u ≤ β
    · simp [g_le, g_gt, hle, not_lt_of_ge hle]
    · simp [g_le, g_gt, hle, lt_of_not_ge hle]
  have hmeas_le : Measurable g_le := hg.indicator (measurableSet_le hg measurable_const)
  have hbound_le : ennrealMaximal1D g_le x ≤ β :=
    ennrealMaximal1D_le_const (fun u ↦ by by_cases hle : g u ≤ β <;> simp [g_le, hle]) x
  have hle_sum : ennrealMaximal1D g x ≤ β + ennrealMaximal1D g_gt x := by
    conv_lhs => rw [hdecomp]
    exact (ennrealMaximal1D_add_le hmeas_le x).trans (add_le_add hbound_le le_rfl)
  exact (ENNReal.add_lt_add_iff_left hβ).1 (hx.trans_le hle_sum)

/-- The one-dimensional uncentered Hardy–Littlewood maximal function `M₁ φ(x)`, defined as the
supremum of `(b - a)⁻¹ * ∫⁻ u in [a, b), |φ u|` over all half-open intervals `[a, b)` containing
`x`. -/
noncomputable def uncenteredMaximal1D (φ : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a ≤ x) (_ : x < b),
    (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ u in Set.Ico a b, ENNReal.ofReal |φ u|

/-- Definitional unfolding of `PaperLib.MeasureTheory.uncenteredMaximal1D`. -/
theorem uncenteredMaximal1D_def (φ : ℝ → ℝ) :
    uncenteredMaximal1D φ = fun x ↦ ⨆ (a : ℝ) (b : ℝ) (_ : a ≤ x) (_ : x < b),
      (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ u in Set.Ico a b, ENNReal.ofReal |φ u| := (rfl)

@[simp, grind =]
theorem uncenteredMaximal1D_apply (φ : ℝ → ℝ) (x : ℝ) :
    uncenteredMaximal1D φ x = ⨆ (a : ℝ) (b : ℝ) (_ : a ≤ x) (_ : x < b),
      (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ u in Set.Ico a b, ENNReal.ofReal |φ u| := (rfl)

/-- `uncenteredMaximal1D φ x` coincides with the supremum of open-interval averages over all open
intervals `(a, b)` containing `x`. -/
theorem uncenteredMaximal1D_eq_iSup_Ioo (φ : ℝ → ℝ) (x : ℝ) :
    uncenteredMaximal1D φ x =
      ⨆ (a : ℝ) (b : ℝ) (_ : a < x) (_ : x < b),
        (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ u in Set.Ioo a b, ENNReal.ofReal |φ u| :=
  ennrealMaximal1D_eq_iSup_Ioo (fun u ↦ ENNReal.ofReal |φ u|) x

/-- `uncenteredMaximal1D φ x` coincides with the countable supremum of open-interval averages over
all rational endpoints `p, q : ℚ` with `(p : ℝ) < x < (q : ℝ)`. -/
theorem uncenteredMaximal1D_eq_iSup_rat (φ : ℝ → ℝ) (x : ℝ) :
    uncenteredMaximal1D φ x =
      ⨆ (p : ℚ) (q : ℚ) (_ : (p : ℝ) < x) (_ : x < (q : ℝ)),
        (ENNReal.ofReal ((q : ℝ) - (p : ℝ)))⁻¹ *
          ∫⁻ u in Set.Ioo (p : ℝ) (q : ℝ), ENNReal.ofReal |φ u| :=
  ennrealMaximal1D_eq_iSup_rat (fun u ↦ ENNReal.ofReal |φ u|) x

/-- For every `φ : ℝ → ℝ`, `uncenteredMaximal1D φ` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_uncenteredMaximal1D (φ : ℝ → ℝ) :
    LowerSemicontinuous (uncenteredMaximal1D φ) :=
  lowerSemicontinuous_ennrealMaximal1D (fun u ↦ ENNReal.ofReal |φ u|)

/-- For every `φ : ℝ → ℝ`, `uncenteredMaximal1D φ` is Borel measurable on `ℝ`. -/
theorem measurable_uncenteredMaximal1D (φ : ℝ → ℝ) : Measurable (uncenteredMaximal1D φ) :=
  (lowerSemicontinuous_uncenteredMaximal1D φ).measurable

/-- Weak-type `(1, 1)` inequality for the one-dimensional uncentered Hardy–Littlewood maximal
operator with constant `2`. -/
theorem volume_uncenteredMaximal1D_gt_le (φ : ℝ → ℝ) {α : ℝ} (hα : 0 < α) :
    volume {x : ℝ | ENNReal.ofReal α < uncenteredMaximal1D φ x} ≤
      ENNReal.ofReal (2 / α) * ∫⁻ u, ENNReal.ofReal |φ u| :=
  volume_ennrealMaximal1D_gt_le (fun u ↦ ENNReal.ofReal |φ u|) hα

end UncenteredMaximal1D

/-! ### Section 2: Strong Planar Rectangle Maximal Operators -/

section StrongRectMaximal

/-- The scale-restricted strong planar rectangle maximal operator `M_{ℛ, η} f(z)`, taking the
supremum of `(volume R)⁻¹ * ∫⁻ w in R, |f w|` over all nondegenerate axis-parallel rectangles
`R ∈ allAxisRects` containing `z` with `ENNReal.ofReal (Metric.diam R) < η`. -/
noncomputable def strongRectMaximalWithin
    (η : ℝ≥0∞) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ R ∈ {R ∈ allAxisRects | z ∈ R ∧ ENNReal.ofReal (Metric.diam R) < η},
    (volume R)⁻¹ * ∫⁻ w in R, ENNReal.ofReal |f w|

/-- Definitional unfolding of `PaperLib.MeasureTheory.strongRectMaximalWithin`. -/
theorem strongRectMaximalWithin_def (η : ℝ≥0∞) (f : ℝ × ℝ → ℝ) :
    strongRectMaximalWithin η f =
      fun z ↦ ⨆ R ∈ {R ∈ allAxisRects | z ∈ R ∧ ENNReal.ofReal (Metric.diam R) < η},
        (volume R)⁻¹ * ∫⁻ w in R, ENNReal.ofReal |f w| := (rfl)

@[simp, grind =]
theorem strongRectMaximalWithin_apply (η : ℝ≥0∞) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    strongRectMaximalWithin η f z =
      ⨆ R ∈ {R ∈ allAxisRects | z ∈ R ∧ ENNReal.ofReal (Metric.diam R) < η},
        (volume R)⁻¹ * ∫⁻ w in R, ENNReal.ofReal |f w| := (rfl)

/-- The global strong planar rectangle maximal operator `M_ℛ f(z) := strongRectMaximalWithin ⊤ f z`
over all nondegenerate axis-parallel rectangles containing `z`. -/
noncomputable def strongRectMaximal (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  strongRectMaximalWithin ⊤ f z

/-- Definitional unfolding of `PaperLib.MeasureTheory.strongRectMaximal`. -/
theorem strongRectMaximal_def (f : ℝ × ℝ → ℝ) :
    strongRectMaximal f = fun z ↦ strongRectMaximalWithin ⊤ f z := (rfl)

@[simp, grind =]
theorem strongRectMaximal_apply (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    strongRectMaximal f z = strongRectMaximalWithin ⊤ f z := (rfl)

/-- Explicit supremum characterization of `strongRectMaximal f z` over all rectangles in
`allAxisRects` containing `z`. -/
theorem strongRectMaximal_eq_iSup (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    strongRectMaximal f z =
      ⨆ R ∈ {R ∈ allAxisRects | z ∈ R}, (volume R)⁻¹ * ∫⁻ w in R, ENNReal.ofReal |f w| := by
  rw [strongRectMaximal_apply, strongRectMaximalWithin_apply]
  have hset : {R ∈ allAxisRects | z ∈ R ∧ ENNReal.ofReal (Metric.diam R) < ⊤} =
      {R ∈ allAxisRects | z ∈ R} := by ext R; simp [ENNReal.ofReal_lt_top]
  rw [hset]

/-- Monotonicity of `strongRectMaximalWithin η f z` in the diameter scale `η`. -/
theorem strongRectMaximalWithin_mono {η₁ η₂ : ℝ≥0∞} (hη : η₁ ≤ η₂)
    (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    strongRectMaximalWithin η₁ f z ≤ strongRectMaximalWithin η₂ f z := by
  rw [strongRectMaximalWithin_apply, strongRectMaximalWithin_apply]
  exact biSup_mono fun R hR ↦ ⟨hR.1, hR.2.1, hR.2.2.trans_le hη⟩

/-- Pointwise bound `strongRectMaximalWithin η f z ≤ strongRectMaximal f z` for every scale `η`. -/
theorem strongRectMaximalWithin_le_strongRectMaximal (η : ℝ≥0∞)
    (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    strongRectMaximalWithin η f z ≤ strongRectMaximal f z :=
  strongRectMaximalWithin_mono le_top f z

/-- Scalar homogeneity of `strongRectMaximalWithin`. -/
theorem strongRectMaximalWithin_const_mul (η : ℝ≥0∞) (c : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    strongRectMaximalWithin η (fun w ↦ c * f w) z =
      ENNReal.ofReal |c| * strongRectMaximalWithin η f z := by
  rw [strongRectMaximalWithin_apply, strongRectMaximalWithin_apply, ENNReal.mul_iSup]
  refine iSup_congr fun R ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  have hpt : (fun w ↦ ENNReal.ofReal |c * f w|) =
      fun w ↦ ENNReal.ofReal |c| * ENNReal.ofReal |f w| :=
    funext fun w ↦ by rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
  rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ac_rfl

/-- Scalar homogeneity of `strongRectMaximal`. -/
theorem strongRectMaximal_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    strongRectMaximal (fun w ↦ c * f w) z = ENNReal.ofReal |c| * strongRectMaximal f z :=
  strongRectMaximalWithin_const_mul ⊤ c f z

private lemma strongRectMaximalWithin_eq_iSup_Ioo (η : ℝ≥0∞) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    strongRectMaximalWithin η f z =
      ⨆ (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ)
        (_ : z ∈ Set.Ioo a b ×ˢ Set.Ioo c d)
        (_ : ENNReal.ofReal (max (b - a) (d - c)) < η),
        (ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c))⁻¹ *
          ∫⁻ w in Set.Ioo a b ×ˢ Set.Ioo c d, ENNReal.ofReal |f w| := by
  rw [strongRectMaximalWithin_apply]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun R ⟨hR_all, hzR, hdiam⟩ ↦ ?_
    rcases mem_allAxisRects_iff.1 hR_all with ⟨a, b, c, d, hab, hcd, rfl⟩
    rw [diam_axisRect hab hcd] at hdiam
    rw [mem_axisRect_iff] at hzR
    let M : ℝ := max (b - a) (d - c)
    have hM_pos : 0 < M := (sub_pos.2 hab).trans_le (le_max_left _ _)
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ > (0 : ℝ), ENNReal.ofReal (M + δ) < η := by
      by_cases hηtop : η = ⊤
      · exact ⟨1, zero_lt_one, hηtop ▸ ENNReal.ofReal_lt_top⟩
      · have hM_lt : M < η.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hM_pos.le hηtop).1 hdiam
        exact ⟨(η.toReal - M) / 2, by linarith,
          (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hηtop).2 (by linarith)⟩
    have htend_ε : Filter.Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := δ)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      rw [mul_zero] at h1
      exact h1.congr fun k ↦ by dsimp only [Function.comp_apply]; push_cast; ring
    have htend_prod : Filter.Tendsto
        (fun k : ℕ ↦ (b - (a - δ / ((k : ℝ) + 2))) * (d - (c - δ / ((k : ℝ) + 2))))
        Filter.atTop (𝓝 ((b - a) * (d - c))) := by
      have hba : Filter.Tendsto (fun k : ℕ ↦ b - (a - δ / ((k : ℝ) + 2)))
          Filter.atTop (𝓝 (b - a)) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.sub htend_ε)
      have hdc : Filter.Tendsto (fun k : ℕ ↦ d - (c - δ / ((k : ℝ) + 2)))
          Filter.atTop (𝓝 (d - c)) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.sub htend_ε)
      exact hba.mul hdc
    rw [volume_axisRect, ← ENNReal.ofReal_mul (sub_pos.2 hab).le]
    refine le_of_forall_inv_ofReal_mul_le
      (u := fun k ↦ (b - (a - δ / ((k : ℝ) + 2))) * (d - (c - δ / ((k : ℝ) + 2))))
      (mul_pos (sub_pos.2 hab) (sub_pos.2 hcd)) (fun k ↦ by
        have : (0 : ℝ) < δ / ((k : ℝ) + 2) := by positivity
        exact mul_pos (by linarith [sub_pos.2 hab]) (by linarith [sub_pos.2 hcd]))
      htend_prod (fun k ↦ ?_)
    let ε : ℝ := δ / ((k : ℝ) + 2)
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < δ := div_lt_self hδ_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hz_open : z ∈ Set.Ioo (a - ε) b ×ˢ Set.Ioo (c - ε) d :=
      ⟨⟨(sub_lt_self a hε_pos).trans_le hzR.1.1, hzR.1.2⟩,
        (sub_lt_self c hε_pos).trans_le hzR.2.1, hzR.2.2⟩
    have hmax_lt : ENNReal.ofReal (max (b - (a - ε)) (d - (c - ε))) < η :=
      (ENNReal.ofReal_le_ofReal (max_le (by linarith [le_max_left (b - a) (d - c)])
        (by linarith [le_max_right (b - a) (d - c)]))).trans_lt hδ_lt
    have hsub : axisRect a b c d ⊆ Set.Ioo (a - ε) b ×ˢ Set.Ioo (c - ε) d := by
      rw [axisRect_def]
      exact prod_mono (fun x hx ↦ ⟨(sub_lt_self a hε_pos).trans_le hx.1, hx.2⟩)
        (fun y hy ↦ ⟨(sub_lt_self c hε_pos).trans_le hy.1, hy.2⟩)
    rw [ENNReal.ofReal_mul (by linarith [sub_pos.2 hab] : 0 ≤ b - (a - ε))]
    exact (mul_le_mul_right (lintegral_mono_set hsub) _).trans
      (le_iSup₂_of_le (a - ε) b (le_iSup₂_of_le (c - ε) d
        (le_iSup₂_of_le hz_open hmax_lt le_rfl)))
  · refine iSup₂_le fun a b ↦ iSup₂_le fun c d ↦ iSup₂_le fun hz hdiam ↦ ?_
    have hab : a < b := hz.1.1.trans hz.1.2
    have hcd : c < d := hz.2.1.trans hz.2.2
    have hInt : ∫⁻ w in Set.Ioo a b ×ˢ Set.Ioo c d, ENNReal.ofReal |f w| =
        ∫⁻ w in axisRect a b c d, ENNReal.ofReal |f w| := by
      rw [axisRect_def, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
        Measure.restrict_congr_set Ioo_ae_eq_Ico, Measure.restrict_congr_set Ioo_ae_eq_Ico]
    rw [← volume_axisRect, hInt]
    exact le_biSup (fun R ↦ (volume R)⁻¹ * ∫⁻ w in R, ENNReal.ofReal |f w|)
      ⟨axisRect_mem_allAxisRects hab hcd,
        mem_axisRect_iff.2 ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2.1.le, hz.2.2⟩,
        by rwa [diam_axisRect hab hcd]⟩

/-- For every diameter scale `η : ℝ≥0∞` and function `f : ℝ × ℝ → ℝ`,
`strongRectMaximalWithin η f` is lower semicontinuous on `ℝ × ℝ`. -/
theorem lowerSemicontinuous_strongRectMaximalWithin (η : ℝ≥0∞) (f : ℝ × ℝ → ℝ) :
    LowerSemicontinuous (strongRectMaximalWithin η f) := by
  have heq : strongRectMaximalWithin η f = fun z ↦
      ⨆ (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ),
        (Set.Ioo a b ×ˢ Set.Ioo c d).indicator
          (fun _ ↦ if ENNReal.ofReal (max (b - a) (d - c)) < η then
            (ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c))⁻¹ *
              ∫⁻ w in Set.Ioo a b ×ˢ Set.Ioo c d, ENNReal.ofReal |f w|
          else 0) z := by
    ext z
    rw [strongRectMaximalWithin_eq_iSup_Ioo]
    refine iSup_congr fun a ↦ iSup_congr fun b ↦ iSup_congr fun c ↦ iSup_congr fun d ↦ ?_
    by_cases hz : z ∈ Set.Ioo a b ×ˢ Set.Ioo c d
    · rw [Set.indicator_of_mem hz, iSup_pos hz]
      by_cases hη : ENNReal.ofReal (max (b - a) (d - c)) < η
      · rw [iSup_pos hη]; simp only [hη, ↓reduceIte]
      · rw [iSup_neg hη, bot_eq_zero]; simp only [hη, ↓reduceIte]
    · rw [Set.indicator_of_notMem hz, iSup_neg hz, bot_eq_zero]
  rw [heq]
  exact lowerSemicontinuous_iSup fun a ↦ lowerSemicontinuous_iSup fun b ↦
    lowerSemicontinuous_iSup fun c ↦ lowerSemicontinuous_iSup fun d ↦
      (isOpen_Ioo.prod isOpen_Ioo).lowerSemicontinuous_indicator _root_.zero_le

/-- For every `f : ℝ × ℝ → ℝ`, `strongRectMaximal f` is lower semicontinuous on `ℝ × ℝ`. -/
theorem lowerSemicontinuous_strongRectMaximal (f : ℝ × ℝ → ℝ) :
    LowerSemicontinuous (strongRectMaximal f) :=
  lowerSemicontinuous_strongRectMaximalWithin ⊤ f

/-- For every diameter scale `η : ℝ≥0∞` and function `f : ℝ × ℝ → ℝ`,
`strongRectMaximalWithin η f` is Borel measurable on `ℝ × ℝ`. -/
theorem measurable_strongRectMaximalWithin (η : ℝ≥0∞) (f : ℝ × ℝ → ℝ) :
    Measurable (strongRectMaximalWithin η f) :=
  (lowerSemicontinuous_strongRectMaximalWithin η f).measurable

/-- For every `f : ℝ × ℝ → ℝ`, `strongRectMaximal f` is Borel measurable on `ℝ × ℝ`. -/
theorem measurable_strongRectMaximal (f : ℝ × ℝ → ℝ) : Measurable (strongRectMaximal f) :=
  (lowerSemicontinuous_strongRectMaximal f).measurable

/-- Pointwise bound of the planar rectangle oscillation `rectOscillation M f z` by
`strongRectMaximal f z + ENNReal.ofReal |f z|` for locally integrable `f` and any subfamily
`M ⊆ allAxisRects`. -/
theorem rectOscillation_le_strongRectMaximal_add {M : Set (Set (ℝ × ℝ))}
    (hM : M ⊆ allAxisRects) {f : ℝ × ℝ → ℝ} (hf : LocallyIntegrable f volume) (z : ℝ × ℝ) :
    rectOscillation M f z ≤ strongRectMaximal f z + ENNReal.ofReal |f z| := by
  rw [rectOscillation_apply]
  refine limsup_le_of_le ⟨0, fun _ _ ↦ _root_.zero_le⟩ ?_
  have hev : ∀ᶠ R in rectShrinkFilter M z, R ∈ allAxisRects ∧ z ∈ R :=
    eventually_rectShrinkFilter_iff.2 ⟨1, zero_lt_one, fun R hRM hzR _ ↦ ⟨hM hRM, hzR⟩⟩
  filter_upwards [hev] with R ⟨hR, hzR⟩
  have htri_enn : ENNReal.ofReal |rectAvg f R - f z| ≤
      ENNReal.ofReal |rectAvg f R| + ENNReal.ofReal |f z| :=
    (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans
      (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).le
  refine htri_enn.trans (add_le_add_left ?_ _)
  have hposR : 0 < volume.real R := volume_real_pos_of_mem_allAxisRects hR
  have hfinR : volume R < ⊤ := volume_lt_top_of_mem_allAxisRects hR
  have hintR : IntegrableOn f R volume :=
    LocallyIntegrable.integrableOn_of_mem_allAxisRects hf hR
  have havg_le : |rectAvg f R| ≤ (volume.real R)⁻¹ * ∫ w in R, |f w| := by
    rw [rectAvg_apply, abs_mul, abs_of_pos (inv_pos.2 hposR)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hposR.le)
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  have hvol_inv : ENNReal.ofReal (volume.real R)⁻¹ = (volume R)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hposR, measureReal_def, ENNReal.ofReal_toReal hfinR.ne]
  have hint_eq : ENNReal.ofReal (∫ w in R, |f w|) = ∫⁻ w in R, ENNReal.ofReal |f w| := by
    have hnorm : Integrable (fun w ↦ |f w|) (volume.restrict R) := by
      simpa [Real.norm_eq_abs] using hintR.norm
    exact ofReal_integral_eq_lintegral_ofReal hnorm (Eventually.of_forall fun w ↦ abs_nonneg _)
  calc
    ENNReal.ofReal |rectAvg f R|
        ≤ ENNReal.ofReal ((volume.real R)⁻¹ * ∫ w in R, |f w|) := ENNReal.ofReal_le_ofReal havg_le
    _ = (volume R)⁻¹ * ∫⁻ w in R, ENNReal.ofReal |f w| := by
      rw [ENNReal.ofReal_mul (inv_nonneg.2 hposR.le), hvol_inv, hint_eq]
    _ ≤ strongRectMaximal f z := by
      rw [strongRectMaximal_eq_iSup]
      exact le_biSup (fun Q ↦ (volume Q)⁻¹ * ∫⁻ w in Q, ENNReal.ofReal |f w|) ⟨hR, hzR⟩

end StrongRectMaximal

/-! ### Section 3: Directional Slicewise Maximal Operators and Iterated Domination -/

section SliceMaximal

/-- Horizontal directional slicewise uncentered maximal operator `M^{(1)} h(z)` on
`h : ℝ × ℝ → ℝ≥0∞`, taking the supremum over half-open intervals `Set.Ico a b` containing `z.1`. -/
noncomputable def sliceMaximalFst (h : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a ≤ z.1) (_ : z.1 < b),
    (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ u in Set.Ico a b, h (u, z.2)

/-- Definitional unfolding of `PaperLib.MeasureTheory.sliceMaximalFst`. -/
theorem sliceMaximalFst_def (h : ℝ × ℝ → ℝ≥0∞) :
    sliceMaximalFst h = fun z ↦ ⨆ (a : ℝ) (b : ℝ) (_ : a ≤ z.1) (_ : z.1 < b),
      (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ u in Set.Ico a b, h (u, z.2) := (rfl)

@[simp, grind =]
theorem sliceMaximalFst_apply (h : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) :
    sliceMaximalFst h z = ⨆ (a : ℝ) (b : ℝ) (_ : a ≤ z.1) (_ : z.1 < b),
      (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ u in Set.Ico a b, h (u, z.2) := (rfl)

/-- Vertical directional slicewise uncentered maximal operator `M^{(2)} h(z)` on
`h : ℝ × ℝ → ℝ≥0∞`, taking the supremum over half-open intervals `Set.Ico c d` containing `z.2`. -/
noncomputable def sliceMaximalSnd (h : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ (c : ℝ) (d : ℝ) (_ : c ≤ z.2) (_ : z.2 < d),
    (ENNReal.ofReal (d - c))⁻¹ * ∫⁻ v in Set.Ico c d, h (z.1, v)

/-- Definitional unfolding of `PaperLib.MeasureTheory.sliceMaximalSnd`. -/
theorem sliceMaximalSnd_def (h : ℝ × ℝ → ℝ≥0∞) :
    sliceMaximalSnd h = fun z ↦ ⨆ (c : ℝ) (d : ℝ) (_ : c ≤ z.2) (_ : z.2 < d),
      (ENNReal.ofReal (d - c))⁻¹ * ∫⁻ v in Set.Ico c d, h (z.1, v) := (rfl)

@[simp, grind =]
theorem sliceMaximalSnd_apply (h : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) :
    sliceMaximalSnd h z = ⨆ (c : ℝ) (d : ℝ) (_ : c ≤ z.2) (_ : z.2 < d),
      (ENNReal.ofReal (d - c))⁻¹ * ∫⁻ v in Set.Ico c d, h (z.1, v) := (rfl)

/-- Joint Borel measurability of `sliceMaximalFst h` for Borel measurable `h : ℝ × ℝ → ℝ≥0∞`. -/
theorem measurable_sliceMaximalFst {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (sliceMaximalFst h) := by
  have heq : sliceMaximalFst h = fun z ↦
      ⨆ (p : ℚ) (q : ℚ),
        (Set.Ioo (p : ℝ) (q : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 *
          ((ENNReal.ofReal ((q : ℝ) - (p : ℝ)))⁻¹ *
            ∫⁻ u in Set.Ioo (p : ℝ) (q : ℝ), h (u, z.2)) := by
    ext z
    change ennrealMaximal1D (fun u ↦ h (u, z.2)) z.1 = _
    rw [ennrealMaximal1D_eq_iSup_rat]
    refine iSup_congr fun p ↦ iSup_congr fun q ↦ ?_
    by_cases hz : z.1 ∈ Set.Ioo (p : ℝ) (q : ℝ)
    · rcases hz with ⟨hp, hq⟩; simp [hp, hq]
    · simp only [Set.mem_Ioo, not_and_or] at hz
      rcases hz with h | h <;> simp [h]
  rw [heq]
  refine Measurable.iSup fun p ↦ Measurable.iSup fun q ↦ ?_
  have h1 : Measurable fun z : ℝ × ℝ ↦
      (Set.Ioo (p : ℝ) (q : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 :=
    (measurable_const.indicator measurableSet_Ioo).comp measurable_fst
  have h2 : Measurable fun z : ℝ × ℝ ↦ ∫⁻ u in Set.Ioo (p : ℝ) (q : ℝ), h (u, z.2) :=
    (hh.lintegral_prod_left' (μ := volume.restrict (Set.Ioo (p : ℝ) (q : ℝ)))).comp measurable_snd
  exact h1.mul (measurable_const.mul h2)

/-- Joint Borel measurability of `sliceMaximalSnd h` for Borel measurable `h : ℝ × ℝ → ℝ≥0∞`. -/
theorem measurable_sliceMaximalSnd {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (sliceMaximalSnd h) := by
  have heq : sliceMaximalSnd h = fun z ↦ sliceMaximalFst (h ∘ Prod.swap) z.swap := (rfl)
  rw [heq]
  exact (measurable_sliceMaximalFst (hh.comp measurable_swap)).comp measurable_swap

/-- Joint Borel measurability of the iterated slice maximal operator
`sliceMaximalSnd (sliceMaximalFst h)` for Borel measurable `h : ℝ × ℝ → ℝ≥0∞`. -/
theorem measurable_sliceMaximalSnd_sliceMaximalFst {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (sliceMaximalSnd (sliceMaximalFst h)) :=
  measurable_sliceMaximalSnd (measurable_sliceMaximalFst hh)

/-- Pointwise domination of `strongRectMaximal f z` by the iterated slicewise maximal function
`sliceMaximalSnd (sliceMaximalFst h) z` for any Borel measurable representative `h` of
`w ↦ ENNReal.ofReal |f w|`. -/
theorem strongRectMaximal_le_sliceMaximalSnd_sliceMaximalFst
    {f : ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h)
    (hfh : h =ᵐ[volume] fun w ↦ ENNReal.ofReal |f w|) (z : ℝ × ℝ) :
    strongRectMaximal f z ≤ sliceMaximalSnd (sliceMaximalFst h) z := by
  rw [strongRectMaximal_eq_iSup]
  refine iSup₂_le fun R ⟨hR_all, hzR⟩ ↦ ?_
  rcases mem_allAxisRects_iff.1 hR_all with ⟨a, b, c, d, hab, hcd, rfl⟩
  rw [mem_axisRect_iff] at hzR
  have hba0 : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  have hvol_inv : (volume (axisRect a b c d))⁻¹ =
      (ENNReal.ofReal (d - c))⁻¹ * (ENNReal.ofReal (b - a))⁻¹ := by
    rw [volume_axisRect, ENNReal.mul_inv (Or.inl hba0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  have hcongr : ∫⁻ w in axisRect a b c d, ENNReal.ofReal |f w| =
      ∫⁻ v in Set.Ico c d, ∫⁻ u in Set.Ico a b, h (u, v) := by
    rw [axisRect_def, lintegral_congr_ae (ae_restrict_of_ae hfh.symm), Measure.volume_eq_prod]
    exact setLIntegral_prod_symm h hh.aemeasurable
  calc
    (volume (axisRect a b c d))⁻¹ * ∫⁻ w in axisRect a b c d, ENNReal.ofReal |f w|
        = (ENNReal.ofReal (d - c))⁻¹ *
            ∫⁻ v in Set.Ico c d, (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ u in Set.Ico a b, h (u, v) := by
      rw [hvol_inv, hcongr, mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hba0)]
    _ ≤ (ENNReal.ofReal (d - c))⁻¹ * ∫⁻ v in Set.Ico c d, sliceMaximalFst h (z.1, v) := by
      refine mul_le_mul_right (lintegral_mono fun v ↦ ?_) _; rw [sliceMaximalFst_apply]
      exact le_iSup₂_of_le a b (le_iSup₂_of_le hzR.1.1 hzR.1.2 le_rfl)
    _ ≤ sliceMaximalSnd (sliceMaximalFst h) z := by
      rw [sliceMaximalSnd_apply]; exact le_iSup₂_of_le c d (le_iSup₂_of_le hzR.2.1 hzR.2.2 le_rfl)

/-- Scale-restricted pointwise domination
`strongRectMaximalWithin η f z ≤ sliceMaximalSnd (sliceMaximalFst h) z`. -/
theorem strongRectMaximalWithin_le_sliceMaximalSnd_sliceMaximalFst
    (η : ℝ≥0∞) {f : ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h)
    (hfh : h =ᵐ[volume] fun w ↦ ENNReal.ofReal |f w|) (z : ℝ × ℝ) :
    strongRectMaximalWithin η f z ≤ sliceMaximalSnd (sliceMaximalFst h) z :=
  (strongRectMaximalWithin_le_strongRectMaximal η f z).trans
    (strongRectMaximal_le_sliceMaximalSnd_sliceMaximalFst hh hfh z)

end SliceMaximal

/-! ### Section 4: Zygmund `L(1 + log⁺ L)` Weak-Type Distribution Estimate -/

section ZygmundWeakType

private lemma ennreal_eq_lintegral_Ioi (z : ℝ≥0∞) :
    z = ∫⁻ s in Set.Ioi (0 : ℝ), ({s : ℝ | ENNReal.ofReal s < z}).indicator 1 s := by
  have hmeas : MeasurableSet {s : ℝ | ENNReal.ofReal s < z} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator_one hmeas, Measure.restrict_apply hmeas]
  by_cases hz : z = ⊤
  · subst hz
    have hset : {s : ℝ | ENNReal.ofReal s < ⊤} ∩ Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext s; simp [ENNReal.ofReal_lt_top]
    rw [hset, Real.volume_Ioi]
  · have hset : {s : ℝ | ENNReal.ofReal s < z} ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 z.toReal := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioo]
      exact ⟨fun ⟨hlt, hs0⟩ ↦ ⟨hs0, (ENNReal.ofReal_lt_iff_lt_toReal hs0.le hz).1 hlt⟩,
        fun ⟨hs0, hslt⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal hs0.le hz).2 hslt, hs0⟩⟩
    rw [hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hz]

private lemma lintegral_inv_Ioi_half_le_log (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ s in Set.Ioi (1 / 2 : ℝ),
      (if s / 2 < t then ENNReal.ofReal (4 / s) * ENNReal.ofReal t else 0) ≤
      ENNReal.ofReal (4 * t * Real.log (max 1 (4 * t))) := by
  rcases le_or_gt (2 * t) (1 / 2 : ℝ) with hsmall | hlarge
  · have hzero : ∀ s ∈ Set.Ioi (1 / 2 : ℝ),
        (if s / 2 < t then ENNReal.ofReal (4 / s) * ENNReal.ofReal t else 0) = 0 := by
      intro s hs; rw [Set.mem_Ioi] at hs
      have hnot : ¬ s / 2 < t := by linarith
      simp only [hnot, ↓reduceIte]
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]; exact _root_.zero_le
  · have heq_ind : ∀ s ∈ Set.Ioi (1 / 2 : ℝ),
        (if s / 2 < t then ENNReal.ofReal (4 / s) * ENNReal.ofReal t else 0) =
          (Set.Ioo (1 / 2 : ℝ) (2 * t)).indicator
            (fun s ↦ ENNReal.ofReal (4 * t) * ENNReal.ofReal s⁻¹) s := by
      intro s hs; rw [Set.mem_Ioi] at hs
      have hiff : s / 2 < t ↔ s < 2 * t := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      by_cases hst : s < 2 * t
      · have hs0 : 0 ≤ s := by linarith
        have hmul : ENNReal.ofReal (4 / s) * ENNReal.ofReal t =
            ENNReal.ofReal (4 * t) * ENNReal.ofReal s⁻¹ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        have hmem : s ∈ Set.Ioo (1 / 2 : ℝ) (2 * t) := ⟨hs, hst⟩
        have hcond : s / 2 < t := hiff.2 hst
        rw [Set.indicator_of_mem hmem]; simp only [hcond, ↓reduceIte, hmul]
      · have hnot_mem : s ∉ Set.Ioo (1 / 2 : ℝ) (2 * t) := fun h ↦ hst h.2
        have hnot_cond : ¬ s / 2 < t := mt hiff.1 hst
        rw [Set.indicator_of_notMem hnot_mem]; simp only [hnot_cond, ↓reduceIte]
    rw [setLIntegral_congr_fun measurableSet_Ioi heq_ind, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hcont : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Set.uIcc (1 / 2 : ℝ) (2 * t)) := by
      rw [Set.uIcc_of_le hlarge.le]
      exact (continuousOn_inv₀ (G₀ := ℝ)).mono fun s hs ↦ by
        rw [Set.mem_compl_singleton_iff]; linarith [hs.1]
    have hnn : ∀ᵐ s ∂volume.restrict (Set.Ioc (1 / 2 : ℝ) (2 * t)), (0 : ℝ) ≤ s⁻¹ :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ inv_nonneg.2 (by linarith [hs.1])
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hcont.intervalIntegrable.1 hnn,
      ← intervalIntegral.integral_of_le hlarge.le, integral_inv_of_pos (by norm_num) (by linarith),
      show (2 * t) / (1 / 2 : ℝ) = max 1 (4 * t) by rw [max_eq_right (by linarith)]; ring,
      ← ENNReal.ofReal_mul (by positivity)]

private lemma two_mul_add_four_mul_log_le_ten_mul_zygmundProfile {t : ℝ} (ht : 0 ≤ t) :
    2 * t + 4 * t * Real.log (max 1 (4 * t)) ≤ 10 * zygmundProfile t := by
  have hmax : max 1 (4 * t) ≤ 4 * max 1 t :=
    max_le (by linarith [le_max_left 1 t])
      (mul_le_mul_of_nonneg_left (le_max_right 1 t) (by norm_num))
  have hpos1 : 0 < max 1 (4 * t) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hpos2 : 0 < max 1 t := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
  have hlog4 : Real.log 4 ≤ 2 := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; linarith
  have hlog : Real.log (max 1 (4 * t)) ≤ 2 + Real.log (max 1 t) := by
    calc
      Real.log (max 1 (4 * t)) ≤ Real.log (4 * max 1 t) := Real.log_le_log hpos1 hmax
      _ = Real.log 4 + Real.log (max 1 t) := Real.log_mul (by norm_num) hpos2.ne'
      _ ≤ 2 + Real.log (max 1 t) := by linarith
  have hlog0 : 0 ≤ Real.log (max 1 t) := Real.log_nonneg (le_max_left 1 t)
  rw [zygmundProfile_of_nonneg ht]
  calc
    2 * t + 4 * t * Real.log (max 1 (4 * t))
        ≤ 2 * t + 4 * t * (2 + Real.log (max 1 t)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ = 10 * t + 4 * t * Real.log (max 1 t) := by ring
    _ ≤ 10 * (t * (1 + Real.log (max 1 t))) := by nlinarith

private lemma lintegral_uncenteredMaximal1D_gt_half_le {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hφ0 : ∀ u, 0 ≤ φ u) :
    ∫⁻ x in {x : ℝ | ENNReal.ofReal (1 / 2) < uncenteredMaximal1D φ x},
      uncenteredMaximal1D φ x ≤ 10 * ∫⁻ u, ENNReal.ofReal (zygmundProfile (φ u)) := by
  let M : ℝ → ℝ≥0∞ := uncenteredMaximal1D φ
  let E : Set ℝ := {x : ℝ | ENNReal.ofReal (1 / 2) < M x}
  have hM_meas : Measurable M := measurable_uncenteredMaximal1D φ
  let K : ℝ → ℝ → ℝ≥0∞ := fun x s ↦ ({s' : ℝ | ENNReal.ofReal s' < M x}).indicator 1 s
  have hK_meas : Measurable (Function.uncurry K) := by
    have heq : Function.uncurry K = ({p : ℝ × ℝ | ENNReal.ofReal p.2 < M p.1}).indicator 1 := by
      ext ⟨x, s⟩; by_cases hlt : ENNReal.ofReal s < M x <;> simp [K, hlt]
    rw [heq]
    exact measurable_const.indicator
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (hM_meas.comp measurable_fst))
  have hlayer : ∫⁻ x in E, M x =
      ∫⁻ s in Set.Ioi (0 : ℝ), volume ({x : ℝ | ENNReal.ofReal s < M x} ∩ E) := by
    calc
      ∫⁻ x in E, M x = ∫⁻ x in E, ∫⁻ s in Set.Ioi (0 : ℝ), K x s :=
        lintegral_congr fun x ↦ ennreal_eq_lintegral_Ioi (M x)
      _ = ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ x in E, K x s := lintegral_lintegral_swap hK_meas.aemeasurable
      _ = ∫⁻ s in Set.Ioi (0 : ℝ), volume ({x : ℝ | ENNReal.ofReal s < M x} ∩ E) := by
        refine lintegral_congr fun s ↦ ?_
        have hKs : (fun x ↦ K x s) = ({x : ℝ | ENNReal.ofReal s < M x}).indicator 1 := by
          ext x; by_cases hlt : ENNReal.ofReal s < M x <;> simp [K, hlt]
        have hms : MeasurableSet {x : ℝ | ENNReal.ofReal s < M x} :=
          measurableSet_lt measurable_const hM_meas
        rw [hKs, lintegral_indicator_one hms, Measure.restrict_apply hms]
  rw [hlayer, ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have hM_eq_enn : M = ennrealMaximal1D (fun u ↦ ENNReal.ofReal (φ u)) := by
    ext x; change uncenteredMaximal1D φ x = _
    rw [uncenteredMaximal1D_apply]; simp_rw [abs_of_nonneg (hφ0 _)]; rfl
  have hpart1 : ∫⁻ s in Set.Ioc (0 : ℝ) (1 / 2),
      volume ({x : ℝ | ENNReal.ofReal s < M x} ∩ E) ≤ ∫⁻ u, ENNReal.ofReal (2 * φ u) := by
    calc
      ∫⁻ s in Set.Ioc (0 : ℝ) (1 / 2), volume ({x : ℝ | ENNReal.ofReal s < M x} ∩ E)
          ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) (1 / 2), volume E :=
        lintegral_mono fun s ↦ measure_mono Set.inter_subset_right
      _ = volume E * ENNReal.ofReal (1 / 2) := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ ≤ (ENNReal.ofReal (2 / (1 / 2 : ℝ)) * ∫⁻ u, ENNReal.ofReal (φ u)) *
            ENNReal.ofReal (1 / 2) := by
        refine mul_le_mul_left ?_ _
        simpa [M, E, abs_of_nonneg (hφ0 _)] using
          volume_uncenteredMaximal1D_gt_le φ (by norm_num : (0 : ℝ) < 1 / 2)
      _ = ENNReal.ofReal 2 * ∫⁻ u, ENNReal.ofReal (φ u) := by
        rw [show (ENNReal.ofReal (2 / (1 / 2 : ℝ)) * ∫⁻ u, ENNReal.ofReal (φ u)) *
          ENNReal.ofReal (1 / 2) = (ENNReal.ofReal (2 / (1 / 2 : ℝ)) * ENNReal.ofReal (1 / 2)) *
          ∫⁻ u, ENNReal.ofReal (φ u) by ac_rfl, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      _ = ∫⁻ u, ENNReal.ofReal (2 * φ u) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun u ↦ (ENNReal.ofReal_mul zero_le_two).symm
  have hpart2 : ∫⁻ s in Set.Ioi (1 / 2 : ℝ),
      volume ({x : ℝ | ENNReal.ofReal s < M x} ∩ E) ≤
      ∫⁻ u, ENNReal.ofReal (4 * φ u * Real.log (max 1 (4 * φ u))) := by
    let G : ℝ → ℝ → ℝ≥0∞ := fun s u ↦
      if s / 2 < φ u then ENNReal.ofReal (4 / s) * ENNReal.ofReal (φ u) else 0
    have hG_meas : Measurable (Function.uncurry G) :=
      Measurable.ite
        (measurableSet_lt (measurable_fst.div_const 2) (hφ_meas.comp measurable_snd))
        (((measurable_const.div measurable_fst).ennreal_ofReal).mul
          ((hφ_meas.comp measurable_snd).ennreal_ofReal))
        measurable_const
    have hpt_s : ∀ s ∈ Set.Ioi (1 / 2 : ℝ),
        volume ({x : ℝ | ENNReal.ofReal s < M x} ∩ E) ≤ ∫⁻ u, G s u := by
      intro s hs
      rw [Set.mem_Ioi] at hs
      have hs2 : 0 < s / 2 := by linarith
      have hsub_s : {x : ℝ | ENNReal.ofReal s < M x} ∩ E ⊆
          {x : ℝ | ENNReal.ofReal (s / 2) <
            ennrealMaximal1D ({u : ℝ | ENNReal.ofReal (s / 2) < ENNReal.ofReal (φ u)}.indicator
              (fun u ↦ ENNReal.ofReal (φ u))) x} := by
        rintro x ⟨hx, -⟩
        rw [hM_eq_enn] at hx
        have hs_add : ENNReal.ofReal s = ENNReal.ofReal (s / 2) + ENNReal.ofReal (s / 2) := by
          rw [← ENNReal.ofReal_add hs2.le hs2.le]; ring_nf
        rw [hs_add] at hx
        exact lt_ennrealMaximal1D_indicator_of_two_mul_lt hφ_meas.ennreal_ofReal
          ENNReal.ofReal_ne_top hx
      calc
        volume ({x : ℝ | ENNReal.ofReal s < M x} ∩ E)
            ≤ ENNReal.ofReal (2 / (s / 2)) *
                ∫⁻ u, ({u : ℝ | ENNReal.ofReal (s / 2) < ENNReal.ofReal (φ u)}).indicator
                  (fun u ↦ ENNReal.ofReal (φ u)) u :=
          (measure_mono hsub_s).trans (volume_ennrealMaximal1D_gt_le _ hs2)
        _ = ∫⁻ u, G s u := by
          rw [show 2 / (s / 2) = 4 / s by ring, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun u ↦ ?_
          have hiff : ENNReal.ofReal (s / 2) < ENNReal.ofReal (φ u) ↔ s / 2 < φ u :=
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs2.le
          by_cases hu : s / 2 < φ u
          · rw [Set.indicator_of_mem (hiff.2 hu)]; simp only [G, hu, ↓reduceIte]
          · rw [Set.indicator_of_notMem (mt hiff.1 hu), mul_zero]; simp only [G, hu, ↓reduceIte]
    calc
      ∫⁻ s in Set.Ioi (1 / 2 : ℝ), volume ({x : ℝ | ENNReal.ofReal s < M x} ∩ E)
          ≤ ∫⁻ s in Set.Ioi (1 / 2 : ℝ), ∫⁻ u, G s u := setLIntegral_mono' measurableSet_Ioi hpt_s
      _ = ∫⁻ u, ∫⁻ s in Set.Ioi (1 / 2 : ℝ), G s u := lintegral_lintegral_swap hG_meas.aemeasurable
      _ ≤ ∫⁻ u, ENNReal.ofReal (4 * φ u * Real.log (max 1 (4 * φ u))) :=
        lintegral_mono fun u ↦ lintegral_inv_Ioi_half_le_log (φ u) (hφ0 u)
  calc
    (∫⁻ s in Set.Ioc (0 : ℝ) (1 / 2), volume ({x : ℝ | ENNReal.ofReal s < M x} ∩ E)) +
        (∫⁻ s in Set.Ioi (1 / 2 : ℝ), volume ({x : ℝ | ENNReal.ofReal s < M x} ∩ E))
        ≤ ∫⁻ u, (ENNReal.ofReal (2 * φ u) +
            ENNReal.ofReal (4 * φ u * Real.log (max 1 (4 * φ u)))) :=
      (add_le_add hpart1 hpart2).trans_eq
        (lintegral_add_left ((hφ_meas.const_mul 2).ennreal_ofReal) _).symm
    _ ≤ ∫⁻ u, 10 * ENNReal.ofReal (zygmundProfile (φ u)) := by
      refine lintegral_mono fun u ↦ ?_
      have hu0 : 0 ≤ φ u := hφ0 u
      have hlog0 : 0 ≤ Real.log (max 1 (4 * φ u)) := Real.log_nonneg (le_max_left 1 _)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_ofNat 10, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (two_mul_add_four_mul_log_le_ten_mul_zygmundProfile hu0)
    _ = 10 * ∫⁻ u, ENNReal.ofReal (zygmundProfile (φ u)) :=
      lintegral_const_mul' 10 _ (by norm_num)

private lemma volume_strongRectMaximal_gt_one_le {g : ℝ × ℝ → ℝ}
    (hg : AEStronglyMeasurable g volume) :
    volume {z : ℝ × ℝ | 1 < strongRectMaximal g z} ≤
      40 * ∫⁻ w, ENNReal.ofReal (zygmundProfile (g w)) := by
  let φ₀ : ℝ × ℝ → ℝ := fun w ↦ |hg.aemeasurable.mk g w|
  have hφ₀_meas : Measurable φ₀ := continuous_abs.measurable.comp hg.aemeasurable.measurable_mk
  have hφ₀_nn : ∀ w, 0 ≤ φ₀ w := fun w ↦ abs_nonneg _
  let h : ℝ × ℝ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (φ₀ w)
  have hh_meas : Measurable h := hφ₀_meas.ennreal_ofReal
  have hgh : h =ᵐ[volume] fun w ↦ ENNReal.ofReal |g w| :=
    hg.aemeasurable.ae_eq_mk.symm.mono fun w hw ↦ by simp [h, φ₀, hw]
  let H₁ : ℝ × ℝ → ℝ≥0∞ := sliceMaximalFst h
  let H₂ : ℝ × ℝ → ℝ≥0∞ := sliceMaximalSnd H₁
  have hH₁_meas : Measurable H₁ := measurable_sliceMaximalFst hh_meas
  have hH₂_meas : Measurable H₂ := measurable_sliceMaximalSnd hH₁_meas
  have hdom : {z : ℝ × ℝ | 1 < strongRectMaximal g z} ⊆ {z : ℝ × ℝ | 1 < H₂ z} :=
    fun z hz ↦ hz.trans_le (strongRectMaximal_le_sliceMaximalSnd_sliceMaximalFst hh_meas hgh z)
  let F : ℝ × ℝ → ℝ≥0∞ := ({z : ℝ × ℝ | ENNReal.ofReal (1 / 2) < H₁ z}).indicator H₁
  have hF_meas : Measurable F := hH₁_meas.indicator (measurableSet_lt measurable_const hH₁_meas)
  have hslice_x : ∀ x : ℝ, volume {y : ℝ | 1 < H₂ (x, y)} ≤ 4 * ∫⁻ y, F (x, y) := fun x ↦ by
    have hGx_meas : Measurable (fun v ↦ H₁ (x, v)) :=
      hH₁_meas.comp (measurable_const.prodMk measurable_id)
    have hsub_y : {y : ℝ | 1 < H₂ (x, y)} ⊆
        {y : ℝ | ENNReal.ofReal (1 / 2) < ennrealMaximal1D
          ({v : ℝ | ENNReal.ofReal (1 / 2) < H₁ (x, v)}.indicator (fun v ↦ H₁ (x, v))) y} := by
      intro y hy; change 1 < ennrealMaximal1D (fun v ↦ H₁ (x, v)) y at hy
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num] at hy
      exact lt_ennrealMaximal1D_indicator_of_two_mul_lt hGx_meas ENNReal.ofReal_ne_top hy
    refine ((measure_mono hsub_y).trans (volume_ennrealMaximal1D_gt_le _ (by norm_num))).trans_eq ?_
    rw [show ENNReal.ofReal (2 / (1 / 2 : ℝ)) = 4 by norm_num]; rfl
  have hslice_y : ∀ y : ℝ,
      ∫⁻ x, F (x, y) ≤ 10 * ∫⁻ x, ENNReal.ofReal (zygmundProfile (φ₀ (x, y))) := fun y ↦ by
    have hφy_meas : Measurable (fun u ↦ φ₀ (u, y)) :=
      hφ₀_meas.comp (measurable_id.prodMk measurable_const)
    have hH₁_eq : (fun x ↦ H₁ (x, y)) = uncenteredMaximal1D (fun u ↦ φ₀ (u, y)) := by
      ext x; change sliceMaximalFst h (x, y) = uncenteredMaximal1D (fun u ↦ φ₀ (u, y)) x
      rw [sliceMaximalFst_apply, uncenteredMaximal1D_apply]; simp_rw [h, abs_of_nonneg (hφ₀_nn _)]
    have hFy_eq : (fun x ↦ F (x, y)) =
        ({x : ℝ | ENNReal.ofReal (1 / 2) < uncenteredMaximal1D (fun u ↦ φ₀ (u, y)) x}).indicator
          (uncenteredMaximal1D (fun u ↦ φ₀ (u, y))) := by
      ext x; simp only [F, Set.indicator_apply, Set.mem_ofPred_eq, congr_fun hH₁_eq x]
    rw [hFy_eq,
      lintegral_indicator (measurableSet_lt measurable_const (measurable_uncenteredMaximal1D _))]
    exact lintegral_uncenteredMaximal1D_gt_half_le hφy_meas (fun u ↦ hφ₀_nn (u, y))
  have hzyg_ae : (fun w ↦ ENNReal.ofReal (zygmundProfile (φ₀ w))) =ᵐ[volume]
      fun w ↦ ENNReal.ofReal (zygmundProfile (g w)) :=
    hg.aemeasurable.ae_eq_mk.symm.mono fun w hw ↦ by dsimp only [φ₀]; rw [← hw, zygmundProfile_abs]
  calc
    volume {z : ℝ × ℝ | 1 < strongRectMaximal g z}
        ≤ volume {z : ℝ × ℝ | 1 < H₂ z} := measure_mono hdom
    _ = ∫⁻ x, volume {y : ℝ | 1 < H₂ (x, y)} := by
      rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_lt measurable_const hH₂_meas)]
      rfl
    _ ≤ 4 * ∫⁻ x, ∫⁻ y, F (x, y) :=
      (lintegral_mono hslice_x).trans_eq (lintegral_const_mul' 4 _ (by norm_num))
    _ = 4 * ∫⁻ y, ∫⁻ x, F (x, y) := by
      rw [← lintegral_prod F hF_meas.aemeasurable, lintegral_prod_symm' F hF_meas]
    _ ≤ 40 * ∫⁻ y, ∫⁻ x, ENNReal.ofReal (zygmundProfile (φ₀ (x, y))) := by
      refine (mul_le_mul_right (lintegral_mono hslice_y) 4).trans_eq ?_
      rw [lintegral_const_mul' 10 _ (by norm_num), ← mul_assoc]; norm_num
    _ = 40 * ∫⁻ w, ENNReal.ofReal (zygmundProfile (φ₀ w)) := by
      rw [Measure.volume_eq_prod,
        ← lintegral_prod_symm' (fun w ↦ ENNReal.ofReal (zygmundProfile (φ₀ w)))
          ((continuous_zygmundProfile.measurable.comp hφ₀_meas).ennreal_ofReal)]
    _ = 40 * ∫⁻ w, ENNReal.ofReal (zygmundProfile (g w)) := by rw [lintegral_congr_ae hzyg_ae]

/-- Zygmund `L(1 + log⁺ L)` weak-type distribution inequality for `strongRectMaximal` with
explicit constant `40`. -/
theorem volume_strongRectMaximal_gt_le {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) {α : ℝ} (hα : 0 < α) :
    volume {z : ℝ × ℝ | ENNReal.ofReal α < strongRectMaximal f z} ≤
      40 * ∫⁻ w, ENNReal.ofReal (zygmundProfile (f w / α)) := by
  have hA0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
  have hAtop : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hset : {z : ℝ × ℝ | ENNReal.ofReal α < strongRectMaximal f z} =
      {z : ℝ × ℝ | 1 < strongRectMaximal (fun w ↦ f w / α) z} := by
    ext z
    simp only [Set.mem_ofPred_eq, div_eq_inv_mul, strongRectMaximal_const_mul,
      abs_of_pos (inv_pos.2 hα), ENNReal.ofReal_inv_of_pos hα]
    rw [(ENNReal.inv_mul_cancel hA0 hAtop).symm,
      ENNReal.mul_lt_mul_iff_right (ENNReal.inv_ne_zero.2 hAtop) (ENNReal.inv_ne_top.2 hA0)]
  rw [hset]
  exact volume_strongRectMaximal_gt_one_le (by simpa only [div_eq_inv_mul] using hf.const_mul α⁻¹)

/-- Zygmund `L(1 + log⁺ L)` weak-type distribution inequality for `strongRectMaximalWithin η` at
every diameter scale `η : ℝ≥0∞`. -/
theorem volume_strongRectMaximalWithin_gt_le (η : ℝ≥0∞) {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) {α : ℝ} (hα : 0 < α) :
    volume {z : ℝ × ℝ | ENNReal.ofReal α < strongRectMaximalWithin η f z} ≤
      40 * ∫⁻ w, ENNReal.ofReal (zygmundProfile (f w / α)) := by
  have hsub : {z : ℝ × ℝ | ENNReal.ofReal α < strongRectMaximalWithin η f z} ⊆
      {z : ℝ × ℝ | ENNReal.ofReal α < strongRectMaximal f z} :=
    fun z hz ↦ hz.trans_le (strongRectMaximalWithin_le_strongRectMaximal η f z)
  exact (measure_mono hsub).trans (volume_strongRectMaximal_gt_le hf hα)

/-- Bochner real-integral specialization of `volume_strongRectMaximal_gt_le` at threshold `α = 1`
for functions `f` in the planar Zygmund class `MemPlanarLLogL`. -/
theorem volume_strongRectMaximal_gt_le_of_memPlanarLLogL {f : ℝ × ℝ → ℝ}
    (hf : MemPlanarLLogL f) :
    volume {z : ℝ × ℝ | 1 < strongRectMaximal f z} ≤
      ENNReal.ofReal (40 * ∫ w, zygmundProfile (f w)) := by
  have hf_orlicz : MemPlanarOrlicz zygmundProfile f := memPlanarLLogL_iff.1 hf
  have hint : Integrable (fun w ↦ zygmundProfile (f w)) volume := by
    simpa [Real.norm_eq_abs, zygmundProfile_abs] using hf_orlicz.integrable_comp_norm
  have hbound := volume_strongRectMaximal_gt_le hf_orlicz.aestronglyMeasurable zero_lt_one
  simp only [ENNReal.ofReal_one, div_one] at hbound
  rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal (40 : ℝ) = 40 by norm_num,
    ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun w ↦ zygmundProfile_nonneg (f w))]
  exact hbound

end ZygmundWeakType

end PaperLib.MeasureTheory
