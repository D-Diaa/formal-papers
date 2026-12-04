module

public import PaperLib.Analysis.UnitIntervalCarleson.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Power-Weight Density Changes for Carleson Measures on `[0, 1)`

This module defines the boundary power density `MeasureTheory.unitPowerDensity` and the
power-weighted measure `MeasureTheory.weightedUnitMeasure μ r` on `[0, 1)`, proves the basic
algebraic and measure-theoretic simplification API, establishes the sharp generalized
Bao--Sun--Wulan power-weight equivalence for both $s$-Carleson and vanishing $s$-Carleson measures
when $s > 0$ and $s + r > 0$, and constructs sharpness counterexamples at the borderline
$s + r = 0$ ($s = 1 / 2$, $r = -1 / 2$).

## Main declarations

* `MeasureTheory.unitPowerDensity`, `MeasureTheory.unitPowerDensity_def`,
  `MeasureTheory.unitPowerDensity_apply`, `MeasureTheory.measurable_unitPowerDensity`:
  the boundary power weight `(1 - t) ^ r` in `ℝ≥0∞`.
* `MeasureTheory.weightedUnitMeasure`, `MeasureTheory.weightedUnitMeasure_def`,
  `MeasureTheory.weightedUnitMeasure_compl_Ico`, `MeasureTheory.weightedUnitMeasure_zero_exp`,
  `MeasureTheory.weightedUnitMeasure_add`, `MeasureTheory.weightedUnitMeasure_neg_cancel`,
  `MeasureTheory.weightedUnitMeasure_Ico_apply`: the power-weighted measure
  `(μ.restrict (Set.Ico (0 : ℝ) 1)).withDensity (unitPowerDensity r)` and its algebraic calculus.
* `MeasureTheory.IsUnitCarlesonWith.weightedUnitMeasure_of_nonneg`,
  `MeasureTheory.IsUnitCarlesonWith.weightedUnitMeasure`,
  `MeasureTheory.IsUnitCarleson.weightedUnitMeasure`,
  `MeasureTheory.IsVanishingUnitCarleson.weightedUnitMeasure`: quantitative and qualitative
  forward transfer for `0 < s + r`.
* `MeasureTheory.isUnitCarleson_weightedUnitMeasure_iff`,
  `MeasureTheory.isVanishingUnitCarleson_weightedUnitMeasure_iff`,
  `MeasureTheory.isUnitCarleson_weightedUnitMeasure_iff_abs_lt`,
  `MeasureTheory.isVanishingUnitCarleson_weightedUnitMeasure_iff_abs_lt`: sharp generalized
  Bao--Sun--Wulan power-weight equivalences.
* `MeasureTheory.not_isUnitCarleson_weightedUnitMeasure_half_neg_half`,
  `MeasureTheory.exists_isVanishingUnitCarleson_not_weightedUnitCarleson_half_neg_half`:
  sharpness witnesses showing failure at `s = 1 / 2`, `r = -1 / 2` (`s + r = 0`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Power Density and Weighted Unit Measure API -/

section DensityAndMeasure

/-- The boundary power density `t ↦ ENNReal.ofReal ((1 - t) ^ r)` on `ℝ`. -/
def unitPowerDensity (r : ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - t) ^ r)

/-- Definitional unfolding of `MeasureTheory.unitPowerDensity`. -/
theorem unitPowerDensity_def (r : ℝ) (t : ℝ) :
    unitPowerDensity r t = ENNReal.ofReal ((1 - t) ^ r) :=
  rfl

@[simp, grind =]
theorem unitPowerDensity_apply (r : ℝ) (t : ℝ) :
    unitPowerDensity r t = ENNReal.ofReal ((1 - t) ^ r) :=
  rfl

/-- Measurability of `unitPowerDensity r`. -/
@[fun_prop]
theorem measurable_unitPowerDensity (r : ℝ) : Measurable (unitPowerDensity r) :=
  ((measurable_const.sub measurable_id).pow_const r).ennreal_ofReal

/-- At exponent `0`, `unitPowerDensity 0` is identically `1`. -/
theorem unitPowerDensity_zero (t : ℝ) : unitPowerDensity 0 t = 1 := by
  simp

/-- Multiplicativity of `unitPowerDensity` on `t < 1`. -/
theorem unitPowerDensity_add {r₁ r₂ t : ℝ} (ht : t < 1) :
    unitPowerDensity r₁ t * unitPowerDensity r₂ t = unitPowerDensity (r₁ + r₂) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  simp only [unitPowerDensity_def]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h1t.le r₁), ← Real.rpow_add h1t]

/-- The measure obtained by restricting `μ` to `[0, 1)` and weighting by `(1 - t) ^ r`. -/
def weightedUnitMeasure (μ : Measure ℝ) (r : ℝ) : Measure ℝ :=
  (μ.restrict (Set.Ico (0 : ℝ) 1)).withDensity (unitPowerDensity r)

/-- Definitional unfolding of `MeasureTheory.weightedUnitMeasure`. -/
theorem weightedUnitMeasure_def (μ : Measure ℝ) (r : ℝ) :
    weightedUnitMeasure μ r = (μ.restrict (Set.Ico (0 : ℝ) 1)).withDensity (unitPowerDensity r) :=
  rfl

@[simp]
theorem weightedUnitMeasure_compl_Ico (μ : Measure ℝ) (r : ℝ) :
    weightedUnitMeasure μ r (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
  rw [weightedUnitMeasure_def, withDensity_apply _ measurableSet_Ico.compl,
    Measure.restrict_restrict measurableSet_Ico.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

@[simp]
theorem weightedUnitMeasure_zero_exp (μ : Measure ℝ) :
    weightedUnitMeasure μ 0 = μ.restrict (Set.Ico (0 : ℝ) 1) := by
  have h1 : unitPowerDensity 0 = 1 := funext unitPowerDensity_zero
  rw [weightedUnitMeasure_def, h1, withDensity_one]

@[simp]
theorem weightedUnitMeasure_add (μ : Measure ℝ) (r₁ r₂ : ℝ) :
    weightedUnitMeasure (weightedUnitMeasure μ r₁) r₂ = weightedUnitMeasure μ (r₁ + r₂) := by
  rw [weightedUnitMeasure_def, weightedUnitMeasure_def, weightedUnitMeasure_def,
    restrict_withDensity measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    Set.inter_self, ← withDensity_mul _ (measurable_unitPowerDensity r₁)
      (measurable_unitPowerDensity r₂)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  exact unitPowerDensity_add ht.2

-- Not `@[simp]`: `weightedUnitMeasure_add` + `weightedUnitMeasure_zero_exp` already simplify the
-- left-hand side to `μ.restrict (Set.Ico 0 1)`, so tagging `@[simp]` would violate `simpNF`.
/-- Negating the exponent cancels `weightedUnitMeasure` when `μ` is supported on `[0, 1)`. -/
theorem weightedUnitMeasure_neg_cancel {μ : Measure ℝ}
    (hsupp : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0) (r : ℝ) :
    weightedUnitMeasure (weightedUnitMeasure μ r) (-r) = μ := by
  rw [weightedUnitMeasure_add, add_neg_cancel, weightedUnitMeasure_zero_exp]
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)

/-- Evaluation of `weightedUnitMeasure μ r` on any measurable subset of `[0, 1)`. -/
theorem weightedUnitMeasure_apply_of_subset (μ : Measure ℝ) (r : ℝ) {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS : S ⊆ Set.Ico (0 : ℝ) 1) :
    weightedUnitMeasure μ r S = ∫⁻ x in S, ENNReal.ofReal ((1 - x) ^ r) ∂μ := by
  rw [weightedUnitMeasure_def, withDensity_apply _ hS_meas, Measure.restrict_restrict hS_meas,
    Set.inter_eq_left.mpr hS]
  rfl

@[simp]
theorem weightedUnitMeasure_Ico_apply (μ : Measure ℝ) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    weightedUnitMeasure μ r (Set.Ico t 1) =
      ∫⁻ x in Set.Ico t 1, ENNReal.ofReal ((1 - x) ^ r) ∂μ :=
  weightedUnitMeasure_apply_of_subset μ r measurableSet_Ico (Set.Ico_subset_Ico_left ht)

theorem weightedUnitMeasure_zero (r : ℝ) : weightedUnitMeasure (0 : Measure ℝ) r = 0 := by
  simp [weightedUnitMeasure_def]

theorem weightedUnitMeasure_smul (a : ℝ≥0∞) (μ : Measure ℝ) (r : ℝ) :
    weightedUnitMeasure (a • μ) r = a • weightedUnitMeasure μ r := by
  rw [weightedUnitMeasure_def, Measure.restrict_smul, withDensity_smul_measure,
    weightedUnitMeasure_def]

theorem weightedUnitMeasure_add_measure (μ₁ μ₂ : Measure ℝ) (r : ℝ) :
    weightedUnitMeasure (μ₁ + μ₂) r = weightedUnitMeasure μ₁ r + weightedUnitMeasure μ₂ r := by
  rw [weightedUnitMeasure_def, Measure.restrict_add, withDensity_add_measure,
    weightedUnitMeasure_def, weightedUnitMeasure_def]

end DensityAndMeasure

/-! ### 2. Generalized Bao--Sun--Wulan Power-Weight Equivalence (`thm:uic-weight-change`) -/

section WeightChange

private def dyadicStep (t : ℝ) (k : ℕ) : ℝ :=
  1 - (1 / 2 : ℝ) ^ k * (1 - t)

private lemma dyadicStep_zero (t : ℝ) : dyadicStep t 0 = t := by
  simp [dyadicStep]

private lemma one_sub_dyadicStep (t : ℝ) (k : ℕ) :
    1 - dyadicStep t k = (1 / 2 : ℝ) ^ k * (1 - t) := by
  simp [dyadicStep]

private lemma dyadicStep_ge_self {t : ℝ} (ht : t < 1) (k : ℕ) : t ≤ dyadicStep t k := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.le
  have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : (1 / 2 : ℝ) ^ k * (1 - t) ≤ 1 - t := mul_le_of_le_one_left h1t hpow
  linarith [one_sub_dyadicStep t k]

private lemma dyadicStep_lt_one {t : ℝ} (ht : t < 1) (k : ℕ) : dyadicStep t k < 1 := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have hpow : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have : 0 < (1 / 2 : ℝ) ^ k * (1 - t) := mul_pos hpow h1t
  linarith [one_sub_dyadicStep t k]

private lemma Ico_eq_iUnion_dyadicStep {t : ℝ} (ht : t < 1) :
    Set.Ico t 1 = ⋃ k : ℕ, Set.Ico (dyadicStep t k) (dyadicStep t (k + 1)) := by
  classical
  ext u
  simp only [Set.mem_Ico, Set.mem_iUnion]
  constructor
  · rintro ⟨htu, hu1⟩
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have h1t : 0 < 1 - t := sub_pos.mpr ht
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * (1 - t)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)).mul_const (1 - t)
    have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (1 - t) < 1 - u :=
      (htend.eventually (gt_mem_nhds h1u)).exists
    let k : ℕ := Nat.find hex
    have hk_lt : (1 / 2 : ℝ) ^ (k + 1) * (1 - t) < 1 - u := Nat.find_spec hex
    have hk_ge : 1 - u ≤ (1 / 2 : ℝ) ^ k * (1 - t) := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simp [hk0]; linarith
      · have hk_pred : k - 1 < Nat.find hex := Nat.pred_lt hkpos.ne'
        have hnot := Nat.find_min hex hk_pred
        rw [Nat.sub_add_cancel hkpos] at hnot
        exact not_lt.mp hnot
    refine ⟨k, ?_, ?_⟩
    · linarith [one_sub_dyadicStep t k]
    · linarith [one_sub_dyadicStep t (k + 1)]
  · rintro ⟨k, hlo, hhi⟩
    exact ⟨(dyadicStep_ge_self ht k).trans hlo, hhi.trans (dyadicStep_lt_one ht (k + 1))⟩

private lemma weightedUnitMeasure_Ico_le_of_nonneg {μ : Measure ℝ} {s r M : ℝ}
    (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hbound : μ (Set.Ico t 1) ≤ ENNReal.ofReal (M * (1 - t) ^ s)) :
    weightedUnitMeasure μ r (Set.Ico t 1) ≤ ENNReal.ofReal (M * (1 - t) ^ (s + r)) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hmono : ∫⁻ x in Set.Ico t 1, ENNReal.ofReal ((1 - x) ^ r) ∂μ ≤
      ∫⁻ _ in Set.Ico t 1, ENNReal.ofReal ((1 - t) ^ r) ∂μ := by
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ico).mono fun x hx ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (sub_nonneg.mpr hx.2.le)
      (by linarith [hx.1]) hr)
  calc weightedUnitMeasure μ r (Set.Ico t 1)
    _ = ∫⁻ x in Set.Ico t 1, ENNReal.ofReal ((1 - x) ^ r) ∂μ :=
      weightedUnitMeasure_Ico_apply μ r ht.1
    _ ≤ ENNReal.ofReal ((1 - t) ^ r) * μ (Set.Ico t 1) := by
      simpa [setLIntegral_const] using hmono
    _ ≤ ENNReal.ofReal ((1 - t) ^ r) * ENNReal.ofReal (M * (1 - t) ^ s) :=
      mul_le_mul_right hbound _
    _ = ENNReal.ofReal (M * (1 - t) ^ (s + r)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h1t.le r)]
      congr 1
      rw [← mul_assoc, mul_comm ((1 - t) ^ r) M, mul_assoc, ← Real.rpow_add h1t, add_comm r s]

private lemma weightedUnitMeasure_Ico_le_of_neg {μ : Measure ℝ} {s r M : ℝ}
    (hr : r < 0) (hsr : 0 < s + r) (hM : 0 ≤ M) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hbound : ∀ k : ℕ,
      μ (Set.Ico (dyadicStep t k) 1) ≤ ENNReal.ofReal (M * (1 - dyadicStep t k) ^ s)) :
    weightedUnitMeasure μ r (Set.Ico t 1) ≤
      ENNReal.ofReal (M * ((1 / 2 : ℝ) ^ r / (1 - (1 / 2 : ℝ) ^ (s + r))) * (1 - t) ^ (s + r)) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  set q : ℝ := (1 / 2 : ℝ) ^ (s + r)
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hsr
  have hsum_q : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq_pos.le hq_lt
  have htsum_q : ∑' k : ℕ, q ^ k = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq_pos.le hq_lt
  set c : ℝ := M * (1 / 2 : ℝ) ^ r * (1 - t) ^ (s + r)
  have hc_nonneg : 0 ≤ c := by positivity
  have hpiece : ∀ k : ℕ,
      weightedUnitMeasure μ r (Set.Ico (dyadicStep t k) (dyadicStep t (k + 1))) ≤
        ENNReal.ofReal (c * q ^ k) := by
    intro k
    have hak_ge0 : 0 ≤ dyadicStep t k := ht.1.trans (dyadicStep_ge_self ht.2 k)
    have hak1_lt1 : dyadicStep t (k + 1) < 1 := dyadicStep_lt_one ht.2 (k + 1)
    have h1ak1 : 0 < (1 / 2 : ℝ) ^ (k + 1) * (1 - t) := by positivity
    have hsub_Ico : Set.Ico (dyadicStep t k) (dyadicStep t (k + 1)) ⊆ Set.Ico (0 : ℝ) 1 :=
      Set.Ico_subset_Ico hak_ge0 hak1_lt1.le
    rw [weightedUnitMeasure_apply_of_subset μ r measurableSet_Ico hsub_Ico]
    have hmono : ∫⁻ x in Set.Ico (dyadicStep t k) (dyadicStep t (k + 1)),
          ENNReal.ofReal ((1 - x) ^ r) ∂μ ≤
        ∫⁻ _ in Set.Ico (dyadicStep t k) (dyadicStep t (k + 1)),
          ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1) * (1 - t)) ^ r) ∂μ := by
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ico).mono fun x hx ↦ ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub_le : (1 / 2 : ℝ) ^ (k + 1) * (1 - t) ≤ 1 - x := by
        linarith [hx.2, one_sub_dyadicStep t (k + 1)]
      exact Real.rpow_le_rpow_of_nonpos h1ak1 hsub_le hr.le
    have hmu_le : μ (Set.Ico (dyadicStep t k) (dyadicStep t (k + 1))) ≤
        μ (Set.Ico (dyadicStep t k) 1) :=
      measure_mono (Set.Ico_subset_Ico_right hak1_lt1.le)
    calc ∫⁻ x in Set.Ico (dyadicStep t k) (dyadicStep t (k + 1)),
          ENNReal.ofReal ((1 - x) ^ r) ∂μ
      _ ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1) * (1 - t)) ^ r) *
            μ (Set.Ico (dyadicStep t k) (dyadicStep t (k + 1))) := by
        simpa [setLIntegral_const] using hmono
      _ ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1) * (1 - t)) ^ r) *
            ENNReal.ofReal (M * (1 - dyadicStep t k) ^ s) :=
        mul_le_mul_right (hmu_le.trans (hbound k)) _
      _ = ENNReal.ofReal (c * q ^ k) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h1ak1.le r), one_sub_dyadicStep]
        congr 1
        have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
        have hpow_k : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos hhalf k
        rw [Real.mul_rpow (pow_nonneg hhalf.le _) h1t.le,
          Real.mul_rpow (pow_nonneg hhalf.le _) h1t.le, pow_succ,
          Real.mul_rpow (pow_nonneg hhalf.le _) hhalf.le]
        have hq_pow : q ^ k = ((1 / 2 : ℝ) ^ k) ^ (s + r) := by
          dsimp [q]
          rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (s + r)) k, ← Real.rpow_mul hhalf.le,
            mul_comm (s + r) k, Real.rpow_mul hhalf.le, Real.rpow_natCast]
        rw [hq_pow]
        calc ((1 / 2 : ℝ) ^ k) ^ r * (1 / 2 : ℝ) ^ r * (1 - t) ^ r *
              (M * (((1 / 2 : ℝ) ^ k) ^ s * (1 - t) ^ s))
          _ = M * (1 / 2 : ℝ) ^ r * (((1 / 2 : ℝ) ^ k) ^ r * ((1 / 2 : ℝ) ^ k) ^ s) *
              ((1 - t) ^ r * (1 - t) ^ s) := by ring
          _ = M * (1 / 2 : ℝ) ^ r * ((1 / 2 : ℝ) ^ k) ^ (r + s) * (1 - t) ^ (r + s) := by
            rw [← Real.rpow_add hpow_k, ← Real.rpow_add h1t]
          _ = c * ((1 / 2 : ℝ) ^ k) ^ (s + r) := by
            rw [add_comm r s]; dsimp [c]; ring
  calc weightedUnitMeasure μ r (Set.Ico t 1)
    _ = weightedUnitMeasure μ r
          (⋃ k : ℕ, Set.Ico (dyadicStep t k) (dyadicStep t (k + 1))) := by
      rw [Ico_eq_iUnion_dyadicStep ht.2]
    _ ≤ ∑' k : ℕ, weightedUnitMeasure μ r (Set.Ico (dyadicStep t k) (dyadicStep t (k + 1))) :=
      measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (c * q ^ k) := tsum_le_tsum hpiece
    _ = ENNReal.ofReal (∑' k : ℕ, c * q ^ k) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hsum_q.mul_left c)).symm
    _ = ENNReal.ofReal (M * ((1 / 2 : ℝ) ^ r / (1 - (1 / 2 : ℝ) ^ (s + r))) *
          (1 - t) ^ (s + r)) := by
      rw [tsum_mul_left, htsum_q]
      congr 1
      dsimp [c, q]
      ring

/-- Forward `IsUnitCarlesonWith` transfer for nonnegative weight exponents `r ≥ 0`. -/
theorem IsUnitCarlesonWith.weightedUnitMeasure_of_nonneg {s : ℝ} {C : ℝ≥0} {μ : Measure ℝ}
    (h : IsUnitCarlesonWith s C μ) {r : ℝ} (hr : 0 ≤ r) :
    IsUnitCarlesonWith (s + r) C (weightedUnitMeasure μ r) :=
  ⟨weightedUnitMeasure_compl_Ico μ r, fun _ ht ↦
    weightedUnitMeasure_Ico_le_of_nonneg hr ht (h.measure_Ico_le ht)⟩

/-- Forward `IsUnitCarlesonWith` transfer for any `r : ℝ` satisfying `0 < s + r`. -/
theorem IsUnitCarlesonWith.weightedUnitMeasure {s : ℝ} {C : ℝ≥0} {μ : Measure ℝ}
    (h : IsUnitCarlesonWith s C μ) {r : ℝ} (hsr : 0 < s + r) :
    ∃ C' : ℝ≥0, IsUnitCarlesonWith (s + r) C' (weightedUnitMeasure μ r) := by
  rcases le_or_gt 0 r with hr | hr
  · exact ⟨C, h.weightedUnitMeasure_of_nonneg hr⟩
  · set K : ℝ := (1 / 2 : ℝ) ^ r / (1 - (1 / 2 : ℝ) ^ (s + r))
    have hq_lt : (1 / 2 : ℝ) ^ (s + r) < 1 :=
      Real.rpow_lt_one (by positivity) (by norm_num) hsr
    have hK_nonneg : 0 ≤ K := div_nonneg (by positivity) (sub_pos.mpr hq_lt).le
    refine ⟨⟨(C : ℝ) * K, mul_nonneg C.coe_nonneg hK_nonneg⟩,
      weightedUnitMeasure_compl_Ico μ r, fun t ht ↦ ?_⟩
    refine weightedUnitMeasure_Ico_le_of_neg hr hsr C.coe_nonneg ht fun k ↦ ?_
    exact h.measure_Ico_le ⟨ht.1.trans (dyadicStep_ge_self ht.2 k), dyadicStep_lt_one ht.2 k⟩

/-- Forward `IsUnitCarleson` transfer for `0 < s + r`. -/
theorem IsUnitCarleson.weightedUnitMeasure {s : ℝ} {μ : Measure ℝ}
    (h : IsUnitCarleson s μ) {r : ℝ} (hsr : 0 < s + r) :
    IsUnitCarleson (s + r) (weightedUnitMeasure μ r) :=
  let ⟨_, hC⟩ := h; hC.weightedUnitMeasure hsr

/-- Forward `IsVanishingUnitCarleson` transfer for `0 < s + r`. -/
theorem IsVanishingUnitCarleson.weightedUnitMeasure {s : ℝ} {μ : Measure ℝ}
    (h : IsVanishingUnitCarleson s μ) {r : ℝ} (hsr : 0 < s + r) :
    IsVanishingUnitCarleson (s + r) (weightedUnitMeasure μ r) := by
  refine ⟨h.isUnitCarleson.weightedUnitMeasure hsr, fun ε hε ↦ ?_⟩
  rcases le_or_gt 0 r with hr | hr
  · obtain ⟨t₀, ht₀, htail⟩ := h.2 ε hε
    exact ⟨t₀, ht₀, fun t ht ↦
      weightedUnitMeasure_Ico_le_of_nonneg hr ⟨ht₀.1.trans ht.1, ht.2⟩ (htail t ht)⟩
  · set K : ℝ := (1 / 2 : ℝ) ^ r / (1 - (1 / 2 : ℝ) ^ (s + r))
    have hq_lt : (1 / 2 : ℝ) ^ (s + r) < 1 :=
      Real.rpow_lt_one (by positivity) (by norm_num) hsr
    have hK_pos : 0 < K := div_pos (by positivity) (sub_pos.mpr hq_lt)
    obtain ⟨t₀, ht₀, htail⟩ := h.2 (ε / K) (div_pos hε hK_pos)
    refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
    have hle := weightedUnitMeasure_Ico_le_of_neg hr hsr (div_pos hε hK_pos).le
      ⟨ht₀.1.trans ht.1, ht.2⟩ fun k ↦
      htail (dyadicStep t k) ⟨ht.1.trans (dyadicStep_ge_self ht.2 k), dyadicStep_lt_one ht.2 k⟩
    refine hle.trans_eq ?_
    congr 1
    dsimp [K]
    field_simp [hK_pos.ne']

/-- **Generalized Bao--Sun--Wulan power-weight equivalence** for $s$-Carleson measures on `[0, 1)`:
for `0 < s` and `0 < s + r`, a Borel measure `μ` supported on `[0, 1)` is `s`-Carleson if and only
if `weightedUnitMeasure μ r` is `(s + r)`-Carleson. -/
theorem isUnitCarleson_weightedUnitMeasure_iff {μ : Measure ℝ} {s r : ℝ}
    (hs : 0 < s) (hsr : 0 < s + r) (hμ_supp : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0) :
    IsUnitCarleson (s + r) (weightedUnitMeasure μ r) ↔ IsUnitCarleson s μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.weightedUnitMeasure hsr⟩
  have hs' : 0 < (s + r) + (-r) := by simpa using hs
  have hback := h.weightedUnitMeasure hs'
  rwa [add_neg_cancel_right, weightedUnitMeasure_neg_cancel hμ_supp r] at hback

/-- **Generalized Bao--Sun--Wulan power-weight equivalence** for vanishing $s$-Carleson measures on
`[0, 1)`: for `0 < s` and `0 < s + r`, a Borel measure `μ` supported on `[0, 1)` is vanishing
`s`-Carleson if and only if `weightedUnitMeasure μ r` is vanishing `(s + r)`-Carleson. -/
theorem isVanishingUnitCarleson_weightedUnitMeasure_iff {μ : Measure ℝ} {s r : ℝ}
    (hs : 0 < s) (hsr : 0 < s + r) (hμ_supp : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0) :
    IsVanishingUnitCarleson (s + r) (weightedUnitMeasure μ r) ↔ IsVanishingUnitCarleson s μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.weightedUnitMeasure hsr⟩
  have hs' : 0 < (s + r) + (-r) := by simpa using hs
  have hback := h.weightedUnitMeasure hs'
  rwa [add_neg_cancel_right, weightedUnitMeasure_neg_cancel hμ_supp r] at hback

/-- Symmetric range formulation `|r| < s` of `isUnitCarleson_weightedUnitMeasure_iff`. -/
theorem isUnitCarleson_weightedUnitMeasure_iff_abs_lt {μ : Measure ℝ} {s r : ℝ}
    (hrs : |r| < s) (hμ_supp : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0) :
    IsUnitCarleson (s + r) (weightedUnitMeasure μ r) ↔ IsUnitCarleson s μ :=
  isUnitCarleson_weightedUnitMeasure_iff ((abs_nonneg r).trans_lt hrs)
    (by linarith [(abs_lt.mp hrs).1]) hμ_supp

/-- Symmetric range formulation `|r| < s` of `isVanishingUnitCarleson_weightedUnitMeasure_iff`. -/
theorem isVanishingUnitCarleson_weightedUnitMeasure_iff_abs_lt {μ : Measure ℝ} {s r : ℝ}
    (hrs : |r| < s) (hμ_supp : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0) :
    IsVanishingUnitCarleson (s + r) (weightedUnitMeasure μ r) ↔ IsVanishingUnitCarleson s μ :=
  isVanishingUnitCarleson_weightedUnitMeasure_iff ((abs_nonneg r).trans_lt hrs)
    (by linarith [(abs_lt.mp hrs).1]) hμ_supp

end WeightChange

/-! ### 3. Sharpness Witnesses at `s = 1 / 2, r = -1 / 2` (`prop:uic-witnesses`) -/

section SharpnessWitnesses

/-- Continuous sharpness witness at `s = 1 / 2`, `r = -1 / 2` (`s + r = 0`): taking
`μ = weightedUnitMeasure (volume.restrict (Set.Ico 0 1)) (-1 / 2)` yields a `1 / 2`-Carleson
measure supported on `[0, 1)` whose `(-1 / 2)`-weighted measure has infinite total mass and hence
fails to be `0`-Carleson. -/
theorem not_isUnitCarleson_weightedUnitMeasure_half_neg_half :
    ∃ μ : Measure ℝ, μ (Set.Ico (0 : ℝ) 1)ᶜ = 0 ∧ IsUnitCarleson (1 / 2) μ ∧
      weightedUnitMeasure μ (-1 / 2) (Set.Ico (0 : ℝ) 1) = ⊤ ∧
        ¬ IsUnitCarleson 0 (weightedUnitMeasure μ (-1 / 2)) := by
  let μ : Measure ℝ := weightedUnitMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) (-1 / 2)
  have hsupp : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0 := weightedUnitMeasure_compl_Ico _ _
  have h12 : IsUnitCarleson (1 / 2) μ := by
    have hvol : IsUnitCarleson (1 : ℝ) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      isUnitCarleson_volume_Ico
    have htr := hvol.weightedUnitMeasure (r := -1 / 2) (by norm_num)
    simpa [μ, show (1 : ℝ) + -1 / 2 = 1 / 2 by norm_num] using htr
  have htop : weightedUnitMeasure μ (-1 / 2) (Set.Ico (0 : ℝ) 1) = ⊤ := by
    have hadd : weightedUnitMeasure μ (-1 / 2) =
        weightedUnitMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) (-1) := by
      simp [μ, show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num]
    rw [hadd, weightedUnitMeasure_Ico_apply _ _ le_rfl]
    let f : ℕ → Set ℝ := fun k ↦ Set.Ico (dyadicStep 0 k) (dyadicStep 0 (k + 1))
    have hf_meas : ∀ k : ℕ, MeasurableSet (f k) := fun _ ↦ measurableSet_Ico
    have hf_disj : Pairwise (Disjoint on f) := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · rw [onFun, Set.disjoint_left]
        intro x hxi hxj
        have hsub1 : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (i + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
        have hle : dyadicStep 0 (i + 1) ≤ dyadicStep 0 j := by
          dsimp [dyadicStep]; linarith
        linarith [hxi.2, hxj.1]
      · exact (hij rfl).elim
      · rw [onFun, Set.disjoint_left]
        intro x hxi hxj
        have hsub1 : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ (j + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
        have hle : dyadicStep 0 (j + 1) ≤ dyadicStep 0 i := by
          dsimp [dyadicStep]; linarith
        linarith [hxi.1, hxj.2]
    have hunion : Set.Ico (0 : ℝ) 1 = ⋃ k : ℕ, f k := Ico_eq_iUnion_dyadicStep zero_lt_one
    rw [Measure.restrict_restrict measurableSet_Ico, Set.inter_self, hunion,
      lintegral_iUnion hf_meas hf_disj]
    have hterm : ∀ k : ℕ, (1 / 2 : ℝ≥0∞) ≤
        ∫⁻ x in f k, ENNReal.ofReal ((1 - x) ^ (-1 : ℝ)) := by
      intro k
      have hle_on : ∀ x ∈ f k, (2 : ℝ≥0∞) ^ k ≤ ENNReal.ofReal ((1 - x) ^ (-1 : ℝ)) := by
        intro x hx
        have h1x : 0 < 1 - x := sub_pos.mpr (hx.2.trans (dyadicStep_lt_one zero_lt_one (k + 1)))
        have h1x_le : 1 - x ≤ (1 / 2 : ℝ) ^ k := by
          simpa [one_sub_dyadicStep] using sub_le_sub_left hx.1 1
        have hpow_ge : (2 : ℝ) ^ k ≤ (1 - x) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, le_inv_comm₀ (by positivity) h1x]
          simpa [one_div, inv_pow] using h1x_le
        simpa [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)] using
          ENNReal.ofReal_le_ofReal hpow_ge
      calc (1 / 2 : ℝ≥0∞)
        _ = (2 : ℝ≥0∞) ^ k * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
            ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div, pow_succ, ← ENNReal.inv_pow,
            ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
              (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
        _ = (2 : ℝ≥0∞) ^ k * volume (f k) := by
          congr 1
          rw [Real.volume_Ico, show dyadicStep 0 (k + 1) - dyadicStep 0 k =
            (1 / 2 : ℝ) ^ (k + 1) by dsimp [dyadicStep]; ring]
        _ = ∫⁻ _ in f k, (2 : ℝ≥0∞) ^ k := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in f k, ENNReal.ofReal ((1 - x) ^ (-1 : ℝ)) :=
          lintegral_mono_ae ((ae_restrict_mem (hf_meas k)).mono hle_on)
    refine eq_top_iff.mpr (le_trans ?_ (tsum_le_tsum hterm))
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0)).ge
  refine ⟨μ, hsupp, h12, htop, fun h0 ↦ ?_⟩
  have : IsFiniteMeasure (weightedUnitMeasure μ (-1 / 2)) := h0.isFiniteMeasure
  exact (measure_ne_top (weightedUnitMeasure μ (-1 / 2)) (Set.Ico (0 : ℝ) 1)) htop

private def discNode (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (n + 1)

private def discWeight (n : ℕ) : ℝ :=
  (n + 1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)

private lemma discNode_mem_Ico (n : ℕ) : discNode n ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [discNode]; linarith
  · have : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    dsimp [discNode]; linarith

private lemma discWeight_nonneg (n : ℕ) : 0 ≤ discWeight n := by
  dsimp [discWeight]; positivity

private lemma discWeight_bound (m n : ℕ) :
    discWeight (n + m) ≤
      (m + 1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) *
        ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ n := by
  have hinv : ((n + m : ℕ) + 1 : ℝ)⁻¹ ≤ (m + 1 : ℝ)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    norm_cast; omega
  have hpow : (1 / 2 : ℝ) ^ (((n + m + 1 : ℕ) : ℝ) / 2) =
      (1 / 2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ n := by
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) n,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  dsimp [discWeight]
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hinv (by positivity)) (by positivity)

private lemma summable_discWeight (m : ℕ) : Summable (fun n : ℕ ↦ discWeight (n + m)) := by
  let r : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  exact Summable.of_nonneg_of_le (fun n ↦ discWeight_nonneg (n + m)) (discWeight_bound m)
    ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _)

private lemma tsum_discWeight_le (m : ℕ) :
    ∑' n : ℕ, discWeight (n + m) ≤
      (m + 1 : ℝ)⁻¹ * (4 * (1 / 2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
  let r : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hsum_r : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr_pos.le hr_lt
  calc ∑' n : ℕ, discWeight (n + m)
    _ ≤ ∑' n : ℕ, (m + 1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * r ^ n :=
      (summable_discWeight m).tsum_le_tsum (discWeight_bound m) (hsum_r.mul_left _)
    _ = (m + 1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * (1 - r)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
    _ ≤ (m + 1 : ℝ)⁻¹ * (4 * (1 / 2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
      have hr_sq : r ^ 2 = 1 / 2 := by
        dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hr_le : r ≤ 3 / 4 := by nlinarith [hr_pos, hr_sq]
      have hinv4 : (1 - r)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (sub_pos.mpr hr_lt) (by norm_num)]
        linarith
      nlinarith [mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ m + 1))
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (((m + 1 : ℕ) : ℝ) / 2))]

/-- Vanishing sharpness witness at `s = 1 / 2`, `r = -1 / 2` (`s + r = 0`): a discrete sum of
Dirac masses supported on `[0, 1)` that is vanishing `1 / 2`-Carleson, yet its `(-1 / 2)`-weighted
measure has infinite mass on `[0, 1)` and hence fails to be `0`-Carleson. -/
theorem exists_isVanishingUnitCarleson_not_weightedUnitCarleson_half_neg_half :
    ∃ μ : Measure ℝ, μ (Set.Ico (0 : ℝ) 1)ᶜ = 0 ∧ IsVanishingUnitCarleson (1 / 2) μ ∧
      weightedUnitMeasure μ (-1 / 2) (Set.Ico (0 : ℝ) 1) = ⊤ ∧
        ¬ IsUnitCarleson 0 (weightedUnitMeasure μ (-1 / 2)) := by
  let μ : Measure ℝ :=
    Measure.sum fun n : ℕ ↦ ENNReal.ofReal (discWeight n) • Measure.dirac (discNode n)
  have hsupp : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
    dsimp only [μ]
    rw [Measure.sum_apply _ measurableSet_Ico.compl, tsum_eq_zero_iff]
    intro n
    have hnot : discNode n ∉ (Set.Ico (0 : ℝ) 1)ᶜ := not_not.mpr (discNode_mem_Ico n)
    simp [Measure.dirac_apply' _ measurableSet_Ico.compl, hnot]
  have htail_bound : ∀ (t : ℝ) (m : ℕ), t ∈ Set.Ico (0 : ℝ) 1 →
      (∀ n < m, discNode n < t) → (1 / 2 : ℝ) ^ (m + 1) ≤ 1 - t →
      μ (Set.Ico t 1) ≤ ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * 4 * (1 - t) ^ (1 / 2 : ℝ)) := by
    intro t m _ hlt hlen
    have hμ_le : μ (Set.Ico t 1) ≤ ∑' n : ℕ, ENNReal.ofReal (discWeight (n + m)) := by
      dsimp only [μ]
      rw [Measure.sum_apply _ measurableSet_Ico]
      have hsplit : (∑ i ∈ Finset.range m,
            (ENNReal.ofReal (discWeight i) • Measure.dirac (discNode i)) (Set.Ico t 1)) +
          (∑' n : ℕ,
            (ENNReal.ofReal (discWeight (n + m)) • Measure.dirac (discNode (n + m)))
              (Set.Ico t 1)) =
          ∑' i : ℕ,
            (ENNReal.ofReal (discWeight i) • Measure.dirac (discNode i)) (Set.Ico t 1) :=
        (CompleteLattice.summable (f := fun i : ℕ ↦
          (ENNReal.ofReal (discWeight (i + m)) • Measure.dirac (discNode (i + m)))
            (Set.Ico t 1))).sum_add_tsum_nat_add'
      rw [← hsplit]
      have hzero : ∑ i ∈ Finset.range m,
          (ENNReal.ofReal (discWeight i) • Measure.dirac (discNode i)) (Set.Ico t 1) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot : discNode i ∉ Set.Ico t 1 := fun hmem ↦
          not_lt.mpr hmem.1 (hlt i (Finset.mem_range.mp hi))
        simp [Measure.dirac_apply' _ measurableSet_Ico, hnot]
      rw [hzero, zero_add]
      refine tsum_le_tsum fun n ↦ ?_
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ico]
      by_cases hmem : discNode (n + m) ∈ Set.Ico t 1 <;> simp [hmem]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ discWeight_nonneg (n + m))
      (summable_discWeight m)] at hμ_le
    refine hμ_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hrpow_le : (1 / 2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) ≤ (1 - t) ^ (1 / 2 : ℝ) := by
      have h1 : ((1 / 2 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ) ≤ (1 - t) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlen (by norm_num)
      have h2 : (1 / 2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) =
          ((1 / 2 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (1 / 2 : ℝ) (m + 1), ← Real.rpow_mul (by norm_num), mul_one_div]
      exact h2.symm ▸ h1
    calc ∑' n : ℕ, discWeight (n + m)
      _ ≤ (m + 1 : ℝ)⁻¹ * (4 * (1 / 2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)) := tsum_discWeight_le m
      _ ≤ (m + 1 : ℝ)⁻¹ * 4 * (1 - t) ^ (1 / 2 : ℝ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le (by norm_num))
          (by positivity)
  have hfind : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ∃ m : ℕ, (∀ n < m, discNode n < t) ∧ (1 / 2 : ℝ) ^ (m + 1) ≤ 1 - t := by
    intro t ht
    classical
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have htend : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 - t :=
      (htend.eventually (ge_mem_nhds h1t)).exists
    refine ⟨Nat.find hex, fun n hn ↦ ?_, Nat.find_spec hex⟩
    have hgt : 1 - t < (1 / 2 : ℝ) ^ (n + 1) := not_le.mp (Nat.find_min hex hn)
    dsimp [discNode]; linarith
  have hcar : IsUnitCarleson (1 / 2) μ := by
    refine ⟨4, hsupp, fun t ht ↦ ?_⟩
    obtain ⟨m, hlt, hlen⟩ := hfind t ht
    have hm_inv : (m + 1 : ℝ)⁻¹ * 4 ≤ 4 := by
      have : (m + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
      linarith
    refine (htail_bound t m ht hlt hlen).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hm_inv (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  have hvan : IsVanishingUnitCarleson (1 / 2) μ := by
    refine ⟨hcar, fun ε hε ↦ ?_⟩
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (4 / ε)
    have hm₀_inv : (m₀ + 1 : ℝ)⁻¹ * 4 ≤ ε := by
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
      have hlt : 4 / ε < (m₀ + 1 : ℝ) := by linarith
      exact ((div_lt_iff₀ hε).mp hlt).le.trans_eq (mul_comm _ _)
    refine ⟨discNode m₀, discNode_mem_Ico m₀, fun t ht ↦ ?_⟩
    have ht0 : t ∈ Set.Ico (0 : ℝ) 1 := ⟨(discNode_mem_Ico m₀).1.trans ht.1, ht.2⟩
    obtain ⟨m, hlt, hlen⟩ := hfind t ht0
    have hm₀_le : m₀ ≤ m := by
      by_contra hlt_m
      have hm_lt : m < m₀ := not_le.mp hlt_m
      have hpow_lt : (1 / 2 : ℝ) ^ (m₀ + 1) < (1 / 2 : ℝ) ^ (m + 1) :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have ht_le : 1 - t ≤ (1 / 2 : ℝ) ^ (m₀ + 1) := by dsimp [discNode] at ht; linarith [ht.1]
      linarith
    have hm_inv : (m + 1 : ℝ)⁻¹ * 4 ≤ ε := by
      have : (m + 1 : ℝ)⁻¹ ≤ (m₀ + 1 : ℝ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        norm_cast; omega
      linarith
    refine (htail_bound t m ht0 hlt hlen).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hm_inv (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  have htop : weightedUnitMeasure μ (-1 / 2) (Set.Ico (0 : ℝ) 1) = ⊤ := by
    rw [weightedUnitMeasure_Ico_apply _ _ le_rfl]
    dsimp only [μ]
    rw [Measure.restrict_sum _ measurableSet_Ico, lintegral_sum_measure]
    have hterm : ∀ n : ℕ,
        ∫⁻ y in Set.Ico (0 : ℝ) 1, ENNReal.ofReal ((1 - y) ^ (-1 / 2 : ℝ))
            ∂(ENNReal.ofReal (discWeight n) • Measure.dirac (discNode n)) =
          ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
      intro n
      rw [Measure.restrict_smul, lintegral_smul_measure,
        Measure.restrict_eq_self_of_ae_mem
          ((ae_dirac_iff measurableSet_Ico).mpr (discNode_mem_Ico n)),
        lintegral_dirac, smul_eq_mul, ← ENNReal.ofReal_mul (discWeight_nonneg n)]
      congr 1
      have h1x : 1 - discNode n = (1 / 2 : ℝ) ^ (n + 1) := by dsimp [discNode]; ring
      have hpow : ((1 / 2 : ℝ) ^ (n + 1)) ^ (-1 / 2 : ℝ) =
          ((1 / 2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_natCast (1 / 2 : ℝ) (n + 1), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rw [h1x, hpow]
      dsimp [discWeight]
      rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    simp_rw [hterm]
    by_contra hne
    have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
      refine summable_of_sum_le
        (c := (∑' n : ℕ, ENNReal.ofReal ((n + 1 : ℝ)⁻¹)).toReal) (fun _ ↦ by positivity) fun s ↦ ?_
      have hs_le : ENNReal.ofReal (∑ n ∈ s, ((n + 1 : ℕ) : ℝ)⁻¹) ≤
          ∑' n : ℕ, ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
        simp only [Nat.cast_add, Nat.cast_one]
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
        exact sum_le_tsum s
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (hs_le.trans (ENNReal.ofReal_toReal hne).ge)
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hsum)
  refine ⟨μ, hsupp, hvan, htop, fun h0 ↦ ?_⟩
  have : IsFiniteMeasure (weightedUnitMeasure μ (-1 / 2)) := h0.isFiniteMeasure
  exact (measure_ne_top (weightedUnitMeasure μ (-1 / 2)) (Set.Ico (0 : ℝ) 1)) htop

end SharpnessWitnesses

end MeasureTheory
