module

public import PaperLib.Analysis.Sobolev.MixedWeakDeriv.BoxPartition
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshBasis

import Mathlib.Analysis.BoxIntegral.Partition.Measure

/-!
# Generalized Vitali Variation and Mixed Weak Derivative `L^p` Bounds

This module defines the canonical `s`-dimensional unit box `QMC.unitBox`, the partition Vitali
sum `QMC.vitaliPartitionSum`, and the generalized Vitali variation of order `2` with parameter `α`
(`QMC.generalizedVitaliVar` in `ℝ≥0∞` and `QMC.generalizedVitaliVarReal` in `ℝ`), proves basic
algebraic, scaling, subadditivity, coordinate-vanishing, and `α`-monotonicity properties, and
establishes the main theorem `QMC.generalizedVitaliVar_le_eLpNorm` bounding the generalized Vitali
variation by the `L^p([0, 1]^s)` norm of the weak mixed first-order derivative `∂^{1:s} f` for
`1 / 2 ≤ α ≤ 1` and `p = 2 / (3 - 2 * α)` (`1 ≤ p ≤ 2`).

## Main declarations

- `QMC.unitBox`, `QMC.boxIcc_unitBox`, `QMC.volume_unitBox_Icc`: canonical unit box `[0, 1]^s`
  and its identification with `QMC.unitCube s`.
- `QMC.vitaliPartitionSumSq`, `QMC.vitaliPartitionSum`, `QMC.vitaliPartitionSum_eq_rpow`,
  `QMC.vitaliPartitionSum_add_le`: partition Vitali variation functionals and Minkowski triangle
  inequality.
- `QMC.generalizedVitaliVar`, `QMC.generalizedVitaliVarReal`, `QMC.generalizedVitaliVar_smul`,
  `QMC.generalizedVitaliVar_add_le`, `QMC.generalizedVitaliVar_eq_zero_of_independent`,
  `QMC.generalizedVitaliVar_mono`: generalized Vitali variation of order `2` and structural API.
- `QMC.generalizedVitaliVar_le_eLpNorm`, `QMC.generalizedVitaliVar_lt_top_of_memLp`,
  `QMC.generalizedVitaliVarReal_le_toReal_eLpNorm`,
  `QMC.generalizedVitaliVarReal_le_integral_rpow`,
  `QMC.generalizedVitaliVar_lp_exponent_le_eLpNorm`: `L^p` upper bounds (`p = 2 / (3 - 2 * α)`,
  `1 / 2 ≤ α ≤ 1`) on the generalized Vitali variation via weak mixed first-order derivatives.
- `QMC.generalizedVitaliVar_kink2D_le_one`, `QMC.quarter_le_generalizedVitaliVarReal_kink2D`,
  `QMC.generalizedVitaliVar_one_kink2D`, `QMC.generalizedVitaliVar_linear1D_eq_top`: non-vacuous
  and sharpness witnesses on `MixedWeakDeriv.kink2D` and the 1D linear coordinate function for
  `1 < α`.
-/

@[expose] public section

open scoped BigOperators ENNReal BoxIntegral
open MeasureTheory Set

namespace QMC

/-! ### Canonical unit box and elementary volume properties -/

/-- Canonical `s`-dimensional unit box `[0, 1]^s` as a `BoxIntegral.Box (Fin s)`. -/
def unitBox (s : ℕ) : BoxIntegral.Box (Fin s) :=
  ⟨0, 1, fun _ ↦ zero_lt_one⟩

lemma unitBox_def (s : ℕ) : unitBox s = ⟨0, 1, fun _ ↦ zero_lt_one⟩ := rfl

@[simp, grind =]
lemma unitBox_lower (s : ℕ) : (unitBox s).lower = 0 := rfl

@[simp, grind =]
lemma unitBox_upper (s : ℕ) : (unitBox s).upper = 1 := rfl

/-- The closed box `Box.Icc (unitBox s)` coincides with `QMC.unitCube s`. -/
@[simp, grind =]
theorem boxIcc_unitBox (s : ℕ) : BoxIntegral.Box.Icc (unitBox s) = unitCube s := by
  rw [BoxIntegral.Box.Icc_eq_pi, unitCube_def]; rfl

/-- The open box `Box.Ioo (unitBox s)` coincides with `MixedWeakDeriv.openBoxPi 0 1`. -/
theorem boxIoo_unitBox (s : ℕ) :
    BoxIntegral.Box.Ioo (unitBox s) = MixedWeakDeriv.openBoxPi 0 1 := by
  rw [← MixedWeakDeriv.openBoxPi_eq_boxIoo]; rfl

/-- Lebesgue measure of `Box.Icc (unitBox s)` equals `1`. -/
theorem volume_unitBox_Icc (s : ℕ) : volume (BoxIntegral.Box.Icc (unitBox s)) = 1 := by
  rw [← MixedWeakDeriv.closedBoxPi_eq_boxIcc, MixedWeakDeriv.volume_closedBoxPi]; simp

/-- Real-valued Lebesgue measure of `Box.Icc (unitBox s)` equals `1`. -/
theorem volume_real_unitBox_Icc (s : ℕ) : volume.real (BoxIntegral.Box.Icc (unitBox s)) = 1 := by
  rw [measureReal_def, volume_unitBox_Icc, ENNReal.toReal_one]

/-- Every `BoxIntegral.Box (Fin s)` has strictly positive real Lebesgue volume. -/
theorem volume_real_boxIcc_pos {s : ℕ} (J : BoxIntegral.Box (Fin s)) :
    0 < volume.real (BoxIntegral.Box.Icc J) := by
  rw [← MixedWeakDeriv.closedBoxPi_eq_boxIcc,
    MixedWeakDeriv.volume_real_closedBoxPi (fun j ↦ (J.lower_lt_upper j).le)]
  exact Finset.prod_pos fun j _ ↦ sub_pos.2 (J.lower_lt_upper j)

/-- Every subbox `J ≤ unitBox s` has real Lebesgue volume at most `1`. -/
theorem volume_real_boxIcc_le_one {s : ℕ} {J : BoxIntegral.Box (Fin s)} (hJ : J ≤ unitBox s) :
    volume.real (BoxIntegral.Box.Icc J) ≤ 1 := by
  rw [← volume_real_unitBox_Icc s]
  exact MeasureTheory.measureReal_mono (BoxIntegral.Box.le_iff_Icc.1 hJ)
    (BoxIntegral.Box.measure_Icc_lt_top (unitBox s) volume).ne

private lemma boxIoo_mono {ι : Type*} {I J : BoxIntegral.Box ι} (h : I ≤ J) :
    BoxIntegral.Box.Ioo I ⊆ BoxIntegral.Box.Ioo J := fun _ hx i hi ↦
  ⟨(BoxIntegral.Box.antitone_lower h i).trans_lt (hx i hi).1,
    (hx i hi).2.trans_le (BoxIntegral.Box.monotone_upper h i)⟩

/-! ### Partition Vitali variation sums -/

/-- Squared generalized Vitali variation sum of `f` over a box prepartition `π` of `[0, 1]^s`
with parameter `α`. -/
noncomputable def vitaliPartitionSumSq {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) : ℝ :=
  ∑ J ∈ π.boxes, volume.real (BoxIntegral.Box.Icc J) *
    (|J.alternatingSum f| / volume.real (BoxIntegral.Box.Icc J) ^ α) ^ 2

lemma vitaliPartitionSumSq_def {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSumSq α f π =
      ∑ J ∈ π.boxes, volume.real (BoxIntegral.Box.Icc J) *
        (|J.alternatingSum f| / volume.real (BoxIntegral.Box.Icc J) ^ α) ^ 2 := rfl

/-- Generalized Vitali variation sum of `f` over a box prepartition `π` of `[0, 1]^s` with
parameter `α`. -/
noncomputable def vitaliPartitionSum {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) : ℝ :=
  Real.sqrt (vitaliPartitionSumSq α f π)

lemma vitaliPartitionSum_def {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSum α f π = Real.sqrt (vitaliPartitionSumSq α f π) := rfl

/-- Exponential `(1 / 2)`-power form of `QMC.vitaliPartitionSum`. -/
theorem vitaliPartitionSum_eq_rpow {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSum α f π =
      (∑ J ∈ π.boxes, volume.real (BoxIntegral.Box.Icc J) *
        (|J.alternatingSum f| / volume.real (BoxIntegral.Box.Icc J) ^ α) ^ 2) ^ (1 / 2 : ℝ) := by
  rw [vitaliPartitionSum_def, vitaliPartitionSumSq_def, Real.sqrt_eq_rpow]

/-- `QMC.vitaliPartitionSumSq` is always nonnegative. -/
theorem vitaliPartitionSumSq_nonneg {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) : 0 ≤ vitaliPartitionSumSq α f π :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- `QMC.vitaliPartitionSum` is always nonnegative. -/
theorem vitaliPartitionSum_nonneg {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) : 0 ≤ vitaliPartitionSum α f π :=
  Real.sqrt_nonneg _

/-- Squaring `QMC.vitaliPartitionSum` recovers `QMC.vitaliPartitionSumSq`. -/
theorem vitaliPartitionSum_sq {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSum α f π ^ 2 = vitaliPartitionSumSq α f π :=
  Real.sq_sqrt (vitaliPartitionSumSq_nonneg α f π)

@[simp, grind =]
theorem vitaliPartitionSumSq_zero {s : ℕ} (α : ℝ) (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSumSq α (0 : (Fin s → ℝ) → ℝ) π = 0 := by simp [vitaliPartitionSumSq_def]

@[simp, grind =]
theorem vitaliPartitionSum_zero {s : ℕ} (α : ℝ) (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSum α (0 : (Fin s → ℝ) → ℝ) π = 0 := by simp [vitaliPartitionSum_def]

@[simp, grind =]
theorem vitaliPartitionSumSq_neg {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSumSq α (-f) π = vitaliPartitionSumSq α f π := by simp [vitaliPartitionSumSq_def]

@[simp, grind =]
theorem vitaliPartitionSum_neg {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSum α (-f) π = vitaliPartitionSum α f π := by simp [vitaliPartitionSum_def]

/-- Scaling behavior of `QMC.vitaliPartitionSumSq` under scalar multiplication. -/
theorem vitaliPartitionSumSq_smul {s : ℕ} (α c : ℝ) (f : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSumSq α (c • f) π = c ^ 2 * vitaliPartitionSumSq α f π := by
  simp only [vitaliPartitionSumSq_def, BoxIntegral.Box.alternatingSum_smul, smul_eq_mul, abs_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hsq : |c| ^ 2 = c ^ 2 := sq_abs c
  calc volume.real (BoxIntegral.Box.Icc J) *
        (|c| * |J.alternatingSum f| / volume.real (BoxIntegral.Box.Icc J) ^ α) ^ 2
      = |c| ^ 2 * (volume.real (BoxIntegral.Box.Icc J) *
          (|J.alternatingSum f| / volume.real (BoxIntegral.Box.Icc J) ^ α) ^ 2) := by ring
    _ = c ^ 2 * (volume.real (BoxIntegral.Box.Icc J) *
          (|J.alternatingSum f| / volume.real (BoxIntegral.Box.Icc J) ^ α) ^ 2) := by rw [hsq]

/-- Scaling behavior of `QMC.vitaliPartitionSum` under scalar multiplication. -/
theorem vitaliPartitionSum_smul {s : ℕ} (α c : ℝ) (f : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSum α (c • f) π = |c| * vitaliPartitionSum α f π := by
  rw [vitaliPartitionSum_def, vitaliPartitionSumSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, vitaliPartitionSum_def]

/-- Minkowski triangle inequality for `QMC.vitaliPartitionSum`. -/
theorem vitaliPartitionSum_add_le {s : ℕ} (α : ℝ) (f g : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSum α (f + g) π ≤ vitaliPartitionSum α f π + vitaliPartitionSum α g π := by
  let a : BoxIntegral.Box (Fin s) → ℝ := fun J ↦
    Real.sqrt (volume.real (BoxIntegral.Box.Icc J)) *
      (|J.alternatingSum f| / volume.real (BoxIntegral.Box.Icc J) ^ α)
  let b : BoxIntegral.Box (Fin s) → ℝ := fun J ↦
    Real.sqrt (volume.real (BoxIntegral.Box.Icc J)) *
      (|J.alternatingSum g| / volume.real (BoxIntegral.Box.Icc J) ^ α)
  have ha_nonneg : ∀ J, 0 ≤ a J := fun J ↦
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have hb_nonneg : ∀ J, 0 ≤ b J := fun J ↦
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have ha2 : ∀ J ∈ π.boxes,
      a J ^ 2 = volume.real (BoxIntegral.Box.Icc J) *
        (|J.alternatingSum f| / volume.real (BoxIntegral.Box.Icc J) ^ α) ^ 2 := fun J _ ↦ by
    change (Real.sqrt (volume.real (BoxIntegral.Box.Icc J)) * _) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (volume_real_boxIcc_pos J).le]
  have hb2 : ∀ J ∈ π.boxes,
      b J ^ 2 = volume.real (BoxIntegral.Box.Icc J) *
        (|J.alternatingSum g| / volume.real (BoxIntegral.Box.Icc J) ^ α) ^ 2 := fun J _ ↦ by
    change (Real.sqrt (volume.real (BoxIntegral.Box.Icc J)) * _) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (volume_real_boxIcc_pos J).le]
  have hterm : ∀ J ∈ π.boxes,
      volume.real (BoxIntegral.Box.Icc J) *
          (|J.alternatingSum (f + g)| / volume.real (BoxIntegral.Box.Icc J) ^ α) ^ 2 ≤
        (a J + b J) ^ 2 := fun J _ ↦ by
    have hv := volume_real_boxIcc_pos J
    have hvα := Real.rpow_pos_of_pos hv α
    have hdiv :
        |J.alternatingSum (f + g)| / volume.real (BoxIntegral.Box.Icc J) ^ α ≤
          |J.alternatingSum f| / volume.real (BoxIntegral.Box.Icc J) ^ α +
            |J.alternatingSum g| / volume.real (BoxIntegral.Box.Icc J) ^ α := by
      rw [← add_div, BoxIntegral.Box.alternatingSum_add]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) hvα.le
    have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hvα.le) hdiv 2
    refine (mul_le_mul_of_nonneg_left hsq hv.le).trans_eq ?_
    conv_lhs => lhs; rw [← Real.sq_sqrt hv.le]
    ring
  have hsumA : ∑ J ∈ π.boxes, a J ^ 2 = vitaliPartitionSumSq α f π :=
    (Finset.sum_congr rfl ha2).trans rfl
  have hsumB : ∑ J ∈ π.boxes, b J ^ 2 = vitaliPartitionSumSq α g π :=
    (Finset.sum_congr rfl hb2).trans rfl
  have hcs : (∑ J ∈ π.boxes, a J * b J) ^ 2 ≤
      vitaliPartitionSumSq α f π * vitaliPartitionSumSq α g π := by
    rw [← hsumA, ← hsumB]
    exact Finset.sum_mul_sq_le_sq_mul_sq π.boxes a b
  have hab_nonneg : 0 ≤ ∑ J ∈ π.boxes, a J * b J :=
    Finset.sum_nonneg fun J _ ↦ mul_nonneg (ha_nonneg J) (hb_nonneg J)
  have hcs_sqrt :
      ∑ J ∈ π.boxes, a J * b J ≤ vitaliPartitionSum α f π * vitaliPartitionSum α g π := by
    rw [← Real.sqrt_sq hab_nonneg]
    exact (Real.sqrt_le_sqrt hcs).trans_eq (Real.sqrt_mul (vitaliPartitionSumSq_nonneg α f π) _)
  have hsq_le :
      vitaliPartitionSumSq α (f + g) π ≤
        (vitaliPartitionSum α f π + vitaliPartitionSum α g π) ^ 2 := by
    calc vitaliPartitionSumSq α (f + g) π
        ≤ ∑ J ∈ π.boxes, (a J + b J) ^ 2 := Finset.sum_le_sum hterm
      _ = (∑ J ∈ π.boxes, a J ^ 2) + 2 * (∑ J ∈ π.boxes, a J * b J) +
            (∑ J ∈ π.boxes, b J ^ 2) := by
          simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (vitaliPartitionSum α f π + vitaliPartitionSum α g π) ^ 2 := by
          rw [hsumA, hsumB, ← vitaliPartitionSum_sq α f π, ← vitaliPartitionSum_sq α g π] at *
          linarith [show (vitaliPartitionSum α f π + vitaliPartitionSum α g π) ^ 2 =
            vitaliPartitionSum α f π ^ 2 +
              2 * (vitaliPartitionSum α f π * vitaliPartitionSum α g π) +
              vitaliPartitionSum α g π ^ 2 by ring]
  rw [vitaliPartitionSum_def]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq
    (Real.sqrt_sq (add_nonneg (vitaliPartitionSum_nonneg α f π)
      (vitaliPartitionSum_nonneg α g π)))

/-- `QMC.vitaliPartitionSum` vanishes on any function independent of at least one coordinate. -/
theorem vitaliPartitionSum_eq_zero_of_independent {s : ℕ} (α : ℝ) {f : (Fin s → ℝ) → ℝ}
    (i : Fin s) (hind : ∀ x y, (∀ j ≠ i, x j = y j) → f x = f y)
    (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSum α f π = 0 := by
  have hsq : vitaliPartitionSumSq α f π = 0 := by
    rw [vitaliPartitionSumSq_def]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    rw [BoxIntegral.Box.alternatingSum_def,
      MixedWeakDeriv.alternatingSum_eq_zero_of_independent J.lower J.upper i hind]
    simp
  rw [vitaliPartitionSum_def, hsq, Real.sqrt_zero]

/-- Monotonicity of `QMC.vitaliPartitionSum` in the parameter `α`: on subboxes of `[0, 1]^s`
(whose volume is at most `1`), larger `α` yields larger partition sums. -/
theorem vitaliPartitionSum_mono {s : ℕ} {α β : ℝ} (hαβ : α ≤ β) (f : (Fin s → ℝ) → ℝ)
    (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSum α f π ≤ vitaliPartitionSum β f π := by
  rw [vitaliPartitionSum_def, vitaliPartitionSum_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun J hJ ↦ ?_)
  have hv := volume_real_boxIcc_pos J
  have hpow := Real.rpow_le_rpow_of_exponent_ge hv (volume_real_boxIcc_le_one (π.le_of_mem hJ)) hαβ
  have hdiv := div_le_div_of_nonneg_left (abs_nonneg (J.alternatingSum f))
    (Real.rpow_pos_of_pos hv β) hpow
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hv.le α)) hdiv 2) hv.le

/-- Evaluation of `QMC.vitaliPartitionSumSq` on the trivial single-box partition `⊤`. -/
theorem vitaliPartitionSumSq_top {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) :
    vitaliPartitionSumSq α f (⊤ : BoxIntegral.Prepartition (unitBox s)) =
      |(unitBox s).alternatingSum f| ^ 2 := by
  rw [vitaliPartitionSumSq_def, BoxIntegral.Prepartition.top_boxes, Finset.sum_singleton,
    volume_real_unitBox_Icc, Real.one_rpow, div_one, one_mul]

/-- Evaluation of `QMC.vitaliPartitionSum` on the trivial single-box partition `⊤`. -/
theorem vitaliPartitionSum_top {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) :
    vitaliPartitionSum α f (⊤ : BoxIntegral.Prepartition (unitBox s)) =
      |(unitBox s).alternatingSum f| := by
  rw [vitaliPartitionSum_def, vitaliPartitionSumSq_top, Real.sqrt_sq (abs_nonneg _)]

/-- Congruence of `QMC.vitaliPartitionSum` for functions agreeing on `unitCube s`. -/
theorem vitaliPartitionSum_congr {s : ℕ} (α : ℝ) {f f' : (Fin s → ℝ) → ℝ}
    (h : ∀ x ∈ unitCube s, f x = f' x) (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSum α f π = vitaliPartitionSum α f' π := by
  have hsq : vitaliPartitionSumSq α f π = vitaliPartitionSumSq α f' π := by
    rw [vitaliPartitionSumSq_def, vitaliPartitionSumSq_def]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have halt : J.alternatingSum f = J.alternatingSum f' := by
      rw [BoxIntegral.Box.alternatingSum_def, BoxIntegral.Box.alternatingSum_def,
        MixedWeakDeriv.alternatingSum_def, MixedWeakDeriv.alternatingSum_def]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hmem : MixedWeakDeriv.boxCorner J.lower J.upper u ∈ unitCube s := by
        rw [← boxIcc_unitBox]
        refine BoxIntegral.Box.le_iff_Icc.1 (π.le_of_mem hJ) ?_
        rw [← MixedWeakDeriv.closedBoxPi_eq_boxIcc]
        exact MixedWeakDeriv.boxCorner_mem_closedBoxPi (fun j ↦ (J.lower_lt_upper j).le) u
      rw [h _ hmem]
    rw [halt]
  rw [vitaliPartitionSum_def, vitaliPartitionSum_def, hsq]

/-! ### Generalized Vitali variation of order 2 -/

/-- Generalized Vitali variation of order `2` with parameter `α` on `[0, 1]^s` in `ℝ≥0∞`,
defined as the supremum of `ENNReal.ofReal (vitaliPartitionSum α f π)` over all finite
axis-parallel box partitions `π` of `unitBox s`. -/
noncomputable def generalizedVitaliVar {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (π : { π : BoxIntegral.Prepartition (unitBox s) // π.IsPartition }),
    ENNReal.ofReal (vitaliPartitionSum α f π.1)

lemma generalizedVitaliVar_def {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) :
    generalizedVitaliVar α f =
      ⨆ (π : { π : BoxIntegral.Prepartition (unitBox s) // π.IsPartition }),
        ENNReal.ofReal (vitaliPartitionSum α f π.1) := rfl

/-- Real-valued generalized Vitali variation of order `2` with parameter `α` on `[0, 1]^s`,
defined as `(generalizedVitaliVar α f).toReal` (returning `0` when unbounded). -/
noncomputable def generalizedVitaliVarReal {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) : ℝ :=
  (generalizedVitaliVar α f).toReal

lemma generalizedVitaliVarReal_def {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) :
    generalizedVitaliVarReal α f = (generalizedVitaliVar α f).toReal := rfl

/-- `QMC.generalizedVitaliVarReal` is always nonnegative. -/
theorem generalizedVitaliVarReal_nonneg {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) :
    0 ≤ generalizedVitaliVarReal α f :=
  ENNReal.toReal_nonneg

/-- Every partition Vitali sum is bounded above by `QMC.generalizedVitaliVar`. -/
theorem le_generalizedVitaliVar {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ)
    {π : BoxIntegral.Prepartition (unitBox s)} (hπ : π.IsPartition) :
    ENNReal.ofReal (vitaliPartitionSum α f π) ≤ generalizedVitaliVar α f :=
  le_iSup (fun p : { π : BoxIntegral.Prepartition (unitBox s) // π.IsPartition } ↦
    ENNReal.ofReal (vitaliPartitionSum α f p.1)) ⟨π, hπ⟩

/-- When `QMC.generalizedVitaliVar α f` is finite, every partition Vitali sum is bounded above by
`QMC.generalizedVitaliVarReal α f`. -/
theorem vitaliPartitionSum_le_generalizedVitaliVarReal {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ)
    (hf : generalizedVitaliVar α f ≠ ∞) {π : BoxIntegral.Prepartition (unitBox s)}
    (hπ : π.IsPartition) :
    vitaliPartitionSum α f π ≤ generalizedVitaliVarReal α f := by
  have h := ENNReal.toReal_mono hf (le_generalizedVitaliVar α f hπ)
  rwa [ENNReal.toReal_ofReal (vitaliPartitionSum_nonneg α f π)] at h

/-- Lower bound from the trivial partition `⊤`: `|(unitBox s).alternatingSum f|` is bounded by
`QMC.generalizedVitaliVar α f`. -/
theorem abs_alternatingSum_unitBox_le_generalizedVitaliVar {s : ℕ} (α : ℝ)
    (f : (Fin s → ℝ) → ℝ) :
    ENNReal.ofReal |(unitBox s).alternatingSum f| ≤ generalizedVitaliVar α f := by
  rw [← vitaliPartitionSum_top α f]
  exact le_generalizedVitaliVar α f (BoxIntegral.Prepartition.isPartitionTop (unitBox s))

/-- Real-valued lower bound from the trivial partition `⊤` when `QMC.generalizedVitaliVar α f` is
finite. -/
theorem abs_alternatingSum_unitBox_le_generalizedVitaliVarReal {s : ℕ} (α : ℝ)
    (f : (Fin s → ℝ) → ℝ) (hf : generalizedVitaliVar α f ≠ ∞) :
    |(unitBox s).alternatingSum f| ≤ generalizedVitaliVarReal α f := by
  rw [← vitaliPartitionSum_top α f]
  exact vitaliPartitionSum_le_generalizedVitaliVarReal α f hf
    (BoxIntegral.Prepartition.isPartitionTop (unitBox s))

/-- Universal characterization of upper bounds on `QMC.generalizedVitaliVar`. -/
theorem generalizedVitaliVar_le_iff {s : ℕ} {α : ℝ} {f : (Fin s → ℝ) → ℝ} {c : ℝ≥0∞} :
    generalizedVitaliVar α f ≤ c ↔
      ∀ π : BoxIntegral.Prepartition (unitBox s), π.IsPartition →
        ENNReal.ofReal (vitaliPartitionSum α f π) ≤ c := by
  rw [generalizedVitaliVar_def, iSup_le_iff]
  exact ⟨fun h π hπ ↦ h ⟨π, hπ⟩, fun h ⟨π, hπ⟩ ↦ h π hπ⟩

/-- Upper bound on `QMC.generalizedVitaliVar` from a uniform real bound over all partitions. -/
theorem generalizedVitaliVar_le_ofReal {s : ℕ} {α C : ℝ} {f : (Fin s → ℝ) → ℝ}
    (h : ∀ π : BoxIntegral.Prepartition (unitBox s), π.IsPartition →
      vitaliPartitionSum α f π ≤ C) :
    generalizedVitaliVar α f ≤ ENNReal.ofReal C :=
  generalizedVitaliVar_le_iff.2 fun π hπ ↦ ENNReal.ofReal_le_ofReal (h π hπ)

/-- Upper bound on `QMC.generalizedVitaliVarReal` from a uniform nonnegative real bound over all
partitions. -/
theorem generalizedVitaliVarReal_le {s : ℕ} {α C : ℝ} {f : (Fin s → ℝ) → ℝ} (hC : 0 ≤ C)
    (h : ∀ π : BoxIntegral.Prepartition (unitBox s), π.IsPartition →
      vitaliPartitionSum α f π ≤ C) :
    generalizedVitaliVarReal α f ≤ C := by
  have hle := generalizedVitaliVar_le_ofReal h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hC] at hreal

/-- When finite, `QMC.generalizedVitaliVarReal α f` equals the real `sSup` of
`QMC.vitaliPartitionSum α f π` over all finite partitions `π` of `unitBox s`. -/
theorem generalizedVitaliVarReal_eq_sSup {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ)
    (hf : generalizedVitaliVar α f ≠ ∞) :
    generalizedVitaliVarReal α f =
      sSup (Set.range fun π : { π : BoxIntegral.Prepartition (unitBox s) // π.IsPartition } ↦
        vitaliPartitionSum α f π.1) := by
  let S := Set.range fun π : { π : BoxIntegral.Prepartition (unitBox s) // π.IsPartition } ↦
    vitaliPartitionSum α f π.1
  have hne : S.Nonempty :=
    ⟨vitaliPartitionSum α f ⊤, ⟨⊤, BoxIntegral.Prepartition.isPartitionTop (unitBox s)⟩, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨generalizedVitaliVarReal α f, ?_⟩
    rintro _ ⟨⟨π, hπ⟩, rfl⟩
    exact vitaliPartitionSum_le_generalizedVitaliVarReal α f hf hπ
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨⟨π, hπ⟩, hEq⟩ ↦ ?_)
  · exact generalizedVitaliVarReal_le (le_csSup_of_le hbdd
      ⟨⟨⊤, BoxIntegral.Prepartition.isPartitionTop (unitBox s)⟩, rfl⟩
      (vitaliPartitionSum_nonneg α f ⊤)) fun π hπ ↦ le_csSup hbdd ⟨⟨π, hπ⟩, rfl⟩
  · rw [← hEq]
    exact vitaliPartitionSum_le_generalizedVitaliVarReal α f hf hπ

@[simp, grind =]
theorem generalizedVitaliVar_zero (s : ℕ) (α : ℝ) :
    generalizedVitaliVar (s := s) α 0 = 0 := by simp [generalizedVitaliVar_def]

@[simp, grind =]
theorem generalizedVitaliVarReal_zero (s : ℕ) (α : ℝ) :
    generalizedVitaliVarReal (s := s) α 0 = 0 := by simp [generalizedVitaliVarReal_def]

@[simp, grind =]
theorem generalizedVitaliVar_neg {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) :
    generalizedVitaliVar α (-f) = generalizedVitaliVar α f := by simp [generalizedVitaliVar_def]

@[simp, grind =]
theorem generalizedVitaliVarReal_neg {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) :
    generalizedVitaliVarReal α (-f) = generalizedVitaliVarReal α f := by
  simp [generalizedVitaliVarReal_def]

/-- Positive homogeneity of `QMC.generalizedVitaliVar` under scalar multiplication. -/
theorem generalizedVitaliVar_smul {s : ℕ} (α c : ℝ) (f : (Fin s → ℝ) → ℝ) :
    generalizedVitaliVar α (c • f) = ENNReal.ofReal |c| * generalizedVitaliVar α f := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : ENNReal.ofReal |c| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact abs_pos.2 hc
    rw [generalizedVitaliVar_def, generalizedVitaliVar_def, ENNReal.mul_iSup]
    exact iSup_congr fun π ↦ by rw [vitaliPartitionSum_smul, ENNReal.ofReal_mul (abs_nonneg c)]

/-- Positive homogeneity of `QMC.generalizedVitaliVarReal` under scalar multiplication. -/
theorem generalizedVitaliVarReal_smul {s : ℕ} (α c : ℝ) (f : (Fin s → ℝ) → ℝ) :
    generalizedVitaliVarReal α (c • f) = |c| * generalizedVitaliVarReal α f := by
  rw [generalizedVitaliVarReal_def, generalizedVitaliVar_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), generalizedVitaliVarReal_def]

/-- Triangle inequality for `QMC.generalizedVitaliVar`. -/
theorem generalizedVitaliVar_add_le {s : ℕ} (α : ℝ) (f g : (Fin s → ℝ) → ℝ) :
    generalizedVitaliVar α (f + g) ≤ generalizedVitaliVar α f + generalizedVitaliVar α g := by
  refine generalizedVitaliVar_le_iff.2 fun π hπ ↦ ?_
  calc ENNReal.ofReal (vitaliPartitionSum α (f + g) π)
      ≤ ENNReal.ofReal (vitaliPartitionSum α f π + vitaliPartitionSum α g π) :=
        ENNReal.ofReal_le_ofReal (vitaliPartitionSum_add_le α f g π)
    _ = ENNReal.ofReal (vitaliPartitionSum α f π) + ENNReal.ofReal (vitaliPartitionSum α g π) :=
        ENNReal.ofReal_add (vitaliPartitionSum_nonneg α f π) (vitaliPartitionSum_nonneg α g π)
    _ ≤ generalizedVitaliVar α f + generalizedVitaliVar α g :=
        add_le_add (le_generalizedVitaliVar α f hπ) (le_generalizedVitaliVar α g hπ)

/-- Triangle inequality for `QMC.generalizedVitaliVarReal` when both variations are finite. -/
theorem generalizedVitaliVarReal_add_le {s : ℕ} (α : ℝ) {f g : (Fin s → ℝ) → ℝ}
    (hf : generalizedVitaliVar α f ≠ ∞) (hg : generalizedVitaliVar α g ≠ ∞) :
    generalizedVitaliVarReal α (f + g) ≤
      generalizedVitaliVarReal α f + generalizedVitaliVarReal α g := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf, hg⟩) (generalizedVitaliVar_add_le α f g)
  rwa [ENNReal.toReal_add hf hg] at h

/-- `QMC.generalizedVitaliVar` vanishes on functions independent of at least one coordinate. -/
theorem generalizedVitaliVar_eq_zero_of_independent {s : ℕ} (α : ℝ) {f : (Fin s → ℝ) → ℝ}
    (i : Fin s) (hind : ∀ x y, (∀ j ≠ i, x j = y j) → f x = f y) :
    generalizedVitaliVar α f = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact generalizedVitaliVar_le_iff.2 fun π _ ↦ by
    rw [vitaliPartitionSum_eq_zero_of_independent α i hind π, ENNReal.ofReal_zero]

/-- `QMC.generalizedVitaliVarReal` vanishes on functions independent of at least one coordinate. -/
theorem generalizedVitaliVarReal_eq_zero_of_independent {s : ℕ} (α : ℝ) {f : (Fin s → ℝ) → ℝ}
    (i : Fin s) (hind : ∀ x y, (∀ j ≠ i, x j = y j) → f x = f y) :
    generalizedVitaliVarReal α f = 0 := by
  rw [generalizedVitaliVarReal_def, generalizedVitaliVar_eq_zero_of_independent α i hind,
    ENNReal.toReal_zero]

/-- In positive dimension `0 < s`, every constant function has zero generalized Vitali
variation. -/
theorem generalizedVitaliVar_const {s : ℕ} (hs : 0 < s) (α c : ℝ) :
    generalizedVitaliVar α (fun _ : Fin s → ℝ ↦ c) = 0 :=
  generalizedVitaliVar_eq_zero_of_independent α ⟨0, hs⟩ fun _ _ _ ↦ rfl

/-- In positive dimension `0 < s`, every constant function has zero real generalized Vitali
variation. -/
theorem generalizedVitaliVarReal_const {s : ℕ} (hs : 0 < s) (α c : ℝ) :
    generalizedVitaliVarReal α (fun _ : Fin s → ℝ ↦ c) = 0 :=
  generalizedVitaliVarReal_eq_zero_of_independent α ⟨0, hs⟩ fun _ _ _ ↦ rfl

/-- Monotonicity of `QMC.generalizedVitaliVar` in the parameter `α`. -/
theorem generalizedVitaliVar_mono {s : ℕ} {α β : ℝ} (hαβ : α ≤ β) (f : (Fin s → ℝ) → ℝ) :
    generalizedVitaliVar α f ≤ generalizedVitaliVar β f :=
  generalizedVitaliVar_le_iff.2 fun π hπ ↦
    (ENNReal.ofReal_le_ofReal (vitaliPartitionSum_mono hαβ f π)).trans
      (le_generalizedVitaliVar β f hπ)

/-- Monotonicity of `QMC.generalizedVitaliVarReal` in `α` when `QMC.generalizedVitaliVar β f` is
finite. -/
theorem generalizedVitaliVarReal_mono {s : ℕ} {α β : ℝ} (hαβ : α ≤ β) {f : (Fin s → ℝ) → ℝ}
    (hf : generalizedVitaliVar β f ≠ ∞) :
    generalizedVitaliVarReal α f ≤ generalizedVitaliVarReal β f :=
  ENNReal.toReal_mono hf (generalizedVitaliVar_mono hαβ f)

/-- Congruence of `QMC.generalizedVitaliVar` for functions agreeing on `QMC.unitCube s`. -/
theorem generalizedVitaliVar_congr {s : ℕ} (α : ℝ) {f f' : (Fin s → ℝ) → ℝ}
    (h : ∀ x ∈ unitCube s, f x = f' x) :
    generalizedVitaliVar α f = generalizedVitaliVar α f' := by
  rw [generalizedVitaliVar_def, generalizedVitaliVar_def]
  exact iSup_congr fun π ↦ by rw [vitaliPartitionSum_congr α h π.1]

/-- Congruence of `QMC.generalizedVitaliVarReal` for functions agreeing on `QMC.unitCube s`. -/
theorem generalizedVitaliVarReal_congr {s : ℕ} (α : ℝ) {f f' : (Fin s → ℝ) → ℝ}
    (h : ∀ x ∈ unitCube s, f x = f' x) :
    generalizedVitaliVarReal α f = generalizedVitaliVarReal α f' := by
  rw [generalizedVitaliVarReal_def, generalizedVitaliVarReal_def, generalizedVitaliVar_congr α h]

/-! ### `L^p` upper bound via weak mixed first-order derivatives -/

private lemma box_vitaliTerm_le_eLpNorm_sq {s : ℕ} {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1)
    {J : BoxIntegral.Box (Fin s)} (hJ : J ≤ unitBox s) {f g : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (unitCube s))
    (hweak : MixedWeakDeriv.HasWeakMixedDerivOn volume
      ⟨BoxIntegral.Box.Ioo (unitBox s), (unitBox s).isOpen_Ioo⟩ f g Finset.univ)
    (hg : MemLp g (ENNReal.ofReal (2 / (3 - 2 * α))) (volume.restrict (unitCube s))) :
    volume.real (BoxIntegral.Box.Icc J) *
        (|J.alternatingSum f| / volume.real (BoxIntegral.Box.Icc J) ^ α) ^ 2 ≤
      (eLpNorm g (ENNReal.ofReal (2 / (3 - 2 * α)))
        (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ (2 : ℝ) := by
  set p : ℝ := 2 / (3 - 2 * α)
  have hp_ge1 : 1 ≤ p := (one_le_div (by linarith)).2 (by linarith)
  have hp_nonneg : 0 ≤ p := by linarith
  have hp_ge1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp_ge1
  have hIcc_sub : BoxIntegral.Box.Icc J ⊆ unitCube s := by
    rw [← boxIcc_unitBox]; exact BoxIntegral.Box.le_iff_Icc.1 hJ
  have hbox := MixedWeakDeriv.norm_alternatingSum_box_le_eLpNorm J (hf.mono hIcc_sub)
    (hweak.mono (boxIoo_mono hJ)) hp_ge1_enn
    (hg.mono_measure (Measure.restrict_mono hIcc_sub le_rfl))
  rw [← BoxIntegral.Box.alternatingSum_def, Real.norm_eq_abs, ENNReal.toReal_ofReal hp_nonneg]
    at hbox
  set v : ℝ := volume.real (BoxIntegral.Box.Icc J)
  have hv_pos : 0 < v := volume_real_boxIcc_pos J
  have hvα_pos : 0 < v ^ α := Real.rpow_pos_of_pos hv_pos α
  set E : ℝ := (eLpNorm g (ENNReal.ofReal p) (volume.restrict (BoxIntegral.Box.Icc J))).toReal
  have hdiv : |J.alternatingSum f| / v ^ α ≤ E * v ^ (1 - 1 / p - α) := by
    calc |J.alternatingSum f| / v ^ α
        ≤ (E * v ^ (1 - 1 / p)) / v ^ α := div_le_div_of_nonneg_right hbox hvα_pos.le
      _ = E * (v ^ (1 - 1 / p) / v ^ α) := by ring
      _ = E * v ^ (1 - 1 / p - α) := by rw [← Real.rpow_sub hv_pos]
  have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hvα_pos.le) hdiv 2
  have hexp0 : 1 + (1 - 1 / p - α) * 2 = 0 := by
    have hp_eq : 1 / p = (3 - 2 * α) / 2 := by dsimp only [p]; rw [one_div_div]
    rw [hp_eq]; ring
  have hv_cancel : v * (v ^ (1 - 1 / p - α)) ^ 2 = 1 := by
    calc v * (v ^ (1 - 1 / p - α)) ^ 2
        = v ^ (1 : ℝ) * (v ^ (1 - 1 / p - α)) ^ (2 : ℝ) := by simp
      _ = v ^ (1 : ℝ) * v ^ ((1 - 1 / p - α) * 2) := by rw [← Real.rpow_mul hv_pos.le]
      _ = v ^ (1 + (1 - 1 / p - α) * 2) := by rw [← Real.rpow_add hv_pos]
      _ = 1 := by rw [hexp0, Real.rpow_zero]
  calc v * (|J.alternatingSum f| / v ^ α) ^ 2
      ≤ v * (E * v ^ (1 - 1 / p - α)) ^ 2 := mul_le_mul_of_nonneg_left hsq hv_pos.le
    _ = E ^ 2 * (v * (v ^ (1 - 1 / p - α)) ^ 2) := by ring
    _ = E ^ (2 : ℝ) := by rw [hv_cancel, mul_one]; simp

/-- Partition-level `L^p` bound for `QMC.vitaliPartitionSum` when `1 / 2 ≤ α ≤ 1` and
`p = 2 / (3 - 2 * α)`. -/
theorem vitaliPartitionSum_le_toReal_eLpNorm {s : ℕ} {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1)
    {f g : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    (hweak : MixedWeakDeriv.HasWeakMixedDerivOn volume
      ⟨BoxIntegral.Box.Ioo (unitBox s), (unitBox s).isOpen_Ioo⟩ f g Finset.univ)
    (hg : MemLp g (ENNReal.ofReal (2 / (3 - 2 * α))) (volume.restrict (unitCube s)))
    {π : BoxIntegral.Prepartition (unitBox s)} (hπ : π.IsPartition) :
    vitaliPartitionSum α f π ≤
      (eLpNorm g (ENNReal.ofReal (2 / (3 - 2 * α))) (volume.restrict (unitCube s))).toReal := by
  set p : ℝ := 2 / (3 - 2 * α)
  have hp_pos : 0 < p := div_pos zero_lt_two (by linarith)
  have hp_le2 : p ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hp0 : ENNReal.ofReal p ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hp_pos
  have hp2 : ENNReal.ofReal p ≤ 2 := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp_le2
  have hg_box : MemLp g (ENNReal.ofReal p) (volume.restrict (BoxIntegral.Box.Icc (unitBox s))) := by
    simpa only [boxIcc_unitBox] using hg
  have hsum_sq :
      vitaliPartitionSumSq α f π ≤
        (eLpNorm g (ENNReal.ofReal p) (volume.restrict (unitCube s))).toReal ^ 2 := by
    calc vitaliPartitionSumSq α f π
        ≤ ∑ J ∈ π.boxes, (eLpNorm g (ENNReal.ofReal p)
            (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ (2 : ℝ) := by
          rw [vitaliPartitionSumSq_def]
          exact Finset.sum_le_sum fun J hJ ↦
            box_vitaliTerm_le_eLpNorm_sq hα_lo hα_hi (π.le_of_mem hJ) hf hweak hg
      _ ≤ (eLpNorm g (ENNReal.ofReal p)
            (volume.restrict (BoxIntegral.Box.Icc (unitBox s)))).toReal ^ (2 : ℝ) :=
          MixedWeakDeriv.sum_toReal_eLpNorm_sq_le hπ hp0 hp2 hg_box
      _ = (eLpNorm g (ENNReal.ofReal p) (volume.restrict (unitCube s))).toReal ^ 2 := by
          simp [boxIcc_unitBox]
  rw [vitaliPartitionSum_def]
  exact (Real.sqrt_le_sqrt hsum_sq).trans_eq (Real.sqrt_sq ENNReal.toReal_nonneg)

/-- **Main bound in `ℝ≥0∞`:** for `1 / 2 ≤ α ≤ 1` and `p = 2 / (3 - 2 * α)` (`1 ≤ p ≤ 2`), the
generalized Vitali variation `QMC.generalizedVitaliVar α f` of a continuous function `f` on
`[0, 1]^s` is bounded above by the `L^p([0, 1]^s)` seminorm of its weak mixed first-order
derivative `g = ∂^{1:s} f`. -/
theorem generalizedVitaliVar_le_eLpNorm {s : ℕ} {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1)
    {f g : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    (hweak : MixedWeakDeriv.HasWeakMixedDerivOn volume
      ⟨BoxIntegral.Box.Ioo (unitBox s), (unitBox s).isOpen_Ioo⟩ f g Finset.univ) :
    generalizedVitaliVar α f ≤
      eLpNorm g (ENNReal.ofReal (2 / (3 - 2 * α))) (volume.restrict (unitCube s)) := by
  set q := ENNReal.ofReal (2 / (3 - 2 * α))
  rcases eq_or_ne (eLpNorm g q (volume.restrict (unitCube s))) ∞ with htop | hfin
  · rw [htop]; exact le_top
  · have hg : MemLp g q (volume.restrict (unitCube s)) := lt_top_iff_ne_top.2 hfin
    calc generalizedVitaliVar α f
        ≤ ENNReal.ofReal (eLpNorm g q (volume.restrict (unitCube s))).toReal :=
          generalizedVitaliVar_le_ofReal fun π hπ ↦
            vitaliPartitionSum_le_toReal_eLpNorm hα_lo hα_hi hf hweak hg hπ
      _ = eLpNorm g q (volume.restrict (unitCube s)) := ENNReal.ofReal_toReal hfin

/-- Finiteness of `QMC.generalizedVitaliVar α f` when `1 / 2 ≤ α ≤ 1` and the weak mixed
first-order derivative belongs to `L^p([0, 1]^s)` for `p = 2 / (3 - 2 * α)`. -/
theorem generalizedVitaliVar_lt_top_of_memLp {s : ℕ} {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1)
    {f g : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    (hweak : MixedWeakDeriv.HasWeakMixedDerivOn volume
      ⟨BoxIntegral.Box.Ioo (unitBox s), (unitBox s).isOpen_Ioo⟩ f g Finset.univ)
    (hg : MemLp g (ENNReal.ofReal (2 / (3 - 2 * α))) (volume.restrict (unitCube s))) :
    generalizedVitaliVar α f < ∞ :=
  (generalizedVitaliVar_le_eLpNorm hα_lo hα_hi hf hweak).trans_lt hg.eLpNorm_lt_top

/-- **Main bound in `ℝ` (`eLpNorm` form):** for `1 / 2 ≤ α ≤ 1` and `p = 2 / (3 - 2 * α)`,
`QMC.generalizedVitaliVarReal α f` is bounded by
`(eLpNorm g (ENNReal.ofReal p) (volume.restrict (unitCube s))).toReal`. -/
theorem generalizedVitaliVarReal_le_toReal_eLpNorm {s : ℕ} {α : ℝ} (hα_lo : 1 / 2 ≤ α)
    (hα_hi : α ≤ 1) {f g : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    (hweak : MixedWeakDeriv.HasWeakMixedDerivOn volume
      ⟨BoxIntegral.Box.Ioo (unitBox s), (unitBox s).isOpen_Ioo⟩ f g Finset.univ)
    (hg : MemLp g (ENNReal.ofReal (2 / (3 - 2 * α))) (volume.restrict (unitCube s))) :
    generalizedVitaliVarReal α f ≤
      (eLpNorm g (ENNReal.ofReal (2 / (3 - 2 * α))) (volume.restrict (unitCube s))).toReal :=
  ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (generalizedVitaliVar_le_eLpNorm hα_lo hα_hi hf hweak)

/-- **Main bound in `ℝ` (`L^p` integral form):** for `1 / 2 ≤ α ≤ 1` and `p = 2 / (3 - 2 * α)`,
`QMC.generalizedVitaliVarReal α f ≤ (∫ x in unitCube s, |g x| ^ p ∂volume) ^ (1 / p)`. -/
theorem generalizedVitaliVarReal_le_integral_rpow {s : ℕ} {α : ℝ} (hα_lo : 1 / 2 ≤ α)
    (hα_hi : α ≤ 1) {f g : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    (hweak : MixedWeakDeriv.HasWeakMixedDerivOn volume
      ⟨BoxIntegral.Box.Ioo (unitBox s), (unitBox s).isOpen_Ioo⟩ f g Finset.univ)
    (hg : MemLp g (ENNReal.ofReal (2 / (3 - 2 * α))) (volume.restrict (unitCube s))) :
    generalizedVitaliVarReal α f ≤
      (∫ x in unitCube s, |g x| ^ (2 / (3 - 2 * α)) ∂volume) ^ (1 / (2 / (3 - 2 * α))) := by
  set p : ℝ := 2 / (3 - 2 * α)
  have hp_pos : 0 < p := div_pos zero_lt_two (by linarith)
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hp_pos
  have heLp :
      (eLpNorm g (ENNReal.ofReal p) (volume.restrict (unitCube s))).toReal =
        (∫ x in unitCube s, |g x| ^ p ∂volume) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.toReal_rpow]
    have hlint :
        ∫⁻ x in unitCube s, ‖g x‖ₑ ^ p ∂volume =
          ∫⁻ x in unitCube s, ENNReal.ofReal (|g x| ^ p) ∂volume :=
      lintegral_congr fun x ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
          hp_pos.le]
    rw [hlint, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      ((Real.continuous_rpow_const (q := p) hp_pos.le).comp_aestronglyMeasurable
        hg.aestronglyMeasurable.norm)]
  rw [← heLp]
  exact generalizedVitaliVarReal_le_toReal_eLpNorm hα_lo hα_hi hf hweak hg

private lemma lp_exponent_alpha_props {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    1 / 2 ≤ (3 - 2 / p) / 2 ∧ (3 - 2 / p) / 2 ≤ 1 ∧ 2 / (3 - 2 * ((3 - 2 / p) / 2)) = p := by
  have hp_pos : 0 < p := by linarith
  have hinv_le1 : 1 / p ≤ 1 := (div_le_one hp_pos).2 hp1
  have hinv_ge : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le hp_pos hp2
  have h2_le : 2 / p ≤ 2 := by linarith [show 2 / p = 2 * (1 / p) by ring]
  have h2_ge : 1 ≤ 2 / p := by linarith [show 2 / p = 2 * (1 / p) by ring]
  refine ⟨by linarith, by linarith, ?_⟩
  field_simp
  ring

/-- `p`-indexed form of `QMC.generalizedVitaliVar_le_eLpNorm`: for `1 ≤ p ≤ 2` and
`α = (3 - 2 / p) / 2` (so `1 / 2 ≤ α ≤ 1` and `1 + 2 * α = 4 - 2 / p`), the generalized Vitali
variation `QMC.generalizedVitaliVar ((3 - 2 / p) / 2) f` is bounded above by the `L^p([0, 1]^s)`
seminorm of the weak mixed first-order derivative `g`. -/
theorem generalizedVitaliVar_lp_exponent_le_eLpNorm {s : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {f g : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    (hweak : MixedWeakDeriv.HasWeakMixedDerivOn volume
      ⟨BoxIntegral.Box.Ioo (unitBox s), (unitBox s).isOpen_Ioo⟩ f g Finset.univ) :
    generalizedVitaliVar ((3 - 2 / p) / 2) f ≤
      eLpNorm g (ENNReal.ofReal p) (volume.restrict (unitCube s)) := by
  obtain ⟨hα_lo, hα_hi, hp_eq⟩ := lp_exponent_alpha_props hp1 hp2
  have h := generalizedVitaliVar_le_eLpNorm hα_lo hα_hi hf hweak
  rwa [hp_eq] at h

/-- `p`-indexed `L^p` integral bound for `QMC.generalizedVitaliVarReal`: for `1 ≤ p ≤ 2`,
`QMC.generalizedVitaliVarReal ((3 - 2 / p) / 2) f ≤ (∫ x in unitCube s, |g x| ^ p) ^ (1 / p)`. -/
theorem generalizedVitaliVarReal_lp_exponent_le_integral_rpow {s : ℕ} {p : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) {f g : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    (hweak : MixedWeakDeriv.HasWeakMixedDerivOn volume
      ⟨BoxIntegral.Box.Ioo (unitBox s), (unitBox s).isOpen_Ioo⟩ f g Finset.univ)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (unitCube s))) :
    generalizedVitaliVarReal ((3 - 2 / p) / 2) f ≤
      (∫ x in unitCube s, |g x| ^ p ∂volume) ^ (1 / p) := by
  obtain ⟨hα_lo, hα_hi, hp_eq⟩ := lp_exponent_alpha_props hp1 hp2
  have h := generalizedVitaliVarReal_le_integral_rpow hα_lo hα_hi hf hweak (by rwa [hp_eq])
  rwa [hp_eq] at h

/-! ### Non-vacuous and sharpness witnesses -/

private lemma eLpNorm_kinkMixedDeriv2D_eq_one (q : ℝ≥0∞) (hq0 : q ≠ 0) (hq_top : q ≠ ∞) :
    eLpNorm MixedWeakDeriv.kinkMixedDeriv2D q (volume.restrict (unitCube 2)) = 1 := by
  have hm1D : Measurable MixedWeakDeriv.kinkDeriv1D := by
    rw [show MixedWeakDeriv.kinkDeriv1D = fun t ↦ if t < 1 / 4 then -1 else 1 from
      funext MixedWeakDeriv.kinkDeriv1D_def]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  have hmeas :
      AEStronglyMeasurable MixedWeakDeriv.kinkMixedDeriv2D (volume.restrict (unitCube 2)) := by
    rw [show MixedWeakDeriv.kinkMixedDeriv2D =
      fun x ↦ MixedWeakDeriv.kinkDeriv1D (x 0) * MixedWeakDeriv.kinkDeriv1D (x 1) from
      funext MixedWeakDeriv.kinkMixedDeriv2D_def]
    exact ((hm1D.comp (measurable_pi_apply 0)).mul
      (hm1D.comp (measurable_pi_apply 1))).aestronglyMeasurable
  have hnorm1 : ∀ᵐ x ∂(volume.restrict (unitCube 2)), ‖MixedWeakDeriv.kinkMixedDeriv2D x‖ₑ = 1 :=
    Filter.Eventually.of_forall fun x ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, MixedWeakDeriv.kinkMixedDeriv2D_def,
        MixedWeakDeriv.kinkDeriv1D_def, MixedWeakDeriv.kinkDeriv1D_def, abs_mul]
      split_ifs <;> norm_num
  have hlint : ∫⁻ x in unitCube 2, ‖MixedWeakDeriv.kinkMixedDeriv2D x‖ₑ ^ q.toReal ∂volume =
      ∫⁻ _ in unitCube 2, (1 : ℝ≥0∞) ∂volume :=
    lintegral_congr_ae (hnorm1.mono fun _ hx ↦ by simp [hx])
  have hvol : volume (unitCube 2) = 1 := by rw [← boxIcc_unitBox 2]; exact volume_unitBox_Icc 2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmeas, hlint, lintegral_const,
    Measure.restrict_apply_univ, hvol]
  simp

private lemma continuousOn_kink2D : ContinuousOn MixedWeakDeriv.kink2D (unitCube 2) := by
  rw [show MixedWeakDeriv.kink2D = fun x : Fin 2 → ℝ ↦ |x 0 - 1 / 4| * |x 1 - 1 / 4| from by
    ext x; simp [MixedWeakDeriv.kink2D_def, MixedWeakDeriv.kink1D_def]]
  exact Continuous.continuousOn (by fun_prop)

private lemma hasWeakMixedDerivOn_kink2D_unitBox :
    MixedWeakDeriv.HasWeakMixedDerivOn volume
      ⟨BoxIntegral.Box.Ioo (unitBox 2), (unitBox 2).isOpen_Ioo⟩
      MixedWeakDeriv.kink2D MixedWeakDeriv.kinkMixedDeriv2D Finset.univ := by
  simpa only [boxIoo_unitBox] using MixedWeakDeriv.hasWeakMixedDerivOn_kink2D

/-- Non-vacuous upper bound on the non-smooth 2D kinked integrand `MixedWeakDeriv.kink2D`:
`generalizedVitaliVar α MixedWeakDeriv.kink2D ≤ 1` for every `α ∈ [1 / 2, 1]`. -/
theorem generalizedVitaliVar_kink2D_le_one {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1) :
    generalizedVitaliVar α MixedWeakDeriv.kink2D ≤ 1 := by
  set q := ENNReal.ofReal (2 / (3 - 2 * α))
  have hq0 : q ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact div_pos zero_lt_two (by linarith)
  exact (generalizedVitaliVar_le_eLpNorm hα_lo hα_hi continuousOn_kink2D
    hasWeakMixedDerivOn_kink2D_unitBox).trans_eq
    (eLpNorm_kinkMixedDeriv2D_eq_one q hq0 ENNReal.ofReal_ne_top)

/-- Non-vacuous strict positivity witness on `MixedWeakDeriv.kink2D`: for every `α ∈ [1 / 2, 1]`,
`1 / 4 ≤ generalizedVitaliVarReal α MixedWeakDeriv.kink2D`. -/
theorem quarter_le_generalizedVitaliVarReal_kink2D {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1) :
    1 / 4 ≤ generalizedVitaliVarReal α MixedWeakDeriv.kink2D := by
  have hfin : generalizedVitaliVar α MixedWeakDeriv.kink2D ≠ ∞ :=
    ((generalizedVitaliVar_kink2D_le_one hα_lo hα_hi).trans_lt (by simp)).ne
  have hlow := abs_alternatingSum_unitBox_le_generalizedVitaliVarReal α MixedWeakDeriv.kink2D hfin
  have halt : (unitBox 2).alternatingSum MixedWeakDeriv.kink2D = 1 / 4 := by
    rw [BoxIntegral.Box.alternatingSum_def]; exact MixedWeakDeriv.alternatingSum_kink2D.1
  rwa [halt, abs_of_nonneg (by norm_num)] at hlow

private lemma kinkDeriv1D_const_on_split {J K : BoxIntegral.Box (Fin 2)} (hJK : J ≤ K)
    {i : Fin 2}
    (hK : (K : Set (Fin 2 → ℝ)) = ↑(unitBox 2) ∩ {y | y i ≤ 1 / 4} ∨
      (K : Set (Fin 2 → ℝ)) = ↑(unitBox 2) ∩ {y | 1 / 4 < y i}) :
    (∀ y ∈ BoxIntegral.Box.Ioo J, MixedWeakDeriv.kinkDeriv1D (y i) = -1) ∨
      (∀ y ∈ BoxIntegral.Box.Ioo J, MixedWeakDeriv.kinkDeriv1D (y i) = 1) := by
  rcases hK with hK | hK
  · refine Or.inl fun y hy ↦ ?_
    have hyU : J.upper ∈ (K : Set (Fin 2 → ℝ)) := hJK J.upper_mem
    rw [hK] at hyU
    have hlt : y i < 1 / 4 := (hy i (Set.mem_univ i)).2.trans_le hyU.2
    simp only [MixedWeakDeriv.kinkDeriv1D_def, hlt, ↓reduceIte]
  · refine Or.inr fun y hy ↦ ?_
    have hyK : y ∈ (K : Set (Fin 2 → ℝ)) := hJK (BoxIntegral.Box.Ioo_subset_coe J hy)
    rw [hK] at hyK
    have hge : ¬ y i < 1 / 4 := not_lt.2 hyK.2.le
    simp only [MixedWeakDeriv.kinkDeriv1D_def, hge, ↓reduceIte]

/-- Exact sharpness on the non-smooth witness `MixedWeakDeriv.kink2D` at `α = 1`: splitting
`[0, 1]^2` along the kink lines `x₀ = 1/4` and `x₁ = 1/4` attains equality
`generalizedVitaliVar 1 kink2D = 1` and `generalizedVitaliVarReal 1 kink2D = 1`. -/
theorem generalizedVitaliVar_one_kink2D :
    generalizedVitaliVar 1 MixedWeakDeriv.kink2D = 1 ∧
      generalizedVitaliVarReal 1 MixedWeakDeriv.kink2D = 1 := by
  let S : Finset (Fin 2 × ℝ) := {((0 : Fin 2), (1 / 4 : ℝ)), ((1 : Fin 2), (1 / 4 : ℝ))}
  let π₀ := BoxIntegral.Prepartition.splitMany (unitBox 2) S
  have hπ₀ : π₀.IsPartition := BoxIntegral.Prepartition.isPartition_splitMany _ _
  have hterm : ∀ J ∈ π₀.boxes,
      volume.real (BoxIntegral.Box.Icc J) *
          (|J.alternatingSum MixedWeakDeriv.kink2D| /
            volume.real (BoxIntegral.Box.Icc J) ^ (1 : ℝ)) ^ 2 =
        volume.real (BoxIntegral.Box.Icc J) := by
    intro J hJ
    obtain ⟨K₀, hK₀_mem, hJK₀⟩ := BoxIntegral.Prepartition.splitMany_le_split (unitBox 2)
      (p := ((0 : Fin 2), (1 / 4 : ℝ))) (by simp [S]) hJ
    obtain ⟨K₁, hK₁_mem, hJK₁⟩ := BoxIntegral.Prepartition.splitMany_le_split (unitBox 2)
      (p := ((1 : Fin 2), (1 / 4 : ℝ))) (by simp [S]) hJ
    have hc₀ := kinkDeriv1D_const_on_split hJK₀ (BoxIntegral.Prepartition.mem_split_iff'.1 hK₀_mem)
    have hc₁ := kinkDeriv1D_const_on_split hJK₁ (BoxIntegral.Prepartition.mem_split_iff'.1 hK₁_mem)
    have hconst : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
        ∀ y ∈ BoxIntegral.Box.Ioo J, MixedWeakDeriv.kinkMixedDeriv2D y = c := by
      rcases hc₀ with h0 | h0 <;> rcases hc₁ with h1 | h1
      · exact ⟨1, Or.inl rfl, fun y hy ↦ by
          rw [MixedWeakDeriv.kinkMixedDeriv2D_def, h0 y hy, h1 y hy]; norm_num⟩
      · exact ⟨-1, Or.inr rfl, fun y hy ↦ by
          rw [MixedWeakDeriv.kinkMixedDeriv2D_def, h0 y hy, h1 y hy]; norm_num⟩
      · exact ⟨-1, Or.inr rfl, fun y hy ↦ by
          rw [MixedWeakDeriv.kinkMixedDeriv2D_def, h0 y hy, h1 y hy]; norm_num⟩
      · exact ⟨1, Or.inl rfl, fun y hy ↦ by
          rw [MixedWeakDeriv.kinkMixedDeriv2D_def, h0 y hy, h1 y hy]; norm_num⟩
    rcases hconst with ⟨c, hc_pm, hc_eq⟩
    have hgJ : IntegrableOn MixedWeakDeriv.kinkMixedDeriv2D (BoxIntegral.Box.Ioo J) volume := by
      refine IntegrableOn.mono_set ?_ (BoxIntegral.Box.Ioo_subset_Icc J)
      refine IntegrableOn.mono_set ?_ (BoxIntegral.Box.le_iff_Icc.1 (π₀.le_of_mem hJ))
      have hmem2 : MemLp MixedWeakDeriv.kinkMixedDeriv2D 2 (volume.restrict (unitCube 2)) := by
        rw [memLp_iff, eLpNorm_kinkMixedDeriv2D_eq_one 2 (by simp) (by simp)]
        exact ENNReal.one_lt_top
      have : Fact (volume (unitCube 2) < ∞) := by
        rw [← boxIcc_unitBox]; exact ⟨BoxIntegral.Box.measure_Icc_lt_top (unitBox 2) volume⟩
      rw [IntegrableOn, boxIcc_unitBox]
      exact hmem2.integrable (by simp)
    have halt :
        J.alternatingSum MixedWeakDeriv.kink2D = c * volume.real (BoxIntegral.Box.Icc J) := by
      rw [BoxIntegral.Box.alternatingSum_def,
        J.alternatingSum_eq_setIntegral (continuousOn_kink2D.mono (by
          rw [← boxIcc_unitBox]; exact BoxIntegral.Box.le_iff_Icc.1 (π₀.le_of_mem hJ)))
          (hasWeakMixedDerivOn_kink2D_unitBox.mono (boxIoo_mono (π₀.le_of_mem hJ))) hgJ]
      rw [setIntegral_congr_set J.Ioo_ae_eq_Icc.symm,
        setIntegral_congr_fun J.measurableSet_Ioo hc_eq, setIntegral_const, smul_eq_mul, mul_comm]
      congr 1; simp [measureReal_def, measure_congr J.Ioo_ae_eq_Icc]
    have hc_abs : |c| = 1 := by rcases hc_pm with rfl | rfl <;> norm_num
    have hv_pos := volume_real_boxIcc_pos J
    rw [halt, abs_mul, hc_abs, one_mul, abs_of_pos hv_pos, Real.rpow_one,
      div_self hv_pos.ne', one_pow, mul_one]
  have hsum_pi : vitaliPartitionSum 1 MixedWeakDeriv.kink2D π₀ = 1 := by
    have hcongr : ∀ J ∈ π₀.boxes,
        volume.real (BoxIntegral.Box.Icc J) = volume.real (J : Set (Fin 2 → ℝ)) := fun J _ ↦ by
      simp [measureReal_def, measure_congr J.coe_ae_eq_Icc]
    have hvol_sum : ∑ J ∈ π₀.boxes, volume.real (BoxIntegral.Box.Icc J) = 1 := by
      rw [Finset.sum_congr rfl hcongr, ← BoxIntegral.Prepartition.measure_iUnion_toReal π₀ volume,
        hπ₀.iUnion_eq, measureReal_def, measure_congr (unitBox 2).coe_ae_eq_Icc,
        volume_unitBox_Icc, ENNReal.toReal_one]
    rw [vitaliPartitionSum_def, vitaliPartitionSumSq_def, Finset.sum_congr rfl hterm, hvol_sum,
      Real.sqrt_one]
  have hge : 1 ≤ generalizedVitaliVar 1 MixedWeakDeriv.kink2D := by
    have h := le_generalizedVitaliVar 1 MixedWeakDeriv.kink2D hπ₀
    rwa [hsum_pi, ENNReal.ofReal_one] at h
  have heq : generalizedVitaliVar 1 MixedWeakDeriv.kink2D = 1 :=
    le_antisymm (generalizedVitaliVar_kink2D_le_one (by norm_num) le_rfl) hge
  exact ⟨heq, by rw [generalizedVitaliVarReal_def, heq, ENNReal.toReal_one]⟩

private noncomputable def uniformBox1D (n : ℕ) (k : Fin n) : BoxIntegral.Box (Fin 1) where
  lower _ := (k.1 : ℝ) / n
  upper _ := ((k.1 + 1 : ℕ) : ℝ) / n
  lower_lt_upper _ :=
    div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k.1) (Nat.cast_pos.2 k.pos)

private lemma uniformBox1D_inj {n : ℕ} : Function.Injective (uniformBox1D n) := by
  intro k₁ k₂ h
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₁.pos.ne'
  have hlow := congrFun (congrArg BoxIntegral.Box.lower h) 0
  dsimp only [uniformBox1D] at hlow
  exact Fin.ext (by exact_mod_cast (div_left_inj₀ hn).1 hlow)

private noncomputable def uniformPartition1D (n : ℕ) :
    BoxIntegral.Prepartition (unitBox 1) where
  boxes := Finset.univ.map ⟨uniformBox1D n, uniformBox1D_inj⟩
  le_of_mem' J hJ x hx i := by
    rcases Finset.mem_map.1 hJ with ⟨k, _, rfl⟩
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 k.pos
    exact ⟨(div_nonneg (Nat.cast_nonneg _) hn.le).trans_lt (hx i).1,
      (hx i).2.trans ((div_le_one hn).2 (by exact_mod_cast k.2))⟩
  pairwiseDisjoint J₁ hJ₁ J₂ hJ₂ hne := by
    rcases Finset.mem_map.1 (Finset.mem_coe.1 hJ₁) with ⟨k₁, _, rfl⟩
    rcases Finset.mem_map.1 (Finset.mem_coe.1 hJ₂) with ⟨k₂, _, rfl⟩
    dsimp only [Function.onFun, Function.Embedding.coeFn_mk]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 k₁.pos
    have h1 := hx₁ 0; have h2 := hx₂ 0
    dsimp only [uniformBox1D] at h1 h2
    have hne_val : k₁.1 ≠ k₂.1 := fun h ↦ hne (congrArg (uniformBox1D n) (Fin.ext h))
    rcases lt_or_gt_of_ne hne_val with hlt | hlt
    · linarith [h1.2, h2.1, div_le_div_of_nonneg_right (by exact_mod_cast hlt :
        ((k₁.1 + 1 : ℕ) : ℝ) ≤ k₂.1) hn.le]
    · linarith [h2.2, h1.1, div_le_div_of_nonneg_right (by exact_mod_cast hlt :
        ((k₂.1 + 1 : ℕ) : ℝ) ≤ k₁.1) hn.le]

private lemma isPartition_uniformPartition1D {n : ℕ} (hn : 0 < n) :
    (uniformPartition1D n).IsPartition := by
  rw [BoxIntegral.Prepartition.isPartition_iff_iUnion_eq]
  refine Set.Subset.antisymm (BoxIntegral.Prepartition.iUnion_subset _) fun x hx ↦ ?_
  have hx0 : x 0 ∈ Set.Ioc (0 : ℝ) 1 := hx 0
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set m := Nat.ceil (x 0 * n)
  have hm_pos : 0 < m := Nat.ceil_pos.2 (mul_pos hx0.1 hnR)
  have hm_le : m ≤ n := Nat.ceil_le.2 (by simpa using mul_le_mul_of_nonneg_right hx0.2 hnR.le)
  let k : Fin n := ⟨m - 1, by omega⟩
  refine (BoxIntegral.Prepartition.mem_iUnion _).2
    ⟨uniformBox1D n k, Finset.mem_map.2 ⟨k, Finset.mem_univ k, rfl⟩, fun i ↦ ?_⟩
  fin_cases i; dsimp only [uniformBox1D, k]
  have hk_lt : ((m - 1 : ℕ) : ℝ) < x 0 * n := Nat.lt_ceil.1 (Nat.sub_lt hm_pos Nat.one_pos)
  have hle_k1 : x 0 * n ≤ ((m - 1 + 1 : ℕ) : ℝ) := by
    rw [Nat.sub_add_cancel hm_pos]; exact Nat.le_ceil _
  exact ⟨(div_lt_iff₀ hnR).2 hk_lt, (le_div_iff₀ hnR).2 hle_k1⟩

/-- Hypothesis sharpness for `α ≤ 1`: when `1 < α`, the smooth 1D coordinate function
`x ↦ x 0` has infinite generalized Vitali variation (`generalizedVitaliVar α (fun x ↦ x 0) = ∞`)
even though its mixed derivative `1` belongs to `L^p([0, 1])` for every `p`. -/
theorem generalizedVitaliVar_linear1D_eq_top {α : ℝ} (hα : 1 < α) :
    generalizedVitaliVar α (fun x : Fin 1 → ℝ ↦ x 0) = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun B ↦ ?_
  have hα_pos : 0 < α - 1 := sub_pos.2 hα
  let M : ℝ := max (B : ℝ) 1
  have hM_nonneg : 0 ≤ M := by positivity
  set n : ℕ := max (Nat.ceil (M ^ (1 / (α - 1)))) 1
  have hn : 0 < n := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hB_le : (B : ℝ) ≤ (n : ℝ) ^ (α - 1) := by
    have hM_le_n : M ^ (1 / (α - 1)) ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ 1)
    calc (B : ℝ) ≤ M := le_max_left _ _
      _ = (M ^ (1 / (α - 1))) ^ (α - 1) := by
          rw [← Real.rpow_mul hM_nonneg, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ (α - 1) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hM_nonneg _) hM_le_n hα_pos.le
  let π := uniformPartition1D n
  have hπ : π.IsPartition := isPartition_uniformPartition1D hn
  have hterm : ∀ k : Fin n,
      volume.real (BoxIntegral.Box.Icc (uniformBox1D n k)) *
          (|(uniformBox1D n k).alternatingSum (fun x : Fin 1 → ℝ ↦ x 0)| /
            volume.real (BoxIntegral.Box.Icc (uniformBox1D n k)) ^ α) ^ 2 =
        (n : ℝ) ^ (2 * α - 3) := fun k ↦ by
    have hdiff : ((k.1 + 1 : ℕ) : ℝ) / n - (k.1 : ℝ) / n = (n : ℝ)⁻¹ := by
      push_cast; field_simp; ring
    have hvol : volume.real (BoxIntegral.Box.Icc (uniformBox1D n k)) = (n : ℝ)⁻¹ := by
      rw [← MixedWeakDeriv.closedBoxPi_eq_boxIcc,
        MixedWeakDeriv.volume_real_closedBoxPi (fun j ↦ ((uniformBox1D n k).lower_lt_upper j).le)]
      simpa only [Fin.prod_univ_one, uniformBox1D] using hdiff
    have halt : |(uniformBox1D n k).alternatingSum (fun x : Fin 1 → ℝ ↦ x 0)| = (n : ℝ)⁻¹ := by
      rw [BoxIntegral.Box.alternatingSum_def, MixedWeakDeriv.alternatingSum_one_dim]
      change |((k.1 + 1 : ℕ) : ℝ) / n - (k.1 : ℝ) / n| = (n : ℝ)⁻¹
      rw [hdiff, abs_of_pos (inv_pos.2 hnR)]
    rw [hvol, halt, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_mul hnR.le,
      ← Real.rpow_sub hnR, ← Real.rpow_two, ← Real.rpow_mul hnR.le, ← Real.rpow_add hnR]
    congr 1; ring
  have hsum : vitaliPartitionSum α (fun x : Fin 1 → ℝ ↦ x 0) π = (n : ℝ) ^ (α - 1) := by
    rw [vitaliPartitionSum_def, vitaliPartitionSumSq_def]
    change Real.sqrt (∑ J ∈ Finset.univ.map ⟨uniformBox1D n, uniformBox1D_inj⟩, _) = _
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hprod : (n : ℝ) * (n : ℝ) ^ (2 * α - 3) = (n : ℝ) ^ (2 * (α - 1)) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnR]; congr 1; ring
    rw [hprod, show 2 * (α - 1) = (α - 1) * 2 by ring, Real.rpow_mul hnR.le,
      Real.rpow_two, Real.sqrt_sq (Real.rpow_nonneg hnR.le _)]
  calc (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ (α - 1)) := ENNReal.ofReal_le_ofReal hB_le
    _ = ENNReal.ofReal (vitaliPartitionSum α (fun x : Fin 1 → ℝ ↦ x 0) π) := by rw [hsum]
    _ ≤ generalizedVitaliVar α (fun x : Fin 1 → ℝ ↦ x 0) :=
        le_generalizedVitaliVar α (fun x : Fin 1 → ℝ ↦ x 0) hπ

end QMC
