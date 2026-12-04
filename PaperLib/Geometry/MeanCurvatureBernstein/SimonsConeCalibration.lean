module

public import PaperLib.Geometry.MeanCurvatureBernstein.CylinderCalibration

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sub-Calibration Calculus and Locally Finite Perimeter of Solid Simons Cones

This module constructs the open solid Simons cones
`solidSimonsCone n = {z ∈ ℝⁿ | ∑_{i < 4} z_i² < ∑_{4 ≤ i < 8} z_i²}` and their globally smooth
regularized De Philippis--Paolini sub-calibrating vector fields `simonsCalibVec n δ` (`δ > 0`),
establishing under standard Lean axioms:

1. **Regularized sub-calibration calculus (`MeasureTheory.contDiff_simonsCalibVec`,
   `MeasureTheory.norm_simonsCalibVec_le_one`, `MeasureTheory.trace_fderiv_simonsCalibVec`,
   `MeasureTheory.trace_fderiv_simonsCalibVec_nonpos_of_mem`,
   `MeasureTheory.trace_fderiv_simonsCalibVec_nonneg_of_notMem`)**: for every `n ≥ 8` and `δ > 0`,
   `‖Y_{n,δ}(z)‖ ≤ 1` and `div Y_{n,δ} ≤ 0` on `solidSimonsCone n`, `div Y_{n,δ} ≥ 0` outside.
2. **Locally finite perimeter (`MeasureTheory.hasLocallyFinitePerimeterOn_solidSimonsCone`)**:
   one-dimensional fundamental-theorem-of-calculus bounds along coordinate slices yield locally
   finite De Giorgi perimeter of `solidSimonsCone n` in `ℝⁿ` for every `n : ℕ`.

## Main declarations

* `MeasureTheory.simonsPosQuad`, `MeasureTheory.simonsPosQuad_def`
* `MeasureTheory.simonsNegQuad`, `MeasureTheory.simonsNegQuad_def`
* `MeasureTheory.solidSimonsCone`, `MeasureTheory.solidSimonsCone_def`
* `MeasureTheory.simonsNumVec`, `MeasureTheory.simonsNumVec_def`
* `MeasureTheory.simonsCalibVec`, `MeasureTheory.simonsCalibVec_def`
* `MeasureTheory.contDiff_simonsCalibVec`, `MeasureTheory.norm_simonsCalibVec_le_one`,
  `MeasureTheory.trace_fderiv_simonsCalibVec`,
  `MeasureTheory.trace_fderiv_simonsCalibVec_nonpos_of_mem`,
  `MeasureTheory.trace_fderiv_simonsCalibVec_nonneg_of_notMem`
* `MeasureTheory.isOpen_solidSimonsCone`, `MeasureTheory.measurableSet_solidSimonsCone`,
  `MeasureTheory.preimage_smul_solidSimonsCone`, `MeasureTheory.preimage_neg_solidSimonsCone`,
  `MeasureTheory.hasLocallyFinitePerimeterOn_solidSimonsCone`
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Function InnerProductSpace Metric Module Set TestFunction TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace symmDiff

section SolidSimonsDefs

/-- First four-coordinate quadratic form `p_n(z) = ∑_{i < n, i < 4} z_i²` on `ℝⁿ`. -/
def simonsPosQuad (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, if i.val < 4 then z i ^ 2 else 0

/-- Explicit unfolding identity for `MeasureTheory.simonsPosQuad`. -/
theorem simonsPosQuad_def (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    simonsPosQuad n z = ∑ i : Fin n, if i.val < 4 then z i ^ 2 else 0 := by rfl

/-- Second four-coordinate quadratic form `q_n(z) = ∑_{i < n, 4 ≤ i < 8} z_i²` on `ℝⁿ`. -/
def simonsNegQuad (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then z i ^ 2 else 0

/-- Explicit unfolding identity for `MeasureTheory.simonsNegQuad`. -/
theorem simonsNegQuad_def (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    simonsNegQuad n z = ∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then z i ^ 2 else 0 := by rfl

/-- Open **solid Simons cone** `{z ∈ ℝⁿ | p_n(z) < q_n(z)}`. -/
def solidSimonsCone (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | simonsPosQuad n z < simonsNegQuad n z}

/-- Explicit unfolding identity for `MeasureTheory.solidSimonsCone`. -/
theorem solidSimonsCone_def (n : ℕ) :
    solidSimonsCone n = {z | simonsPosQuad n z < simonsNegQuad n z} := by rfl

/-- Smooth regularized De Philippis--Paolini sub-calibrating vector field
`(Y_{n,δ}(z))_i = (p_n(z)³ + q_n(z)³ + δ)^{-1/2} * (p_n(z) z_i, -q_n(z) z_i, 0)`. -/
def simonsCalibVec (n : ℕ) (δ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ((simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3 + δ) ^ (-(1 / 2 : ℝ))) •
    WithLp.toLp 2 (fun i : Fin n ↦
      if i.val < 4 then simonsPosQuad n z * z i
      else if i.val < 8 then -simonsNegQuad n z * z i
      else 0)

/-- Explicit unfolding identity for `MeasureTheory.simonsCalibVec`. -/
theorem simonsCalibVec_def (n : ℕ) (δ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    simonsCalibVec n δ z =
      ((simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3 + δ) ^ (-(1 / 2 : ℝ))) •
        WithLp.toLp 2 (fun i : Fin n ↦
          if i.val < 4 then simonsPosQuad n z * z i
          else if i.val < 8 then -simonsNegQuad n z * z i
          else 0) := by rfl

theorem simonsPosQuad_nonneg (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ simonsPosQuad n z :=
  Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity

theorem simonsNegQuad_nonneg (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ simonsNegQuad n z :=
  Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity

theorem contDiff_simonsPosQuad (n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (simonsPosQuad n) := by
  unfold simonsPosQuad
  refine ContDiff.sum fun i _ ↦ ?_
  by_cases hi : i.val < 4
  · simp only [hi, ↓reduceIte]
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff).pow 2
  · simp only [hi, ↓reduceIte]; exact contDiff_const

theorem contDiff_simonsNegQuad (n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (simonsNegQuad n) := by
  unfold simonsNegQuad
  refine ContDiff.sum fun i _ ↦ ?_
  by_cases hi : 4 ≤ i.val ∧ i.val < 8
  · simp only [hi, and_self, ↓reduceIte]
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff).pow 2
  · simp only [hi, ↓reduceIte]; exact contDiff_const

/-- `MeasureTheory.solidSimonsCone n` is an open subset of `ℝⁿ`. -/
theorem isOpen_solidSimonsCone (n : ℕ) : IsOpen (solidSimonsCone n) :=
  isOpen_lt (contDiff_simonsPosQuad n (k := 0)).continuous
    (contDiff_simonsNegQuad n (k := 0)).continuous

/-- `MeasureTheory.solidSimonsCone n` is Borel measurable in `ℝⁿ`. -/
theorem measurableSet_solidSimonsCone (n : ℕ) : MeasurableSet (solidSimonsCone n) :=
  (isOpen_solidSimonsCone n).measurableSet

theorem simonsPosQuad_smul (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    simonsPosQuad n (t • z) = t ^ 2 * simonsPosQuad n z := by
  rw [simonsPosQuad_def, simonsPosQuad_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp [mul_pow]

theorem simonsNegQuad_smul (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    simonsNegQuad n (t • z) = t ^ 2 * simonsNegQuad n z := by
  rw [simonsNegQuad_def, simonsNegQuad_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp [mul_pow]

/-- `MeasureTheory.solidSimonsCone n` is invariant under positive dilations `t > 0`. -/
theorem preimage_smul_solidSimonsCone (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ((t • ·) ⁻¹' solidSimonsCone n : Set (EuclideanSpace ℝ (Fin n))) = solidSimonsCone n := by
  ext z
  change simonsPosQuad n (t • z) < simonsNegQuad n (t • z) ↔
    simonsPosQuad n z < simonsNegQuad n z
  rw [simonsPosQuad_smul, simonsNegQuad_smul]
  exact mul_lt_mul_iff_right₀ (sq_pos_of_pos ht)

/-- `MeasureTheory.solidSimonsCone n` is centrally symmetric (`(-1 • ·) ⁻¹' C_n = C_n`). -/
theorem preimage_neg_solidSimonsCone (n : ℕ) :
    ((fun z : EuclideanSpace ℝ (Fin n) ↦ -z) ⁻¹' solidSimonsCone n) = solidSimonsCone n := by
  ext z
  have hneg : (-z : EuclideanSpace ℝ (Fin n)) = (-1 : ℝ) • z := by simp
  change simonsPosQuad n (-z) < simonsNegQuad n (-z) ↔
    simonsPosQuad n z < simonsNegQuad n z
  rw [hneg, simonsPosQuad_smul, simonsNegQuad_smul]; simp

end SolidSimonsDefs

section CalibrationCalculus

/-- Cubic polynomial numerator vector field of the regularized Bombieri--De Giorgi--Giusti
calibration `simonsCalibVec n δ`, equal to `(|z₊|² z₁, …, |z₊|² z₄, -|z₋|² z₅, …, -|z₋|² z₈, 0, …)`
on `ℝⁿ`. -/
def simonsNumVec (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦
    if i.val < 4 then simonsPosQuad n z * z i
    else if i.val < 8 then -simonsNegQuad n z * z i
    else 0)

theorem simonsNumVec_def (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    simonsNumVec n z i =
      if i.val < 4 then simonsPosQuad n z * z i
      else if i.val < 8 then -simonsNegQuad n z * z i
      else 0 := by rfl

theorem simonsCalibVec_eq_smul_simonsNumVec (n : ℕ) (δ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    simonsCalibVec n δ z =
      ((simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3 + δ) ^ (-(1 / 2 : ℝ))) •
        simonsNumVec n z := by rfl

private lemma simonsNumVec_eq_sum_single (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    simonsNumVec n z = ∑ i : Fin n, (simonsNumVec n z i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

private lemma contDiff_simonsNumVec (n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (simonsNumVec n) := by
  rw [funext (simonsNumVec_eq_sum_single n)]
  refine ContDiff.sum fun i _ ↦ ?_
  have hclm := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (EuclideanSpace.single i (1 : ℝ))).contDiff (n := k)
  have hcoord : ContDiff ℝ k (fun z : EuclideanSpace ℝ (Fin n) ↦ simonsNumVec n z i) := by
    by_cases h4 : i.val < 4
    · have hfun : (fun z ↦ simonsNumVec n z i) = fun z ↦ simonsPosQuad n z * z i := by
        ext z; simp [simonsNumVec_def, h4]
      rw [hfun]
      exact (contDiff_simonsPosQuad n).mul
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
    · by_cases h8 : i.val < 8
      · have hfun : (fun z ↦ simonsNumVec n z i) = fun z ↦ -simonsNegQuad n z * z i := by
          ext z; simp [simonsNumVec_def, h4, h8]
        rw [hfun]
        exact (contDiff_simonsNegQuad n).neg.mul
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
      · have hfun : (fun z ↦ simonsNumVec n z i) = fun _ ↦ 0 := by
          ext z; simp [simonsNumVec_def, h4, h8]
        rw [hfun]; exact contDiff_const
  exact hclm.comp hcoord

theorem norm_sq_simonsNumVec (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖simonsNumVec n z‖ ^ 2 = simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsplit :
      (∑ i : Fin n, ‖simonsNumVec n z i‖ ^ 2) =
        (∑ i : Fin n, if i.val < 4 then simonsPosQuad n z ^ 2 * z i ^ 2 else 0) +
          (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then simonsNegQuad n z ^ 2 * z i ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, simonsNumVec_def]
    by_cases h4 : i.val < 4
    · have hn4 : ¬ (4 ≤ i.val ∧ i.val < 8) := by omega
      simp [h4, hn4, mul_pow]
    · by_cases h8 : i.val < 8
      · have h48 : 4 ≤ i.val ∧ i.val < 8 := ⟨by omega, h8⟩
        simp [h4, h8, h48, mul_pow]
      · simp [h4, h8]
  rw [hsplit]
  have hp : (∑ i : Fin n, if i.val < 4 then simonsPosQuad n z ^ 2 * z i ^ 2 else 0) =
      simonsPosQuad n z ^ 2 * simonsPosQuad n z := by
    rw [simonsPosQuad_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hq : (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then simonsNegQuad n z ^ 2 * z i ^ 2 else 0) =
      simonsNegQuad n z ^ 2 * simonsNegQuad n z := by
    rw [simonsNegQuad_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hp, hq]; ring

private lemma simonsDenom_pos (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (z : EuclideanSpace ℝ (Fin n)) :
    0 < simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3 + δ := by
  have hp := simonsPosQuad_nonneg n z
  have hq := simonsNegQuad_nonneg n z
  positivity

/-- For every `δ > 0`, `MeasureTheory.simonsCalibVec n δ` is `C^∞` on all of `ℝⁿ`. -/
theorem contDiff_simonsCalibVec (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (simonsCalibVec n δ) := by
  have hden : ContDiff ℝ k (fun z ↦ simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3 + δ) :=
    (((contDiff_simonsPosQuad n).pow 3).add ((contDiff_simonsNegQuad n).pow 3)).add contDiff_const
  have hrpow : ContDiff ℝ k
      (fun z ↦ (simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3 + δ) ^ (-(1 / 2 : ℝ))) :=
    hden.rpow_const_of_ne fun z ↦ (simonsDenom_pos n hδ z).ne'
  exact hrpow.smul (contDiff_simonsNumVec n)

/-- Pointwise sub-unit norm bound `‖simonsCalibVec n δ z‖ ≤ 1` for every `δ > 0` and `z ∈ ℝⁿ`. -/
theorem norm_simonsCalibVec_le_one (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖simonsCalibVec n δ z‖ ≤ 1 := by
  set D := simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3
  have hD_nn : 0 ≤ D := by
    dsimp only [D]
    have := simonsPosQuad_nonneg n z; have := simonsNegQuad_nonneg n z; positivity
  have hden_pos : 0 < D + δ := by linarith
  have hsq : ‖simonsCalibVec n δ z‖ ^ 2 ≤ 1 := by
    rw [simonsCalibVec_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← simonsNumVec, norm_sq_simonsNumVec]
    change ((D + δ) ^ (-(1 / 2 : ℝ))) ^ 2 * D ≤ 1
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hden_pos.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one,
      inv_mul_eq_div, div_le_one hden_pos]
    linarith
  nlinarith [norm_nonneg (simonsCalibVec n δ z)]

private lemma hasDerivAt_coord_add_smul_single {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (z + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2)
      (if j = i then 2 * z i else 0) 0 := by
  by_cases hji : j = i
  · subst hji
    have hfun : (fun t : ℝ ↦ (z + t • EuclideanSpace.single j (1 : ℝ)) j ^ 2) =
        fun t : ℝ ↦ ((z j : ℝ) + t) ^ 2 := by
      ext t; simp
    rw [hfun]
    have hd := ((hasDerivAt_id' (0 : ℝ)).const_add (z j : ℝ)).fun_pow 2
    refine hd.congr_deriv ?_
    simp
  · have hfun : (fun t : ℝ ↦ (z + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2) =
        fun _ : ℝ ↦ (z j : ℝ) ^ 2 := by
      ext t; simp [hji]
    rw [hfun]
    simp [hji, hasDerivAt_const]

private lemma hasDerivAt_simonsPosQuad_line {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ simonsPosQuad n (z + t • EuclideanSpace.single i (1 : ℝ)))
      (if i.val < 4 then 2 * z i else 0) 0 := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j : Fin n,
        if j.val < 4 then (z + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2 else (0 : ℝ))
      (∑ j : Fin n, if j.val < 4 then (if j = i then 2 * z i else (0 : ℝ)) else 0) (0 : ℝ) := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    by_cases hj : j.val < 4
    · simp only [hj, ↓reduceIte]; exact hasDerivAt_coord_add_smul_single z i j
    · simp only [hj, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hval : (∑ j : Fin n, if j.val < 4 then (if j = i then 2 * z i else (0 : ℝ)) else 0) =
      if i.val < 4 then 2 * z i else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · simp
  have hfun : (fun t : ℝ ↦ simonsPosQuad n (z + t • EuclideanSpace.single i (1 : ℝ))) =
      fun t : ℝ ↦ ∑ j : Fin n,
        if j.val < 4 then (z + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2 else (0 : ℝ) := by
    ext t; exact simonsPosQuad_def n _
  rw [hfun]
  exact hsum.congr_deriv hval

private lemma hasDerivAt_simonsNegQuad_line {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ simonsNegQuad n (z + t • EuclideanSpace.single i (1 : ℝ)))
      (if 4 ≤ i.val ∧ i.val < 8 then 2 * z i else 0) 0 := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j : Fin n,
        if 4 ≤ j.val ∧ j.val < 8 then
          (z + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2 else (0 : ℝ))
      (∑ j : Fin n,
        if 4 ≤ j.val ∧ j.val < 8 then (if j = i then 2 * z i else (0 : ℝ)) else 0) (0 : ℝ) := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    by_cases hj : 4 ≤ j.val ∧ j.val < 8
    · simp only [hj, and_self, ↓reduceIte]; exact hasDerivAt_coord_add_smul_single z i j
    · simp only [hj, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hval : (∑ j : Fin n,
      if 4 ≤ j.val ∧ j.val < 8 then (if j = i then 2 * z i else (0 : ℝ)) else 0) =
      if 4 ≤ i.val ∧ i.val < 8 then 2 * z i else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · simp
  have hfun : (fun t : ℝ ↦ simonsNegQuad n (z + t • EuclideanSpace.single i (1 : ℝ))) =
      fun t : ℝ ↦ ∑ j : Fin n,
        if 4 ≤ j.val ∧ j.val < 8 then
          (z + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2 else (0 : ℝ) := by
    ext t; exact simonsNegQuad_def n _
  rw [hfun]
  exact hsum.congr_deriv hval

private lemma card_filter_lt_four {n : ℕ} (hn : 8 ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ i.val < 4)).card = 4 := by
  have heq : (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ i.val < 4) =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [heq, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]

private lemma card_filter_four_to_eight {n : ℕ} (hn : 8 ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ 4 ≤ i.val ∧ i.val < 8)).card = 4 := by
  have heq : (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ 4 ≤ i.val ∧ i.val < 8) =
      {⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [heq, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]

/-- **Exact divergence formula for `MeasureTheory.simonsCalibVec`**: for `8 ≤ n` and `δ > 0`,
`div Y_{n,δ}(z) = (p_n(z)³ + q_n(z)³ + δ)^{-3/2} *
  (3 (p_n(z) + q_n(z)) (p_n(z) - q_n(z))³ + 6 δ (p_n(z) - q_n(z)))`. -/
theorem trace_fderiv_simonsCalibVec {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (z : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ (simonsCalibVec n δ) z :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3 + δ) ^ (-(3 / 2 : ℝ)) *
        (3 * (simonsPosQuad n z + simonsNegQuad n z) *
          (simonsPosQuad n z - simonsNegQuad n z) ^ 3 +
          6 * δ * (simonsPosQuad n z - simonsNegQuad n z)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdiff : DifferentiableAt ℝ (simonsCalibVec n δ) z :=
    (contDiff_simonsCalibVec n hδ (k := 1)).differentiable one_ne_zero z
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  let p := simonsPosQuad n z
  let q := simonsNegQuad n z
  let B := p ^ 3 + q ^ 3 + δ
  have hB_pos : 0 < B := simonsDenom_pos n hδ z
  have hterm (i : Fin n) :
      LinearMap.toMatrix b.toBasis b.toBasis
          (fderiv ℝ (simonsCalibVec n δ) z).toLinearMap i i =
        B ^ (-(3 / 2 : ℝ)) *
          (B * (if i.val < 4 then p + 2 * z i ^ 2
                else if i.val < 8 then -(q + 2 * z i ^ 2) else 0) -
            (1 / 2 : ℝ) *
              (if i.val < 4 then 6 * p ^ 3 * z i ^ 2
               else if i.val < 8 then -6 * q ^ 3 * z i ^ 2 else 0)) := by
    have hentry : LinearMap.toMatrix b.toBasis b.toBasis
        (fderiv ℝ (simonsCalibVec n δ) z).toLinearMap i i =
        fderiv ℝ (simonsCalibVec n δ) z (EuclideanSpace.single i 1) i := by
      simp [LinearMap.toMatrix_apply, b]
    rw [hentry]
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ z + t • EuclideanSpace.single i (1 : ℝ)
    have hγ : HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) (0 : ℝ) :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add z).congr_deriv (one_smul ℝ _)
    have hcomp1 : HasDerivAt (fun t : ℝ ↦ simonsCalibVec n δ (γ t) i)
        (fderiv ℝ (simonsCalibVec n δ) z (EuclideanSpace.single i 1) i) (0 : ℝ) := by
      have hv := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp [γ])
      have hp_i := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
        (x := simonsCalibVec n δ (γ 0))
      exact hp_i.comp_hasDerivAt (0 : ℝ) hv
    have hp_d : HasDerivAt (fun t : ℝ ↦ simonsPosQuad n (γ t))
        (if i.val < 4 then 2 * z i else 0) (0 : ℝ) := hasDerivAt_simonsPosQuad_line z i
    have hq_d : HasDerivAt (fun t : ℝ ↦ simonsNegQuad n (γ t))
        (if 4 ≤ i.val ∧ i.val < 8 then 2 * z i else 0) (0 : ℝ) := hasDerivAt_simonsNegQuad_line z i
    have hzi_d : HasDerivAt (fun t : ℝ ↦ ((γ t) i : ℝ)) 1 (0 : ℝ) := by
      have hfun : (fun t : ℝ ↦ ((γ t) i : ℝ)) = fun t : ℝ ↦ (z i : ℝ) + t := by
        ext t; simp [γ]
      rw [hfun]
      exact (hasDerivAt_id' (0 : ℝ)).const_add (z i : ℝ)
    have hB_d : HasDerivAt
        (fun t : ℝ ↦ simonsPosQuad n (γ t) ^ 3 + simonsNegQuad n (γ t) ^ 3 + δ)
        (3 * p ^ 2 * (if i.val < 4 then 2 * z i else 0) +
          3 * q ^ 2 * (if 4 ≤ i.val ∧ i.val < 8 then 2 * z i else 0)) (0 : ℝ) := by
      have h1 := hp_d.fun_pow 3
      have h2 := hq_d.fun_pow 3
      have hsum := (h1.fun_add h2).add_const δ
      refine hsum.congr_deriv ?_
      have h0 : γ 0 = z := by simp [γ]
      rw [h0]
      dsimp only [p, q]
      ring
    have hrpow_d : HasDerivAt
        (fun t : ℝ ↦ (simonsPosQuad n (γ t) ^ 3 + simonsNegQuad n (γ t) ^ 3 + δ) ^
          (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * B ^ (-(3 / 2 : ℝ)) *
          (3 * p ^ 2 * (if i.val < 4 then 2 * z i else 0) +
            3 * q ^ 2 * (if 4 ≤ i.val ∧ i.val < 8 then 2 * z i else 0))) (0 : ℝ) := by
      have hd := Real.hasDerivAt_rpow_const (x := B) (p := -(1 / 2 : ℝ)) (Or.inl hB_pos.ne')
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by ring] at hd
      have hchain := hd.comp_of_eq (0 : ℝ) hB_d (by simp [γ, B, p, q])
      exact hchain.congr_deriv (by ring)
    have hW_d : HasDerivAt (fun t : ℝ ↦ simonsNumVec n (γ t) i)
        (if i.val < 4 then p + 2 * z i ^ 2
         else if i.val < 8 then -(q + 2 * z i ^ 2) else 0) (0 : ℝ) := by
      by_cases h4 : i.val < 4
      · have hfun : (fun t : ℝ ↦ simonsNumVec n (γ t) i) =
            fun t : ℝ ↦ simonsPosQuad n (γ t) * (γ t) i := by
          ext t; simp [simonsNumVec_def, h4]
        rw [hfun]
        have hm := hp_d.fun_mul hzi_d
        simp only [h4, ↓reduceIte] at hm ⊢
        refine hm.congr_deriv ?_
        simp [γ, p]; ring
      · by_cases h8 : i.val < 8
        · have h48 : 4 ≤ i.val ∧ i.val < 8 := ⟨by omega, h8⟩
          have hfun : (fun t : ℝ ↦ simonsNumVec n (γ t) i) =
              fun t : ℝ ↦ -simonsNegQuad n (γ t) * (γ t) i := by
            ext t; simp [simonsNumVec_def, h4, h8]
          rw [hfun]
          have hm := hq_d.fun_neg.fun_mul hzi_d
          simp only [h4, h8, h48, and_self, ↓reduceIte] at hm ⊢
          refine hm.congr_deriv ?_
          simp [γ, q]; ring
        · have hfun : (fun t : ℝ ↦ simonsNumVec n (γ t) i) = fun _ : ℝ ↦ 0 := by
            ext t; simp [simonsNumVec_def, h4, h8]
          rw [hfun]; simp [h4, h8, hasDerivAt_const]
    have hcomp2 := hrpow_d.fun_mul hW_d
    have hfun_eq : (fun t : ℝ ↦
        (simonsPosQuad n (γ t) ^ 3 + simonsNegQuad n (γ t) ^ 3 + δ) ^ (-(1 / 2 : ℝ)) *
          simonsNumVec n (γ t) i) = fun t : ℝ ↦ simonsCalibVec n δ (γ t) i := by
      ext t; simp [simonsCalibVec_def, simonsNumVec]
    rw [hfun_eq] at hcomp2
    have heq := hcomp1.unique hcomp2
    have hB_rel : B ^ (-(1 / 2 : ℝ)) = B ^ (-(3 / 2 : ℝ)) * B := by
      conv_rhs => rhs; rw [← Real.rpow_one B]
      rw [← Real.rpow_add hB_pos]; congr 1; ring
    rw [heq]
    have hγ0 : simonsNumVec n (γ 0) i = simonsNumVec n z i := by simp [γ]
    have hB0 : simonsPosQuad n (γ 0) ^ 3 + simonsNegQuad n (γ 0) ^ 3 + δ = B := by
      simp [γ, B, p, q]
    rw [hγ0, hB0, hB_rel]
    by_cases h4 : i.val < 4
    · have hn48 : ¬ (4 ≤ i.val ∧ i.val < 8) := by omega
      simp only [simonsNumVec_def, h4, hn48, ↓reduceIte]
      dsimp only [p]
      ring
    · by_cases h8 : i.val < 8
      · have h48 : 4 ≤ i.val ∧ i.val < 8 := ⟨by omega, h8⟩
        simp only [simonsNumVec_def, h4, h8, h48, and_self, ↓reduceIte]
        dsimp only [q]
        ring
      · simp only [simonsNumVec_def, h4, h8, ↓reduceIte]
        ring
  simp only [Matrix.diag]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
  change B ^ (-(3 / 2 : ℝ)) * _ = B ^ (-(3 / 2 : ℝ)) *
    (3 * (p + q) * (p - q) ^ 3 + 6 * δ * (p - q))
  congr 1
  have hsplit1 :
      (∑ i : Fin n,
          (B * (if i.val < 4 then p + 2 * z i ^ 2
                else if i.val < 8 then -(q + 2 * z i ^ 2) else 0) -
            (1 / 2 : ℝ) *
              (if i.val < 4 then 6 * p ^ 3 * z i ^ 2
               else if i.val < 8 then -6 * q ^ 3 * z i ^ 2 else 0))) =
        B * (∑ i : Fin n, if i.val < 4 then p else 0) +
          2 * B * p -
          B * (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then q else 0) -
          2 * B * q -
          3 * p ^ 3 * p + 3 * q ^ 3 * q := by
    have h_pconst : (∑ i : Fin n, if i.val < 4 then p + 2 * z i ^ 2 else 0) =
        (∑ i : Fin n, if i.val < 4 then p else 0) + 2 * p := by
      conv_rhs => rhs; dsimp only [p]; rw [simonsPosQuad_def, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    have h_qconst : (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then q + 2 * z i ^ 2 else 0) =
        (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then q else 0) + 2 * q := by
      conv_rhs => rhs; dsimp only [q]; rw [simonsNegQuad_def, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    have h_p3 : (∑ i : Fin n, if i.val < 4 then 6 * p ^ 3 * z i ^ 2 else 0) = 6 * p ^ 3 * p := by
      conv_rhs => rhs; dsimp only [p]; rw [simonsPosQuad_def]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    have h_q3 : (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then 6 * q ^ 3 * z i ^ 2 else 0) =
        6 * q ^ 3 * q := by
      conv_rhs => rhs; dsimp only [q]; rw [simonsNegQuad_def]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    have h_w1 :
        (∑ i : Fin n,
          if i.val < 4 then p + 2 * z i ^ 2
          else if i.val < 8 then -(q + 2 * z i ^ 2) else 0) =
          (∑ i : Fin n, if i.val < 4 then p + 2 * z i ^ 2 else 0) -
            (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then q + 2 * z i ^ 2 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h4 : i.val < 4
      · have hn48 : ¬ (4 ≤ i.val ∧ i.val < 8) := by omega
        simp [h4, hn48]
      · by_cases h8 : i.val < 8
        · have h48 : 4 ≤ i.val ∧ i.val < 8 := ⟨by omega, h8⟩
          simp [h4, h8, h48]
        · simp [h4, h8]
    have h_w2 :
        (∑ i : Fin n,
          if i.val < 4 then 6 * p ^ 3 * z i ^ 2
          else if i.val < 8 then -6 * q ^ 3 * z i ^ 2 else 0) =
          (∑ i : Fin n, if i.val < 4 then 6 * p ^ 3 * z i ^ 2 else 0) -
            (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then 6 * q ^ 3 * z i ^ 2 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h4 : i.val < 4
      · have hn48 : ¬ (4 ≤ i.val ∧ i.val < 8) := by omega
        simp [h4, hn48]
      · by_cases h8 : i.val < 8
        · have h48 : 4 ≤ i.val ∧ i.val < 8 := ⟨by omega, h8⟩
          simp [h4, h8, h48]
        · simp [h4, h8]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h_w1, h_w2,
      h_pconst, h_qconst, h_p3, h_q3]
    ring
  have hc1 : (∑ i : Fin n, if i.val < 4 then p else 0) = 4 * p := by
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_lt_four hn, nsmul_eq_mul]
    norm_num
  have hc2 : (∑ i : Fin n, if 4 ≤ i.val ∧ i.val < 8 then q else 0) = 4 * q := by
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_four_to_eight hn, nsmul_eq_mul]
    norm_num
  rw [hsplit1, hc1, hc2]
  dsimp only [B]
  ring

/-- On `solidSimonsCone n`, the divergence of `simonsCalibVec n δ` (`8 ≤ n`, `δ > 0`) is `≤ 0`. -/
theorem trace_fderiv_simonsCalibVec_nonpos_of_mem {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ solidSimonsCone n) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (simonsCalibVec n δ) z :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≤ 0 := by
  rw [trace_fderiv_simonsCalibVec hn hδ z]
  have hp := simonsPosQuad_nonneg n z
  have hq := simonsNegQuad_nonneg n z
  have hlt : simonsPosQuad n z < simonsNegQuad n z := hz
  have hden_nn : 0 ≤ (simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3 + δ) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_nonneg (simonsDenom_pos n hδ z).le _
  have hsub_neg : simonsPosQuad n z - simonsNegQuad n z < 0 := sub_neg.mpr hlt
  have hpow3_nonpos : (simonsPosQuad n z - simonsNegQuad n z) ^ 3 ≤ 0 := by
    nlinarith [sq_nonneg (simonsPosQuad n z - simonsNegQuad n z)]
  refine mul_nonpos_of_nonneg_of_nonpos hden_nn ?_
  nlinarith

/-- Outside `solidSimonsCone n`, the divergence of `simonsCalibVec n δ` (`8 ≤ n`, `δ > 0`) is
`≥ 0`. -/
theorem trace_fderiv_simonsCalibVec_nonneg_of_notMem {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∉ solidSimonsCone n) :
    0 ≤ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (simonsCalibVec n δ) z :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  rw [trace_fderiv_simonsCalibVec hn hδ z]
  have hp := simonsPosQuad_nonneg n z
  have hq := simonsNegQuad_nonneg n z
  have hge : simonsNegQuad n z ≤ simonsPosQuad n z := le_of_not_gt hz
  have hden_nn : 0 ≤ (simonsPosQuad n z ^ 3 + simonsNegQuad n z ^ 3 + δ) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_nonneg (simonsDenom_pos n hδ z).le _
  have hsub_nn : 0 ≤ simonsPosQuad n z - simonsNegQuad n z := sub_nonneg.mpr hge
  have hpow3_nn : 0 ≤ (simonsPosQuad n z - simonsNegQuad n z) ^ 3 := pow_nonneg hsub_nn 3
  refine mul_nonneg hden_nn ?_
  nlinarith

end CalibrationCalculus

section LocallyFinitePerimeter

private lemma integral_deriv_indicator_Ioo_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hbdd : ∀ t, |ψ t| ≤ 1) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioo (-a) a, deriv ψ t ≤ 2 := by
  have hftc : ∫ t in (-a)..a, deriv ψ t = ψ a - ψ (-a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hψ.differentiable one_ne_zero t).hasDerivAt)
      ((hψ.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    hftc]
  have h1 := (abs_le.mp (hbdd a)).2
  have h2 := (abs_le.mp (hbdd (-a))).1
  linarith

private lemma integral_deriv_univ_eq_zero {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {R : ℝ} (hR : 0 < R) (hzero : ∀ t, R ≤ |t| → ψ t = 0) :
    ∫ t : ℝ, deriv ψ t = 0 := by
  have hsupp : Function.support (deriv ψ) ⊆ Ioo (-R) R := by
    intro t ht
    rw [Function.mem_support] at ht
    by_contra hnot
    have hge : R ≤ |t| := by
      rw [mem_Ioo, not_and_or] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    by_cases hgt : R < |t|
    · have hev : ψ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        have hopen : IsOpen {s : ℝ | R < |s|} :=
          isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hgt] with s hs using hzero s (le_of_lt hs)
      exact ht (by rw [hev.deriv_eq, deriv_const])
    · have habs : |t| = R := le_antisymm (not_lt.mp hgt) hge
      have hd_cont : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
      by_cases ht0 : 0 ≤ t
      · have hts : t = R := by rwa [abs_of_nonneg ht0] at habs
        rw [hts] at ht
        have hseq : ∀ k : ℕ, deriv ψ (R + 1 / ((k : ℝ) + 1)) = 0 := fun k ↦ by
          have hs_gt : R < |R + 1 / ((k : ℝ) + 1)| := by
            have hk : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
            rw [abs_of_pos (by positivity)]; linarith
          have hev : ψ =ᶠ[𝓝 (R + 1 / ((k : ℝ) + 1))] fun _ ↦ (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs_gt] with u hu
              using hzero u (le_of_lt hu)
          rw [hev.deriv_eq, deriv_const]
        have htend : Tendsto (fun k : ℕ ↦ R + 1 / ((k : ℝ) + 1)) atTop (𝓝 R) := by
          conv_rhs => rw [← add_zero R]
          exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hlim := hd_cont.continuousAt.tendsto.comp htend
        simp only [Function.comp_def, hseq] at hlim
        exact ht (tendsto_nhds_unique hlim tendsto_const_nhds)
      · push Not at ht0
        have hts : t = -R := by rw [abs_of_neg ht0] at habs; linarith
        rw [hts] at ht
        have hseq : ∀ k : ℕ, deriv ψ (-R - 1 / ((k : ℝ) + 1)) = 0 := fun k ↦ by
          have hs_gt : R < |-R - 1 / ((k : ℝ) + 1)| := by
            have hk : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
            have heq_neg : -R - 1 / ((k : ℝ) + 1) = -(R + 1 / ((k : ℝ) + 1)) := by ring
            rw [heq_neg, abs_neg, abs_of_pos (by positivity)]; linarith
          have hev : ψ =ᶠ[𝓝 (-R - 1 / ((k : ℝ) + 1))] fun _ ↦ (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs_gt] with u hu
              using hzero u (le_of_lt hu)
          rw [hev.deriv_eq, deriv_const]
        have htend : Tendsto (fun k : ℕ ↦ -R - 1 / ((k : ℝ) + 1)) atTop (𝓝 (-R)) := by
          conv_rhs => rw [← sub_zero (-R)]
          exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hlim := hd_cont.continuousAt.tendsto.comp htend
        simp only [Function.comp_def, hseq] at hlim
        exact ht (tendsto_nhds_unique hlim tendsto_const_nhds)
  have heq : ∫ t : ℝ, deriv ψ t = ∫ t in Ioo (-R) R, deriv ψ t := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioo (-R) R
    · simp [ht]
    · have h0 : deriv ψ t = 0 := Function.notMem_support.mp (mt (fun h ↦ hsupp h) ht)
      simp [ht, h0]
  have hftc : ∫ t in (-R)..R, deriv ψ t = ψ R - ψ (-R) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hψ.differentiable one_ne_zero t).hasDerivAt)
      ((hψ.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [heq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    hftc, hzero R (by rw [abs_of_pos hR]), hzero (-R) (by rw [abs_neg, abs_of_pos hR]), sub_self]

private lemma integral_deriv_compl_Icc_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hbdd : ∀ t, |ψ t| ≤ 1) {R : ℝ} (hR : 0 < R) (hzero : ∀ t, R ≤ |t| → ψ t = 0)
    {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in (Icc (-a) a)ᶜ, deriv ψ t ≤ 2 := by
  have hcpt : HasCompactSupport (deriv ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro t ht
    rw [Function.mem_support] at ht
    by_contra hnot
    have hgt : R < |t| := by
      rw [mem_Icc, not_and_or] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hev : ψ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        using hzero s (le_of_lt hs)
    exact ht (by rw [hev.deriv_eq, deriv_const])
  have hint : Integrable (deriv ψ) volume :=
    (hψ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcpt
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hae : ((Icc (-0 : ℝ) 0)ᶜ : Set ℝ) =ᵐ[volume] univ := by
      rw [neg_zero, Icc_self]
      exact ae_eq_univ.mpr (by simp)
    rw [Measure.restrict_congr_set hae, Measure.restrict_univ,
      integral_deriv_univ_eq_zero hψ hR hzero]
    norm_num
  · have htot := integral_deriv_univ_eq_zero hψ hR hzero
    have hsplit : ∫ t : ℝ, deriv ψ t =
        (∫ t in Icc (-a) a, deriv ψ t) + ∫ t in (Icc (-a) a)ᶜ, deriv ψ t := by
      rw [← integral_add_compl measurableSet_Icc hint]
    have hIcc_eq : ∫ t in Icc (-a) a, deriv ψ t = ∫ t in Ioo (-a) a, deriv ψ t :=
      integral_Icc_eq_integral_Ioo
    have hψ_neg : ContDiff ℝ 1 (fun x ↦ -ψ x) := contDiff_neg.comp hψ
    have hneg_le := integral_deriv_indicator_Ioo_le hψ_neg
      (fun t ↦ by simpa using hbdd t) ha_pos
    have hneg_eq : ∫ t in Ioo (-a) a, deriv (fun x ↦ -ψ x) t =
        -∫ t in Ioo (-a) a, deriv ψ t := by
      have hcongr : ∀ t, deriv (fun x ↦ -ψ x) t = -deriv ψ t := fun _ ↦ deriv.fun_neg
      simp_rw [hcongr, integral_neg]
    linarith

/-- For every `n : ℕ`, `MeasureTheory.solidSimonsCone n` has locally finite perimeter on `⊤`. -/
theorem hasLocallyFinitePerimeterOn_solidSimonsCone (n : ℕ) :
    PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (solidSimonsCone n) := by
  have hmeas := measurableSet_solidSimonsCone n
  have hu_am : AEMeasurable ((solidSimonsCone n).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))
      volume := aemeasurable_const.indicator hmeas
  have hloc : LocallyIntegrableOn
      ((solidSimonsCone n).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume :=
    ((locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _).mono hu_am.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ solidSimonsCone n <;> simp [hx])
  refine ⟨hloc, fun K hK _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨⊤, subset_univ _, ?_⟩
    rw [← TauCeti.perimeter_def, TauCeti.perimeter_eq_iSup hmeas.nullMeasurableSet]
    have hzero (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 0))), EuclideanSpace ℝ (Fin 0))) :
        ∫ x in solidSimonsCone 0, divergenceCLM φ x = 0 := by
      have hpt : ∀ x ∈ solidSimonsCone 0, divergenceCLM φ x = 0 := fun x _ ↦ by
        rw [divergenceCLM_apply]
        have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
        simp [Subsingleton.elim (fderiv ℝ (φ : _ → _) x) 0]
      rw [setIntegral_congr_fun hmeas hpt]
      simp
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 0)) (iSup₂_le fun φ _ ↦ ?_)
    rw [hzero φ]
  · set k := n - 1
    have hk_eq : k + 1 = n := Nat.sub_add_cancel hn_pos
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let R : ℝ := max R₀ 0 + 1
    have hR_pos : 0 < R := by positivity
    let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 R, isOpen_ball⟩
    refine ⟨U, hR₀.trans (closedBall_subset_ball
      (by simp only [R]; linarith [le_max_left R₀ 0])), ?_⟩
    rw [← TauCeti.perimeter_def, TauCeti.perimeter_eq_iSup hmeas.nullMeasurableSet]
    refine ne_top_of_le_ne_top
      (ENNReal.ofReal_ne_top (r := 2 * (n : ℝ) * (2 * R) ^ k))
      (iSup₂_le fun φ hφ1 ↦ ENNReal.ofReal_le_ofReal ?_)
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hdiv_sum (x : EuclideanSpace ℝ (Fin n)) :
        divergenceCLM φ x =
          ∑ i : Fin n, deriv (fun t : ℝ ↦
            (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
              (x + t • EuclideanSpace.single i 1) i) 0 := by
      rw [divergenceCLM_apply_eq_sum b.toBasis]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd : DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (Fin n) ↦ b.toBasis.repr (φ y) i) x :=
        ((b.toBasis.coord i).toContinuousLinearMap.contDiff.comp φ.contDiff).differentiable
          (by simp) x
      have hγ : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i 1) (0 : ℝ) :=
        (((hasDerivAt_id' (0 : ℝ)).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add x).congr_deriv (one_smul ℝ _)
      have hline := (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)).deriv
      have hbi : b.toBasis i = EuclideanSpace.single i (1 : ℝ) := by simp [b]
      have hfn : ((fun y ↦ b.toBasis.repr (φ y) i) ∘
          fun t : ℝ ↦ x + t • EuclideanSpace.single i 1) =
          fun t : ℝ ↦ (φ : _ → _) (x + t • EuclideanSpace.single i 1) i := by
        ext t; simp [b]
      rw [hd.lineDeriv_eq_fderiv, hbi, ← hline, hfn]
    have hint_coord (i : Fin n) :
        IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
          deriv (fun t : ℝ ↦ (φ : _ → _) (x + t • EuclideanSpace.single i 1) i) 0)
          (solidSimonsCone n) volume := by
      have hcd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ (φ : _ → _) x i) :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp φ.contDiff
      have heq_fn : (fun x : EuclideanSpace ℝ (Fin n) ↦
          deriv (fun t : ℝ ↦ (φ : _ → _) (x + t • EuclideanSpace.single i 1) i) 0) =
          fun x ↦ fderiv ℝ (fun y ↦ (φ : _ → _) y i) x (EuclideanSpace.single i 1) := by
        ext x
        have hγ : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i 1) (0 : ℝ) :=
          (((hasDerivAt_id' (0 : ℝ)).smul_const
            (EuclideanSpace.single i (1 : ℝ))).const_add x).congr_deriv (one_smul ℝ _)
        exact ((hcd.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
          (0 : ℝ) hγ (by simp)).deriv
      rw [heq_fn]
      have hcont : Continuous (fun x ↦
          fderiv ℝ (fun y ↦ (φ : _ → _) y i) x (EuclideanSpace.single i 1)) :=
        (hcd.continuous_fderiv (by simp)).clm_apply continuous_const
      have hcpt : HasCompactSupport (fun x ↦
          fderiv ℝ (fun y ↦ (φ : _ → _) y i) x (EuclideanSpace.single i 1)) := by
        refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact ?_
        intro x hx
        rw [Function.mem_support] at hx
        by_contra hnot
        have hev : (φ : _ → _) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hev_i : (fun y ↦ (φ : _ → _) y i) =ᶠ[𝓝 x] 0 := hev.mono fun y hy ↦ by simp [hy]
        exact hx (by rw [hev_i.fderiv_eq]; simp)
      exact (hcont.integrable_of_hasCompactSupport hcpt).integrableOn
    have hsum_int : ∫ x in solidSimonsCone n, divergenceCLM φ x =
        ∑ i : Fin n, ∫ x in solidSimonsCone n,
          deriv (fun t : ℝ ↦ (φ : _ → _) (x + t • EuclideanSpace.single i 1) i) 0 := by
      simp_rw [hdiv_sum]
      exact integral_finsetSum Finset.univ fun i _ ↦ hint_coord i
    rw [hsum_int]
    have hcoord_le (i : Fin n) :
        ∫ x in solidSimonsCone n,
          deriv (fun t : ℝ ↦ (φ : _ → _) (x + t • EuclideanSpace.single i 1) i) 0 ≤
          2 * (2 * R) ^ k := by
      let i' : Fin (k + 1) := finCongr hk_eq.symm i
      let e_cong := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (finCongr hk_eq)
      let e_lp := MeasurableEquiv.toLp 2 (Fin n → ℝ)
      have hmp1 : MeasurePreserving (e_lp ∘ e_cong) volume volume :=
        (PiLp.volume_preserving_toLp (Fin n)).comp
          (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) (finCongr hk_eq))
      let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i'
      have hmp2 : MeasurePreserving e2.symm (volume.prod volume) volume := by
        rw [← Measure.volume_eq_prod]
        exact (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i').symm
      let emb : ℝ × (Fin k → ℝ) → EuclideanSpace ℝ (Fin n) := fun p ↦ e_lp (e_cong (e2.symm p))
      have hmp_emb : MeasurePreserving emb (volume.prod volume) volume := hmp1.comp hmp2
      have hemb_meas : MeasurableEmbedding emb :=
        e_lp.measurableEmbedding.comp
          (e_cong.measurableEmbedding.comp e2.symm.measurableEmbedding)
      have hemb_apply (t : ℝ) (w : Fin k → ℝ) (j : Fin n) :
          (emb (t, w) j : ℝ) =
            Fin.insertNth (α := fun _ : Fin (k + 1) ↦ ℝ) i' t w (finCongr hk_eq.symm j) := by
        have hj_eq : finCongr hk_eq (finCongr hk_eq.symm j) = j := by simp
        have hcong := MeasurableEquiv.piCongrLeft_apply_apply (finCongr hk_eq)
          (β := fun _ : Fin n ↦ ℝ) (e2.symm (t, w)) (finCongr hk_eq.symm j)
        rw [hj_eq] at hcong
        dsimp only [emb, e_lp, e_cong]
        rw [MeasurableEquiv.toLp_apply, WithLp.ofLp_toLp, hcong]
        simp [e2]
      let g : EuclideanSpace ℝ (Fin n) → ℝ :=
        (solidSimonsCone n).indicator fun x ↦
          deriv (fun t : ℝ ↦ (φ : _ → _) (x + t • EuclideanSpace.single i 1) i) 0
      have hg_int : Integrable g volume := (integrable_indicator_iff hmeas).mpr (hint_coord i)
      have hg_prod : Integrable (fun p ↦ g (emb p)) (volume.prod volume) :=
        (hmp_emb.integrable_comp_emb hemb_meas).mpr hg_int
      rw [← integral_indicator hmeas, ← hmp_emb.integral_comp hemb_meas,
        integral_prod_symm (fun p ↦ g (emb p)) hg_prod]
      let box : Set (Fin k → ℝ) := Icc (fun _ ↦ -R) (fun _ ↦ R)
      have hbox_meas : MeasurableSet box := measurableSet_Icc
      have hbox_vol : volume.real box = (2 * R) ^ k := by
        rw [Measure.real, Real.volume_Icc_pi_toReal (fun _ ↦ by linarith)]
        simp [show R - -R = 2 * R by ring]
      have hemb_line (w : Fin k → ℝ) (t s : ℝ) :
          emb (t, w) + s • EuclideanSpace.single i 1 = emb (t + s, w) := by
        ext j
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hemb_apply, hemb_apply]
        by_cases hji : j = i
        · subst hji
          have hj' : finCongr hk_eq.symm j = i' := rfl
          rw [hj', Fin.insertNth_apply_same, Fin.insertNth_apply_same]; simp
        · have hne : finCongr hk_eq.symm j ≠ i' := fun h ↦ hji ((finCongr hk_eq.symm).injective h)
          obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
          rw [← hm, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          simp [hji]
      have hslice_le (w : Fin k → ℝ) :
          ∫ t : ℝ, g (emb (t, w)) ≤ box.indicator (fun _ ↦ (2 : ℝ)) w := by
        let ψ : ℝ → ℝ := fun t ↦ (φ : _ → _) (emb (t, w)) i
        have hψ_cd : ContDiff ℝ 1 ψ := by
          have hlin : ContDiff ℝ ∞ (fun t : ℝ ↦ emb (t, w)) := by
            have h0 : (fun t : ℝ ↦ emb (t, w)) =
                fun t : ℝ ↦ emb (0, w) + t • EuclideanSpace.single i 1 := by
              ext t j; have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) (hemb_line w 0 t)
              simpa using this.symm
            rw [h0]
            exact contDiff_const.add
              ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
                (EuclideanSpace.single i (1 : ℝ))).contDiff)
          exact (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
            φ.contDiff).comp hlin).of_le (by simp)
        have hderiv_eq (t : ℝ) :
            deriv (fun s : ℝ ↦ (φ : _ → _) (emb (t, w) + s • EuclideanSpace.single i 1) i) 0 =
              deriv ψ t := by
          simp_rw [hemb_line w t]
          have hd := (hψ_cd.differentiable one_ne_zero t).hasDerivAt
          have hsh : HasDerivAt (fun s : ℝ ↦ t + s) 1 (0 : ℝ) :=
            (hasDerivAt_id' (0 : ℝ)).const_add t
          exact ((hd.comp_of_eq (0 : ℝ) hsh (by simp)).deriv).trans (mul_one _)
        have hnorm_emb (t : ℝ) :
            ‖emb (t, w)‖ ^ 2 = t ^ 2 + ∑ m : Fin k, (w m) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hbij : (∑ j : Fin n, ‖emb (t, w) j‖ ^ 2) =
              ∑ j' : Fin (k + 1),
                (Fin.insertNth (α := fun _ : Fin (k + 1) ↦ ℝ) i' t w j') ^ 2 := by
            refine Fintype.sum_equiv (finCongr hk_eq.symm) _ _ fun j ↦ ?_
            rw [Real.norm_eq_abs, sq_abs, hemb_apply]
          rw [hbij, Fin.sum_univ_succAbove _ i']
          simp
        by_cases hw : w ∈ box
        · rw [indicator_of_mem hw]
          have hψ_bdd (t : ℝ) : |ψ t| ≤ 1 := by
            have h1 : |ψ t| ≤ ‖φ (emb (t, w))‖ := by
              simpa [ψ, Real.norm_eq_abs] using PiLp.norm_apply_le (φ (emb (t, w))) i
            exact h1.trans (hφ1 _)
          have hψ_zero (t : ℝ) (htR : R ≤ |t|) : ψ t = 0 := by
            have hnotin : emb (t, w) ∉ (U : Set _) := by
              rw [Opens.coe_mk, mem_ball_zero_iff, not_lt]
              have ht2 : R ^ 2 ≤ t ^ 2 :=
                sq_le_sq.mpr (by rwa [abs_of_pos hR_pos] : |R| ≤ |t|)
              have hsum_nn : 0 ≤ ∑ m : Fin k, (w m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              have hsq : R ^ 2 ≤ ‖emb (t, w)‖ ^ 2 := by rw [hnorm_emb]; linarith
              nlinarith [norm_nonneg (emb (t, w))]
            have h0 : (φ : _ → _) (emb (t, w)) = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦ hnotin (φ.tsupport_subset hm)
            simp [ψ, h0]
          let w0 : EuclideanSpace ℝ (Fin n) := emb (0, w)
          let P0 : ℝ := ∑ j : Fin n, if j ≠ i ∧ j.val < 4 then (w0 j) ^ 2 else 0
          let Q0 : ℝ := ∑ j : Fin n, if j ≠ i ∧ 4 ≤ j.val ∧ j.val < 8 then (w0 j) ^ 2 else 0
          have hwi : (w0 i : ℝ) = 0 := by
            dsimp only [w0]; rw [hemb_apply]
            change Fin.insertNth (α := fun _ : Fin (k + 1) ↦ ℝ) i' 0 w i' = 0
            simp
          have hp_t (t : ℝ) :
              simonsPosQuad n (emb (t, w)) = P0 + if i.val < 4 then t ^ 2 else 0 := by
            have h0 : w0 + t • EuclideanSpace.single i (1 : ℝ) = emb (t, w) := by
              simpa [w0] using hemb_line w 0 t
            rw [← h0, simonsPosQuad_def]
            dsimp only [P0]
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
              ← Finset.sum_erase_add _
                (fun j : Fin n ↦ if j ≠ i ∧ j.val < 4 then (w0 j) ^ 2 else 0)
                (Finset.mem_univ i)]
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
            congr 1
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hne : j ≠ i := Finset.ne_of_mem_erase hj
              simp [hne]
            · simp [hwi]
          have hq_t (t : ℝ) :
              simonsNegQuad n (emb (t, w)) = Q0 + if 4 ≤ i.val ∧ i.val < 8 then t ^ 2 else 0 := by
            have h0 : w0 + t • EuclideanSpace.single i (1 : ℝ) = emb (t, w) := by
              simpa [w0] using hemb_line w 0 t
            rw [← h0, simonsNegQuad_def]
            dsimp only [Q0]
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
              ← Finset.sum_erase_add _
                (fun j : Fin n ↦ if j ≠ i ∧ 4 ≤ j.val ∧ j.val < 8 then (w0 j) ^ 2 else 0)
                (Finset.mem_univ i)]
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
            congr 1
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hne : j ≠ i := Finset.ne_of_mem_erase hj
              simp [hne]
            · simp [hwi]
          let S_w : Set ℝ := {t : ℝ | emb (t, w) ∈ solidSimonsCone n}
          have hg_eq : (fun t : ℝ ↦ g (emb (t, w))) = S_w.indicator (deriv ψ) := by
            ext t
            by_cases htS : emb (t, w) ∈ solidSimonsCone n
            · simp only [g, S_w, mem_ofPred, htS, indicator_of_mem]
              exact hderiv_eq t
            · simp [g, S_w, htS]
          rw [hg_eq]
          by_cases h4 : i.val < 4
          · have hn48 : ¬ (4 ≤ i.val ∧ i.val < 8) := by omega
            by_cases hQP : 0 < Q0 - P0
            · set a := Real.sqrt (Q0 - P0)
              have ha_pos : 0 < a := Real.sqrt_pos.mpr hQP
              have hSw : S_w = Ioo (-a) a := by
                ext t
                rw [mem_ofPred, solidSimonsCone_def, mem_ofPred, hp_t, hq_t]
                simp only [h4, hn48, ↓reduceIte, add_zero, mem_Ioo]
                rw [← abs_lt, ← sq_lt_sq₀ (abs_nonneg t) ha_pos.le, sq_abs,
                  Real.sq_sqrt hQP.le]
                constructor <;> intro h <;> linarith
              rw [hSw, integral_indicator measurableSet_Ioo]
              exact integral_deriv_indicator_Ioo_le hψ_cd hψ_bdd ha_pos
            · have hSw : S_w = ∅ := by
                ext t
                rw [mem_ofPred, solidSimonsCone_def, mem_ofPred, hp_t, hq_t]
                simp only [h4, hn48, ↓reduceIte, add_zero, mem_empty_iff_false,
                  iff_false, not_lt]
                nlinarith [sq_nonneg t]
              rw [hSw]; simp
          · by_cases h8 : i.val < 8
            · have h48 : 4 ≤ i.val ∧ i.val < 8 := ⟨by omega, h8⟩
              by_cases hPQ : 0 ≤ P0 - Q0
              · set a := Real.sqrt (P0 - Q0)
                have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
                have hSw : S_w = (Icc (-a) a)ᶜ := by
                  ext t
                  rw [mem_ofPred, solidSimonsCone_def, mem_ofPred, mem_compl_iff, mem_Icc,
                    hp_t, hq_t]
                  simp only [h4, h48, and_self, ↓reduceIte, add_zero]
                  rw [← abs_le, not_le, ← sq_lt_sq₀ ha_nn (abs_nonneg t), sq_abs,
                    Real.sq_sqrt hPQ]
                  constructor <;> intro h <;> linarith
                rw [hSw, integral_indicator measurableSet_Icc.compl]
                exact integral_deriv_compl_Icc_le hψ_cd hψ_bdd hR_pos hψ_zero ha_nn
              · have hSw : S_w = univ := by
                  ext t
                  rw [mem_ofPred, solidSimonsCone_def, mem_ofPred, hp_t, hq_t]
                  simp only [h4, h48, and_self, ↓reduceIte, add_zero, mem_univ, iff_true]
                  nlinarith [sq_nonneg t]
                rw [hSw, indicator_univ, integral_deriv_univ_eq_zero hψ_cd hR_pos hψ_zero]
                norm_num
            · have hn48 : ¬ (4 ≤ i.val ∧ i.val < 8) := by omega
              by_cases hPQ : P0 < Q0
              · have hSw : S_w = univ := by
                  ext t
                  rw [mem_ofPred, solidSimonsCone_def, mem_ofPred, hp_t, hq_t]
                  simp [h4, hn48, hPQ]
                rw [hSw, indicator_univ, integral_deriv_univ_eq_zero hψ_cd hR_pos hψ_zero]
                norm_num
              · have hSw : S_w = ∅ := by
                  ext t
                  rw [mem_ofPred, solidSimonsCone_def, mem_ofPred, hp_t, hq_t]
                  simp [h4, hn48, hPQ]
                rw [hSw]; simp
        · rw [indicator_of_notMem hw]
          have hall_zero : ∀ t : ℝ, g (emb (t, w)) = 0 := by
            intro t
            obtain ⟨m, hmR⟩ : ∃ m : Fin k, w m ∉ Icc (-R) R := by
              by_contra hall
              push Not at hall
              exact hw (mem_Icc.mpr ⟨fun m ↦ (mem_Icc.mp (hall m)).1,
                fun m ↦ (mem_Icc.mp (hall m)).2⟩)
            have hwm_gt : R < |w m| := by
              rw [mem_Icc, not_and_or] at hmR
              rcases hmR with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_nonneg (by linarith)]; linarith
            have hev_zero : (fun s : ℝ ↦ (φ : _ → _) (emb (t, w) + s • EuclideanSpace.single i 1) i)
                =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
              refine Eventually.of_forall fun s ↦ ?_
              dsimp only
              have hnotin : emb (t + s, w) ∉ (U : Set _) := by
                rw [Opens.coe_mk, mem_ball_zero_iff, not_lt]
                have hwm2 : R ^ 2 < (w m) ^ 2 :=
                  sq_lt_sq.mpr (by rwa [abs_of_pos hR_pos] : |R| < |w m|)
                have hm_le : (w m) ^ 2 ≤ ∑ l : Fin k, (w l) ^ 2 :=
                  Finset.single_le_sum (fun l _ ↦ sq_nonneg (w l)) (Finset.mem_univ m)
                have hsq : R ^ 2 < ‖emb (t + s, w)‖ ^ 2 := by
                  rw [hnorm_emb]; nlinarith [sq_nonneg (t + s)]
                nlinarith [norm_nonneg (emb (t + s, w))]
              rw [hemb_line w t s]
              have h0 : (φ : _ → _) (emb (t + s, w)) = 0 :=
                image_eq_zero_of_notMem_tsupport fun hm' ↦ hnotin (φ.tsupport_subset hm')
              simp [h0]
            by_cases htS : emb (t, w) ∈ solidSimonsCone n
            · simp only [g, htS, indicator_of_mem]
              rw [hev_zero.deriv_eq, deriv_const]
            · simp [g, htS]
          simp [hall_zero]
      have hint_w : Integrable (fun w : Fin k → ℝ ↦ ∫ t : ℝ, g (emb (t, w))) volume :=
        hg_prod.integral_prod_right
      have hint_box : Integrable (box.indicator fun _ : Fin k → ℝ ↦ (2 : ℝ)) volume := by
        rw [integrable_indicator_iff hbox_meas]
        have hbox_fin : volume box < ⊤ := by
          rw [Real.volume_Icc_pi]
          simp [ENNReal.ofReal_lt_top]
        exact integrableOn_const hbox_fin.ne
      calc (∫ w : Fin k → ℝ, ∫ t : ℝ, g (emb (t, w)))
          ≤ ∫ w : Fin k → ℝ, box.indicator (fun _ ↦ (2 : ℝ)) w :=
            integral_mono hint_w hint_box hslice_le
        _ = 2 * (2 * R) ^ k := by
            rw [integral_indicator hbox_meas, setIntegral_const, smul_eq_mul, mul_comm, hbox_vol]
    calc (∑ i : Fin n, ∫ x in solidSimonsCone n,
            deriv (fun t : ℝ ↦ (φ : _ → _) (x + t • EuclideanSpace.single i 1) i) 0)
        ≤ ∑ _i : Fin n, 2 * (2 * R) ^ k := Finset.sum_le_sum fun i _ ↦ hcoord_le i
      _ = 2 * (n : ℝ) * (2 * R) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end LocallyFinitePerimeter

section SimpLemmas

@[simp]
theorem simonsPosQuad_zero (n : ℕ) : simonsPosQuad n 0 = 0 := by
  simp [simonsPosQuad_def]

@[simp]
theorem simonsNegQuad_zero (n : ℕ) : simonsNegQuad n 0 = 0 := by
  simp [simonsNegQuad_def]

@[simp]
theorem notMem_solidSimonsCone_zero (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ solidSimonsCone n := by
  simp [solidSimonsCone_def]

@[simp]
theorem simonsNumVec_zero (n : ℕ) : simonsNumVec n 0 = 0 := by
  apply PiLp.ext
  intro i
  simp [simonsNumVec_def]

@[simp]
theorem simonsCalibVec_zero (n : ℕ) (δ : ℝ) : simonsCalibVec n δ 0 = 0 := by
  rw [simonsCalibVec_eq_smul_simonsNumVec, simonsNumVec_zero, smul_zero]

end SimpLemmas

end MeasureTheory

end
