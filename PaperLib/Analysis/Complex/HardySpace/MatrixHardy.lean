/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix-Valued Hardy Spaces, Outer Uniqueness, and Intersection of Past and Future

This module develops the matrix-valued boundary and disk Hardy space $H_2^{m \times n}$ modeled
directly on `Matrix m n TauCeti.HardySpace` over the unit circle `UnitAddCircle` equipped with
normalized Haar measure `AddCircle.haarAddCircle (T := 1)`, together with outer matrix Hardy
functions, uniqueness up to a constant right unitary factor, the elementary matrix log-determinant
bound, integrability of $\log |\det w|$ for integrable matrix weights with integrable inverse, and
the intersection of past and future (`eq:IPF`).

## Main declarations

- `Matrix.boundaryHardy`, `Matrix.diskHardy`, `Matrix.hardyCoeff`, `Matrix.constHardy`: boundary
  value, holomorphic disk extension, nonnegative Fourier coefficients, and constant embedding for
  `Matrix m n TauCeti.HardySpace`.
- `Matrix.hasSum_diskHardy`, `Matrix.differentiableOn_diskHardy`,
  `Matrix.tendsto_radialSlice_boundaryHardy`: power-series expansion, holomorphy on the open unit
  disk, and $L^2$ radial convergence to the boundary values.
- `Matrix.integrable_mul_boundaryHardy`, `Matrix.fourierCoeff_mul_boundaryHardy_eq_zero`,
  `Matrix.fourierCoeff_mul_boundaryHardy`, `Matrix.liftBoundaryHardy`,
  `Matrix.liftMulBoundaryHardy`, `Matrix.diskHardy_liftMulBoundaryHardy`: $L^1$ integrability,
  Cauchy convolution of Fourier coefficients, and $H_2$ lifting for products of boundary Hardy
  matrices.
- `Matrix.IsOuterMatrixHardy`, `Matrix.IsOuterMatrixHardy.exists_unitary_mul_ae`: outer matrix
  Hardy functions and uniqueness up to a constant right unitary factor.
- `Matrix.norm_det_le_prod_col_l2Norm`, `Matrix.abs_log_norm_det_le_sum_sq`,
  `Matrix.abs_log_norm_det_le_frobenius`, `Matrix.PosDef.abs_log_norm_det_le_re_trace`,
  `Matrix.integrable_log_norm_det_of_posDef`: Hadamard's inequality, matrix log-determinant bounds,
  and integrability of $\log |\det w|$ for almost everywhere positive-definite weights with
  $w, w^{-1} \in L^1$.
- `Matrix.weightedFourierLp`, `Matrix.intersection_past_future_eq_span`: weighted Fourier generators
  and the intersection of past and future theorem in $L^2(\mathbb{T}, \mathbb{C}^d)$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace ComplexOrder

namespace Matrix

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

/-! ### Matrix-valued boundary and disk Hardy spaces -/

section Basic

variable {l m n : Type*}

/-- Entrywise boundary value of a matrix-valued Hardy function `F : Matrix m n TauCeti.HardySpace`
on the unit circle `UnitAddCircle`. -/
def boundaryHardy (F : Matrix m n TauCeti.HardySpace) (t : UnitAddCircle) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ (F i j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t

/-- Definitional formula for `Matrix.boundaryHardy`. -/
theorem boundaryHardy_def (F : Matrix m n TauCeti.HardySpace) (t : UnitAddCircle) :
    F.boundaryHardy t =
      Matrix.of fun i j ↦ (F i j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t := (rfl)

@[simp, grind =]
theorem boundaryHardy_apply (F : Matrix m n TauCeti.HardySpace) (t : UnitAddCircle)
    (i : m) (j : n) :
    F.boundaryHardy t i j = (F i j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t := (rfl)

/-- Every entry of `F.boundaryHardy` belongs to `L²` on the circle. -/
theorem memLp_boundaryHardy_apply (F : Matrix m n TauCeti.HardySpace) (i : m) (j : n) :
    MemLp (fun t ↦ F.boundaryHardy t i j) 2 (AddCircle.haarAddCircle (T := 1)) :=
  Lp.memLp (F i j : L2T)

/-- Every entry of `F.boundaryHardy` is integrable on the circle. -/
theorem integrable_boundaryHardy_apply (F : Matrix m n TauCeti.HardySpace) (i : m) (j : n) :
    Integrable (fun t ↦ F.boundaryHardy t i j) (AddCircle.haarAddCircle (T := 1)) :=
  (F.memLp_boundaryHardy_apply i j).integrable one_le_two

/-- Entrywise holomorphic disk extension of a matrix-valued Hardy function on the open unit disk. -/
def diskHardy (F : Matrix m n TauCeti.HardySpace) (z : ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ (F i j).diskFunction z

/-- Definitional formula for `Matrix.diskHardy`. -/
theorem diskHardy_def (F : Matrix m n TauCeti.HardySpace) (z : ℂ) :
    F.diskHardy z = Matrix.of fun i j ↦ (F i j).diskFunction z := (rfl)

@[simp, grind =]
theorem diskHardy_apply (F : Matrix m n TauCeti.HardySpace) (z : ℂ) (i : m) (j : n) :
    F.diskHardy z i j = (F i j).diskFunction z := (rfl)

@[simp]
theorem diskHardy_zero (z : ℂ) : (0 : Matrix m n TauCeti.HardySpace).diskHardy z = 0 := by
  ext i j; simp

@[simp]
theorem diskHardy_smul (c : ℂ) (F : Matrix m n TauCeti.HardySpace) (z : ℂ) :
    (c • F).diskHardy z = c • F.diskHardy z := by
  ext i j; simp [TauCeti.HardySpace.diskFunction_smul]

/-- On the open unit disk, `Matrix.diskHardy` is additive. -/
theorem diskHardy_add (F G : Matrix m n TauCeti.HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    (F + G).diskHardy z = F.diskHardy z + G.diskHardy z := by
  ext i j; exact (F i j).diskFunction_add (G i j) hz

/-- A matrix-valued Hardy function vanishes iff its disk extension vanishes on the open unit
disk. -/
theorem eqOn_diskHardy_zero_iff (F : Matrix m n TauCeti.HardySpace) :
    Set.EqOn F.diskHardy 0 (Metric.ball 0 1) ↔ F = 0 :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ (F i j).eqOn_diskFunction_zero_iff.mp fun z hz ↦ by
    simpa using congrFun (congrFun (h hz) i) j, fun h ↦ h ▸ fun _ _ ↦ by simp⟩

/-- The `k`-th nonnegative matrix Fourier coefficient of `F : Matrix m n TauCeti.HardySpace`. -/
def hardyCoeff (F : Matrix m n TauCeti.HardySpace) (k : ℕ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ fourierCoeff (F i j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (k : ℤ)

/-- Definitional formula for `Matrix.hardyCoeff`. -/
theorem hardyCoeff_def (F : Matrix m n TauCeti.HardySpace) (k : ℕ) :
    F.hardyCoeff k =
      Matrix.of fun i j ↦
        fourierCoeff (F i j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (k : ℤ) := (rfl)

@[simp, grind =]
theorem hardyCoeff_apply (F : Matrix m n TauCeti.HardySpace) (k : ℕ) (i : m) (j : n) :
    F.hardyCoeff k i j =
      fourierCoeff (F i j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (k : ℤ) := (rfl)

@[simp]
theorem hardyCoeff_zero (k : ℕ) : (0 : Matrix m n TauCeti.HardySpace).hardyCoeff k = 0 := by
  ext i j
  rw [hardyCoeff_apply, Matrix.zero_apply, Matrix.zero_apply, ← TauCeti.hardyBasis_repr,
    map_zero, lp.coeFn_zero, Pi.zero_apply]

/-- The value of `F.diskHardy` at the origin is its zeroth Fourier coefficient matrix. -/
@[simp]
theorem diskHardy_apply_zero (F : Matrix m n TauCeti.HardySpace) :
    F.diskHardy 0 = F.hardyCoeff 0 := by
  ext i j; exact (F i j).diskFunction_apply_zero

/-- Each entry of `F.hardyCoeff 0` is the Haar integral of the corresponding boundary entry. -/
theorem hardyCoeff_zero_apply_eq_integral (F : Matrix m n TauCeti.HardySpace) (i : m) (j : n) :
    F.hardyCoeff 0 i j = ∫ t, F.boundaryHardy t i j ∂(AddCircle.haarAddCircle (T := 1)) := by
  simp [hardyCoeff_apply, fourierCoeff]

/-- On the open unit disk, `F.diskHardy z` is the sum of its matrix power series
`∑ k : ℕ, z ^ k • F.hardyCoeff k`. -/
theorem hasSum_diskHardy (F : Matrix m n TauCeti.HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ z ^ k • F.hardyCoeff k) (F.diskHardy z) := by
  change HasSum (fun k : ℕ ↦ fun i j ↦ z ^ k * F.hardyCoeff k i j) (fun i j ↦ F.diskHardy z i j)
  rw [Pi.hasSum]; intro i; rw [Pi.hasSum]; intro j
  simpa [mul_comm] using (F i j).hasSum_diskFunction hz

/-- Constant matrix embedded into `Matrix m n TauCeti.HardySpace` via the zeroth Hardy basis
vector `TauCeti.hardyBasis 0`. -/
def constHardy (A : Matrix m n ℂ) : Matrix m n TauCeti.HardySpace :=
  Matrix.of fun i j ↦ A i j • TauCeti.hardyBasis 0

/-- Definitional formula for `Matrix.constHardy`. -/
theorem constHardy_def (A : Matrix m n ℂ) :
    constHardy A = Matrix.of fun i j ↦ A i j • TauCeti.hardyBasis 0 := (rfl)

@[simp, grind =]
theorem constHardy_apply (A : Matrix m n ℂ) (i : m) (j : n) :
    constHardy A i j = A i j • TauCeti.hardyBasis 0 := (rfl)

/-- Every entry of `(constHardy A).boundaryHardy` is almost everywhere equal to `A i j`. -/
theorem boundaryHardy_constHardy_apply_ae (A : Matrix m n ℂ) (i : m) (j : n) :
    (fun t ↦ (constHardy A).boundaryHardy t i j) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun _ ↦ A i j := by
  filter_upwards [Lp.coeFn_smul (A i j) (TauCeti.hardyBasis 0 : L2T),
    coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [boundaryHardy_apply, constHardy_apply, Submodule.coe_smul_of_tower, ht, Pi.smul_apply,
    TauCeti.coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero, smul_eq_mul,
    mul_one]

/-- The disk extension of a constant matrix Hardy function is constantly `A`. -/
@[simp]
theorem diskHardy_constHardy (A : Matrix m n ℂ) (z : ℂ) : (constHardy A).diskHardy z = A := by
  ext i j; simp [TauCeti.HardySpace.diskFunction_smul]

/-- The zeroth Fourier coefficient of `constHardy A` is `A`. -/
@[simp]
theorem hardyCoeff_constHardy_zero (A : Matrix m n ℂ) : (constHardy A).hardyCoeff 0 = A := by
  rw [← diskHardy_apply_zero, diskHardy_constHardy]

/-- All positive Fourier coefficients of `constHardy A` vanish. -/
@[simp]
theorem hardyCoeff_constHardy_succ (A : Matrix m n ℂ) (k : ℕ) :
    (constHardy A).hardyCoeff (k + 1) = 0 := by
  ext i j
  rw [hardyCoeff_apply, constHardy_apply, ← TauCeti.hardyBasis_repr, map_smul,
    HilbertBasis.repr_self, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
    Pi.single_eq_of_ne (Nat.succ_ne_zero k), smul_zero, Matrix.zero_apply]

section CountableBasic

variable [Countable m] [Countable n]

/-- A constant matrix Hardy function has boundary values almost everywhere equal to `A`. -/
theorem boundaryHardy_constHardy_ae (A : Matrix m n ℂ) :
    (constHardy A).boundaryHardy =ᵐ[AddCircle.haarAddCircle (T := 1)] fun _ ↦ A := by
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    boundaryHardy_constHardy_apply_ae A i j] with t ht
  ext i j; exact ht i j

/-- The boundary value of the zero matrix Hardy function vanishes almost everywhere. -/
theorem boundaryHardy_zero_ae :
    (0 : Matrix m n TauCeti.HardySpace).boundaryHardy =ᵐ[AddCircle.haarAddCircle (T := 1)] 0 := by
  have h : ∀ᵐ t ∂μT, ∀ i : m, ∀ j : n,
      ((0 : Matrix m n TauCeti.HardySpace).boundaryHardy t) i j = 0 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      filter_upwards [Lp.coeFn_zero ℂ 2 μT] with t _
      simp [boundaryHardy_apply]
  filter_upwards [h] with t ht
  ext i j; exact ht i j

/-- Boundary values of matrix Hardy functions are additive almost everywhere. -/
theorem boundaryHardy_add_ae (F G : Matrix m n TauCeti.HardySpace) :
    (F + G).boundaryHardy =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ F.boundaryHardy t + G.boundaryHardy t := by
  have h : ∀ᵐ t ∂μT, ∀ i : m, ∀ j : n,
      (F + G).boundaryHardy t i j = F.boundaryHardy t i j + G.boundaryHardy t i j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      filter_upwards [Lp.coeFn_add (F i j : L2T) (G i j : L2T)] with t ht
      simpa [boundaryHardy_apply] using ht
  filter_upwards [h] with t ht
  ext i j; exact ht i j

/-- Boundary values of matrix Hardy functions commute with scalar multiplication a.e. -/
theorem boundaryHardy_smul_ae (c : ℂ) (F : Matrix m n TauCeti.HardySpace) :
    (c • F).boundaryHardy =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ c • F.boundaryHardy t := by
  have h : ∀ᵐ t ∂μT, ∀ i : m, ∀ j : n,
      (c • F).boundaryHardy t i j = c * F.boundaryHardy t i j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      filter_upwards [Lp.coeFn_smul c (F i j : L2T)] with t ht
      simpa [boundaryHardy_apply] using ht
  filter_upwards [h] with t ht
  ext i j; exact ht i j

end CountableBasic

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- The matrix disk extension `F.diskHardy` is holomorphic on the open unit disk. -/
theorem differentiableOn_diskHardy [Finite m] [Finite n] (F : Matrix m n TauCeti.HardySpace) :
    DifferentiableOn ℂ F.diskHardy (Metric.ball 0 1) := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have hsum : F.diskHardy =
      fun z ↦ ∑ i : m, ∑ j : n, (F i j).diskFunction z • Matrix.single i j (1 : ℂ) := by
    funext z; ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hsum]
  exact DifferentiableOn.fun_sum fun i _ ↦ DifferentiableOn.fun_sum fun j _ ↦
    (F i j).differentiableOn_diskFunction.smul_const _

/-- The radial slices `t ↦ F.diskHardy (r * e^{2πit})` converge to `F.boundaryHardy` in `L²` as
`r → 1⁻` (with respect to the Frobenius norm on `Matrix m n ℂ`). -/
theorem tendsto_radialSlice_boundaryHardy [Fintype m] [Fintype n]
    (F : Matrix m n TauCeti.HardySpace) :
    Tendsto (fun r : ℝ ↦
      eLpNorm (fun t ↦ F.diskHardy ((r : ℂ) * AddCircle.toCircle t) - F.boundaryHardy t) 2
        (AddCircle.haarAddCircle (T := 1)))
      (𝓝[<] 1) (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ ↦
      ∑ i : m, ∑ j : n,
        eLpNorm (fun t ↦ (F i j).diskFunction ((r : ℂ) * AddCircle.toCircle t) -
          (F i j : L2T) t) 2 μT) (𝓝[<] 1) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ (F i j).tendsto_eLpNorm_diskFunction_sub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    fun r ↦ ?_
  have hnorm_le (M : Matrix m n ℂ) : ‖M‖ ≤ ∑ i : m, ∑ j : n, ‖M i j‖ := by
    have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖M i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hdef : ‖M‖ = √(∑ i : m, ∑ j : n, ‖M i j‖ ^ 2) := by
      rw [Real.sqrt_eq_rpow]; simpa using Matrix.frobenius_norm_def M
    rw [hdef, Real.sqrt_le_left hnn]
    have hsq : ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 ≤ (∑ i : m, ∑ j : n, ‖M i j‖) ^ 2 := by
      have h1 : ∀ i : m, ∑ j : n, ‖M i j‖ ^ 2 ≤ (∑ j : n, ‖M i j‖) ^ 2 := fun i ↦
        Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ norm_nonneg _
      exact (Finset.sum_le_sum fun i _ ↦ h1 i).trans
        (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _)
    exact hsq
  have hentry_meas (i : m) (j : n) :
      AEStronglyMeasurable (fun t : UnitAddCircle ↦
        (F i j).diskFunction ((r : ℂ) * AddCircle.toCircle t) - (F i j : L2T) t) μT := by
    have hcont_disk : Measurable (fun t : UnitAddCircle ↦
        (F i j).diskFunction ((r : ℂ) * AddCircle.toCircle t)) := by
      have hfn : (fun w : ℂ ↦ (F i j).diskFunction w) =
          fun w ↦ ∑' k : ℕ, fourierCoeff (F i j : L2T) k * w ^ k :=
        funext fun w ↦ (F i j).diskFunction_def w
      have hsc : Measurable (fun t : UnitAddCircle ↦ (r : ℂ) * AddCircle.toCircle t) :=
        measurable_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable
      exact (hfn ▸ Measurable.tsum fun k ↦
        measurable_const.mul (measurable_id.pow_const k)).comp hsc
    exact hcont_disk.aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)
  have hmat_meas : AEStronglyMeasurable
      (fun t : UnitAddCircle ↦ F.diskHardy ((r : ℂ) * AddCircle.toCircle t) - F.boundaryHardy t)
      μT := by
    classical
    have hdecomp : (fun t : UnitAddCircle ↦
        F.diskHardy ((r : ℂ) * AddCircle.toCircle t) - F.boundaryHardy t) =
        fun t ↦ ∑ i : m, ∑ j : n,
          ((F i j).diskFunction ((r : ℂ) * AddCircle.toCircle t) - (F i j : L2T) t) •
            Matrix.single i j (1 : ℂ) := by
      funext t; ext i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    rw [hdecomp]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hentry_meas i j).smul_const _
  have hmono : eLpNorm (fun t ↦ F.diskHardy ((r : ℂ) * AddCircle.toCircle t) - F.boundaryHardy t)
      2 μT ≤ eLpNorm (fun t ↦ ∑ i : m, ∑ j : n,
        ‖(F i j).diskFunction ((r : ℂ) * AddCircle.toCircle t) - (F i j : L2T) t‖) 2 μT :=
    eLpNorm_mono_real hmat_meas fun t ↦ hnorm_le _
  refine hmono.trans ?_
  have hsum_fn : (fun t ↦ ∑ i : m, ∑ j : n,
        ‖(F i j).diskFunction ((r : ℂ) * AddCircle.toCircle t) - (F i j : L2T) t‖) =
      ∑ i : m, ∑ j : n, fun t ↦
        ‖(F i j).diskFunction ((r : ℂ) * AddCircle.toCircle t) - (F i j : L2T) t‖ := by
    funext t; simp [Finset.sum_apply]
  rw [hsum_fn]
  refine (eLpNorm_sum_le one_le_two).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ (eLpNorm_sum_le one_le_two).trans ?_
  exact Finset.sum_le_sum fun j _ ↦ (eLpNorm_norm _ (hentry_meas i j)).le

end FrobeniusNorm

/-! ### Products of matrix boundary Hardy functions and lifting to `H²` -/

section Product

variable [Fintype m]

/-- Each entry of the pointwise product `F.boundaryHardy * G.boundaryHardy` is integrable on the
circle. -/
theorem integrable_mul_boundaryHardy (F : Matrix l m TauCeti.HardySpace)
    (G : Matrix m n TauCeti.HardySpace) (i : l) (j : n) :
    Integrable (fun t ↦ (F.boundaryHardy t * G.boundaryHardy t) i j)
      (AddCircle.haarAddCircle (T := 1)) := by
  simp only [Matrix.mul_apply, boundaryHardy_apply]
  exact integrable_finsetSum Finset.univ fun p _ ↦
    (Lp.memLp (F i p : L2T)).integrable_mul (Lp.memLp (G p j : L2T))

private lemma fourierCoeff_mul_boundaryHardy_split (F : Matrix l m TauCeti.HardySpace)
    (G : Matrix m n TauCeti.HardySpace) (i : l) (j : n) (k : ℤ) :
    fourierCoeff (fun t ↦ (F.boundaryHardy t * G.boundaryHardy t) i j) k =
      ∑ p : m, fourierCoeff (⇑(F i p : L2T) * ⇑(G p j : L2T)) k := by
  simp only [fourierCoeff, Matrix.mul_apply, boundaryHardy_apply, Finset.smul_sum, Pi.mul_apply]
  exact integral_finsetSum Finset.univ fun p _ ↦
    ((Lp.memLp (F i p : L2T)).integrable_mul (Lp.memLp (G p j : L2T))).fourier_smul (-k)

/-- All negative Fourier coefficients of each entry of `F.boundaryHardy * G.boundaryHardy` vanish.
-/
theorem fourierCoeff_mul_boundaryHardy_eq_zero (F : Matrix l m TauCeti.HardySpace)
    (G : Matrix m n TauCeti.HardySpace) (i : l) (j : n) {k : ℤ} (hk : k < 0) :
    fourierCoeff (fun t ↦ (F.boundaryHardy t * G.boundaryHardy t) i j) k = 0 := by
  rw [fourierCoeff_mul_boundaryHardy_split]
  refine Finset.sum_eq_zero fun p _ ↦
    (Lp.memLp (F i p : L2T)).fourierCoeff_mul_eq_zero_of_lt_add (Lp.memLp (G p j : L2T))
      (a := 0) (b := 0) (fun r hr ↦ (F i p).fourierCoeff_eq_zero hr)
      (fun r hr ↦ (G p j).fourierCoeff_eq_zero hr) (by omega)

/-- The `k`-th nonnegative Fourier coefficient of `F.boundaryHardy * G.boundaryHardy` is the Cauchy
convolution `∑ r ∈ Finset.range (k + 1), F.hardyCoeff r * G.hardyCoeff (k - r)`. -/
theorem fourierCoeff_mul_boundaryHardy (F : Matrix l m TauCeti.HardySpace)
    (G : Matrix m n TauCeti.HardySpace) (i : l) (j : n) (k : ℕ) :
    fourierCoeff (fun t ↦ (F.boundaryHardy t * G.boundaryHardy t) i j) (k : ℤ) =
      (∑ r ∈ Finset.range (k + 1), F.hardyCoeff r * G.hardyCoeff (k - r)) i j := by
  rw [fourierCoeff_mul_boundaryHardy_split, Matrix.sum_apply]
  simp only [Matrix.mul_apply, hardyCoeff_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsum := (Lp.memLp (F i p : L2T)).hasSum_fourierCoeff_mul (Lp.memLp (G p j : L2T)) (k : ℤ)
  have hfin : HasSum
      (fun r : ℤ ↦ fourierCoeff (F i p : L2T) r * fourierCoeff (G p j : L2T) ((k : ℤ) - r))
      (∑ r ∈ (Finset.range (k + 1)).image ((↑) : ℕ → ℤ),
        fourierCoeff (F i p : L2T) r * fourierCoeff (G p j : L2T) ((k : ℤ) - r)) := by
    refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
    by_cases hr0 : r < 0
    · rw [(F i p).fourierCoeff_eq_zero hr0, zero_mul]
    · by_cases hrk : (k : ℤ) < r
      · rw [(G p j).fourierCoeff_eq_zero (by omega), mul_zero]
      · exfalso; apply hr
        obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r)
        exact Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr (by omega), rfl⟩
  rw [hsum.unique hfin, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [show (k : ℤ) - (r : ℤ) = ((k - r : ℕ) : ℤ) by omega]

/-- Lift an entrywise `L²` matrix-valued function on the circle with vanishing negative Fourier
coefficients to `Matrix l n TauCeti.HardySpace`. -/
def liftBoundaryHardy (U : UnitAddCircle → Matrix l n ℂ)
    (hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 (AddCircle.haarAddCircle (T := 1)))
    (hU_neg : ∀ i j, ∀ k : ℤ, k < 0 → fourierCoeff (fun t ↦ U t i j) k = 0) :
    Matrix l n TauCeti.HardySpace :=
  Matrix.of fun i j ↦
    ⟨(hU_mem i j).toLp (fun t ↦ U t i j),
      (TauCeti.mem_hardySubmodule_iff _).mpr fun k hk ↦ by
        rw [fourierCoeff_congr_ae (hU_mem i j).coeFn_toLp]
        exact hU_neg i j k hk⟩

/-- Definitional formula for `Matrix.liftBoundaryHardy`. -/
theorem liftBoundaryHardy_def (U : UnitAddCircle → Matrix l n ℂ)
    (hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 (AddCircle.haarAddCircle (T := 1)))
    (hU_neg : ∀ i j, ∀ k : ℤ, k < 0 → fourierCoeff (fun t ↦ U t i j) k = 0) :
    liftBoundaryHardy U hU_mem hU_neg =
      Matrix.of fun i j ↦
        ⟨(hU_mem i j).toLp (fun t ↦ U t i j),
          (TauCeti.mem_hardySubmodule_iff _).mpr fun k hk ↦ by
            rw [fourierCoeff_congr_ae (hU_mem i j).coeFn_toLp]; exact hU_neg i j k hk⟩ := (rfl)

/-- Entrywise boundary value agreement for `Matrix.liftBoundaryHardy`. -/
theorem boundaryHardy_liftBoundaryHardy_apply_ae (U : UnitAddCircle → Matrix l n ℂ)
    (hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 (AddCircle.haarAddCircle (T := 1)))
    (hU_neg : ∀ i j, ∀ k : ℤ, k < 0 → fourierCoeff (fun t ↦ U t i j) k = 0) (i : l) (j : n) :
    (fun t ↦ (liftBoundaryHardy U hU_mem hU_neg).boundaryHardy t i j) =ᵐ[
      AddCircle.haarAddCircle (T := 1)] fun t ↦ U t i j :=
  (hU_mem i j).coeFn_toLp

/-- Matrix-valued boundary value agreement for `Matrix.liftBoundaryHardy`. -/
theorem boundaryHardy_liftBoundaryHardy_ae [Countable l] [Countable n]
    (U : UnitAddCircle → Matrix l n ℂ)
    (hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 (AddCircle.haarAddCircle (T := 1)))
    (hU_neg : ∀ i j, ∀ k : ℤ, k < 0 → fourierCoeff (fun t ↦ U t i j) k = 0) :
    (liftBoundaryHardy U hU_mem hU_neg).boundaryHardy =ᵐ[AddCircle.haarAddCircle (T := 1)] U :=
  (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    boundaryHardy_liftBoundaryHardy_apply_ae U hU_mem hU_neg i j).mono fun _ ht ↦ Matrix.ext ht

/-- Fourier coefficients of `Matrix.liftBoundaryHardy`. -/
@[simp]
theorem hardyCoeff_liftBoundaryHardy (U : UnitAddCircle → Matrix l n ℂ)
    (hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 (AddCircle.haarAddCircle (T := 1)))
    (hU_neg : ∀ i j, ∀ k : ℤ, k < 0 → fourierCoeff (fun t ↦ U t i j) k = 0) (k : ℕ) :
    (liftBoundaryHardy U hU_mem hU_neg).hardyCoeff k =
      Matrix.of fun i j ↦ fourierCoeff (fun t ↦ U t i j) (k : ℤ) := by
  ext i j; exact congrFun (fourierCoeff_congr_ae (hU_mem i j).coeFn_toLp) (k : ℤ)

/-- Lift an entrywise `L²` function `U` that agrees almost everywhere with the boundary product
`F.boundaryHardy * G.boundaryHardy` to `Matrix l n TauCeti.HardySpace`. -/
def liftMulBoundaryHardy (F : Matrix l m TauCeti.HardySpace) (G : Matrix m n TauCeti.HardySpace)
    (U : UnitAddCircle → Matrix l n ℂ)
    (hU_ae : U =ᵐ[AddCircle.haarAddCircle (T := 1)] fun t ↦ F.boundaryHardy t * G.boundaryHardy t)
    (hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 (AddCircle.haarAddCircle (T := 1))) :
    Matrix l n TauCeti.HardySpace :=
  liftBoundaryHardy U hU_mem fun i j k hk ↦ by
    rw [fourierCoeff_congr_ae (hU_ae.mono fun _ ht ↦ congrFun (congrFun ht i) j)]
    exact fourierCoeff_mul_boundaryHardy_eq_zero F G i j hk

/-- Definitional formula for `Matrix.liftMulBoundaryHardy`. -/
theorem liftMulBoundaryHardy_def (F : Matrix l m TauCeti.HardySpace)
    (G : Matrix m n TauCeti.HardySpace) (U : UnitAddCircle → Matrix l n ℂ)
    (hU_ae : U =ᵐ[AddCircle.haarAddCircle (T := 1)] fun t ↦ F.boundaryHardy t * G.boundaryHardy t)
    (hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 (AddCircle.haarAddCircle (T := 1))) :
    liftMulBoundaryHardy F G U hU_ae hU_mem =
      liftBoundaryHardy U hU_mem fun i j k hk ↦ by
        rw [fourierCoeff_congr_ae (hU_ae.mono fun _ ht ↦ congrFun (congrFun ht i) j)]
        exact fourierCoeff_mul_boundaryHardy_eq_zero F G i j hk := (rfl)

/-- The boundary value of `Matrix.liftMulBoundaryHardy` agrees almost everywhere with `U`. -/
theorem boundaryHardy_liftMulBoundaryHardy_ae [Countable l] [Countable n]
    (F : Matrix l m TauCeti.HardySpace) (G : Matrix m n TauCeti.HardySpace)
    (U : UnitAddCircle → Matrix l n ℂ)
    (hU_ae : U =ᵐ[AddCircle.haarAddCircle (T := 1)] fun t ↦ F.boundaryHardy t * G.boundaryHardy t)
    (hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 (AddCircle.haarAddCircle (T := 1))) :
    (liftMulBoundaryHardy F G U hU_ae hU_mem).boundaryHardy =ᵐ[
      AddCircle.haarAddCircle (T := 1)] U :=
  boundaryHardy_liftBoundaryHardy_ae U hU_mem _

/-- Fourier coefficients of `Matrix.liftMulBoundaryHardy` agree with the Fourier coefficients of
`U`. -/
theorem hardyCoeff_liftMulBoundaryHardy_eq_fourierCoeff (F : Matrix l m TauCeti.HardySpace)
    (G : Matrix m n TauCeti.HardySpace) (U : UnitAddCircle → Matrix l n ℂ)
    (hU_ae : U =ᵐ[AddCircle.haarAddCircle (T := 1)] fun t ↦ F.boundaryHardy t * G.boundaryHardy t)
    (hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 (AddCircle.haarAddCircle (T := 1))) (k : ℕ) :
    (liftMulBoundaryHardy F G U hU_ae hU_mem).hardyCoeff k =
      Matrix.of fun i j ↦ fourierCoeff (fun t ↦ U t i j) (k : ℤ) :=
  hardyCoeff_liftBoundaryHardy U hU_mem _ k

/-- The `k`-th Fourier coefficient of `Matrix.liftMulBoundaryHardy` is the Cauchy product of the
Fourier coefficients of `F` and `G`. -/
theorem hardyCoeff_liftMulBoundaryHardy (F : Matrix l m TauCeti.HardySpace)
    (G : Matrix m n TauCeti.HardySpace) (U : UnitAddCircle → Matrix l n ℂ)
    (hU_ae : U =ᵐ[AddCircle.haarAddCircle (T := 1)] fun t ↦ F.boundaryHardy t * G.boundaryHardy t)
    (hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 (AddCircle.haarAddCircle (T := 1))) (k : ℕ) :
    (liftMulBoundaryHardy F G U hU_ae hU_mem).hardyCoeff k =
      ∑ r ∈ Finset.range (k + 1), F.hardyCoeff r * G.hardyCoeff (k - r) := by
  ext i j
  rw [hardyCoeff_liftMulBoundaryHardy_eq_fourierCoeff, Matrix.of_apply,
    fourierCoeff_congr_ae (hU_ae.mono fun _ ht ↦ congrFun (congrFun ht i) j)]
  exact fourierCoeff_mul_boundaryHardy F G i j k

/-- On the open unit disk, the disk extension of `Matrix.liftMulBoundaryHardy` is the matrix
product `F.diskHardy z * G.diskHardy z`. -/
theorem diskHardy_liftMulBoundaryHardy (F : Matrix l m TauCeti.HardySpace)
    (G : Matrix m n TauCeti.HardySpace) (U : UnitAddCircle → Matrix l n ℂ)
    (hU_ae : U =ᵐ[AddCircle.haarAddCircle (T := 1)] fun t ↦ F.boundaryHardy t * G.boundaryHardy t)
    (hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 (AddCircle.haarAddCircle (T := 1)))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (liftMulBoundaryHardy F G U hU_ae hU_mem).diskHardy z = F.diskHardy z * G.diskHardy z := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  ext i j
  rw [diskHardy_apply, TauCeti.HardySpace.diskFunction_def, Matrix.mul_apply]
  have hterm_eq (p : m) (k : ℕ) :
      (∑ r ∈ Finset.range (k + 1),
        (fourierCoeff (F i p : L2T) r * z ^ r) *
          (fourierCoeff (G p j : L2T) (k - r : ℕ) * z ^ (k - r))) =
      (∑ r ∈ Finset.range (k + 1), F.hardyCoeff r i p * G.hardyCoeff (k - r) p j) * z ^ k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [hardyCoeff_apply]
    rw [show fourierCoeff (F i p : L2T) r * z ^ r *
          (fourierCoeff (G p j : L2T) (k - r : ℕ) * z ^ (k - r)) =
        fourierCoeff (F i p : L2T) r * fourierCoeff (G p j : L2T) (k - r : ℕ) *
          (z ^ r * z ^ (k - r)) by ring, ← pow_add, Nat.add_sub_cancel' hrk]
  have hcoeff (k : ℕ) :
      fourierCoeff ((liftMulBoundaryHardy F G U hU_ae hU_mem i j : TauCeti.HardySpace) : L2T) k =
        ∑ p : m, ∑ r ∈ Finset.range (k + 1), F.hardyCoeff r i p * G.hardyCoeff (k - r) p j := by
    have hc := congrFun (congrFun (hardyCoeff_liftMulBoundaryHardy F G U hU_ae hU_mem k) i) j
    rw [hardyCoeff_apply, Matrix.sum_apply] at hc; simp only [Matrix.mul_apply] at hc
    rw [hc, Finset.sum_comm]
  have hprod (p : m) :
      F.diskHardy z i p * G.diskHardy z p j =
        ∑' k : ℕ, (∑ r ∈ Finset.range (k + 1),
          F.hardyCoeff r i p * G.hardyCoeff (k - r) p j) * z ^ k := by
    rw [diskHardy_apply, diskHardy_apply, TauCeti.HardySpace.diskFunction_def,
      TauCeti.HardySpace.diskFunction_def, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
        ((F i p).summable_norm_fourierCoeff_mul_pow hz')
        ((G p j).summable_norm_fourierCoeff_mul_pow hz')]
    exact tsum_congr fun k ↦ hterm_eq p k
  have hsumm (p : m) :
      Summable fun k : ℕ ↦ (∑ r ∈ Finset.range (k + 1),
        F.hardyCoeff r i p * G.hardyCoeff (k - r) p j) * z ^ k :=
    ((summable_norm_sum_mul_range_of_summable_norm
      ((F i p).summable_norm_fourierCoeff_mul_pow hz')
      ((G p j).summable_norm_fourierCoeff_mul_pow hz')).of_norm).congr fun k ↦ hterm_eq p k
  calc (∑' k : ℕ, fourierCoeff ((liftMulBoundaryHardy F G U hU_ae hU_mem i j :
          TauCeti.HardySpace) : L2T) k * z ^ k)
      = ∑' k : ℕ, ∑ p : m, (∑ r ∈ Finset.range (k + 1),
          F.hardyCoeff r i p * G.hardyCoeff (k - r) p j) * z ^ k :=
        tsum_congr fun k ↦ by rw [hcoeff k, Finset.sum_mul]
    _ = ∑ p : m, ∑' k : ℕ, (∑ r ∈ Finset.range (k + 1),
          F.hardyCoeff r i p * G.hardyCoeff (k - r) p j) * z ^ k :=
        Summable.tsum_finsetSum fun p _ ↦ hsumm p
    _ = ∑ p : m, F.diskHardy z i p * G.diskHardy z p j :=
        Finset.sum_congr rfl fun p _ ↦ (hprod p).symm

end Product

end Basic

/-! ### Outer matrix Hardy functions and uniqueness up to constant unitary factor -/

section OuterMatrixHardy

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A square matrix Hardy function `h : Matrix d d TauCeti.HardySpace` is *outer* if
`t ↦ log ‖det (h.boundaryHardy t)‖` is integrable on the circle, `det (h.diskHardy 0) ≠ 0`, and
Jensen's mean-value equality `log ‖det (h.diskHardy 0)‖ = ∫ t, log ‖det (h.boundaryHardy t)‖`
holds. -/
def IsOuterMatrixHardy (h : Matrix d d TauCeti.HardySpace) : Prop :=
  Integrable (fun t ↦ Real.log ‖(h.boundaryHardy t).det‖) (AddCircle.haarAddCircle (T := 1)) ∧
    (h.diskHardy 0).det ≠ 0 ∧
    Real.log ‖(h.diskHardy 0).det‖ =
      ∫ t, Real.log ‖(h.boundaryHardy t).det‖ ∂(AddCircle.haarAddCircle (T := 1))

/-- Definitional formula for `Matrix.IsOuterMatrixHardy`. -/
theorem isOuterMatrixHardy_def (h : Matrix d d TauCeti.HardySpace) :
    IsOuterMatrixHardy h =
      (Integrable (fun t ↦ Real.log ‖(h.boundaryHardy t).det‖) (AddCircle.haarAddCircle (T := 1)) ∧
        (h.diskHardy 0).det ≠ 0 ∧
        Real.log ‖(h.diskHardy 0).det‖ =
          ∫ t, Real.log ‖(h.boundaryHardy t).det‖ ∂(AddCircle.haarAddCircle (T := 1))) := (rfl)

@[simp, grind =]
theorem isOuterMatrixHardy_iff {h : Matrix d d TauCeti.HardySpace} :
    IsOuterMatrixHardy h ↔
      Integrable (fun t ↦ Real.log ‖(h.boundaryHardy t).det‖) (AddCircle.haarAddCircle (T := 1)) ∧
        (h.diskHardy 0).det ≠ 0 ∧
        Real.log ‖(h.diskHardy 0).det‖ =
          ∫ t, Real.log ‖(h.boundaryHardy t).det‖ ∂(AddCircle.haarAddCircle (T := 1)) := Iff.rfl

/-- Every invertible constant matrix defines an outer matrix Hardy function. -/
theorem isOuterMatrixHardy_constHardy {A : Matrix d d ℂ} (hA : A.det ≠ 0) :
    IsOuterMatrixHardy (constHardy A) := by
  have hae : (fun t ↦ Real.log ‖((constHardy A).boundaryHardy t).det‖) =ᵐ[μT]
      fun _ ↦ Real.log ‖A.det‖ :=
    (boundaryHardy_constHardy_ae A).mono fun t ht ↦ by dsimp only; rw [ht]
  refine ⟨(integrable_const (Real.log ‖A.det‖)).congr hae.symm, by simpa using hA, ?_⟩
  rw [diskHardy_constHardy, integral_congr_ae hae, integral_const]; simp [μT]

/-- Positive witness: the constant identity matrix Hardy function is outer. -/
theorem isOuterMatrixHardy_constHardy_one :
    IsOuterMatrixHardy (constHardy (1 : Matrix d d ℂ)) :=
  isOuterMatrixHardy_constHardy (by simp)

/-- Negative witness: the zero matrix Hardy function is not outer in any nonempty dimension. -/
theorem not_isOuterMatrixHardy_zero [Nonempty d] :
    ¬ IsOuterMatrixHardy (0 : Matrix d d TauCeti.HardySpace) := fun h ↦
  h.2.1 (by rw [diskHardy_zero, Matrix.det_zero])

/-- Negative witness: the diagonal shift matrix `z • I` is nonzero yet not outer in any nonempty
dimension. -/
theorem not_isOuterMatrixHardy_diagonal_hardyBasis_one [Nonempty d] :
    ¬ IsOuterMatrixHardy (Matrix.diagonal fun _ : d ↦ TauCeti.hardyBasis 1) := by
  intro h
  have hzero : (Matrix.diagonal fun _ : d ↦ TauCeti.hardyBasis 1).diskHardy 0 = 0 := by
    ext i j
    rw [diskHardy_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, TauCeti.HardySpace.diskFunction_hardyBasis, pow_one]
    · rw [Matrix.diagonal_apply_ne _ hij, TauCeti.HardySpace.diskFunction_zero]
  exact h.2.1 (by rw [hzero, Matrix.det_zero])

private lemma norm_entry_le_one_of_mul_conjTranspose_eq_one {U : Matrix d d ℂ}
    (hU : U * Uᴴ = 1) (i j : d) : ‖U i j‖ ≤ 1 := by
  have hdiag : (U * Uᴴ) i i = 1 := by rw [hU, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hdiag
  have hsum : ∑ k : d, ‖U i k‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hdiag
    rw [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hle : ‖U i j‖ ^ 2 ≤ 1 := hsum ▸
    Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖U i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U i j)]

omit [DecidableEq d] in
private lemma trace_re_mul_conjTranspose (M : Matrix d d ℂ) :
    (M * Mᴴ).trace.re = ∑ i : d, ∑ j : d, ‖M i j‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re]

private lemma sum_sq_eq_card_of_mul_conjTranspose_eq_one {U : Matrix d d ℂ} (hU : U * Uᴴ = 1) :
    ∑ i : d, ∑ j : d, ‖U i j‖ ^ 2 = (Fintype.card d : ℝ) := by
  rw [← trace_re_mul_conjTranspose, hU, Matrix.trace_one]; simp

private lemma diskHardy_zero_mul_eq_one {h h_inv : Matrix d d TauCeti.HardySpace}
    (h_mul : ∀ᵐ t ∂μT, h.boundaryHardy t * h_inv.boundaryHardy t = 1) :
    h.diskHardy 0 * h_inv.diskHardy 0 = 1 := by
  let U : UnitAddCircle → Matrix d d ℂ := fun _ ↦ 1
  have hU_ae : U =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ h.boundaryHardy t * h_inv.boundaryHardy t :=
    h_mul.mono fun _ ht ↦ ht.symm
  have hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 (AddCircle.haarAddCircle (T := 1)) :=
    fun _ _ ↦ memLp_const _
  calc h.diskHardy 0 * h_inv.diskHardy 0
      = (liftMulBoundaryHardy h h_inv U hU_ae hU_mem).diskHardy 0 :=
        (diskHardy_liftMulBoundaryHardy h h_inv U hU_ae hU_mem (mem_ball_self zero_lt_one)).symm
    _ = (liftMulBoundaryHardy h h_inv U hU_ae hU_mem).hardyCoeff 0 := diskHardy_apply_zero _
    _ = Matrix.of fun i j ↦ fourierCoeff (fun t ↦ U t i j) 0 :=
        hardyCoeff_liftMulBoundaryHardy_eq_fourierCoeff h h_inv U hU_ae hU_mem 0
    _ = 1 := by ext i j; simp [U, fourierCoeff]

private lemma mem_unitaryGroup_of_contraction_of_norm_det_eq_one {U : Matrix d d ℂ}
    (hcontr : ∀ x : d → ℂ, ‖WithLp.toLp 2 (U *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖)
    (hdet : ‖U.det‖ = 1) : U ∈ Matrix.unitaryGroup d ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  set A : Matrix d d ℂ := Uᴴ * U
  have hA_psd : A.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self U
  have hA_herm : A.IsHermitian := hA_psd.isHermitian
  have hdot_sq (v : d → ℂ) : (star v ⬝ᵥ v).re = ∑ j : d, ‖v j‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hle_one (i : d) : hA_herm.eigenvalues i ≤ 1 := by
    let v : d → ℂ := ⇑(hA_herm.eigenvectorBasis i)
    have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := by simp [v]
    have hUv_sq : ‖WithLp.toLp 2 (U *ᵥ v)‖ ^ 2 = (star v ⬝ᵥ (A *ᵥ v)).re := by
      rw [PiLp.norm_sq_eq_of_L2, ← hdot_sq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec]
    have heig : A *ᵥ v = (hA_herm.eigenvalues i : ℂ) • v := by
      simpa [v, Complex.coe_smul] using hA_herm.mulVec_eigenvectorBasis i
    have hv_dot : (star v ⬝ᵥ v).re = 1 := by
      have h1 : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h1; exact (hdot_sq v).trans h1
    have hval : (star v ⬝ᵥ (A *ᵥ v)).re = hA_herm.eigenvalues i := by
      rw [heig, dotProduct_smul, smul_eq_mul, mul_comm, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, hv_dot, one_mul]
    have hsq_le : ‖WithLp.toLp 2 (U *ᵥ v)‖ ^ 2 ≤ 1 := by
      have h1 := hcontr v; rw [hv_norm] at h1
      nlinarith [norm_nonneg (WithLp.toLp 2 (U *ᵥ v))]
    linarith [hUv_sq, hval, hsq_le]
  have hprod : ∏ i : d, hA_herm.eigenvalues i = 1 := by
    have hAdet : A.det = ((‖U.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def, Complex.conj_mul',
        Complex.ofReal_pow]
    have hspec := hA_herm.det_eq_prod_eigenvalues
    rw [hAdet, hdet, one_pow, Complex.ofReal_one] at hspec
    exact (Complex.ofReal_injective (hspec.trans (by push_cast; rfl))).symm
  have heig_one (i : d) : hA_herm.eigenvalues i = 1 := by
    by_contra hne
    have hlt : hA_herm.eigenvalues i < 1 := lt_of_le_of_ne (hle_one i) hne
    have hrest : ∏ j ∈ Finset.univ.erase i, hA_herm.eigenvalues j ≤ 1 :=
      (Finset.prod_induction hA_herm.eigenvalues (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
        (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦
          ⟨mul_nonneg ha0 hb0, (mul_le_of_le_one_right ha0 hb1).trans ha1⟩)
        ⟨zero_le_one, le_rfl⟩
        (fun j _ ↦ ⟨hA_psd.eigenvalues_nonneg j, hle_one j⟩)).2
    have hmul := Finset.mul_prod_erase Finset.univ hA_herm.eigenvalues (Finset.mem_univ i)
    rw [hprod] at hmul
    have hprod_lt : hA_herm.eigenvalues i * ∏ j ∈ Finset.univ.erase i, hA_herm.eigenvalues j < 1 :=
      (mul_le_mul_of_nonneg_left hrest (hA_psd.eigenvalues_nonneg i)).trans_lt (by linarith)
    linarith
  have hspec := hA_herm.spectral_theorem
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hA_herm.eigenvalues) : Matrix d d ℂ) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [heig_one i]
    · simp [hij]
  rw [hdiag, Unitary.conjStarAlgAut_apply, mul_one,
    Unitary.mul_star_self_of_mem hA_herm.eigenvectorUnitary.prop] at hspec
  simpa [A, star_eq_conjTranspose] using hspec

private lemma contraction_of_unitary_ae_integral {U : UnitAddCircle → Matrix d d ℂ}
    {U₀ : Matrix d d ℂ} (hU_unit' : ∀ᵐ t ∂μT, (U t)ᴴ * U t = 1)
    (hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 μT)
    (hU₀_int : ∀ i j, U₀ i j = ∫ t, U t i j ∂μT) (x : d → ℂ) :
    ‖WithLp.toLp 2 (U₀ *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
  let g : UnitAddCircle → EuclideanSpace ℂ d := fun t ↦ WithLp.toLp 2 (U t *ᵥ x)
  have hg_int : Integrable g μT := by
    rw [show g = fun t ↦ ∑ i : d, (U t *ᵥ x) i • WithLp.toLp 2 (Pi.single i (1 : ℂ)) from
      funext fun t ↦ by ext i; simp [g, Pi.single_apply]]
    refine integrable_finsetSum Finset.univ fun i _ ↦ Integrable.smul_const ?_ _
    simp only [Matrix.mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      ((hU_mem i j).integrable one_le_two).mul_const (x j)
  have hint_eq : ∫ t, g t ∂μT = WithLp.toLp 2 (U₀ *ᵥ x) := by
    ext i
    have heval := (EuclideanSpace.proj i).integral_comp_comm hg_int
    have hproj : ∀ v : EuclideanSpace ℂ d, EuclideanSpace.proj i v = v.ofLp i := fun _ ↦ rfl
    rw [← hproj, ← heval]
    simp only [g, hproj, Matrix.mulVec, dotProduct, hU₀_int]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      ((hU_mem i j).integrable one_le_two).mul_const (x j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
  have hnorm_ae : (fun t ↦ ‖g t‖) =ᵐ[μT] fun _ ↦ ‖WithLp.toLp 2 x‖ := by
    filter_upwards [hU_unit'] with t ht
    have hsq : ‖g t‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
      have hre := congrArg Complex.re
        (show star (U t *ᵥ x) ⬝ᵥ (U t *ᵥ x) = star x ⬝ᵥ x by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ht,
            Matrix.one_mulVec])
      rw [dotProduct, dotProduct, Complex.re_sum, Complex.re_sum] at hre
      have hre' : ∑ i : d, ‖(U t *ᵥ x) i‖ ^ 2 = ∑ i : d, ‖x i‖ ^ 2 := by
        simpa only [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re] using hre
      simpa only [g, PiLp.norm_sq_eq_of_L2] using hre'
    nlinarith [norm_nonneg (g t), norm_nonneg (WithLp.toLp 2 x)]
  rw [← hint_eq]
  refine (norm_integral_le_integral_norm g).trans ?_
  rw [integral_congr_ae hnorm_ae, integral_const]; simp [μT]

private lemma ae_eq_const_of_unitary_ae_and_integral_unitary {U : UnitAddCircle → Matrix d d ℂ}
    {U₀ : Matrix d d ℂ} (hU_unit : ∀ᵐ t ∂μT, U t * (U t)ᴴ = 1)
    (hU₀_unit : U₀ * U₀ᴴ = 1) (hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 μT)
    (hU₀_int : ∀ i j, U₀ i j = ∫ t, U t i j ∂μT) : ∀ᵐ t ∂μT, U t = U₀ := by
  have hdiff_int (i j : d) : Integrable (fun t ↦ ‖U t i j - U₀ i j‖ ^ 2) μT :=
    ((hU_mem i j).sub (memLp_const (U₀ i j))).norm.integrable_sq
  have hterm_int (i j : d) :
      ∫ t, ‖U t i j - U₀ i j‖ ^ 2 ∂μT = (∫ t, ‖U t i j‖ ^ 2 ∂μT) - ‖U₀ i j‖ ^ 2 := by
    let f1 : UnitAddCircle → ℝ := fun t ↦ ‖U t i j‖ ^ 2
    let f2 : UnitAddCircle → ℝ := fun _ ↦ ‖U₀ i j‖ ^ 2
    let f3 : UnitAddCircle → ℝ := fun t ↦ 2 * (U t i j * star (U₀ i j)).re
    have hf1 : Integrable f1 μT := (hU_mem i j).norm.integrable_sq
    have hf2 : Integrable f2 μT := integrable_const _
    have hf3 : Integrable f3 μT :=
      (Complex.reCLM.integrable_comp (((hU_mem i j).integrable one_le_two).mul_const _)).const_mul 2
    have hre : ∫ t, (U t i j * star (U₀ i j)).re ∂μT = ‖U₀ i j‖ ^ 2 := by
      have hc := Complex.reCLM.integral_comp_comm
        (((hU_mem i j).integrable one_le_two).mul_const (star (U₀ i j)))
      change ∫ t, Complex.reCLM (U t i j * star (U₀ i j)) ∂μT = ‖U₀ i j‖ ^ 2
      rw [hc, integral_mul_const, ← hU₀_int i j]
      simp [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    have hfn : (fun t ↦ ‖U t i j - U₀ i j‖ ^ 2) = fun t ↦ (f1 t + f2 t) - f3 t := funext fun t ↦ by
      have h := congrArg Complex.re
        (show (U t i j - U₀ i j) * star (U t i j - U₀ i j) =
            U t i j * star (U t i j) + U₀ i j * star (U₀ i j) -
              U t i j * star (U₀ i j) - star (U t i j * star (U₀ i j)) by
          simp only [star_sub, star_mul, star_star]; ring)
      simp only [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.sub_re,
        Complex.add_re, Complex.ofReal_re, Complex.conj_re] at h
      dsimp only [f1, f2, f3]; rw [RCLike.star_def]; linarith
    have hsub := integral_sub (hf1.add hf2) hf3
    have hadd := integral_add hf1 hf2
    have h2 : ∫ t, f2 t ∂μT = ‖U₀ i j‖ ^ 2 := by simp [f2, μT]
    have h3 : ∫ t, f3 t ∂μT = 2 * ‖U₀ i j‖ ^ 2 := by
      change ∫ t, 2 * (U t i j * star (U₀ i j)).re ∂μT = _; rw [integral_const_mul, hre]
    rw [hfn]; change ∫ t, ((f1 + f2) t - f3 t) ∂μT = _
    rw [hsub]; change (∫ t, (f1 t + f2 t) ∂μT) - ∫ t, f3 t ∂μT = _
    rw [hadd, h2, h3]; ring
  have hdiff_eq : ∫ t, (∑ i : d, ∑ j : d, ‖U t i j - U₀ i j‖ ^ 2) ∂μT = 0 := by
    have hUt_frob : (fun t ↦ ∑ i : d, ∑ j : d, ‖U t i j‖ ^ 2) =ᵐ[μT] fun _ ↦ (Fintype.card d : ℝ) :=
      hU_unit.mono fun _ ht ↦ sum_sq_eq_card_of_mul_conjTranspose_eq_one ht
    calc ∫ t, (∑ i : d, ∑ j : d, ‖U t i j - U₀ i j‖ ^ 2) ∂μT
        = ∑ i : d, ∑ j : d, ∫ t, ‖U t i j - U₀ i j‖ ^ 2 ∂μT := by
          rw [integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hdiff_int i j]
          exact Finset.sum_congr rfl fun i _ ↦
            integral_finsetSum Finset.univ fun j _ ↦ hdiff_int i j
      _ = (∑ i : d, ∑ j : d, ∫ t, ‖U t i j‖ ^ 2 ∂μT) - ∑ i : d, ∑ j : d, ‖U₀ i j‖ ^ 2 := by
          simp_rw [hterm_int, Finset.sum_sub_distrib]
      _ = (∫ t, (∑ i : d, ∑ j : d, ‖U t i j‖ ^ 2) ∂μT) - (Fintype.card d : ℝ) := by
          rw [sum_sq_eq_card_of_mul_conjTranspose_eq_one hU₀_unit,
            integral_finsetSum Finset.univ fun i _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦ (hU_mem i j).norm.integrable_sq]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦
            (integral_finsetSum Finset.univ fun j _ ↦ (hU_mem i j).norm.integrable_sq).symm
      _ = 0 := by rw [integral_congr_ae hUt_frob, integral_const]; simp [μT]
  have hzero : (fun t ↦ ∑ i : d, ∑ j : d, ‖U t i j - U₀ i j‖ ^ 2) =ᵐ[μT] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (integrable_finsetSum Finset.univ fun _ _ ↦
        integrable_finsetSum Finset.univ fun _ _ ↦ hdiff_int _ _)).mp hdiff_eq
  filter_upwards [hzero] with t ht
  ext i j
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp ht i (Finset.mem_univ i)
  have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi0 j (Finset.mem_univ j)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hij0))

/-- **Uniqueness of outer matrix Hardy factors up to a constant right unitary factor.**
If `h` and `h₀` are outer matrix Hardy functions where `h₀` admits a matrix Hardy boundary inverse
`h₀_inv` and `h * hᴴ = h₀ * h₀ᴴ` a.e., then there exists a constant unitary matrix
`U₀ ∈ Matrix.unitaryGroup d ℂ` such that `h.boundaryHardy t = h₀.boundaryHardy t * U₀` a.e. -/
theorem IsOuterMatrixHardy.exists_unitary_mul_ae {h h₀ h₀_inv : Matrix d d TauCeti.HardySpace}
    (hh : IsOuterMatrixHardy h) (hh₀ : IsOuterMatrixHardy h₀)
    (h₀_mul : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h₀.boundaryHardy t * h₀_inv.boundaryHardy t = 1)
    (h_eq : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h.boundaryHardy t * (h.boundaryHardy t)ᴴ = h₀.boundaryHardy t * (h₀.boundaryHardy t)ᴴ) :
    ∃ U₀ : Matrix.unitaryGroup d ℂ,
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        h.boundaryHardy t = h₀.boundaryHardy t * (U₀ : Matrix d d ℂ) := by
  let U : UnitAddCircle → Matrix d d ℂ := fun t ↦ h₀_inv.boundaryHardy t * h.boundaryHardy t
  have hU_unit_ae : ∀ᵐ t ∂μT, U t * (U t)ᴴ = 1 := by
    filter_upwards [h₀_mul, h_eq] with t ht₀ hteq
    have hleft : h₀_inv.boundaryHardy t * h₀.boundaryHardy t = 1 := mul_eq_one_comm.mp ht₀
    calc U t * (U t)ᴴ
        = h₀_inv.boundaryHardy t * (h.boundaryHardy t * (h.boundaryHardy t)ᴴ) *
            (h₀_inv.boundaryHardy t)ᴴ := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = h₀_inv.boundaryHardy t * (h₀.boundaryHardy t * (h₀.boundaryHardy t)ᴴ) *
            (h₀_inv.boundaryHardy t)ᴴ := by rw [hteq]
      _ = (h₀_inv.boundaryHardy t * h₀.boundaryHardy t) *
            (h₀_inv.boundaryHardy t * h₀.boundaryHardy t)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hleft, Matrix.conjTranspose_one, mul_one]
  have hU_unit'_ae : ∀ᵐ t ∂μT, (U t)ᴴ * U t = 1 := hU_unit_ae.mono fun _ ht ↦ mul_eq_one_comm.mp ht
  have hU_mem : ∀ i j, MemLp (fun t ↦ U t i j) 2 μT := fun i j ↦
    MemLp.of_bound (integrable_mul_boundaryHardy h₀_inv h i j).aestronglyMeasurable 1
      (hU_unit_ae.mono fun _ ht ↦ norm_entry_le_one_of_mul_conjTranspose_eq_one ht i j)
  let UH : Matrix d d TauCeti.HardySpace := liftMulBoundaryHardy h₀_inv h U EventuallyEq.rfl hU_mem
  have hUH_disk0 : UH.diskHardy 0 = h₀_inv.diskHardy 0 * h.diskHardy 0 :=
    diskHardy_liftMulBoundaryHardy h₀_inv h U EventuallyEq.rfl hU_mem (mem_ball_self zero_lt_one)
  have hdet_inv : (h₀_inv.diskHardy 0).det * (h₀.diskHardy 0).det = 1 := by
    rw [← Matrix.det_mul, mul_eq_one_comm.mp (diskHardy_zero_mul_eq_one h₀_mul), Matrix.det_one]
  have hdet_eq_ae : ∀ᵐ t ∂μT, ‖(h.boundaryHardy t).det‖ = ‖(h₀.boundaryHardy t).det‖ := by
    filter_upwards [h_eq] with t ht
    have hd := congrArg Matrix.det ht
    simp only [Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow] at hd
    have hsq : ‖(h.boundaryHardy t).det‖ ^ 2 = ‖(h₀.boundaryHardy t).det‖ ^ 2 :=
      Complex.ofReal_injective hd
    nlinarith [norm_nonneg (h.boundaryHardy t).det, norm_nonneg (h₀.boundaryHardy t).det]
  have hnorm_det_eq : ‖(h.diskHardy 0).det‖ = ‖(h₀.diskHardy 0).det‖ := by
    have hlog : Real.log ‖(h.diskHardy 0).det‖ = Real.log ‖(h₀.diskHardy 0).det‖ := by
      rw [hh.2.2, hh₀.2.2]
      exact integral_congr_ae (hdet_eq_ae.mono fun _ ht ↦ congrArg Real.log ht)
    have hexp := congrArg Real.exp hlog
    rwa [Real.exp_log (norm_pos_iff.mpr hh.2.1), Real.exp_log (norm_pos_iff.mpr hh₀.2.1)] at hexp
  set U₀ : Matrix d d ℂ := UH.diskHardy 0
  have hU₀_det : ‖U₀.det‖ = 1 := by
    have h1 : ‖(h₀_inv.diskHardy 0).det‖ * ‖(h₀.diskHardy 0).det‖ = 1 := by
      rw [← norm_mul, hdet_inv, norm_one]
    rw [hUH_disk0, Matrix.det_mul, norm_mul, hnorm_det_eq, h1]
  have hU₀_int (i j : d) : U₀ i j = ∫ t, U t i j ∂μT := by
    change (liftMulBoundaryHardy h₀_inv h U EventuallyEq.rfl hU_mem).diskHardy 0 i j = _
    rw [diskHardy_apply_zero, hardyCoeff_liftMulBoundaryHardy_eq_fourierCoeff, Matrix.of_apply]
    simp [fourierCoeff]
  have hU₀_unit : U₀ ∈ Matrix.unitaryGroup d ℂ :=
    mem_unitaryGroup_of_contraction_of_norm_det_eq_one
      (contraction_of_unitary_ae_integral hU_unit'_ae hU_mem hU₀_int) hU₀_det
  have hU_const : ∀ᵐ t ∂μT, U t = U₀ :=
    ae_eq_const_of_unitary_ae_and_integral_unitary hU_unit_ae
      (Matrix.mem_unitaryGroup_iff.mp hU₀_unit) hU_mem hU₀_int
  refine ⟨⟨U₀, hU₀_unit⟩, ?_⟩
  filter_upwards [hU_const, h₀_mul] with t ht ht₀
  rw [← ht, ← Matrix.mul_assoc, ht₀, one_mul]

/-- Symmetric uniqueness corollary: when both outer matrix Hardy factors `h` and `h₀` admit
boundary inverses `h_inv` and `h₀_inv`, the constant right unitary `U₀` satisfies both
`h = h₀ * U₀` and `h_inv = U₀ᴴ * h₀_inv` almost everywhere. -/
theorem IsOuterMatrixHardy.exists_unitary_mul_ae_and_inv
    {h h₀ h_inv h₀_inv : Matrix d d TauCeti.HardySpace}
    (hh : IsOuterMatrixHardy h) (hh₀ : IsOuterMatrixHardy h₀)
    (h_mul : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h.boundaryHardy t * h_inv.boundaryHardy t = 1)
    (h₀_mul : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h₀.boundaryHardy t * h₀_inv.boundaryHardy t = 1)
    (h_eq : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      h.boundaryHardy t * (h.boundaryHardy t)ᴴ = h₀.boundaryHardy t * (h₀.boundaryHardy t)ᴴ) :
    ∃ U₀ : Matrix.unitaryGroup d ℂ,
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        h.boundaryHardy t = h₀.boundaryHardy t * (U₀ : Matrix d d ℂ)) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        h_inv.boundaryHardy t = (U₀ : Matrix d d ℂ)ᴴ * h₀_inv.boundaryHardy t) := by
  obtain ⟨U₀, hU₀⟩ := hh.exists_unitary_mul_ae hh₀ h₀_mul h_eq
  refine ⟨U₀, hU₀, ?_⟩
  filter_upwards [hU₀, h_mul, h₀_mul] with t ht htm ht₀m
  have hleft : h₀_inv.boundaryHardy t * h₀.boundaryHardy t = 1 := mul_eq_one_comm.mp ht₀m
  have hU₀_inv : (U₀ : Matrix d d ℂ)ᴴ * (U₀ : Matrix d d ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U₀.prop
  calc h_inv.boundaryHardy t
      = (U₀ : Matrix d d ℂ)ᴴ * (1 * ((U₀ : Matrix d d ℂ) * h_inv.boundaryHardy t)) := by
        rw [one_mul, ← Matrix.mul_assoc, hU₀_inv, one_mul]
    _ = (U₀ : Matrix d d ℂ)ᴴ * h₀_inv.boundaryHardy t *
          ((h₀.boundaryHardy t * (U₀ : Matrix d d ℂ)) * h_inv.boundaryHardy t) := by
        rw [← hleft]; simp only [Matrix.mul_assoc]
    _ = (U₀ : Matrix d d ℂ)ᴴ * h₀_inv.boundaryHardy t := by rw [← ht, htm, mul_one]

end OuterMatrixHardy

/-! ### Log-determinant bounds, weight integrability, and intersection of past and future -/

section LogDetAndIPF

variable {d : Type*} [Fintype d]

private lemma norm_toLp_mulVec_le (B : Matrix d d ℂ) (v : d → ℂ) :
    ‖WithLp.toLp 2 (B *ᵥ v)‖ ≤ √(∑ i : d, ∑ j : d, ‖B i j‖ ^ 2) * ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (B *ᵥ v)‖ ^ 2 ≤
      (∑ i : d, ∑ j : d, ‖B i j‖ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    have htri : ‖∑ j : d, B i j * v j‖ ≤ ∑ j : d, ‖B i j‖ * ‖v j‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖B i j‖) (fun j ↦ ‖v j‖))
  have hnn : 0 ≤ √(∑ i : d, ∑ j : d, ‖B i j‖ ^ 2) * ‖WithLp.toLp 2 v‖ := by positivity
  have hrhs : (√(∑ i : d, ∑ j : d, ‖B i j‖ ^ 2) * ‖WithLp.toLp 2 v‖) ^ 2 =
      (∑ i : d, ∑ j : d, ‖B i j‖ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  nlinarith [norm_nonneg (WithLp.toLp 2 (B *ᵥ v)), hsq, hrhs, hnn]

private lemma lp_coeFn_sum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) (f : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Lp.coeFn_zero E p μ).mono fun _ hx ↦ by
      simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx hih
    rw [hx, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma fourierCoeff_fourier_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (k m : ℤ) (v : E) :
    fourierCoeff (fun t : UnitAddCircle ↦ fourier k t • v) m =
      (if m = k then (1 : ℂ) else 0) • v := by
  simp only [fourierCoeff, smul_smul, ← fourier_add]; rw [integral_smul_const]
  have h0 := congrFun (fourierCoeff_fourier (T := 1) k) m
  rw [fourierCoeff] at h0
  rw [show ∫ t : UnitAddCircle, fourier (-m + k) t ∂μT = if m = k then 1 else 0 by
    simpa [smul_eq_mul, ← fourier_add, Pi.single_apply, eq_comm] using h0.symm]

private lemma re_trace_le_sum_norm_diag (M : Matrix d d ℂ) :
    M.trace.re ≤ ∑ i : d, ‖M i i‖ := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ ↦ by rw [Matrix.diag_apply]; exact Complex.re_le_norm _

variable [DecidableEq d]

/-- **Hadamard's inequality** for complex square matrices: `‖A.det‖` is bounded by the product of
the Euclidean `ℓ²` norms of the columns of `A`. -/
theorem norm_det_le_prod_col_l2Norm (A : Matrix d d ℂ) :
    ‖A.det‖ ≤ ∏ j : d, √(∑ i : d, ‖A i j‖ ^ 2) := by
  let b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d) := EuclideanSpace.basisFun d ℂ
  let v : d → EuclideanSpace ℂ d := fun j ↦ WithLp.toLp 2 fun i ↦ A i j
  have hM : b.toBasis.toMatrix v = A := by ext i j; simp [b, v, Module.Basis.toMatrix_apply]
  have hdet : b.toBasis.det v = A.det := by rw [Module.Basis.det_apply, hM]
  have hnorm (j : d) : ‖v j‖ = √(∑ i : d, ‖A i j‖ ^ 2) := by rw [PiLp.norm_eq_of_L2]
  simpa only [hdet, hnorm] using b.norm_det_le_prod_norm v

/-- Upper log-determinant bound for invertible complex matrices:
`Real.log ‖A.det‖ ≤ (1 / 2) * ∑ i, ∑ j, ‖A i j‖ ^ 2`. -/
theorem log_norm_det_le_half_sum_sq {A : Matrix d d ℂ} (hA : A.det ≠ 0) :
    Real.log ‖A.det‖ ≤ (1 / 2 : ℝ) * ∑ i : d, ∑ j : d, ‖A i j‖ ^ 2 := by
  have hdet_pos : 0 < ‖A.det‖ := norm_pos_iff.mpr hA
  have hhad_sq : ‖A.det‖ ^ 2 ≤ ∏ j : d, ∑ i : d, ‖A i j‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_det_le_prod_col_l2Norm A) 2).trans_eq <|
      (Finset.prod_pow Finset.univ 2 fun j : d ↦ √(∑ i : d, ‖A i j‖ ^ 2)).symm.trans
        (Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
  have hcol_pos (j : d) : 0 < ∑ i : d, ‖A i j‖ ^ 2 := by
    by_contra hle
    have hprod0 : ∏ k : d, ∑ i : d, ‖A i k‖ ^ 2 = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
      (le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
    rw [hprod0] at hhad_sq; nlinarith [sq_pos_of_pos hdet_pos]
  have hlog : 2 * Real.log ‖A.det‖ ≤ ∑ j : d, ∑ i : d, ‖A i j‖ ^ 2 := by
    calc 2 * Real.log ‖A.det‖
        = Real.log (‖A.det‖ ^ 2) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (∏ j : d, ∑ i : d, ‖A i j‖ ^ 2) :=
          Real.log_le_log (sq_pos_of_pos hdet_pos) hhad_sq
      _ = ∑ j : d, Real.log (∑ i : d, ‖A i j‖ ^ 2) := Real.log_prod fun j _ ↦ (hcol_pos j).ne'
      _ ≤ ∑ j : d, ∑ i : d, ‖A i j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ (Real.log_le_sub_one_of_pos (hcol_pos j)).trans (by linarith)
  rw [Finset.sum_comm] at hlog; linarith

/-- Two-sided matrix log-determinant inequality in entrywise sum-of-squares form for invertible
`A : Matrix d d ℂ`. -/
theorem abs_log_norm_det_le_sum_sq {A : Matrix d d ℂ} (hA : A.det ≠ 0) :
    |Real.log ‖A.det‖| ≤
      (1 / 2 : ℝ) * ((∑ i : d, ∑ j : d, ‖A i j‖ ^ 2) + ∑ i : d, ∑ j : d, ‖A⁻¹ i j‖ ^ 2) := by
  have hAinv : A⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hA
  have h1 := log_norm_det_le_half_sum_sq hA
  have h2 := log_norm_det_le_half_sum_sq hAinv
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, Real.log_inv] at h2
  have hnn1 : 0 ≤ ∑ i : d, ∑ j : d, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∑ i : d, ∑ j : d, ‖A⁻¹ i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [abs_le]; constructor <;> linarith

section FrobeniusLogDet

open scoped Matrix.Norms.Frobenius

/-- Two-sided matrix log-determinant inequality in Frobenius norm form for invertible
`A : Matrix d d ℂ`. -/
theorem abs_log_norm_det_le_frobenius {A : Matrix d d ℂ} (hA : A.det ≠ 0) :
    |Real.log ‖A.det‖| ≤ (1 / 2 : ℝ) * (‖A‖ ^ 2 + ‖A⁻¹‖ ^ 2) := by
  have hsq (M : Matrix d d ℂ) : ‖M‖ ^ 2 = ∑ i : d, ∑ j : d, ‖M i j‖ ^ 2 := by
    have hnn : 0 ≤ ∑ i : d, ∑ j : d, ‖M i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hdef : ‖M‖ = (∑ i : d, ∑ j : d, ‖M i j‖ ^ 2) ^ (1 / 2 : ℝ) := by
      simpa using Matrix.frobenius_norm_def M
    rw [hdef, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  rw [hsq A, hsq A⁻¹]; exact abs_log_norm_det_le_sum_sq hA

end FrobeniusLogDet

private lemma cfc_sqrt_eq_cfc_real_sqrt {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    open scoped MatrixOrder in CFC.sqrt A = cfc Real.sqrt A := by
  open scoped MatrixOrder in
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : 0 ≤ x
  · simp [Real.coe_toNNReal', hx]
  · have hle : x ≤ 0 := le_of_not_ge hx
    simp [Real.coe_toNNReal', hle, Real.sqrt_eq_zero_of_nonpos hle]

/-- For a positive-semidefinite complex matrix `A`, `cfc Real.sqrt A` is Hermitian. -/
theorem PosSemidef.isHermitian_cfc_sqrt {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    (cfc Real.sqrt A).IsHermitian := by
  rw [hA.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian,
    Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.diagonal_conjTranspose, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- For a positive-semidefinite complex matrix `A`, `cfc Real.sqrt A * cfc Real.sqrt A = A`. -/
theorem PosSemidef.cfc_sqrt_mul_self {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    cfc Real.sqrt A * cfc Real.sqrt A = A := by
  open scoped MatrixOrder in
  rw [← cfc_sqrt_eq_cfc_real_sqrt hA]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg

/-- For a positive-definite complex matrix `A`, `cfc Real.sqrt A` is a unit. -/
theorem PosDef.isUnit_cfc_sqrt {A : Matrix d d ℂ} (hA : A.PosDef) :
    IsUnit (cfc Real.sqrt A) := by
  have hdet : (cfc Real.sqrt A).det * (cfc Real.sqrt A).det = A.det := by
    rw [← Matrix.det_mul, hA.posSemidef.cfc_sqrt_mul_self]
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit fun h0 ↦ ?_)
  rw [h0, zero_mul] at hdet
  exact ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit).ne_zero hdet.symm

/-- For a positive-definite complex matrix `A`, `(cfc Real.sqrt A)⁻¹ = cfc Real.sqrt A⁻¹`. -/
theorem PosDef.cfc_sqrt_inv {A : Matrix d d ℂ} (hA : A.PosDef) :
    (cfc Real.sqrt A)⁻¹ = cfc Real.sqrt A⁻¹ := by
  open scoped MatrixOrder in
  rw [← cfc_sqrt_eq_cfc_real_sqrt hA.posSemidef, ← cfc_sqrt_eq_cfc_real_sqrt hA.inv.posSemidef]
  exact hA.posSemidef.inv_sqrt

private lemma PosSemidef.sum_sq_cfc_sqrt {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    ∑ i : d, ∑ j : d, ‖cfc Real.sqrt A i j‖ ^ 2 = A.trace.re := by
  rw [← trace_re_mul_conjTranspose, hA.isHermitian_cfc_sqrt.eq, hA.cfc_sqrt_mul_self]

/-- For a positive-definite complex matrix `A`, `|Real.log ‖A.det‖| ≤ A.trace.re + A⁻¹.trace.re`.
This follows immediately from `abs_log_norm_det_le_sum_sq` applied to `cfc Real.sqrt A`. -/
theorem PosDef.abs_log_norm_det_le_re_trace {A : Matrix d d ℂ} (hA : A.PosDef) :
    |Real.log ‖A.det‖| ≤ A.trace.re + A⁻¹.trace.re := by
  set S : Matrix d d ℂ := cfc Real.sqrt A
  have hS_det : S.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det S).mp hA.isUnit_cfc_sqrt |>.ne_zero
  have hdet_eq : ‖A.det‖ = ‖S.det‖ ^ 2 := by
    rw [← hA.posSemidef.cfc_sqrt_mul_self, Matrix.det_mul, norm_mul, sq]
  have hbound := abs_log_norm_det_le_sum_sq hS_det
  rw [hA.posSemidef.sum_sq_cfc_sqrt, hA.cfc_sqrt_inv, hA.inv.posSemidef.sum_sq_cfc_sqrt] at hbound
  rw [hdet_eq, Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- If `w : UnitAddCircle → Matrix d d ℂ` is positive definite almost everywhere and both `w` and
`w⁻¹` are entrywise integrable on the circle, then `t ↦ Real.log ‖(w t).det‖` is integrable on
the circle. -/
theorem integrable_log_norm_det_of_posDef {w : UnitAddCircle → Matrix d d ℂ}
    (hw_pos : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (w t).PosDef)
    (hw_int : ∀ i j, Integrable (fun t ↦ w t i j) (AddCircle.haarAddCircle (T := 1)))
    (hw_inv_int : ∀ i j, Integrable (fun t ↦ (w t)⁻¹ i j) (AddCircle.haarAddCircle (T := 1))) :
    Integrable (fun t ↦ Real.log ‖(w t).det‖) (AddCircle.haarAddCircle (T := 1)) := by
  have hdet_meas : AEStronglyMeasurable (fun t ↦ (w t).det) μT := by
    simp only [Matrix.det_apply]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun σ _ ↦
      (Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
        (hw_int (σ i) i).aestronglyMeasurable).const_smul _
  have hlog_meas : AEStronglyMeasurable (fun t ↦ Real.log ‖(w t).det‖) μT :=
    ((Real.measurable_log.comp continuous_norm.measurable).comp_aemeasurable
      hdet_meas.aemeasurable).aestronglyMeasurable
  have hdom_int : Integrable (fun t ↦ (∑ i : d, ‖w t i i‖) + ∑ i : d, ‖(w t)⁻¹ i i‖) μT :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hw_int i i).norm).add
      (integrable_finsetSum Finset.univ fun i _ ↦ (hw_inv_int i i).norm)
  refine hdom_int.mono' hlog_meas (hw_pos.mono fun t ht ↦ ?_)
  rw [Real.norm_eq_abs]
  exact ht.abs_log_norm_det_le_re_trace.trans
    (add_le_add (re_trace_le_sum_norm_diag (w t)) (re_trace_le_sum_norm_diag (w t)⁻¹))

private lemma aestronglyMeasurable_cfc_sqrt {w : UnitAddCircle → Matrix d d ℂ}
    (hw_pos : ∀ᵐ t ∂μT, (w t).PosDef)
    (hw_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ w t i j) μT) :
    AEStronglyMeasurable (fun t ↦ cfc Real.sqrt (w t)) μT := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := Matrix.l2OpNormedAlgebraReal
  have hw_m : AEMeasurable w μT :=
    (Matrix.measurable_of d d ℂ).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ (hw_meas i j).aemeasurable)
  have hcfc_m : AEMeasurable (fun t ↦ CFC.sqrt (w t)) μT :=
    (CFC.measurable_sqrt (A := Matrix d d ℂ)).comp_aemeasurable hw_m
  exact (hcfc_m.congr (hw_pos.mono fun _ ht ↦
    cfc_sqrt_eq_cfc_real_sqrt ht.posSemidef)).aestronglyMeasurable

/-- The weighted Fourier mode `t ↦ fourier (-k) t • toLp 2 (cfc Real.sqrt (w t) *ᵥ e_r)` belongs
to `L²(μT, EuclideanSpace ℂ d)`. -/
theorem memLp_fourier_smul_cfc_sqrt_mulVec {w : UnitAddCircle → Matrix d d ℂ}
    (hw_pos : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (w t).PosDef)
    (hw_int : ∀ i j, Integrable (fun t ↦ w t i j) (AddCircle.haarAddCircle (T := 1)))
    (k : ℤ) (r : d) :
    MemLp (fun t : UnitAddCircle ↦
        fourier (-k) t • WithLp.toLp 2 (cfc Real.sqrt (w t) *ᵥ Pi.single r (1 : ℂ))) 2
      (AddCircle.haarAddCircle (T := 1)) := by
  have hsqrt_m : AEStronglyMeasurable (fun t ↦ cfc Real.sqrt (w t)) μT :=
    aestronglyMeasurable_cfc_sqrt hw_pos fun i j ↦ (hw_int i j).aestronglyMeasurable
  have hvec_m : AEStronglyMeasurable (fun t : UnitAddCircle ↦
      fourier (-k) t • WithLp.toLp 2 (cfc Real.sqrt (w t) *ᵥ Pi.single r (1 : ℂ))) μT := by
    have hcont_mul : Continuous fun M : Matrix d d ℂ ↦
        WithLp.toLp 2 (M *ᵥ Pi.single r (1 : ℂ)) :=
      (PiLp.continuous_toLp 2 (fun _ : d ↦ ℂ)).comp <| continuous_pi fun i ↦ by
        simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply]
        exact (continuous_apply r).comp (continuous_apply i)
    exact (fourier (-k)).continuous.aestronglyMeasurable.smul
      (hcont_mul.comp_aestronglyMeasurable hsqrt_m)
  rw [memLp_two_iff_integrable_sq_norm hvec_m]
  have hnorm_ae : (fun t : UnitAddCircle ↦
      ‖fourier (-k) t • WithLp.toLp 2 (cfc Real.sqrt (w t) *ᵥ Pi.single r (1 : ℂ))‖ ^ 2) =ᵐ[μT]
      fun t ↦ (w t r r).re := by
    filter_upwards [hw_pos] with t ht
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, PiLp.norm_sq_eq_of_L2]
    have hrr : ((cfc Real.sqrt (w t))ᴴ * cfc Real.sqrt (w t)) r r = w t r r := by
      rw [ht.posSemidef.isHermitian_cfc_sqrt.eq, ht.posSemidef.cfc_sqrt_mul_self]
    rw [← hrr, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply,
      Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  exact (Complex.reCLM.integrable_comp (hw_int r r)).congr hnorm_ae.symm

/-- The `L²` class of the weighted Fourier generator
`t ↦ fourier (-k) t • w(t)^{1/2} e_r` in `Lp (EuclideanSpace ℂ d) 2 μT`. -/
def weightedFourierLp (w : UnitAddCircle → Matrix d d ℂ)
    (hw_pos : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (w t).PosDef)
    (hw_int : ∀ i j, Integrable (fun t ↦ w t i j) (AddCircle.haarAddCircle (T := 1)))
    (k : ℤ) (r : d) :
    Lp (EuclideanSpace ℂ d) 2 (AddCircle.haarAddCircle (T := 1)) :=
  (memLp_fourier_smul_cfc_sqrt_mulVec hw_pos hw_int k r).toLp _

/-- Definitional formula for `Matrix.weightedFourierLp`. -/
theorem weightedFourierLp_def (w : UnitAddCircle → Matrix d d ℂ)
    (hw_pos : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (w t).PosDef)
    (hw_int : ∀ i j, Integrable (fun t ↦ w t i j) (AddCircle.haarAddCircle (T := 1)))
    (k : ℤ) (r : d) :
    weightedFourierLp w hw_pos hw_int k r =
      (memLp_fourier_smul_cfc_sqrt_mulVec hw_pos hw_int k r).toLp _ := (rfl)

/-- Almost-everywhere representative of `Matrix.weightedFourierLp`. -/
theorem coeFn_weightedFourierLp (w : UnitAddCircle → Matrix d d ℂ)
    (hw_pos : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (w t).PosDef)
    (hw_int : ∀ i j, Integrable (fun t ↦ w t i j) (AddCircle.haarAddCircle (T := 1)))
    (k : ℤ) (r : d) :
    ⇑(weightedFourierLp w hw_pos hw_int k r) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ fourier (-k) t • WithLp.toLp 2 (cfc Real.sqrt (w t) *ᵥ Pi.single r (1 : ℂ)) :=
  (memLp_fourier_smul_cfc_sqrt_mulVec hw_pos hw_int k r).coeFn_toLp

private lemma integrable_and_exists_fourierCoeff_clm {w : UnitAddCircle → Matrix d d ℂ}
    (hw_pos : ∀ᵐ t ∂μT, (w t).PosDef)
    (hw_inv_int : ∀ i j, Integrable (fun t ↦ (w t)⁻¹ i j) μT) :
    (∀ g : Lp (EuclideanSpace ℂ d) 2 μT,
      Integrable (fun t ↦ WithLp.toLp 2 (cfc Real.sqrt (w t)⁻¹ *ᵥ (g t).ofLp)) μT) ∧
    ∀ m : ℤ, ∃ L : Lp (EuclideanSpace ℂ d) 2 μT →L[ℂ] EuclideanSpace ℂ d,
      ∀ g, L g = fourierCoeff (fun t ↦ WithLp.toLp 2 (cfc Real.sqrt (w t)⁻¹ *ᵥ (g t).ofLp)) m := by
  have hw_inv_pos : ∀ᵐ t ∂μT, (w t)⁻¹.PosDef := hw_pos.mono fun _ ht ↦ ht.inv
  have hB_meas : AEStronglyMeasurable (fun t ↦ cfc Real.sqrt (w t)⁻¹) μT :=
    aestronglyMeasurable_cfc_sqrt hw_inv_pos fun i j ↦ (hw_inv_int i j).aestronglyMeasurable
  let fB : UnitAddCircle → ℝ := fun t ↦ √(∑ i : d, ∑ j : d, ‖cfc Real.sqrt (w t)⁻¹ i j‖ ^ 2)
  have hfB_mem : MemLp fB 2 μT := by
    have hfB_m : AEStronglyMeasurable fB μT := by
      have hc : Continuous fun M : Matrix d d ℂ ↦ √(∑ i : d, ∑ j : d, ‖M i j‖ ^ 2) :=
        Real.continuous_sqrt.comp <| continuous_finsetSum _ fun i _ ↦
          continuous_finsetSum _ fun j _ ↦
            (continuous_norm.comp ((continuous_apply j).comp (continuous_apply i))).pow 2
      exact hc.comp_aestronglyMeasurable hB_meas
    rw [memLp_two_iff_integrable_sq_norm hfB_m]
    have hsq_ae : (fun t ↦ ‖fB t‖ ^ 2) =ᵐ[μT] fun t ↦ ((w t)⁻¹).trace.re :=
      hw_inv_pos.mono fun t ht ↦ by
        dsimp only [fB]
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact ht.posSemidef.sum_sq_cfc_sqrt
    have htr_int : Integrable (fun t ↦ ((w t)⁻¹).trace.re) μT := by
      simp only [Matrix.trace, Complex.re_sum]
      exact integrable_finsetSum Finset.univ fun i _ ↦ by
        simp only [Matrix.diag_apply]; exact Complex.reCLM.integrable_comp (hw_inv_int i i)
    exact htr_int.congr hsq_ae.symm
  let mulInv (g : Lp (EuclideanSpace ℂ d) 2 μT) : UnitAddCircle → EuclideanSpace ℂ d :=
    fun t ↦ WithLp.toLp 2 (cfc Real.sqrt (w t)⁻¹ *ᵥ (g t).ofLp)
  have hmulInv_int (g : Lp (EuclideanSpace ℂ d) 2 μT) : Integrable (mulInv g) μT := by
    have hcont : Continuous fun p : Matrix d d ℂ × EuclideanSpace ℂ d ↦
        WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp) :=
      (PiLp.continuous_toLp 2 (fun _ : d ↦ ℂ)).comp <| continuous_pi fun i ↦
        continuous_finsetSum _ fun j _ ↦
          ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
            ((continuous_apply j).comp
              ((PiLp.continuous_ofLp 2 (fun _ : d ↦ ℂ)).comp continuous_snd))
    exact (hfB_mem.integrable_mul (Lp.memLp g).norm).mono'
      (hcont.comp_aestronglyMeasurable (hB_meas.prodMk (Lp.aestronglyMeasurable g)))
      (Eventually.of_forall fun t ↦ norm_toLp_mulVec_le (cfc Real.sqrt (w t)⁻¹) (g t).ofLp)
  refine ⟨hmulInv_int, fun m ↦ ?_⟩
  let lin : Lp (EuclideanSpace ℂ d) 2 μT →ₗ[ℂ] EuclideanSpace ℂ d :=
    { toFun := fun g ↦ fourierCoeff (mulInv g) m
      map_add' := fun g₁ g₂ ↦ by
        have hae : mulInv (g₁ + g₂) =ᵐ[μT] fun t ↦ mulInv g₁ t + mulInv g₂ t :=
          (Lp.coeFn_add g₁ g₂).mono fun t ht ↦ by
            ext i; change (cfc Real.sqrt (w t)⁻¹ *ᵥ ((g₁ + g₂) t).ofLp) i =
              (cfc Real.sqrt (w t)⁻¹ *ᵥ (g₁ t).ofLp) i + (cfc Real.sqrt (w t)⁻¹ *ᵥ (g₂ t).ofLp) i
            rw [ht, Pi.add_apply, WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply]
        rw [fourierCoeff_congr_ae hae]; simp only [fourierCoeff, smul_add]
        exact integral_add ((hmulInv_int g₁).fourier_smul (-m)) ((hmulInv_int g₂).fourier_smul (-m))
      map_smul' := fun c g ↦ by
        have hae : mulInv (c • g) =ᵐ[μT] fun t ↦ c • mulInv g t :=
          (Lp.coeFn_smul c g).mono fun t ht ↦ by
            ext i; change (cfc Real.sqrt (w t)⁻¹ *ᵥ ((c • g) t).ofLp) i =
              c * (cfc Real.sqrt (w t)⁻¹ *ᵥ (g t).ofLp) i
            rw [ht, Pi.smul_apply, WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [fourierCoeff_congr_ae hae]
        simp only [fourierCoeff, RingHom.id_apply, smul_comm (fourier (-m) _) c]
        exact integral_smul c _ }
  refine ⟨lin.mkContinuous ‖hfB_mem.toLp fB‖ fun g ↦ ?_, fun _ ↦ rfl⟩
  change ‖∫ t, fourier (-m) t • mulInv g t ∂μT‖ ≤ ‖hfB_mem.toLp fB‖ * ‖g‖
  have hle1 : ‖∫ t, fourier (-m) t • mulInv g t ∂μT‖ ≤ ∫ t, fB t * ‖g t‖ ∂μT :=
    (norm_integral_le_integral_norm _).trans <|
      integral_mono ((hmulInv_int g).fourier_smul (-m)).norm
        (hfB_mem.integrable_mul (Lp.memLp g).norm) fun t ↦ by
          rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
          exact norm_toLp_mulVec_le (cfc Real.sqrt (w t)⁻¹) (g t).ofLp
  have hle2 : ∫ t, fB t * ‖g t‖ ∂μT ≤ ‖hfB_mem.toLp fB‖ * ‖g‖ := by
    have h1 : ∫ t, fB t * ‖g t‖ ∂μT = ∫ t, ‖(hfB_mem.toLp fB) t‖ * ‖g t‖ ∂μT :=
      integral_congr_ae (hfB_mem.coeFn_toLp.mono fun t ht ↦ by
        dsimp only; rw [ht, Real.norm_of_nonneg (Real.sqrt_nonneg _)])
    rw [h1]
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have hmem1 : MemLp (fun t ↦ ‖(hfB_mem.toLp fB) t‖) (ENNReal.ofReal 2) μT := by
      rw [← h2eq]; exact (Lp.memLp (hfB_mem.toLp fB)).norm
    have hmem2 : MemLp (fun t ↦ ‖g t‖) (ENNReal.ofReal 2) μT := by
      rw [← h2eq]; exact (Lp.memLp g).norm
    have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      hmem1 hmem2
    have ha : (∫ t, ‖(hfB_mem.toLp fB) t‖ ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) = ‖hfB_mem.toLp fB‖ := by
      rw [← Real.sqrt_eq_rpow]
      simpa only [Real.rpow_two, Lp.integral_norm_sq_eq_norm_sq] using
        Real.sqrt_sq (norm_nonneg (hfB_mem.toLp fB))
    have hb : (∫ t, ‖g t‖ ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) = ‖g‖ := by
      rw [← Real.sqrt_eq_rpow]
      simpa only [Real.rpow_two, Lp.integral_norm_sq_eq_norm_sq] using
        Real.sqrt_sq (norm_nonneg g)
    have hle' : ∫ t, ‖(hfB_mem.toLp fB) t‖ * ‖g t‖ ∂μT ≤
        (∫ t, ‖(hfB_mem.toLp fB) t‖ ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) *
          (∫ t, ‖g t‖ ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) := by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hcs
    exact hle'.trans_eq (congrArg₂ (· * ·) ha hb)
  exact hle1.trans hle2

private lemma lp_coeFn_double_sum {α β E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ℤ) [Fintype β] (f : ℤ → β → Lp E 2 μ) :
    ⇑(∑ k ∈ s, ∑ r : β, f k r) =ᵐ[μ] fun t ↦ ∑ k ∈ s, ∑ r : β, f k r t := by
  have h1 := lp_coeFn_sum s fun k ↦ ∑ r : β, f k r
  have h2 : ∀ k ∈ s, ⇑(∑ r : β, f k r) =ᵐ[μ] fun t ↦ ∑ r : β, f k r t :=
    fun k _ ↦ lp_coeFn_sum Finset.univ (f k)
  filter_upwards [h1, (ae_ball_iff (Finset.countable_toSet _)).mpr h2] with t ht1 ht2
  rw [ht1]; exact Finset.sum_congr rfl fun k hk ↦ ht2 k hk

/-- **Intersection of Past and Future (`eq:IPF`).**
For an almost everywhere positive-definite matrix weight `w` on the circle with both `w` and `w⁻¹`
entrywise integrable, the intersection of the closed past subspace up to index `n` and the closed
future subspace from index `1` in `L²(μT, EuclideanSpace ℂ d)` equals the finite-dimensional span
of the weighted Fourier modes with indices `1 ≤ k ≤ n`. -/
theorem intersection_past_future_eq_span {w : UnitAddCircle → Matrix d d ℂ}
    (hw_pos : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (w t).PosDef)
    (hw_int : ∀ i j, Integrable (fun t ↦ w t i j) (AddCircle.haarAddCircle (T := 1)))
    (hw_inv_int : ∀ i j, Integrable (fun t ↦ (w t)⁻¹ i j) (AddCircle.haarAddCircle (T := 1)))
    (n : ℤ) :
    (Submodule.span ℂ {v | ∃ (k : ℤ) (r : d), k ≤ n ∧
        v = weightedFourierLp w hw_pos hw_int k r}).topologicalClosure ⊓
      (Submodule.span ℂ {v | ∃ (k : ℤ) (r : d), 1 ≤ k ∧
        v = weightedFourierLp w hw_pos hw_int k r}).topologicalClosure =
      Submodule.span ℂ {v | ∃ (k : ℤ) (r : d), 1 ≤ k ∧ k ≤ n ∧
        v = weightedFourierLp w hw_pos hw_int k r} := by
  refine le_antisymm ?_ (le_inf
    ((Submodule.span_mono (by rintro _ ⟨k, r, _, hkn, hv⟩; exact ⟨k, r, hkn, hv⟩)).trans
      (Submodule.le_topologicalClosure _))
    ((Submodule.span_mono (by rintro _ ⟨k, r, h1k, _, hv⟩; exact ⟨k, r, h1k, hv⟩)).trans
      (Submodule.le_topologicalClosure _)))
  obtain ⟨hmulInv_int, hLm⟩ := integrable_and_exists_fourierCoeff_clm hw_pos hw_inv_int
  let mulInv (g : Lp (EuclideanSpace ℂ d) 2 μT) : UnitAddCircle → EuclideanSpace ℂ d :=
    fun t ↦ WithLp.toLp 2 (cfc Real.sqrt (w t)⁻¹ *ᵥ (g t).ofLp)
  have hmulInv_gen (k : ℤ) (r : d) :
      mulInv (weightedFourierLp w hw_pos hw_int k r) =ᵐ[μT]
        fun t ↦ fourier (-k) t • WithLp.toLp 2 (Pi.single r (1 : ℂ)) := by
    filter_upwards [hw_pos, coeFn_weightedFourierLp w hw_pos hw_int k r] with t ht hg
    change WithLp.toLp 2 (cfc Real.sqrt (w t)⁻¹ *ᵥ
      ((weightedFourierLp w hw_pos hw_int k r) t).ofLp) =
      fourier (-k) t • WithLp.toLp 2 (Pi.single r (1 : ℂ))
    rw [hg]; ext i
    have hprod : cfc Real.sqrt (w t)⁻¹ * cfc Real.sqrt (w t) = 1 := by
      rw [← ht.cfc_sqrt_inv]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ht.isUnit_cfc_sqrt)
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hprod,
      Matrix.one_mulVec, Pi.smul_apply]
  have hfcoeff_gen (m k : ℤ) (r : d) :
      fourierCoeff (mulInv (weightedFourierLp w hw_pos hw_int k r)) m =
        (if m = -k then (1 : ℂ) else 0) • WithLp.toLp 2 (Pi.single r (1 : ℂ)) := by
    rw [fourierCoeff_congr_ae (hmulInv_gen k r)]; exact fourierCoeff_fourier_smul (-k) m _
  intro g ⟨hg_past, hg_fut⟩
  have hvan_low (m : ℤ) (hm : m < -n) : fourierCoeff (mulInv g) m = 0 := by
    obtain ⟨L, hL⟩ := hLm m; rw [← hL g]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
      rintro _ ⟨k, r, hkn, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL, hfcoeff_gen]
      simp [show m ≠ -k by omega]) L.isClosed_ker hg_past
  have hvan_high (m : ℤ) (hm : 0 ≤ m) : fourierCoeff (mulInv g) m = 0 := by
    obtain ⟨L, hL⟩ := hLm m; rw [← hL g]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
      rintro _ ⟨k, r, h1k, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL, hfcoeff_gen]
      simp [show m ≠ -k by omega]) L.isClosed_ker hg_fut
  let p : UnitAddCircle → EuclideanSpace ℂ d :=
    fun t ↦ ∑ k ∈ Finset.Icc (1 : ℤ) n, fourier (-k) t • fourierCoeff (mulInv g) (-k)
  have hp_int : Integrable p μT := integrable_finsetSum _ fun k _ ↦
    ((fourier (-k)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_const _
  have hp_fcoeff (m : ℤ) : fourierCoeff p m = fourierCoeff (mulInv g) m := by
    have hsum : fourierCoeff p m = ∑ k ∈ Finset.Icc (1 : ℤ) n,
        (if m = -k then (1 : ℂ) else 0) • fourierCoeff (mulInv g) (-k) := by
      simp only [fourierCoeff, p, Finset.smul_sum]
      rw [integral_finsetSum _ fun k _ ↦
        (((fourier (-k)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).smul_const _).fourier_smul (-m)]
      exact Finset.sum_congr rfl fun k _ ↦ fourierCoeff_fourier_smul (-k) m _
    rw [hsum]
    by_cases hm : 1 ≤ -m ∧ -m ≤ n
    · rw [Finset.sum_eq_single (-m)]
      · simp
      · intro k _ hk; simp [show m ≠ -k by omega]
      · intro hmem; exact absurd (Finset.mem_Icc.mpr hm) hmem
    · have hzero : ∀ k ∈ Finset.Icc (1 : ℤ) n, m ≠ -k := fun k hk heq ↦
        hm ⟨by have := (Finset.mem_Icc.mp hk).1; omega, by have := (Finset.mem_Icc.mp hk).2; omega⟩
      rw [Finset.sum_eq_zero fun k hk ↦ by simp [hzero k hk]]
      rcases lt_or_ge m (-n) with hlt | hge
      · exact (hvan_low m hlt).symm
      · exact (hvan_high m (by omega)).symm
  have hmulInv_eq_p : mulInv g =ᵐ[μT] p :=
    (hmulInv_int g).ae_eq_of_forall_fourierCoeff_eq hp_int fun m ↦ (hp_fcoeff m).symm
  let term : ℤ → d → Lp (EuclideanSpace ℂ d) 2 μT := fun k r ↦
    (fourierCoeff (mulInv g) (-k)).ofLp r • weightedFourierLp w hw_pos hw_int k r
  have hg_eq : g = ∑ k ∈ Finset.Icc (1 : ℤ) n, ∑ r : d, term k r := by
    apply Lp.ext
    have hall : ∀ᵐ t ∂μT, ∀ (k : ℤ) (r : d), term k r t =
        (fourierCoeff (mulInv g) (-k)).ofLp r •
          (fourier (-k) t • WithLp.toLp 2 (cfc Real.sqrt (w t) *ᵥ Pi.single r (1 : ℂ))) :=
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun r ↦ by
        filter_upwards [Lp.coeFn_smul ((fourierCoeff (mulInv g) (-k)).ofLp r)
          (weightedFourierLp w hw_pos hw_int k r),
          coeFn_weightedFourierLp w hw_pos hw_int k r] with t ht1 ht2
        rw [ht1, Pi.smul_apply, ht2]
    filter_upwards [hw_pos, hmulInv_eq_p, lp_coeFn_double_sum (Finset.Icc (1 : ℤ) n) term,
      hall] with t ht hmp hcomb ht_term
    rw [hcomb, Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ht_term k r]
    have hprod : cfc Real.sqrt (w t) * cfc Real.sqrt (w t)⁻¹ = 1 := by
      rw [← ht.cfc_sqrt_inv]
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ht.isUnit_cfc_sqrt)
    have hgt : g t = WithLp.toLp 2 (cfc Real.sqrt (w t) *ᵥ (p t).ofLp) := by
      rw [← hmp]; ext i; simp [mulInv, Matrix.mulVec_mulVec, hprod]
    rw [hgt]; ext i
    simp only [p, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
      Matrix.col_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hg_eq]
  exact Submodule.sum_mem _ fun k hk ↦ Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, r, (Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2, rfl⟩)

/-- Membership form of the Intersection of Past and Future theorem (`eq:IPF`). -/
theorem mem_span_of_mem_past_inter_future {w : UnitAddCircle → Matrix d d ℂ}
    (hw_pos : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (w t).PosDef)
    (hw_int : ∀ i j, Integrable (fun t ↦ w t i j) (AddCircle.haarAddCircle (T := 1)))
    (hw_inv_int : ∀ i j, Integrable (fun t ↦ (w t)⁻¹ i j) (AddCircle.haarAddCircle (T := 1)))
    (n : ℤ) {g : Lp (EuclideanSpace ℂ d) 2 (AddCircle.haarAddCircle (T := 1))}
    (hg_past : g ∈ (Submodule.span ℂ {v | ∃ (k : ℤ) (r : d), k ≤ n ∧
        v = weightedFourierLp w hw_pos hw_int k r}).topologicalClosure)
    (hg_fut : g ∈ (Submodule.span ℂ {v | ∃ (k : ℤ) (r : d), 1 ≤ k ∧
        v = weightedFourierLp w hw_pos hw_int k r}).topologicalClosure) :
    g ∈ Submodule.span ℂ {v | ∃ (k : ℤ) (r : d), 1 ≤ k ∧ k ≤ n ∧
        v = weightedFourierLp w hw_pos hw_int k r} :=
  intersection_past_future_eq_span hw_pos hw_int hw_inv_int n ▸ ⟨hg_past, hg_fut⟩

end LogDetAndIPF

end Matrix
