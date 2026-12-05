/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PlanarBiotSavart
public import PaperLib.Geometry.Euclidean.DihedralSymmetry
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import TauCeti.Analysis.PDE.GreenFunction.Planar

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Planar and Disk Newtonian Potentials, Biot–Savart Kernels, and Explicit Disk Integrals

Canonical complex identification of `EuclideanSpace ℝ (Fin 2)`, planar/disk Newtonian kernels,
dihedral symmetry preservation for the disk Poisson operator, planar/disk Biot–Savart kernels
with gradient identities and boundary tangency, and explicit unit-disk potential integrals.
-/

public section
noncomputable section
namespace PlanarEuler

open Complex EuclideanGeometry Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient Real RealInnerProductSpace Topology

/-! ### 1. Canonical Complex Identification of `EuclideanSpace ℝ (Fin 2)` -/
section EquivComplex

/-- Canonical linear isometry equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`. -/
def euclideanFinTwoEquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩; invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := by apply Complex.ext <;> rfl
  map_add' x y := by apply Complex.ext <;> rfl
  map_smul' c x := by apply Complex.ext <;> simp [Complex.real_smul]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]; change x 0 * x 0 + x 1 * x 1 = x 0 ^ 2 + x 1 ^ 2; ring

/-- Definitional equality for `PlanarEuler.euclideanFinTwoEquivComplex`. -/
theorem euclideanFinTwoEquivComplex_def :
    (euclideanFinTwoEquivComplex : EuclideanSpace ℝ (Fin 2) → ℂ) = fun x ↦ ⟨x 0, x 1⟩ := by rfl

/-- Pointwise formula for `PlanarEuler.euclideanFinTwoEquivComplex`. -/
@[simp, grind =] theorem euclideanFinTwoEquivComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanFinTwoEquivComplex x = ⟨x 0, x 1⟩ := by rfl

/-- Inverse formula for `PlanarEuler.euclideanFinTwoEquivComplex`. -/
@[simp, grind =] theorem euclideanFinTwoEquivComplex_symm_apply (z : ℂ) :
    euclideanFinTwoEquivComplex.symm z = WithLp.toLp 2 ![z.re, z.im] := by rfl

/-- Norm preservation under `euclideanFinTwoEquivComplex`. -/
theorem norm_euclideanFinTwoEquivComplex (x : EuclideanSpace ℝ (Fin 2)) :
    ‖euclideanFinTwoEquivComplex x‖ = ‖x‖ := euclideanFinTwoEquivComplex.norm_map x

/-- Real inner-product preservation under `euclideanFinTwoEquivComplex`. -/
theorem inner_euclideanFinTwoEquivComplex (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪euclideanFinTwoEquivComplex x, euclideanFinTwoEquivComplex y⟫_ℝ = ⟪x, y⟫_ℝ :=
  euclideanFinTwoEquivComplex.inner_map_map x y

/-- Planar rotation `rot2Dₗᵢ s` corresponds to multiplication by `exp (s * I)`. -/
theorem euclideanFinTwoEquivComplex_rot2Dₗᵢ (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanFinTwoEquivComplex (rot2Dₗᵢ s x) =
      Complex.exp ((s : ℂ) * Complex.I) * euclideanFinTwoEquivComplex x := by
  apply Complex.ext <;> simp [rot2Dₗᵢ_apply_zero, rot2Dₗᵢ_apply_one,
    Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring

/-- Quarter-turn `rotQuarterFinTwoₗᵢ` corresponds to multiplication by `Complex.I`. -/
theorem euclideanFinTwoEquivComplex_rotQuarterFinTwoₗᵢ (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanFinTwoEquivComplex (EuclideanSpace.rotQuarterFinTwoₗᵢ x) =
      Complex.I * euclideanFinTwoEquivComplex x := by apply Complex.ext <;> simp

/-- Reflection `reflectAxis1` corresponds to complex conjugation. -/
theorem euclideanFinTwoEquivComplex_reflectAxis1 (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanFinTwoEquivComplex (reflectAxis1 x) =
      starRingEnd ℂ (euclideanFinTwoEquivComplex x) := by apply Complex.ext <;> simp

/-- `euclideanFinTwoEquivComplex` preserves planar Lebesgue measure. -/
theorem measurePreserving_euclideanFinTwoEquivComplex :
    MeasurePreserving euclideanFinTwoEquivComplex volume volume :=
  euclideanFinTwoEquivComplex.measurePreserving

/-- `euclideanFinTwoEquivComplex.symm` preserves planar Lebesgue measure. -/
theorem measurePreserving_euclideanFinTwoEquivComplex_symm :
    MeasurePreserving euclideanFinTwoEquivComplex.symm volume volume :=
  euclideanFinTwoEquivComplex.symm.measurePreserving

end EquivComplex

/-! ### 2. Planar and Disk Newtonian Kernels and Dihedral Symmetry Preservation -/
section NewtonianKernels

/-- Positive-logarithm planar Newtonian kernel `x ↦ (2 * π)⁻¹ * log ‖x‖`. -/
def planarNewtonianKernelPos (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (2 * Real.pi)⁻¹ * Real.log ‖x‖

/-- Definitional equality for `PlanarEuler.planarNewtonianKernelPos`. -/
theorem planarNewtonianKernelPos_def :
    planarNewtonianKernelPos = fun x ↦ (2 * Real.pi)⁻¹ * Real.log ‖x‖ := by rfl

/-- Pointwise evaluation of `PlanarEuler.planarNewtonianKernelPos`. -/
@[simp, grind =] theorem planarNewtonianKernelPos_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarNewtonianKernelPos x = (2 * Real.pi)⁻¹ * Real.log ‖x‖ := by rfl

/-- Relation between `planarNewtonianKernelPos` and `TauCeti.planarNewtonianKernel`. -/
theorem planarNewtonianKernelPos_eq_neg_tauCeti (x : EuclideanSpace ℝ (Fin 2)) :
    planarNewtonianKernelPos x =
      -TauCeti.planarNewtonianKernel (euclideanFinTwoEquivComplex x) := by
  rw [planarNewtonianKernelPos_apply, TauCeti.planarNewtonianKernel_def,
    norm_euclideanFinTwoEquivComplex]; ring

/-- Value of `planarNewtonianKernelPos` at the origin (`Real.log 0 = 0`). -/
theorem planarNewtonianKernelPos_zero : planarNewtonianKernelPos 0 = 0 := by simp

/-- Evenness of `planarNewtonianKernelPos`. -/
theorem planarNewtonianKernelPos_neg (x : EuclideanSpace ℝ (Fin 2)) :
    planarNewtonianKernelPos (-x) = planarNewtonianKernelPos x := by simp

/-- Radial invariance of `planarNewtonianKernelPos`. -/
theorem planarNewtonianKernelPos_eq_of_norm_eq {x y : EuclideanSpace ℝ (Fin 2)} (h : ‖x‖ = ‖y‖) :
    planarNewtonianKernelPos x = planarNewtonianKernelPos y := by simp [h]

/-- Isometry invariance of `planarNewtonianKernelPos`. -/
theorem planarNewtonianKernelPos_isometry
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarNewtonianKernelPos (Q x) = planarNewtonianKernelPos x := by simp [Q.norm_map]

/-- Exact gradient of `planarNewtonianKernelPos` away from the origin. -/
theorem hasGradientAt_planarNewtonianKernelPos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasGradientAt planarNewtonianKernelPos ((2 * Real.pi * ‖x‖ ^ 2)⁻¹ • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    (hasFDerivAt_id x).norm_sq.congr_fderiv (by ext v; simp [two_smul])
  have hsc := (hsq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).const_mul (4 * Real.pi)⁻¹
  rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ (4 * Real.pi)⁻¹ * Real.log (‖z‖ ^ 2)) =
      planarNewtonianKernelPos from funext fun z ↦ by
    rw [planarNewtonianKernelPos_apply, Real.log_pow]; push_cast; ring] at hsc
  refine hsc.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, toDual_apply_apply,
    real_inner_smul_left]; field_simp [Real.pi_ne_zero, norm_ne_zero_iff.mpr hx]; ring

/-- Gradient formula for `planarNewtonianKernelPos` away from the origin. -/
theorem gradient_planarNewtonianKernelPos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    gradient planarNewtonianKernelPos x = (2 * Real.pi * ‖x‖ ^ 2)⁻¹ • x :=
  (hasGradientAt_planarNewtonianKernelPos hx).gradient

/-- Parametrized disk Newtonian potential kernel `N_q(x, y)` on `EuclideanSpace ℝ (Fin 2)`. -/
def diskNewtonianKernel (q : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 * Real.pi)⁻¹ * Real.log (‖x - y‖ ^ 2) -
    (4 * Real.pi)⁻¹ * Real.log (1 - 2 * q * ⟪x, y⟫_ℝ + q ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2)

/-- Definitional equality for `PlanarEuler.diskNewtonianKernel`. -/
theorem diskNewtonianKernel_def (q : ℝ) :
    diskNewtonianKernel q = fun x y ↦ (4 * Real.pi)⁻¹ * Real.log (‖x - y‖ ^ 2) -
      (4 * Real.pi)⁻¹ * Real.log (1 - 2 * q * ⟪x, y⟫_ℝ + q ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2) := by rfl

/-- Pointwise evaluation of `PlanarEuler.diskNewtonianKernel`. -/
@[simp, grind =] theorem diskNewtonianKernel_apply (q : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    diskNewtonianKernel q x y = (4 * Real.pi)⁻¹ * Real.log (‖x - y‖ ^ 2) -
      (4 * Real.pi)⁻¹ * Real.log (1 - 2 * q * ⟪x, y⟫_ℝ + q ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2) := by rfl

/-- At `q = 0`, `diskNewtonianKernel 0 x y = planarNewtonianKernelPos (x - y)`. -/
theorem diskNewtonianKernel_zero (x y : EuclideanSpace ℝ (Fin 2)) :
    diskNewtonianKernel 0 x y = planarNewtonianKernelPos (x - y) := by
  rw [diskNewtonianKernel_apply, planarNewtonianKernelPos_apply, Real.log_pow]; norm_num; ring

/-- Symmetry of `diskNewtonianKernel` in its spatial arguments. -/
theorem diskNewtonianKernel_symm (q : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    diskNewtonianKernel q x y = diskNewtonianKernel q y x := by
  simp only [diskNewtonianKernel_apply, norm_sub_rev, real_inner_comm]; ring_nf

/-- Isometry invariance of `diskNewtonianKernel`. -/
theorem diskNewtonianKernel_linearIsometry
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    diskNewtonianKernel q (Q x) (Q y) = diskNewtonianKernel q x y := by
  rw [diskNewtonianKernel_apply, diskNewtonianKernel_apply, ← map_sub, Q.norm_map,
    Q.inner_map_map, Q.norm_map, Q.norm_map]

/-- Rotation invariance of `diskNewtonianKernel`. -/
theorem diskNewtonianKernel_rot2Dₗᵢ (s q : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    diskNewtonianKernel q (rot2Dₗᵢ s x) (rot2Dₗᵢ s y) = diskNewtonianKernel q x y :=
  diskNewtonianKernel_linearIsometry (rot2Dₗᵢ s) q x y

/-- Reflection invariance of `diskNewtonianKernel`. -/
theorem diskNewtonianKernel_reflectAxis1 (q : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    diskNewtonianKernel q (reflectAxis1 x) (reflectAxis1 y) = diskNewtonianKernel q x y :=
  diskNewtonianKernel_linearIsometry reflectAxis1 q x y

private lemma diskNewtonianKernel_denom_identity (q : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    1 - 2 * q * ⟪x, y⟫_ℝ + q ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 =
      q * ‖x - y‖ ^ 2 + (1 - q * ‖x‖ ^ 2) * (1 - q * ‖y‖ ^ 2) := by rw [norm_sub_sq_real]; ring

/-- Positivity of `1 - 2q⟪x, y⟫ + q²‖x‖²‖y‖²` for `0 ≤ q` when `q‖x‖² < 1` and `q‖y‖² < 1`. -/
theorem diskNewtonianKernel_denom_pos {q : ℝ} (hq : 0 ≤ q)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : q * ‖x‖ ^ 2 < 1) (hy : q * ‖y‖ ^ 2 < 1) :
    0 < 1 - 2 * q * ⟪x, y⟫_ℝ + q ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [diskNewtonianKernel_denom_identity]
  linarith [mul_nonneg hq (sq_nonneg ‖x - y‖), mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]

private lemma norm_sq_one_sub_sqrt_conj_mul {q : ℝ} (hq : 0 ≤ q)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖(1 : ℂ) - starRingEnd ℂ ((Real.sqrt q : ℂ) * euclideanFinTwoEquivComplex y) *
        ((Real.sqrt q : ℂ) * euclideanFinTwoEquivComplex x)‖ ^ 2 =
      1 - 2 * q * ⟪x, y⟫_ℝ + q ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  let S : EuclideanSpace ℝ (Fin 2) → ℂ := fun z ↦ (Real.sqrt q : ℂ) *
    euclideanFinTwoEquivComplex z
  have hpoinc := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (S x) (S y)
  have hn (z) : ‖S z‖ ^ 2 = q * ‖z‖ ^ 2 := by rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg q), mul_pow, Real.sq_sqrt hq,
    norm_euclideanFinTwoEquivComplex]
  rw [show S x - S y = S (x - y) by dsimp [S]; rw [map_sub, mul_sub], hn, hn, hn] at hpoinc
  rw [diskNewtonianKernel_denom_identity]; linarith

/-- Bridge between `diskNewtonianKernel` and `TauCeti.planarGreenKernel` for `q > 0`, `x ≠ y`. -/
theorem diskNewtonianKernel_eq_neg_planarGreenKernel {q : ℝ} (hq : 0 < q)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    diskNewtonianKernel q x y =
      -TauCeti.planarGreenKernel ((Real.sqrt q : ℂ) * euclideanFinTwoEquivComplex y)
        ((Real.sqrt q : ℂ) * euclideanFinTwoEquivComplex x) - (4 * Real.pi)⁻¹ * Real.log q := by
  have hns : ‖(Real.sqrt q : ℂ) * euclideanFinTwoEquivComplex x -
      (Real.sqrt q : ℂ) * euclideanFinTwoEquivComplex y‖ = Real.sqrt q * ‖x - y‖ := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg q),
      ← map_sub, norm_euclideanFinTwoEquivComplex]
  rw [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
    TauCeti.planarNewtonianKernel_def, diskNewtonianKernel_apply, hns,
    Real.log_mul (Real.sqrt_ne_zero'.mpr hq) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)),
    Real.log_sqrt hq.le, Real.log_pow, ← norm_sq_one_sub_sqrt_conj_mul hq.le x y, Real.log_pow]
  push_cast; ring

/-- At `q = 1`, `diskNewtonianKernel 1` agrees everywhere with `-TauCeti.planarGreenKernel`. -/
theorem diskNewtonianKernel_one_eq_neg_planarGreenKernel (x y : EuclideanSpace ℝ (Fin 2)) :
    diskNewtonianKernel 1 x y = -TauCeti.planarGreenKernel
      (euclideanFinTwoEquivComplex y) (euclideanFinTwoEquivComplex x) := by
  have hden := norm_sq_one_sub_sqrt_conj_mul zero_le_one x y
  simp only [Real.sqrt_one, Complex.ofReal_one, one_mul, one_pow, mul_one] at hden
  rw [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
    TauCeti.planarNewtonianKernel_def, diskNewtonianKernel_apply, mul_one, one_pow, one_mul,
    ← hden, Real.log_pow, Real.log_pow, ← map_sub, norm_euclideanFinTwoEquivComplex]
  push_cast; ring

/-- Global disk-Newtonian integral operator `f ↦ (x ↦ ∫ y, diskNewtonianKernel q x y * f y)`. -/
def diskPoissonOp (q : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ∫ y, diskNewtonianKernel q x y * f y

/-- Definitional equality for `PlanarEuler.diskPoissonOp`. -/
theorem diskPoissonOp_def (q : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    diskPoissonOp q f = fun x ↦ ∫ y, diskNewtonianKernel q x y * f y := by rfl

/-- Pointwise evaluation of `PlanarEuler.diskPoissonOp`. -/
@[simp, grind =] theorem diskPoissonOp_apply (q : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    diskPoissonOp q f x = ∫ y, diskNewtonianKernel q x y * f y := by rfl

/-- Restricted disk-Newtonian integral operator over a planar domain `S`. -/
def diskPoissonOpOn (q : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y in S, diskNewtonianKernel q x y * f y

/-- Definitional equality for `PlanarEuler.diskPoissonOpOn`. -/
theorem diskPoissonOpOn_def (q : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    diskPoissonOpOn q S f = fun x ↦ ∫ y in S, diskNewtonianKernel q x y * f y := by rfl

/-- Pointwise evaluation of `PlanarEuler.diskPoissonOpOn`. -/
@[simp, grind =] theorem diskPoissonOpOn_apply (q : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diskPoissonOpOn q S f x = ∫ y in S, diskNewtonianKernel q x y * f y := by rfl

/-- Equivariance of `diskPoissonOp` under any planar linear isometry equivalence. -/
theorem diskPoissonOp_linearIsometry_eq
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diskPoissonOp q f (Q x) = diskPoissonOp q (f ∘ Q) x := by
  rw [diskPoissonOp_apply, diskPoissonOp_apply, (Q.measurePreserving.integral_comp
    Q.toHomeomorph.measurableEmbedding (fun y ↦ diskNewtonianKernel q (Q x) y * f y)).symm]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [diskNewtonianKernel_linearIsometry, Function.comp_apply])

/-- Dihedral symmetry preservation for `diskPoissonOp`. -/
theorem isDihedralSymmetricFun_diskPoissonOp {m : ℕ} {q : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsDihedralSymmetricFun m f) :
    IsDihedralSymmetricFun m (diskPoissonOp q f) := by
  rw [isDihedralSymmetricFun_iff]
  exact ⟨fun x ↦ by rw [diskPoissonOp_linearIsometry_eq reflectAxis1,
      show f ∘ reflectAxis1 = f from funext hf.reflectAxis1_eq],
    fun x ↦ by rw [diskPoissonOp_linearIsometry_eq (rot2Dₗᵢ (2 * Real.pi / m)),
      show f ∘ rot2Dₗᵢ (2 * Real.pi / m) = f from funext hf.rot_eq]⟩

/-- Dihedral symmetry preservation for `diskPoissonOpOn` over a measurable dihedral domain. -/
theorem isDihedralSymmetricFun_diskPoissonOpOn {m : ℕ} {q : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hSm : NullMeasurableSet S volume)
    (hS : HasDihedralSymmetry m S) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsDihedralSymmetricFunOn m S f) :
    IsDihedralSymmetricFun m (diskPoissonOpOn q S f) := by
  have hlin (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (hpre : Q ⁻¹' S = S)
      (hinv : ∀ y ∈ S, f (Q y) = f y) (x : EuclideanSpace ℝ (Fin 2)) :
      diskPoissonOpOn q S f (Q x) = diskPoissonOpOn q S f x := by
    have hchg := (Q.measurePreserving.setIntegral_preimage_emb Q.toHomeomorph.measurableEmbedding
      (fun y ↦ diskNewtonianKernel q (Q x) y * f y) S).symm
    rw [hpre] at hchg; rw [diskPoissonOpOn_apply, diskPoissonOpOn_apply, hchg]
    exact setIntegral_congr_fun₀ hSm fun y hy ↦ by
      rw [diskNewtonianKernel_linearIsometry, hinv y hy]
  rw [isDihedralSymmetricFunOn_iff] at hf; rw [isDihedralSymmetricFun_iff]
  exact ⟨hlin reflectAxis1 hS.preimage_reflectAxis1 (fun y hy ↦ (hf y hy).1),
    hlin (rot2Dₗᵢ (2 * Real.pi / m)) hS.preimage_rot (fun y hy ↦ (hf y hy).2)⟩

end NewtonianKernels

/-! ### 3. Planar and Disk Biot–Savart Kernels and Gradient Identities -/
section BiotSavartKernels

/-- Planar (`R = ⊤`) and disk (`R = r`) Biot–Savart kernel `K_R(x, y)`. -/
def biotSavartKernel (R : WithTop ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithTop.recTopCoe ((2 * Real.pi * ‖x - y‖ ^ 2)⁻¹ • EuclideanSpace.rotQuarterFinTwoₗᵢ (x - y))
    (fun r ↦ (2 * Real.pi * ‖x - y‖ ^ 2)⁻¹ • EuclideanSpace.rotQuarterFinTwoₗᵢ (x - y) +
      (2 * Real.pi * (r ^ 4 - 2 * r ^ 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2))⁻¹ •
        EuclideanSpace.rotQuarterFinTwoₗᵢ (r ^ 2 • y - ‖y‖ ^ 2 • x)) R

/-- Definitional equality for `PlanarEuler.biotSavartKernel`. -/
theorem biotSavartKernel_def (R : WithTop ℝ) : biotSavartKernel R = fun x y ↦
    WithTop.recTopCoe ((2 * Real.pi * ‖x - y‖ ^ 2)⁻¹ • EuclideanSpace.rotQuarterFinTwoₗᵢ (x - y))
      (fun r ↦ (2 * Real.pi * ‖x - y‖ ^ 2)⁻¹ • EuclideanSpace.rotQuarterFinTwoₗᵢ (x - y) +
        (2 * Real.pi * (r ^ 4 - 2 * r ^ 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2))⁻¹ •
          EuclideanSpace.rotQuarterFinTwoₗᵢ (r ^ 2 • y - ‖y‖ ^ 2 • x)) R := by rfl

/-- Evaluation of `biotSavartKernel` at `R = ⊤` (whole-plane kernel). -/
@[simp, grind =] theorem biotSavartKernel_top (x y : EuclideanSpace ℝ (Fin 2)) :
    biotSavartKernel ⊤ x y =
      (2 * Real.pi * ‖x - y‖ ^ 2)⁻¹ • EuclideanSpace.rotQuarterFinTwoₗᵢ (x - y) := by rfl

/-- Evaluation of `biotSavartKernel` at a finite radius `R = (r : WithTop ℝ)`. -/
@[simp, grind =] theorem biotSavartKernel_coe (r : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    biotSavartKernel (r : WithTop ℝ) x y =
      (2 * Real.pi * ‖x - y‖ ^ 2)⁻¹ • EuclideanSpace.rotQuarterFinTwoₗᵢ (x - y) +
        (2 * Real.pi * (r ^ 4 - 2 * r ^ 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2))⁻¹ •
          EuclideanSpace.rotQuarterFinTwoₗᵢ (r ^ 2 • y - ‖y‖ ^ 2 • x) := by rfl

/-- Quarter-turn rotation of `K_⊤(x, y)`. -/
theorem biotSavartKernel_top_rot (x y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y) =
      -((2 * Real.pi * ‖x - y‖ ^ 2)⁻¹ • (x - y)) := by
  rw [biotSavartKernel_top, map_smul, EuclideanSpace.rotQuarterFinTwoₗᵢ_rotQuarterFinTwoₗᵢ,
    smul_neg]

/-- Quarter-turn rotation of `K_r(x, y)`. -/
theorem biotSavartKernel_coe_rot (r : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel (r : WithTop ℝ) x y) =
      -((2 * Real.pi * ‖x - y‖ ^ 2)⁻¹ • (x - y) +
        (2 * Real.pi * (r ^ 4 - 2 * r ^ 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2))⁻¹ •
          (r ^ 2 • y - ‖y‖ ^ 2 • x)) := by
  rw [biotSavartKernel_coe, map_add, map_smul, map_smul,
    EuclideanSpace.rotQuarterFinTwoₗᵢ_rotQuarterFinTwoₗᵢ,
    EuclideanSpace.rotQuarterFinTwoₗᵢ_rotQuarterFinTwoₗᵢ, smul_neg, smul_neg, ← neg_add]

/-- Boundary tangency of `biotSavartKernel (r : WithTop ℝ)` when `r ≠ 0`, `‖x‖ = r`, `x ≠ y`. -/
theorem inner_biotSavartKernel_self_eq_zero_of_norm_eq {r : ℝ} (hr : r ≠ 0)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = r) (hxy : x ≠ y) :
    ⟪biotSavartKernel (r : WithTop ℝ) x y, x⟫_ℝ = 0 := by
  rw [biotSavartKernel_coe, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    show r ^ 4 - 2 * r ^ 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2 = r ^ 2 * ‖x - y‖ ^ 2 by
      rw [norm_sub_sq_real, hx]; ring,
    show ⟪EuclideanSpace.rotQuarterFinTwoₗᵢ (x - y), x⟫_ℝ = -⟪EuclideanSpace.rotQuarterFinTwoₗᵢ
      y, x⟫_ℝ by rw [map_sub, inner_sub_left, EuclideanSpace.inner_rotQuarterFinTwoₗᵢ_self,
        zero_sub],
    show ⟪EuclideanSpace.rotQuarterFinTwoₗᵢ (r ^ 2 • y - ‖y‖ ^ 2 • x), x⟫_ℝ =
        r ^ 2 * ⟪EuclideanSpace.rotQuarterFinTwoₗᵢ y, x⟫_ℝ by
      rw [map_sub, map_smul, map_smul, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, EuclideanSpace.inner_rotQuarterFinTwoₗᵢ_self, mul_zero, sub_zero]]
  field_simp [Real.pi_ne_zero, hr, norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)]; ring

/-- Rotation equivariance of `biotSavartKernel`. -/
theorem biotSavartKernel_rot2Dₗᵢ (s : ℝ) (R : WithTop ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    biotSavartKernel R (rot2Dₗᵢ s x) (rot2Dₗᵢ s y) = rot2Dₗᵢ s (biotSavartKernel R x y) := by
  have hcomm : ∀ v, EuclideanSpace.rotQuarterFinTwoₗᵢ (rot2Dₗᵢ s v) =
      rot2Dₗᵢ s (EuclideanSpace.rotQuarterFinTwoₗᵢ v) := fun v ↦ by
    ext i; fin_cases i <;> simp [rot2Dₗᵢ_apply_zero, rot2Dₗᵢ_apply_one] <;> ring
  induction R with | top => simp [hcomm, ← map_sub] | coe r =>
    rw [biotSavartKernel_coe, biotSavartKernel_coe, ← (rot2Dₗᵢ s).map_sub, norm_rot2Dₗᵢ,
      inner_rot2Dₗᵢ, norm_rot2Dₗᵢ, norm_rot2Dₗᵢ, (rot2Dₗᵢ s).map_add, (rot2Dₗᵢ s).map_smul,
      (rot2Dₗᵢ s).map_smul, ← hcomm, ← hcomm]
    simp only [(rot2Dₗᵢ s).map_sub, (rot2Dₗᵢ s).map_smul]

/-- Reflection pseudo-equivariance of `biotSavartKernel` across the horizontal axis. -/
theorem biotSavartKernel_reflectAxis1 (R : WithTop ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    biotSavartKernel R (reflectAxis1 x) (reflectAxis1 y) =
      -reflectAxis1 (biotSavartKernel R x y) := by
  have hcomm : ∀ v, EuclideanSpace.rotQuarterFinTwoₗᵢ (reflectAxis1 v) =
      -reflectAxis1 (EuclideanSpace.rotQuarterFinTwoₗᵢ v) := fun v ↦ by
    ext i; fin_cases i <;> simp
  induction R with | top => simp [hcomm, ← map_sub] | coe r =>
    rw [biotSavartKernel_coe, biotSavartKernel_coe, ← reflectAxis1.map_sub, reflectAxis1.norm_map,
      reflectAxis1.inner_map_map, reflectAxis1.norm_map, reflectAxis1.norm_map,
      reflectAxis1.map_add, neg_add, reflectAxis1.map_smul, reflectAxis1.map_smul, ← smul_neg,
      ← smul_neg, ← hcomm, ← hcomm]; simp only [reflectAxis1.map_sub, reflectAxis1.map_smul]

/-- Exact gradient identity for `diskNewtonianKernel 0`: `∇_z N_0(z, y)|_x = -J(K_⊤(x, y))`. -/
theorem hasGradientAt_diskNewtonianKernel_zero {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    HasGradientAt (fun z ↦ diskNewtonianKernel 0 z y)
      (-(EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y))) x := by
  rw [show (fun z ↦ diskNewtonianKernel 0 z y) = fun z ↦ planarNewtonianKernelPos (z - y) from
    funext fun z ↦ diskNewtonianKernel_zero z y, biotSavartKernel_top_rot, neg_neg,
    hasGradientAt_iff_hasFDerivAt]
  have h1 := (hasGradientAt_planarNewtonianKernelPos (sub_ne_zero.mpr hxy)).hasFDerivAt
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := (hasFDerivAt_id x).sub_const y
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h1.comp x hsub

/-- Gradient formula for `diskNewtonianKernel 0` away from `x = y`. -/
theorem gradient_diskNewtonianKernel_zero {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    gradient (fun z ↦ diskNewtonianKernel 0 z y) x =
      -(EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y)) :=
  (hasGradientAt_diskNewtonianKernel_zero hxy).gradient

private lemma rpow_neg_half_sq {q : ℝ} (hq : 0 < q) : (q ^ (-(1 / 2 : ℝ))) ^ 2 = q⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num; exact Real.rpow_neg_one q

/-- Exact gradient identity for `diskNewtonianKernel q` (`0 < q`):
`∇_z N_q(z, y)|_{z=x} = -J(K_{q^{-1/2}}(x, y))` when `x ≠ y` and denominator is positive. -/
theorem hasGradientAt_diskNewtonianKernel_pos {q : ℝ} (hq : 0 < q)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hden : 0 < 1 - 2 * q * ⟪x, y⟫_ℝ + q ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2) :
    HasGradientAt (fun z ↦ diskNewtonianKernel q z y) (-(EuclideanSpace.rotQuarterFinTwoₗᵢ
      (biotSavartKernel (WithTop.some (q ^ (-(1 / 2 : ℝ)))) x y))) x := by
  set D := 1 - 2 * q * ⟪x, y⟫_ℝ + q ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2; set r := q ^ (-(1 / 2 : ℝ))
  have hr2 : r ^ 2 = q⁻¹ := rpow_neg_half_sq hq
  have h1 : HasFDerivAt (fun z ↦ (4 * Real.pi)⁻¹ * Real.log (‖z - y‖ ^ 2))
      (toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 * Real.pi * ‖x - y‖ ^ 2)⁻¹ • (x - y))) x := by
    simpa only [biotSavartKernel_top_rot, neg_neg] using ((hasGradientAt_diskNewtonianKernel_zero
      hxy).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        dsimp only; rw [diskNewtonianKernel_zero, planarNewtonianKernelPos_apply, Real.log_pow]
        push_cast; ring))
  have hden_fderiv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
        1 - 2 * q * ⟪z, y⟫_ℝ + q ^ 2 * ‖z‖ ^ 2 * ‖y‖ ^ 2)
      (toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 * q ^ 2 * ‖y‖ ^ 2) • x - (2 * q) • y)) x := by
    have hi := ((innerSL ℝ y).hasFDerivAt (x := x)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ real_inner_comm y z)
    have hs : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x :=
      (hasFDerivAt_id x).norm_sq.congr_fderiv (by ext v; simp [two_smul])
    refine (((hasFDerivAt_const (1 : ℝ) x).sub (hi.const_mul (2 * q))).add
      ((hs.const_mul (q ^ 2)).mul_const (‖y‖ ^ 2))).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.sub ((hden_fderiv.log hden.ne').const_mul (4 * Real.pi)⁻¹)).congr_fderiv ?_
  rw [show (WithTop.some r : WithTop ℝ) = (r : WithTop ℝ) from rfl,
    biotSavartKernel_coe_rot, neg_neg, ← map_smul, ← map_smul, ← map_sub]; congr 1
  rw [show r ^ 4 - 2 * r ^ 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2 = q⁻¹ ^ 2 * D by
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]; dsimp [D]; field_simp [hq.ne'],
    show (2 * Real.pi * (q⁻¹ ^ 2 * D))⁻¹ • (r ^ 2 • y - ‖y‖ ^ 2 • x) =
        -((4 * Real.pi)⁻¹ * D⁻¹) • ((2 * q ^ 2 * ‖y‖ ^ 2) • x - (2 * q) • y) by
      rw [hr2]; ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [Real.pi_ne_zero, hq.ne', hden.ne']; ring]
  simp only [D, smul_smul]; module

/-- Gradient formula for `diskNewtonianKernel q` (`0 < q`) away from `x = y`. -/
theorem gradient_diskNewtonianKernel_pos {q : ℝ} (hq : 0 < q)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hden : 0 < 1 - 2 * q * ⟪x, y⟫_ℝ + q ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2) :
    gradient (fun z ↦ diskNewtonianKernel q z y) x = -(EuclideanSpace.rotQuarterFinTwoₗᵢ
      (biotSavartKernel (WithTop.some (q ^ (-(1 / 2 : ℝ)))) x y)) :=
  (hasGradientAt_diskNewtonianKernel_pos hq hxy hden).gradient

/-- Specialization of `hasGradientAt_diskNewtonianKernel_pos` to interior points of `ball 0 r`. -/
theorem hasGradientAt_diskNewtonianKernel_pos_of_mem_ball {q : ℝ} (hq : 0 < q)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (q ^ (-(1 / 2 : ℝ))))
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (q ^ (-(1 / 2 : ℝ)))) (hxy : x ≠ y) :
    HasGradientAt (fun z ↦ diskNewtonianKernel q z y) (-(EuclideanSpace.rotQuarterFinTwoₗᵢ
      (biotSavartKernel (WithTop.some (q ^ (-(1 / 2 : ℝ)))) x y))) x := by
  have hlt z (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (q ^ (-(1 / 2 : ℝ)))) :
      q * ‖z‖ ^ 2 < 1 := by
    have hsq : ‖z‖ ^ 2 < (q ^ (-(1 / 2 : ℝ))) ^ 2 := sq_lt_sq'
      (by linarith [norm_nonneg z, Real.rpow_pos_of_pos hq (-(1 / 2 : ℝ))])
      (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    rw [rpow_neg_half_sq hq] at hsq
    simpa [mul_inv_cancel₀ hq.ne'] using mul_lt_mul_of_pos_left hsq hq
  exact hasGradientAt_diskNewtonianKernel_pos hq hxy
    (diskNewtonianKernel_denom_pos hq.le (hlt x hx) (hlt y hy))

/-- Concrete witness refuting the unrotated equality `∇_1 N_q = K_{q^{-1/2}}` inside the disk. -/
theorem exists_gradient_diskNewtonianKernel_ne_biotSavartKernel :
    ∃ (q : ℝ) (x y : EuclideanSpace ℝ (Fin 2)),
      0 < q ∧ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (q ^ (-(1 / 2 : ℝ))) ∧
      y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (q ^ (-(1 / 2 : ℝ))) ∧ x ≠ y ∧
      gradient (fun z ↦ diskNewtonianKernel q z y) x ≠
        biotSavartKernel (WithTop.some (q ^ (-(1 / 2 : ℝ)))) x y := by
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simp [x, Metric.mem_ball, dist_zero_right]; norm_num
  have hy : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) ^ (-(1 / 2 : ℝ))) := by simp
  have hxy : x ≠ 0 := fun h ↦ by simpa [x] using congrArg (fun v ↦ v 0) h
  refine ⟨1, x, 0, one_pos, hx, hy, hxy, fun heq ↦ ?_⟩
  rw [(hasGradientAt_diskNewtonianKernel_pos_of_mem_ball one_pos hx hy hxy).gradient,
    show (WithTop.some ((1 : ℝ) ^ (-(1 / 2 : ℝ))) : WithTop ℝ) = ((1 : ℝ) : WithTop ℝ) by
      rw [Real.one_rpow], biotSavartKernel_coe_rot, biotSavartKernel_coe] at heq
  simpa [x] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq

end BiotSavartKernels

/-! ### 4. Explicit Unit-Disk Newtonian and Biot–Savart Potentials -/
section UnitDiskPotentials

private lemma preimage_ball_equiv (R : ℝ) :
    euclideanFinTwoEquivComplex ⁻¹' Metric.ball (0 : ℂ) R =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
  ext y; rw [Set.mem_preimage, Metric.mem_ball, Metric.mem_ball, dist_zero_right,
    dist_zero_right, norm_euclideanFinTwoEquivComplex]

private lemma polarCoord_indicator_ball {α : Type*} [Zero α] {R : ℝ} (g : ℂ → α)
    {p : ℝ × ℝ} (hp : p ∈ Complex.polarCoord.target) :
    (Metric.ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p) =
      (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun q ↦ g (Complex.polarCoord.symm q)) p := by
  have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
  by_cases h : p.1 < R
  · have hm : p ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, h⟩, hp.2⟩
    rw [Set.indicator_of_mem (by rw [Metric.mem_ball, dist_zero_right, hn]; exact h),
      Set.indicator_of_mem hm]
  · have hn' : p ∉ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h' ↦ h h'.1.2
    rw [Set.indicator_of_notMem (by rw [Metric.mem_ball, dist_zero_right, hn]; exact h),
      Set.indicator_of_notMem hn']

private lemma lintegral_ball_zero_polar {R : ℝ} (g : ℂ → ℝ≥0∞) :
    ∫⁻ w in Metric.ball (0 : ℂ) R, g w =
      ∫⁻ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * g (Complex.polarCoord.symm p) := by
  let S := Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hSm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hS : S ⊆ Complex.polarCoord.target := Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl
  change _ = ∫⁻ p in S, ENNReal.ofReal p.1 * g (Complex.polarCoord.symm p)
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.lintegral_comp_polarCoord_symm ((Metric.ball (0 : ℂ) R).indicator g),
    ← Set.inter_eq_left.mpr hS, ← Measure.restrict_restrict hSm, ← lintegral_indicator hSm]
  refine setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p hp ↦ ?_
  rw [smul_eq_mul, polarCoord_indicator_ball g hp]; by_cases hmem : p ∈ S <;> simp [S, hmem]

private lemma integrableOn_inv_norm_sub_ball_zero (x : ℂ) (R : ℝ) :
    IntegrableOn (fun w : ℂ ↦ ‖x - w‖⁻¹) (Metric.ball (0 : ℂ) R) volume := by
  let M := ‖x‖ + R
  have hfin : HasFiniteIntegral (fun w : ℂ ↦ ‖w‖⁻¹)
      (volume.restrict (Metric.ball (0 : ℂ) M)) := by
    rw [HasFiniteIntegral, lintegral_ball_zero_polar, setLIntegral_congr_fun
      (measurableSet_Ioo.prod measurableSet_Ioo) (g := fun _ ↦ (1 : ℝ≥0∞)) fun p hp ↦ by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1.1, Real.eNorm_eq_ofReal
          (inv_nonneg.mpr hp.1.1.le), ← ENNReal.ofReal_mul hp.1.1.le, mul_inv_cancel₀ hp.1.1.ne',
          ENNReal.ofReal_one], setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo, one_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hballx := ((Measure.measurePreserving_sub_left (volume : Measure ℂ) x)
    |>.integrableOn_comp_preimage (measurableEmbedding_subLeft x) (f := fun w : ℂ ↦ ‖w‖⁻¹)
    (s := Metric.ball (0 : ℂ) M)).mpr ⟨continuous_norm.measurable.inv.aestronglyMeasurable, hfin⟩
  rw [show (fun w : ℂ ↦ x - w) ⁻¹' Metric.ball (0 : ℂ) M = Metric.ball x M by
    ext w; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]] at hballx
  exact hballx.mono_set fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw; rw [Metric.mem_ball, dist_eq_norm]
    linarith [norm_sub_le w x]

private lemma integrableOn_log_norm_sub_ball_zero (x : ℂ) (R : ℝ) :
    IntegrableOn (fun w : ℂ ↦ Real.log ‖x - w‖) (Metric.ball (0 : ℂ) R) volume := by
  have hdom : IntegrableOn (fun w : ℂ ↦ max (Real.log (‖x‖ + R)) 0 + ‖x - w‖⁻¹)
      (Metric.ball (0 : ℂ) R) volume :=
    (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)).add
      (integrableOn_inv_norm_sub_ball_zero x R)
  refine hdom.mono' ((continuous_norm.comp
    (continuous_const.sub continuous_id)).measurable.log.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
  rw [Real.norm_eq_abs]; rw [Metric.mem_ball, dist_zero_right] at hw
  by_cases hz : ‖x - w‖ = 0
  · simp only [hz, Real.log_zero, abs_zero, inv_zero, add_zero]; exact le_max_right _ _
  · have hpos : 0 < ‖x - w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    refine abs_le.mpr ⟨?_, ?_⟩
    · have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at this; linarith [le_max_right (Real.log (‖x‖ + R)) 0]
    · linarith [Real.log_le_log hpos ((norm_sub_le x w).trans (add_le_add_right hw.le ‖x‖)),
        le_max_left (Real.log (‖x‖ + R)) 0, inv_nonneg.mpr hpos.le]

/-- Integrability of `y ↦ planarNewtonianKernelPos (x - y)` over `ball 0 R`. -/
theorem integrableOn_planarNewtonianKernelPos_sub_ball (x : EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (_hR : 0 < R) :
    IntegrableOn (fun y ↦ planarNewtonianKernelPos (x - y))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume := by
  have hchg := (measurePreserving_euclideanFinTwoEquivComplex.integrableOn_comp_preimage
    euclideanFinTwoEquivComplex.toHomeomorph.measurableEmbedding (s := Metric.ball (0 : ℂ) R)).mpr
    ((integrableOn_log_norm_sub_ball_zero (euclideanFinTwoEquivComplex x) R).const_mul
      (2 * Real.pi)⁻¹)
  rw [preimage_ball_equiv R] at hchg; exact hchg.congr_fun (fun y _ ↦ by rw [Function.comp_apply,
    planarNewtonianKernelPos_apply, ← map_sub, norm_euclideanFinTwoEquivComplex])
    Metric.isOpen_ball.measurableSet

/-- Integrability of `y ↦ biotSavartKernel ⊤ x y` over `ball 0 R`. -/
theorem integrableOn_biotSavartKernel_top_ball (x : EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (_hR : 0 < R) :
    IntegrableOn (fun y ↦ biotSavartKernel ⊤ x y)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume := by
  have hchg := (measurePreserving_euclideanFinTwoEquivComplex.integrableOn_comp_preimage
    euclideanFinTwoEquivComplex.toHomeomorph.measurableEmbedding (s := Metric.ball (0 : ℂ) R)).mpr
    ((integrableOn_inv_norm_sub_ball_zero (euclideanFinTwoEquivComplex x) R).const_mul
      (2 * Real.pi)⁻¹)
  rw [preimage_ball_equiv R] at hchg
  refine hchg.mono' (by simp_rw [biotSavartKernel_top]; fun_prop :
      Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ biotSavartKernel ⊤ x y)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ le_of_eq ?_)
  rw [Function.comp_apply, biotSavartKernel_top, norm_smul, Real.norm_of_nonneg (by positivity),
    LinearIsometryEquiv.norm_map, ← map_sub, norm_euclideanFinTwoEquivComplex]
  by_cases hy : ‖x - y‖ = 0 <;> [simp [hy]; field_simp [Real.pi_ne_zero, hy]]

private lemma integral_ball_zero_one_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℂ → E} (hfm : Measurable f) (hf : IntegrableOn f (Metric.ball (0 : ℂ) 1) volume) :
    ∫ w in Metric.ball (0 : ℂ) 1, f w =
      ∫ r in (0 : ℝ)..1, r • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 r θ) := by
  let S := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hSm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hS : S ⊆ Complex.polarCoord.target := Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl
  have hpc : Continuous Complex.polarCoord.symm := by
    rw [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) = fun p ↦ (p.1 : ℂ) * Complex.exp
      ((p.2 : ℂ) * Complex.I) from funext fun p ↦ by
        simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]]; fun_prop
  have hprod : Integrable (fun p : ℝ × ℝ ↦ p.1 • f (Complex.polarCoord.symm p))
      ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine ⟨(continuous_fst.measurable.smul (hfm.comp hpc.measurable)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, setLIntegral_congr_fun hSm (fun p hp ↦ by
      rw [eNorm_smul, Real.eNorm_eq_ofReal hp.1.1.le]),
      ← lintegral_ball_zero_polar (R := 1) (fun w ↦ ‖f w‖ₑ)]; exact hf.2
  rw [show ∫ w in Metric.ball (0 : ℂ) 1, f w = ∫ p in S, p.1 • f (Complex.polarCoord.symm p) by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet,
        ← Complex.integral_comp_polarCoord_symm, ← Set.inter_eq_left.mpr hS,
        ← Measure.restrict_restrict hSm, ← integral_indicator hSm]
      refine setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p hp ↦ ?_
      rw [polarCoord_indicator_ball f hp]; by_cases hmem : p ∈ S <;> simp [S, hmem],
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hprod,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp_rw [show ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) = circleMap 0 r θ from fun θ ↦ by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]]
  rw [integral_smul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hshift := (show Function.Periodic (fun θ : ℝ ↦ f (circleMap 0 r θ)) (2 * Real.pi) from
    fun θ ↦ by dsimp only; rw [periodic_circleMap 0 r θ]).intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift; rw [hshift]

private lemma ae_ne_real (a : ℝ) : ∀ᵐ r : ℝ ∂volume, r ≠ a := ae_iff.mpr (by simp)

private lemma intervalIntegral_ite_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 ≤ a) {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) :
    ∫ r in (0 : ℝ)..1, (if r < a then f r else g r) =
      if a ≤ 1 then (∫ r in (0 : ℝ)..a, f r) + ∫ r in a..1, g r else ∫ r in (0 : ℝ)..1, f r := by
  by_cases ha1 : a ≤ 1
  · simp only [ha1, ↓reduceIte]
    have h1 : ∀ᵐ r : ℝ ∂volume, r ∈ Set.uIoc 0 a → (if r < a then f r else g r) = f r := by
      filter_upwards [ae_ne_real a] with r hr hm; rw [Set.uIoc_of_le ha] at hm
      exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hm.2 hr) h
    have h2 : ∀ᵐ r : ℝ ∂volume, r ∈ Set.uIoc a 1 → (if r < a then f r else g r) = g r :=
      ae_of_all _ fun r hm ↦ by
        rw [Set.uIoc_of_le ha1] at hm; exact ite_eq_right_iff.mpr fun h ↦ absurd hm.1.le h.not_ge
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hf.intervalIntegrable 0 a).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (h1.mono fun _ h hm ↦ (h hm).symm)))
      ((hg.intervalIntegrable a 1).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (h2.mono fun _ h hm ↦ (h hm).symm))),
      intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_congr_ae h2]
  · simp only [ha1, ↓reduceIte]
    exact intervalIntegral.integral_congr_ae (ae_of_all _ fun r hm ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hm
      exact ite_eq_left_iff.mpr fun h ↦ absurd (hm.2.trans_lt (lt_of_not_ge ha1)) h)

private lemma intervalIntegral_r_mul_log_r (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ r in a..b, r * Real.log r =
      (b ^ 2 / 2 * Real.log b - b ^ 2 / 4) - (a ^ 2 / 2 * Real.log a - a ^ 2 / 4) := by
  let F : ℝ → ℝ := fun r ↦ (r / 2) * (r * Real.log r) - r ^ 2 / 4
  have hF : ∀ r : ℝ, F r = r ^ 2 / 2 * Real.log r - r ^ 2 / 4 := fun r ↦ by dsimp [F]; ring
  have hd : ∀ r ∈ Set.Ioo a b, HasDerivAt F (r * Real.log r) r := fun r hr ↦ by
    have hp : 0 < r := lt_of_le_of_lt ha hr.1
    refine ((((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)).mul
      (Real.hasDerivAt_log hp.ne') |>.sub ((hasDerivAt_pow 2 r).div_const 4)).congr_deriv
      (by field_simp [hp.ne']; ring) |>.congr_of_eventuallyEq (Eventually.of_forall hF)
  have hFc : Continuous F := ((continuous_id.div_const 2).mul Real.continuous_mul_log).sub
    ((continuous_pow 2).div_const 4)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFc.continuousOn hd
    (Real.continuous_mul_log.intervalIntegrable a b), hF b, hF a]

private lemma integral_ball_zero_one_log_norm_sub_complex (x₀ : ℂ) :
    ∫ w in Metric.ball (0 : ℂ) 1, (2 * Real.pi)⁻¹ * Real.log ‖x₀ - w‖ =
      if ‖x₀‖ ≤ 1 then (4 : ℝ)⁻¹ * (‖x₀‖ ^ 2 - 1) else (2 : ℝ)⁻¹ * Real.log ‖x₀‖ := by
  rw [integral_const_mul, integral_ball_zero_one_polar (f := fun w : ℂ ↦ Real.log ‖x₀ - w‖)
    ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable.log)
    (integrableOn_log_norm_sub_ball_zero x₀ 1)]
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hrad : ∫ r in (0 : ℝ)..1,
        r • ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖x₀ - circleMap 0 r θ‖ =
      (2 * Real.pi) *
        ∫ r in (0 : ℝ)..1, if r < ‖x₀‖ then r * Real.log ‖x₀‖ else r * Real.log r := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_ne_real 0] with r hr0 hr; rw [Set.uIoc_of_le zero_le_one] at hr
      have havg :=
        circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a := x₀) (c := 0) hr0
      rw [Real.circleAverage_def, smul_eq_mul, zero_sub, norm_neg] at havg
      simp_rw [norm_sub_rev x₀]
      rw [smul_eq_mul, show ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 r θ - x₀‖ =
          (2 * Real.pi) * (Real.log r + Real.posLog (r⁻¹ * ‖x₀‖)) by
        rw [← havg, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]]
      have habs : |r⁻¹ * ‖x₀‖| = r⁻¹ * ‖x₀‖ :=
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hr.1.le) (norm_nonneg _))
      by_cases hlt : r < ‖x₀‖
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Real.posLog_eq_log (by
          rw [habs, inv_mul_eq_div, one_le_div hr.1]; exact hlt.le), Real.log_mul
          (inv_ne_zero hr.1.ne') (hr.1.trans hlt).ne', Real.log_inv]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, (Real.posLog_eq_zero_iff _).mpr (by
          rw [habs, inv_mul_eq_div, div_le_one hr.1]; exact not_lt.mp hlt)]; ring)
  rw [hrad, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul, intervalIntegral_ite_lt
    (f := fun r : ℝ ↦ r * Real.log ‖x₀‖) (g := fun r : ℝ ↦ r * Real.log r) (norm_nonneg x₀)
    (continuous_id.mul continuous_const) Real.continuous_mul_log]
  split_ifs with hx
  · rw [intervalIntegral.integral_mul_const, integral_id,
      intervalIntegral_r_mul_log_r ‖x₀‖ 1 (norm_nonneg x₀) hx, Real.log_one]; ring
  · rw [intervalIntegral.integral_mul_const, integral_id]; norm_num

/-- Unified piecewise evaluation of `∫ y in ball 0 1, planarNewtonianKernelPos (x - y)`. -/
theorem integral_ball_zero_one_planarNewtonianKernelPos (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, planarNewtonianKernelPos (x - y) =
      if ‖x‖ ≤ 1 then (4 : ℝ)⁻¹ * (‖x‖ ^ 2 - 1) else (2 : ℝ)⁻¹ * Real.log ‖x‖ := by
  have hchg := (measurePreserving_euclideanFinTwoEquivComplex.setIntegral_preimage_emb
    euclideanFinTwoEquivComplex.toHomeomorph.measurableEmbedding (fun w : ℂ ↦
      (2 * Real.pi)⁻¹ * Real.log ‖euclideanFinTwoEquivComplex x - w‖) (Metric.ball 0 1)).symm
  rw [preimage_ball_equiv 1] at hchg
  rw [show ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, planarNewtonianKernelPos (x - y) =
      ∫ w in Metric.ball (0 : ℂ) 1, (2 * Real.pi)⁻¹ * Real.log
        ‖euclideanFinTwoEquivComplex x - w‖ by
    rw [hchg]; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ ↦ by
      rw [planarNewtonianKernelPos_apply, ← map_sub, norm_euclideanFinTwoEquivComplex],
    integral_ball_zero_one_log_norm_sub_complex, norm_euclideanFinTwoEquivComplex]

/-- Explicit evaluation of `∫ y in ball 0 1, planarNewtonianKernelPos (x - y)` for `‖x‖ ≤ 1`. -/
theorem integral_ball_zero_one_planarNewtonianKernelPos_of_norm_le_one
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, planarNewtonianKernelPos (x - y) =
      (4 : ℝ)⁻¹ * (‖x‖ ^ 2 - 1) := by
  rw [integral_ball_zero_one_planarNewtonianKernelPos]; simp only [hx, ↓reduceIte]

/-- Explicit evaluation of `∫ y in ball 0 1, planarNewtonianKernelPos (x - y)` for `1 ≤ ‖x‖`. -/
theorem integral_ball_zero_one_planarNewtonianKernelPos_of_one_le_norm
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 ≤ ‖x‖) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, planarNewtonianKernelPos (x - y) =
      (2 : ℝ)⁻¹ * Real.log ‖x‖ := by
  rw [integral_ball_zero_one_planarNewtonianKernelPos]; split_ifs with hle <;>
    [simp [le_antisymm hle hx]; rfl]

private lemma inv_conj_complex {z : ℂ} (hz : z ≠ 0) :
    (starRingEnd ℂ z)⁻¹ = ((‖z‖ ^ 2 : ℝ)⁻¹ : ℂ) * z := by
  refine (eq_inv_of_mul_eq_one_right ?_).symm
  have h := Complex.mul_conj z; rw [Complex.normSq_eq_norm_sq] at h
  have hnz : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  rw [mul_left_comm, mul_comm (starRingEnd ℂ z) z, h, inv_mul_cancel₀ hnz]

private lemma integral_ball_zero_one_inv_star_sub_complex (x₀ : ℂ) :
    ∫ w in Metric.ball (0 : ℂ) 1, (starRingEnd ℂ (x₀ - w))⁻¹ =
      if ‖x₀‖ ≤ 1 then (Real.pi : ℂ) * x₀ else ((Real.pi / ‖x₀‖ ^ 2 : ℝ) : ℂ) * x₀ := by
  by_cases hx0 : x₀ = 0
  · subst hx0
    have hneg := ((Measure.measurePreserving_neg (volume : Measure ℂ)).setIntegral_preimage_emb
      measurableEmbedding_neg (fun w : ℂ ↦ (starRingEnd ℂ (0 - w))⁻¹) (Metric.ball 0 1)).symm
    rw [show Neg.neg ⁻¹' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 by ext w; simp] at hneg
    have heq : ∫ w in Metric.ball (0 : ℂ) 1, (starRingEnd ℂ (0 - w))⁻¹ =
        -∫ w in Metric.ball (0 : ℂ) 1, (starRingEnd ℂ (0 - w))⁻¹ := by
      rw [← integral_neg]; exact hneg.trans
        (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w _ ↦ by simp)
    rw [eq_neg_iff_add_eq_zero, ← two_mul] at heq
    simpa using (mul_eq_zero.mp heq).resolve_left two_ne_zero
  · have hm : Measurable (fun w : ℂ ↦ (starRingEnd ℂ (x₀ - w))⁻¹) :=
      (Complex.continuous_conj.comp (continuous_const.sub continuous_id)).measurable.inv
    have hint : IntegrableOn (fun w : ℂ ↦ (starRingEnd ℂ (x₀ - w))⁻¹)
        (Metric.ball (0 : ℂ) 1) volume := (integrableOn_inv_norm_sub_ball_zero x₀ 1).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun w ↦ by rw [norm_inv, Complex.norm_conj])
    rw [integral_ball_zero_one_polar hm hint]
    have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) 1, r ≠ ‖x₀‖ →
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (x₀ - circleMap 0 r θ))⁻¹ =
          if r < ‖x₀‖ then (2 * Real.pi : ℂ) * (starRingEnd ℂ x₀)⁻¹ else 0 := by
      intro r hr hne
      have hcm_ne : ∀ θ : ℝ, circleMap 0 r θ ≠ x₀ := fun θ h ↦ hne (by
        simpa [norm_circleMap_zero, abs_of_pos hr.1] using congrArg norm h)
      have hint_raw : Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), (x₀ - circleMap 0 r θ)⁻¹ =
          x₀⁻¹ * ((∮ z in C(0, r), (z - 0)⁻¹) - ∮ z in C(0, r), (z - x₀)⁻¹) := by
        rw [← circleIntegral.integral_sub (circleIntegrable_sub_inv_iff.mpr (Or.inr (by
            simp [abs_of_pos hr.1, hr.1.ne'.symm]))) (circleIntegrable_sub_inv_iff.mpr (Or.inr (by
            simp [abs_of_pos hr.1, hne.symm]))), ← circleIntegral.integral_const_mul,
          circleIntegral, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [deriv_circleMap, smul_eq_mul, sub_zero]; field_simp [circleMap_ne_center hr.1.ne',
          sub_ne_zero.mpr (hcm_ne θ).symm, sub_ne_zero.mpr (hcm_ne θ), hx0]; ring
      rw [circleIntegral.integral_sub_center_inv 0 hr.1.ne'] at hint_raw
      have hno : ∫ θ in (0 : ℝ)..(2 * Real.pi), (x₀ - circleMap 0 r θ)⁻¹ =
          if r < ‖x₀‖ then (2 * Real.pi : ℂ) * x₀⁻¹ else 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd : DifferentiableOn ℂ (fun z ↦ (z - x₀)⁻¹) (Metric.closedBall 0 r) :=
            (differentiableOn_id.sub (differentiableOn_const x₀)).inv fun z hz h ↦ by
              linarith [show ‖z‖ ≤ r by simpa using hz,
                show ‖z‖ = ‖x₀‖ from congrArg norm (sub_eq_zero.mp h)]
          rw [DiffContOnCl.circleIntegral_eq_zero hr.1.le ⟨hd.mono Metric.ball_subset_closedBall,
            hd.continuousOn.mono Metric.closure_ball_subset_closedBall⟩, sub_zero] at hint_raw
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
          exact mul_left_cancel₀ Complex.I_ne_zero (by rw [hint_raw]; ring)
        · rw [circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hgt), sub_self,
            mul_zero] at hint_raw; rw [ite_eq_right_iff.mpr fun h ↦ absurd hgt h.asymm]
          exact mul_left_cancel₀ Complex.I_ne_zero (by rw [hint_raw, mul_zero])
      have hint_clm : IntervalIntegrable (fun θ : ℝ ↦ (x₀ - circleMap 0 r θ)⁻¹)
          volume 0 (2 * Real.pi) :=
        ((continuous_const.sub (continuous_circleMap 0 r)).inv₀
          fun θ ↦ sub_ne_zero.mpr (hcm_ne θ).symm).intervalIntegrable 0 (2 * Real.pi)
      rw [show (fun θ ↦ (starRingEnd ℂ (x₀ - circleMap 0 r θ))⁻¹) =
            fun θ ↦ Complex.conjCLE.toContinuousLinearMap (x₀ - circleMap 0 r θ)⁻¹ from
          funext fun θ ↦ by simp,
        Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_clm, hno]
      simp only [ContinuousLinearEquiv.coe_coe]
      split_ifs <;> simp [Complex.conj_ofReal, map_ofNat]
    let c : ℂ := (2 * Real.pi : ℂ) * (starRingEnd ℂ x₀)⁻¹
    have hid (a : ℝ) : ∫ r in (0 : ℝ)..a, (r : ℂ) = ((a ^ 2 / 2 : ℝ) : ℂ) := by
      have h : ∫ r in (0 : ℝ)..a, (Complex.ofRealCLM r : ℂ) =
          Complex.ofRealCLM (∫ r in 0..a, r) :=
        Complex.ofRealCLM.toContinuousLinearMap.intervalIntegral_comp_comm
          (continuous_id.intervalIntegrable (0 : ℝ) a)
      simpa [integral_id] using h
    rw [show (∫ r in (0 : ℝ)..1,
          r • ∫ θ in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (x₀ - circleMap 0 r θ))⁻¹) =
        ∫ r in (0 : ℝ)..1, if r < ‖x₀‖ then (r : ℂ) * c else 0 from
      intervalIntegral.integral_congr_ae (by
        filter_upwards [ae_ne_real 0, ae_ne_real 1, ae_ne_real ‖x₀‖] with r hr0 hr1 hrn hr_mem
        rw [Set.uIoc_of_le zero_le_one] at hr_mem; rw [hinner r ⟨lt_of_le_of_ne hr_mem.1.le
          hr0.symm, lt_of_le_of_ne hr_mem.2 hr1⟩ hrn]; dsimp only [c]
        split_ifs <;> simp [Complex.real_smul]),
      intervalIntegral_ite_lt (f := fun r : ℝ ↦ (r : ℂ) * c) (g := fun _ ↦ (0 : ℂ))
        (norm_nonneg x₀) (Complex.continuous_ofReal.mul continuous_const) continuous_const]
    simp only [intervalIntegral.integral_const, smul_zero, add_zero,
      intervalIntegral.integral_mul_const, hid]; dsimp [c]; rw [inv_conj_complex hx0]
    have hnx : (‖x₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx0
    split_ifs <;> push_cast <;> field_simp [Real.pi_ne_zero, hnx]

private lemma complex_rot_biotSavartKernel_top (x y : EuclideanSpace ℝ (Fin 2)) :
    euclideanFinTwoEquivComplex (EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y)) =
      -(2 * Real.pi : ℝ)⁻¹ •
        (starRingEnd ℂ (euclideanFinTwoEquivComplex x - euclideanFinTwoEquivComplex y))⁻¹ := by
  rw [biotSavartKernel_top_rot, map_neg, map_smul, ← map_sub, ← norm_euclideanFinTwoEquivComplex]
  by_cases hz : euclideanFinTwoEquivComplex (x - y) = 0
  · simp [hz]
  · rw [inv_conj_complex hz]; simp only [Complex.real_smul]; push_cast; ring

/-- Explicit unit-disk integral of the rotated whole-plane Biot–Savart kernel `J(K_⊤(x, y))`. -/
theorem integral_ball_zero_one_biotSavartKernel_top_perp (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y) =
      if ‖x‖ ≤ 1 then -(1 / 2 : ℝ) • x else -(2 * ‖x‖ ^ 2)⁻¹ • x := by
  have hchg := (measurePreserving_euclideanFinTwoEquivComplex.setIntegral_preimage_emb
    euclideanFinTwoEquivComplex.toHomeomorph.measurableEmbedding (fun w : ℂ ↦
      -(2 * Real.pi : ℝ)⁻¹ • (starRingEnd ℂ (euclideanFinTwoEquivComplex x - w))⁻¹)
    (Metric.ball 0 1)).symm
  rw [preimage_ball_equiv 1] at hchg; apply euclideanFinTwoEquivComplex.injective
  have h1 : euclideanFinTwoEquivComplex (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y)) =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, euclideanFinTwoEquivComplex
        (EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y)) :=
    (euclideanFinTwoEquivComplex.toContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.integrable_comp
        (integrableOn_biotSavartKernel_top_ball x one_pos))).symm
  rw [h1, setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ ↦
      complex_rot_biotSavartKernel_top x y, ← hchg, integral_smul,
    integral_ball_zero_one_inv_star_sub_complex, norm_euclideanFinTwoEquivComplex]
  change _ = euclideanFinTwoEquivComplex _
  by_cases hx : ‖x‖ ≤ 1 <;> simp only [hx, ↓reduceIte, map_smul, Complex.real_smul] <;> push_cast
  · field_simp [Real.pi_ne_zero]
  · field_simp [Real.pi_ne_zero, (lt_trans zero_lt_one (lt_of_not_ge hx)).ne']

/-- Unit-disk integral of `J(K_⊤(x, y))` for `‖x‖ ≤ 1`. -/
theorem integral_ball_zero_one_biotSavartKernel_top_perp_of_norm_le_one
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y) = -(1 / 2 : ℝ) • x := by
  rw [integral_ball_zero_one_biotSavartKernel_top_perp]; simp only [hx, ↓reduceIte]

/-- Unit-disk integral of `J(K_⊤(x, y))` for `1 ≤ ‖x‖`. -/
theorem integral_ball_zero_one_biotSavartKernel_top_perp_of_one_le_norm
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 ≤ ‖x‖) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y) = -(2 * ‖x‖ ^ 2)⁻¹ • x := by
  rw [integral_ball_zero_one_biotSavartKernel_top_perp]; split_ifs with hle <;>
    [simp [le_antisymm hle hx]; rfl]

/-- Unit-disk integral of `-J(K_⊤(x, y)) = ∇_x N_0(x, y)`. -/
theorem integral_ball_zero_one_neg_biotSavartKernel_top_perp (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        -(EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y)) =
      if ‖x‖ ≤ 1 then (1 / 2 : ℝ) • x else (2 * ‖x‖ ^ 2)⁻¹ • x := by
  rw [integral_neg, integral_ball_zero_one_biotSavartKernel_top_perp]; split_ifs <;> simp

/-- Explicit unit-disk integral of the whole-plane Biot–Savart kernel `K_⊤(x, y)` itself. -/
theorem integral_ball_zero_one_biotSavartKernel_top (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, biotSavartKernel ⊤ x y =
      if ‖x‖ ≤ 1 then (1 / 2 : ℝ) • EuclideanSpace.rotQuarterFinTwoₗᵢ x
      else (2 * ‖x‖ ^ 2)⁻¹ • EuclideanSpace.rotQuarterFinTwoₗᵢ x := by
  have hL : EuclideanSpace.rotQuarterFinTwoₗᵢ
        (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, biotSavartKernel ⊤ x y) =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y) :=
    (EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.integral_comp_comm
      (integrableOn_biotSavartKernel_top_ball x one_pos)).symm
  apply EuclideanSpace.rotQuarterFinTwoₗᵢ.injective
  rw [hL, integral_ball_zero_one_biotSavartKernel_top_perp]
  split_ifs <;> simp [map_smul, EuclideanSpace.rotQuarterFinTwoₗᵢ_rotQuarterFinTwoₗᵢ]

end UnitDiskPotentials

end PlanarEuler
end
