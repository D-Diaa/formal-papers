module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.BoundaryTraces
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Global $C^{1,1}$ Shear Diffeomorphisms and $W^{2,2}$ Pullback

This module constructs global volume-preserving $C^{1,1}$ shear diffeomorphisms associated with
3D `BoundaryGraphChart 3` charts, proves finite boundary covers for bounded uniformly $C^{1,1}$
domains, and establishes $W^{2,2}$ pullback invariance under $C^{1,1}$ maps.

## Main declarations

* `MeasureTheory.chartVertVec`, `MeasureTheory.tangentialProjCLM`,
  `MeasureTheory.BoundaryGraphChart.shearForward`,
  `MeasureTheory.BoundaryGraphChart.shearInverse`,
  `MeasureTheory.BoundaryGraphChart.shearHomeomorph`.
* `MeasureTheory.BoundaryGraphChart.fderiv_shearForward`,
  `MeasureTheory.BoundaryGraphChart.fderiv_shearInverse`,
  `MeasureTheory.BoundaryGraphChart.abs_det_fderiv_shearForward`,
  `MeasureTheory.BoundaryGraphChart.abs_det_fderiv_shearInverse`,
  `MeasureTheory.BoundaryGraphChart.norm_fderiv_shearForward_le`,
  `MeasureTheory.BoundaryGraphChart.norm_fderiv_shearInverse_le`,
  `MeasureTheory.BoundaryGraphChart.lipschitzWith_fderiv_shearForward`,
  `MeasureTheory.BoundaryGraphChart.lipschitzWith_fderiv_shearInverse`.
* `MeasureTheory.shearBox`, `MeasureTheory.shearSmallBox`, `MeasureTheory.upperHalfSpace3`,
  `MeasureTheory.lowerHalfSpace3`, `MeasureTheory.C11BoundaryChart`,
  `MeasureTheory.exists_finite_c11_boundary_cover`.
* `MeasureTheory.exists_wkp_two_comp_of_c11`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

/-! ### Section 1: Global $C^{1,1}$ Shear Diffeomorphism Geometry -/

/-- The vertical unit basis vector $e_2 = (0, 0, 1) \in \mathbb{R}^3$. -/
def chartVertVec : Euclid3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

@[simp] theorem chartVertVec_apply (i : Fin 3) :
    chartVertVec i = if i = 2 then 1 else 0 := by
  simp [chartVertVec, EuclideanSpace.single]

@[simp] theorem norm_chartVertVec : ‖chartVertVec‖ = 1 := by
  simp [chartVertVec]

/-- Tangential projection $(v_0, v_1, v_2) \mapsto (v_0, v_1)$ as a continuous linear map. -/
def tangentialProjCLM : Euclid3 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := tangentialCoord
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
    1 fun x ↦ by
      rw [one_mul]
      exact norm_tangentialCoord_le x

@[simp] theorem tangentialProjCLM_apply (x : Euclid3) :
    tangentialProjCLM x = tangentialCoord x := rfl

theorem norm_tangentialProjCLM_le : ‖tangentialProjCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp] theorem tangentialCoord_chartVertVec : tangentialCoord chartVertVec = 0 := by
  ext i
  fin_cases i <;> simp [tangentialCoord_apply, chartVertVec_apply]

theorem tangentialProjCLM_chartVertVec : tangentialProjCLM chartVertVec = 0 :=
  tangentialCoord_chartVertVec

theorem tangentialCoord_add_smul_chartVertVec (v : Euclid3) (c : ℝ) :
    tangentialCoord (v + c • chartVertVec) = tangentialCoord v := by
  ext i
  fin_cases i <;> simp [tangentialCoord_apply, chartVertVec_apply]

theorem tangentialCoord_sub_smul_chartVertVec (v : Euclid3) (c : ℝ) :
    tangentialCoord (v - c • chartVertVec) = tangentialCoord v := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact tangentialCoord_add_smul_chartVertVec v (-c)

theorem verticalCoord_euclid3 (v : Euclid3) : verticalCoord v = v 2 := by
  simp

/-- Forward global shear diffeomorphism $\Theta(v) = z + Q^{-1}(v + \psi(v') e_2)$. -/
def BoundaryGraphChart.shearForward (C : BoundaryGraphChart 3) (v : Euclid3) : Euclid3 :=
  C.fromCoord (v + C.profile (tangentialCoord v) • chartVertVec)

/-- Inverse global shear diffeomorphism $\Theta^{-1}(x) = Q(x - z) - \psi((Q(x - z))') e_2$. -/
def BoundaryGraphChart.shearInverse (C : BoundaryGraphChart 3) (x : Euclid3) : Euclid3 :=
  C.toCoord x - C.profile (tangentialCoord (C.toCoord x)) • chartVertVec

@[simp] theorem BoundaryGraphChart.shearInverse_shearForward (C : BoundaryGraphChart 3)
    (v : Euclid3) : C.shearInverse (C.shearForward v) = v := by
  rw [BoundaryGraphChart.shearInverse, BoundaryGraphChart.shearForward, C.toCoord_fromCoord,
    tangentialCoord_add_smul_chartVertVec, add_sub_cancel_right]

@[simp] theorem BoundaryGraphChart.shearForward_shearInverse (C : BoundaryGraphChart 3)
    (x : Euclid3) : C.shearForward (C.shearInverse x) = x := by
  rw [BoundaryGraphChart.shearForward, BoundaryGraphChart.shearInverse,
    tangentialCoord_sub_smul_chartVertVec, sub_add_cancel, C.fromCoord_toCoord]

theorem BoundaryGraphChart.shearForward_injective (C : BoundaryGraphChart 3) :
    Function.Injective C.shearForward :=
  Function.LeftInverse.injective C.shearInverse_shearForward

theorem BoundaryGraphChart.shearInverse_injective (C : BoundaryGraphChart 3) :
    Function.Injective C.shearInverse :=
  Function.LeftInverse.injective C.shearForward_shearInverse

theorem BoundaryGraphChart.shearForward_bijective (C : BoundaryGraphChart 3) :
    Function.Bijective C.shearForward :=
  ⟨C.shearForward_injective, Function.RightInverse.surjective C.shearForward_shearInverse⟩

theorem BoundaryGraphChart.shearInverse_bijective (C : BoundaryGraphChart 3) :
    Function.Bijective C.shearInverse :=
  ⟨C.shearInverse_injective, Function.RightInverse.surjective C.shearInverse_shearForward⟩

/-- Global homeomorphism packaged from `C.shearForward` and `C.shearInverse`. -/
def BoundaryGraphChart.shearHomeomorph (C : BoundaryGraphChart 3)
    (hcont : Continuous C.profile) : Euclid3 ≃ₜ Euclid3 where
  toFun := C.shearForward
  invFun := C.shearInverse
  left_inv := C.shearInverse_shearForward
  right_inv := C.shearForward_shearInverse
  continuous_toFun := by
    have hfun : C.shearForward = fun v ↦
        C.center + C.rotation.symm (v + C.profile (tangentialCoord v) • chartVertVec) :=
      funext fun v ↦ by rw [BoundaryGraphChart.shearForward, BoundaryGraphChart.fromCoord_apply]
    rw [hfun]
    exact continuous_const.add <| C.rotation.symm.continuous.comp <|
      continuous_id.add <| (hcont.comp tangentialProjCLM.continuous).smul continuous_const
  continuous_invFun := by
    have hfun : C.shearInverse = fun x ↦
        C.rotation (x - C.center) -
          C.profile (tangentialCoord (C.rotation (x - C.center))) • chartVertVec :=
      funext fun x ↦ by rw [BoundaryGraphChart.shearInverse, BoundaryGraphChart.toCoord_apply]
    rw [hfun]
    have hto : Continuous fun x : Euclid3 ↦ C.rotation (x - C.center) :=
      C.rotation.continuous.comp (continuous_id.sub continuous_const)
    exact hto.sub <| (hcont.comp (tangentialProjCLM.continuous.comp hto)).smul continuous_const

theorem BoundaryGraphChart.isProperMap_shearForward (C : BoundaryGraphChart 3)
    (hcont : Continuous C.profile) : IsProperMap C.shearForward :=
  (C.shearHomeomorph hcont).isProperMap

theorem BoundaryGraphChart.isProperMap_shearInverse (C : BoundaryGraphChart 3)
    (hcont : Continuous C.profile) : IsProperMap C.shearInverse :=
  (C.shearHomeomorph hcont).symm.isProperMap

/-- Linear shear operator $I + (L \circ P_{\mathrm{tan}}) \otimes e_2$ on $\mathbb{R}^3$. -/
def shearDerivMat (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) : Euclid3 →L[ℝ] Euclid3 :=
  ContinuousLinearMap.id ℝ Euclid3 + (L.comp tangentialProjCLM).smulRight chartVertVec

@[simp] theorem shearDerivMat_apply (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (w : Euclid3) :
    shearDerivMat L w = w + L (tangentialCoord w) • chartVertVec := rfl

theorem norm_shearDerivMat_le (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    ‖shearDerivMat L‖ ≤ 1 + ‖L‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ContinuousLinearMap.norm_id_le
  · rw [ContinuousLinearMap.norm_smulRight_apply, norm_chartVertVec, mul_one]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      simpa using mul_le_mul_of_nonneg_left norm_tangentialProjCLM_le (norm_nonneg L)

theorem norm_shearDerivMat_sub_le (L₁ L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    ‖shearDerivMat L₁ - shearDerivMat L₂‖ ≤ ‖L₁ - L₂‖ := by
  have hsub : shearDerivMat L₁ - shearDerivMat L₂ =
      ((L₁ - L₂).comp tangentialProjCLM).smulRight chartVertVec := by
    ext w
    simp [shearDerivMat_apply, sub_smul]
  rw [hsub, ContinuousLinearMap.norm_smulRight_apply, norm_chartVertVec, mul_one]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
    simpa using mul_le_mul_of_nonneg_left norm_tangentialProjCLM_le (norm_nonneg (L₁ - L₂))

theorem shearDerivMat_comp_neg (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    (shearDerivMat L).comp (shearDerivMat (-L)) = ContinuousLinearMap.id ℝ Euclid3 := by
  ext w
  rw [ContinuousLinearMap.comp_apply, shearDerivMat_apply, shearDerivMat_apply,
    neg_apply, neg_smul, ← sub_eq_add_neg,
    tangentialCoord_sub_smul_chartVertVec, sub_add_cancel, ContinuousLinearMap.id_apply]

theorem shearDerivMat_neg_comp (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    (shearDerivMat (-L)).comp (shearDerivMat L) = ContinuousLinearMap.id ℝ Euclid3 := by
  ext w
  rw [ContinuousLinearMap.comp_apply, shearDerivMat_apply, shearDerivMat_apply,
    neg_apply, tangentialCoord_add_smul_chartVertVec, neg_smul,
    ← sub_eq_add_neg, add_sub_cancel_right, ContinuousLinearMap.id_apply]

theorem det_shearDerivMat (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    (shearDerivMat L).det = 1 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  change LinearMap.det (shearDerivMat L).toLinearMap = 1
  rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix b.toBasis b.toBasis (shearDerivMat L).toLinearMap i j =
        (shearDerivMat L (b j)) i := fun i j ↦ by
    rw [LinearMap.toMatrix_apply]
    rfl
  simp only [hentry, shearDerivMat_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    chartVertVec_apply]
  have hb : ∀ i j : Fin 3, (b j) i = if i = j then 1 else 0 := fun i j ↦ by
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have h2 : tangentialCoord (b (2 : Fin 3)) = 0 := by
    ext k
    fin_cases k <;> simp [tangentialCoord_apply, hb]
  simp [hb, h2]

theorem abs_det_linearIsometryEquiv (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) :
    |(Q.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3).det| = 1 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b.toBasis b.toBasis Q.toLinearMap
  have hdet : (Q.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3).det = M.det := by
    change LinearMap.det Q.toLinearMap = M.det
    exact (LinearMap.det_toMatrix b.toBasis Q.toLinearMap).symm
  have horth : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hEntry : ∀ k l : Fin 3, M k l = Q (b l) k := fun k l ↦ by
      dsimp only [M]
      rw [LinearMap.toMatrix_apply]
      rfl
    have hinner : ∑ k : Fin 3, M.transpose i k * M k j = ⟪Q (b i), Q (b j)⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_apply, hEntry k i, hEntry k j, RCLike.inner_apply,
        starRingEnd_apply, star_trivial, mul_comm]
    rw [hinner, Q.inner_map_map]
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.single]
  have hsq : M.det * M.det = 1 := by
    calc M.det * M.det = M.transpose.det * M.det := by rw [Matrix.det_transpose]
      _ = (M.transpose * M).det := (Matrix.det_mul _ _).symm
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by rw [horth]
      _ = 1 := Matrix.det_one
  rw [hdet]
  have habs_sq : |M.det| ^ 2 = 1 := by rw [sq_abs, sq, hsq]
  nlinarith [abs_nonneg M.det]

theorem BoundaryGraphChart.hasFDerivAt_shearForward (C : BoundaryGraphChart 3)
    (hd : Differentiable ℝ C.profile) (v : Euclid3) :
    HasFDerivAt C.shearForward
      ((C.rotation.symm.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3).comp
        (shearDerivMat (fderiv ℝ C.profile (tangentialCoord v)))) v := by
  have h1 : HasFDerivAt (fun w : Euclid3 ↦ C.profile (tangentialCoord w))
      ((fderiv ℝ C.profile (tangentialCoord v)).comp tangentialProjCLM) v :=
    (hd (tangentialCoord v)).hasFDerivAt.comp v tangentialProjCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun w : Euclid3 ↦ w + C.profile (tangentialCoord w) • chartVertVec)
      (shearDerivMat (fderiv ℝ C.profile (tangentialCoord v))) v := by
    have hadd := (hasFDerivAt_id (𝕜 := ℝ) v).add (h1.smul_const chartVertVec)
    exact hadd
  have h3 := (C.rotation.symm.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3).hasFDerivAt.comp v h2
  have h4 := (hasFDerivAt_const C.center v).add h3
  have hfun : (fun w : Euclid3 ↦
      C.center + C.rotation.symm (w + C.profile (tangentialCoord w) • chartVertVec)) =
      C.shearForward := funext fun w ↦ by
    rw [BoundaryGraphChart.shearForward, BoundaryGraphChart.fromCoord_apply]
  have h4' : HasFDerivAt C.shearForward
      (0 + (C.rotation.symm.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3).comp
        (shearDerivMat (fderiv ℝ C.profile (tangentialCoord v)))) v := by
    rw [← hfun]
    exact h4
  rwa [zero_add] at h4'

theorem BoundaryGraphChart.hasFDerivAt_shearInverse (C : BoundaryGraphChart 3)
    (hd : Differentiable ℝ C.profile) (x : Euclid3) :
    HasFDerivAt C.shearInverse
      ((shearDerivMat (-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x))))).comp
        (C.rotation.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3)) x := by
  have hto : HasFDerivAt C.toCoord
      (C.rotation.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3) x := by
    have hsub : HasFDerivAt (fun y : Euclid3 ↦ y - C.center)
        (ContinuousLinearMap.id ℝ Euclid3) x := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const C.center x)
      rwa [sub_zero] at h
    have hcomp : HasFDerivAt (fun y : Euclid3 ↦ C.rotation (y - C.center))
        ((C.rotation.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3).comp
          (ContinuousLinearMap.id ℝ Euclid3)) x :=
      (C.rotation.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3).hasFDerivAt.comp x hsub
    have hfun : (fun y : Euclid3 ↦ C.rotation (y - C.center)) = C.toCoord :=
      funext fun y ↦ (BoundaryGraphChart.toCoord_apply C y).symm
    rw [← hfun]
    exact hcomp.congr_fderiv (ContinuousLinearMap.comp_id _)
  have h1 : HasFDerivAt (fun y : Euclid3 ↦ C.profile (tangentialCoord (C.toCoord y)))
      (((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp tangentialProjCLM).comp
        (C.rotation.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3)) x :=
    (hd (tangentialCoord (C.toCoord x))).hasFDerivAt.comp x
      (tangentialProjCLM.hasFDerivAt.comp x hto)
  have h2 := hto.sub (h1.smul_const chartVertVec)
  refine h2.congr_fderiv ?_
  ext w
  simp [shearDerivMat_apply, sub_eq_add_neg]

theorem BoundaryGraphChart.fderiv_shearForward (C : BoundaryGraphChart 3)
    (hd : Differentiable ℝ C.profile) (v : Euclid3) :
    fderiv ℝ C.shearForward v =
      (C.rotation.symm.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3).comp
        (shearDerivMat (fderiv ℝ C.profile (tangentialCoord v))) :=
  (C.hasFDerivAt_shearForward hd v).fderiv

theorem BoundaryGraphChart.fderiv_shearInverse (C : BoundaryGraphChart 3)
    (hd : Differentiable ℝ C.profile) (x : Euclid3) :
    fderiv ℝ C.shearInverse x =
      (shearDerivMat (-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x))))).comp
        (C.rotation.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3) :=
  (C.hasFDerivAt_shearInverse hd x).fderiv

theorem BoundaryGraphChart.differentiable_shearForward (C : BoundaryGraphChart 3)
    (hd : Differentiable ℝ C.profile) : Differentiable ℝ C.shearForward :=
  fun v ↦ (C.hasFDerivAt_shearForward hd v).differentiableAt

theorem BoundaryGraphChart.differentiable_shearInverse (C : BoundaryGraphChart 3)
    (hd : Differentiable ℝ C.profile) : Differentiable ℝ C.shearInverse :=
  fun x ↦ (C.hasFDerivAt_shearInverse hd x).differentiableAt

theorem BoundaryGraphChart.abs_det_fderiv_shearForward (C : BoundaryGraphChart 3)
    (hd : Differentiable ℝ C.profile) (v : Euclid3) :
    |(fderiv ℝ C.shearForward v).det| = 1 := by
  rw [C.fderiv_shearForward hd v]
  change |LinearMap.det
    ((C.rotation.symm.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3).toLinearMap.comp
      (shearDerivMat (fderiv ℝ C.profile (tangentialCoord v))).toLinearMap)| = 1
  rw [LinearMap.det_comp, abs_mul]
  have hQ := abs_det_linearIsometryEquiv C.rotation.symm
  have hS := det_shearDerivMat (fderiv ℝ C.profile (tangentialCoord v))
  change |(C.rotation.symm.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3).det| *
    |(shearDerivMat (fderiv ℝ C.profile (tangentialCoord v))).det| = 1
  rw [hQ, hS, abs_one, mul_one]

theorem BoundaryGraphChart.abs_det_fderiv_shearInverse (C : BoundaryGraphChart 3)
    (hd : Differentiable ℝ C.profile) (x : Euclid3) :
    |(fderiv ℝ C.shearInverse x).det| = 1 := by
  rw [C.fderiv_shearInverse hd x]
  change |LinearMap.det
    ((shearDerivMat (-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x))))).toLinearMap.comp
      (C.rotation.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3).toLinearMap)| = 1
  rw [LinearMap.det_comp, abs_mul]
  have hQ := abs_det_linearIsometryEquiv C.rotation
  have hS := det_shearDerivMat (-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x))))
  change |(shearDerivMat (-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x))))).det| *
    |(C.rotation.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3).det| = 1
  rw [hS, hQ, abs_one, mul_one]

/-- Convert $C^{1,1}$ bounds on `iteratedFDeriv ℝ 1` to operator-norm and Lipschitz bounds on
`fderiv ℝ`. -/
theorem fderiv_bounds_of_c11 {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hbd : ∀ x, ‖iteratedFDeriv ℝ 1 ψ x‖ ≤ M)
    (hlip : ∀ a b, ‖iteratedFDeriv ℝ 1 ψ a - iteratedFDeriv ℝ 1 ψ b‖ ≤ M * ‖a - b‖ ^ (1 : ℝ)) :
    (∀ x, ‖fderiv ℝ ψ x‖ ≤ M) ∧
    (∀ a b, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M * ‖a - b‖) := by
  refine ⟨fun x ↦ by rw [← norm_iteratedFDeriv_one]; exact hbd x, fun a b ↦ ?_⟩
  have hcurry : ∀ x, continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
      (iteratedFDeriv ℝ 1 ψ x) = fderiv ℝ ψ x := fun x ↦ by
    ext v
    simp [iteratedFDeriv_one_apply]
  have hsub : fderiv ℝ ψ a - fderiv ℝ ψ b =
      continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
        (iteratedFDeriv ℝ 1 ψ a - iteratedFDeriv ℝ 1 ψ b) := by
    rw [map_sub, hcurry a, hcurry b]
  rw [hsub, LinearIsometryEquiv.norm_map]
  simpa [Real.rpow_one] using hlip a b

theorem BoundaryGraphChart.norm_fderiv_shearForward_le (C : BoundaryGraphChart 3) {M : ℝ}
    (hd : Differentiable ℝ C.profile) (hbd : ∀ y', ‖fderiv ℝ C.profile y'‖ ≤ M) (v : Euclid3) :
    ‖fderiv ℝ C.shearForward v‖ ≤ 1 + M := by
  rw [C.fderiv_shearForward hd v]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hQ : ‖(C.rotation.symm.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simp [C.rotation.symm.norm_map]
  calc ‖(C.rotation.symm.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3)‖ *
        ‖shearDerivMat (fderiv ℝ C.profile (tangentialCoord v))‖
      ≤ 1 * (1 + ‖fderiv ℝ C.profile (tangentialCoord v)‖) :=
        mul_le_mul hQ (norm_shearDerivMat_le _) (norm_nonneg _) zero_le_one
    _ ≤ 1 + M := by linarith [hbd (tangentialCoord v)]

theorem BoundaryGraphChart.norm_fderiv_shearInverse_le (C : BoundaryGraphChart 3) {M : ℝ}
    (hd : Differentiable ℝ C.profile) (hbd : ∀ y', ‖fderiv ℝ C.profile y'‖ ≤ M) (x : Euclid3) :
    ‖fderiv ℝ C.shearInverse x‖ ≤ 1 + M := by
  rw [C.fderiv_shearInverse hd x]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hQ : ‖(C.rotation.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simp [C.rotation.norm_map]
  have hS : ‖shearDerivMat (-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x))))‖ ≤ 1 + M := by
    calc ‖shearDerivMat (-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x))))‖
        ≤ 1 + ‖-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x)))‖ := norm_shearDerivMat_le _
      _ = 1 + ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x))‖ := by rw [norm_neg]
      _ ≤ 1 + M := by linarith [hbd (tangentialCoord (C.toCoord x))]
  calc ‖shearDerivMat (-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x))))‖ *
        ‖(C.rotation.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3)‖
      ≤ (1 + M) * 1 := mul_le_mul hS hQ (norm_nonneg _) (le_trans (norm_nonneg _) hS)
    _ = 1 + M := mul_one _

theorem BoundaryGraphChart.lipschitzWith_fderiv_shearForward (C : BoundaryGraphChart 3) {M : ℝ}
    (hM : 0 ≤ M) (hd : Differentiable ℝ C.profile)
    (hlip : ∀ a b, ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖) :
    LipschitzWith ⟨M, hM⟩ (fderiv ℝ C.shearForward) := by
  refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, C.fderiv_shearForward hd v₁, C.fderiv_shearForward hd v₂,
    ← ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hQ : ‖(C.rotation.symm.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simp [C.rotation.symm.norm_map]
  calc ‖(C.rotation.symm.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3)‖ *
        ‖shearDerivMat (fderiv ℝ C.profile (tangentialCoord v₁)) -
          shearDerivMat (fderiv ℝ C.profile (tangentialCoord v₂))‖
      ≤ 1 * ‖fderiv ℝ C.profile (tangentialCoord v₁) -
          fderiv ℝ C.profile (tangentialCoord v₂)‖ :=
        mul_le_mul hQ (norm_shearDerivMat_sub_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ M * ‖tangentialCoord v₁ - tangentialCoord v₂‖ := by
        rw [one_mul]; exact hlip _ _
    _ ≤ M * ‖v₁ - v₂‖ := by
        have hsub : tangentialCoord v₁ - tangentialCoord v₂ = tangentialCoord (v₁ - v₂) := by
          ext i; simp [tangentialCoord_apply]
        rw [hsub]
        exact mul_le_mul_of_nonneg_left (norm_tangentialCoord_le (v₁ - v₂)) hM

theorem BoundaryGraphChart.lipschitzWith_fderiv_shearInverse (C : BoundaryGraphChart 3) {M : ℝ}
    (hM : 0 ≤ M) (hd : Differentiable ℝ C.profile)
    (hlip : ∀ a b, ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖) :
    LipschitzWith ⟨M, hM⟩ (fderiv ℝ C.shearInverse) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, C.fderiv_shearInverse hd x₁, C.fderiv_shearInverse hd x₂,
    ← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hQ : ‖(C.rotation.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simp [C.rotation.norm_map]
  have hS : ‖shearDerivMat (-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x₁)))) -
      shearDerivMat (-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x₂))))‖ ≤
      M * ‖x₁ - x₂‖ := by
    refine (norm_shearDerivMat_sub_le _ _).trans ?_
    have hneg : -(fderiv ℝ C.profile (tangentialCoord (C.toCoord x₁))) -
        -(fderiv ℝ C.profile (tangentialCoord (C.toCoord x₂))) =
        -(fderiv ℝ C.profile (tangentialCoord (C.toCoord x₁)) -
          fderiv ℝ C.profile (tangentialCoord (C.toCoord x₂))) := by abel
    rw [hneg, norm_neg]
    refine (hlip _ _).trans ?_
    have hsub : tangentialCoord (C.toCoord x₁) - tangentialCoord (C.toCoord x₂) =
        tangentialCoord (C.toCoord x₁ - C.toCoord x₂) := by
      ext i; simp [tangentialCoord_apply]
    rw [hsub]
    refine mul_le_mul_of_nonneg_left ?_ hM
    refine (norm_tangentialCoord_le _).trans ?_
    have hrot : C.toCoord x₁ - C.toCoord x₂ = C.rotation (x₁ - x₂) := by
      rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, ← map_sub]
      congr 1; abel
    rw [hrot, C.rotation.norm_map]
  calc ‖shearDerivMat (-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x₁)))) -
        shearDerivMat (-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x₂))))‖ *
        ‖(C.rotation.toContinuousLinearEquiv : Euclid3 →L[ℝ] Euclid3)‖
      ≤ (M * ‖x₁ - x₂‖) * 1 := mul_le_mul hS hQ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))
    _ = M * ‖x₁ - x₂‖ := mul_one _

/-- Open box $\{v \in \mathbb{R}^3 : \|v'\| < r_0/2,\; |v_2| < (M+1)r_0/2\}$ in straightened
coordinates. -/
def shearBox (r₀ M : ℝ) : Opens Euclid3 :=
  ⟨{v : Euclid3 | ‖tangentialCoord v‖ < r₀ / 2 ∧ |v 2| < (M + 1) * r₀ / 2},
    (isOpen_lt tangentialProjCLM.continuous.norm continuous_const).inter
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (2 : Fin 3) :
        Euclid3 →L[ℝ] ℝ).continuous) continuous_const)⟩

/-- Smaller open box $\{v \in \mathbb{R}^3 : \|v'\| < r_0/4,\; |v_2| < (M+1)r_0/4\}$ compactly
contained inside `shearBox r₀ M`. -/
def shearSmallBox (r₀ M : ℝ) : Opens Euclid3 :=
  ⟨{v : Euclid3 | ‖tangentialCoord v‖ < r₀ / 4 ∧ |v 2| < (M + 1) * r₀ / 4},
    (isOpen_lt tangentialProjCLM.continuous.norm continuous_const).inter
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (2 : Fin 3) :
        Euclid3 →L[ℝ] ℝ).continuous) continuous_const)⟩

/-- Open upper half-space $\{v \in \mathbb{R}^3 : v_2 > 0\}$ as an `Opens Euclid3`. -/
def upperHalfSpace3 : Opens Euclid3 :=
  ⟨{v : Euclid3 | 0 < v 2},
    isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous⟩

@[simp] lemma mem_upperHalfSpace3 (v : Euclid3) :
    v ∈ upperHalfSpace3 ↔ 0 < v 2 := Iff.rfl

/-- Open lower half-space $\{v \in \mathbb{R}^3 : v_2 < 0\}$ as an `Opens Euclid3`. -/
def lowerHalfSpace3 : Opens Euclid3 :=
  ⟨{v : Euclid3 | v 2 < 0},
    isOpen_lt (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous continuous_const⟩

@[simp] lemma mem_lowerHalfSpace3 (v : Euclid3) :
    v ∈ lowerHalfSpace3 ↔ v 2 < 0 := Iff.rfl

theorem closure_shearSmallBox_subset_shearBox {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) :
    closure (shearSmallBox r₀ M : Set Euclid3) ⊆ shearBox r₀ M := by
  have hcl : closure (shearSmallBox r₀ M : Set Euclid3) ⊆
      {v : Euclid3 | ‖tangentialCoord v‖ ≤ r₀ / 4 ∧ |v 2| ≤ (M + 1) * r₀ / 4} := by
    refine closure_minimal (fun v hv ↦ ⟨hv.1.le, hv.2.le⟩) ?_
    exact (isClosed_le tangentialProjCLM.continuous.norm continuous_const).inter
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (2 : Fin 3) :
        Euclid3 →L[ℝ] ℝ).continuous) continuous_const)
  intro v hv
  have h := hcl hv
  exact ⟨by linarith [h.1], by nlinarith [h.2]⟩

theorem isBounded_shearBox {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) :
    Bornology.IsBounded (shearBox r₀ M : Set Euclid3) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Euclid3)]
  refine ⟨r₀ / 2 + (M + 1) * r₀ / 2, fun v hv ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  have hsq : ‖v‖ ^ 2 = ‖tangentialCoord v‖ ^ 2 + (v 2) ^ 2 := by
    have h := norm_sq_euclideanSplitJoin (by decide : 0 < 3) (tangentialCoord v) (verticalCoord v)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord, verticalCoord_euclid3] at h
    exact h
  have h1 : ‖tangentialCoord v‖ ≤ r₀ / 2 := hv.1.le
  have h2 : |v 2| ≤ (M + 1) * r₀ / 2 := hv.2.le
  have hR : 0 ≤ r₀ / 2 + (M + 1) * r₀ / 2 := by nlinarith
  have hsq_le : ‖v‖ ^ 2 ≤ (r₀ / 2 + (M + 1) * r₀ / 2) ^ 2 := by
    have ha : ‖tangentialCoord v‖ ^ 2 ≤ (r₀ / 2) ^ 2 := by
      nlinarith [norm_nonneg (tangentialCoord v)]
    have hb : (v 2) ^ 2 ≤ ((M + 1) * r₀ / 2) ^ 2 := by
      rw [← sq_abs (v 2)]
      nlinarith [abs_nonneg (v 2)]
    nlinarith [sq_nonneg (r₀ / 2), sq_nonneg ((M + 1) * r₀ / 2)]
  nlinarith [norm_nonneg v, hR]

theorem isCompact_closure_shearSmallBox {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) :
    IsCompact (closure (shearSmallBox r₀ M : Set Euclid3)) :=
  isCompact_of_isClosed_isBounded isClosed_closure
    ((isBounded_shearBox hr₀ hM).subset (closure_shearSmallBox_subset_shearBox hr₀ hM))

theorem BoundaryGraphChart.toCoord_shearForward_mem_cylinder (C : BoundaryGraphChart 3)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    {v : Euclid3} (hv : v ∈ shearBox r₀ M) :
    C.toCoord (C.shearForward v) ∈ boundaryCylinder 3 r₀ M := by
  rw [BoundaryGraphChart.shearForward, C.toCoord_fromCoord, mem_boundaryCylinder,
    tangentialCoord_add_smul_chartVertVec, verticalCoord_euclid3]
  have hp : |C.profile (tangentialCoord v)| ≤ M * ‖tangentialCoord v‖ := by
    simpa [h0] using hlip (tangentialCoord v) 0
  have hv2 : |v 2 + C.profile (tangentialCoord v)| ≤ |v 2| + |C.profile (tangentialCoord v)| :=
    abs_add_le _ _
  refine ⟨by linarith [hv.1], ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, chartVertVec_apply, ↓reduceIte, smul_eq_mul, mul_one]
  nlinarith [hv.1, hv.2, hp, hv2]

theorem BoundaryGraphChart.ball_subset_shearForward_smallBox (C : BoundaryGraphChart 3)
    {r₀ M : ℝ} (hM : 0 ≤ M) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b, |C.profile a - C.profile b| ≤ M * ‖a - b‖) :
    ball C.center (r₀ / 4) ⊆ C.shearForward '' (shearSmallBox r₀ M : Set Euclid3) := by
  intro x hx
  refine ⟨C.shearInverse x, ?_, C.shearForward_shearInverse x⟩
  rw [mem_ball, dist_eq_norm] at hx
  have hnorm : ‖C.toCoord x‖ < r₀ / 4 := by
    rwa [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map]
  have htan : ‖tangentialCoord (C.toCoord x)‖ < r₀ / 4 :=
    (norm_tangentialCoord_le _).trans_lt hnorm
  have hv2 : |C.toCoord x 2| < r₀ / 4 :=
    (by simpa using PiLp.norm_apply_le (C.toCoord x) (2 : Fin 3) :
      |C.toCoord x 2| ≤ ‖C.toCoord x‖).trans_lt hnorm
  have hp : |C.profile (tangentialCoord (C.toCoord x))| ≤
      M * ‖tangentialCoord (C.toCoord x)‖ := by
    simpa [h0] using hlip (tangentialCoord (C.toCoord x)) 0
  refine ⟨?_, ?_⟩
  · simpa [BoundaryGraphChart.shearInverse, tangentialCoord_sub_smul_chartVertVec] using htan
  · simp only [BoundaryGraphChart.shearInverse, PiLp.sub_apply, PiLp.smul_apply,
      chartVertVec_apply, ↓reduceIte, smul_eq_mul, mul_one]
    have habs : |C.toCoord x 2 - C.profile (tangentialCoord (C.toCoord x))| ≤
        |C.toCoord x 2| + |C.profile (tangentialCoord (C.toCoord x))| := abs_sub _ _
    nlinarith [habs, hv2, hp, htan]

theorem BoundaryGraphChart.shearForward_mem_iff (C : BoundaryGraphChart 3)
    {r₀ M : ℝ} {Ω : Set Euclid3} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (hopen : IsOpen Ω)
    (h0 : C.profile 0 = 0) (hlip : ∀ a b, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω) {v : Euclid3} (hv : v ∈ shearBox r₀ M) :
    (C.shearForward v ∈ Ω ↔ 0 < v 2) ∧
    (C.shearForward v ∈ frontier Ω ↔ v 2 = 0) ∧
    (C.shearForward v ∈ (closure Ω)ᶜ ↔ v 2 < 0) := by
  obtain ⟨hmatch1, hmatch2⟩ := BoundaryGraphChart.matchesCylinder_iff.mp hmatch
  have hcyl := C.toCoord_shearForward_mem_cylinder hr₀ hM h0 hlip hv
  have hcoord :
      C.toCoord (C.shearForward v) = v + C.profile (tangentialCoord v) • chartVertVec := by
    rw [BoundaryGraphChart.shearForward, C.toCoord_fromCoord]
  have htan : tangentialCoord (C.toCoord (C.shearForward v)) = tangentialCoord v := by
    rw [hcoord, tangentialCoord_add_smul_chartVertVec]
  have hvert : verticalCoord (C.toCoord (C.shearForward v)) =
      v 2 + C.profile (tangentialCoord v) := by
    rw [hcoord, verticalCoord_euclid3]
    simp
  have hmemΩ : C.shearForward v ∈ Ω ↔ 0 < v 2 := by
    have hiff : C.toCoord (C.shearForward v) ∈ C.toCoord '' Ω ∩ boundaryCylinder 3 r₀ M ↔
        C.shearForward v ∈ Ω := by
      simp [C.mem_image_toCoord, hcyl]
    rw [← hiff, hmatch1, Set.mem_ofPred_eq, htan, hvert]
    constructor
    · intro h; linarith [h.2]
    · intro h; exact ⟨hcyl, by linarith⟩
  have hmemF : C.shearForward v ∈ frontier Ω ↔ v 2 = 0 := by
    have hiff : C.toCoord (C.shearForward v) ∈
        C.toCoord '' frontier Ω ∩ boundaryCylinder 3 r₀ M ↔
        C.shearForward v ∈ frontier Ω := by
      simp [C.mem_image_toCoord, hcyl]
    rw [← hiff, hmatch2, Set.mem_ofPred_eq, htan, hvert]
    constructor
    · intro h; linarith [h.2]
    · intro h; exact ⟨hcyl, by linarith⟩
  refine ⟨hmemΩ, hmemF, ?_⟩
  have hcl : C.shearForward v ∈ closure Ω ↔
      C.shearForward v ∈ Ω ∨ C.shearForward v ∈ frontier Ω := by
    rw [frontier, hopen.interior_eq]
    by_cases h : C.shearForward v ∈ Ω
    · simp [h, subset_closure h]
    · simp [h]
  rw [Set.mem_compl_iff, hcl, hmemΩ, hmemF]
  constructor
  · intro h
    rw [not_or, not_lt] at h
    exact lt_of_le_of_ne h.1 h.2
  · intro h
    rw [not_or, not_lt]
    exact ⟨h.le, h.ne⟩

/-- Package of $C^{1,1}$ chart properties for a boundary chart of $\Omega$. -/
structure C11BoundaryChart (r₀ M : ℝ) (Ω : Set Euclid3) where
  /-- Underlying rigid boundary graph chart. -/
  chart : BoundaryGraphChart 3
  /-- Profile vanishes at the tangential origin. -/
  profile_zero : chart.profile 0 = 0
  /-- Profile is globally $C^1$. -/
  contDiff : ContDiff ℝ 1 chart.profile
  /-- Profile derivative is uniformly bounded by `M`. -/
  fderiv_le : ∀ y', ‖fderiv ℝ chart.profile y'‖ ≤ M
  /-- Profile derivative is globally `M`-Lipschitz. -/
  fderiv_lip : ∀ a b, ‖fderiv ℝ chart.profile a - fderiv ℝ chart.profile b‖ ≤ M * ‖a - b‖
  /-- Profile itself is globally `M`-Lipschitz. -/
  profile_lip : ∀ a b, |chart.profile a - chart.profile b| ≤ M * ‖a - b‖
  /-- Chart represents `Ω` and `frontier Ω` inside `boundaryCylinder 3 r₀ M`. -/
  matchesCylinder : chart.MatchesCylinder r₀ M Ω

/-- Finite boundary atlas covering the compact frontier of a bounded $C^{1,1}$ domain by images
of `shearSmallBox r₀ M`. -/
theorem exists_finite_c11_boundary_cover {Ω : Set Euclid3} {r₀ M : ℝ}
    (hbdd : Bornology.IsBounded Ω) (hC11 : HasCkHolderBoundary 1 1 r₀ M Ω) :
    ∃ (N : ℕ) (charts : Fin N → C11BoundaryChart r₀ M Ω),
      frontier Ω ⊆
        ⋃ i : Fin N, (charts i).chart.shearForward '' (shearSmallBox r₀ M : Set Euclid3) := by
  obtain ⟨_, _, _, _, hr₀, hM, _, hcharts⟩ := hasCkHolderBoundary_iff.mp hC11
  have hF_cpt : IsCompact (frontier Ω) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hbdd.closure.subset frontier_subset_closure)
  have hcov : frontier Ω ⊆ ⋃ z ∈ frontier Ω, ball z (r₀ / 4) := fun z hz ↦
    mem_biUnion hz (mem_ball_self (by positivity))
  obtain ⟨t, htF, htfin, htcov⟩ := hF_cpt.elim_finite_subcover_image
    (fun z _ ↦ Metric.isOpen_ball) hcov
  let s : Finset Euclid3 := htfin.toFinset
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have hbuild : ∀ i : Fin s.card,
      ∃ d : C11BoundaryChart r₀ M Ω, d.chart.center = (e i).1 := fun i ↦ by
    have hmemF : (e i).1 ∈ frontier Ω := htF (htfin.mem_toFinset.mp (e i).2)
    obtain ⟨C, hcent, h0, hcd, hbd, hlip, hmatch⟩ := hcharts (e i).1 hmemF
    have hfd := fderiv_bounds_of_c11 (hbd 1 le_rfl) (hlip zero_lt_one)
    have hdiff : Differentiable ℝ C.profile := hcd.differentiable one_ne_zero
    have hplip : ∀ a b, |C.profile a - C.profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
      simpa only [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff x)
          (fun x _ ↦ hfd.1 x) (mem_univ b) (mem_univ a)
    exact ⟨⟨C, h0, hcd, hfd.1, hfd.2, hplip, hmatch⟩, hcent⟩
  choose charts hcent using hbuild
  refine ⟨s.card, charts, fun z hz ↦ ?_⟩
  obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp (htcov hz)
  let i : Fin s.card := e.symm ⟨w, htfin.mem_toFinset.mpr hwt⟩
  refine mem_iUnion.mpr ⟨i, ?_⟩
  have hci : (charts i).chart.center = w := by simpa [i] using hcent i
  have hball : z ∈ ball (charts i).chart.center (r₀ / 4) := hci.symm ▸ hzw
  exact (charts i).chart.ball_subset_shearForward_smallBox hM.le
    (charts i).profile_zero (charts i).profile_lip hball

/-! ### Section 2: $W^{2,2}$ Pullback Along a $C^{1,1}$ Map -/

private lemma hasWeakLineDerivOn_value_compLp {U : Opens Euclid3}
    (w : W1p (volume : Measure Euclid3) U 2) (v : Euclid3) :
    HasWeakLineDerivOn (volume : Measure Euclid3) U (W1p.value w)
      ((innerSL ℝ v).compLp (W1p.gradient w)) v := by
  refine ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn v).congr_ae_deriv ?_
  filter_upwards [(innerSL ℝ v).coeFn_compLp (W1p.gradient w)] with x hx
  rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]

/-- Precomposition with a $C^{1,1}$ map $\Phi : U \to V$ (bounded Lipschitz derivative and
Jacobian bounded below) maps $W^{2,2}(V)$ into $W^{2,2}(U)$, commuting with `Wkp.lowerOrder 1`. -/
theorem exists_wkp_two_comp_of_c11 {U V : Opens Euclid3} {Φ : Euclid3 → Euclid3}
    {L c : ℝ} {K : ℝ≥0}
    (hΦ : DifferentiableOn ℝ Φ U) (hinj : InjOn Φ U) (hmaps : MapsTo Φ U V)
    (hL : ∀ x ∈ (U : Set Euclid3), ‖fderiv ℝ Φ x‖ ≤ L)
    (hc : 0 < c) (hdet : ∀ x ∈ (U : Set Euclid3), c ≤ |(fderiv ℝ Φ x).det|)
    (hLip : LipschitzOnWith K (fderiv ℝ Φ) U)
    (u : Wkp (volume : Measure Euclid3) V 2 2) :
    ∃ w : Wkp (volume : Measure Euclid3) U 2 2,
      Wkp.lowerOrder 1 w =
        W1p.compL Φ (by simp) hΦ hinj hmaps hL hc hdet (Wkp.lowerOrder 1 u) := by
  set T := W1p.compL (mu := (volume : Measure Euclid3)) (U := U) (V := V) (p := 2)
    Φ (by simp) hΦ hinj hmaps hL hc hdet
  set u₁ : W1p (volume : Measure Euclid3) V 2 := Wkp.lowerOrder 1 u
  set w₁ : W1p (volume : Measure Euclid3) U 2 := T u₁
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hmap : ((volume : Measure Euclid3).restrict U).map Φ ≤
      (ENNReal.ofReal c)⁻¹ • (volume : Measure Euclid3).restrict V :=
    map_restrict_le_smul_restrict_of_differentiableOn volume U.isOpen hΦ hinj hmaps hc hdet
  have hmΦ : AEMeasurable Φ ((volume : Measure Euclid3).restrict U) :=
    hΦ.continuousOn.aemeasurable U.isOpen.measurableSet
  have hac := Measure.absolutelyContinuous_of_le_smul hmap
  have hexists_d : ∀ k : Fin 3, ∃ d : W1p (volume : Measure Euclid3) V 2,
      W1p.value d =ᵐ[volume.restrict V] fun y ↦ ⟪W1p.gradient u₁ y, b k⟫_ℝ := fun k ↦ by
    obtain ⟨d, hd, -⟩ := Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u (b k)
    have h1 : HasWeakLineDerivOn (volume : Measure Euclid3) V (Wkp.value 2 u)
        (fun y ↦ ⟪W1p.gradient u₁ y, b k⟫_ℝ) (b k) := by
      have h := (W1p.hasWeakFDerivOn u₁).hasWeakLineDerivOn (b k)
      rw [← Wkp.value_one u₁, ← Wkp.value_succ 1 u] at h
      simpa only [innerSL_apply_apply] using h
    exact ⟨d, hd.ae_eq h1⟩
  choose d hd using hexists_d
  let a : Fin 3 → Fin 3 → Euclid3 → ℝ := fun j k x ↦ ⟪fderiv ℝ Φ x (b j), b k⟫_ℝ
  have ha_bd : ∀ j k, ∀ x ∈ (U : Set Euclid3), ‖a j k x‖ ≤ L := fun j k x hx ↦ by
    calc ‖⟪fderiv ℝ Φ x (b j), b k⟫_ℝ‖
        ≤ ‖fderiv ℝ Φ x (b j)‖ * ‖b k‖ := norm_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ Φ x‖ * ‖b j‖) * ‖b k‖ := by
          gcongr; exact (fderiv ℝ Φ x).le_opNorm _
      _ ≤ L := by
          rw [b.orthonormal.1 j, b.orthonormal.1 k, mul_one, mul_one]
          exact hL x hx
  have ha_lip : ∀ j k, LipschitzOnWith K (a j k) U := fun j k ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : a j k x - a j k y = ⟪(fderiv ℝ Φ x - fderiv ℝ Φ y) (b j), b k⟫_ℝ := by
      simp [a, inner_sub_left]
    rw [hdiff]
    calc ‖⟪(fderiv ℝ Φ x - fderiv ℝ Φ y) (b j), b k⟫_ℝ‖
        ≤ ‖(fderiv ℝ Φ x - fderiv ℝ Φ y) (b j)‖ * ‖b k‖ := norm_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ * ‖b j‖) * ‖b k‖ := by
          gcongr; exact (fderiv ℝ Φ x - fderiv ℝ Φ y).le_opNorm _
      _ = ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ := by
          rw [b.orthonormal.1 j, b.orthonormal.1 k, mul_one, mul_one]
      _ ≤ K * ‖x - y‖ := by
          simpa [dist_eq_norm] using hLip.dist_le_mul x hx y hy
  have hcomp_eq : ∀ j : Fin 3, (fun x ↦ ⟪W1p.gradient w₁ x, b j⟫_ℝ) =ᵐ[volume.restrict U]
      fun x ↦ ∑ k : Fin 3, a j k x • W1p.value (T (d k)) x := fun j ↦ by
    filter_upwards [W1p.gradient_compL_ae Φ (by simp) hΦ hinj hmaps hL hc hdet u₁,
      ae_all_iff.2 fun k ↦ W1p.value_compL_ae Φ (by simp) hΦ hinj hmaps hL hc hdet (d k),
      ae_all_iff.2 fun k ↦ ae_comp_of_map_absolutelyContinuous hmΦ hac (hd k)]
      with x hgrad hval hdk
    rw [hgrad, ContinuousLinearMap.adjoint_inner_left]
    conv_lhs => rw [← b.sum_repr' (fderiv ℝ Φ x (b j))]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, hval k, hdk k, real_inner_comm (b k), smul_eq_mul]
    simp [a, real_inner_comm]
  refine W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn w₁ b fun i j ↦ ?_
  have hterm : ∀ k : Fin 3, ∃ G : Lp ℝ 2 ((volume : Measure Euclid3).restrict U),
      HasWeakLineDerivOn (volume : Measure Euclid3) U
        (fun x ↦ a j k x • W1p.value (T (d k)) x) G (b i) := fun k ↦ by
    have hwd := hasWeakLineDerivOn_value_compLp (T (d k)) (b i)
    exact hwd.exists_lp_lipschitzOnWith_smul (ha_lip j k) (ha_bd j k)
      (Lp.memLp (W1p.value (T (d k))))
      (Lp.memLp ((innerSL ℝ (b i)).compLp (W1p.gradient (T (d k)))))
  choose G hG using hterm
  refine ⟨∑ k : Fin 3, G k, ?_⟩
  have hsum := HasWeakLineDerivOn.sum Finset.univ (fun k _ ↦ hG k)
  refine (hsum.congr_ae (hcomp_eq j).symm).congr_ae_deriv ?_
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ G] with x hx
  exact hx.symm

end MeasureTheory
