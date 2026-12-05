module

public import PaperLib.Geometry.Finsler.Cartan
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Ambient Minkowski Rigidity and Curvature Invariance

Under standard Lean axioms, ambient differential-geometric rigidity engines on `EuclideanSpace ℝ
(Fin n)` for
Minkowski norms, avoiding indicatrix coordinate charts and manifold PDE machinery:

1. **Ambient Hessian Divergence Rigidity**: for a Minkowski norm `F` on `ℝⁿ` (`2 ≤ n`), any `C³`
   positively `1`-homogeneous scalar function `u` on `{0}ᶜ` satisfying
   `∑ a b, (g(y)⁻¹)_{ab} ∂_a ∂_b u(y) = 0` has identically vanishing Hessian and agrees on `{0}ᶜ`
   with a continuous linear functional `L : ℝⁿ →L[ℝ] ℝ`.
2. **Conformal Tensor and Cartan $1$-Form Rigidity**: for `2 ≤ n` and Minkowski norms `F₁, F₂` on
   `ℝⁿ`, a `C³` positively `1`-homogeneous norm-preserving map `f : ℝⁿ → ℝⁿ` pulls back
   `(conformalTensor F₂, cartanOneForm F₂)` to `(conformalTensor F₁, cartanOneForm F₁)` if and only
   if `f` agrees off `0` with a Minkowski linear equivalence `L : ℝⁿ ≃L[ℝ] ℝⁿ`.
3. **Ambient Gauss Curvature Invariance**: any `C³` norm-preserving map `f : ℝ^(m+1) → ℝ^(m+1)`
   pulling back `conformalTensor F₂` to `conformalTensor F₁` preserves
   `∑ r, (C_{acr} C_{bdr} - C_{bcr} C_{adr})` in every `g₁(y)`-orthonormal tangent frame.

## Main declarations

- `FinslerGeometry.fderiv_fderiv_eq_zero_of_trace_fundamentalMatrix_inv_mul_hessian_eq_zero`,
  `FinslerGeometry.exists_linear_of_posHomogeneous_trace_hessian_eq_zero`,
  `FinslerGeometry.witness_trace_hessian_rigidity_fails_dim_one`.
- `FinslerGeometry.fundamentalTensor_fderiv_fderiv_eq_cartan_sub`,
  `FinslerGeometry.exists_linearEquiv_iff_conformalTensor_and_cartanOneForm_pullback_eq`.
- `FinslerGeometry.cartanCurvature_eq_of_conformalTensor_pullback_eq`.
-/

@[expose] public section

open Filter Set Matrix MeasureTheory
open PaperLib
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace FinslerGeometry

/-! ### 1. Matrix Calculus and Positive-Definite Trace Helpers -/

section Helpers
variable {n : ℕ}

private noncomputable abbrev stdBasis (a : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single a (1 : ℝ)

private lemma eq_sum_stdBasis (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ a : Fin n, v a • stdBasis a := by
  ext k; simp [stdBasis, EuclideanSpace.single, Pi.single_apply]

private noncomputable def matrixEntryCLM (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl,
     map_smul' := fun _ _ ↦ rfl } : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma contDiffOn_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ} {k : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffOn ℝ k (fun x ↦ A x i j) s) : ContDiffOn ℝ k A s := by
  let e : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have heq : A = e ∘ fun x i j ↦ A x i j := by ext x i j; rfl
  rw [heq]; exact e.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr (hA i))

private lemma contDiffOn_g_inv {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (fun y ↦ (fundamentalMatrix F y)⁻¹)
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := fun y hy ↦ by
  have hu := (Matrix.isUnit_iff_isUnit_det (fundamentalMatrix F y)).mpr
    (isUnit_iff_ne_zero.mpr (hF.fundamentalMatrix_posDef hy).det_pos.ne')
  have hfun : (fun z ↦ (fundamentalMatrix F z)⁻¹) = Ring.inverse ∘ fundamentalMatrix F :=
    funext fun z ↦ Matrix.nonsing_inv_eq_ringInverse _
  rw [hfun]
  exact ((contDiffAt_ringInverse ℝ hu.unit).comp y
    (hF.contDiffOn_fundamentalMatrix.contDiffAt
      (isOpen_compl_singleton.mem_nhds hy))).contDiffWithinAt

private lemma fderiv_g_entry {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (a b : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z ↦ fundamentalMatrix F z a b) y v =
      fderiv ℝ (fundamentalTensor F) y v (stdBasis a) (stdBasis b) :=
  DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ (stdBasis b)).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (stdBasis a))).hasFDerivAt.comp
    y ((hF.contDiffOn_fundamentalTensor.contDiffAt (isOpen_compl_singleton.mem_nhds hy)
      ).differentiableAt (by simp)).hasFDerivAt).fderiv v

private lemma fderiv_g_apply_entry {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (a b : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fundamentalMatrix F) y v a b = fderiv ℝ (fun z ↦ fundamentalMatrix F z a b) y v :=
  (DFunLike.congr_fun ((matrixEntryCLM a b).hasFDerivAt.comp y
    ((hF.contDiffOn_fundamentalMatrix.contDiffAt (isOpen_compl_singleton.mem_nhds hy)
      ).differentiableAt (by simp)).hasFDerivAt).fderiv v).symm

private lemma fderiv_g_inv_entry {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (p q : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z ↦ (fundamentalMatrix F z)⁻¹ p q) y v =
      -∑ r : Fin n, ∑ s : Fin n, (fundamentalMatrix F y)⁻¹ p r *
        fderiv ℝ (fun z ↦ fundamentalMatrix F z r s) y v * (fundamentalMatrix F y)⁻¹ s q := by
  have hu := (Matrix.isUnit_iff_isUnit_det (fundamentalMatrix F y)).mpr
    (isUnit_iff_ne_zero.mpr (hF.fundamentalMatrix_posDef hy).det_pos.ne')
  have hg_d := (hF.contDiffOn_fundamentalMatrix.contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hfun : (fun z ↦ (fundamentalMatrix F z)⁻¹) = Ring.inverse ∘ fundamentalMatrix F :=
    funext fun z ↦ Matrix.nonsing_inv_eq_ringInverse _
  have hinv_d : HasFDerivAt (fun z ↦ (fundamentalMatrix F z)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ)
        (↑hu.unit⁻¹) (↑hu.unit⁻¹)).comp (fderiv ℝ (fundamentalMatrix F) y)) y := by
    rw [hfun]; exact (hasFDerivAt_ringInverse hu.unit).comp y hg_d.hasFDerivAt
  have hu_inv : (↑hu.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) = (fundamentalMatrix F y)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← Ring.inverse_unit hu.unit, hu.unit_spec]
  have hval := DFunLike.congr_fun ((matrixEntryCLM p q).hasFDerivAt.comp y hinv_d).fderiv v
  change fderiv ℝ (fun z ↦ (fundamentalMatrix F z)⁻¹ p q) y v =
    (-((↑hu.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) * fderiv ℝ (fundamentalMatrix F) y v *
      (↑hu.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ))) p q at hval
  rw [hval, hu_inv]
  simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul, fderiv_g_apply_entry hF hy]
  rw [Finset.sum_comm]

private lemma fderiv_g_det {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z ↦ (fundamentalMatrix F z).det) y v = (fundamentalMatrix F y).det *
      ∑ p, ∑ q, (fundamentalMatrix F y)⁻¹ p q *
        fderiv ℝ (fun z ↦ fundamentalMatrix F z q p) y v := by
  have hg_d := (hF.contDiffOn_fundamentalMatrix.contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hval := DFunLike.congr_fun ((Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr
    (hF.fundamentalMatrix_posDef hy).det_pos.ne')).comp y hg_d.hasFDerivAt).fderiv v
  change fderiv ℝ (fun z ↦ (fundamentalMatrix F z).det) y v = (fundamentalMatrix F y).det *
    Matrix.trace ((fundamentalMatrix F y)⁻¹ * fderiv ℝ (fundamentalMatrix F) y v) at hval
  rw [hval, Matrix.trace]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [fderiv_g_apply_entry hF hy q p v]

private lemma fderiv_g_symm_13 {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (a b c : Fin n) :
    fderiv ℝ (fun z ↦ fundamentalMatrix F z b c) y (stdBasis a) =
      fderiv ℝ (fun z ↦ fundamentalMatrix F z b a) y (stdBasis c) := by
  rw [fderiv_g_entry hF hy b c (stdBasis a), fderiv_g_entry hF hy b a (stdBasis c)]
  have h1 := hF.cartanTensor_symm_13 hy (stdBasis a) (stdBasis b) (stdBasis c)
  simp only [cartanTensor_apply] at h1; linarith

private lemma trace_posDef_mul_symm_sq_eq {A H : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hH : H.IsSymm) :
    ∃ M Minv : Matrix (Fin n) (Fin n) ℝ, M * Minv = 1 ∧
      Matrix.trace (A * H * A * H) = ∑ i, ∑ j, (Mᵀ * H * M) i j ^ 2 := by
  let hHerm := hA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := fun i ↦ Real.sqrt (hHerm.eigenvalues i)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (d i)⁻¹
  have hD_sq : D * D = Matrix.diagonal hHerm.eigenvalues := by
    ext i j; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, d]
    split_ifs; exacts [Real.mul_self_sqrt (hA.eigenvalues_pos i).le, rfl]
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hD_mul : D * Dinv = 1 := by
    ext i j; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs; exacts [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne', rfl]
  have hA_eq : A = (U * D) * (U * D)ᵀ := by
    calc A = U * Matrix.diagonal hHerm.eigenvalues * Uᵀ := by
            simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_eq_transpose_of_trivial] using hHerm.spectral_theorem
      _ = (U * D) * (U * D)ᵀ := by
            rw [← hD_sq, Matrix.transpose_mul, show Dᵀ = D from Matrix.diagonal_transpose d]
            simp only [Matrix.mul_assoc]
  refine ⟨U * D, Dinv * Uᵀ, by
    calc (U * D) * (Dinv * Uᵀ) = U * (D * Dinv) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_mul, Matrix.mul_one, hU_mul], ?_⟩
  let S : Matrix (Fin n) (Fin n) ℝ := (U * D)ᵀ * H * (U * D)
  have hS_symm : Sᵀ = S := by
    simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]
  have h1 : Matrix.trace (A * H * A * H) = Matrix.trace (S * Sᵀ) := by
    rw [hS_symm, hA_eq]
    calc Matrix.trace ((U * D) * (U * D)ᵀ * H * ((U * D) * (U * D)ᵀ) * H)
        = Matrix.trace ((U * D) * (((U * D)ᵀ * H * (U * D)) * ((U * D)ᵀ * H))) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (S * S) := by rw [Matrix.trace_mul_comm]; simp only [S, Matrix.mul_assoc]
  rw [h1, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_apply, sq]

end Helpers

/-! ### 2. Engine 1: Ambient Hessian Divergence Rigidity -/

section HessianDivergenceRigidity

variable {n : ℕ}

private noncomputable def hessianMatrix (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ fderiv ℝ (fderiv ℝ u) y (stdBasis a) (stdBasis b)

private noncomputable def divergenceField (F u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (a : Fin n) : ℝ :=
  -(fundamentalMatrix F y).det * ∑ c, ∑ d, ∑ b, (fundamentalMatrix F y)⁻¹ a c *
    fderiv ℝ (fderiv ℝ u) y (stdBasis c) (stdBasis d) *
      (fundamentalMatrix F y)⁻¹ d b * fderiv ℝ u y (stdBasis b)

private lemma hessian_symm_entry {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 3 u ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (a b : Fin n) :
    fderiv ℝ (fderiv ℝ u) y (stdBasis a) (stdBasis b) =
      fderiv ℝ (fderiv ℝ u) y (stdBasis b) (stdBasis a) :=
  ((hu_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).isSymmSndFDerivAt
    (by norm_num)).eq (stdBasis a) (stdBasis b)

private lemma fderiv_hessian_symm_13 {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 3 u ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (a c d : Fin n) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ u) z (stdBasis c) (stdBasis d)) y (stdBasis a) =
      fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ u) z (stdBasis c) (stdBasis a)) y (stdBasis d) := by
  have hdu := hu_cd.fderiv_of_isOpen isOpen_compl_singleton (m := 2) (by norm_num)
  have h2_d := ((hdu.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by norm_num)).contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt one_ne_zero
  have h12 : ∀ p q r,
      fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ u) z (stdBasis q) (stdBasis r)) y (stdBasis p) =
        fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ u) z (stdBasis p) (stdBasis r)) y (stdBasis q) := by
    intro p q r
    have hev : ∀ s t, fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ u) z (stdBasis s) (stdBasis r)) y
        (stdBasis t) = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y (stdBasis t) (stdBasis s) (stdBasis r) :=
      fun s t ↦ DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ (stdBasis r)).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (stdBasis s))).hasFDerivAt.comp y h2_d.hasFDerivAt).fderiv (stdBasis t)
    rw [hev q p, hev p q]
    exact DFunLike.congr_fun (((hdu.contDiffAt (isOpen_compl_singleton.mem_nhds hy)
      ).isSymmSndFDerivAt (by simp)).eq (stdBasis p) (stdBasis q)) (stdBasis r)
  have h23 : ∀ p q r,
      fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ u) z (stdBasis p) (stdBasis q)) y (stdBasis r) =
        fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ u) z (stdBasis q) (stdBasis p)) y (stdBasis r) := by
    intro p q r
    refine DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq ?_) (stdBasis r)
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    exact hessian_symm_entry hu_cd hz p q
  rw [h23 c d a, h12 a d c, h23 a c d]

private lemma divergenceField_radial_orth {F u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F)
    (hu_cd : ContDiffOn ℝ 3 u ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _))
    (hu_hom : LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) u)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    ∑ a, divergenceField F u y a * fderiv ℝ F y (stdBasis a) = 0 := by
  have hginv_sym : ∀ a b, (fundamentalMatrix F y)⁻¹ a b = (fundamentalMatrix F y)⁻¹ b a := by
    have hT : (fundamentalMatrix F y)⁻¹ᵀ = (fundamentalMatrix F y)⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posDef_inv_iff.mpr (hF.fundamentalMatrix_posDef hy)).isHermitian.eq
    exact fun a b ↦ congrFun (congrFun hT b) a
  have hunit : IsUnit (fundamentalMatrix F y).det :=
    isUnit_iff_ne_zero.mpr (hF.fundamentalMatrix_posDef hy).det_pos.ne'
  have hsum_dF : ∀ c, ∑ a, (fundamentalMatrix F y)⁻¹ a c * fderiv ℝ F y (stdBasis a) =
      (F y)⁻¹ * y c := fun c ↦ by
    have hrow : ∀ a, F y * fderiv ℝ F y (stdBasis a) = ∑ p, fundamentalMatrix F y a p * y p := by
      intro a
      have hFd := (hF.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt
        (by simp)
      have hhalf : fderiv ℝ (halfSq F) y (stdBasis a) = F y * fderiv ℝ F y (stdBasis a) := by
        have h := DFunLike.congr_fun ((hFd.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).fderiv
          (stdBasis a)
        change fderiv ℝ (halfSq F) y (stdBasis a) = _ at h
        rw [h]; simp only [smul_apply, smul_eq_mul]; ring
      rw [← hhalf, ← hF.fundamentalTensor_apply_self_right hy (stdBasis a),
        congrArg (fun v ↦ fundamentalTensor F y (stdBasis a) v) (eq_sum_stdBasis y)]
      simp only [map_sum, map_smul, smul_eq_mul, fundamentalMatrix_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hmul : F y * ∑ a, (fundamentalMatrix F y)⁻¹ a c * fderiv ℝ F y (stdBasis a) = y c := by
      rw [Finset.mul_sum]
      have hrew : ∀ a, F y * ((fundamentalMatrix F y)⁻¹ a c * fderiv ℝ F y (stdBasis a)) =
          (fundamentalMatrix F y)⁻¹ c a * (F y * fderiv ℝ F y (stdBasis a)) := fun a ↦ by
        rw [hginv_sym a c]; ring
      simp_rw [hrew, hrow, Finset.mul_sum]; rw [Finset.sum_comm]
      have hin : ∀ p, ∑ a, (fundamentalMatrix F y)⁻¹ c a * (fundamentalMatrix F y a p * y p) =
          (1 : Matrix (Fin n) (Fin n) ℝ) c p * y p := fun p ↦ by
        simp_rw [← mul_assoc, ← Finset.sum_mul]; congr 1
        simpa only [Matrix.mul_apply] using congrFun (congrFun (Matrix.nonsing_inv_mul _ hunit) c) p
      simp only [hin, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (hF.pos_of_ne_zero hy).ne', one_mul]
  have hH_rad : ∀ d, ∑ c, y c * fderiv ℝ (fderiv ℝ u) y (stdBasis c) (stdBasis d) = 0 := fun d ↦ by
    have hdu := hu_cd.fderiv_of_isOpen isOpen_compl_singleton (m := 2) (by norm_num)
    have hdu_hom : LorentzFinsler.IsPosHomogeneousOn 0
        ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) (fderiv ℝ u) := by
      simpa only [sub_self] using hu_hom.fderiv isOpen_compl_singleton
        LorentzFinsler.isPosCone_compl_singleton_zero (hu_cd.differentiableOn (by norm_num))
    have hrad : fderiv ℝ (fderiv ℝ u) y y = 0 := by
      simpa only [zero_smul] using hdu_hom.fderiv_apply_self hy
        ((hdu.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by norm_num))
    have h1 : fderiv ℝ (fderiv ℝ u) y y (stdBasis d) = 0 := by rw [hrad]; rfl
    rw [← h1, congrArg (fun v ↦ fderiv ℝ (fderiv ℝ u) y v (stdBasis d)) (eq_sum_stdBasis y)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have h1 : ∑ a, divergenceField F u y a * fderiv ℝ F y (stdBasis a) =
      -(fundamentalMatrix F y).det * ∑ a, ∑ d, ∑ b, ∑ c,
        ((fundamentalMatrix F y)⁻¹ a c * fderiv ℝ F y (stdBasis a)) *
          (fderiv ℝ (fderiv ℝ u) y (stdBasis c) (stdBasis d) *
            ((fundamentalMatrix F y)⁻¹ d b * fderiv ℝ u y (stdBasis b))) := by
    dsimp only [divergenceField]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_assoc]; congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, neg_mul, neg_eq_zero, mul_eq_zero]; right
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ ↦ ?_; rw [Finset.sum_comm]
  have hin : ∀ c, ∑ a, ((fundamentalMatrix F y)⁻¹ a c * fderiv ℝ F y (stdBasis a)) *
      (fderiv ℝ (fderiv ℝ u) y (stdBasis c) (stdBasis d) *
        ((fundamentalMatrix F y)⁻¹ d b * fderiv ℝ u y (stdBasis b))) =
      (F y)⁻¹ * ((y c * fderiv ℝ (fderiv ℝ u) y (stdBasis c) (stdBasis d)) *
        ((fundamentalMatrix F y)⁻¹ d b * fderiv ℝ u y (stdBasis b))) := fun c ↦ by
    rw [← Finset.sum_mul, hsum_dF c]; ring
  simp_rw [hin, ← Finset.mul_sum, ← Finset.sum_mul, hH_rad d, zero_mul, mul_zero]

private lemma divergenceField_contDiffOn {F u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F)
    (hu_cd : ContDiffOn ℝ 3 u ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) (a : Fin n) :
    ContDiffOn ℝ 1 (fun y ↦ divergenceField F u y a)
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
  have hdet : ContDiffOn ℝ 1 (fun y ↦ (fundamentalMatrix F y).det) ({(0 : _)}ᶜ : Set _) :=
    ((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn
      hF.contDiffOn_fundamentalMatrix).of_le (by simp)
  have hgi : ∀ p q, ContDiffOn ℝ 1 (fun y ↦ (fundamentalMatrix F y)⁻¹ p q) ({(0 : _)}ᶜ : Set _) :=
    fun p q ↦ ((matrixEntryCLM p q).contDiff.comp_contDiffOn (contDiffOn_g_inv hF)).of_le (by simp)
  have hdu := hu_cd.fderiv_of_isOpen isOpen_compl_singleton (m := 2) (by norm_num)
  have h2u := hdu.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by norm_num)
  dsimp only [divergenceField]
  refine hdet.neg.mul (ContDiffOn.sum fun c _ ↦ ContDiffOn.sum fun d _ ↦ ContDiffOn.sum fun b _ ↦
    (((hgi a c).mul (((ContinuousLinearMap.apply ℝ ℝ (stdBasis d)).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (stdBasis c))).contDiff.comp_contDiffOn h2u)).mul (hgi d b)).mul
      (((ContinuousLinearMap.apply ℝ ℝ (stdBasis b)).contDiff.comp_contDiffOn hdu).of_le
        (by norm_num)))

private lemma sum_cancel_det_dginv {Ginv : Fin n → Fin n → ℝ} {dG : Fin n → Fin n → Fin n → ℝ}
    {T : Fin n → ℝ} (hdG_symm : ∀ a r s, dG a r s = dG s r a) :
    (∑ a, (∑ p, ∑ q, Ginv p q * dG a q p) * ∑ c, Ginv a c * T c) -
      ∑ a, ∑ c, (∑ r, ∑ s, Ginv a r * dG a r s * Ginv s c) * T c = 0 := by
  have h1 : ∀ c, ∑ a, ∑ p, ∑ q, Ginv p q * dG a q p * Ginv a c =
      ∑ a, ∑ r, ∑ s, Ginv a r * dG a r s * Ginv s c := fun c ↦
    (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun r _ ↦ by rw [hdG_symm a r s]).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
  have hL : ∑ a, (∑ p, ∑ q, Ginv p q * dG a q p) * ∑ c, Ginv a c * T c =
      ∑ c, (∑ a, ∑ p, ∑ q, Ginv p q * dG a q p * Ginv a c) * T c := by
    have hs : ∀ a, (∑ p, ∑ q, Ginv p q * dG a q p) * ∑ c, Ginv a c * T c =
        ∑ c, (∑ p, ∑ q, Ginv p q * dG a q p * Ginv a c) * T c := fun a ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hs]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hR : ∑ a, ∑ c, (∑ r, ∑ s, Ginv a r * dG a r s * Ginv s c) * T c =
      ∑ c, (∑ a, ∑ r, ∑ s, Ginv a r * dG a r s * Ginv s c) * T c :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm)
  rw [hL, hR, sub_eq_zero]; exact Finset.sum_congr rfl fun c _ ↦ by rw [h1 c]

private lemma sum_cancel_dH_dginv {Ginv H : Fin n → Fin n → ℝ} {dG : Fin n → Fin n → Fin n → ℝ}
    {du : Fin n → ℝ} (hdG_symm : ∀ a p q, dG a p q = dG q p a) :
    (∑ d, ∑ b, (∑ a, ∑ c, ∑ p, ∑ q, Ginv a p * dG d p q * Ginv q c * H c a) * (Ginv d b * du b)) -
      ∑ a, ∑ c, ∑ d, ∑ b, Ginv a c * H c d *
        (∑ p, ∑ q, Ginv d p * dG a p q * Ginv q b) * du b = 0 := by
  have hA : ∑ d, ∑ b, (∑ a, ∑ c, ∑ p, ∑ q, Ginv a p * dG d p q * Ginv q c * H c a) *
        (Ginv d b * du b) =
      ∑ d, ∑ b, ∑ a, ∑ c, ∑ p, ∑ q, Ginv a p * dG d p q * Ginv q c * H c a * Ginv d b * du b := by
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ :=
    fun a c d b p q ↦ Ginv d p * dG q p a * Ginv a c * H c d * Ginv q b * du b
  have hexp : ∑ a, ∑ c, ∑ d, ∑ b, Ginv a c * H c d *
        (∑ p, ∑ q, Ginv d p * dG a p q * Ginv q b) * du b =
      ∑ a, ∑ c, ∑ d, ∑ b, ∑ p, ∑ q, f a c d b p q := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      dsimp only [f]; rw [hdG_symm a p q]; ring
  have hB : ∑ a, ∑ c, ∑ d, ∑ b, ∑ p, ∑ q, f a c d b p q =
      ∑ q, ∑ b, ∑ d, ∑ c, ∑ p, ∑ a, f a c d b p q := by
    have hsw3 : ∀ {α} (g : Fin n → Fin n → Fin n → α) [AddCommMonoid α],
        ∑ x, ∑ y, ∑ z, g x y z = ∑ z, ∑ x, ∑ y, g x y z := fun _ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    calc ∑ a, ∑ c, ∑ d, ∑ b, ∑ p, ∑ q, f a c d b p q
        = ∑ a, ∑ c, ∑ d, ∑ q, ∑ b, ∑ p, f a c d b p q :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ hsw3 _
      _ = ∑ q, ∑ a, ∑ c, ∑ d, ∑ b, ∑ p, f a c d b p q :=
            (Finset.sum_congr rfl fun _ _ ↦ hsw3 _).trans Finset.sum_comm
      _ = ∑ q, ∑ b, ∑ a, ∑ c, ∑ d, ∑ p, f a c d b p q :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦ hsw3 _).trans
              Finset.sum_comm
      _ = ∑ q, ∑ b, ∑ d, ∑ c, ∑ a, ∑ p, f a c d b p q :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              (hsw3 _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hA, hexp, hB, sub_self]

private lemma divergenceField_div {F u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F)
    (hu_cd : ContDiffOn ℝ 3 u ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _))
    (htr : ∀ y ≠ 0, ∑ a, ∑ b, (fundamentalMatrix F y)⁻¹ a b *
      fderiv ℝ (fderiv ℝ u) y (stdBasis a) (stdBasis b) = 0)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    ∑ a, fderiv ℝ (fun z ↦ divergenceField F u z a) y (stdBasis a) =
      -(fundamentalMatrix F y).det * Matrix.trace ((fundamentalMatrix F y)⁻¹ *
        hessianMatrix u y * (fundamentalMatrix F y)⁻¹ * hessianMatrix u y) := by
  let g := fundamentalMatrix F
  let ginv := fun z a b ↦ (fundamentalMatrix F z)⁻¹ a b
  let H := fun z c d ↦ fderiv ℝ (fderiv ℝ u) z (stdBasis c) (stdBasis d)
  let du := fun z b ↦ fderiv ℝ u z (stdBasis b)
  let dg := fun a p q ↦ fderiv ℝ (fun z ↦ g z p q) y (stdBasis a)
  let dginv := fun a p q ↦ fderiv ℝ (fun z ↦ ginv z p q) y (stdBasis a)
  let dH := fun a c d ↦ fderiv ℝ (fun z ↦ H z c d) y (stdBasis a)
  have hdet_d : DifferentiableAt ℝ (fun z ↦ (g z).det) y :=
    (((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn
      hF.contDiffOn_fundamentalMatrix).contDiffAt
        (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hginv_d : ∀ p q, DifferentiableAt ℝ (fun z ↦ ginv z p q) y := fun p q ↦
    (((matrixEntryCLM p q).contDiff.comp_contDiffOn (contDiffOn_g_inv hF)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hdu_cd := hu_cd.fderiv_of_isOpen isOpen_compl_singleton (m := 2) (by norm_num)
  have h2u_cd := hdu_cd.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by norm_num)
  have hdu_d : ∀ b, DifferentiableAt ℝ (fun z ↦ du z b) y := fun b ↦
    (((ContinuousLinearMap.apply ℝ ℝ (stdBasis b)).contDiff.comp_contDiffOn hdu_cd).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by norm_num)
  have hH_d : ∀ c d, DifferentiableAt ℝ (fun z ↦ H z c d) y := fun c d ↦
    ((((ContinuousLinearMap.apply ℝ ℝ (stdBasis d)).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (stdBasis c))).contDiff.comp_contDiffOn h2u_cd).contDiffAt
          (isOpen_compl_singleton.mem_nhds hy)).differentiableAt one_ne_zero
  have hddu : ∀ a b, fderiv ℝ (fun z ↦ du z b) y (stdBasis a) = H y a b := fun a b ↦
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ (stdBasis b)).hasFDerivAt.comp y
      ((hdu_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt
        (by norm_num)).hasFDerivAt).fderiv (stdBasis a)
  have hW_deriv : ∀ a, fderiv ℝ (fun z ↦ divergenceField F u z a) y (stdBasis a) =
      -(fderiv ℝ (fun z ↦ (g z).det) y (stdBasis a) *
          ∑ c, ∑ d, ∑ b, ginv y a c * H y c d * ginv y d b * du y b) -
      (g y).det * ∑ c, ∑ d, ∑ b,
        (dginv a a c * H y c d * ginv y d b * du y b +
         ginv y a c * dH a c d * ginv y d b * du y b +
         ginv y a c * H y c d * dginv a d b * du y b +
         ginv y a c * H y c d * ginv y d b * H y a b) := fun a ↦ by
    have hsum := HasFDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun d (_ : d ∈ Finset.univ) ↦
        HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦
          (((hginv_d a c).hasFDerivAt.mul (hH_d c d).hasFDerivAt).mul
            (hginv_d d b).hasFDerivAt).mul (hdu_d b).hasFDerivAt
    have hval := DFunLike.congr_fun (hdet_d.hasFDerivAt.neg.mul hsum).fderiv (stdBasis a)
    change fderiv ℝ (fun z ↦ divergenceField F u z a) y (stdBasis a) = _ at hval
    rw [hval]
    simp only [add_apply, smul_apply, neg_apply, sum_apply, Pi.mul_apply, Pi.neg_apply,
      smul_eq_mul, hddu]
    have hsum_eq : ∑ c, ∑ d, ∑ b, (ginv y a c * H y c d * ginv y d b * H y a b +
          du y b * (ginv y a c * H y c d * dginv a d b +
            ginv y d b * (ginv y a c * dH a c d + H y c d * dginv a a c))) =
        ∑ c, ∑ d, ∑ b, (dginv a a c * H y c d * ginv y d b * du y b +
          ginv y a c * dH a c d * ginv y d b * du y b +
          ginv y a c * H y c d * dginv a d b * du y b +
          ginv y a c * H y c d * ginv y d b * H y a b) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    change -(g y).det * _ + _ * _ = _; rw [hsum_eq]; ring
  have hdG_symm : ∀ a p q, dg a p q = dg q p a := fderiv_g_symm_13 hF hy
  have hdginv_eq : ∀ a p q, dginv a p q = -∑ r, ∑ s, ginv y p r * dg a r s * ginv y s q :=
    fun a p q ↦ fderiv_g_inv_entry hF hy p q (stdBasis a)
  have hdet_eq : ∀ a, fderiv ℝ (fun z ↦ (g z).det) y (stdBasis a) =
      (g y).det * ∑ p, ∑ q, ginv y p q * dg a q p := fun a ↦ fderiv_g_det hF hy (stdBasis a)
  have hcancel1 :
      -(∑ a, fderiv ℝ (fun z ↦ (g z).det) y (stdBasis a) *
          ∑ c, ∑ d, ∑ b, ginv y a c * H y c d * ginv y d b * du y b) -
        (g y).det * ∑ a, ∑ c, ∑ d, ∑ b, dginv a a c * H y c d * ginv y d b * du y b = 0 := by
    let T : Fin n → ℝ := fun c ↦ ∑ d, ∑ b, H y c d * ginv y d b * du y b
    have hL : ∑ a, fderiv ℝ (fun z ↦ (g z).det) y (stdBasis a) *
          ∑ c, ∑ d, ∑ b, ginv y a c * H y c d * ginv y d b * du y b =
        (g y).det * ∑ a, (∑ p, ∑ q, ginv y p q * dg a q p) * ∑ c, ginv y a c * T c := by
      simp_rw [hdet_eq, mul_assoc, ← Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [T, Finset.mul_sum, mul_assoc]
    have hR : ∑ a, ∑ c, ∑ d, ∑ b, dginv a a c * H y c d * ginv y d b * du y b =
        -∑ a, ∑ c, (∑ r, ∑ s, ginv y a r * dg a r s * ginv y s c) * T c := by
      simp_rw [hdginv_eq, neg_mul, Finset.sum_neg_distrib]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp_rw [T, Finset.mul_sum, mul_assoc]
    rw [hL, hR]
    linear_combination -(g y).det *
      sum_cancel_det_dginv (Ginv := ginv y) (dG := dg) (T := T) hdG_symm
  have hcancel2 :
      (∑ a, ∑ c, ∑ d, ∑ b, ginv y a c * dH a c d * ginv y d b * du y b) +
        (∑ a, ∑ c, ∑ d, ∑ b, ginv y a c * H y c d * dginv a d b * du y b) = 0 := by
    have htr_deriv : ∀ d, ∑ a, ∑ c, ginv y a c * dH a c d =
        ∑ a, ∑ c, ∑ p, ∑ q, ginv y a p * dg d p q * ginv y q c * H y c a := fun d ↦ by
      have hev : (fun z ↦ ∑ a, ∑ c, ginv z a c * H z c a) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
        rw [← htr z hz]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
          dsimp only [ginv, H]; rw [hessian_symm_entry hu_cd hz c a]
      have h0 := DFunLike.congr_fun ((HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
        HasFDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦
          (hginv_d a c).hasFDerivAt.mul (hH_d c a).hasFDerivAt).fderiv.symm.trans
        (hev.fderiv_eq.trans (fderiv_const_apply _))) (stdBasis d)
      simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, zero_apply] at h0
      have hsp : (∑ a, ∑ c, ginv y a c * dH a c d) + (∑ a, ∑ c, dginv d a c * H y c a) = 0 := by
        rw [← h0, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hsym : dH a c d = fderiv ℝ (fun z ↦ H z c a) y (stdBasis d) :=
          fderiv_hessian_symm_13 hu_cd hy a c d
        rw [hsym]; dsimp only [dginv]; ring
      have hneg : ∑ a, ∑ c, ginv y a c * dH a c d = -(∑ a, ∑ c, dginv d a c * H y c a) := by
        linarith
      rw [hneg]; simp_rw [hdginv_eq, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.sum_mul]
    have hT3 : ∑ a, ∑ c, ∑ d, ∑ b, ginv y a c * dH a c d * ginv y d b * du y b =
        ∑ d, ∑ b, (∑ a, ∑ c, ∑ p, ∑ q, ginv y a p * dg d p q * ginv y q c * H y c a) *
          (ginv y d b * du y b) := by
      have hsw : ∑ a, ∑ c, ∑ d, ∑ b, ginv y a c * dH a c d * ginv y d b * du y b =
          ∑ d, ∑ b, (∑ a, ∑ c, ginv y a c * dH a c d) * (ginv y d b * du y b) := by
        calc ∑ a, ∑ c, ∑ d, ∑ b, ginv y a c * dH a c d * ginv y d b * du y b
            = ∑ d, ∑ a, ∑ c, ∑ b, ginv y a c * dH a c d * ginv y d b * du y b :=
                (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
          _ = ∑ d, ∑ b, ∑ a, ∑ c, ginv y a c * dH a c d * ginv y d b * du y b :=
                Finset.sum_congr rfl fun _ _ ↦
                  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                simp_rw [Finset.sum_mul, mul_assoc]
      rw [hsw]; exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [htr_deriv d]
    have hT4 : ∑ a, ∑ c, ∑ d, ∑ b, ginv y a c * H y c d * dginv a d b * du y b =
        -∑ a, ∑ c, ∑ d, ∑ b, ginv y a c * H y c d *
          (∑ p, ∑ q, ginv y d p * dg a p q * ginv y q b) * du y b := by
      simp_rw [hdginv_eq, mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [hT3, hT4, ← sub_eq_add_neg]
    exact sum_cancel_dH_dginv (Ginv := ginv y) (H := H y) (dG := dg) (du := du y) hdG_symm
  have htr_eq : ∑ a, ∑ c, ∑ d, ∑ b, ginv y a c * H y c d * ginv y d b * H y a b =
      Matrix.trace ((g y)⁻¹ * hessianMatrix u y * (g y)⁻¹ * hessianMatrix u y) := by
    rw [Matrix.trace]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul, hessianMatrix, Matrix.of_apply]
    exact ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          dsimp only [ginv, H]; rw [hessian_symm_entry hu_cd hy a b]))
  simp_rw [hW_deriv, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  linear_combination hcancel1 - (g y).det * hcancel2 - (g y).det * htr_eq

/-- **Ambient Hessian Divergence Rigidity (Vanishing Hessian).** Let `F : ℝⁿ → ℝ` be a Minkowski
norm on `EuclideanSpace ℝ (Fin n)` with `2 ≤ n`. If `u : ℝⁿ → ℝ` is `C³` and positively
`1`-homogeneous on `{0}ᶜ` and satisfies the `g(y)⁻¹`-weighted Hessian trace equation
`∑ a b, (fundamentalMatrix F y)⁻¹ a b * D²u(y)(e_a, e_b) = 0` at every `y ≠ 0`, then
`fderiv ℝ (fderiv ℝ u) y = 0` for every `y ≠ 0`. -/
theorem fderiv_fderiv_eq_zero_of_trace_fundamentalMatrix_inv_mul_hessian_eq_zero
    (hn : 2 ≤ n) {F u : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    (hu_cd : ContDiffOn ℝ 3 u ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _))
    (hu_hom : LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) u)
    (htr : ∀ y ≠ 0, ∑ a : Fin n, ∑ b : Fin n,
      (fundamentalMatrix F y)⁻¹ a b *
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) = 0)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    fderiv ℝ (fderiv ℝ u) y = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let eL : (Fin (m + 1) → ℝ) →L[ℝ] E :=
      (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toLinearMap.toContinuousLinearMap
    have heL_single : ∀ a : Fin (m + 1), eL (Pi.single a 1) = stdBasis a := fun a ↦ by
      ext k; simp [eL, stdBasis, EuclideanSpace.single]
    let χ : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    have hχ_lt1 : ∀ {t : ℝ}, t < 1 → χ t = 0 := fun ht ↦
      χ.zero_of_le_dist (by rw [Real.dist_eq, abs_of_neg (by linarith)]; norm_num [χ]; linarith)
    have hχ_gt2 : ∀ {t : ℝ}, 2 < t → χ t = 0 := fun ht ↦
      χ.zero_of_le_dist (by rw [Real.dist_eq, abs_of_pos (by linarith)]; norm_num [χ]; linarith)
    obtain ⟨c₁, _, hc₁, _, hbounds⟩ := hF.exists_norm_bounds
    let R : ℝ := 3 / c₁
    have hR_pos : 0 < R := div_pos (by norm_num) hc₁
    let Z : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun a x ↦
      if eL x = 0 then 0 else χ (F (eL x)) * divergenceField F u (eL x) a
    let ψ : (Fin (m + 1) → ℝ) → ℝ := fun x ↦
      if eL x = 0 then 0 else χ (F (eL x)) * (fundamentalMatrix F (eL x)).det *
        Matrix.trace ((fundamentalMatrix F (eL x))⁻¹ * hessianMatrix u (eL x) *
          (fundamentalMatrix F (eL x))⁻¹ * hessianMatrix u (eL x))
    have hZ_zero : ∀ a x, F (eL x) < 1 → Z a =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := fun a x hx ↦ by
      filter_upwards [(isOpen_lt (hF.continuous.comp eL.continuous) continuous_const).mem_nhds hx]
        with z (hz : F (eL z) < 1)
      dsimp only [Z]; split_ifs; exacts [rfl, by rw [hχ_lt1 hz, zero_mul]]
    have hψ_zero : ∀ x, F (eL x) < 1 → ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := fun x hx ↦ by
      filter_upwards [(isOpen_lt (hF.continuous.comp eL.continuous) continuous_const).mem_nhds hx]
        with z (hz : F (eL z) < 1)
      dsimp only [ψ]; split_ifs; exacts [rfl, by rw [hχ_lt1 hz, zero_mul, zero_mul]]
    have hZ_diff : ∀ x a, DifferentiableAt ℝ (Z a) x := fun x a ↦ by
      by_cases hx0 : eL x = 0
      · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
          (hZ_zero a x (by rw [hx0, hF.map_zero]; norm_num))
      · have hev : Z a =ᶠ[𝓝 x] fun z ↦ χ (F (eL z)) * divergenceField F u (eL z) a := by
          filter_upwards [(isOpen_compl_singleton.preimage eL.continuous).mem_nhds hx0] with z hz
          exact ite_eq_right (fun h ↦ absurd h hz)
        exact (((χ.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero _ |>.comp (eL x)
          ((hF.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hx0)).differentiableAt
            (by simp))).comp x eL.differentiableAt |>.mul
          ((((divergenceField_contDiffOn hF hu_cd a).contDiffAt
            (isOpen_compl_singleton.mem_nhds hx0)).differentiableAt one_ne_zero).comp x
              eL.differentiableAt)).congr_of_eventuallyEq hev
    have hdiv_eq : ∀ x, ∑ a : Fin (m + 1), fderiv ℝ (Z a) x (Pi.single a 1) = -ψ x := fun x ↦ by
      by_cases hx0 : eL x = 0
      · simp only [ψ, hx0, ↓reduceIte, neg_zero]
        exact Finset.sum_eq_zero fun a _ ↦ by
          rw [(hZ_zero a x (by rw [hx0, hF.map_zero]; norm_num)).fderiv_eq, fderiv_const_apply]; rfl
      · have hF_d := (hF.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hx0)
          ).differentiableAt (by simp)
        have hχF := (((χ.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero
          _).hasDerivAt.comp_hasFDerivAt (eL x) hF_d.hasFDerivAt).comp x eL.hasFDerivAt
        have hterm : ∀ a : Fin (m + 1), fderiv ℝ (Z a) x (Pi.single a 1) =
            deriv χ (F (eL x)) * (divergenceField F u (eL x) a * fderiv ℝ F (eL x) (stdBasis a)) +
            χ (F (eL x)) * fderiv ℝ (fun w ↦ divergenceField F u w a) (eL x) (stdBasis a) := by
          intro a
          have hev : Z a =ᶠ[𝓝 x] fun z ↦ χ (F (eL z)) * divergenceField F u (eL z) a := by
            filter_upwards [(isOpen_compl_singleton.preimage eL.continuous).mem_nhds hx0] with z hz
            exact ite_eq_right (fun h ↦ absurd h hz)
          have hW_d := ((divergenceField_contDiffOn hF hu_cd a).contDiffAt
            (isOpen_compl_singleton.mem_nhds hx0)).differentiableAt one_ne_zero
          have h1 := DFunLike.congr_fun
            (hev.fderiv_eq.trans (hχF.mul (hW_d.hasFDerivAt.comp x eL.hasFDerivAt)).fderiv)
            (Pi.single a 1)
          rw [h1]; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            Function.comp_apply, smul_eq_mul, heL_single]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
          divergenceField_radial_orth hF hu_cd hu_hom hx0, mul_zero, zero_add,
          divergenceField_div hF hu_cd htr hx0]
        dsimp only [ψ]; simp only [hx0, ↓reduceIte]; ring
    have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun x ↦ by
      by_cases hx0 : eL x = 0
      · exact continuousAt_const.congr (hψ_zero x (by rw [hx0, hF.map_zero]; norm_num)).symm
      · have hev : ψ =ᶠ[𝓝 x] fun z ↦ χ (F (eL z)) * (fundamentalMatrix F (eL z)).det *
            Matrix.trace ((fundamentalMatrix F (eL z))⁻¹ * hessianMatrix u (eL z) *
              (fundamentalMatrix F (eL z))⁻¹ * hessianMatrix u (eL z)) := by
          filter_upwards [(isOpen_compl_singleton.preimage eL.continuous).mem_nhds hx0] with z hz
          exact ite_eq_right (fun h ↦ absurd h hz)
        have h2u := (hu_cd.fderiv_of_isOpen isOpen_compl_singleton (m := 2) (by norm_num)
          ).fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by norm_num)
        have hH_c : ContinuousAt (fun z ↦ hessianMatrix u (eL z)) x :=
          ((contDiffOn_matrix_of_entries fun a b ↦
            ((ContinuousLinearMap.apply ℝ ℝ (stdBasis b)).comp
              (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (stdBasis a))).contDiff.comp_contDiffOn
                h2u).continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hx0)).comp
            eL.continuous.continuousAt
        have hgi_c := ((contDiffOn_g_inv hF).continuousOn.continuousAt
          (isOpen_compl_singleton.mem_nhds hx0)).comp eL.continuous.continuousAt
        exact (((χ.continuous.continuousAt.comp (hF.continuous.continuousAt.comp
            eL.continuous.continuousAt)).mul
          ((((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin (m + 1)) (r := ∞)).comp_contDiffOn
            hF.contDiffOn_fundamentalMatrix).continuousOn.continuousAt
              (isOpen_compl_singleton.mem_nhds hx0)).comp eL.continuous.continuousAt)).mul
          (continuous_id.matrix_trace.continuousAt.comp
            (((hgi_c.mul hH_c).mul hgi_c).mul hH_c))).congr hev.symm
    have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x ↦ by
      dsimp only [ψ]; split_ifs with hx0
      · exact le_rfl
      · have hH_sym : (hessianMatrix u (eL x)).IsSymm := by
          ext a b; simp [hessianMatrix, hessian_symm_entry hu_cd hx0 b a]
        obtain ⟨_, _, _, htr_sq⟩ := trace_posDef_mul_symm_sq_eq
          (Matrix.posDef_inv_iff.mpr (hF.fundamentalMatrix_posDef hx0)) hH_sym
        exact mul_nonneg (mul_nonneg χ.nonneg (hF.fundamentalMatrix_posDef hx0).det_pos.le)
          (htr_sq ▸ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    let lo : Fin (m + 1) → ℝ := fun _ ↦ -R
    let hi : Fin (m + 1) → ℝ := fun _ ↦ R
    have hZ_bdry : ∀ i x, (x i = R ∨ x i = -R) → Z i x = 0 := fun i x hxi ↦ by
      have hnorm_ge : R ≤ ‖eL x‖ := by
        have h1 : ‖(eL x) i‖ ≤ ‖eL x‖ := PiLp.norm_apply_le (eL x) i
        have h2 : ‖(eL x) i‖ = R := by
          rcases hxi with h | h <;> simp [eL, h, abs_of_pos hR_pos]
        linarith
      have hF_gt2 : 2 < F (eL x) := by
        have := (hbounds (eL x)).1; have := mul_div_cancel₀ (3 : ℝ) hc₁.ne'; nlinarith
      dsimp only [Z]; split_ifs; exacts [rfl, by rw [hχ_gt2 hF_gt2, zero_mul]]
    have hdiv_thm := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' lo hi
      (fun _ ↦ by linarith) Z (fun a x ↦ fderiv ℝ (Z a) x) ∅ countable_empty
      (fun a ↦ (continuous_iff_continuousAt.mpr fun x ↦ (hZ_diff x a).continuousAt).continuousOn)
      (fun x _ a ↦ (hZ_diff x a).hasFDerivAt)
      (by rw [show (fun x ↦ ∑ a : Fin (m + 1), fderiv ℝ (Z a) x (Pi.single a 1)) = fun x ↦ -ψ x
            from funext hdiv_eq]; exact hψ_cont.neg.continuousOn.integrableOn_Icc)
    have hrhs0 : ∑ i : Fin (m + 1),
        ((∫ x in Set.Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove), Z i (i.insertNth (hi i) x)) -
          ∫ x in Set.Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove), Z i (i.insertNth (lo i) x)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp [fun x ↦ hZ_bdry i (i.insertNth (hi i) x) (Or.inl (by simp [hi])),
          fun x ↦ hZ_bdry i (i.insertNth (lo i) x) (Or.inr (by simp [lo]))]
    have hae0 : ψ =ᵐ[volume.restrict (Set.Icc lo hi)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hψ_nonneg)
        hψ_cont.continuousOn.integrableOn_Icc).mp (by
          rw [hrhs0, show (fun x ↦ ∑ a : Fin (m + 1), fderiv ℝ (Z a) x (Pi.single a 1)) =
            fun x ↦ -ψ x from funext hdiv_eq, integral_neg] at hdiv_thm; linarith)
    let t : ℝ := (3 / 2 : ℝ) / F y
    have ht_pos : 0 < t := div_pos (by norm_num) (hF.pos_of_ne_zero hy)
    let z : E := t • y
    have hz_ne : z ≠ 0 := smul_ne_zero ht_pos.ne' hy
    have hFz : F z = 3 / 2 := by
      rw [hF.smul_pos ht_pos y, div_mul_cancel₀ _ (hF.pos_of_ne_zero hy).ne']
    have hz_norm : ‖z‖ < R := by
      have h1 := (hbounds z).1; rw [hFz] at h1
      have h2 := mul_div_cancel₀ (3 : ℝ) hc₁.ne'; nlinarith
    have hψz : ψ z.ofLp = 0 := by
      by_contra hne
      have hU_open : IsOpen ({x : Fin (m + 1) → ℝ | 0 < ψ x} ∩
          Set.pi Set.univ fun i : Fin (m + 1) ↦ Set.Ioo (lo i) (hi i)) :=
        (isOpen_lt continuous_const hψ_cont).inter
          (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
      have hz_int : z.ofLp ∈ Set.pi Set.univ fun i : Fin (m + 1) ↦ Set.Ioo (lo i) (hi i) :=
        fun i _ ↦ abs_lt.mp (lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i) hz_norm)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open z.ofLp
        ⟨lt_of_le_of_ne (hψ_nonneg z.ofLp) (Ne.symm hne), hz_int⟩
      have hsub : Metric.ball z.ofLp r ⊆ {x | ¬(x ∈ Set.Icc lo hi → ψ x = 0)} := fun x hx hm ↦
        (hr_sub hx).1.ne' (hm ⟨fun i ↦ ((hr_sub hx).2 i (Set.mem_univ i)).1.le,
          fun i ↦ ((hr_sub hx).2 i (Set.mem_univ i)).2.le⟩)
      exact (Metric.measure_ball_pos volume z.ofLp hr_pos).ne'
        (measure_mono_null hsub ((ae_restrict_iff' measurableSet_Icc).mp hae0))
    have htr_z : Matrix.trace ((fundamentalMatrix F z)⁻¹ * hessianMatrix u z *
        (fundamentalMatrix F z)⁻¹ * hessianMatrix u z) = 0 := by
      dsimp only [ψ] at hψz
      rw [show eL z.ofLp = z from WithLp.toLp_ofLp 2 z,
        ite_eq_right (fun h ↦ absurd hz_ne (not_not.mpr h))] at hψz
      exact (mul_eq_zero.mp hψz).resolve_left (mul_pos
        (by rw [hFz, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]; norm_num)
        (hF.fundamentalMatrix_posDef hz_ne).det_pos).ne'
    have hHz : hessianMatrix u z = 0 := by
      have hH_sym : (hessianMatrix u z).IsSymm := by
        ext a b; simp [hessianMatrix, hessian_symm_entry hu_cd hz_ne b a]
      obtain ⟨M, Minv, hM_mul, htr_eq⟩ := trace_posDef_mul_symm_sq_eq
        (Matrix.posDef_inv_iff.mpr (hF.fundamentalMatrix_posDef hz_ne)) hH_sym
      rw [htr_eq] at htr_z
      have hS0 : Mᵀ * hessianMatrix u z * M = 0 := by
        ext i j
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ sq_nonneg ((Mᵀ * hessianMatrix u z * M) a b)).mp htr_z i
            (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          sq_nonneg ((Mᵀ * hessianMatrix u z * M) i b)).mp hi j (Finset.mem_univ j))
      have hMT : Minvᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hM_mul, Matrix.transpose_one]
      calc hessianMatrix u z = (Minvᵀ * Mᵀ) * hessianMatrix u z * (M * Minv) := by
              rw [hMT, hM_mul, Matrix.one_mul, Matrix.mul_one]
        _ = Minvᵀ * (Mᵀ * hessianMatrix u z * M) * Minv := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hS0, Matrix.mul_zero, Matrix.zero_mul]
    have hD2z : fderiv ℝ (fderiv ℝ u) z = 0 := by
      ext v w; rw [zero_apply, zero_apply, eq_sum_stdBasis v, eq_sum_stdBasis w]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun a _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hba : fderiv ℝ (fderiv ℝ u) z (stdBasis b) (stdBasis a) = 0 := by
        simpa [hessianMatrix] using congrFun (congrFun hHz b) a
      rw [hba, mul_zero, mul_zero]
    have hdu_hom : LorentzFinsler.IsPosHomogeneousOn 0 ({(0 : E)}ᶜ : Set _) (fderiv ℝ u) := by
      simpa only [sub_self] using hu_hom.fderiv isOpen_compl_singleton
        LorentzFinsler.isPosCone_compl_singleton_zero (hu_cd.differentiableOn (by norm_num))
    have h2u_hom : LorentzFinsler.IsPosHomogeneousOn (-1) ({(0 : E)}ᶜ : Set _)
        (fderiv ℝ (fderiv ℝ u)) := by
      simpa only [zero_sub] using hdu_hom.fderiv isOpen_compl_singleton
        LorentzFinsler.isPosCone_compl_singleton_zero
        ((hu_cd.fderiv_of_isOpen isOpen_compl_singleton (m := 2) (by norm_num)).differentiableOn
          (by norm_num))
    have hscale := h2u_hom hy ht_pos
    rw [show t • y = z from rfl, hD2z, Real.rpow_neg_one] at hscale
    exact (smul_eq_zero.mp hscale.symm).resolve_left (inv_ne_zero ht_pos.ne')

/-- **Ambient Hessian Divergence Rigidity (Global Linearity).** Let `F : ℝⁿ → ℝ` be a Minkowski
norm on `EuclideanSpace ℝ (Fin n)` with `2 ≤ n`. Any `C³` positively `1`-homogeneous function
`u : ℝⁿ → ℝ` on `{0}ᶜ` satisfying the `g(y)⁻¹`-weighted Hessian trace equation
`∑ a b, (fundamentalMatrix F y)⁻¹ a b * D²u(y)(e_a, e_b) = 0` for all `y ≠ 0` agrees on `{0}ᶜ`
with a unique continuous linear functional `L : ℝⁿ →L[ℝ] ℝ`. -/
theorem exists_linear_of_posHomogeneous_trace_hessian_eq_zero
    (hn : 2 ≤ n) {F u : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    (hu_cd : ContDiffOn ℝ 3 u ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _))
    (hu_hom : LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) u)
    (htr : ∀ y ≠ 0, ∑ a : Fin n, ∑ b : Fin n,
      (fundamentalMatrix F y)⁻¹ a b *
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) = 0) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ∀ y ≠ 0, u y = L y := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < n)
  obtain ⟨L, hL⟩ := isOpen_compl_singleton.exists_is_const_of_fderiv_eq_zero
    (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected
    ((hu_cd.fderiv_of_isOpen isOpen_compl_singleton (m := 2) (by norm_num)).differentiableOn
      (by norm_num))
    fun y hy ↦ fderiv_fderiv_eq_zero_of_trace_fundamentalMatrix_inv_mul_hessian_eq_zero
      hn hF hu_cd hu_hom htr hy
  refine ⟨L, fun y hy ↦ ?_⟩
  have heuler := hu_hom.fderiv_apply_self_real hy
    ((hu_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by norm_num))
  rw [one_mul, hL y hy] at heuler; exact heuler.symm

end HessianDivergenceRigidity

/-! ### 3. Koszul Identity and Conformal–Cartan $1$-Form Rigidity -/

section ConformalCartanRigidity

variable {n : ℕ}

private lemma fundamentalTensor_pullback_eq_of_conformalTensor_eq
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hF₁ : IsMinkowskiNorm F₁) (hF₂ : IsMinkowskiNorm F₂)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hnorm : ∀ y ≠ 0, F₂ (f y) = F₁ y)
    (hconf : ∀ y ≠ 0, ∀ u v, conformalTensor F₂ (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) =
      conformalTensor F₁ y u v)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    f y ≠ 0 ∧
    (∀ u v, fundamentalTensor F₂ (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) =
      fundamentalTensor F₁ y u v) ∧
    Function.Bijective (fderiv ℝ f y) := by
  have hF1_pos := hF₁.pos_of_ne_zero hy
  have hfy_ne : f y ≠ 0 := fun h0 ↦ by
    have := hnorm y hy; rw [h0, hF₂.map_zero] at this; linarith
  have hpull : ∀ u v, fundamentalTensor F₂ (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) =
      fundamentalTensor F₁ y u v := fun u v ↦ by
    have h1 := hconf y hy u v; simp only [conformalTensor_apply, hnorm y hy] at h1
    have h2 := congrArg (F₁ y ^ 2 * ·) h1
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hF1_pos).ne', one_mul,
      one_mul] at h2
    exact h2
  have hinj : Function.Injective (fderiv ℝ f y) := by
    rw [injective_iff_map_eq_zero]; intro v hv; by_contra hv0
    have hpos := hF₁.fundamentalTensor_pos hy hv0
    have h0 := hpull v v; rw [hv, map_zero] at h0; linarith
  exact ⟨hfy_ne, hpull, hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Koszul Second-Derivative Identity for Conformal Pullbacks.** Let `F₁, F₂` be Minkowski norms
on `ℝⁿ` and `f : ℝⁿ → ℝⁿ` be `C²` on `{0}ᶜ` preserving norms (`F₂ (f y) = F₁ y`) and pulling back
`conformalTensor F₂` to `conformalTensor F₁`. Then at every `y ≠ 0`,
`g₂(f y)(D²f(y)(u, w), Df(y)(v)) = C₁(y)(u, v, w) - C₂(f y)(Df(y) u, Df(y) v, Df(y) w)`. -/
theorem fundamentalTensor_fderiv_fderiv_eq_cartan_sub
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hF₁ : IsMinkowskiNorm F₁) (hF₂ : IsMinkowskiNorm F₂)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cd : ContDiffOn ℝ 2 f ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _))
    (hnorm : ∀ y ≠ 0, F₂ (f y) = F₁ y)
    (hconf : ∀ y ≠ 0, ∀ u v, conformalTensor F₂ (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) =
      conformalTensor F₁ y u v)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (u v w : EuclideanSpace ℝ (Fin n)) :
    fundamentalTensor F₂ (f y) (fderiv ℝ (fderiv ℝ f) y u w) (fderiv ℝ f y v) =
      cartanTensor F₁ y u v w -
        cartanTensor F₂ (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) (fderiv ℝ f y w) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨hfy_ne, _, _⟩ :=
    fundamentalTensor_pullback_eq_of_conformalTensor_eq hF₁ hF₂ hnorm hconf hy
  have hf2 := hf_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hy)
  have hg1_d := (hF₁.contDiffOn_fundamentalTensor.contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hg2_d := (hF₂.contDiffOn_fundamentalTensor.contDiffAt
    (isOpen_compl_singleton.mem_nhds hfy_ne)).differentiableAt (by simp)
  have hdiff_eq : ∀ a b c : E,
      2 * cartanTensor F₂ (f y) (fderiv ℝ f y a) (fderiv ℝ f y b) (fderiv ℝ f y c) +
      fundamentalTensor F₂ (f y) (fderiv ℝ (fderiv ℝ f) y a b) (fderiv ℝ f y c) +
      fundamentalTensor F₂ (f y) (fderiv ℝ f y b) (fderiv ℝ (fderiv ℝ f) y a c) =
      2 * cartanTensor F₁ y a b c := fun a b c ↦ by
    have hev : (fun z ↦ fundamentalTensor F₂ (f z) (fderiv ℝ f z b) (fderiv ℝ f z c)) =ᶠ[𝓝 y]
        fun z ↦ fundamentalTensor F₁ z b c := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
      exact (fundamentalTensor_pullback_eq_of_conformalTensor_eq hF₁ hF₂ hnorm hconf hz).2.1 b c
    have hdf1 := (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hBf : HasFDerivAt (fun z ↦ fundamentalTensor F₂ (f z))
        ((fderiv ℝ (fundamentalTensor F₂) (f y)).comp (fderiv ℝ f y)) y :=
      hg2_d.hasFDerivAt.comp y (hf2.differentiableAt (by norm_num)).hasFDerivAt
    have hb : HasFDerivAt (fun z ↦ fderiv ℝ f z b)
        ((ContinuousLinearMap.apply ℝ E b).comp (fderiv ℝ (fderiv ℝ f) y)) y :=
      (ContinuousLinearMap.apply ℝ E b).hasFDerivAt.comp y hdf1.hasFDerivAt
    have hc : HasFDerivAt (fun z ↦ fderiv ℝ f z c)
        ((ContinuousLinearMap.apply ℝ E c).comp (fderiv ℝ (fderiv ℝ f) y)) y :=
      (ContinuousLinearMap.apply ℝ E c).hasFDerivAt.comp y hdf1.hasFDerivAt
    have hL := DFunLike.congr_fun ((hBf.clm_apply hb).clm_apply hc).fderiv a
    have hR : fderiv ℝ (fun z ↦ fundamentalTensor F₁ z b c) y a =
        fderiv ℝ (fundamentalTensor F₁) y a b c :=
      DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ c).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) b)).hasFDerivAt.comp y hg1_d.hasFDerivAt).fderiv a
    rw [hev.fderiv_eq, hR] at hL
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.apply_apply, cartanTensor_apply] at hL ⊢
    linarith
  have h1 := hdiff_eq u v w; have h2 := hdiff_eq w v u; have h3 := hdiff_eq v u w
  have hs_d2 : ∀ a b, fderiv ℝ (fderiv ℝ f) y a b = fderiv ℝ (fderiv ℝ f) y b a :=
    fun a b ↦ (hf2.isSymmSndFDerivAt (by simp)).eq a b
  have hs_g2 := hF₂.fundamentalTensor_symm hfy_ne
  have hc1_12 := hF₁.cartanTensor_symm_12 hy u v w
  have hc1_13 := hF₁.cartanTensor_symm_13 hy u v w
  have hc2_12 := hF₂.cartanTensor_symm_12 hfy_ne (fderiv ℝ f y u) (fderiv ℝ f y v) (fderiv ℝ f y w)
  have hc2_13 := hF₂.cartanTensor_symm_13 hfy_ne (fderiv ℝ f y u) (fderiv ℝ f y v) (fderiv ℝ f y w)
  rw [hs_g2 (fderiv ℝ f y v) (fderiv ℝ (fderiv ℝ f) y u w)] at h1
  rw [hs_d2 w u, hs_d2 w v, hs_g2 (fderiv ℝ f y v) (fderiv ℝ (fderiv ℝ f) y u w)] at h2
  rw [hs_d2 v u, hs_g2 (fderiv ℝ f y u) (fderiv ℝ (fderiv ℝ f) y v w)] at h3
  linarith

private lemma trace_cartanTensor_eq_cartanOneForm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ a, ∑ b, (fundamentalMatrix F y)⁻¹ a b * cartanTensor F y (stdBasis a) v (stdBasis b) =
      cartanOneForm F y v := by
  rw [hF.cartanOneForm_apply_eq_trace hy v, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [fderiv_g_apply_entry hF hy b a v, fderiv_g_entry hF hy b a v]
  have h1 := hF.cartanTensor_symm_12 hy (stdBasis a) v (stdBasis b)
  have h2 := hF.cartanTensor_symm_23 hy v (stdBasis a) (stdBasis b)
  simp only [cartanTensor_apply] at h1 h2 ⊢; rw [h1, h2]; ring

private lemma trace_cartanTensor_pullback_eq_cartanOneForm
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hF₁ : IsMinkowskiNorm F₁) (hF₂ : IsMinkowskiNorm F₂)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hnorm : ∀ y ≠ 0, F₂ (f y) = F₁ y)
    (hconf : ∀ y ≠ 0, ∀ u v, conformalTensor F₂ (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) =
      conformalTensor F₁ y u v)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ a, ∑ b, (fundamentalMatrix F₁ y)⁻¹ a b * cartanTensor F₂ (f y)
        (fderiv ℝ f y (stdBasis a)) (fderiv ℝ f y v) (fderiv ℝ f y (stdBasis b)) =
      cartanOneForm F₂ (f y) (fderiv ℝ f y v) := by
  obtain ⟨hfy_ne, hpull, _⟩ :=
    fundamentalTensor_pullback_eq_of_conformalTensor_eq hF₁ hF₂ hnorm hconf hy
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ fderiv ℝ f y (stdBasis j) i
  have hJ_pull : Jᵀ * fundamentalMatrix F₂ (f y) * J = fundamentalMatrix F₁ y := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply,
      fundamentalMatrix_apply]
    rw [← hpull (stdBasis a) (stdBasis b),
      congrArg (fun u ↦ fundamentalTensor F₂ (f y) u (fderiv ℝ f y (stdBasis b)))
        (eq_sum_stdBasis (fderiv ℝ f y (stdBasis a)))]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    have hin : ∀ p, fundamentalTensor F₂ (f y) (stdBasis p) (fderiv ℝ f y (stdBasis b)) =
        ∑ q, fundamentalTensor F₂ (f y) (stdBasis p) (stdBasis q) *
          fderiv ℝ f y (stdBasis b) q := fun p ↦ by
      rw [congrArg (fun w ↦ fundamentalTensor F₂ (f y) (stdBasis p) w)
        (eq_sum_stdBasis (fderiv ℝ f y (stdBasis b)))]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [hin, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdet1 : IsUnit (fundamentalMatrix F₁ y).det :=
    isUnit_iff_ne_zero.mpr (hF₁.fundamentalMatrix_posDef hy).det_pos.ne'
  have hdet2 : IsUnit (fundamentalMatrix F₂ (f y)).det :=
    isUnit_iff_ne_zero.mpr (hF₂.fundamentalMatrix_posDef hfy_ne).det_pos.ne'
  have hJ_det : IsUnit J.det := by
    have h1 := congrArg Matrix.det hJ_pull
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, zero_mul, zero_mul] at h1; exact (isUnit_iff_ne_zero.mp hdet1) h1.symm
  have hJinv : J * (fundamentalMatrix F₁ y)⁻¹ * Jᵀ = (fundamentalMatrix F₂ (f y))⁻¹ := by
    have hmul : (J * (fundamentalMatrix F₁ y)⁻¹ * Jᵀ) * fundamentalMatrix F₂ (f y) = 1 := by
      have h1 : (fundamentalMatrix F₁ y)⁻¹ * (Jᵀ * fundamentalMatrix F₂ (f y) * J) = 1 := by
        rw [hJ_pull]; exact Matrix.nonsing_inv_mul _ hdet1
      calc (J * (fundamentalMatrix F₁ y)⁻¹ * Jᵀ) * fundamentalMatrix F₂ (f y)
          = (J * ((fundamentalMatrix F₁ y)⁻¹ * (Jᵀ * fundamentalMatrix F₂ (f y) * J))) * J⁻¹ := by
              simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJ_det, Matrix.mul_one]
        _ = 1 := by rw [h1, Matrix.mul_one, Matrix.mul_nonsing_inv J hJ_det]
    calc J * (fundamentalMatrix F₁ y)⁻¹ * Jᵀ
        = ((J * (fundamentalMatrix F₁ y)⁻¹ * Jᵀ) * fundamentalMatrix F₂ (f y)) *
            (fundamentalMatrix F₂ (f y))⁻¹ := by
              simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet2, Matrix.mul_one]
      _ = (fundamentalMatrix F₂ (f y))⁻¹ := by rw [hmul, Matrix.one_mul]
  rw [← trace_cartanTensor_eq_cartanOneForm hF₂ hfy_ne (fderiv ℝ f y v)]
  have hexp : ∀ a b, cartanTensor F₂ (f y) (fderiv ℝ f y (stdBasis a)) (fderiv ℝ f y v)
        (fderiv ℝ f y (stdBasis b)) =
      ∑ p, ∑ q, J p a * J q b * cartanTensor F₂ (f y) (stdBasis p) (fderiv ℝ f y v) (stdBasis q) :=
    fun a b ↦ by
      rw [congrArg (fun u ↦ cartanTensor F₂ (f y) u (fderiv ℝ f y v) (fderiv ℝ f y (stdBasis b)))
        (eq_sum_stdBasis (fderiv ℝ f y (stdBasis a)))]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [congrArg (fun w ↦ cartanTensor F₂ (f y) (stdBasis p) (fderiv ℝ f y v) w)
        (eq_sum_stdBasis (fderiv ℝ f y (stdBasis b)))]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [J, Matrix.of_apply]; ring
  simp_rw [hexp, Finset.mul_sum]
  calc ∑ a, ∑ b, ∑ p, ∑ q, (fundamentalMatrix F₁ y)⁻¹ a b *
          (J p a * J q b * cartanTensor F₂ (f y) (stdBasis p) (fderiv ℝ f y v) (stdBasis q))
      = ∑ p, ∑ q, ∑ a, ∑ b, (J p a * (fundamentalMatrix F₁ y)⁻¹ a b * J q b) *
          cartanTensor F₂ (f y) (stdBasis p) (fderiv ℝ f y v) (stdBasis q) :=
          (((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
              (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by ring))
    _ = ∑ p, ∑ q, (fundamentalMatrix F₂ (f y))⁻¹ p q *
          cartanTensor F₂ (f y) (stdBasis p) (fderiv ℝ f y v) (stdBasis q) :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
            simp_rw [← Finset.sum_mul]; congr 1
            rw [← congrFun (congrFun hJinv p) q, Matrix.mul_apply]
            simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]

/-- **General-$n$ Conformal–Cartan $1$-Form Equivalence Theorem.** Let `2 ≤ n` and let
`F₁, F₂` be Minkowski norms on `EuclideanSpace ℝ (Fin n)`. A `C³` positively `1`-homogeneous map
`f : ℝⁿ → ℝⁿ` on `{0}ᶜ` satisfying `F₂ (f y) = F₁ y` pulls back `(conformalTensor F₂,
cartanOneForm F₂)` to `(conformalTensor F₁, cartanOneForm F₁)` if and only if `f` agrees on `{0}ᶜ`
with a continuous linear equivalence `L : ℝⁿ ≃L[ℝ] ℝⁿ` satisfying `F₂ (L y) = F₁ y` for all `y`. -/
theorem exists_linearEquiv_iff_conformalTensor_and_cartanOneForm_pullback_eq
    (hn : 2 ≤ n) {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF₁ : IsMinkowskiNorm F₁) (hF₂ : IsMinkowskiNorm F₂)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cd : ContDiffOn ℝ 3 f ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _))
    (hf_hom : LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) f)
    (hnorm : ∀ y ≠ 0, F₂ (f y) = F₁ y) :
    ((∀ y ≠ 0, ∀ u v, conformalTensor F₂ (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) =
        conformalTensor F₁ y u v) ∧
     (∀ y ≠ 0, ∀ u, cartanOneForm F₂ (f y) (fderiv ℝ f y u) = cartanOneForm F₁ y u)) ↔
    ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ y ≠ 0, f y = L y) ∧ (∀ y, F₂ (L y) = F₁ y) := by
  constructor
  · rintro ⟨hconf, hcartan⟩
    have hf2_cd : ContDiffOn ℝ 2 f ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) :=
      hf_cd.of_le (by norm_num)
    have htr_vec : ∀ y ≠ 0, ∑ a, ∑ b, (fundamentalMatrix F₁ y)⁻¹ a b •
        fderiv ℝ (fderiv ℝ f) y (stdBasis a) (stdBasis b) = 0 := fun y hy ↦ by
      obtain ⟨hfy_ne, _, hbij⟩ :=
        fundamentalTensor_pullback_eq_of_conformalTensor_eq hF₁ hF₂ hnorm hconf hy
      set S := ∑ a, ∑ b, (fundamentalMatrix F₁ y)⁻¹ a b •
        fderiv ℝ (fderiv ℝ f) y (stdBasis a) (stdBasis b)
      by_contra hS0
      have hpos := hF₂.fundamentalTensor_pos hfy_ne hS0
      obtain ⟨v, hv⟩ := hbij.2 S
      have hzero : fundamentalTensor F₂ (f y) S (fderiv ℝ f y v) = 0 := by
        simp only [S, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
        have hterm : ∀ a b, (fundamentalMatrix F₁ y)⁻¹ a b * fundamentalTensor F₂ (f y)
              (fderiv ℝ (fderiv ℝ f) y (stdBasis a) (stdBasis b)) (fderiv ℝ f y v) =
            (fundamentalMatrix F₁ y)⁻¹ a b * cartanTensor F₁ y (stdBasis a) v (stdBasis b) -
            (fundamentalMatrix F₁ y)⁻¹ a b * cartanTensor F₂ (f y) (fderiv ℝ f y (stdBasis a))
              (fderiv ℝ f y v) (fderiv ℝ f y (stdBasis b)) := fun a b ↦ by
          rw [fundamentalTensor_fderiv_fderiv_eq_cartan_sub hF₁ hF₂ hf2_cd hnorm hconf hy
            (stdBasis a) v (stdBasis b), mul_sub]
        simp_rw [hterm, Finset.sum_sub_distrib, trace_cartanTensor_eq_cartanOneForm hF₁ hy v,
          trace_cartanTensor_pullback_eq_cartanOneForm hF₁ hF₂ hnorm hconf hy v,
          hcartan y hy v, sub_self]
      rw [hv] at hzero; linarith
    have hcoord : ∀ p : Fin n, ∃ Lp : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ∀ y ≠ 0, f y p = Lp y :=
      fun p ↦ by
        let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj p
        have htr_p : ∀ y ≠ 0, ∑ a, ∑ b, (fundamentalMatrix F₁ y)⁻¹ a b *
            fderiv ℝ (fderiv ℝ (fun z ↦ f z p)) y (stdBasis a) (stdBasis b) = 0 := fun y hy ↦ by
          have hf_d := hf2_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hy)
          have hproj_d2 : ∀ a b,
              fderiv ℝ (fderiv ℝ (fun z ↦ f z p)) y (stdBasis a) (stdBasis b) =
                proj (fderiv ℝ (fderiv ℝ f) y (stdBasis a) (stdBasis b)) := fun a b ↦ by
            have hev : fderiv ℝ (fun z ↦ f z p) =ᶠ[𝓝 y] fun z ↦ proj.comp (fderiv ℝ f z) := by
              filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
              exact (proj.hasFDerivAt.comp z ((hf_cd.contDiffAt
                (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
                ).fderiv
            have hcomp := ((ContinuousLinearMap.compL ℝ _ _ _ proj).hasFDerivAt.comp y
              ((hf_d.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
              ).fderiv
            exact DFunLike.congr_fun (DFunLike.congr_fun (hev.fderiv_eq.trans hcomp) (stdBasis a))
              (stdBasis b)
          simp_rw [hproj_d2]
          simpa only [map_sum, map_smul, map_zero, smul_eq_mul] using congrArg proj (htr_vec y hy)
        exact exists_linear_of_posHomogeneous_trace_hessian_eq_zero hn hF₁
          (proj.contDiff.comp_contDiffOn hf_cd)
          (fun y hy t ht ↦ by
            change proj (f (t • y)) = t ^ (1 : ℝ) • proj (f y); rw [hf_hom hy ht, map_smul])
          htr_p
    choose Lp hLp using hcoord
    let L0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ({ toFun := fun v ↦ WithLp.toLp 2 (fun p ↦ Lp p v)
         map_add' := fun u v ↦ by ext p; exact map_add (Lp p) u v
         map_smul' := fun c v ↦ by ext p; exact map_smul (Lp p) c v } :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousLinearMap
    have hfL0 : ∀ y ≠ 0, f y = L0 y := fun y hy ↦ by ext p; exact hLp p y hy
    have hL0_norm : ∀ y, F₂ (L0 y) = F₁ y := fun y ↦ by
      by_cases hy : y = 0
      · subst hy; rw [map_zero, hF₂.map_zero, hF₁.map_zero]
      · rw [← hfL0 y hy, hnorm y hy]
    have hL0_inj : Function.Injective L0 := by
      rw [injective_iff_map_eq_zero]; intro v hv; by_contra hv0
      have hpos := hF₁.pos_of_ne_zero hv0
      have h0 := hL0_norm v; rw [hv, hF₂.map_zero] at h0; linarith
    exact ⟨(LinearEquiv.ofBijective L0.toLinearMap
      ⟨hL0_inj, LinearMap.injective_iff_surjective.mp hL0_inj⟩).toContinuousLinearEquiv,
      hfL0, hL0_norm⟩
  · rintro ⟨L, hfL, hLnorm⟩
    have hcomp_eq : F₂ ∘ L = F₁ := funext hLnorm
    have hdf : ∀ y ≠ 0, fderiv ℝ f y = L.toContinuousLinearMap := fun y hy ↦ by
      have hev : f =ᶠ[𝓝 y] (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz; exact hfL z hz
      exact hev.fderiv_eq.trans L.toContinuousLinearMap.fderiv
    refine ⟨fun y hy u v ↦ ?_, fun y hy u ↦ ?_⟩
    · rw [hfL y hy, hdf y hy]
      have hLy : L y ≠ 0 := fun h0 ↦ hy (L.injective (h0.trans (map_zero L).symm))
      simpa [hcomp_eq] using (conformalTensor_comp_continuousLinearMap (F := F₂)
        L.toContinuousLinearMap ((hF₂.contDiffAt_halfSq hLy).of_le (by simp)) u v).symm
    · rw [hfL y hy, hdf y hy]
      simpa [hcomp_eq] using (cartanOneForm_comp_continuousLinearEquiv hF₂ L hy u).symm

end ConformalCartanRigidity

/-! ### 4. Ambient Gauss Curvature Invariance -/

section AmbientGaussCurvature

variable {m : ℕ}

private lemma orthonormal_tangent_basis_expand {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hF : IsMinkowskiNorm F) {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ≠ 0)
    {e : Fin m → EuclideanSpace ℝ (Fin (m + 1))}
    (horth : ∀ i : Fin m, fundamentalTensor F y y (e i) = 0)
    (hnorm : ∀ i j : Fin m,
      fundamentalTensor F y (e i) (e j) = (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (w : EuclideanSpace ℝ (Fin (m + 1))) :
    w = (∑ r : Fin m, fundamentalTensor F y w (e r) • e r) +
      ((F y ^ 2)⁻¹ * fundamentalTensor F y w y) • y := by
  let v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := Fin.snoc e ((F y)⁻¹ • y)
  have hFy_pos := hF.pos_of_ne_zero hy
  have hv_on : ∀ i j : Fin (m + 1),
      fundamentalTensor F y (v i) (v j) = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j := by
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [v, Fin.snoc_last, map_smul, smul_apply, smul_eq_mul,
        hF.fundamentalTensor_apply_self_self hy, Matrix.one_apply_eq]; field_simp [hFy_pos.ne']
    · simp only [v, Fin.snoc_last, Fin.snoc_castSucc, map_smul, smul_apply, smul_eq_mul,
        horth j', mul_zero, Matrix.one_apply, (Fin.castSucc_ne_last j').symm, ↓reduceIte]
    · simp only [v, Fin.snoc_last, Fin.snoc_castSucc, map_smul, smul_eq_mul,
        hF.fundamentalTensor_symm hy (e i') y, horth i', mul_zero, Matrix.one_apply,
        Fin.castSucc_ne_last i', ↓reduceIte]
    · simp only [v, Fin.snoc_castSucc, hnorm i' j', Matrix.one_apply, Fin.castSucc_inj]
  have hv_li : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h1 := congrArg (fun u ↦ fundamentalTensor F y u (v i)) hc
    simpa only [map_sum, map_smul, map_zero, zero_apply, sum_apply, smul_apply, smul_eq_mul,
      hv_on, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] using h1
  let b : Module.Basis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by simp)
  have hw_exp : w = ∑ i : Fin (m + 1), fundamentalTensor F y w (v i) • v i := by
    have hcoeff : ∀ i : Fin (m + 1), b.repr w i = fundamentalTensor F y w (v i) := fun i ↦ by
      have h1 := congrArg (fun u ↦ fundamentalTensor F y u (v i)) (b.sum_repr w).symm
      simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank, map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul, hv_on, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h1.symm
    conv_lhs => rw [← b.sum_repr w]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hcoeff i, coe_basisOfLinearIndependentOfCardEqFinrank]
  calc w = ∑ i : Fin (m + 1), fundamentalTensor F y w (v i) • v i := hw_exp
    _ = (∑ r : Fin m, fundamentalTensor F y w (e r) • e r) +
          fundamentalTensor F y w ((F y)⁻¹ • y) • ((F y)⁻¹ • y) := by
            rw [Fin.sum_univ_castSucc]; simp [v]
    _ = _ := by
          congr 1; simp only [map_smul, smul_eq_mul, smul_smul]; congr 1
          field_simp [hFy_pos.ne']

private lemma fderiv_cartanTensor_symm_12 {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hF : IsMinkowskiNorm F) {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ≠ 0)
    (p q v w : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (cartanTensor F) y p q v w = fderiv ℝ (cartanTensor F) y q p v w := by
  have hg2 : ContDiffAt ℝ 2 (fundamentalTensor F) y :=
    (hF.contDiffOn_fundamentalTensor.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le
      (by simp)
  have hg_d2 := ((hF.contDiffOn_fundamentalTensor.fderiv_of_isOpen isOpen_compl_singleton (m := ∞)
    (by simp)).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hsmul : fderiv ℝ (cartanTensor F) y =
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fundamentalTensor F)) y := by
    rw [show cartanTensor F = fun z ↦ (1 / 2 : ℝ) • fderiv ℝ (fundamentalTensor F) z from rfl]
    exact (hg_d2.hasFDerivAt.const_smul (1 / 2 : ℝ)).fderiv
  simp only [hsmul, smul_apply, (hg2.isSymmSndFDerivAt (by simp)).eq p q]

private lemma koszul_antisymm_identity
    {F₁ F₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hF₁ : IsMinkowskiNorm F₁) (hF₂ : IsMinkowskiNorm F₂)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hf_cd : ContDiffOn ℝ 3 f ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ : Set _))
    (hnorm : ∀ y ≠ 0, F₂ (f y) = F₁ y)
    (hconf : ∀ y ≠ 0, ∀ u v, conformalTensor F₂ (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) =
      conformalTensor F₁ y u v)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ≠ 0)
    (x u v w : EuclideanSpace ℝ (Fin (m + 1))) :
    fundamentalTensor F₂ (f y) (fderiv ℝ (fderiv ℝ f) y u w) (fderiv ℝ (fderiv ℝ f) y x v) -
    fundamentalTensor F₂ (f y) (fderiv ℝ (fderiv ℝ f) y x w) (fderiv ℝ (fderiv ℝ f) y u v) +
    cartanTensor F₂ (f y) (fderiv ℝ f y x) (fderiv ℝ (fderiv ℝ f) y u w) (fderiv ℝ f y v) -
    cartanTensor F₂ (f y) (fderiv ℝ f y u) (fderiv ℝ (fderiv ℝ f) y x w) (fderiv ℝ f y v) +
    cartanTensor F₂ (f y) (fderiv ℝ f y u) (fderiv ℝ (fderiv ℝ f) y x v) (fderiv ℝ f y w) -
    cartanTensor F₂ (f y) (fderiv ℝ f y x) (fderiv ℝ (fderiv ℝ f) y u v) (fderiv ℝ f y w) = 0 := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨hfy_ne, _, _⟩ :=
    fundamentalTensor_pullback_eq_of_conformalTensor_eq hF₁ hF₂ hnorm hconf hy
  have hf2_cd : ContDiffOn ℝ 2 f ({(0 : E)}ᶜ : Set _) := hf_cd.of_le (by norm_num)
  have hf3 := hf_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hy)
  have hf2 : ContDiffAt ℝ 2 f y := hf3.of_le (by norm_num)
  have hg2_d := (hF₂.contDiffOn_fundamentalTensor.contDiffAt
    (isOpen_compl_singleton.mem_nhds hfy_ne)).differentiableAt (by simp)
  have hC1_d : DifferentiableAt ℝ (cartanTensor F₁) y :=
    (((hF₁.contDiffOn_fundamentalTensor.fderiv_of_isOpen isOpen_compl_singleton (m := ∞)
      (by simp)).const_smul (1 / 2 : ℝ)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hC2_d : DifferentiableAt ℝ (cartanTensor F₂) (f y) :=
    (((hF₂.contDiffOn_fundamentalTensor.fderiv_of_isOpen isOpen_compl_singleton (m := ∞)
      (by simp)).const_smul (1 / 2 : ℝ)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hfy_ne)).differentiableAt (by simp)
  have hdiff : ∀ a b : E,
      2 * cartanTensor F₂ (f y) (fderiv ℝ f y a) (fderiv ℝ (fderiv ℝ f) y b w) (fderiv ℝ f y v) +
        fundamentalTensor F₂ (f y) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y a b w) (fderiv ℝ f y v) +
        fundamentalTensor F₂ (f y) (fderiv ℝ (fderiv ℝ f) y b w) (fderiv ℝ (fderiv ℝ f) y a v) =
      fderiv ℝ (cartanTensor F₁) y a b v w -
        (fderiv ℝ (cartanTensor F₂) (f y) (fderiv ℝ f y a) (fderiv ℝ f y b) (fderiv ℝ f y v)
            (fderiv ℝ f y w) +
          cartanTensor F₂ (f y) (fderiv ℝ (fderiv ℝ f) y a b) (fderiv ℝ f y v) (fderiv ℝ f y w) +
          cartanTensor F₂ (f y) (fderiv ℝ f y b) (fderiv ℝ (fderiv ℝ f) y a v) (fderiv ℝ f y w) +
          cartanTensor F₂ (f y) (fderiv ℝ f y b) (fderiv ℝ f y v)
            (fderiv ℝ (fderiv ℝ f) y a w)) := fun a b ↦ by
    have hev : (fun z ↦ fundamentalTensor F₂ (f z) (fderiv ℝ (fderiv ℝ f) z b w) (fderiv ℝ f z v))
        =ᶠ[𝓝 y] fun z ↦ cartanTensor F₁ z b v w -
          cartanTensor F₂ (f z) (fderiv ℝ f z b) (fderiv ℝ f z v) (fderiv ℝ f z w) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
      exact fundamentalTensor_fderiv_fderiv_eq_cartan_sub hF₁ hF₂ hf2_cd hnorm hconf hz b v w
    let ev1 : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ w).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) b))
    have hdf2 := hf3.fderiv_right (m := 2) (by norm_num)
    have hdf1 := (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let ev_bw : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
      (ContinuousLinearMap.apply ℝ E w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) b)
    have hbw : HasFDerivAt (fun z ↦ fderiv ℝ (fderiv ℝ f) z b w)
        (ev_bw.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y)) y :=
      ev_bw.hasFDerivAt.comp y
        ((hdf2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hb_d : HasFDerivAt (fun z ↦ fderiv ℝ f z b)
        ((ContinuousLinearMap.apply ℝ E b).comp (fderiv ℝ (fderiv ℝ f) y)) y :=
      (ContinuousLinearMap.apply ℝ E b).hasFDerivAt.comp y hdf1.hasFDerivAt
    have hv_d : HasFDerivAt (fun z ↦ fderiv ℝ f z v)
        ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ f) y)) y :=
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp y hdf1.hasFDerivAt
    have hw_d : HasFDerivAt (fun z ↦ fderiv ℝ f z w)
        ((ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ (fderiv ℝ f) y)) y :=
      (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp y hdf1.hasFDerivAt
    have hBf : HasFDerivAt (fun z ↦ fundamentalTensor F₂ (f z))
        ((fderiv ℝ (fundamentalTensor F₂) (f y)).comp (fderiv ℝ f y)) y :=
      hg2_d.hasFDerivAt.comp y (hf3.differentiableAt (by norm_num)).hasFDerivAt
    have hCf : HasFDerivAt (fun z ↦ cartanTensor F₂ (f z))
        ((fderiv ℝ (cartanTensor F₂) (f y)).comp (fderiv ℝ f y)) y :=
      hC2_d.hasFDerivAt.comp y (hf2.differentiableAt (by norm_num)).hasFDerivAt
    have hL := DFunLike.congr_fun ((hBf.clm_apply hbw).clm_apply hv_d).fderiv a
    have hR := DFunLike.congr_fun ((ev1.hasFDerivAt.comp y hC1_d.hasFDerivAt).sub
      (((hCf.clm_apply hb_d).clm_apply hv_d).clm_apply hw_d)).fderiv a
    rw [hev.fderiv_eq] at hL
    have heq := hL.symm.trans hR
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.apply_apply, ev1, ev_bw] at heq
    have h2c : fderiv ℝ (fundamentalTensor F₂) (f y) (fderiv ℝ f y a)
        (fderiv ℝ (fderiv ℝ f) y b w) (fderiv ℝ f y v) =
        2 * cartanTensor F₂ (f y) (fderiv ℝ f y a) (fderiv ℝ (fderiv ℝ f) y b w)
          (fderiv ℝ f y v) := by simp [cartanTensor_apply]
    linarith
  have hxu := hdiff x u; have hux := hdiff u x
  have hd3_sym : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y x u w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y u x w :=
    DFunLike.congr_fun
      (((hf3.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)).eq x u) w
  have hd2_sym : fderiv ℝ (fderiv ℝ f) y x u = fderiv ℝ (fderiv ℝ f) y u x :=
    (hf2.isSymmSndFDerivAt (by simp)).eq x u
  have hDC1_sym := fderiv_cartanTensor_symm_12 hF₁ hy x u v w
  have hDC2_sym := fderiv_cartanTensor_symm_12 hF₂ hfy_ne (fderiv ℝ f y x) (fderiv ℝ f y u)
    (fderiv ℝ f y v) (fderiv ℝ f y w)
  have hc2_1 := hF₂.cartanTensor_symm_23 hfy_ne (fderiv ℝ f y x)
    (fderiv ℝ (fderiv ℝ f) y u w) (fderiv ℝ f y v)
  have hc2_2 := hF₂.cartanTensor_symm_23 hfy_ne (fderiv ℝ f y u)
    (fderiv ℝ (fderiv ℝ f) y x w) (fderiv ℝ f y v)
  rw [hd3_sym, hd2_sym, hDC1_sym, hDC2_sym] at hxu
  linarith

/-- **Ambient Gauss Curvature Invariance.** Let `F₁, F₂` be Minkowski norms
on `EuclideanSpace ℝ (Fin (m + 1))`, and let `f : ℝ^(m+1) → ℝ^(m+1)` be `C³` on `{0}ᶜ` with
`F₂ (f y) = F₁ y` and conformal pullback `conformalTensor F₂ (f y) (Df u) (Df v) =
conformalTensor F₁ y u v`. For any `y ≠ 0` and any `g₁(y)`-orthonormal tangent frame
`e : Fin m → ℝ^(m+1)` (`g₁(y)(y, e_i) = 0`, `g₁(y)(e_i, e_j) = δ_{ij}`), setting
`C₁ i j k := -scaledCartanTensor F₁ y (e i) (e j) (e k)` and
`C₂ i j k := -scaledCartanTensor F₂ (f y) (Df (e i)) (Df (e j)) (Df (e k))`, we have
`∑ r, (C₁ a c r * C₁ b d r - C₁ b c r * C₁ a d r) =
 ∑ r, (C₂ a c r * C₂ b d r - C₂ b c r * C₂ a d r)` for all `a b c d : Fin m`. -/
theorem cartanCurvature_eq_of_conformalTensor_pullback_eq
    {F₁ F₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hF₁ : IsMinkowskiNorm F₁) (hF₂ : IsMinkowskiNorm F₂)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hf_cd : ContDiffOn ℝ 3 f ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ : Set _))
    (hnorm : ∀ y ≠ 0, F₂ (f y) = F₁ y)
    (hconf : ∀ y ≠ 0, ∀ u v, conformalTensor F₂ (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) =
      conformalTensor F₁ y u v)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ≠ 0)
    {e : Fin m → EuclideanSpace ℝ (Fin (m + 1))}
    (horth : ∀ i : Fin m, fundamentalTensor F₁ y y (e i) = 0)
    (hframe : ∀ i j : Fin m,
      fundamentalTensor F₁ y (e i) (e j) = (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (a b c d : Fin m) :
    let C₁ : Fin m → Fin m → Fin m → ℝ :=
      fun i j k ↦ -scaledCartanTensor F₁ y (e i) (e j) (e k)
    let C₂ : Fin m → Fin m → Fin m → ℝ :=
      fun i j k ↦ -scaledCartanTensor F₂ (f y)
        (fderiv ℝ f y (e i)) (fderiv ℝ f y (e j)) (fderiv ℝ f y (e k))
    ∑ r : Fin m, (C₁ a c r * C₁ b d r - C₁ b c r * C₁ a d r) =
      ∑ r : Fin m, (C₂ a c r * C₂ b d r - C₂ b c r * C₂ a d r) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨hfy_ne, hpull, hbij⟩ :=
    fundamentalTensor_pullback_eq_of_conformalTensor_eq hF₁ hF₂ hnorm hconf hy
  have hf2_cd : ContDiffOn ℝ 2 f ({(0 : E)}ᶜ : Set _) := hf_cd.of_le (by norm_num)
  have hkoszul := fun u v w ↦
    fundamentalTensor_fderiv_fderiv_eq_cartan_sub hF₁ hF₂ hf2_cd hnorm hconf hy u v w
  have hfy_eq : fderiv ℝ f y y = f y := by
    have hev : (halfSq F₂ ∘ f) =ᶠ[𝓝 y] halfSq F₁ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
      simp only [Function.comp_apply, halfSq_apply, hnorm z hz]
    have hdf_eq : (fderiv ℝ (halfSq F₂) (f y)).comp (fderiv ℝ f y) = fderiv ℝ (halfSq F₁) y :=
      (((hF₂.contDiffOn_halfSq.contDiffAt (isOpen_compl_singleton.mem_nhds hfy_ne)).differentiableAt
        (by simp)).hasFDerivAt.comp y ((hf2_cd.contDiffAt
          (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
        ).fderiv.symm.trans hev.fderiv_eq
    by_contra hne
    have hpos := hF₂.fundamentalTensor_pos hfy_ne (sub_ne_zero.mpr hne)
    obtain ⟨v, hv⟩ := hbij.2 (fderiv ℝ f y y - f y)
    have hzero : fundamentalTensor F₂ (f y) (fderiv ℝ f y y - f y) (fderiv ℝ f y v) = 0 := by
      rw [map_sub, sub_apply, hpull y v, hF₁.fundamentalTensor_apply_self_left hy,
        hF₂.fundamentalTensor_apply_self_left hfy_ne,
        ← DFunLike.congr_fun hdf_eq v, ContinuousLinearMap.comp_apply, sub_self]
    rw [hv] at hzero; linarith
  have hpull_e_y : ∀ i : Fin m, fundamentalTensor F₂ (f y) (f y) (fderiv ℝ f y (e i)) = 0 :=
    fun i ↦ by
      calc fundamentalTensor F₂ (f y) (f y) (fderiv ℝ f y (e i))
          = fundamentalTensor F₂ (f y) (fderiv ℝ f y y) (fderiv ℝ f y (e i)) := by rw [hfy_eq]
        _ = 0 := (hpull y (e i)).trans (horth i)
  have hpull_e_e : ∀ i j : Fin m,
      fundamentalTensor F₂ (f y) (fderiv ℝ f y (e i)) (fderiv ℝ f y (e j)) =
        (1 : Matrix (Fin m) (Fin m) ℝ) i j := fun i j ↦ (hpull (e i) (e j)).trans (hframe i j)
  have hexpand_g2 : ∀ p q : E, fundamentalTensor F₂ (f y) p q =
      (∑ r : Fin m, fundamentalTensor F₂ (f y) p (fderiv ℝ f y (e r)) *
        fundamentalTensor F₂ (f y) q (fderiv ℝ f y (e r))) +
      (F₂ (f y) ^ 2)⁻¹ * fundamentalTensor F₂ (f y) p (f y) *
        fundamentalTensor F₂ (f y) q (f y) := fun p q ↦ by
    rw [congrArg (fun v ↦ fundamentalTensor F₂ (f y) p v)
      (orthonormal_tangent_basis_expand hF₂ hfy_ne hpull_e_y hpull_e_e q)]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    congr 1; exacts [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, by ring]
  have hexpand_c2 : ∀ p q r : E, cartanTensor F₂ (f y) p q r =
      ∑ s : Fin m, fundamentalTensor F₂ (f y) r (fderiv ℝ f y (e s)) *
        cartanTensor F₂ (f y) p q (fderiv ℝ f y (e s)) := fun p q r ↦ by
    rw [congrArg (fun v ↦ cartanTensor F₂ (f y) p q v)
      (orthonormal_tangent_basis_expand hF₂ hfy_ne hpull_e_y hpull_e_e r)]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hF₂.cartanTensor_apply_self_3 hfy_ne,
      mul_zero, add_zero]
  have hd2_orth_fy : ∀ i j : Fin m,
      fundamentalTensor F₂ (f y) (fderiv ℝ (fderiv ℝ f) y (e i) (e j)) (f y) = 0 := fun i j ↦ by
    calc fundamentalTensor F₂ (f y) (fderiv ℝ (fderiv ℝ f) y (e i) (e j)) (f y)
        = fundamentalTensor F₂ (f y) (fderiv ℝ (fderiv ℝ f) y (e i) (e j)) (fderiv ℝ f y y) := by
            rw [hfy_eq]
      _ = cartanTensor F₁ y (e i) y (e j) -
            cartanTensor F₂ (f y) (fderiv ℝ f y (e i)) (fderiv ℝ f y y) (fderiv ℝ f y (e j)) :=
            hkoszul (e i) y (e j)
      _ = 0 := by rw [hF₁.cartanTensor_apply_self_2 hy, hfy_eq,
            hF₂.cartanTensor_apply_self_2 hfy_ne, sub_self]
  let c1 : Fin m → Fin m → Fin m → ℝ := fun i j k ↦ cartanTensor F₁ y (e i) (e j) (e k)
  let c2 : Fin m → Fin m → Fin m → ℝ := fun i j k ↦
    cartanTensor F₂ (f y) (fderiv ℝ f y (e i)) (fderiv ℝ f y (e j)) (fderiv ℝ f y (e k))
  have hterm_g2 : ∀ i j p q : Fin m,
      fundamentalTensor F₂ (f y) (fderiv ℝ (fderiv ℝ f) y (e i) (e j))
        (fderiv ℝ (fderiv ℝ f) y (e p) (e q)) =
      ∑ r : Fin m, (c1 i r j - c2 i r j) * (c1 p r q - c2 p r q) := fun i j p q ↦ by
    rw [hexpand_g2, hd2_orth_fy i j, mul_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [hkoszul (e i) (e r) (e j), hkoszul (e p) (e r) (e q)]
  have hterm_c2 : ∀ i j p q : Fin m,
      cartanTensor F₂ (f y) (fderiv ℝ f y (e i)) (fderiv ℝ f y (e j))
        (fderiv ℝ (fderiv ℝ f) y (e p) (e q)) =
      ∑ r : Fin m, (c1 p r q - c2 p r q) * c2 i j r := fun i j p q ↦ by
    rw [hexpand_c2]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hkoszul (e p) (e r) (e q)]
  have h0 := koszul_antisymm_identity hF₁ hF₂ hf_cd hnorm hconf hy (e a) (e b) (e d) (e c)
  rw [hF₂.cartanTensor_symm_23 hfy_ne (fderiv ℝ f y (e a)) (fderiv ℝ (fderiv ℝ f) y (e b) (e c)),
    hF₂.cartanTensor_symm_23 hfy_ne (fderiv ℝ f y (e b)) (fderiv ℝ (fderiv ℝ f) y (e a) (e c)),
    hF₂.cartanTensor_symm_23 hfy_ne (fderiv ℝ f y (e b)) (fderiv ℝ (fderiv ℝ f) y (e a) (e d)),
    hF₂.cartanTensor_symm_23 hfy_ne (fderiv ℝ f y (e a)) (fderiv ℝ (fderiv ℝ f) y (e b) (e d)),
    hterm_g2, hterm_g2, hterm_c2, hterm_c2, hterm_c2, hterm_c2] at h0
  have hcartan_curv : ∑ r, (c1 a c r * c1 b d r - c1 b c r * c1 a d r) =
      ∑ r, (c2 a c r * c2 b d r - c2 b c r * c2 a d r) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have heq : ∑ r, ((c1 a c r * c1 b d r - c1 b c r * c1 a d r) -
        (c2 a c r * c2 b d r - c2 b c r * c2 a d r)) =
      -(∑ r, (c1 b r c - c2 b r c) * (c1 a r d - c2 a r d) -
        ∑ r, (c1 a r c - c2 a r c) * (c1 b r d - c2 b r d) +
        ∑ r, (c1 b r c - c2 b r c) * c2 a d r -
        ∑ r, (c1 a r c - c2 a r c) * c2 b d r +
        ∑ r, (c1 a r d - c2 a r d) * c2 b c r -
        ∑ r, (c1 b r d - c2 b r d) * c2 a c r) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 : ∀ i j k, c1 i j k = c1 i k j := fun i j k ↦
        hF₁.cartanTensor_symm_23 hy (e i) (e j) (e k)
      have h2 : ∀ i j k, c2 i j k = c2 i k j := fun i j k ↦
        hF₂.cartanTensor_symm_23 hfy_ne (fderiv ℝ f y (e i)) (fderiv ℝ f y (e j))
          (fderiv ℝ f y (e k))
      rw [h1 a r c, h1 b r c, h1 a r d, h1 b r d, h2 a r c, h2 b r c, h2 a r d, h2 b r d]; ring
    rw [heq, h0, neg_zero]
  have hL : ∑ r : Fin m, (-scaledCartanTensor F₁ y (e a) (e c) (e r) *
          -scaledCartanTensor F₁ y (e b) (e d) (e r) -
        -scaledCartanTensor F₁ y (e b) (e c) (e r) *
          -scaledCartanTensor F₁ y (e a) (e d) (e r)) =
      ((F₁ y ^ 2)⁻¹ ^ 2) * ∑ r, (c1 a c r * c1 b d r - c1 b c r * c1 a d r) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [scaledCartanTensor_apply, c1]; ring
  have hR : ∑ r : Fin m, (-scaledCartanTensor F₂ (f y) (fderiv ℝ f y (e a)) (fderiv ℝ f y (e c))
            (fderiv ℝ f y (e r)) *
          -scaledCartanTensor F₂ (f y) (fderiv ℝ f y (e b)) (fderiv ℝ f y (e d))
            (fderiv ℝ f y (e r)) -
        -scaledCartanTensor F₂ (f y) (fderiv ℝ f y (e b)) (fderiv ℝ f y (e c))
            (fderiv ℝ f y (e r)) *
          -scaledCartanTensor F₂ (f y) (fderiv ℝ f y (e a)) (fderiv ℝ f y (e d))
            (fderiv ℝ f y (e r))) =
      ((F₁ y ^ 2)⁻¹ ^ 2) * ∑ r, (c2 a c r * c2 b d r - c2 b c r * c2 a d r) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [scaledCartanTensor_apply, hnorm y hy, c2]; ring
  rw [hL, hR, hcartan_curv]

end AmbientGaussCurvature

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for Engine 1 in dimension `2`: the coordinate projection `y ↦ y 0` on
`EuclideanSpace ℝ (Fin 2)` satisfies all hypotheses of
`exists_linear_of_posHomogeneous_trace_hessian_eq_zero` for the Euclidean Minkowski norm. -/
theorem witness_trace_hessian_linear_two :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, ∀ y ≠ 0, y 0 = L y := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact exists_linear_of_posHomogeneous_trace_hessian_eq_zero (le_refl 2)
    isMinkowskiNorm_norm L0.contDiff.contDiffOn (fun _ _ _ _ ↦ by simp [Real.rpow_one])
    (fun y _ ↦ by
      rw [show fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) = fun _ ↦ L0 from
        funext fun _ ↦ L0.fderiv, fderiv_const_apply]; simp)

/-- **Dimension Sharpness Counterexample (`n = 1`).** On `EuclideanSpace ℝ (Fin 1)`, `u y = |y 0|`
is `C³` and positively `1`-homogeneous on `{0}ᶜ` with vanishing `g(y)⁻¹`-weighted Hessian trace,
yet agrees with no continuous linear functional on `{0}ᶜ`. Thus `2 ≤ n` is sharp. -/
theorem witness_trace_hessian_rigidity_fails_dim_one :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ |y 0|
    IsMinkowskiNorm F ∧
    ContDiffOn ℝ 3 u ({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ : Set _) ∧
    LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ : Set _) u ∧
    (∀ y ≠ 0, ∑ a : Fin 1, ∑ b : Fin 1,
      (fundamentalMatrix F y)⁻¹ a b *
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) = 0) ∧
    ¬ ∃ L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ, ∀ y ≠ 0, u y = L y := by
  dsimp only
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hu_loc : ∀ y : EuclideanSpace ℝ (Fin 1), y ≠ 0 →
      ∃ L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ,
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0|) =ᶠ[𝓝 y] fun z ↦ L z := fun y hy ↦ by
    have hy0 : y 0 ≠ 0 := fun h0 ↦ hy (by ext i; fin_cases i; exact h0)
    rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · exact ⟨-p0, Filter.mem_of_superset
        ((isOpen_lt p0.continuous continuous_const).mem_nhds hneg) fun _ hz ↦ abs_of_neg hz⟩
    · exact ⟨p0, Filter.mem_of_superset
        ((isOpen_lt continuous_const p0.continuous).mem_nhds hpos) fun _ hz ↦ abs_of_pos hz⟩
  refine ⟨isMinkowskiNorm_norm, ?_, ?_, ?_, ?_⟩
  · intro y hy; obtain ⟨L, hev⟩ := hu_loc y hy
    exact (L.contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · intro y _ t ht
    simp only [Real.rpow_one, smul_eq_mul, PiLp.smul_apply, abs_mul, abs_of_pos ht]
  · intro y hy; obtain ⟨L, hev⟩ := hu_loc y hy
    have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0|) =ᶠ[𝓝 y] fun _ ↦ L :=
      hev.eventuallyEq_nhds.mono fun _ hz ↦ hz.fderiv_eq.trans L.fderiv
    simp [hfd.fderiv_eq, fderiv_const_apply]
  · rintro ⟨L, hL⟩
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he0_0 : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
    have he0 : e0 ≠ 0 := fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp [he0_0] at this
    have h1 := hL e0 he0; have h2 := hL (-e0) (neg_ne_zero.mpr he0)
    simp only [map_neg, PiLp.neg_apply, he0_0, abs_one, abs_neg] at h1 h2; linarith

/-- Non-vacuity witness for Engine 2 in dimension `3`: the Euclidean Minkowski norm on `ℝ³` with
the identity map satisfies all hypotheses of `cartanCurvature_eq_of_conformalTensor_pullback_eq`. -/
theorem witness_cartanCurvature_euclidean_zero (a b c d : Fin 2) :
    let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖
    let y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
    let e : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i.castSucc (1 : ℝ)
    let C : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j k ↦ -scaledCartanTensor F y (e i) (e j) (e k)
    ∑ r : Fin 2, (C a c r * C b d r - C b c r * C a d r) = 0 := by
  dsimp only; refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [scaledCartanTensor_norm (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))]; simp

end Witnesses

end FinslerGeometry
