/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.DgjkHalfTrace
public import PaperLib.Analysis.PolyhedralSteklovRegularity.SmoothConvexGeometry
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Orthogonal Collar Charts for Smooth Convex Domains

Near any boundary point `x₀ ∈ ∂Ω₀` of a smooth bounded convex domain `Ω₀ = {ψ < 0}`, this module
constructs an orthogonal collar diffeomorphism `Φ(t, y) = e⁻¹(φ(y) + t, y - t ∇φ(y))` flattening
`Ω₀` locally to the upper half-space `{t > 0}` while making the pullback elliptic coefficient
matrix `A` satisfy the exact orthogonality normalization `A(0, y)_{0, j} = δ_{0, j}` on the
boundary hyperplane, as required by `TauCeti.exists_w32_of_halfSpaceD_robin`.

## Main declarations

* `TauCeti.collarMap`: the local collar diffeomorphism `(t, y) ↦ (φ y + t, y - t ∇φ y)`.
* `TauCeti.pullbackMatrix`: the Cramer-rule elliptic pullback matrix `(det J)⁻¹ • adjugate (Jᵀ J)`.
* `TauCeti.OrthogonalCollarChart`: bundled collar diffeomorphism, `W^{3,2}` change-of-variables
  bounds, and global smooth uniformly elliptic matrix extension `A`.
* `TauCeti.IsSmoothConvexDomain.exists_orthogonalCollarChart`: construction of an orthogonal
  collar chart around any boundary point `x₀ ∈ ∂Ω₀`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap Module
open scoped Topology ContDiff InnerProductSpace NNReal ENNReal Matrix

namespace TauCeti

section CollarAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthogonal collar diffeomorphism `(t, y) ↦ (φ y + t, y - t ∇φ y)` in chart coordinates. -/
def collarMap (φ : E → ℝ) (z : WithLp 2 (ℝ × E)) : WithLp 2 (ℝ × E) :=
  WithLp.toLp 2 (φ z.snd + z.fst, z.snd - z.fst • gradient φ z.snd)

@[simp]
theorem collarMap_fst (φ : E → ℝ) (z : WithLp 2 (ℝ × E)) :
    (collarMap φ z).fst = φ z.snd + z.fst := rfl

@[simp]
theorem collarMap_snd (φ : E → ℝ) (z : WithLp 2 (ℝ × E)) :
    (collarMap φ z).snd = z.snd - z.fst • gradient φ z.snd := rfl

@[simp]
theorem collarMap_zero_fst (φ : E → ℝ) (y : E) :
    collarMap φ (WithLp.toLp 2 ((0 : ℝ), y)) = normalGraphEmbedding φ y := by
  apply WithLp.ofLp_injective; apply Prod.ext <;> simp [collarMap]

/-- The Cramer-rule elliptic pullback matrix `A(J) = (det J)⁻¹ • adjugate (Jᵀ J)` for a square
Jacobian matrix `J`. When `det J > 0`, this equals `(det J) • (Jᵀ J)⁻¹`. -/
def pullbackMatrix {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℝ) : Matrix n n ℝ :=
  J.det⁻¹ • (Jᵀ * J).adjugate

@[simp]
theorem pullbackMatrix_one {n : Type*} [Fintype n] [DecidableEq n] :
    pullbackMatrix (1 : Matrix n n ℝ) = 1 := by simp [pullbackMatrix, Matrix.adjugate_one]

theorem pullbackMatrix_transpose {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℝ) :
    (pullbackMatrix J)ᵀ = pullbackMatrix J := by
  simp only [pullbackMatrix, Matrix.transpose_smul, Matrix.adjugate_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `(Jᵀ * J) * pullbackMatrix J = det J • 1` whenever `det J ≠ 0`. -/
theorem mul_pullbackMatrix {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℝ}
    (hJ : J.det ≠ 0) : (Jᵀ * J) * pullbackMatrix J = J.det • (1 : Matrix n n ℝ) := by
  rw [pullbackMatrix, Matrix.mul_smul, Matrix.mul_adjugate, Matrix.det_mul,
    Matrix.det_transpose, smul_smul, inv_mul_eq_div, mul_div_cancel_right₀ _ hJ]

/-- `pullbackMatrix J * (Jᵀ * J) = det J • 1` whenever `det J ≠ 0`. -/
theorem pullbackMatrix_mul {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℝ}
    (hJ : J.det ≠ 0) : pullbackMatrix J * (Jᵀ * J) = J.det • (1 : Matrix n n ℝ) := by
  rw [pullbackMatrix, Matrix.smul_mul, Matrix.adjugate_mul, Matrix.det_mul,
    Matrix.det_transpose, smul_smul, inv_mul_eq_div, mul_div_cancel_right₀ _ hJ]

/-- Fundamental pullback identity `J * pullbackMatrix J * Jᵀ = det J • 1` for invertible `J`. -/
theorem mul_pullbackMatrix_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hJ : J.det ≠ 0) :
    J * pullbackMatrix J * Jᵀ = J.det • (1 : Matrix n n ℝ) := by
  have h1 : Jᵀ * (J * pullbackMatrix J * Jᵀ) = Jᵀ * (J.det • (1 : Matrix n n ℝ)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_pullbackMatrix hJ, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  have h2 := congrArg (Jᵀ.adjugate * ·) h1
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mul,
    Matrix.one_mul] at h2
  exact smul_right_injective _ hJ h2

/-- Bilinear pullback identity in Euclidean coordinates:
`(Jᵀ g₁) ⬝ᵥ (pullbackMatrix J *ᵥ (Jᵀ g₂)) = det J * (g₁ ⬝ᵥ g₂)`. -/
theorem dotProduct_pullbackMatrix_transpose_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hJ : J.det ≠ 0) (g₁ g₂ : n → ℝ) :
    (Jᵀ *ᵥ g₁) ⬝ᵥ (pullbackMatrix J *ᵥ (Jᵀ *ᵥ g₂)) = J.det * (g₁ ⬝ᵥ g₂) := by
  have h1 : Jᵀ *ᵥ g₁ = g₁ ᵥ* J := funext fun i ↦ by
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  rw [h1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    mul_pullbackMatrix_mul_transpose hJ,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- The standard Euclidean matrix representation of a continuous linear endomorphism on `D`. -/
private def matOfCLM {m : ℕ} (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _)

private lemma matOfCLM_apply {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    matOfCLM T i j = T (EuclideanSpace.basisFun (Fin m) ℝ j) i := by
  simp only [matOfCLM, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe]

private lemma matOfCLM_mulVec {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (matOfCLM T *ᵥ (WithLp.ofLp v)) i = T v i := by
  have hv := (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr' v
  change (matOfCLM T *ᵥ (WithLp.ofLp v)) i = (EuclideanSpace.proj i) (T v)
  conv_rhs => rw [← hv, map_sum, map_sum]
  simp only [Matrix.mulVec, dotProduct, matOfCLM_apply, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrep : ⟪EuclideanSpace.basisFun (Fin m) ℝ j, v⟫_ℝ = v j := by
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rw [hrep, mul_comm]
  rfl

private lemma matOfCLM_transpose_mulVec {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ((matOfCLM T)ᵀ *ᵥ (WithLp.ofLp v)) i = T.adjoint v i := by
  have h1 : T.adjoint v i = ⟪T.adjoint v, EuclideanSpace.basisFun (Fin m) ℝ i⟫_ℝ := by
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [h1, ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.transpose_apply, matOfCLM_apply]

private lemma det_matOfCLM {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    (matOfCLM T).det = (T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _).det := by
  rw [matOfCLM, LinearMap.det_toMatrix]

/-- Block Jacobian at the boundary hyperplane `t = 0`: `[[1, gᵀ], [-g, I]]`. -/
private def boundaryJacobianMat {d : ℕ} (g : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (1 : ℝ) g j)
      (fun m ↦ Fin.cases (-g m) (fun k ↦ if m = k then (1 : ℝ) else 0) j) i

/-- Lower-triangular shear `[[1, 0], [g, I]]` used to compute `det (boundaryJacobianMat g)`. -/
private def lowerShearMat {d : ℕ} (g : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (1 : ℝ) (fun _ ↦ 0) j)
      (fun m ↦ Fin.cases (g m) (fun k ↦ if m = k then (1 : ℝ) else 0) j) i

private lemma det_boundaryJacobianMat {d : ℕ} (g : Fin d → ℝ) :
    (boundaryJacobianMat g).det = 1 + ∑ m : Fin d, g m ^ 2 := by
  have hL_low : (lowerShearMat g).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    refine Fin.cases (fun hlt ↦ ?_) (fun m hlt ↦ ?_) i hij'
    · refine Fin.cases (fun h0 ↦ (lt_irrefl _ h0).elim) (fun _ _ ↦ rfl) j hlt
    · refine Fin.cases (fun h0 ↦ (Nat.not_lt_zero _ h0).elim) (fun k hk ↦ ?_) j hlt
      have hne : m ≠ k := Fin.ne_of_lt (Fin.succ_lt_succ_iff.1 hk)
      simp [lowerShearMat, hne]
  have hdetL : (lowerShearMat g).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hL_low, Fin.prod_univ_succ]
    simp [lowerShearMat]
  have hmul_entry : ∀ i j : Fin (d + 1),
      (boundaryJacobianMat g * lowerShearMat g) i j =
        Fin.cases
          (Fin.cases (1 + ∑ m : Fin d, g m ^ 2) g j)
          (fun m ↦ Fin.cases (0 : ℝ) (fun k ↦ if m = k then (1 : ℝ) else 0) j) i := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · simp [boundaryJacobianMat, lowerShearMat, sq]
      · intro k
        simp only [boundaryJacobianMat, lowerShearMat, Matrix.of_apply, Fin.cases_zero,
          Fin.cases_succ, mul_zero, zero_add]
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [hmk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
    · intro m
      refine Fin.cases ?_ ?_ j
      · simp only [boundaryJacobianMat, lowerShearMat, Matrix.of_apply, Fin.cases_zero,
          Fin.cases_succ, mul_one]
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [hkm.symm]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      · intro k
        simp only [boundaryJacobianMat, lowerShearMat, Matrix.of_apply, Fin.cases_zero,
          Fin.cases_succ, mul_zero, zero_add]
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [hlk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hU_up : (boundaryJacobianMat g * lowerShearMat g).IsUpperTriangular := by
    intro i j hij
    rw [hmul_entry]
    refine Fin.cases (fun hlt ↦ (Nat.not_lt_zero _ hlt).elim) (fun m hlt ↦ ?_) i hij
    refine Fin.cases (fun _ ↦ rfl) (fun k hlt' ↦ ?_) j hlt
    have hne : m ≠ k := Fin.ne_of_gt (Fin.succ_lt_succ_iff.1 hlt')
    simp [hne]
  have hdetU : (boundaryJacobianMat g * lowerShearMat g).det = 1 + ∑ m : Fin d, g m ^ 2 := by
    rw [Matrix.det_of_isUpperTriangular hU_up, Fin.prod_univ_succ]
    simp [hmul_entry]
  calc (boundaryJacobianMat g).det
      = (boundaryJacobianMat g).det * (lowerShearMat g).det := by rw [hdetL, mul_one]
    _ = (boundaryJacobianMat g * lowerShearMat g).det := (Matrix.det_mul _ _).symm
    _ = 1 + ∑ m : Fin d, g m ^ 2 := hdetU

/-- Exact boundary orthogonality normalization: for `J = boundaryJacobianMat g`, row `0` of
`pullbackMatrix J` equals `e₀ᵀ`, i.e., `pullbackMatrix J 0 j = if j = 0 then 1 else 0`. -/
private lemma pullbackMatrix_boundaryJacobianMat_zero {d : ℕ} (g : Fin d → ℝ)
    (j : Fin (d + 1)) :
    pullbackMatrix (boundaryJacobianMat g) 0 j = if j = 0 then 1 else 0 := by
  set J := boundaryJacobianMat g
  set s : ℝ := 1 + ∑ m : Fin d, g m ^ 2
  have hs_pos : 0 < s := by
    have hsum : 0 ≤ ∑ m : Fin d, g m ^ 2 := Finset.sum_nonneg fun m _ ↦ sq_nonneg _
    linarith
  have hdetJ : J.det = s := det_boundaryJacobianMat g
  have hMe0 : (Jᵀ * J) *ᵥ (Pi.single (0 : Fin (d + 1)) (1 : ℝ)) =
      s • Pi.single (0 : Fin (d + 1)) (1 : ℝ) := by
    ext i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin (d + 1))]
    · simp only [Pi.single_eq_same, mul_one, Pi.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ ?_ i
      · simp [J, boundaryJacobianMat, s, sq]
      · intro m
        rw [Pi.single_eq_of_ne (Fin.succ_ne_zero m), mul_zero]
        simp only [J, boundaryJacobianMat, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_one]
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [hkm]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  have hAe0 : pullbackMatrix J *ᵥ (Pi.single (0 : Fin (d + 1)) (1 : ℝ)) =
      Pi.single (0 : Fin (d + 1)) (1 : ℝ) := by
    have hmul := congrArg (pullbackMatrix J *ᵥ ·) hMe0
    rw [Matrix.mulVec_mulVec, pullbackMatrix_mul (hdetJ ▸ hs_pos.ne'), hdetJ,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul] at hmul
    exact smul_right_injective _ hs_pos.ne' hmul.symm
  have hcol : pullbackMatrix J j 0 = if j = 0 then 1 else 0 := by
    have h := congrFun hAe0 j
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin (d + 1))] at h
    · simpa [Pi.single_apply] using h
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  have hsym := congrFun (congrFun (pullbackMatrix_transpose J) 0) j
  simpa [Matrix.transpose_apply] using hsym.symm.trans hcol

/-- Smoothness of `Matrix.det` for a `C^∞` matrix-valued map on a set. -/
private lemma contDiffOn_det_of_entries {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : Type*} [Fintype n] [DecidableEq n] {M : X → Matrix n n ℝ} {s : Set X}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) s) :
    ContDiffOn ℝ ∞ (fun x ↦ (M x).det) s := by
  have hfun : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : n, M x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  have hprod : ∀ (t : Finset n) (σ : Equiv.Perm n),
      ContDiffOn ℝ ∞ (fun x ↦ ∏ i ∈ t, M x (σ i) i) s := fun t σ ↦ by
    induction t using Finset.cons_induction with
    | empty => simpa using contDiffOn_const
    | cons a t ha ih =>
      simp_rw [Finset.prod_cons]
      exact (hM (σ a) a).mul ih
  rw [hfun]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (hprod Finset.univ σ)

/-- Smoothness of `Matrix.adjugate` entries for a `C^∞` matrix-valued map on a set. -/
private lemma contDiffOn_adjugate_of_entries {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : Type*} [Fintype n] [DecidableEq n] {M : X → Matrix n n ℝ} {s : Set X}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) s) (i j : n) :
    ContDiffOn ℝ ∞ (fun x ↦ (M x).adjugate i j) s := by
  have hfun : (fun x ↦ (M x).adjugate i j) =
      fun x ↦ ((M x).updateRow j (Pi.single i (1 : ℝ))).det := by
    funext x; exact Matrix.adjugate_apply (M x) i j
  rw [hfun]
  refine contDiffOn_det_of_entries fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simpa [Matrix.updateRow_self] using
      (contDiffOn_const (c := ((Pi.single i (1 : ℝ) : n → ℝ) c)))
  · simpa [Matrix.updateRow_ne hr] using hM r c

/-- Smoothness of `pullbackMatrix` entries when `det J ≠ 0` on `s`. -/
private lemma contDiffOn_pullbackMatrix_of_entries {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : Type*} [Fintype n] [DecidableEq n] {J : X → Matrix n n ℝ} {s : Set X}
    (hJ : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ J x i j) s)
    (hdet : ∀ x ∈ s, (J x).det ≠ 0) (i j : n) :
    ContDiffOn ℝ ∞ (fun x ↦ pullbackMatrix (J x) i j) s := by
  have hM : ∀ r c, ContDiffOn ℝ ∞ (fun x ↦ ((J x)ᵀ * J x) r c) s := fun r c ↦ by
    have hfun : (fun x ↦ ((J x)ᵀ * J x) r c) = fun x ↦ ∑ k : n, J x k r * J x k c := by
      funext x; simp [Matrix.mul_apply]
    rw [hfun]
    exact ContDiffOn.sum fun k _ ↦ (hJ k r).mul (hJ k c)
  have hinv : ContDiffOn ℝ ∞ (fun x ↦ (J x).det⁻¹) s :=
    (contDiffOn_det_of_entries hJ).inv hdet
  exact hinv.mul (contDiffOn_adjugate_of_entries hM i j)

/-- A linear isometry equivalence has `|det| = 1`. -/
private lemma abs_det_linearIsometryEquiv {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] (L : X ≃ₗᵢ[ℝ] X) :
    |(L.toLinearEquiv : X →ₗ[ℝ] X).det| = 1 := by
  set b := stdOrthonormalBasis ℝ X
  set M := LinearMap.toMatrix b.toBasis b.toBasis (L.toLinearEquiv : X →ₗ[ℝ] X)
  have hdet : (L.toLinearEquiv : X →ₗ[ℝ] X).det = M.det := (LinearMap.det_toMatrix b.toBasis _).symm
  have horth : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hM_entry : ∀ k l, M k l = ⟪b k, L (b l)⟫_ℝ := fun k l ↦ by
      simp [M, LinearMap.toMatrix_apply, b.repr_apply_apply]
    simp_rw [Matrix.transpose_apply, hM_entry]
    have hparseval : ∑ k, ⟪b k, L (b i)⟫_ℝ * ⟪b k, L (b j)⟫_ℝ = ⟪L (b i), L (b j)⟫_ℝ := by
      conv_rhs => rw [← b.sum_repr' (L (b i)), sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_left]
    rw [hparseval, L.inner_map_map, orthonormal_iff_ite.1 b.orthonormal i j]
  have hsq : M.det ^ 2 = 1 := by
    calc M.det ^ 2 = M.det * M.det := sq _
      _ = Mᵀ.det * M.det := by rw [Matrix.det_transpose]
      _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
      _ = 1 := by rw [horth, Matrix.det_one]
  rw [hdet, ← sq_abs] at *
  nlinarith [abs_nonneg M.det, sq_abs M.det]

end CollarAlgebra

section CollarCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `collarMap φ` is `C^∞` on `{z | z.snd ∈ Metric.ball 0 b}` if `φ` is `C^∞` on `ball 0 b`. -/
private lemma contDiffOn_collarMap {φ : E → ℝ} {b : ℝ}
    (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 b)) :
    ContDiffOn ℝ ∞ (collarMap φ) {z : WithLp 2 (ℝ × E) | z.snd ∈ Metric.ball 0 b} := by
  let X := WithLp 2 (ℝ × E)
  let fstL : X →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp
    (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
  let sndL : X →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
    (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
  let embL : (ℝ × E) →L[ℝ] X :=
    (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad_cd : ContDiffOn ℝ ∞ (gradient φ) (Metric.ball 0 b) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ φ) (Metric.ball 0 b) :=
      hφ_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hfd
  have hmaps : MapsTo sndL {z : X | z.snd ∈ Metric.ball 0 b} (Metric.ball 0 b) :=
    fun _ hz ↦ hz
  have h1 : ContDiffOn ℝ ∞ (fun z : X ↦ φ z.snd + z.fst) {z : X | z.snd ∈ Metric.ball 0 b} :=
    (hφ_cd.comp sndL.contDiff.contDiffOn hmaps).add fstL.contDiff.contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun z : X ↦ z.snd - z.fst • gradient φ z.snd)
      {z : X | z.snd ∈ Metric.ball 0 b} :=
    sndL.contDiff.contDiffOn.sub
      (fstL.contDiff.contDiffOn.smul (hgrad_cd.comp sndL.contDiff.contDiffOn hmaps))
  exact embL.contDiff.comp_contDiffOn (h1.prodMk h2)

/-- Explicit Fréchet derivative of `collarMap φ` at any boundary point `(0, y)` with
`y ∈ Metric.ball 0 b`: `(dt, dy) ↦ (dt + ⟪∇φ y, dy⟫, dy - dt • ∇φ y)`. -/
private lemma hasFDerivAt_collarMap_zero_fst {φ : E → ℝ} {b : ℝ}
    (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 b)) {y : E} (hy : y ∈ Metric.ball 0 b) :
    HasFDerivAt (collarMap φ)
      ((WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (((fderiv ℝ φ y).comp (WithLp.sndL 2 ℝ ℝ E) + WithLp.fstL 2 ℝ ℝ E).prod
          (WithLp.sndL 2 ℝ ℝ E - (WithLp.fstL 2 ℝ ℝ E).smulRight (gradient φ y))))
      (WithLp.toLp 2 ((0 : ℝ), y)) := by
  let X := WithLp 2 (ℝ × E)
  let fstL : X →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ E
  let sndL : X →L[ℝ] E := WithLp.sndL 2 ℝ ℝ E
  let embL : (ℝ × E) →L[ℝ] X :=
    (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hφ_diff : DifferentiableAt ℝ φ y :=
    (hφ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have hgrad_at : DifferentiableAt ℝ (gradient φ) y := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ φ) y :=
      (hφ_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)).contDiffAt
        (Metric.isOpen_ball.mem_nhds hy)
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.contDiffAt.comp y
      hfd).differentiableAt (by simp)
  set z₀ : X := WithLp.toLp 2 ((0 : ℝ), y)
  have h1 : HasFDerivAt (fun z : X ↦ φ z.snd + z.fst) ((fderiv ℝ φ y).comp sndL + fstL) z₀ :=
    (hφ_diff.hasFDerivAt.comp z₀ sndL.hasFDerivAt).add fstL.hasFDerivAt
  have hprod : HasFDerivAt (fun z : X ↦ z.fst • gradient φ z.snd)
      (fstL.smulRight (gradient φ y)) z₀ := by
    have hsm := fstL.hasFDerivAt.smul (hgrad_at.hasFDerivAt.comp z₀ sndL.hasFDerivAt)
    have hL : (fstL z₀) • ((fderiv ℝ (gradient φ) y).comp sndL) + fstL.smulRight (gradient φ y) =
        fstL.smulRight (gradient φ y) := by
      have hz0 : fstL z₀ = 0 := rfl
      rw [hz0, zero_smul, zero_add]
    exact hL ▸ hsm
  have h2 : HasFDerivAt (fun z : X ↦ z.snd - z.fst • gradient φ z.snd)
      (sndL - fstL.smulRight (gradient φ y)) z₀ :=
    sndL.hasFDerivAt.sub hprod
  exact embL.hasFDerivAt.comp z₀ (h1.prodMk h2)

/-- At the origin `0`, if `fderiv ℝ φ 0 = 0`, then `collarMap φ` has Fréchet derivative `id`. -/
private lemma hasFDerivAt_collarMap_zero {φ : E → ℝ} {b : ℝ} (hb : 0 < b)
    (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 b)) (hφ_fd0 : fderiv ℝ φ 0 = 0) :
    HasFDerivAt (collarMap φ) (ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E))) 0 := by
  have h0 := hasFDerivAt_collarMap_zero_fst hφ_cd (Metric.mem_ball_self hb)
  have hgrad0 : gradient φ 0 = 0 := by simp [_root_.gradient, hφ_fd0]
  have hL_id :
      ((WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (((fderiv ℝ φ 0).comp (WithLp.sndL 2 ℝ ℝ E) + WithLp.fstL 2 ℝ ℝ E).prod
          (WithLp.sndL 2 ℝ ℝ E - (WithLp.fstL 2 ℝ ℝ E).smulRight (gradient φ 0)))) =
      ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E)) := by
    ext v
    simp [hφ_fd0, hgrad0]; rfl
  rw [hL_id] at h0
  have hz0 : WithLp.toLp 2 ((0 : ℝ), (0 : E)) = (0 : WithLp 2 (ℝ × E)) := rfl
  rwa [hz0] at h0

/-- Chain rule for conjugation by `eSplit`. -/
private lemma fderiv_conj_eSplit {f : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    {z : WithLp 2 (ℝ × E)} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun w ↦ eSplit (f (eSplit.symm w))) (eSplit z) =
      eSplit.toContinuousLinearMap.comp
        ((fderiv ℝ f z).comp eSplit.symm.toContinuousLinearMap) := by
  have h2 : DifferentiableAt ℝ (fun w ↦ eSplit (f w)) (eSplit.symm (eSplit z)) := by
    rw [eSplit.symm_apply_apply]; exact eSplit.toContinuousLinearMap.differentiableAt.comp z hf
  change fderiv ℝ ((fun w ↦ eSplit (f w)) ∘ eSplit.symm) (eSplit z) = _
  rw [fderiv_comp (eSplit z) h2 eSplit.symm.toContinuousLinearMap.differentiableAt,
    eSplit.symm_apply_apply]
  change (fderiv ℝ (eSplit.toContinuousLinearMap ∘ f) z).comp
    (fderiv ℝ eSplit.symm.toContinuousLinearMap (eSplit z)) = _
  rw [fderiv_comp z eSplit.toContinuousLinearMap.differentiableAt hf,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_assoc]

/-- In `eSplit` coordinates, the Jacobian matrix of `eSplit ∘ collarMap φ ∘ eSplit.symm` at
`eSplit (0, y)` is `boundaryJacobianMat (fun m ↦ ⟪∇φ y, stdOrthonormalBasis ℝ E m⟫)`. -/
private lemma matOfCLM_collarMap_zero_fst {φ : E → ℝ} {b : ℝ}
    (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 b)) {y : E} (hy : y ∈ Metric.ball 0 b) :
    matOfCLM (fderiv ℝ (fun w ↦ eSplit (collarMap φ (eSplit.symm w)))
      (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))) =
      boundaryJacobianMat (fun m ↦ ⟪gradient φ y, stdOrthonormalBasis ℝ E m⟫_ℝ) := by
  set bE := stdOrthonormalBasis ℝ E
  set z₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), y)
  have hfd_col := hasFDerivAt_collarMap_zero_fst hφ_cd hy
  rw [fderiv_conj_eSplit hfd_col.differentiableAt]
  ext i j
  rw [matOfCLM_apply]
  change (eSplit ((fderiv ℝ (collarMap φ) z₀)
    (eSplit.symm (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j)))) i =
    boundaryJacobianMat (fun m ↦ ⟪gradient φ y, bE m⟫_ℝ) i j
  have he_ej : eSplit.symm (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j) =
      Fin.cases (WithLp.toLp 2 ((1 : ℝ), (0 : E)))
        (fun k ↦ WithLp.toLp 2 ((0 : ℝ), bE k)) j := by
    apply eSplit.injective
    rw [eSplit.apply_symm_apply]
    refine Fin.cases ?_ ?_ j
    · exact eSplit_basis_zero.symm
    · intro k; exact (eSplit_basis_succ k).symm
  rw [he_ej, hfd_col.fderiv]
  refine Fin.cases ?_ ?_ j
  · have hval :
        ((WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (((fderiv ℝ φ y).comp (WithLp.sndL 2 ℝ ℝ E) + WithLp.fstL 2 ℝ ℝ E).prod
            (WithLp.sndL 2 ℝ ℝ E - (WithLp.fstL 2 ℝ ℝ E).smulRight (gradient φ y))))
          (WithLp.toLp 2 ((1 : ℝ), (0 : E))) =
          WithLp.toLp 2 ((1 : ℝ), -gradient φ y) := by
      apply WithLp.ofLp_injective; apply Prod.ext <;> simp
    rw [Fin.cases_zero, hval]
    refine Fin.cases ?_ ?_ i
    · simp [boundaryJacobianMat, eSplit_apply_zero]
    · intro m
      simp [boundaryJacobianMat, eSplit_apply_succ, bE, OrthonormalBasis.repr_apply_apply]
  · intro k
    have hval :
        ((WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (((fderiv ℝ φ y).comp (WithLp.sndL 2 ℝ ℝ E) + WithLp.fstL 2 ℝ ℝ E).prod
            (WithLp.sndL 2 ℝ ℝ E - (WithLp.fstL 2 ℝ ℝ E).smulRight (gradient φ y))))
          (WithLp.toLp 2 ((0 : ℝ), bE k)) =
          WithLp.toLp 2 (fderiv ℝ φ y (bE k), bE k) := by
      apply WithLp.ofLp_injective; apply Prod.ext <;> simp
    rw [Fin.cases_succ, hval]
    refine Fin.cases ?_ ?_ i
    · simp only [boundaryJacobianMat, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        eSplit_apply_zero]
      exact (inner_gradient_left (f := φ) (x := y) (y := bE k)).symm
    · intro m
      simp only [boundaryJacobianMat, Matrix.of_apply, Fin.cases_succ, eSplit_apply_succ,
        OrthonormalBasis.repr_apply_apply, bE]
      exact orthonormal_iff_ite.1 bE.orthonormal m k

end CollarCalculus

section OrthogonalCollar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An orthogonal collar chart around a boundary point `x₀ ∈ ∂Ω₀` of a smooth bounded convex
domain `Ω₀ = {ψ < 0}`. It bundles:
* the smooth Lipschitz graph chart `(e, φ, a, b)` with `‖∇φ‖ ≤ 1/2`,
* the collar diffeomorphism `Φ(t, y) = e⁻¹(φ(y) + t, y - t ∇φ(y))` and its smooth inverse `Φ_inv`
  with `W^{3,2}` change-of-variables bounds on `U_pos ↔ V_pos` and `V_small_pos → U_small_pos`,
* the globally defined `C^∞` symmetric uniformly elliptic matrix extension `A` satisfying
  `A(eSplit (0, y))_{0, j} = δ_{0, j}` everywhere on `{0} × E` and matching the exact pullback
  Dirichlet form on `U_inner`, and
* the compactly supported smooth Jacobian extension `jac_ext` matching `|det DΦ|` on `U_inner`. -/
structure OrthogonalCollarChart (Ω₀ : Opens (WithLp 2 (ℝ × E)))
    (ψ : WithLp 2 (ℝ × E) → ℝ) (x₀ : WithLp 2 (ℝ × E)) where
  /-- Half-width of the inner collar cylinder. -/
  δ : ℝ
  /-- Positivity of `δ`. -/
  hδ : 0 < δ
  /-- Graph chart affine isometry. -/
  e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)
  /-- Graph function of `∂Ω₀`. -/
  φ : E → ℝ
  /-- Graph cylinder vertical half-height. -/
  a : ℝ
  /-- Graph cylinder horizontal radius. -/
  b : ℝ
  /-- Positivity of `a`. -/
  ha_pos : 0 < a
  /-- Positivity of `b`. -/
  hb_pos : 0 < b
  /-- Lipschitz graph chart property with Lipschitz constant `1/2`. -/
  hchart : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith (1 / 2) e φ a b
  /-- Smoothness of `φ` on `ball 0 b`. -/
  hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 b)
  /-- Exact boundary surface Jacobian `√(1 + ‖∇φ y‖²)`. -/
  hφ_jac : ∀ y ∈ Metric.ball 0 b, chartBoundaryJacobian e φ y = √(1 + ‖gradient φ y‖ ^ 2)
  /-- Outer collar cylinder `(-2δ, 2δ) × ball 0 (2δ)` maps inside `{z | z.snd ∈ ball 0 b}`. -/
  h2δ_lt_b : 2 * δ < b
  /-- Outer collar image lies in `normalCylinder a b`. -/
  hcollar_sub_cyl : ∀ z ∈ normalCylinder (2 * δ) (2 * δ), collarMap φ z ∈ normalCylinder a b
  /-- Outer open domain neighborhood `Φ '' normalCylinder (2δ, 2δ)`. -/
  domNbhd : Opens (WithLp 2 (ℝ × E))
  /-- Small open domain neighborhood `Φ '' normalCylinder (δ/2, δ/2)` containing `x₀`. -/
  smallNbhd : Opens (WithLp 2 (ℝ × E))
  /-- `x₀` lies in `smallNbhd`. -/
  hx₀_small : x₀ ∈ smallNbhd
  /-- `smallNbhd ≤ domNbhd`. -/
  hV_small_le : smallNbhd ≤ domNbhd
  /-- Smooth inverse map on `domNbhd`. -/
  invMap : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)
  /-- Forward collar map sends `normalCylinder (2δ, 2δ)` into `domNbhd`. -/
  hmaps_cyl : MapsTo (fun z ↦ e.symm (collarMap φ z)) (normalCylinder (2 * δ) (2 * δ)) domNbhd
  /-- Inverse map sends `domNbhd` into `normalCylinder (2δ, 2δ)`. -/
  hmaps_inv_cyl : MapsTo invMap domNbhd (normalCylinder (2 * δ) (2 * δ))
  /-- Forward collar map sends `normalCylinder (δ/2, δ/2)` into `smallNbhd`. -/
  hmaps_small : MapsTo (fun z ↦ e.symm (collarMap φ z)) (normalCylinder (δ / 2) (δ / 2)) smallNbhd
  /-- Inverse map sends `smallNbhd` into `normalCylinder (δ/2, δ/2)`. -/
  hmaps_inv_small : MapsTo invMap smallNbhd (normalCylinder (δ / 2) (δ / 2))
  /-- Left inverse identity on `normalCylinder (2δ, 2δ)`. -/
  hleftInv : LeftInvOn invMap (fun z ↦ e.symm (collarMap φ z)) (normalCylinder (2 * δ) (2 * δ))
  /-- Right inverse identity on `domNbhd`. -/
  hrightInv : RightInvOn invMap (fun z ↦ e.symm (collarMap φ z)) domNbhd
  /-- Smoothness of `invMap` on `domNbhd`. -/
  hΦ_inv_cd : ContDiffOn ℝ ∞ invMap domNbhd
  /-- Exact flattening: `Φ z ∈ Ω₀ ↔ 0 < z.fst` on `normalCylinder (2δ, 2δ)`. -/
  hmem_iff : ∀ z ∈ normalCylinder (2 * δ) (2 * δ),
    e.symm (collarMap φ z) ∈ (Ω₀ : Set (WithLp 2 (ℝ × E))) ↔ 0 < z.fst
  /-- Forward `W^{3,2}` derivative bound constant. -/
  fwdDerivBound : ℝ
  /-- Forward `W^{3,2}` Jacobian determinant lower bound. -/
  fwdDetBound : ℝ
  /-- Forward `W^{3,2}` change-of-variables certificate on the upper collar cylinder. -/
  hΦ_cov : Wkp.IsChangeOfVariables 3
    (⟨normalCylinder (2 * δ) (2 * δ), isOpen_normalCylinder _ _⟩ ⊓ normalHalfSpace 0)
    (domNbhd ⊓ Ω₀) (fun z ↦ e.symm (collarMap φ z)) fwdDerivBound fwdDetBound
  /-- Inverse `W^{3,2}` derivative bound constant. -/
  invDerivBound : ℝ
  /-- Inverse `W^{3,2}` Jacobian determinant lower bound. -/
  invDetBound : ℝ
  /-- Inverse `W^{3,2}` change-of-variables certificate on `domNbhd ⊓ Ω₀`. -/
  hΦ_inv_cov : Wkp.IsChangeOfVariables 3
    (domNbhd ⊓ Ω₀)
    (⟨normalCylinder (2 * δ) (2 * δ), isOpen_normalCylinder _ _⟩ ⊓ normalHalfSpace 0)
    invMap invDerivBound invDetBound
  /-- Inverse `W^{3,2}` change-of-variables certificate on `smallNbhd ⊓ Ω₀`. -/
  hΦ_inv_cov_small : Wkp.IsChangeOfVariables 3
    (smallNbhd ⊓ Ω₀)
    (⟨normalCylinder (δ / 2) (δ / 2), isOpen_normalCylinder _ _⟩ ⊓ normalHalfSpace 0)
    invMap invDerivBound invDetBound
  /-- Global smooth symmetric uniformly elliptic pullback matrix on `D`. -/
  A : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
    Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ
  /-- Ellipticity lower bound. -/
  lam : ℝ
  /-- Ellipticity upper bound. -/
  Lam : ℝ
  /-- Derivative bound through order 2. -/
  Ma : ℝ
  /-- Lipschitz constant for `matrixBilinearForm ∘ A`. -/
  K : ℝ≥0
  /-- Uniform ellipticity on `halfSpaceD`. -/
  ha : PDE.UniformlyEllipticOn (halfSpaceD (E := E) : Set _) A lam Lam
  /-- Lipschitz continuity of `matrixBilinearForm ∘ A` on `halfSpaceD`. -/
  hK : LipschitzOnWith K (fun x ↦ PDE.matrixBilinearForm (A x)) (halfSpaceD (E := E))
  /-- Pointwise symmetry of `A`. -/
  ha_symm : ∀ x, (A x)ᵀ = A x
  /-- Global `C^∞` smoothness of entries of `A`. -/
  ha_cd : ∀ i j, ContDiff ℝ ∞ (fun x ↦ A x i j)
  /-- Global first-derivative bound on entries of `A`. -/
  ha_d1 : ∀ i j x v, ‖fderiv ℝ (fun y ↦ A y i j) x v‖ ≤ Ma * ‖v‖
  /-- Global second-derivative bound on entries of `A`. -/
  ha_d2 : ∀ i j x v w,
    ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y v) x w‖ ≤ Ma * ‖v‖ * ‖w‖
  /-- Exact boundary orthogonality normalization `A(eSplit (0, y))_{0, j} = δ_{0, j}`. -/
  ha_bdry : ∀ y : E, ∀ j : Fin (finrank ℝ E + 1),
    A (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) 0 j = if j = 0 then 1 else 0
  /-- Pointwise Dirichlet-form pullback identity on the inner cylinder `normalCylinder δ δ`. -/
  hA_pullback : ∀ z ∈ normalCylinder δ δ, ∀ g₁ g₂ : WithLp 2 (ℝ × E),
    (eSplit ((fderiv ℝ (fun w ↦ e.symm (collarMap φ w)) z).adjoint g₁)) ⬝ᵥ
      (A (eSplit z) *ᵥ eSplit ((fderiv ℝ (fun w ↦ e.symm (collarMap φ w)) z).adjoint g₂)) =
      |(fderiv ℝ (fun w ↦ e.symm (collarMap φ w)) z).det| * ⟪g₁, g₂⟫_ℝ
  /-- Smooth compactly supported Jacobian extension matching `|det DΦ|` on `normalCylinder δ δ`. -/
  jacExt : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ
  /-- Global smoothness of `jacExt`. -/
  hjac_cd : ContDiff ℝ ∞ jacExt
  /-- Compact support of `jacExt`. -/
  hjac_cpt : HasCompactSupport jacExt
  /-- Exact match with `|det DΦ|` on `normalCylinder δ δ`. -/
  hjac_eq : ∀ z ∈ normalCylinder δ δ,
    jacExt (eSplit z) = |(fderiv ℝ (fun w ↦ e.symm (collarMap φ w)) z).det|

/-- The forward collar diffeomorphism associated to an `OrthogonalCollarChart`. -/
def OrthogonalCollarChart.Φ {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀) :
    WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun z ↦ C.e.symm (collarMap C.φ z)

@[simp]
theorem OrthogonalCollarChart.Φ_apply {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀) (z : WithLp 2 (ℝ × E)) :
    C.Φ z = C.e.symm (collarMap C.φ z) := rfl

/-- Helper: global `C^∞` extension of a `C^∞` function on an open set `U` by a bump cutoff `θ`
with `tsupport θ ⊆ U`, interpolating with a constant `c`. -/
private lemma contDiff_cutoff_interp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {θ : X → ℝ} (hθ_cd : ContDiff ℝ ∞ θ) (hθ_sub : tsupport θ ⊆ U) (c : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ θ x * f x + (1 - θ x) * c) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact ((hθ_cd.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))).add
      ((contDiffAt_const.sub hθ_cd.contDiffAt).mul contDiffAt_const))
  · have hnot : x ∉ tsupport θ := fun hm ↦ hx (hθ_sub hm)
    have hθ0 : θ =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport θ).isOpen_compl.mem_nhds hnot)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [hθ0] with y hy
    simp [hy]

/-- Helper: a globally `C^∞` function that agrees with a constant outside a compact set `K`
has uniformly bounded first and second derivatives. -/
private lemma exists_deriv_bounds_of_eq_const_outside_compact
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (hf : ContDiff ℝ ∞ f) {K : Set X} (hK : IsCompact K) {c : ℝ}
    (hconst : ∀ x ∉ K, f x = c) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ x v, ‖fderiv ℝ f x v‖ ≤ M * ‖v‖) ∧
      (∀ x v w, ‖fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w‖ ≤ M * ‖v‖ * ‖w‖) := by
  have hfd1_cpt : HasCompactSupport (fderiv ℝ f) := by
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
    by_contra hxK
    have hev : f =ᶠ[𝓝 x] fun _ ↦ c :=
      Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ hconst y hy
    have h0 : fderiv ℝ f x = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    exact hx h0
  have hfd1_cd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hfd2_cpt : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := hfd1_cpt.fderiv ℝ
  have hfd2_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hfd1_cd.fderiv_right (by simp)
  obtain ⟨M1, hM1⟩ := hfd1_cpt.exists_bound_of_continuous hfd1_cd.continuous
  obtain ⟨M2, hM2⟩ := hfd2_cpt.exists_bound_of_continuous hfd2_cd.continuous
  refine ⟨max 0 (max M1 M2), le_max_left _ _, fun x v ↦ ?_, fun x v w ↦ ?_⟩
  · have h1 := (hM1 x).trans ((le_max_left M1 M2).trans (le_max_right 0 _))
    exact ((fderiv ℝ f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
  · have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
        (hfd1_cd.differentiable (by simp) x).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have hM2_le : M2 ≤ max 0 (max M1 M2) := (le_max_right M1 M2).trans (le_max_right 0 _)
    have h1 : ‖fderiv ℝ (fderiv ℝ f) x w v‖ ≤ M2 * ‖w‖ * ‖v‖ :=
      ((fderiv ℝ (fderiv ℝ f) x w).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ f) x).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hM2 x) (norm_nonneg w))) (norm_nonneg v))
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM2_le (norm_nonneg w)) (norm_nonneg v)
    nlinarith [norm_nonneg v, norm_nonneg w]

/-- Entrywise bound for the bilinear form `(WithLp.ofLp η) ⬝ᵥ (M *ᵥ WithLp.ofLp ξ)`. -/
private lemma abs_dotProduct_mulVec_le_of_entry_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i j, |M i j| ≤ C) (η ξ : EuclideanSpace ℝ (Fin m)) :
    |(WithLp.ofLp η) ⬝ᵥ (M *ᵥ (WithLp.ofLp ξ))| ≤ (m : ℝ) ^ 2 * C * ‖η‖ * ‖ξ‖ := by
  have hsum : (WithLp.ofLp η) ⬝ᵥ (M *ᵥ (WithLp.ofLp ξ)) = ∑ i, ∑ j, M i j * η i * ξ j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  calc |∑ i, ∑ j, M i j * η i * ξ j|
      ≤ ∑ i, ∑ j, |M i j * η i * ξ j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, C * ‖η‖ * ‖ξ‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hηi : |η i| ≤ ‖η‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i
        have hξj : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
        exact mul_le_mul (mul_le_mul (hM i j) hηi (abs_nonneg _) hC) hξj
          (abs_nonneg _) (by positivity)
    _ = (m : ℝ) ^ 2 * C * ‖η‖ * ‖ξ‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Fréchet derivative of an affine isometry equivalence is its linear part. -/
private lemma hasFDerivAt_affineIsometryEquiv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (f : X ≃ᵃⁱ[ℝ] X) (x : X) :
    HasFDerivAt (f : X → X) f.linearIsometryEquiv.toContinuousLinearMap x := by
  have hfun : (f : X → X) = fun w ↦ f.linearIsometryEquiv w + f 0 := funext fun w ↦ by
    simpa [vadd_eq_add] using f.map_vadd (0 : X) w
  rw [hfun]; exact f.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.add_const (f 0)

/-- An affine isometry equivalence is globally `C^∞`. -/
private lemma contDiff_affineIsometryEquiv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (f : X ≃ᵃⁱ[ℝ] X) : ContDiff ℝ ∞ (f : X → X) := by
  have hfun : (f : X → X) = fun w ↦ f.linearIsometryEquiv w + f 0 := funext fun w ↦ by
    simpa [vadd_eq_add] using f.map_vadd (0 : X) w
  rw [hfun]; exact f.linearIsometryEquiv.toContinuousLinearMap.contDiff.add contDiff_const

/-- Continuity of `iteratedFDeriv ℝ k f` on an open set where `f` is `C^∞`. -/
private lemma continuousOn_iteratedFDeriv_of_contDiffOn {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {s : Set X}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (k : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ k f) s :=
  (hf.continuousOn_iteratedFDerivWithin (by simp) hs.uniqueDiffOn).congr
    fun _ hx ↦ (iteratedFDerivWithin_of_isOpen k hs hx).symm

omit [FiniteDimensional ℝ E] in
/-- Uniform ellipticity, Lipschitz continuity, smoothness, and global derivative bounds through
order 2 for `θ • pullbackMatrix (matOfCLM (DΦ_D)) + (1 - θ) • 1`. -/
private lemma collar_pullback_elliptic
    {Φ_D : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → EuclideanSpace ℝ (Fin (finrank ℝ E + 1))}
    {U_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))}
    (hU_D_open : IsOpen U_D)
    (hfd_D_cd : ContDiffOn ℝ ∞ (fderiv ℝ Φ_D) U_D)
    (hJ_entries_cd : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ matOfCLM (fderiv ℝ Φ_D x) i j) U_D)
    (hdet_J_gt : ∀ x ∈ U_D, (1 / 2 : ℝ) < (matOfCLM (fderiv ℝ Φ_D x)).det)
    {θ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hθ_cd : ContDiff ℝ ∞ θ) (hθ_01 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1)
    (hθ_tsupp : tsupport θ ⊆ U_D) (hθ_cpt : HasCompactSupport θ)
    {A : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
        Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ}
    (hA_eq : ∀ x, A x =
      θ x • pullbackMatrix (matOfCLM (fderiv ℝ Φ_D x)) + (1 - θ x) • (1 : Matrix _ _ ℝ)) :
    ∃ (lam Lam Ma : ℝ) (K : ℝ≥0),
      PDE.UniformlyEllipticOn (halfSpaceD (E := E) : Set _) A lam Lam ∧
      LipschitzOnWith K (fun x ↦ PDE.matrixBilinearForm (A x)) (halfSpaceD (E := E)) ∧
      (∀ x, (A x)ᵀ = A x) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x ↦ A x i j)) ∧
      (∀ i j x v, ‖fderiv ℝ (fun y ↦ A y i j) x v‖ ≤ Ma * ‖v‖) ∧
      (∀ i j x v w,
        ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y v) x w‖ ≤ Ma * ‖v‖ * ‖w‖) := by
  let D := EuclideanSpace ℝ (Fin (finrank ℝ E + 1))
  set J_mat : D → Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ :=
    fun x ↦ matOfCLM (fderiv ℝ Φ_D x)
  have ha_symm : ∀ x, (A x)ᵀ = A x := fun x ↦ by
    simp only [hA_eq, Matrix.transpose_add, Matrix.transpose_smul, pullbackMatrix_transpose,
      Matrix.transpose_one]
  have ha_cd : ∀ i j, ContDiff ℝ ∞ (fun x ↦ A x i j) := fun i j ↦ by
    have hraw : ContDiffOn ℝ ∞ (fun x ↦ pullbackMatrix (J_mat x) i j) U_D :=
      contDiffOn_pullbackMatrix_of_entries hJ_entries_cd
        (fun x hx ↦ (lt_trans (by norm_num) (hdet_J_gt x hx)).ne') i j
    have hfun : (fun x ↦ A x i j) =
        fun x ↦ θ x * pullbackMatrix (J_mat x) i j + (1 - θ x) * (1 : Matrix _ _ ℝ) i j :=
      funext fun x ↦ by simp [hA_eq, J_mat]
    rw [hfun]; exact contDiff_cutoff_interp hU_D_open hraw hθ_cd hθ_tsupp ((1 : Matrix _ _ ℝ) i j)
  have hA_deriv_entry : ∀ i j, ∃ M : ℝ, 0 ≤ M ∧
      (∀ x v, ‖fderiv ℝ (fun y ↦ A y i j) x v‖ ≤ M * ‖v‖) ∧
      (∀ x v w, ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y v) x w‖ ≤ M * ‖v‖ * ‖w‖) :=
    fun i j ↦ exists_deriv_bounds_of_eq_const_outside_compact (ha_cd i j) hθ_cpt
      (c := (1 : Matrix _ _ ℝ) i j) fun x hx ↦ by
        simp [hA_eq, image_eq_zero_of_notMem_tsupport hx]
  choose Mentry hMentry_nn hMentry_d1 hMentry_d2 using hA_deriv_entry
  set Ma : ℝ := Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ (fun p : Fin (finrank ℝ E + 1) ×
      Fin (finrank ℝ E + 1) ↦ Mentry p.1 p.2)
  have hMa_nn : 0 ≤ Ma := (hMentry_nn 0 0).trans (Finset.le_sup'
    (f := fun p : Fin (finrank ℝ E + 1) × Fin (finrank ℝ E + 1) ↦ Mentry p.1 p.2)
    (Finset.mem_univ ((0 : Fin _), (0 : Fin _))))
  have ha_d1 : ∀ i j x v, ‖fderiv ℝ (fun y ↦ A y i j) x v‖ ≤ Ma * ‖v‖ := fun i j x v ↦
    (hMentry_d1 i j x v).trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' (f := fun p : Fin (finrank ℝ E + 1) × Fin (finrank ℝ E + 1) ↦
        Mentry p.1 p.2) (Finset.mem_univ (i, j))) (norm_nonneg v))
  have ha_d2 : ∀ i j x v w,
      ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y v) x w‖ ≤ Ma * ‖v‖ * ‖w‖ :=
    fun i j x v w ↦ (hMentry_d2 i j x v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Finset.le_sup'
        (f := fun p : Fin (finrank ℝ E + 1) × Fin (finrank ℝ E + 1) ↦ Mentry p.1 p.2)
        (Finset.mem_univ (i, j))) (norm_nonneg v)) (norm_nonneg w))
  set K : ℝ≥0 := ⟨((finrank ℝ E + 1 : ℕ) : ℝ) ^ 2 * Ma, by positivity⟩
  have hK : LipschitzOnWith K (fun x ↦ PDE.matrixBilinearForm (A x)) (halfSpaceD (E := E)) := by
    refine (LipschitzWith.of_dist_le_mul (K := K) fun x₁ x₂ ↦ ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
    have hdiff : ((PDE.matrixBilinearForm (A x₁) - PDE.matrixBilinearForm (A x₂)) η) ξ =
        (WithLp.ofLp η) ⬝ᵥ ((A x₁ - A x₂) *ᵥ (WithLp.ofLp ξ)) := by
      simp only [sub_apply, PDE.matrixBilinearForm_apply, Matrix.sub_mulVec, dotProduct_sub]
    rw [Real.norm_eq_abs, hdiff]
    have hent_lip : ∀ i j, |(A x₁ - A x₂) i j| ≤ Ma * ‖x₁ - x₂‖ := fun i j ↦ by
      simpa only [Matrix.sub_apply, Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun y ↦ A y i j) (s := Set.univ)
          (C := Ma) (fun y _ ↦ (ha_cd i j).differentiable (by simp) y)
          (fun y _ ↦ ContinuousLinearMap.opNorm_le_bound _ hMa_nn fun v ↦ ha_d1 i j y v)
          convex_univ (mem_univ x₂) (mem_univ x₁)
    have hbd := abs_dotProduct_mulVec_le_of_entry_le
      (mul_nonneg hMa_nn (norm_nonneg (x₁ - x₂))) hent_lip η ξ
    have hK_val : (K : ℝ) = ((finrank ℝ E + 1 : ℕ) : ℝ) ^ 2 * Ma := rfl
    rw [hK_val]; linarith
  obtain ⟨MCJ, hMCJ⟩ := hθ_cpt.exists_bound_of_continuousOn (hfd_D_cd.continuousOn.mono hθ_tsupp)
  set CJ : ℝ := max MCJ 1
  have hCJ1 : 1 ≤ CJ := le_max_right _ _
  have hCJ : ∀ x ∈ tsupport θ, ‖fderiv ℝ Φ_D x‖ ≤ CJ := fun x hx ↦
    (hMCJ x hx).trans (le_max_left _ _)
  have hLam_ex : ∃ LamA : ℝ, 1 ≤ LamA ∧
      ∀ x ∈ tsupport θ, ∀ i j, |pullbackMatrix (J_mat x) i j| ≤ LamA := by
    have hent : ∀ i j, ∃ M : ℝ, ∀ x ∈ tsupport θ, |pullbackMatrix (J_mat x) i j| ≤ M := fun i j ↦ by
      have hcd := contDiffOn_pullbackMatrix_of_entries hJ_entries_cd
        (fun x hx ↦ (lt_trans (by norm_num) (hdet_J_gt x hx)).ne') i j
      obtain ⟨M, hM⟩ := hθ_cpt.exists_bound_of_continuousOn (hcd.continuousOn.mono hθ_tsupp)
      exact ⟨M, fun x hx ↦ by simpa [Real.norm_eq_abs] using hM x hx⟩
    choose Mpm hMpm using hent
    set Mmax := max 1 (Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
      (fun p : Fin (finrank ℝ E + 1) × Fin (finrank ℝ E + 1) ↦ Mpm p.1 p.2))
    exact ⟨Mmax, le_max_left _ _, fun x hx i j ↦
      (hMpm i j x hx).trans ((Finset.le_sup'
        (f := fun p : Fin (finrank ℝ E + 1) × Fin (finrank ℝ E + 1) ↦ Mpm p.1 p.2)
        (Finset.mem_univ (i, j))).trans (le_max_right _ _))⟩
  obtain ⟨LamA, hLamA1, hLamA⟩ := hLam_ex
  set lam : ℝ := (2 * CJ ^ 2)⁻¹
  set Lam : ℝ := max 1 (((finrank ℝ E + 1 : ℕ) : ℝ) ^ 2 * LamA)
  have hlam_pos : 0 < lam := by positivity
  have hlam_le_one : lam ≤ 1 := by rw [inv_le_one_iff₀]; right; nlinarith
  have ha : PDE.UniformlyEllipticOn (halfSpaceD (E := E) : Set D) A lam Lam := by
    refine PDE.uniformlyEllipticOn_iff.2
      ⟨hlam_pos, hlam_le_one.trans (le_max_left _ _), fun x _ ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
    · have hquad_one : (1 : Matrix _ _ ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
        simp only [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec]
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct]
      have hA_quad : (A x).toQuadraticForm' ξ =
          θ x * (pullbackMatrix (J_mat x)).toQuadraticForm' ξ + (1 - θ x) * ‖ξ‖ ^ 2 := by
        simp only [hA_eq, J_mat, Matrix.toQuadraticForm'_apply, Matrix.add_mulVec,
          Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← hquad_one,
          Matrix.one_mulVec]
      rw [hA_quad]
      by_cases hx : x ∈ tsupport θ
      · have hdet_gt : (1 / 2 : ℝ) < (J_mat x).det := hdet_J_gt x (hθ_tsupp hx)
        have hdet_ne : (J_mat x).det ≠ 0 := (lt_trans (by norm_num) hdet_gt).ne'
        set g_vec := (J_mat x).det⁻¹ • ((J_mat x)ᵀ.adjugate *ᵥ (WithLp.ofLp ξ))
        set g : D := WithLp.toLp 2 g_vec
        have hJg : (J_mat x)ᵀ *ᵥ g_vec = WithLp.ofLp ξ := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.det_transpose,
            Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
        have hquad_raw :
            (pullbackMatrix (J_mat x)).toQuadraticForm' ξ = (J_mat x).det * ‖g‖ ^ 2 := by
          rw [Matrix.toQuadraticForm'_apply, ← hJg,
            dotProduct_pullbackMatrix_transpose_mulVec hdet_ne g_vec g_vec]
          congr 1
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
          simp [g, dotProduct]
        have hξ_eq : ξ = (fderiv ℝ Φ_D x).adjoint g := by
          ext i; exact (congrFun hJg i).symm.trans (matOfCLM_transpose_mulVec _ g i)
        have hξ_le : ‖ξ‖ ≤ CJ * ‖g‖ := by
          rw [hξ_eq]
          calc ‖(fderiv ℝ Φ_D x).adjoint g‖
              ≤ ‖(fderiv ℝ Φ_D x).adjoint‖ * ‖g‖ := (fderiv ℝ Φ_D x).adjoint.le_opNorm g
            _ = ‖fderiv ℝ Φ_D x‖ * ‖g‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
            _ ≤ CJ * ‖g‖ := mul_le_mul_of_nonneg_right (hCJ x hx) (norm_nonneg g)
        have hraw_ge : lam * ‖ξ‖ ^ 2 ≤ (pullbackMatrix (J_mat x)).toQuadraticForm' ξ := by
          rw [hquad_raw]
          have hsq : ‖ξ‖ ^ 2 ≤ CJ ^ 2 * ‖g‖ ^ 2 := by
            have := mul_self_le_mul_self (norm_nonneg ξ) hξ_le; linarith
          have h1 : lam * ‖ξ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖g‖ ^ 2 := by
            have hCJ_pos : 0 < CJ ^ 2 := by positivity
            calc lam * ‖ξ‖ ^ 2 ≤ lam * (CJ ^ 2 * ‖g‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hsq hlam_pos.le
              _ = (1 / 2 : ℝ) * ‖g‖ ^ 2 := by simp only [lam]; field_simp [hCJ_pos.ne']
          nlinarith [sq_nonneg ‖g‖]
        have hθ_b := hθ_01 x
        have hlam_sq : lam * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg ‖ξ‖]
        nlinarith [hraw_ge, hlam_sq, hθ_b.1, hθ_b.2]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_add, sub_zero, one_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hlam_le_one (sq_nonneg ‖ξ‖)
    · have hbil_one : |(WithLp.ofLp η) ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ (WithLp.ofLp ξ))| ≤
          Lam * ‖η‖ * ‖ξ‖ := by
        rw [Matrix.one_mulVec, show (WithLp.ofLp η) ⬝ᵥ (WithLp.ofLp ξ) = ⟪η, ξ⟫_ℝ by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]]
        calc |⟪η, ξ⟫_ℝ| ≤ 1 * ‖η‖ * ‖ξ‖ := by simpa using abs_real_inner_le_norm η ξ
          _ ≤ Lam * ‖η‖ * ‖ξ‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg η)) (norm_nonneg ξ)
      have hA_bil : (WithLp.ofLp η) ⬝ᵥ (A x *ᵥ (WithLp.ofLp ξ)) =
          θ x * ((WithLp.ofLp η) ⬝ᵥ (pullbackMatrix (J_mat x) *ᵥ (WithLp.ofLp ξ))) +
            (1 - θ x) * ((WithLp.ofLp η) ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ (WithLp.ofLp ξ))) := by
        simp only [hA_eq, J_mat, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
      rw [hA_bil]
      by_cases hx : x ∈ tsupport θ
      · have hraw_bd : |(WithLp.ofLp η) ⬝ᵥ (pullbackMatrix (J_mat x) *ᵥ (WithLp.ofLp ξ))| ≤
            Lam * ‖η‖ * ‖ξ‖ :=
          (abs_dotProduct_mulVec_le_of_entry_le (by positivity) (hLamA x hx) η ξ).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg η)) (norm_nonneg ξ))
        have hθ_b := hθ_01 x
        have h1m : 0 ≤ 1 - θ x := sub_nonneg.2 hθ_b.2
        calc |θ x * ((WithLp.ofLp η) ⬝ᵥ (pullbackMatrix (J_mat x) *ᵥ (WithLp.ofLp ξ))) +
              (1 - θ x) * ((WithLp.ofLp η) ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ (WithLp.ofLp ξ)))|
            ≤ θ x * |(WithLp.ofLp η) ⬝ᵥ (pullbackMatrix (J_mat x) *ᵥ (WithLp.ofLp ξ))| +
              (1 - θ x) * |(WithLp.ofLp η) ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ (WithLp.ofLp ξ))| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_nonneg hθ_b.1, abs_of_nonneg h1m]
          _ ≤ θ x * (Lam * ‖η‖ * ‖ξ‖) + (1 - θ x) * (Lam * ‖η‖ * ‖ξ‖) := by nlinarith
          _ = Lam * ‖η‖ * ‖ξ‖ := by ring
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_add, sub_zero, one_mul]
        exact hbil_one
  exact ⟨lam, Lam, Ma, K, ha, hK, ha_symm, ha_cd, ha_d1, ha_d2⟩

/-- Smooth `[0, 1]`-valued product bump on `D` equal to `1` on `eSplit '' normalCylinder δ δ` and
compactly supported inside `eSplit '' normalCylinder (2 * δ) (2 * δ)`. -/
private lemma exists_cylinder_bump_D {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ,
      ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      (∀ z ∈ normalCylinder (E := E) δ δ, θ (eSplit z) = 1) ∧
      tsupport θ ⊆ eSplit '' normalCylinder (E := E) (2 * δ) (2 * δ) ∧
      HasCompactSupport θ := by
  let b1 : ContDiffBump (0 : ℝ) := ⟨δ, 3 * δ / 2, hδ, by linarith⟩
  let b2 : ContDiffBump (0 : E) := ⟨δ, 3 * δ / 2, hδ, by linarith⟩
  let f1 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ := fun x ↦ (eSplit.symm x).fst
  let f2 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → E := fun x ↦ (eSplit.symm x).snd
  have hf1 : ContDiff ℝ ∞ f1 :=
    (WithLp.fstL 2 ℝ ℝ E).contDiff.comp (eSplit (E := E)).symm.contDiff
  have hf2 : ContDiff ℝ ∞ f2 :=
    (WithLp.sndL 2 ℝ ℝ E).contDiff.comp (eSplit (E := E)).symm.contDiff
  let θ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ := fun x ↦ b1 (f1 x) * b2 (f2 x)
  have hK_closed : IsClosed (f1 ⁻¹' Metric.closedBall 0 (3 * δ / 2) ∩
      f2 ⁻¹' Metric.closedBall 0 (3 * δ / 2)) :=
    (Metric.isClosed_closedBall.preimage hf1.continuous).inter
      (Metric.isClosed_closedBall.preimage hf2.continuous)
  have hsupp_sub : Function.support θ ⊆
      f1 ⁻¹' Metric.closedBall 0 (3 * δ / 2) ∩ f2 ⁻¹' Metric.closedBall 0 (3 * δ / 2) :=
    fun x hx ↦ ⟨by simpa [b1.tsupport_eq] using subset_tsupport b1 (left_ne_zero_of_mul hx),
      by simpa [b2.tsupport_eq] using subset_tsupport b2 (right_ne_zero_of_mul hx)⟩
  have hts : tsupport θ ⊆ eSplit '' normalCylinder (E := E) (2 * δ) (2 * δ) :=
    (closure_minimal hsupp_sub hK_closed).trans fun x ⟨h1, h2⟩ ↦ by
      rw [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at h2
      exact ⟨eSplit.symm x, mem_normalCylinder.2 ⟨by linarith [(abs_le.1 h1).1],
        by linarith [(abs_le.1 h1).2], by linarith⟩, eSplit.apply_symm_apply x⟩
  refine ⟨θ, (b1.contDiff.comp hf1).mul (b2.contDiff.comp hf2),
    fun x ↦ ⟨mul_nonneg b1.nonneg b2.nonneg, by
      have := b1.nonneg (x := f1 x); have := b1.le_one (x := f1 x)
      have := b2.nonneg (x := f2 x); have := b2.le_one (x := f2 x)
      dsimp only [θ]; nlinarith⟩,
    fun z hz ↦ ?_, hts,
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) (4 * δ)) ?_⟩
  · have hm := mem_normalCylinder.1 hz
    have h1 : b1 z.fst = 1 := b1.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact (abs_lt.2 ⟨hm.1, hm.2.1⟩).le)
    have h2 : b2 z.snd = 1 := b2.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hm.2.2.le)
    simp [θ, f1, f2, eSplit.symm_apply_apply, h1, h2]
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := hts (subset_tsupport θ hx)
    have hm := mem_normalCylinder.1 hz
    have h1 : |z.fst| ≤ 2 * δ := (abs_lt.2 ⟨hm.1, hm.2.1⟩).le
    rw [Metric.mem_closedBall, dist_zero_right, eSplit.norm_map, WithLp.prod_norm_eq_of_L2]
    have hsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 ≤ (4 * δ) ^ 2 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg z.fst, norm_nonneg z.snd, hm.2.2]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Pure linear-algebra identity expressing the pullback quadratic form of `pullbackMatrix` on
conjugated linear operators via `eSplit` and an affine isometry `e`. -/
private lemma pullbackMatrix_dotProduct_adjoint_eSplit
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    {L L_Φ : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    {L_D : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ E + 1))}
    (hL_Φ : L_Φ = e.symm.linearIsometryEquiv.toContinuousLinearMap.comp L)
    (hL_D : L_D = (eSplit (E := E)).toContinuousLinearMap.comp
      (L.comp (eSplit (E := E)).symm.toContinuousLinearMap))
    (hdet_pos : 0 < L.det) (g₁ g₂ : WithLp 2 (ℝ × E)) :
    (eSplit (L_Φ.adjoint g₁)) ⬝ᵥ
      (pullbackMatrix (matOfCLM L_D) *ᵥ eSplit (L_Φ.adjoint g₂)) =
      |L_Φ.det| * ⟪g₁, g₂⟫_ℝ := by
  have hdet_D : (matOfCLM L_D).det = L.det := by
    rw [det_matOfCLM, hL_D]
    exact LinearMap.det_conj (L : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))
      (eSplit (E := E)).toLinearEquiv
  have hdet_Φ : |L_Φ.det| = |L.det| := by
    rw [hL_Φ]
    change |(e.symm.linearIsometryEquiv.toLinearEquiv.toLinearMap.comp
      (L : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))).det| = _
    rw [LinearMap.det_comp, abs_mul, abs_det_linearIsometryEquiv _, one_mul]
  have hadj : ∀ g : WithLp 2 (ℝ × E), eSplit (L_Φ.adjoint g) =
      L_D.adjoint (eSplit (e.linearIsometryEquiv g)) := fun g ↦ by
    apply ext_inner_left ℝ; intro w
    rw [ContinuousLinearMap.adjoint_inner_right, ← (eSplit (E := E)).symm.inner_map_map,
      eSplit.symm_apply_apply, ContinuousLinearMap.adjoint_inner_right, hL_Φ, hL_D]
    rw [← e.linearIsometryEquiv.inner_map_map]
    change ⟪e.linearIsometryEquiv (e.symm.linearIsometryEquiv (L (eSplit.symm w))),
      e.linearIsometryEquiv g⟫_ℝ = ⟪eSplit (L (eSplit.symm w)), eSplit (e.linearIsometryEquiv g)⟫_ℝ
    have hlin : e.linearIsometryEquiv (e.symm.linearIsometryEquiv (L (eSplit.symm w))) =
        L (eSplit.symm w) := by
      have h1 := e.symm.map_vadd (0 : WithLp 2 (ℝ × E)) (L (eSplit.symm w))
      have h2 := e.map_vadd (e.symm 0) (e.symm.linearIsometryEquiv (L (eSplit.symm w)))
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h1
      rw [vadd_eq_add, vadd_eq_add, ← h1, e.apply_symm_apply, e.apply_symm_apply, add_zero] at h2
      exact h2.symm
    rw [hlin, (eSplit (E := E)).inner_map_map]
  set h₁ := eSplit (e.linearIsometryEquiv g₁); set h₂ := eSplit (e.linearIsometryEquiv g₂)
  rw [hadj g₁, hadj g₂]
  have hvec : ∀ v, WithLp.ofLp (L_D.adjoint v) = (matOfCLM L_D)ᵀ *ᵥ (WithLp.ofLp v) := fun v ↦
    funext fun i ↦ (matOfCLM_transpose_mulVec L_D v i).symm
  change (WithLp.ofLp (L_D.adjoint h₁)) ⬝ᵥ
    (pullbackMatrix (matOfCLM L_D) *ᵥ (WithLp.ofLp (L_D.adjoint h₂))) = _
  rw [hvec h₁, hvec h₂,
    dotProduct_pullbackMatrix_transpose_mulVec (hdet_D.symm ▸ hdet_pos).ne']
  have hdot_in : (WithLp.ofLp h₁) ⬝ᵥ (WithLp.ofLp h₂) = ⟪g₁, g₂⟫_ℝ := by
    rw [show (WithLp.ofLp h₁) ⬝ᵥ (WithLp.ofLp h₂) = ⟪h₁, h₂⟫_ℝ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]]
    exact ((eSplit (E := E)).inner_map_map _ _).trans (e.linearIsometryEquiv.inner_map_map g₁ g₂)
  rw [hdot_in, hdet_D, hdet_Φ, abs_of_pos hdet_pos]

/-- Global smooth symmetric uniformly elliptic pullback matrix `A` and compactly supported smooth
Jacobian extension `jac_ext` associated to `z ↦ e.symm (collarMap φ z)`. -/
private lemma exists_collar_pullback_ext
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {φ : E → ℝ} {b δ : ℝ}
    (hδ : 0 < δ) (h2δ_lt_b : 2 * δ < b)
    (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 b))
    (hK_det : ∀ z : WithLp 2 (ℝ × E), |z.fst| ≤ 2 * δ → ‖z.snd‖ ≤ 2 * δ →
      (1 / 2 : ℝ) < (fderiv ℝ (collarMap φ) z).det) :
    ∃ (A : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
        Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ)
      (lam Lam Ma : ℝ) (K : ℝ≥0)
      (jac_ext : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ),
      PDE.UniformlyEllipticOn (halfSpaceD (E := E) : Set _) A lam Lam ∧
      LipschitzOnWith K (fun x ↦ PDE.matrixBilinearForm (A x)) (halfSpaceD (E := E)) ∧
      (∀ x, (A x)ᵀ = A x) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x ↦ A x i j)) ∧
      (∀ i j x v, ‖fderiv ℝ (fun y ↦ A y i j) x v‖ ≤ Ma * ‖v‖) ∧
      (∀ i j x v w,
        ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y v) x w‖ ≤ Ma * ‖v‖ * ‖w‖) ∧
      (∀ y : E, ∀ j : Fin (finrank ℝ E + 1),
        A (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) 0 j = if j = 0 then 1 else 0) ∧
      (∀ z ∈ normalCylinder δ δ, ∀ g₁ g₂ : WithLp 2 (ℝ × E),
        (eSplit ((fderiv ℝ (fun w ↦ e.symm (collarMap φ w)) z).adjoint g₁)) ⬝ᵥ
          (A (eSplit z) *ᵥ eSplit ((fderiv ℝ (fun w ↦ e.symm (collarMap φ w)) z).adjoint g₂)) =
          |(fderiv ℝ (fun w ↦ e.symm (collarMap φ w)) z).det| * ⟪g₁, g₂⟫_ℝ) ∧
      ContDiff ℝ ∞ jac_ext ∧
      HasCompactSupport jac_ext ∧
      (∀ z ∈ normalCylinder δ δ,
        jac_ext (eSplit z) = |(fderiv ℝ (fun w ↦ e.symm (collarMap φ w)) z).det|) := by
  let X := WithLp 2 (ℝ × E)
  let D := EuclideanSpace ℝ (Fin (finrank ℝ E + 1))
  set S_ball : Set X := {z : X | z.snd ∈ Metric.ball (0 : E) b}
  have hS_open : IsOpen S_ball := Metric.isOpen_ball.preimage (WithLp.sndL 2 ℝ ℝ E).continuous
  have hcol_cd : ContDiffOn ℝ ∞ (collarMap φ) S_ball := contDiffOn_collarMap hφ_cd
  set U_cyl : Opens X := ⟨normalCylinder (2 * δ) (2 * δ), isOpen_normalCylinder _ _⟩
  have hU_cyl_bd : ∀ z ∈ (U_cyl : Set X), |z.fst| ≤ 2 * δ ∧ ‖z.snd‖ ≤ 2 * δ := fun z hz ↦ by
    have hm := mem_normalCylinder.1 hz; exact ⟨(abs_lt.2 ⟨hm.1, hm.2.1⟩).le, hm.2.2.le⟩
  have hU_cyl_S : (U_cyl : Set X) ⊆ S_ball := fun z hz ↦ by
    change z.snd ∈ Metric.ball (0 : E) b
    rw [Metric.mem_ball, dist_zero_right]; linarith [(hU_cyl_bd z hz).2]
  set Φ : X → X := fun z ↦ e.symm (collarMap φ z)
  have hfd_Φ_eq : ∀ z ∈ S_ball, fderiv ℝ Φ z =
      e.symm.linearIsometryEquiv.toContinuousLinearMap.comp (fderiv ℝ (collarMap φ) z) :=
    fun z hz ↦ ((hasFDerivAt_affineIsometryEquiv e.symm (collarMap φ z)).comp z
      ((hcol_cd.contDiffAt (hS_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hΦ_det_eq : ∀ z ∈ S_ball,
      |(fderiv ℝ Φ z).det| = |(fderiv ℝ (collarMap φ) z).det| := fun z hz ↦ by
    rw [hfd_Φ_eq z hz]
    change |(e.symm.linearIsometryEquiv.toLinearEquiv.toLinearMap.comp
      (fderiv ℝ (collarMap φ) z : X →ₗ[ℝ] X)).det| = _
    rw [LinearMap.det_comp, abs_mul, abs_det_linearIsometryEquiv _, one_mul]
  set Φ_D : D → D := fun x ↦ eSplit (collarMap φ (eSplit.symm x))
  set U_D : Set D := eSplit '' (U_cyl : Set X)
  have hU_D_eq : U_D = eSplit.symm ⁻¹' (U_cyl : Set X) := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy,
      fun hx ↦ ⟨eSplit.symm x, hx, eSplit.apply_symm_apply x⟩⟩
  have hU_D_open : IsOpen U_D := hU_D_eq ▸ U_cyl.isOpen.preimage eSplit.symm.continuous
  have hU_D_S : MapsTo eSplit.symm U_D S_ball := by
    rintro _ ⟨z, hz, rfl⟩; simpa using hU_cyl_S hz
  have hΦ_D_cd : ContDiffOn ℝ ∞ Φ_D U_D :=
    (eSplit (E := E)).contDiff.comp_contDiffOn
      (hcol_cd.comp (eSplit (E := E)).symm.contDiff.contDiffOn hU_D_S)
  have hfd_D_cd : ContDiffOn ℝ ∞ (fderiv ℝ Φ_D) U_D := hΦ_D_cd.fderiv_of_isOpen hU_D_open (by simp)
  have hJ_entries_cd : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ matOfCLM (fderiv ℝ Φ_D x) i j) U_D :=
    fun i j ↦ by
      have hfun : (fun x ↦ matOfCLM (fderiv ℝ Φ_D x) i j) =
          fun x ↦ (fderiv ℝ Φ_D x (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j)) i :=
        funext fun x ↦ matOfCLM_apply _ i j
      rw [hfun]
      exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn
        ((ContinuousLinearMap.apply ℝ D
          (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j)).contDiff.comp_contDiffOn hfd_D_cd)
  have hfd_D_eq : ∀ z ∈ (U_cyl : Set X), fderiv ℝ Φ_D (eSplit z) =
      (eSplit (E := E)).toContinuousLinearMap.comp
        ((fderiv ℝ (collarMap φ) z).comp (eSplit (E := E)).symm.toContinuousLinearMap) :=
    fun z hz ↦ fderiv_conj_eSplit
      ((hcol_cd.contDiffAt (hS_open.mem_nhds (hU_cyl_S hz))).differentiableAt (by simp))
  have hdet_J_eq : ∀ z ∈ (U_cyl : Set X),
      (matOfCLM (fderiv ℝ Φ_D (eSplit z))).det = (fderiv ℝ (collarMap φ) z).det := fun z hz ↦ by
    rw [det_matOfCLM, hfd_D_eq z hz]
    exact LinearMap.det_conj (fderiv ℝ (collarMap φ) z : X →ₗ[ℝ] X) (eSplit (E := E)).toLinearEquiv
  have hdet_J_gt : ∀ x ∈ U_D, (1 / 2 : ℝ) < (matOfCLM (fderiv ℝ Φ_D x)).det := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hdet_J_eq z hz]; exact hK_det z (hU_cyl_bd z hz).1 (hU_cyl_bd z hz).2
  obtain ⟨θ, hθ_cd, hθ_01, hθ_one, hθ_tsupp, hθ_cpt⟩ := exists_cylinder_bump_D (E := E) hδ
  let A : D → Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ :=
    fun x ↦ θ x • pullbackMatrix (matOfCLM (fderiv ℝ Φ_D x)) + (1 - θ x) • (1 : Matrix _ _ ℝ)
  obtain ⟨lam, Lam, Ma, K, ha, hK, ha_symm, ha_cd, ha_d1, ha_d2⟩ :=
    collar_pullback_elliptic hU_D_open hfd_D_cd hJ_entries_cd hdet_J_gt hθ_cd hθ_01 hθ_tsupp hθ_cpt
      (A := A) fun _ ↦ rfl
  have hsub_cyl : ∀ z ∈ normalCylinder δ δ, z ∈ (U_cyl : Set X) := fun z hz ↦ by
    have hm := mem_normalCylinder.1 hz
    exact mem_normalCylinder.2 ⟨by linarith, by linarith, by linarith⟩
  have ha_bdry : ∀ y : E, ∀ j : Fin (finrank ℝ E + 1),
      A (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) 0 j = if j = 0 then 1 else 0 := fun y j ↦ by
    set x := eSplit (WithLp.toLp 2 ((0 : ℝ), y))
    by_cases hx : x ∈ U_D
    · have hyb : y ∈ Metric.ball (0 : E) b := by
        have h := hU_D_S hx
        rw [show eSplit.symm x = WithLp.toLp 2 ((0 : ℝ), y) from eSplit.symm_apply_apply _] at h
        exact h
      have hpm0 : pullbackMatrix (matOfCLM (fderiv ℝ Φ_D x)) 0 j = if j = 0 then 1 else 0 := by
        rw [matOfCLM_collarMap_zero_fst hφ_cd hyb]
        exact pullbackMatrix_boundaryJacobianMat_zero _ j
      simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hpm0, Matrix.one_apply]
      by_cases hj : j = 0 <;> simp [hj, Ne.symm]
    · have hθ0 : θ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hθ_tsupp hm)
      simp only [A, hθ0, zero_smul, zero_add, sub_zero, one_smul, Matrix.one_apply]
      by_cases hj : j = 0 <;> simp [hj, Ne.symm]
  have hA_pullback : ∀ z ∈ normalCylinder δ δ, ∀ g₁ g₂ : X,
      (eSplit ((fderiv ℝ Φ z).adjoint g₁)) ⬝ᵥ
        (A (eSplit z) *ᵥ eSplit ((fderiv ℝ Φ z).adjoint g₂)) =
        |(fderiv ℝ Φ z).det| * ⟪g₁, g₂⟫_ℝ := fun z hz g₁ g₂ ↦ by
    have hz_cyl := hsub_cyl z hz
    have hzK := hU_cyl_bd z hz_cyl
    rw [show A (eSplit z) = pullbackMatrix (matOfCLM (fderiv ℝ Φ_D (eSplit z))) by
      simp [A, hθ_one z hz]]
    exact pullbackMatrix_dotProduct_adjoint_eSplit e (hfd_Φ_eq z (hU_cyl_S hz_cyl))
      (hfd_D_eq z hz_cyl) (lt_trans (by norm_num) (hK_det z hzK.1 hzK.2)) g₁ g₂
  let jac_ext : D → ℝ := fun x ↦ θ x * (matOfCLM (fderiv ℝ Φ_D x)).det
  have hjac_cd : ContDiff ℝ ∞ jac_ext := by
    simpa [jac_ext] using contDiff_cutoff_interp hU_D_open
      (contDiffOn_det_of_entries hJ_entries_cd) hθ_cd hθ_tsupp 0
  have hjac_eq : ∀ z ∈ normalCylinder δ δ, jac_ext (eSplit z) = |(fderiv ℝ Φ z).det| :=
    fun z hz ↦ by
      have hz_cyl := hsub_cyl z hz; have hzK := hU_cyl_bd z hz_cyl
      simp only [jac_ext, hθ_one z hz, one_mul, hdet_J_eq z hz_cyl, hΦ_det_eq z (hU_cyl_S hz_cyl),
        abs_of_pos (lt_trans (by norm_num) (hK_det z hzK.1 hzK.2))]
  exact ⟨A, lam, Lam, Ma, K, jac_ext, ha, hK, ha_symm, ha_cd, ha_d1, ha_d2, ha_bdry, hA_pullback,
    hjac_cd, hθ_cpt.mul_right, hjac_eq⟩

/-- **Existence of an orthogonal collar chart.** Around every boundary point `x₀ ∈ ∂Ω₀` of a
smooth bounded convex domain `Ω₀ = {ψ < 0}`, there exists an `OrthogonalCollarChart` flattening
`Ω₀` to the upper half-space with exact boundary orthogonality `A(eSplit (0, y))_{0, j} = δ_{0, j}`
and `W^{3,2}` change-of-variables bounds. -/
theorem IsSmoothConvexDomain.exists_orthogonalCollarChart
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {x₀ : WithLp 2 (ℝ × E)}
    (hx₀ : x₀ ∈ frontier (Ω₀ : Set (WithLp 2 (ℝ × E)))) :
    Nonempty (OrthogonalCollarChart Ω₀ ψ x₀) := by
  let X := WithLp 2 (ℝ × E)
  have hhalf_pos : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  obtain ⟨e, φ, a, b, he_x₀, ha, hb, hφ0, hφ_fd0, -, hchart, hφ_cd, hφ_sm, -, hφ_jac⟩ :=
    h.exists_smoothGraphChart hhalf_pos hx₀
  have hgrad_le : ∀ y : E, ‖gradient φ y‖ ≤ 1 / 2 := fun y ↦ by
    have hfd_le : ‖fderiv ℝ φ y‖ ≤ (1 / 2 : ℝ) := by
      simpa using norm_fderiv_le_of_lipschitz ℝ hchart.toIsLipschitzChart.lipschitzWith (x₀ := y)
    have hgn : ‖gradient φ y‖ = ‖fderiv ℝ φ y‖ :=
      LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ y)
    rwa [hgn]
  -- Construct local diffeomorphism `H` for `collarMap φ` around `0`.
  set S_ball : Set X := {z : X | z.snd ∈ Metric.ball (0 : E) b}
  have hS_open : IsOpen S_ball := Metric.isOpen_ball.preimage (WithLp.sndL 2 ℝ ℝ E).continuous
  have h0_S : (0 : X) ∈ S_ball := Metric.mem_ball_self hb
  have hcol_cd : ContDiffOn ℝ ∞ (collarMap φ) S_ball := contDiffOn_collarMap hφ_cd
  have hcol_at0 : ContDiffAt ℝ ∞ (collarMap φ) 0 := hcol_cd.contDiffAt (hS_open.mem_nhds h0_S)
  have hfd0 : HasFDerivAt (collarMap φ) ((ContinuousLinearEquiv.refl ℝ X) : X →L[ℝ] X) 0 :=
    hasFDerivAt_collarMap_zero hb hφ_cd hφ_fd0
  set H : OpenPartialHomeomorph X X :=
    hcol_at0.toOpenPartialHomeomorph (collarMap φ) hfd0 (by simp)
  have h0_src : (0 : X) ∈ H.source := hcol_at0.mem_toOpenPartialHomeomorph_source hfd0 (by simp)
  have hH_coe : (H : X → X) = collarMap φ := rfl
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ (collarMap φ)) S_ball :=
    hcol_cd.fderiv_of_isOpen hS_open (by simp)
  have hinv_nhds :
      {z : X | ∃ g : X ≃L[ℝ] X, (g : X →L[ℝ] X) = fderiv ℝ (collarMap φ) z} ∈ 𝓝 (0 : X) := by
    have hnh := (ContinuousLinearEquiv.refl ℝ X).nhds
    rw [← hfd0.fderiv] at hnh
    exact (hfd_cd.continuousOn.continuousAt (hS_open.mem_nhds h0_S)).preimage_mem_nhds hnh
  have hdet_cont : ContinuousOn (fun z : X ↦ (fderiv ℝ (collarMap φ) z).det) S_ball := by
    set bX := stdOrthonormalBasis ℝ X
    have h1 : (fun z : X ↦ (fderiv ℝ (collarMap φ) z).det) = fun z ↦
        (LinearMap.toMatrix bX.toBasis bX.toBasis (fderiv ℝ (collarMap φ) z : X →ₗ[ℝ] X)).det :=
      funext fun z ↦ (LinearMap.det_toMatrix bX.toBasis _).symm
    rw [h1]
    refine (contDiffOn_det_of_entries fun i j ↦ ?_).continuousOn
    have heq : (fun z : X ↦ LinearMap.toMatrix bX.toBasis bX.toBasis
          (fderiv ℝ (collarMap φ) z : X →ₗ[ℝ] X) i j) =
        fun z ↦ ⟪bX i, fderiv ℝ (collarMap φ) z (bX j)⟫_ℝ :=
      funext fun z ↦ by simp [LinearMap.toMatrix_apply, bX.repr_apply_apply]
    rw [heq]
    exact ContDiffOn.inner ℝ contDiffOn_const
      ((ContinuousLinearMap.apply ℝ X (bX j)).contDiff.comp_contDiffOn hfd_cd)
  have hdet0 : (fderiv ℝ (collarMap φ) 0).det = 1 := by rw [hfd0.fderiv]; exact LinearMap.det_id
  have hdet_nhds : {z : X | (1 / 2 : ℝ) < (fderiv ℝ (collarMap φ) z).det} ∈ 𝓝 (0 : X) :=
    (hdet_cont.continuousAt (hS_open.mem_nhds h0_S)).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (by linarith : (1 / 2 : ℝ) < (fderiv ℝ (collarMap φ) 0).det))
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (Filter.inter_mem (Filter.inter_mem (H.open_source.mem_nhds h0_src) (hS_open.mem_nhds h0_S))
      hinv_nhds) hdet_nhds)
  set δ : ℝ := min (ρ / 8) (min (a / 8) (b / 8))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h4δ_lt_a : 4 * δ < a := by
    linarith [(min_le_right (ρ / 8) (min (a / 8) (b / 8))).trans (min_le_left (a / 8) (b / 8))]
  have h4δ_lt_b : 4 * δ < b := by
    linarith [(min_le_right (ρ / 8) (min (a / 8) (b / 8))).trans (min_le_right (a / 8) (b / 8))]
  have h2δ_lt_b : 2 * δ < b := by linarith
  have h4δ_lt_ρ : 4 * δ < ρ := by linarith [min_le_left (ρ / 8) (min (a / 8) (b / 8))]
  set K_bar : Set X := {z : X | |z.fst| ≤ 2 * δ ∧ ‖z.snd‖ ≤ 2 * δ}
  have hK_bar_sub_ρ : K_bar ⊆ Metric.ball (0 : X) ρ := fun z ⟨h1, h2⟩ ↦ by
    rw [Metric.mem_ball, dist_zero_right, WithLp.prod_norm_eq_of_L2]
    have hsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 ≤ (4 * δ) ^ 2 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg z.fst, norm_nonneg z.snd]
    exact ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))).trans_lt h4δ_lt_ρ
  have hK_bar_cpt : IsCompact K_bar :=
    (isCompact_closedBall (0 : X) ρ).of_isClosed_subset
      ((isClosed_le (WithLp.fstL 2 ℝ ℝ E).continuous.abs continuous_const).inter
        (isClosed_le (WithLp.sndL 2 ℝ ℝ E).continuous.norm continuous_const))
      (hK_bar_sub_ρ.trans Metric.ball_subset_closedBall)
  have hU_cyl_sub_K : normalCylinder (2 * δ) (2 * δ) ⊆ K_bar := fun z hz ↦ by
    have hm := mem_normalCylinder.1 hz; exact ⟨(abs_lt.2 ⟨hm.1, hm.2.1⟩).le, hm.2.2.le⟩
  have hK_src : K_bar ⊆ H.source := fun z hz ↦ (hρ_sub (hK_bar_sub_ρ hz)).1.1.1
  have hK_S : K_bar ⊆ S_ball := fun z hz ↦ (hρ_sub (hK_bar_sub_ρ hz)).1.1.2
  have hK_det : ∀ z ∈ K_bar, (1 / 2 : ℝ) < (fderiv ℝ (collarMap φ) z).det :=
    fun z hz ↦ (hρ_sub (hK_bar_sub_ρ hz)).2
  have hcollar_sub_cyl : ∀ z ∈ normalCylinder (2 * δ) (2 * δ),
      collarMap φ z ∈ normalCylinder a b := fun z hz ↦ by
    have hm := mem_normalCylinder.1 hz
    have hyb : z.snd ∈ Metric.ball (0 : E) b := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hm.2.2]
    have hfst : |φ z.snd + z.fst| < a := by
      calc |φ z.snd + z.fst| ≤ |φ z.snd| + |z.fst| := abs_add_le _ _
        _ < a / 2 + 2 * δ := by linarith [hφ_sm z.snd hyb, abs_lt.2 ⟨hm.1, hm.2.1⟩]
        _ < a := by linarith
    have hsnd : ‖z.snd - z.fst • gradient φ z.snd‖ < b := by
      have hab : |z.fst| ≤ 2 * δ := (abs_lt.2 ⟨hm.1, hm.2.1⟩).le
      calc ‖z.snd - z.fst • gradient φ z.snd‖
          ≤ ‖z.snd‖ + |z.fst| * ‖gradient φ z.snd‖ := by
            simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le z.snd (z.fst • gradient φ z.snd)
        _ ≤ ‖z.snd‖ + (2 * δ) * (1 / 2) := by
            nlinarith [abs_nonneg z.fst, norm_nonneg (gradient φ z.snd), hgrad_le z.snd]
        _ < b := by linarith [hm.2.2]
    rw [mem_normalCylinder, collarMap_fst, collarMap_snd]
    exact ⟨(abs_lt.1 hfst).1, (abs_lt.1 hfst).2, hsnd⟩
  have hmem_iff : ∀ z ∈ normalCylinder (2 * δ) (2 * δ),
      e.symm (collarMap φ z) ∈ (Ω₀ : Set X) ↔ 0 < z.fst := fun z hz ↦ by
    have hm := mem_normalCylinder.1 hz
    have hchart_iff := hchart.toIsLipschitzChart.mem_iff (x := e.symm (collarMap φ z))
      (by simpa [e.apply_symm_apply] using hcollar_sub_cyl z hz)
    rw [e.apply_symm_apply, collarMap_fst, collarMap_snd] at hchart_iff
    rw [hchart_iff]
    set y := z.snd
    set g := gradient φ y
    set γ : ℝ → ℝ := fun s ↦ φ (y - s • g) - (φ y + s)
    have hγ_ball : ∀ s ∈ Icc (-(2 * δ)) (2 * δ), y - s • g ∈ Metric.ball (0 : E) b := fun s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have habs : |s| ≤ 2 * δ := abs_le.2 hs
      calc ‖y - s • g‖ ≤ ‖y‖ + |s| * ‖g‖ := by
            simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le y (s • g)
        _ ≤ ‖y‖ + (2 * δ) * (1 / 2) := by nlinarith [abs_nonneg s, norm_nonneg g, hgrad_le y]
        _ < b := by linarith [hm.2.2]
    have hγ_deriv : ∀ s ∈ Icc (-(2 * δ)) (2 * δ),
        HasDerivAt γ (-⟪gradient φ (y - s • g), g⟫_ℝ - 1) s := fun s hs ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ y - t • g) (-g) s := by
        simpa using ((hasDerivAt_id s).smul_const g).const_sub y
      have hφ_d : DifferentiableAt ℝ φ (y - s • g) :=
        (hφ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hγ_ball s hs))).differentiableAt (by simp)
      have h1 := hφ_d.hasFDerivAt.comp_hasDerivAt s hline
      rw [show fderiv ℝ φ (y - s • g) (-g) = -⟪gradient φ (y - s • g), g⟫_ℝ by
        rw [map_neg, ← inner_gradient_left]] at h1
      exact h1.sub ((hasDerivAt_id s).const_add (φ y))
    have hγ_anti : StrictAntiOn γ (Icc (-(2 * δ)) (2 * δ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun s hs ↦ (hγ_deriv s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
      rw [(hγ_deriv s (interior_subset hs)).deriv]
      have hab : |⟪gradient φ (y - s • g), g⟫_ℝ| ≤ 1 / 4 := by
        calc |⟪gradient φ (y - s • g), g⟫_ℝ|
            ≤ ‖gradient φ (y - s • g)‖ * ‖g‖ := abs_real_inner_le_norm _ _
          _ ≤ (1 / 2) * (1 / 2) :=
            mul_le_mul (hgrad_le _) (hgrad_le _) (norm_nonneg _) (by positivity)
          _ = 1 / 4 := by norm_num
      linarith [(abs_le.1 hab).1]
    have h0_mem : (0 : ℝ) ∈ Icc (-(2 * δ)) (2 * δ) := ⟨by linarith, by linarith⟩
    have ht_mem : z.fst ∈ Icc (-(2 * δ)) (2 * δ) := ⟨hm.1.le, hm.2.1.le⟩
    have hγ0 : γ 0 = 0 := by simp [γ]
    rw [← sub_lt_zero]; change γ z.fst < 0 ↔ 0 < z.fst
    exact ⟨fun hlt ↦ by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hgt
      · rw [heq, hγ0] at hlt; exact lt_irrefl _ hlt
      · have := hγ_anti ht_mem h0_mem hgt; linarith,
      fun hlt ↦ by have := hγ_anti h0_mem ht_mem hlt; linarith⟩
  set Φ : X → X := fun z ↦ e.symm (collarMap φ z)
  set Φ_inv : X → X := fun x ↦ H.symm (e x)
  have hopen_img : ∀ W : Opens X, (W : Set X) ⊆ H.source → IsOpen (Φ '' (W : Set X)) :=
    fun W hW ↦ by
      have h2 : Φ '' (W : Set X) = e ⁻¹' (H '' (W : Set X)) := by
        ext x; simp only [Set.mem_image, Set.mem_preimage, Φ, hH_coe]
        exact ⟨fun ⟨z, hz, hx⟩ ↦ ⟨z, hz, by rw [← hx, e.apply_symm_apply]⟩,
          fun ⟨z, hz, hx⟩ ↦ ⟨z, hz, by rw [hx, e.symm_apply_apply]⟩⟩
      rw [h2]; exact (H.isOpen_image_of_subset_source W.isOpen hW).preimage e.continuous
  set U_cyl : Opens X := ⟨normalCylinder (2 * δ) (2 * δ), isOpen_normalCylinder _ _⟩
  set U_small : Opens X := ⟨normalCylinder (δ / 2) (δ / 2), isOpen_normalCylinder _ _⟩
  have hU_cyl_src : (U_cyl : Set X) ⊆ H.source := hU_cyl_sub_K.trans hK_src
  have hU_small_sub : (U_small : Set X) ⊆ (U_cyl : Set X) := fun z hz ↦ by
    have hm := mem_normalCylinder.1 hz
    exact mem_normalCylinder.2 ⟨by linarith, by linarith, by linarith⟩
  set V_dom : Opens X := ⟨Φ '' (U_cyl : Set X), hopen_img U_cyl hU_cyl_src⟩
  set V_small : Opens X :=
    ⟨Φ '' (U_small : Set X), hopen_img U_small (hU_small_sub.trans hU_cyl_src)⟩
  have hx₀_small : x₀ ∈ V_small := by
    have h0_sm : (0 : X) ∈ (U_small : Set X) := by
      rw [show (U_small : Set X) = normalCylinder (δ / 2) (δ / 2) from rfl, mem_normalCylinder]
      exact ⟨by change -(δ / 2) < (0 : ℝ); linarith, by change (0 : ℝ) < δ / 2; linarith,
        by change ‖(0 : E)‖ < δ / 2; rw [norm_zero]; positivity⟩
    refine ⟨0, h0_sm, ?_⟩
    have hcol0 : collarMap φ 0 = 0 := by
      apply WithLp.ofLp_injective; apply Prod.ext <;> simp [collarMap, hφ0]
    rw [show Φ 0 = e.symm (collarMap φ 0) from rfl, hcol0, ← he_x₀, e.symm_apply_apply]
  have hV_small_le : V_small ≤ V_dom := Set.image_mono hU_small_sub
  have hleftInv : LeftInvOn Φ_inv Φ U_cyl := fun z hz ↦ by
    simp only [Φ_inv, Φ, e.apply_symm_apply]; exact H.left_inv (hU_cyl_src hz)
  have hrightInv : RightInvOn Φ_inv Φ V_dom := fun x ⟨z, hz, hzx⟩ ↦ by subst hzx; rw [hleftInv hz]
  have hmaps_cyl : MapsTo Φ U_cyl V_dom := fun z hz ↦ ⟨z, hz, rfl⟩
  have hmaps_inv_cyl : MapsTo Φ_inv V_dom U_cyl := fun x ⟨z, hz, hzx⟩ ↦ by
    subst hzx; simpa only [hleftInv hz] using hz
  have hmaps_small : MapsTo Φ U_small V_small := fun z hz ↦ ⟨z, hz, rfl⟩
  have hmaps_inv_small : MapsTo Φ_inv V_small U_small := fun x ⟨z, hz, hzx⟩ ↦ by
    subst hzx; simpa only [hleftInv (hU_small_sub hz)] using hz
  have hHsymm_cd_ball : ContDiffOn ℝ ∞ H.symm (H '' (Metric.ball (0 : X) ρ)) := by
    intro w ⟨z, hz, hzw⟩
    obtain ⟨g, hg⟩ := (hρ_sub hz).1.2
    have hsym_w : H.symm w = z := hzw ▸ H.left_inv (hρ_sub hz).1.1.1
    have hcd_z : ContDiffAt ℝ ∞ (H : X → X) (H.symm w) := by
      rw [hsym_w, hH_coe]; exact hcol_cd.contDiffAt (hS_open.mem_nhds (hρ_sub hz).1.1.2)
    have hfd_z : HasFDerivAt (H : X → X) (g : X →L[ℝ] X) (H.symm w) := by
      rw [hsym_w, hg, hH_coe]
      exact ((hcol_cd.contDiffAt (hS_open.mem_nhds (hρ_sub hz).1.1.2)).differentiableAt
        (by simp)).hasFDerivAt
    exact (H.contDiffAt_symm (hzw ▸ H.map_source (hρ_sub hz).1.1.1) hfd_z hcd_z).contDiffWithinAt
  have hV_open_big : IsOpen (e ⁻¹' (H '' Metric.ball (0 : X) ρ)) :=
    (H.isOpen_image_of_subset_source Metric.isOpen_ball fun z hz ↦ (hρ_sub hz).1.1.1).preimage
      e.continuous
  have hΦ_inv_cd_big : ContDiffOn ℝ ∞ Φ_inv (e ⁻¹' (H '' Metric.ball (0 : X) ρ)) :=
    hHsymm_cd_ball.comp (contDiff_affineIsometryEquiv e).contDiffOn (fun _ hx ↦ hx)
  have hΦ_K_sub_big : Φ '' K_bar ⊆ e ⁻¹' (H '' Metric.ball (0 : X) ρ) := fun x ⟨z, hz, hzx⟩ ↦ by
    subst hzx; exact ⟨z, hK_bar_sub_ρ hz, by simp [Φ, hH_coe, e.apply_symm_apply]⟩
  have hΦ_inv_cd : ContDiffOn ℝ ∞ Φ_inv V_dom :=
    hΦ_inv_cd_big.mono ((Set.image_mono hU_cyl_sub_K).trans hΦ_K_sub_big)
  have hΦ_cd_S : ContDiffOn ℝ ∞ Φ S_ball :=
    (contDiff_affineIsometryEquiv e.symm).comp_contDiffOn hcol_cd
  have hΦ_K_cpt : IsCompact (Φ '' K_bar) :=
    hK_bar_cpt.image_of_continuousOn (hΦ_cd_S.continuousOn.mono hK_S)
  have hΦ_det_eq : ∀ z ∈ S_ball, |(fderiv ℝ Φ z).det| = |(fderiv ℝ (collarMap φ) z).det| :=
    fun z hz ↦ by
      have hfd_Φ := ((hasFDerivAt_affineIsometryEquiv e.symm (collarMap φ z)).comp z
        ((hcol_cd.contDiffAt (hS_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
      change |(fderiv ℝ (e.symm ∘ collarMap φ) z).det| = _; rw [hfd_Φ]
      change |(e.symm.linearIsometryEquiv.toLinearEquiv.toLinearMap.comp
        (fderiv ℝ (collarMap φ) z : X →ₗ[ℝ] X)).det| = _
      rw [LinearMap.det_comp, abs_mul, abs_det_linearIsometryEquiv _, one_mul]
  have hΦ_it_bd : ∀ k : ℕ, ∃ L : ℝ, ∀ z ∈ K_bar, ‖iteratedFDeriv ℝ k Φ z‖ ≤ L := fun k ↦
    hK_bar_cpt.exists_bound_of_continuousOn
      ((continuousOn_iteratedFDeriv_of_contDiffOn hS_open hΦ_cd_S k).mono hK_S)
  obtain ⟨L1, hL1⟩ := hΦ_it_bd 1; obtain ⟨L2, hL2⟩ := hΦ_it_bd 2; obtain ⟨L3, hL3⟩ := hΦ_it_bd 3
  set L_Φ : ℝ := max L1 (max L2 L3)
  have hΦ_cov : Wkp.IsChangeOfVariables 3 (U_cyl ⊓ normalHalfSpace 0) (V_dom ⊓ Ω₀) Φ L_Φ (1 / 2) :=
    { contDiffOn := (hΦ_cd_S.mono ((Set.inter_subset_left.trans hU_cyl_sub_K).trans hK_S)).of_le
        (by simp)
      differentiableOn := (hΦ_cd_S.differentiableOn (by simp)).mono
        ((Set.inter_subset_left.trans hU_cyl_sub_K).trans hK_S)
      injOn := fun z₁ hz₁ z₂ hz₂ hEq ↦ by rw [← hleftInv hz₁.1, ← hleftInv hz₂.1, hEq]
      mapsTo := fun z ⟨hz1, hz2⟩ ↦
        ⟨hmaps_cyl hz1, (hmem_iff z hz1).2 ((mem_normalHalfSpace 0 z).1 hz2)⟩
      norm_iteratedFDeriv_le := fun i hi1 hi3 z hz ↦ by
        have hzK := hU_cyl_sub_K hz.1; interval_cases i
        · exact (hL1 z hzK).trans (le_max_left _ _)
        · exact (hL2 z hzK).trans ((le_max_left _ _).trans (le_max_right _ _))
        · exact (hL3 z hzK).trans ((le_max_right _ _).trans (le_max_right _ _))
      pos := by norm_num
      le_abs_det := fun z hz ↦ by
        have hzK := hU_cyl_sub_K hz.1
        rw [hΦ_det_eq z (hK_S hzK), abs_of_pos (lt_trans (by norm_num) (hK_det z hzK))]
        exact (hK_det z hzK).le }
  have hinv_it_bd : ∀ k : ℕ, ∃ L : ℝ, ∀ x ∈ Φ '' K_bar, ‖iteratedFDeriv ℝ k Φ_inv x‖ ≤ L :=
    fun k ↦ hΦ_K_cpt.exists_bound_of_continuousOn
      ((continuousOn_iteratedFDeriv_of_contDiffOn hV_open_big hΦ_inv_cd_big k).mono hΦ_K_sub_big)
  obtain ⟨Li1, hLi1⟩ := hinv_it_bd 1; obtain ⟨Li2, hLi2⟩ := hinv_it_bd 2
  obtain ⟨Li3, hLi3⟩ := hinv_it_bd 3; set L_inv : ℝ := max Li1 (max Li2 Li3)
  obtain ⟨M0, hM0⟩ := hK_bar_cpt.exists_bound_of_continuousOn ((hdet_cont.mono hK_S).abs)
  set Mdet : ℝ := max M0 1; have hMdet_pos : 0 < Mdet := by positivity
  have hinv_det_ge : ∀ x ∈ (V_dom : Set X), Mdet⁻¹ ≤ |(fderiv ℝ Φ_inv x).det| := fun x hx ↦ by
    set z := Φ_inv x; have hz : z ∈ (U_cyl : Set X) := hmaps_inv_cyl hx
    have hchain : (fderiv ℝ Φ z).comp (fderiv ℝ Φ_inv x) = ContinuousLinearMap.id ℝ X := by
      have hfd_Φ := (hΦ_cd_S.contDiffAt (hS_open.mem_nhds
        (hK_S (hU_cyl_sub_K hz)))).differentiableAt (by simp)
      have hfd_inv := (hΦ_inv_cd.contDiffAt (V_dom.isOpen.mem_nhds hx)).differentiableAt (by simp)
      have h2 : HasFDerivAt (Φ ∘ Φ_inv) (ContinuousLinearMap.id ℝ X) x :=
        (hasFDerivAt_id x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (V_dom.isOpen.mem_nhds hx) fun y hy ↦ hrightInv hy)
      exact (hfd_Φ.hasFDerivAt.comp x hfd_inv.hasFDerivAt).unique h2
    have hdet_mul : |(fderiv ℝ Φ z).det| * |(fderiv ℝ Φ_inv x).det| = 1 := by
      rw [← abs_mul, ← LinearMap.det_comp]
      change |(((fderiv ℝ Φ z).comp (fderiv ℝ Φ_inv x)) : X →ₗ[ℝ] X).det| = 1
      rw [hchain, ContinuousLinearMap.coe_id, LinearMap.det_id, abs_one]
    have hpos_Φ : 0 < |(fderiv ℝ Φ z).det| := by
      rw [hΦ_det_eq z (hK_S (hU_cyl_sub_K hz)),
        abs_of_pos (lt_trans (by norm_num) (hK_det z (hU_cyl_sub_K hz)))]
      linarith [hK_det z (hU_cyl_sub_K hz)]
    have hle_M : |(fderiv ℝ Φ z).det| ≤ Mdet := by
      rw [hΦ_det_eq z (hK_S (hU_cyl_sub_K hz))]
      simpa only [Real.norm_eq_abs, abs_abs] using (hM0 z (hU_cyl_sub_K hz)).trans (le_max_left _ _)
    exact eq_inv_of_mul_eq_one_right hdet_mul ▸ inv_anti₀ hpos_Φ hle_M
  have hΦ_inv_cov : Wkp.IsChangeOfVariables 3 (V_dom ⊓ Ω₀) (U_cyl ⊓ normalHalfSpace 0)
      Φ_inv L_inv Mdet⁻¹ := {
    contDiffOn := (hΦ_inv_cd.mono Set.inter_subset_left).of_le (by simp)
    differentiableOn := (hΦ_inv_cd.differentiableOn (by simp)).mono Set.inter_subset_left
    injOn := fun x₁ hx₁ x₂ hx₂ hEq ↦ by rw [← hrightInv hx₁.1, ← hrightInv hx₂.1, hEq]
    mapsTo := fun x ⟨hx1, hx2⟩ ↦
      ⟨hmaps_inv_cyl hx1, (mem_normalHalfSpace 0 (Φ_inv x)).2 ((hmem_iff (Φ_inv x)
        (hmaps_inv_cyl hx1)).1 (by change Φ (Φ_inv x) ∈ (Ω₀ : Set X); rwa [hrightInv hx1]))⟩
    norm_iteratedFDeriv_le := fun i hi1 hi3 x hx ↦ by
      have hxK : x ∈ Φ '' K_bar := ⟨Φ_inv x, hU_cyl_sub_K (hmaps_inv_cyl hx.1), hrightInv hx.1⟩
      interval_cases i
      · exact (hLi1 x hxK).trans (le_max_left _ _)
      · exact (hLi2 x hxK).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hLi3 x hxK).trans ((le_max_right _ _).trans (le_max_right _ _))
    pos := inv_pos.2 hMdet_pos, le_abs_det := fun x hx ↦ hinv_det_ge x hx.1 }
  have hΦ_inv_cov_small : Wkp.IsChangeOfVariables 3 (V_small ⊓ Ω₀) (U_small ⊓ normalHalfSpace 0)
      Φ_inv L_inv Mdet⁻¹ :=
    ⟨hΦ_inv_cov.contDiffOn.mono (Set.inter_subset_inter_left _ hV_small_le),
      hΦ_inv_cov.differentiableOn.mono (Set.inter_subset_inter_left _ hV_small_le),
      hΦ_inv_cov.injOn.mono (Set.inter_subset_inter_left _ hV_small_le),
      fun x hx ↦ ⟨hmaps_inv_small hx.1, (hΦ_inv_cov.mapsTo ⟨hV_small_le hx.1, hx.2⟩).2⟩,
      fun i hi1 hi3 x hx ↦ hΦ_inv_cov.norm_iteratedFDeriv_le i hi1 hi3 x ⟨hV_small_le hx.1, hx.2⟩,
      hΦ_inv_cov.pos, fun x hx ↦ hΦ_inv_cov.le_abs_det x ⟨hV_small_le hx.1, hx.2⟩⟩
  obtain ⟨A, lam, Lam, Ma, K, jac_ext, ha_ell, hK_lip, ha_symm, ha_cd, ha_d1, ha_d2, ha_bdry,
    hA_pullback, hjac_cd, hjac_cpt, hjac_eq⟩ :=
    exists_collar_pullback_ext e hδ h2δ_lt_b hφ_cd fun z h1 h2 ↦ hK_det z ⟨h1, h2⟩
  exact ⟨⟨δ, hδ, e, φ, a, b, ha, hb, hchart, hφ_cd, hφ_jac, h2δ_lt_b, hcollar_sub_cyl, V_dom,
    V_small, hx₀_small, hV_small_le, Φ_inv, hmaps_cyl, hmaps_inv_cyl, hmaps_small, hmaps_inv_small,
    hleftInv, hrightInv, hΦ_inv_cd, hmem_iff, L_Φ, 1 / 2, hΦ_cov, L_inv, Mdet⁻¹, hΦ_inv_cov,
    hΦ_inv_cov_small, A, lam, Lam, Ma, K, ha_ell, hK_lip, ha_symm, ha_cd, ha_d1, ha_d2, ha_bdry,
    hA_pullback, jac_ext, hjac_cd, hjac_cpt, hjac_eq⟩⟩
end OrthogonalCollar
end TauCeti
