/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.GardingConeDuality
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Hessian Calculus, Viscosity Touching, and $M$-Harmonic Comparison in $\Phi^k(\Omega)$

This file establishes basic Hessian calculus on $\mathbb{R}^N$ (symmetry, Laplacian as trace,
affine coordinate pullback, SPD matrix square roots), the viscosity touching lemma for
$k$-subharmonic functions, and the $M$-harmonic comparison principle for every SPD matrix $M$
in the dual cone of $\overline{\Gamma}_k$.

## Main declarations

* `TauCeti.PDE.hessianMatrix_eq_fderiv_fderiv`, `TauCeti.PDE.laplacian_eq_trace_hessianMatrix`,
  `TauCeti.PDE.hessianMatrix_add`, `TauCeti.PDE.hessianMatrix_const_mul`,
  `TauCeti.PDE.hessianMatrix_sub'`, `TauCeti.PDE.hessianMatrix_neg`,
  `TauCeti.PDE.contDiff_and_hessianMatrix_quadForm`.
* `TauCeti.PDE.exists_spd_sqrt`, `TauCeti.PDE.matCLM`, `TauCeti.PDE.hessianMatrix_comp_affine`.
* `TauCeti.PDE.isKAdmissibleMatrix_of_touch_above`: viscosity touching lemma on
  $\overline{\Gamma}_k$.
* `TauCeti.PDE.comparison_of_trace_mul_hessian_eq_zero`: comparison against $M$-harmonic
  functions for any SPD matrix $M$ in the dual cone of $\overline{\Gamma}_k$.
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter Function InnerProductSpace Laplacian Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace TauCeti.PDE

section HessianCalculus

variable {N : ℕ}

/-- Entrywise formula relating `euclidHessian` to `fderiv ℝ (fderiv ℝ u)` at a $C^2$ point. -/
theorem hessianMatrix_eq_fderiv_fderiv {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x) (i j : Fin N) :
    euclidHessian u x i j =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [euclidHessian_apply]
  have hclm := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j 1) x)
  have := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
    hclm.fderiv
  simpa [ContinuousLinearMap.flip_apply] using this

/-- At a $C^2$ point, the Euclidean Laplacian of $u$ equals the trace of its Hessian matrix. -/
theorem laplacian_eq_trace_hessianMatrix {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x) :
    laplacian u x = (euclidHessian u x).trace := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin N) ℝ)) x, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, hessianMatrix_eq_fderiv_fderiv hu i i, iteratedFDeriv_two_apply]
  simp [EuclideanSpace.basisFun_apply]

/-- Additivity of `euclidHessian` for $C^2$ functions at a point. -/
theorem hessianMatrix_add {u v : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    euclidHessian (fun y ↦ u y + v y) x = euclidHessian u x + euclidHessian v x := by
  have hdu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    hu.eventually (by norm_num) |>.mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hdv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y :=
    hv.eventually (by norm_num) |>.mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hsum : (fun y ↦ fderiv ℝ (fun z ↦ u z + v z) y) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ u y + fderiv ℝ v y :=
    (hdu.and hdv).mono fun y ⟨h1, h2⟩ ↦ fderiv_fun_add h1 h2
  have hdfu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdfv : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  ext i j
  rw [Matrix.add_apply, euclidHessian_apply, euclidHessian_apply, euclidHessian_apply]
  have hcongr : (fun y ↦ fderiv ℝ (fun z ↦ u z + v z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) +
        fderiv ℝ v y (EuclideanSpace.single j 1) := hsum.mono fun y hy ↦ by simp [hy]
  rw [hcongr.fderiv_eq, fderiv_fun_add
    (hdfu.clm_apply (differentiableAt_const _)) (hdfv.clm_apply (differentiableAt_const _))]
  rfl

/-- Scalar-multiplication linearity of `euclidHessian` at a $C^2$ point. -/
theorem hessianMatrix_const_mul (c : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x) :
    euclidHessian (fun y ↦ c * u y) x = c • euclidHessian u x := by
  have hdu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    hu.eventually (by norm_num) |>.mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hmul : (fun y ↦ fderiv ℝ (fun z ↦ c * u z) y) =ᶠ[𝓝 x] fun y ↦ c • fderiv ℝ u y :=
    hdu.mono fun y hy ↦ fderiv_const_mul hy c
  have hdfu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, euclidHessian_apply, euclidHessian_apply]
  have hcongr : (fun y ↦ fderiv ℝ (fun z ↦ c * u z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ c * fderiv ℝ u y (EuclideanSpace.single j 1) := hmul.mono fun y hy ↦ by simp [hy]
  rw [hcongr.fderiv_eq, fderiv_const_mul (hdfu.clm_apply (differentiableAt_const _)) c]
  rfl

/-- Subtractivity of `euclidHessian` at a $C^2$ point. -/
theorem hessianMatrix_sub' {u v : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    euclidHessian (fun y ↦ u y - v y) x = euclidHessian u x - euclidHessian v x := by
  have heq : (fun y ↦ u y - v y) = fun y ↦ u y + (-1 : ℝ) * v y := funext fun y ↦ by ring
  rw [heq, hessianMatrix_add hu (contDiffAt_const.mul hv), hessianMatrix_const_mul (-1) hv]
  ext i j; simp [sub_eq_add_neg]

/-- Negation of `euclidHessian` at a $C^2$ point. -/
theorem hessianMatrix_neg {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u x) :
    euclidHessian (fun y ↦ -u y) x = -euclidHessian u x := by
  have heq : (fun y ↦ -u y) = fun y ↦ (-1 : ℝ) * u y := funext fun y ↦ by ring
  rw [heq, hessianMatrix_const_mul (-1) hu]
  ext i j; simp

/-- Every real quadratic polynomial
$y \mapsto a + L(y - x_0) + \frac{1}{2}(y - x_0)^\top Q (y - x_0)$ with symmetric $Q$ is $C^2$
and has constant Hessian matrix $Q$. -/
theorem contDiff_and_hessianMatrix_quadForm (a : ℝ) (L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.IsHermitian) (x₀ : EuclideanSpace ℝ (Fin N)) :
    let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
      a + L (y - x₀) + (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ (Q *ᵥ (y - x₀).ofLp))
    ContDiff ℝ 2 v ∧ ∀ y, euclidHessian v y = Q := by
  intro v
  have hQsym : ∀ i j, Q j i = Q i j := fun i j ↦ by
    have := congrFun (congrFun hQ i) j
    simpa [Matrix.conjTranspose_apply] using this
  let proj : Fin N → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) := fun j ↦ EuclideanSpace.proj j
  have hproj_apply : ∀ (j : Fin N) (w : EuclideanSpace ℝ (Fin N)), proj j w = w.ofLp j :=
    fun _ _ ↦ rfl
  have hcoord : ∀ j : Fin N, ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin N) ↦ (y - x₀).ofLp j :=
    fun j ↦ (proj j).contDiff.comp (contDiff_id.sub contDiff_const)
  have hquad_eq : ∀ y : EuclideanSpace ℝ (Fin N),
      (y - x₀).ofLp ⬝ᵥ (Q *ᵥ (y - x₀).ofLp) =
        ∑ i : Fin N, ∑ j : Fin N, Q i j * ((y - x₀).ofLp i * (y - x₀).ofLp j) := fun y ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hv_c2 : ContDiff ℝ 2 v := by
    have hq : ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin N) ↦
        (y - x₀).ofLp ⬝ᵥ (Q *ᵥ (y - x₀).ofLp) := by
      simp_rw [hquad_eq]
      exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
        contDiff_const.mul ((hcoord i).mul (hcoord j))
    exact (contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))).add
      (contDiff_const.mul hq)
  refine ⟨hv_c2, fun y ↦ ?_⟩
  have hfd_coord : ∀ (j : Fin N) (z : EuclideanSpace ℝ (Fin N)),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ (w - x₀).ofLp j) (proj j) z := fun j z ↦ by
    have h := (proj j).hasFDerivAt.comp z ((hasFDerivAt_id z).sub (hasFDerivAt_const x₀ z))
    simpa [Function.comp_def, hproj_apply] using h
  have hfd_v : ∀ z : EuclideanSpace ℝ (Fin N),
      HasFDerivAt v
        (L + ∑ i : Fin N, ∑ j : Fin N, (Q i j * (z - x₀).ofLp i) • proj j) z := fun z ↦ by
    have h1 : HasFDerivAt (fun w ↦ a + L (w - x₀)) L z := by
      have hL := L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub (hasFDerivAt_const x₀ z))
      have hL' : HasFDerivAt (fun w ↦ L (w - x₀)) L z := by simpa [Function.comp_def] using hL
      simpa using (hasFDerivAt_const a z).fun_add hL'
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦
          (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, Q i j * ((w - x₀).ofLp i * (w - x₀).ofLp j))
        ((1 / 2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N,
          Q i j • ((z - x₀).ofLp i • proj j + (z - x₀).ofLp j • proj i)) z := by
      refine HasFDerivAt.const_mul ?_ (1 / 2 : ℝ)
      refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hprod := (hfd_coord i z).mul (hfd_coord j z)
      refine (hprod.const_mul (Q i j)).congr_fderiv ?_
      ext ξ; simp [smul_eq_mul, hproj_apply]
    have hsum_eq : (1 / 2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N,
          Q i j • ((z - x₀).ofLp i • proj j + (z - x₀).ofLp j • proj i) =
        ∑ i : Fin N, ∑ j : Fin N, (Q i j * (z - x₀).ofLp i) • proj j := by
      ext ξ
      simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, hproj_apply,
        smul_eq_mul]
      have hswap : ∑ i : Fin N, ∑ j : Fin N, Q i j * ((z - x₀).ofLp j * ξ.ofLp i) =
          ∑ i : Fin N, ∑ j : Fin N, Q i j * ((z - x₀).ofLp i * ξ.ofLp j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hQsym i j]
      have hsplit : ∑ i : Fin N, ∑ j : Fin N,
            Q i j * ((z - x₀).ofLp i * ξ.ofLp j + (z - x₀).ofLp j * ξ.ofLp i) =
          (∑ i : Fin N, ∑ j : Fin N, Q i j * ((z - x₀).ofLp i * ξ.ofLp j)) +
            ∑ i : Fin N, ∑ j : Fin N, Q i j * ((z - x₀).ofLp j * ξ.ofLp i) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hsplit, hswap]
      have hmul : ∑ i : Fin N, ∑ j : Fin N, Q i j * ((z - x₀).ofLp i * ξ.ofLp j) =
          ∑ i : Fin N, ∑ j : Fin N, Q i j * (z - x₀).ofLp i * ξ.ofLp j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul]; ring
    have hv_eq : v = fun w ↦ (a + L (w - x₀)) +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, Q i j * ((w - x₀).ofLp i * (w - x₀).ofLp j) :=
      funext fun w ↦ by simp only [v, hquad_eq]
    rw [hv_eq, ← hsum_eq]
    exact h1.fun_add h2
  ext i j
  rw [euclidHessian_apply]
  have hpar : (fun z ↦ fderiv ℝ v z (EuclideanSpace.single j 1)) =
      fun z ↦ L (EuclideanSpace.single j 1) + ∑ m : Fin N, Q m j * (z - x₀).ofLp m := by
    ext z
    rw [(hfd_v z).fderiv]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, hproj_apply,
      smul_eq_mul, PiLp.ofLp_single]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Pi.single_apply]
  rw [hpar]
  have hfd2 : HasFDerivAt
      (fun z ↦ L (EuclideanSpace.single j 1) + ∑ m : Fin N, Q m j * (z - x₀).ofLp m)
      (∑ m : Fin N, Q m j • proj m) y := by
    have hs := HasFDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦
      (hfd_coord m y).const_mul (Q m j)
    simpa using (hasFDerivAt_const (L (EuclideanSpace.single j 1)) y).fun_add hs
  rw [hfd2.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, hproj_apply, PiLp.ofLp_single,
    smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Every real symmetric positive definite matrix $M$ admits an invertible symmetric square root
$S$ with two-sided inverse $S^{-1}$. -/
theorem exists_spd_sqrt {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) :
    ∃ S Sinv : Matrix (Fin N) (Fin N) ℝ,
      S.IsHermitian ∧ S * S = M ∧ S * Sinv = 1 ∧ Sinv * S = 1 := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hM.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_mul' : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hspec : M = U * Matrix.diagonal hM.1.eigenvalues * Uᵀ := by
    have hs := hM.1.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hs
  let d : Fin N → ℝ := fun i ↦ Real.sqrt (hM.1.eigenvalues i)
  let dinv : Fin N → ℝ := fun i ↦ (Real.sqrt (hM.1.eigenvalues i))⁻¹
  have hd_pos : ∀ i, 0 < d i := fun i ↦ Real.sqrt_pos.mpr (hM.eigenvalues_pos i)
  let S : Matrix (Fin N) (Fin N) ℝ := U * Matrix.diagonal d * Uᵀ
  let Sinv : Matrix (Fin N) (Fin N) ℝ := U * Matrix.diagonal dinv * Uᵀ
  refine ⟨S, Sinv, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, S,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · calc S * S = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
          simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
          rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hM.1.eigenvalues * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i; exact Real.mul_self_sqrt (hM.eigenvalues_pos i).le
      _ = M := hspec.symm
  · calc S * Sinv = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal dinv * Uᵀ := by
          simp only [S, Sinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal dinv) * Uᵀ := by
          rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun i ↦ d i * dinv i) = fun _ ↦ (1 : ℝ) :=
            funext fun i ↦ mul_inv_cancel₀ (hd_pos i).ne'
          rw [h1, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  · calc Sinv * S = U * Matrix.diagonal dinv * (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
          simp only [S, Sinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dinv * Matrix.diagonal d) * Uᵀ := by
          rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun i ↦ dinv i * d i) = fun _ ↦ (1 : ℝ) :=
            funext fun i ↦ inv_mul_cancel₀ (hd_pos i).ne'
          rw [h1, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]

/-- Continuous linear map on `EuclideanSpace ℝ (Fin N)` induced by a real matrix $S$. -/
def matCLM (S : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (Matrix.toEuclideanLin S).toContinuousLinearMap

/-- Coordinatewise action of `matCLM S` on `EuclideanSpace ℝ (Fin N)` via matrix-vector
multiplication. -/
@[simp]
theorem matCLM_apply (S : Matrix (Fin N) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    (matCLM S z).ofLp = S *ᵥ z.ofLp := by
  simp [matCLM]

/-- Composition of `matCLM` corresponds to matrix multiplication. -/
@[simp]
theorem matCLM_comp (S T : Matrix (Fin N) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    matCLM S (matCLM T z) = matCLM (S * T) z := by
  ext i; simp [matCLM_apply, Matrix.mulVec_mulVec]

/-- The identity matrix acts as the identity map via `matCLM`. -/
@[simp]
theorem matCLM_one (z : EuclideanSpace ℝ (Fin N)) :
    matCLM (1 : Matrix (Fin N) (Fin N) ℝ) z = z := by
  ext i; simp [matCLM_apply]

/-- Hessian transformation rule under an affine change of coordinates $z \mapsto x_0 + S z$:
if $f$ is $C^2$ at $x_0 + S z$, then
$D^2(f(x_0 + S \cdot))(z) = S^\top D^2 f(x_0 + S z) S$. -/
theorem hessianMatrix_comp_affine {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (S : Matrix (Fin N) (Fin N) ℝ) (x₀ z : EuclideanSpace ℝ (Fin N))
    (hf : ContDiffAt ℝ 2 f (x₀ + matCLM S z)) :
    euclidHessian (fun w ↦ f (x₀ + matCLM S w)) z =
      Sᵀ * euclidHessian f (x₀ + matCLM S z) * S := by
  let φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun w ↦ x₀ + matCLM S w
  have hφ_c : Continuous φ := continuous_const.add (matCLM S).continuous
  have hφ_fd : ∀ w, HasFDerivAt φ (matCLM S) w := fun w ↦ by
    simpa [φ] using (hasFDerivAt_const x₀ w).fun_add (matCLM S).hasFDerivAt
  have hf_ev : ∀ᶠ y in 𝓝 (φ z), DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hfd_comp : (fun w ↦ fderiv ℝ (f ∘ φ) w) =ᶠ[𝓝 z]
      fun w ↦ (fderiv ℝ f (φ w)).comp (matCLM S) :=
    (hφ_c.continuousAt.eventually hf_ev).mono fun w hw ↦
      (hw.hasFDerivAt.comp w (hφ_fd w)).fderiv
  have hdf_f : DifferentiableAt ℝ (fderiv ℝ f) (φ z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd_eval : ∀ v : EuclideanSpace ℝ (Fin N),
      HasFDerivAt (fun w ↦ fderiv ℝ f (φ w) v)
        (((fderiv ℝ (fderiv ℝ f) (φ z)).flip v).comp (matCLM S)) z := fun v ↦ by
    have h1 : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
        ((fderiv ℝ (fderiv ℝ f) (φ z)).flip v) (φ z) := by
      simpa using hdf_f.hasFDerivAt.clm_apply (hasFDerivAt_const v (φ z))
    exact h1.comp z (hφ_fd z)
  ext i j
  rw [euclidHessian_apply]
  have hcongr : (fun w ↦ fderiv ℝ (fun y ↦ f (x₀ + matCLM S y)) w (EuclideanSpace.single j 1))
      =ᶠ[𝓝 z] fun w ↦ fderiv ℝ f (φ w) (matCLM S (EuclideanSpace.single j 1)) :=
    hfd_comp.mono fun w hw ↦ by
      dsimp only at hw
      change fderiv ℝ (f ∘ φ) w (EuclideanSpace.single j 1) = _
      rw [hw]; rfl
  rw [hcongr.fderiv_eq, (hfd_eval (matCLM S (EuclideanSpace.single j 1))).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have hexpand : ∀ v : EuclideanSpace ℝ (Fin N),
      v = ∑ m : Fin N, v.ofLp m • EuclideanSpace.single m (1 : ℝ) := fun v ↦ by
    ext r; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hSi : matCLM S (EuclideanSpace.single i 1) =
      ∑ a : Fin N, S a i • EuclideanSpace.single a (1 : ℝ) := by
    rw [hexpand (matCLM S (EuclideanSpace.single i 1))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [matCLM_apply]
  have hSj : matCLM S (EuclideanSpace.single j 1) =
      ∑ b : Fin N, S b j • EuclideanSpace.single b (1 : ℝ) := by
    rw [hexpand (matCLM S (EuclideanSpace.single j 1))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [matCLM_apply]
  rw [hSi, hSj, map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul, map_sum,
    Finset.mul_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only [φ]
  rw [hessianMatrix_eq_fderiv_fderiv hf b a]
  ring

end HessianCalculus

/-! ### Viscosity Touching Lemma and $M$-Harmonic Comparison -/

section TouchingAndComparison

variable {N : ℕ}

private lemma second_deriv_line_eq {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hUo : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U)
    {x₀ ξ : EuclideanSpace ℝ (Fin N)} {s : ℝ} (hs : x₀ + s • ξ ∈ U) :
    HasDerivAt (fun t : ℝ ↦ φ (x₀ + t • ξ)) (fderiv ℝ φ (x₀ + s • ξ) ξ) s ∧
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (x₀ + t • ξ) ξ)
      (ξ.ofLp ⬝ᵥ (euclidHessian φ (x₀ + s • ξ) *ᵥ ξ.ofLp)) s := by
  have hφ_at : ContDiffAt ℝ 2 φ (x₀ + s • ξ) := hφ.contDiffAt (hUo.mem_nhds hs)
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • ξ) ξ s := by
    simpa using ((hasDerivAt_id s).smul_const ξ).const_add x₀
  have h1 : HasDerivAt (fun t : ℝ ↦ φ (x₀ + t • ξ)) (fderiv ℝ φ (x₀ + s • ξ) ξ) s :=
    (hφ_at.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hline
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) (x₀ + s • ξ) :=
    (hφ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2_raw : HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (x₀ + t • ξ) ξ)
      (fderiv ℝ (fderiv ℝ φ) (x₀ + s • ξ) ξ ξ) s := by
    have hclm : HasFDerivAt (fun y ↦ fderiv ℝ φ y ξ)
        ((fderiv ℝ (fderiv ℝ φ) (x₀ + s • ξ)).flip ξ) (x₀ + s • ξ) := by
      simpa using hdf.hasFDerivAt.clm_apply (hasFDerivAt_const ξ (x₀ + s • ξ))
    simpa [Function.comp_def, ContinuousLinearMap.flip_apply] using hclm.comp_hasDerivAt s hline
  have hexpand : ξ = ∑ m : Fin N, ξ.ofLp m • EuclideanSpace.single m (1 : ℝ) := by
    ext r; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hquad : fderiv ℝ (fderiv ℝ φ) (x₀ + s • ξ) ξ ξ =
      ξ.ofLp ⬝ᵥ (euclidHessian φ (x₀ + s • ξ) *ᵥ ξ.ofLp) := by
    set L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
      fderiv ℝ (fderiv ℝ φ) (x₀ + s • ξ)
    have hinner : ∀ a : Fin N,
        L (EuclideanSpace.single a 1) ξ =
          ∑ b : Fin N, ξ.ofLp b * euclidHessian φ (x₀ + s • ξ) a b := fun a ↦ by
      conv_lhs => rw [hexpand]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, smul_eq_mul, hessianMatrix_eq_fderiv_fderiv hφ_at a b]
    have houter : L ξ ξ = ∑ a : Fin N, ξ.ofLp a * L (EuclideanSpace.single a 1) ξ := by
      conv_lhs => arg 1; rw [hexpand]
      rw [map_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]
    rw [houter]
    simp_rw [hinner, Finset.mul_sum, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  exact ⟨h1, hquad ▸ h2_raw⟩

/-- **Viscosity Touching Lemma**: for $1 \le k \le N$, if $u$ is viscosity $k$-subharmonic on
$\Omega$ and a $C^2$ test function $\varphi$ on an open set $U \subseteq \Omega$ touches $u$ from
above at $x_0 \in U$, then $D^2 \varphi(x_0) \in \overline{\Gamma}_k$. -/
theorem isKAdmissibleMatrix_of_touch_above {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω U : Set (EuclideanSpace ℝ (Fin N))} (hUo : IsOpen U) (hUΩ : U ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : IsKSubharmonicOn k Ω u)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ U)
    (hle : ∀ x ∈ U, u x ≤ (φ x : EReal)) (heq : u x₀ = (φ x₀ : EReal)) :
    IsKAdmissibleMatrix k (euclidHessian φ x₀) := by
  set A : Matrix (Fin N) (Fin N) ℝ := euclidHessian φ x₀
  have hφ_at : ContDiffAt ℝ 2 φ x₀ := hφ.contDiffAt (hUo.mem_nhds hx₀)
  have hA_herm : A.IsHermitian := hessianMatrix_isHermitian hφ_at
  by_contra hnot
  obtain ⟨tStar, htStar_pos, htStar_adm, htStar_zero, _⟩ :=
    exists_shift_on_boundary_of_not_isKAdmissible hk1 hkN hA_herm hnot
  -- Continuity of Hessian entries near `x₀` gives a small ball where `D²φ - A ≤ (tStar / 2) I`.
  have hhess_cont : ContinuousAt (fun z ↦ ∑ i : Fin N, ∑ j : Fin N, |euclidHessian φ z i j - A i j|)
      x₀ := by
    have hdf2 : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) x₀ :=
      ((hφ_at.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    have hentry_cont : ∀ i j : Fin N, ContinuousAt (fun z ↦ |euclidHessian φ z i j - A i j|) x₀ :=
      fun i j ↦ by
        have hev : (fun z ↦ euclidHessian φ z i j) =ᶠ[𝓝 x₀]
            fun z ↦ fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) :=
          (hφ_at.eventually (by norm_num)).mono fun z hz ↦ hessianMatrix_eq_fderiv_fderiv hz i j
        have hc : ContinuousAt (fun z ↦ euclidHessian φ z i j) x₀ :=
          (((hdf2.clm_apply continuousAt_const).clm_apply continuousAt_const)).congr hev.symm
        exact (hc.sub continuousAt_const).abs
    have hsum_cont : ∀ (s : Finset (Fin N)) (F : Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
        (∀ i ∈ s, ContinuousAt (F i) x₀) → ContinuousAt (fun z ↦ ∑ i ∈ s, F i z) x₀ := by
      intro s
      refine Finset.induction_on s (fun _ _ ↦ continuousAt_const) fun a s ha ih F hF ↦ ?_
      have heq' : (fun z ↦ ∑ i ∈ insert a s, F i z) = fun z ↦ F a z + ∑ i ∈ s, F i z :=
        funext fun z ↦ Finset.sum_insert ha
      rw [heq']
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    exact hsum_cont Finset.univ _ fun i _ ↦ hsum_cont Finset.univ _ fun j _ ↦ hentry_cont i j
  have hnhds1 : {z | ∑ i : Fin N, ∑ j : Fin N, |euclidHessian φ z i j - A i j| < tStar / 2} ∈
      𝓝 x₀ := by
    have h0 : ∑ i : Fin N, ∑ j : Fin N, |euclidHessian φ x₀ i j - A i j| < tStar / 2 := by
      simp only [A, sub_self, abs_zero, Finset.sum_const_zero]; linarith
    exact hhess_cont.eventually (gt_mem_nhds h0)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hUo.mem_nhds hx₀) hnhds1)
  set ρ : ℝ := r / 2
  have hρ_pos : 0 < ρ := half_pos hr_pos
  have hcl_sub : closedBall x₀ ρ ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr_pos)).trans (hr_sub.trans inter_subset_left)
  have hcl_err : ∀ z ∈ closedBall x₀ ρ,
      ∑ i : Fin N, ∑ j : Fin N, |euclidHessian φ z i j - A i j| ≤ tStar / 2 := fun z hz ↦
    le_of_lt (hr_sub (closedBall_subset_ball (half_lt_self hr_pos) hz)).2
  let Q : Matrix (Fin N) (Fin N) ℝ := A + tStar • 1
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, hA_herm]
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
    (φ x₀ - (tStar / 4) * ρ ^ 2) + fderiv ℝ φ x₀ (y - x₀) +
      (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ (Q *ᵥ (y - x₀).ofLp))
  have ⟨hv_c2, hv_hess⟩ := contDiff_and_hessianMatrix_quadForm (φ x₀ - (tStar / 4) * ρ ^ 2)
    (fderiv ℝ φ x₀) hQ_herm x₀
  -- Show `φ y ≤ v y` for all `y ∈ sphere x₀ ρ` via two applications of monotonicity on `[0, 1]`.
  have hbdry : ∀ y ∈ frontier (ball x₀ ρ), u y ≤ (v y : EReal) := by
    intro y hy
    have hys : y ∈ sphere x₀ ρ := by rwa [frontier_ball x₀ hρ_pos.ne'] at hy
    have hynorm : ‖y - x₀‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hys
    have hyU : y ∈ U := hcl_sub (sphere_subset_closedBall hys)
    refine (hle y hyU).trans (EReal.coe_le_coe_iff.mpr ?_)
    set ξ : EuclideanSpace ℝ (Fin N) := y - x₀
    have hξnorm : ‖ξ‖ = ρ := hynorm
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s • ξ ∈ closedBall x₀ ρ := fun s hs ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1,
        hξnorm]
      nlinarith [hs.2]
    let g : ℝ → ℝ := fun s ↦
      φ (x₀ + s • ξ) - φ x₀ - s * fderiv ℝ φ x₀ ξ -
        (1 / 2 : ℝ) * s ^ 2 * (ξ.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp)) - (tStar / 4) * s ^ 2 * ‖ξ‖ ^ 2
    let g' : ℝ → ℝ := fun s ↦
      fderiv ℝ φ (x₀ + s • ξ) ξ - fderiv ℝ φ x₀ ξ -
        s * (ξ.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp)) - (tStar / 2) * s * ‖ξ‖ ^ 2
    have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs ↦ by
      have h1 := (second_deriv_line_eq hUo hφ (hcl_sub (hseg s hs))).1
      have h2 := ((hasDerivAt_id s).mul_const (fderiv ℝ φ x₀ ξ))
      have h3 := (((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const
        (ξ.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp)))
      have h4 := (((hasDerivAt_pow 2 s).const_mul (tStar / 4)).mul_const (‖ξ‖ ^ 2))
      have hcomb := (((h1.sub_const (φ x₀)).fun_sub h2).fun_sub h3).fun_sub h4
      refine (hcomb.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp [g])).congr_deriv ?_
      dsimp only [g']; ring
    have hg'_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g'
        (ξ.ofLp ⬝ᵥ ((euclidHessian φ (x₀ + s • ξ) - A) *ᵥ ξ.ofLp) - (tStar / 2) * ‖ξ‖ ^ 2) s := by
      intro s hs
      have h2 := (second_deriv_line_eq hUo hφ (hcl_sub (hseg s hs))).2
      have h3 := (hasDerivAt_id s).mul_const (ξ.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp))
      have h4 := ((hasDerivAt_id s).const_mul (tStar / 2)).mul_const (‖ξ‖ ^ 2)
      have hcomb := ((h2.sub_const (fderiv ℝ φ x₀ ξ)).fun_sub h3).fun_sub h4
      refine (hcomb.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp [g'])).congr_deriv ?_
      rw [Matrix.sub_mulVec, dotProduct_sub]; ring
    have hg'_nonpos_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, deriv g' s ≤ 0 := fun s hs ↦ by
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
      rw [(hg'_deriv s hsIcc).deriv]
      have hquad_le : ξ.ofLp ⬝ᵥ ((euclidHessian φ (x₀ + s • ξ) - A) *ᵥ ξ.ofLp) ≤
          (∑ i : Fin N, ∑ j : Fin N, |euclidHessian φ (x₀ + s • ξ) i j - A i j|) * ‖ξ‖ ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hi : |ξ.ofLp i| ≤ ‖ξ‖ := by
          simpa using PiLp.norm_apply_le ξ i
        have hj : |ξ.ofLp j| ≤ ‖ξ‖ := by
          simpa using PiLp.norm_apply_le ξ j
        rw [Matrix.sub_apply]
        have h1 : ξ.ofLp i * ((euclidHessian φ (x₀ + s • ξ) i j - A i j) * ξ.ofLp j) ≤
            |ξ.ofLp i * ((euclidHessian φ (x₀ + s • ξ) i j - A i j) * ξ.ofLp j)| := le_abs_self _
        rw [abs_mul, abs_mul] at h1
        have h2 : |ξ.ofLp i| * (|euclidHessian φ (x₀ + s • ξ) i j - A i j| * |ξ.ofLp j|) ≤
            ‖ξ‖ * (|euclidHessian φ (x₀ + s • ξ) i j - A i j| * ‖ξ‖) := by
          gcongr
        nlinarith [abs_nonneg (euclidHessian φ (x₀ + s • ξ) i j - A i j)]
      have herr := hcl_err (x₀ + s • ξ) (hseg s hsIcc)
      nlinarith [sq_nonneg ‖ξ‖]
    have hg'_anti : AntitoneOn g' (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun s hs ↦ (hg'_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hg'_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ hg'_nonpos_deriv s (by rwa [interior_Icc] at hs))
    have hg'_le0 : ∀ s ∈ Icc (0 : ℝ) 1, g' s ≤ 0 := fun s hs ↦ by
      have h0 : g' 0 = 0 := by simp [g']
      exact (hg'_anti ⟨le_rfl, zero_le_one⟩ hs hs.1).trans_eq h0
    have hg_anti : AntitoneOn g (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hs' : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
          rw [(hg_deriv s hs').deriv]; exact hg'_le0 s hs')
    have hg1 : g 1 ≤ 0 := by
      have h0 : g 0 = 0 := by simp [g]
      exact (hg_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one).trans_eq h0
    have hv_val : v y = φ x₀ + fderiv ℝ φ x₀ ξ +
        (1 / 2 : ℝ) * (ξ.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp)) + (tStar / 4) * ρ ^ 2 := by
      simp only [v, Q, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, ξ]
      have hdot : (y - x₀).ofLp ⬝ᵥ (y - x₀).ofLp = ‖y - x₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs, sq]
      rw [hdot, hynorm]; ring
    have hg1_val : g 1 = φ y - (φ x₀ + fderiv ℝ φ x₀ ξ +
        (1 / 2 : ℝ) * (ξ.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp)) + (tStar / 4) * ρ ^ 2) := by
      simp only [g, one_smul, one_mul, one_pow, hξnorm, ξ, add_sub_cancel]; ring
    linarith
  have hD : IsPrecompactSubdomain (ball x₀ ρ) Ω :=
    (isPrecompactSubdomain_iff (ball x₀ ρ) Ω).mpr
      ⟨isOpen_ball, isCompact_closedBall x₀ ρ |>.of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall,
        closure_ball_subset_closedBall.trans (hcl_sub.trans hUΩ)⟩
  have hcomp : u x₀ ≤ (v x₀ : EReal) := hu.comparison hD hv_c2.contDiffOn
    hv_c2.continuous.continuousOn
    (fun x _ ↦ ⟨by rw [show euclidHessian v x = Q from hv_hess x]; exact htStar_adm,
      by rw [kHessianOp_def, show euclidHessian v x = Q from hv_hess x]; exact htStar_zero⟩)
    hbdry (mem_ball_self hρ_pos)
  have hv0 : v x₀ = φ x₀ - (tStar / 4) * ρ ^ 2 := by simp [v]
  rw [heq, hv0, EReal.coe_le_coe_iff] at hcomp
  nlinarith [sq_pos_of_pos hρ_pos]

/-- Clean upper semicontinuity of `y ↦ u y + (g y : EReal)` assuming `u < ⊤` on `Ω`. -/
private lemma upperSemicontinuousOn_add_coe_of_lt_top {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (htop : ∀ x ∈ Ω, u x < ⊤) (hu : UpperSemicontinuousOn u Ω) (hg : ContinuousOn g Ω) :
    UpperSemicontinuousOn (fun y ↦ u y + (g y : EReal)) Ω := by
  intro x hx b hb
  cases b using EReal.rec with
  | bot => exact absurd hb not_lt_bot
  | top =>
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact EReal.add_lt_top (htop y hy).ne (EReal.coe_ne_top _)
  | coe r =>
    have hlt : u x < ((r - g x : ℝ) : EReal) := by
      have h1 : u x + (g x : EReal) < ((r - g x : ℝ) : EReal) + (g x : EReal) := by
        rw [← EReal.coe_add, sub_add_cancel]; exact hb
      by_contra hge
      push Not at hge
      exact h1.not_ge (add_le_add_left hge _)
    have hδ : ∃ ε : ℝ, 0 < ε ∧ u x < ((r - g x - ε : ℝ) : EReal) := by
      cases hx_val : u x using EReal.rec with
      | bot => exact ⟨1, one_pos, EReal.bot_lt_coe _⟩
      | top => rw [hx_val] at hlt; exact absurd hlt (not_lt.mpr le_top)
      | coe a =>
        rw [hx_val, EReal.coe_lt_coe_iff] at hlt
        refine ⟨(r - g x - a) / 2, by linarith, ?_⟩
        rw [EReal.coe_lt_coe_iff]; linarith
    obtain ⟨ε, hε, hux⟩ := hδ
    have h1 := hu x hx ((r - g x - ε : ℝ) : EReal) hux
    have h2 : ∀ᶠ y in 𝓝[Ω] x, g y < g x + ε :=
      (hg x hx).eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1, h2] with y hy1 hy2
    calc u y + (g y : EReal)
        < ((r - g x - ε : ℝ) : EReal) + ((g x + ε : ℝ) : EReal) :=
          EReal.add_lt_add hy1 (EReal.coe_lt_coe_iff.mpr hy2)
      _ = (r : EReal) := by rw [← EReal.coe_add]; congr 1; ring

/-- **$M$-Harmonic Comparison Principle**: for $1 \le k \le N$, if $u$ is viscosity
$k$-subharmonic on $\Omega$, $M$ is SPD and lies in the dual cone of $\overline{\Gamma}_k$, and
$h \in C^2(D) \cap C(\overline{D})$ satisfies $\mathrm{tr}(M D^2 h) = 0$ on $D \Subset \Omega$
with $u \le h$ on $\partial D$, then $u \le h$ on $D$. -/
theorem comparison_of_trace_mul_hessian_eq_zero {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω D : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsKSubharmonicOn k Ω u)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    (hM_dual : ∀ A : Matrix (Fin N) (Fin N) ℝ, IsKAdmissibleMatrix k A → 0 ≤ (M * A).trace)
    (hD : IsPrecompactSubdomain D Ω) {h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hh_c2 : ContDiffOn ℝ 2 h D) (hh_cont : ContinuousOn h (closure D))
    (hh_eq : ∀ x ∈ D, (M * euclidHessian h x).trace = 0)
    (hbdry : ∀ y ∈ frontier D, u y ≤ (h y : EReal)) :
    ∀ x ∈ D, u x ≤ (h x : EReal) := by
  obtain ⟨hD_open, hD_comp, hD_sub⟩ := (isPrecompactSubdomain_iff D Ω).mp hD
  intro x₁ hx₁
  by_contra! hgt
  have hx₁_top : u x₁ < ⊤ := hu.lt_top (hD.subset hx₁)
  have hx₁_ne_bot : u x₁ ≠ ⊥ := fun hbot ↦ by rw [hbot] at hgt; exact not_lt_bot hgt
  set a : ℝ := (u x₁).toReal
  have hua : u x₁ = (a : EReal) := (EReal.coe_toReal hx₁_top.ne hx₁_ne_bot).symm
  have hagt : h x₁ < a := by rwa [hua, EReal.coe_lt_coe_iff] at hgt
  obtain ⟨yMax, _, hyMax⟩ := hD_comp.exists_isMaxOn ⟨x₁, subset_closure hx₁⟩
    (show ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) (closure D) by fun_prop)
  set K₀ : ℝ := ‖yMax‖ ^ 2 + 1
  have hK₀_pos : 0 < K₀ := by positivity
  have hK₀_ge : ∀ y ∈ closure D, ‖y‖ ^ 2 ≤ K₀ := fun y hy ↦ by
    have hle : ‖y‖ ^ 2 ≤ ‖yMax‖ ^ 2 := hyMax hy
    dsimp only [K₀]; linarith
  set η : ℝ := (a - h x₁) / (2 * K₀)
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hagt) (by positivity)
  let q : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ h y + η * (K₀ - ‖y‖ ^ 2)
  have hnorm_sq_c2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) =
        fun y ↦ ∑ i : Fin N,
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) y) ^ 2 :=
      funext fun y ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
    rw [heq]
    exact ContDiff.sum fun i _ ↦
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.pow 2
  have hq_cont : ContinuousOn q (closure D) :=
    hh_cont.add (continuousOn_const.mul (continuousOn_const.sub (by fun_prop)))
  have hq_c2 : ContDiffOn ℝ 2 q D :=
    hh_c2.add (contDiffOn_const.mul (contDiffOn_const.sub hnorm_sq_c2.contDiffOn))
  let f : EuclideanSpace ℝ (Fin N) → EReal := fun y ↦ u y + ((-q y : ℝ) : EReal)
  have hf_usc : UpperSemicontinuousOn f (closure D) :=
    upperSemicontinuousOn_add_coe_of_lt_top (fun y hy ↦ hu.lt_top (hD_sub hy))
      (hu.upperSemicontinuousOn.mono hD_sub) hq_cont.neg
  obtain ⟨xStar, hxStar_cl, hxStar_max⟩ :=
    hf_usc.exists_isMaxOn ⟨x₁, subset_closure hx₁⟩ hD_comp
  have hfx₁_pos : (0 : EReal) < f x₁ := by
    simp only [f, hua, ← EReal.coe_add, EReal.coe_pos]
    have hηK : η * K₀ = (a - h x₁) / 2 := by
      dsimp only [η]; field_simp [hK₀_pos.ne']
    have hq1 : q x₁ ≤ h x₁ + η * K₀ := by
      dsimp only [q]; nlinarith [sq_nonneg ‖x₁‖]
    linarith
  have hfxStar_pos : (0 : EReal) < f xStar := hfx₁_pos.trans_le (hxStar_max (subset_closure hx₁))
  have hxStar_D : xStar ∈ D := by
    by_contra hnotD
    have hfr : xStar ∈ frontier D := ⟨hxStar_cl, by rwa [hD_open.interior_eq]⟩
    have hle_bdry : f xStar ≤ 0 := by
      have h1 : u xStar ≤ (h xStar : EReal) := hbdry xStar hfr
      have h2 : h xStar ≤ q xStar := by
        dsimp only [q]; nlinarith [hK₀_ge xStar hxStar_cl]
      calc f xStar = u xStar + ((-q xStar : ℝ) : EReal) := rfl
        _ ≤ (q xStar : EReal) + ((-q xStar : ℝ) : EReal) :=
            add_le_add_left (h1.trans (EReal.coe_le_coe_iff.mpr h2)) _
        _ = 0 := by rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    exact hfxStar_pos.not_ge hle_bdry
  have hfxStar_lt_top : f xStar < ⊤ :=
    EReal.add_lt_top (hu.lt_top (hD.subset hxStar_D)).ne (EReal.coe_ne_top _)
  have hfxStar_ne_bot : f xStar ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hfxStar_pos; exact not_lt_bot hfxStar_pos
  set c : ℝ := (f xStar).toReal
  have hfc : f xStar = (c : EReal) := (EReal.coe_toReal hfxStar_lt_top.ne hfxStar_ne_bot).symm
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ q y + c
  have hφ_c2 : ContDiffOn ℝ 2 φ D := hq_c2.add contDiffOn_const
  have hφ_le : ∀ y ∈ D, u y ≤ (φ y : EReal) := fun y hy ↦ by
    have hm : u y + ((-q y : ℝ) : EReal) ≤ (c : EReal) := hfc ▸ hxStar_max (subset_closure hy)
    have hadd := add_le_add_left hm (q y : EReal)
    rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero, ← EReal.coe_add,
      add_comm] at hadd
    exact hadd
  have hφ_eq : u xStar = (φ xStar : EReal) := by
    have hadd := congrArg (· + (q xStar : EReal)) hfc
    simp only [f, add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at hadd
    simpa [φ, add_comm] using hadd
  have hadm : IsKAdmissibleMatrix k (euclidHessian φ xStar) :=
    isKAdmissibleMatrix_of_touch_above hk1 hkN hD_open hD.subset hu hφ_c2 hxStar_D hφ_le hφ_eq
  have htr_nonneg : 0 ≤ (M * euclidHessian φ xStar).trace := hM_dual _ hadm
  have hφ_hess : euclidHessian φ xStar = euclidHessian h xStar - (2 * η) • 1 := by
    have hq_eq : q = fun y ↦ (h y + (-2 * η) * ((1 / 2 : ℝ) * ‖y‖ ^ 2)) + η * K₀ :=
      funext fun y ↦ by dsimp only [q]; ring
    have hnorm_c2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        xStar := (contDiff_const.mul hnorm_sq_c2).contDiffAt
    have hh_at : ContDiffAt ℝ 2 h xStar := hh_c2.contDiffAt (hD_open.mem_nhds hxStar_D)
    simp only [φ, euclidHessian_add_const, hq_eq]
    rw [hessianMatrix_add hh_at (contDiffAt_const.mul hnorm_c2),
      hessianMatrix_const_mul (-2 * η) hnorm_c2, euclidHessian_half_norm_sq]
    ext i j; simp [sub_eq_add_neg]
  rw [hφ_hess, Matrix.mul_sub, Matrix.trace_sub, hh_eq xStar hxStar_D, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, zero_sub] at htr_nonneg
  have hM_tr_pos : 0 < M.trace := by
    have hN : 0 < N := lt_of_lt_of_le (Nat.succ_le_iff.mp hk1) hkN
    let i₀ : Fin N := ⟨0, hN⟩
    have hdiag : ∀ i : Fin N, 0 < M i i := fun i ↦ by
      have h := hM.2 (Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0) :
        Finsupp.single i (1 : ℝ) ≠ 0)
      simpa using h
    exact Finset.sum_pos (fun i _ ↦ hdiag i) ⟨i₀, Finset.mem_univ i₀⟩
  nlinarith

end TouchingAndComparison

end TauCeti.PDE
