/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.AnalyticCollarChart

import PaperLib.Analysis.PDE.SingularReactionDiffusion.CollarPushforward
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Curvilinear Collar Calculus, Chain-Rule Equivalence, and Collar Integration

Develops curvilinear differential operators in inward normal--arclength coordinates
$(\rho, \theta)$, forward and inverse higher-order chain-rule derivative bounds on compact
coordinate strips, Jacobian change-of-variables integration formulas, and the interior ball +
boundary collar cover for planar boundary collar coordinates:

1. **Curvilinear gradient, Laplacian, and chain-rule equivalences**: unit-speed Frenet identities
   (`collar_iteratedDeriv2_X`, `collar_iteratedDeriv2_Y` under $C^2$ regularity), orthogonal frame
   partial rules (`planarPartial_comp_collar`, `planarGradSq_comp_collar` under $C^2$/$C^1$
   regularity), exact collar Laplacian formula `collar_laplacian_eq` (under $C^3$/$C^2$ regularity),
   and compact-strip forward/inverse higher-order derivative bounds on arbitrary strips
   $[a, b] \times \mathbb{R}$ (`exists_collar_chain_forward_bound`,
   `exists_collar_chain_inverse_bound`).
2. **Collar change of variables and interior-collar cover**: exact Jacobian integration
   `setIntegral_collar_image_eq`, two-sided integral bounds under general Jacobian bounds
   $c \le J \le C$ (`setIntegral_collar_image_le`, `setIntegral_collar_image_ge`), and the finite
   Euclidean interior ball + collar strip cover `exists_interior_ball_cover_union_collar`.

## Main declarations

* `PaperLib.SingularReactionDiffusion.collar_iteratedDeriv2_X`,
  `PaperLib.SingularReactionDiffusion.collar_iteratedDeriv2_Y`,
  `PaperLib.SingularReactionDiffusion.planarPartial_comp_collar`,
  `PaperLib.SingularReactionDiffusion.planarGradSq_comp_collar`,
  `PaperLib.SingularReactionDiffusion.collar_laplacian_eq`
* `PaperLib.SingularReactionDiffusion.exists_collar_chain_forward_bound`,
  `PaperLib.SingularReactionDiffusion.exists_collar_chain_inverse_bound`
* `PaperLib.SingularReactionDiffusion.setIntegral_collar_image_eq`,
  `PaperLib.SingularReactionDiffusion.setIntegral_collar_image_le`,
  `PaperLib.SingularReactionDiffusion.setIntegral_collar_image_ge`,
  `PaperLib.SingularReactionDiffusion.exists_interior_ball_cover_union_collar`

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602`.
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`, DOI: `10.1007/b84212`.
-/

public section

noncomputable section

namespace PaperLib.SingularReactionDiffusion

open PaperLib.PDE _root_.MeasureTheory Metric Set Filter Topology
open scoped ContDiff

private lemma nat_le_top_enat (k : ℕ) : (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp

private lemma contDiff_deriv_of_succ {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) g) : ContDiff ℝ (n : ℕ∞ω) (deriv g) := by
  have heq : deriv g = fun t ↦ fderiv ℝ g t 1 :=
    funext fun t ↦ (hg.differentiable (by simp) t).hasFDerivAt.hasDerivAt.deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
    (hg.fderiv_right (m := (n : ℕ∞ω)) (by simp))

private lemma continuous_iteratedDeriv_two {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (iteratedDeriv 2 g) := by
  have heq : iteratedDeriv 2 g = deriv (deriv g) := by
    ext θ
    rw [iteratedDeriv_succ', iteratedDeriv_one]
  rw [heq]
  have hd1 : ContDiff ℝ 1 (deriv g) := contDiff_deriv_of_succ (n := 1) hg
  exact (contDiff_deriv_of_succ (n := 0) hd1).continuous

private lemma continuous_collarCurvature {X Y : ℝ → ℝ} (hX : ContDiff ℝ 2 X)
    (hY : ContDiff ℝ 2 Y) : Continuous (collarCurvature X Y) := by
  have heq : collarCurvature X Y =
      fun θ ↦ deriv X θ * iteratedDeriv 2 Y θ - deriv Y θ * iteratedDeriv 2 X θ := by
    ext θ
    exact collarCurvature_def X Y θ
  rw [heq]
  exact (((contDiff_deriv_of_succ (n := 1) hX).continuous).mul
      (continuous_iteratedDeriv_two hY)).sub
    (((contDiff_deriv_of_succ (n := 1) hY).continuous).mul (continuous_iteratedDeriv_two hX))

private lemma continuous_collarJacobian {X Y : ℝ → ℝ} (hX : ContDiff ℝ 2 X)
    (hY : ContDiff ℝ 2 Y) : Continuous (fun p : ℝ × ℝ ↦ collarJacobian X Y p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ collarJacobian X Y p.1 p.2) =
      fun p ↦ 1 - p.1 * collarCurvature X Y p.2 := funext fun p ↦ collarJacobian_def X Y p.1 p.2
  rw [heq]
  exact continuous_const.sub
    (continuous_fst.mul ((continuous_collarCurvature hX hY).comp continuous_snd))

private lemma contDiff_collarCurvature {X Y : ℝ → ℝ} (hX : ContDiff ℝ 3 X)
    (hY : ContDiff ℝ 3 Y) : ContDiff ℝ 1 (collarCurvature X Y) := by
  have heq : collarCurvature X Y =
      fun θ ↦ deriv X θ * deriv (deriv Y) θ - deriv Y θ * deriv (deriv X) θ := by
    ext θ
    rw [collarCurvature_def, iteratedDeriv_succ', iteratedDeriv_one,
      iteratedDeriv_succ', iteratedDeriv_one]
  rw [heq]
  have hX1 : ContDiff ℝ 1 (deriv X) := (contDiff_deriv_of_succ (n := 2) hX).of_le (by decide)
  have hY1 : ContDiff ℝ 1 (deriv Y) := (contDiff_deriv_of_succ (n := 2) hY).of_le (by decide)
  have hX2 : ContDiff ℝ 1 (deriv (deriv X)) :=
    contDiff_deriv_of_succ (n := 1) (contDiff_deriv_of_succ (n := 2) hX)
  have hY2 : ContDiff ℝ 1 (deriv (deriv Y)) :=
    contDiff_deriv_of_succ (n := 1) (contDiff_deriv_of_succ (n := 2) hY)
  exact (hX1.mul hY2).sub (hY1.mul hX2)

private lemma collar_mod_period {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    ∃ k : ℤ, θ - (k : ℝ) * L ∈ Ico 0 L := by
  refine ⟨⌊θ / L⌋, ?_⟩
  have h1 := Int.floor_le (θ / L)
  have h2 := Int.lt_floor_add_one (θ / L)
  rw [le_div_iff₀ hL] at h1
  rw [div_lt_iff₀ hL] at h2
  exact ⟨by linarith, by linarith⟩

private lemma boundaryCollarMap2D_add_int_mul {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) (ρ θ : ℝ) (k : ℤ) :
    boundaryCollarMap2D X Y (ρ, θ + (k : ℝ) * L) = boundaryCollarMap2D X Y (ρ, θ) := by
  have hp : Function.Periodic (fun t ↦ boundaryCollarMap2D X Y (ρ, t)) L := fun t ↦
    boundaryCollarMap2D_periodic_snd hX hY ρ t
  simpa only [add_comm ((k : ℝ) * L) θ] using hp.int_mul k θ

private def collarDerivCLE (X Y : ℝ → ℝ) (ρ θ : ℝ)
    (hJ : collarJacobian X Y ρ θ ≠ 0) (hunit : deriv X θ ^ 2 + deriv Y θ ^ 2 = 1) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let a : ℝ := -deriv Y θ
  let b : ℝ := deriv X θ - ρ * iteratedDeriv 2 Y θ
  let c : ℝ := deriv X θ
  let d : ℝ := deriv Y θ + ρ * iteratedDeriv 2 X θ
  have hdet : a * d - b * c ≠ 0 := by
    have heq : a * d - b * c = -collarJacobian X Y ρ θ := by
      simp only [collarJacobian_def, collarCurvature_def, a, b, c, d]
      linear_combination -hunit
    rw [heq]
    exact neg_ne_zero.mpr hJ
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (a * v.1 + b * v.2, c * v.1 + d * v.2)
      invFun := fun w ↦
        ((d * w.1 - b * w.2) / (a * d - b * c), (-c * w.1 + a * w.2) / (a * d - b * c))
      map_add' := fun u v ↦ by ext <;> simp <;> ring
      map_smul' := fun r v ↦ by ext <;> simp [smul_eq_mul] <;> ring
      left_inv := fun v ↦ by
        ext <;> dsimp
        · rw [div_eq_iff hdet]; ring
        · rw [div_eq_iff hdet]; ring
      right_inv := fun w ↦ by
        ext <;> dsimp
        · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring
        · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring }

private lemma hasDerivAt_deriv_iteratedDeriv2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (θ : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f θ) θ := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  exact ((contDiff_deriv_of_succ (n := 1) hf).differentiable (by decide) θ).hasDerivAt

private lemma hasFDerivAt_boundaryCollarMap2D (X Y : ℝ → ℝ) (hX : ContDiff ℝ 2 X)
    (hY : ContDiff ℝ 2 Y) (ρ θ : ℝ) :
    HasFDerivAt (boundaryCollarMap2D X Y)
      (((-deriv Y θ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (deriv X θ - ρ * iteratedDeriv 2 Y θ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (deriv X θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (deriv Y θ + ρ * iteratedDeriv 2 X θ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (ρ, θ) := by
  have hX1 : HasDerivAt X (deriv X θ) θ := (hX.differentiable (by decide) θ).hasDerivAt
  have hY1 : HasDerivAt Y (deriv Y θ) θ := (hY.differentiable (by decide) θ).hasDerivAt
  have hX2 := hasDerivAt_deriv_iteratedDeriv2 hX θ
  have hY2 := hasDerivAt_deriv_iteratedDeriv2 hY θ
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ X p.2 - p.1 * deriv Y p.2)
      (((-deriv Y θ) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((deriv X θ - ρ * iteratedDeriv 2 Y θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (ρ, θ) := by
    have h1 := hX1.comp_hasFDerivAt (ρ, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (ρ, θ))).mul
      (hY2.comp_hasFDerivAt (ρ, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
    refine (h1.sub h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [smul_eq_mul]; ring
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ Y p.2 + p.1 * deriv X p.2)
      ((deriv X θ • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((deriv Y θ + ρ * iteratedDeriv 2 X θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (ρ, θ) := by
    have h1 := hY1.comp_hasFDerivAt (ρ, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (ρ, θ))).mul
      (hX2.comp_hasFDerivAt (ρ, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
    refine (h1.add h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [smul_eq_mul]; ring
  have heq : boundaryCollarMap2D X Y =
      fun p : ℝ × ℝ ↦ (X p.2 - p.1 * deriv Y p.2, Y p.2 + p.1 * deriv X p.2) :=
    funext fun p ↦ boundaryCollarMap2D_def X Y p.1 p.2
  rw [heq]
  exact hfst.prodMk hsnd

private lemma differentiable_boundaryCollarMap2D (X Y : ℝ → ℝ) (hX : ContDiff ℝ 2 X)
    (hY : ContDiff ℝ 2 Y) : Differentiable ℝ (boundaryCollarMap2D X Y) := fun p ↦
  (hasFDerivAt_boundaryCollarMap2D X Y hX hY p.1 p.2).differentiableAt

private lemma hasFDerivAt_boundaryCollarMap2D_equiv (X Y : ℝ → ℝ) (hX : ContDiff ℝ 2 X)
    (hY : ContDiff ℝ 2 Y) (ρ θ : ℝ)
    (hJ : collarJacobian X Y ρ θ ≠ 0) (hunit : deriv X θ ^ 2 + deriv Y θ ^ 2 = 1) :
    HasFDerivAt (boundaryCollarMap2D X Y)
      ((collarDerivCLE X Y ρ θ hJ hunit : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (ρ, θ) := by
  refine (hasFDerivAt_boundaryCollarMap2D X Y hX hY ρ θ).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  ext <;> simp [collarDerivCLE, smul_eq_mul]

private lemma det_linearMap_prod2 (a b c d : ℝ) :
    LinearMap.det
      ({ toFun := fun v : ℝ × ℝ ↦ (a * v.1 + b * v.2, c * v.1 + d * v.2)
         map_add' := fun u v ↦ by ext <;> simp <;> ring
         map_smul' := fun r v ↦ by ext <;> simp [smul_eq_mul] <;> ring } :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      a * d - b * c := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun f ↦ (f 0, f 1)
      map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  let B : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := (Pi.basisFun ℝ (Fin 2)).map e.symm
  have hB0 : B 0 = ((1 : ℝ), (0 : ℝ)) := by
    change (Pi.basisFun ℝ (Fin 2) 0 0, Pi.basisFun ℝ (Fin 2) 0 1) = (1, 0)
    simp
  have hB1 : B 1 = ((0 : ℝ), (1 : ℝ)) := by
    change (Pi.basisFun ℝ (Fin 2) 1 0, Pi.basisFun ℝ (Fin 2) 1 1) = (0, 1)
    simp
  have hrep0 : ∀ p : ℝ × ℝ, B.repr p 0 = p.1 := fun p ↦ by
    simp only [B, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Pi.basisFun_repr]
    rfl
  have hrep1 : ∀ p : ℝ × ℝ, B.repr p 1 = p.2 := fun p ↦ by
    simp only [B, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Pi.basisFun_repr]
    rfl
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, hB0, hB1, hrep0, hrep1, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private lemma det_fderiv_boundaryCollarMap2D (X Y : ℝ → ℝ) (hX : ContDiff ℝ 2 X)
    (hY : ContDiff ℝ 2 Y) (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1) (ρ θ : ℝ) :
    LinearMap.det (fderiv ℝ (boundaryCollarMap2D X Y) (ρ, θ)).toLinearMap =
      -collarJacobian X Y ρ θ := by
  have hfd := (hasFDerivAt_boundaryCollarMap2D X Y hX hY ρ θ).fderiv
  rw [hfd]
  erw [det_linearMap_prod2 (-deriv Y θ) (deriv X θ - ρ * iteratedDeriv 2 Y θ)
    (deriv X θ) (deriv Y θ + ρ * iteratedDeriv 2 X θ)]
  have hu := hunit θ
  simp only [collarJacobian_def, collarCurvature_def]
  linear_combination -hu

private lemma norm_iteratedFDeriv_comp_le_sum_bound
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} {r : ℕ}
    (hg : ContDiffAt ℝ r g (f x)) (hf : ContDiffAt ℝ r f x)
    {B : ℝ} (hB : 1 ≤ B)
    (hf_bd : ∀ j : ℕ, 1 ≤ j → j ≤ r → ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    ‖iteratedFDeriv ℝ r (g ∘ f) x‖ ≤
      B ^ r * ∑ c : OrderedFinpartition r, ‖iteratedFDeriv ℝ c.length g (f x)‖ := by
  rw [iteratedFDeriv_comp hg hf le_rfl]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
  have hprod : ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ ≤ B ^ r := by
    calc ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) f x‖
        ≤ ∏ _i : Fin c.length, B := by
          gcongr with i
          exact hf_bd (c.partSize i) (c.partSize_pos i) (c.partSize_le i)
      _ = B ^ c.length := by simp
      _ ≤ B ^ r := pow_le_pow_right₀ hB c.length_le
  rw [mul_comm (B ^ r)]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-! ### 1. Curvilinear Frame, Collar Gradient, Collar Laplacian, and Chain-Rule Bounds -/

section CurvilinearCalculus

/-- First Frenet identity for a unit-speed boundary curve:
$X''(\theta) = -\kappa(\theta) Y'(\theta)$. -/
theorem collar_iteratedDeriv2_X {X Y : ℝ → ℝ} (hX : ContDiff ℝ 2 X)
    (hY : ContDiff ℝ 2 Y) (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1) (θ : ℝ) :
    iteratedDeriv 2 X θ = -collarCurvature X Y θ * deriv Y θ := by
  have hX2 := hasDerivAt_deriv_iteratedDeriv2 hX θ
  have hY2 := hasDerivAt_deriv_iteratedDeriv2 hY θ
  have h0 := ((hX2.pow 2).add (hY2.pow 2)).unique
    ((hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hunit))
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at h0
  have horth : deriv X θ * iteratedDeriv 2 X θ + deriv Y θ * iteratedDeriv 2 Y θ = 0 := by
    linarith
  have hu := hunit θ
  rw [collarCurvature_def]
  linear_combination (deriv X θ) * horth - (iteratedDeriv 2 X θ) * hu

/-- Second Frenet identity for a unit-speed boundary curve:
$Y''(\theta) = \kappa(\theta) X'(\theta)$. -/
theorem collar_iteratedDeriv2_Y {X Y : ℝ → ℝ} (hX : ContDiff ℝ 2 X)
    (hY : ContDiff ℝ 2 Y) (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1) (θ : ℝ) :
    iteratedDeriv 2 Y θ = collarCurvature X Y θ * deriv X θ := by
  have hX2 := hasDerivAt_deriv_iteratedDeriv2 hX θ
  have hY2 := hasDerivAt_deriv_iteratedDeriv2 hY θ
  have h0 := ((hX2.pow 2).add (hY2.pow 2)).unique
    ((hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hunit))
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at h0
  have horth : deriv X θ * iteratedDeriv 2 X θ + deriv Y θ * iteratedDeriv 2 Y θ = 0 := by
    linarith
  have hu := hunit θ
  rw [collarCurvature_def]
  linear_combination (deriv Y θ) * horth - (iteratedDeriv 2 Y θ) * hu

/-- Chain rule for normal and tangential collar partial derivatives of $v \circ \psi$. -/
theorem planarPartial_comp_collar {X Y : ℝ → ℝ} (hX : ContDiff ℝ 2 X)
    (hY : ContDiff ℝ 2 Y) (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (ρ θ : ℝ) :
    let ψ := boundaryCollarMap2D X Y
    planarPartialX (v ∘ ψ) ρ θ =
      -deriv Y θ * planarPartialX v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2 +
        deriv X θ * planarPartialY v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2 ∧
    planarPartialY (v ∘ ψ) ρ θ =
      collarJacobian X Y ρ θ *
        (deriv X θ * planarPartialX v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2 +
          deriv Y θ * planarPartialY v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2) := by
  intro ψ
  have hfd_v := (hv.differentiable (by decide) (ψ (ρ, θ))).hasFDerivAt
  have hvx : fderiv ℝ v (ψ (ρ, θ)) (1, 0) = planarPartialX v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2 := by
    rw [planarPartialX_def]
    have hc : HasDerivAt (fun s : ℝ ↦ (s, (ψ (ρ, θ)).2)) (1, 0) (ψ (ρ, θ)).1 :=
      (hasDerivAt_id (ψ (ρ, θ)).1).prodMk (hasDerivAt_const (ψ (ρ, θ)).1 (ψ (ρ, θ)).2)
    exact (hfd_v.comp_hasDerivAt (ψ (ρ, θ)).1 hc).deriv.symm
  have hvy : fderiv ℝ v (ψ (ρ, θ)) (0, 1) = planarPartialY v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2 := by
    rw [planarPartialY_def]
    have hc : HasDerivAt (fun s : ℝ ↦ ((ψ (ρ, θ)).1, s)) (0, 1) (ψ (ρ, θ)).2 :=
      (hasDerivAt_const (ψ (ρ, θ)).2 (ψ (ρ, θ)).1).prodMk (hasDerivAt_id (ψ (ρ, θ)).2)
    exact (hfd_v.comp_hasDerivAt (ψ (ρ, θ)).2 hc).deriv.symm
  have hfderiv_apply : ∀ w : ℝ × ℝ,
      fderiv ℝ v (ψ (ρ, θ)) w =
        w.1 * planarPartialX v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2 +
          w.2 * planarPartialY v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2 := fun w ↦ by
    have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, hvx, hvy]
    simp [smul_eq_mul]
  constructor
  · rw [planarPartialX_def]
    have hψr : HasDerivAt (fun r ↦ ψ (r, θ)) (-deriv Y θ, deriv X θ) ρ := by
      have heq : (fun r ↦ ψ (r, θ)) =
          fun r ↦ (X θ - r * deriv Y θ, Y θ + r * deriv X θ) :=
        funext fun r ↦ boundaryCollarMap2D_def X Y r θ
      rw [heq]
      have h1 : HasDerivAt (fun r ↦ X θ - r * deriv Y θ) (-deriv Y θ) ρ := by
        simpa using (hasDerivAt_const ρ (X θ)).fun_sub ((hasDerivAt_id ρ).mul_const (deriv Y θ))
      have h2 : HasDerivAt (fun r ↦ Y θ + r * deriv X θ) (deriv X θ) ρ := by
        simpa using (hasDerivAt_const ρ (Y θ)).fun_add ((hasDerivAt_id ρ).mul_const (deriv X θ))
      exact h1.prodMk h2
    exact (hfd_v.comp_hasDerivAt ρ hψr).deriv.trans (hfderiv_apply _)
  · rw [planarPartialY_def]
    have hX1 : HasDerivAt X (deriv X θ) θ := (hX.differentiable (by decide) θ).hasDerivAt
    have hY1 : HasDerivAt Y (deriv Y θ) θ := (hY.differentiable (by decide) θ).hasDerivAt
    have hX2 := hasDerivAt_deriv_iteratedDeriv2 hX θ
    have hY2 := hasDerivAt_deriv_iteratedDeriv2 hY θ
    have hψt : HasDerivAt (fun t ↦ ψ (ρ, t))
        (deriv X θ - ρ * iteratedDeriv 2 Y θ, deriv Y θ + ρ * iteratedDeriv 2 X θ) θ := by
      have heq : (fun t ↦ ψ (ρ, t)) =
          fun t ↦ (X t - ρ * deriv Y t, Y t + ρ * deriv X t) :=
        funext fun t ↦ boundaryCollarMap2D_def X Y ρ t
      rw [heq]
      exact (hX1.fun_sub (hY2.const_mul ρ)).prodMk (hY1.fun_add (hX2.const_mul ρ))
    refine (hfd_v.comp_hasDerivAt θ hψt).deriv.trans ?_
    rw [hfderiv_apply, collar_iteratedDeriv2_X hX hY hunit θ,
      collar_iteratedDeriv2_Y hX hY hunit θ, collarJacobian_def]
    ring

/-- Orthogonal invariance of the squared planar gradient in collar coordinates:
$|\nabla v(\psi(\rho, \theta))|^2 =
(\partial_\rho \tilde{v})^2 + J^{-2}(\partial_\theta \tilde{v})^2$. -/
theorem planarGradSq_comp_collar {X Y : ℝ → ℝ} (hX : ContDiff ℝ 2 X)
    (hY : ContDiff ℝ 2 Y) (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) {ρ θ : ℝ}
    (hJ : collarJacobian X Y ρ θ ≠ 0) :
    let ψ := boundaryCollarMap2D X Y
    planarPartialX v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2 ^ 2 +
        planarPartialY v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2 ^ 2 =
      planarPartialX (v ∘ ψ) ρ θ ^ 2 +
        (collarJacobian X Y ρ θ)⁻¹ ^ 2 * planarPartialY (v ∘ ψ) ρ θ ^ 2 := by
  intro ψ
  obtain ⟨hr, ht⟩ := planarPartial_comp_collar hX hY hunit hv ρ θ
  change planarPartialX (v ∘ ψ) ρ θ = _ at hr
  change planarPartialY (v ∘ ψ) ρ θ = _ at ht
  rw [hr, ht, show (collarJacobian X Y ρ θ)⁻¹ ^ 2 *
      (collarJacobian X Y ρ θ * (deriv X θ *
        planarPartialX v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2 +
        deriv Y θ * planarPartialY v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2)) ^ 2 =
      (collarJacobian X Y ρ θ * (collarJacobian X Y ρ θ)⁻¹) ^ 2 *
        (deriv X θ * planarPartialX v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2 +
          deriv Y θ * planarPartialY v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2) ^ 2 by ring,
    mul_inv_cancel₀ hJ, one_pow, one_mul]
  have hu := hunit θ
  linear_combination -(planarPartialX v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2 ^ 2 +
    planarPartialY v (ψ (ρ, θ)).1 (ψ (ρ, θ)).2 ^ 2) * hu

private lemma sndFDeriv_apply_e10 {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 2 v) (p : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ v) p (1, 0) (1, 0) = planarIteratedPartial 2 0 v p.1 p.2 := by
  let L10 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hdv_diff : DifferentiableAt ℝ (fderiv ℝ v) p :=
    (hv.fderiv_right (m := 1) (by decide)).differentiable (by decide) p
  simp only [planarIteratedPartial_def, iteratedDeriv_zero, iteratedDeriv_succ']
  have hstep : (fun s ↦ deriv (fun u ↦ v (u, p.2)) s) =
      fun s ↦ L10 (fderiv ℝ v (s, p.2)) := funext fun s ↦ by
    have hd := (hv.differentiable (by decide) (s, p.2)).hasFDerivAt
    have hc : HasDerivAt (fun u : ℝ ↦ (u, p.2)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s p.2)
    exact (hd.comp_hasDerivAt s hc).deriv
  have hstep' : deriv (deriv fun s ↦ v (s, p.2)) p.1 =
      deriv (fun s ↦ L10 (fderiv ℝ v (s, p.2))) p.1 :=
    congrArg (fun g ↦ deriv g p.1) hstep
  rw [hstep']
  have hdcl : HasFDerivAt (L10 ∘ fderiv ℝ v) (L10.comp (fderiv ℝ (fderiv ℝ v) p)) p :=
    L10.hasFDerivAt.comp p hdv_diff.hasFDerivAt
  have hdline : HasDerivAt (fun s ↦ (s, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hdcl.comp_hasDerivAt p.1 hdline).deriv.symm

private lemma sndFDeriv_apply_e01 {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 2 v) (p : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) = planarIteratedPartial 0 2 v p.1 p.2 := by
  let L01 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  have hdv_diff : DifferentiableAt ℝ (fderiv ℝ v) p :=
    (hv.fderiv_right (m := 1) (by decide)).differentiable (by decide) p
  simp only [planarIteratedPartial_def, iteratedDeriv_zero, iteratedDeriv_succ']
  have hstep : (deriv fun u ↦ v (p.1, u)) =
      fun s ↦ L01 (fderiv ℝ v (p.1, s)) := funext fun s ↦ by
    have hd := (hv.differentiable (by decide) (p.1, s)).hasFDerivAt
    have hc : HasDerivAt (fun u : ℝ ↦ (p.1, u)) (0, 1) s :=
      (hasDerivAt_const s p.1).prodMk (hasDerivAt_id s)
    exact (hd.comp_hasDerivAt s hc).deriv
  rw [hstep]
  have hdcl : HasFDerivAt (L01 ∘ fderiv ℝ v) (L01.comp (fderiv ℝ (fderiv ℝ v) p)) p :=
    L01.hasFDerivAt.comp p hdv_diff.hasFDerivAt
  have hdline : HasDerivAt (fun s ↦ (p.1, s)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hdcl.comp_hasDerivAt p.2 hdline).deriv.symm

private lemma planarLaplacian_eq_sndFDeriv_frame {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (u₁ u₂ : ℝ) (hu : u₁ ^ 2 + u₂ ^ 2 = 1) (p : ℝ × ℝ) :
    planarLaplacian v p =
      fderiv ℝ (fderiv ℝ v) p (-u₂, u₁) (-u₂, u₁) +
        fderiv ℝ (fderiv ℝ v) p (u₁, u₂) (u₁, u₂) := by
  let H := fderiv ℝ (fderiv ℝ v) p
  have hH_symm : H (1, 0) (0, 1) = H (0, 1) (1, 0) :=
    (hv.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) |>.eq (1, 0) (0, 1)
  have hH_split : ∀ a b : ℝ × ℝ, H a b =
      a.1 * b.1 * H (1, 0) (1, 0) + (a.1 * b.2 + a.2 * b.1) * H (1, 0) (0, 1) +
        a.2 * b.2 * H (0, 1) (0, 1) := fun a b ↦ by
    have ha : a = a.1 • ((1 : ℝ), (0 : ℝ)) + a.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hb : b = b.1 • ((1 : ℝ), (0 : ℝ)) + b.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [ha, hb]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hH_symm]
    ring
  rw [planarLaplacian_def, ← sndFDeriv_apply_e10 hv p, ← sndFDeriv_apply_e01 hv p]
  change H (1, 0) (1, 0) + H (0, 1) (0, 1) = H (-u₂, u₁) (-u₂, u₁) + H (u₁, u₂) (u₁, u₂)
  rw [hH_split (-u₂, u₁) (-u₂, u₁), hH_split (u₁, u₂) (u₁, u₂)]
  linear_combination -(H (1, 0) (1, 0) + H (0, 1) (0, 1)) * hu

private lemma hasDerivAt_collar_fst (X Y : ℝ → ℝ) (θ r : ℝ) :
    HasDerivAt (fun s ↦ boundaryCollarMap2D X Y (s, θ)) (-deriv Y θ, deriv X θ) r := by
  have heq : (fun s ↦ boundaryCollarMap2D X Y (s, θ)) =
      fun s ↦ (X θ - s * deriv Y θ, Y θ + s * deriv X θ) :=
    funext fun s ↦ boundaryCollarMap2D_def X Y s θ
  rw [heq]
  have h1 : HasDerivAt (fun s ↦ X θ - s * deriv Y θ) (-deriv Y θ) r := by
    simpa using (hasDerivAt_const r (X θ)).fun_sub ((hasDerivAt_id r).mul_const (deriv Y θ))
  have h2 : HasDerivAt (fun s ↦ Y θ + s * deriv X θ) (deriv X θ) r := by
    simpa using (hasDerivAt_const r (Y θ)).fun_add ((hasDerivAt_id r).mul_const (deriv X θ))
  exact h1.prodMk h2

private lemma hasDerivAt_collar_snd {X Y : ℝ → ℝ} (hX : ContDiff ℝ 2 X)
    (hY : ContDiff ℝ 2 Y) (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1) (ρ s : ℝ) :
    HasDerivAt (fun r ↦ boundaryCollarMap2D X Y (ρ, r))
      (collarJacobian X Y ρ s • (deriv X s, deriv Y s)) s := by
  have heq : (fun r ↦ boundaryCollarMap2D X Y (ρ, r)) =
      fun r ↦ (X r - ρ * deriv Y r, Y r + ρ * deriv X r) :=
    funext fun r ↦ boundaryCollarMap2D_def X Y ρ r
  rw [heq]
  have hX1 : HasDerivAt X (deriv X s) s := (hX.differentiable (by decide) s).hasDerivAt
  have hY1 : HasDerivAt Y (deriv Y s) s := (hY.differentiable (by decide) s).hasDerivAt
  have hX2 := hasDerivAt_deriv_iteratedDeriv2 hX s
  have hY2 := hasDerivAt_deriv_iteratedDeriv2 hY s
  refine ((hX1.fun_sub (hY2.const_mul ρ)).prodMk (hY1.fun_add (hX2.const_mul ρ))).congr_deriv ?_
  ext
  · change deriv X s - ρ * iteratedDeriv 2 Y s = collarJacobian X Y ρ s * deriv X s
    rw [collar_iteratedDeriv2_Y hX hY hunit s, collarJacobian_def]
    ring
  · change deriv Y s + ρ * iteratedDeriv 2 X s = collarJacobian X Y ρ s * deriv Y s
    rw [collar_iteratedDeriv2_X hX hY hunit s, collarJacobian_def]
    ring

private lemma collar_planarIteratedPartial_2_0 (X Y : ℝ → ℝ) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (ρ θ : ℝ) :
    planarIteratedPartial 2 0 (v ∘ boundaryCollarMap2D X Y) ρ θ =
      fderiv ℝ (fderiv ℝ v) (boundaryCollarMap2D X Y (ρ, θ))
        (-deriv Y θ, deriv X θ) (-deriv Y θ, deriv X θ) := by
  have hdv_diff : DifferentiableAt ℝ (fderiv ℝ v) (boundaryCollarMap2D X Y (ρ, θ)) :=
    (hv.fderiv_right (m := 1) (by decide)).differentiable (by decide) _
  simp only [planarIteratedPartial_def, iteratedDeriv_zero, iteratedDeriv_succ']
  have hstep : (deriv fun s ↦ (v ∘ boundaryCollarMap2D X Y) (s, θ)) =
      fun r ↦ fderiv ℝ v (boundaryCollarMap2D X Y (r, θ)) (-deriv Y θ, deriv X θ) :=
    funext fun r ↦ ((hv.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_collar_fst X Y θ r)).deriv
  rw [hstep]
  have hfd_cl : HasDerivAt (fun r ↦ fderiv ℝ v (boundaryCollarMap2D X Y (r, θ)))
      (fderiv ℝ (fderiv ℝ v) (boundaryCollarMap2D X Y (ρ, θ)) (-deriv Y θ, deriv X θ)) ρ :=
    hdv_diff.hasFDerivAt.comp_hasDerivAt ρ (hasDerivAt_collar_fst X Y θ ρ)
  have hconst : HasDerivAt (fun _ : ℝ ↦ (-deriv Y θ, deriv X θ)) (0 : ℝ × ℝ) ρ :=
    hasDerivAt_const ρ _
  have hclm := (hfd_cl.clm_apply hconst).deriv
  simp only [map_zero, add_zero] at hclm
  exact hclm

private lemma hasDerivAt_tangentVec {X Y : ℝ → ℝ} (hX : ContDiff ℝ 2 X)
    (hY : ContDiff ℝ 2 Y) (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1) (θ : ℝ) :
    HasDerivAt (fun s ↦ (deriv X s, deriv Y s))
      (collarCurvature X Y θ • (-deriv Y θ, deriv X θ)) θ := by
  have hX2 := hasDerivAt_deriv_iteratedDeriv2 hX θ
  have hY2 := hasDerivAt_deriv_iteratedDeriv2 hY θ
  refine (hX2.prodMk hY2).congr_deriv ?_
  ext
  · change iteratedDeriv 2 X θ = collarCurvature X Y θ * -deriv Y θ
    rw [collar_iteratedDeriv2_X hX hY hunit θ]
    ring
  · change iteratedDeriv 2 Y θ = collarCurvature X Y θ * deriv X θ
    exact collar_iteratedDeriv2_Y hX hY hunit θ

private lemma hasDerivAt_fderiv_comp_apply {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    {φ w : ℝ → ℝ × ℝ} {φ' w' : ℝ × ℝ} {θ : ℝ}
    (hφ : HasDerivAt φ φ' θ) (hw : HasDerivAt w w' θ) :
    HasDerivAt (fun s ↦ fderiv ℝ v (φ s) (w s))
      (fderiv ℝ (fderiv ℝ v) (φ θ) φ' (w θ) + fderiv ℝ v (φ θ) w') θ := by
  have hdv_diff : DifferentiableAt ℝ (fderiv ℝ v) (φ θ) :=
    (hv.fderiv_right (m := 1) (by decide)).differentiable (by decide) (φ θ)
  have hfd : HasDerivAt (fun s ↦ fderiv ℝ v (φ s)) (fderiv ℝ (fderiv ℝ v) (φ θ) φ') θ :=
    hdv_diff.hasFDerivAt.comp_hasDerivAt θ hφ
  exact hfd.clm_apply hw

private lemma hasDerivAt_fderiv_collar_tangent {X Y : ℝ → ℝ} (hX : ContDiff ℝ 2 X)
    (hY : ContDiff ℝ 2 Y) (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 2 v) (ρ θ : ℝ) :
    HasDerivAt
      (fun s ↦ fderiv ℝ v (boundaryCollarMap2D X Y (ρ, s)) (deriv X s, deriv Y s))
      (collarJacobian X Y ρ θ *
          fderiv ℝ (fderiv ℝ v) (boundaryCollarMap2D X Y (ρ, θ))
            (deriv X θ, deriv Y θ) (deriv X θ, deriv Y θ) +
        collarCurvature X Y θ *
          fderiv ℝ v (boundaryCollarMap2D X Y (ρ, θ)) (-deriv Y θ, deriv X θ)) θ := by
  have h1 := hasDerivAt_fderiv_comp_apply hv (hasDerivAt_collar_snd hX hY hunit ρ θ)
    (hasDerivAt_tangentVec hX hY hunit θ)
  refine h1.congr_deriv ?_
  have hA :
      (fderiv ℝ (fderiv ℝ v) (boundaryCollarMap2D X Y (ρ, θ))
          (collarJacobian X Y ρ θ • (deriv X θ, deriv Y θ))) (deriv X θ, deriv Y θ) =
        collarJacobian X Y ρ θ *
          fderiv ℝ (fderiv ℝ v) (boundaryCollarMap2D X Y (ρ, θ))
            (deriv X θ, deriv Y θ) (deriv X θ, deriv Y θ) := by
    rw [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
  have hB :
      fderiv ℝ v (boundaryCollarMap2D X Y (ρ, θ))
          (collarCurvature X Y θ • (-deriv Y θ, deriv X θ)) =
        collarCurvature X Y θ *
          fderiv ℝ v (boundaryCollarMap2D X Y (ρ, θ)) (-deriv Y θ, deriv X θ) := by
    rw [map_smul, smul_eq_mul]
  exact congrArg₂ (· + ·) hA hB

private lemma collar_planarIteratedPartial_0_2 {X Y : ℝ → ℝ} (hX : ContDiff ℝ 3 X)
    (hY : ContDiff ℝ 3 Y) (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 2 v) (ρ θ : ℝ) :
    planarIteratedPartial 0 2 (v ∘ boundaryCollarMap2D X Y) ρ θ =
      (-ρ * deriv (collarCurvature X Y) θ) *
          fderiv ℝ v (boundaryCollarMap2D X Y (ρ, θ)) (deriv X θ, deriv Y θ) +
        collarJacobian X Y ρ θ *
          (collarJacobian X Y ρ θ *
              fderiv ℝ (fderiv ℝ v) (boundaryCollarMap2D X Y (ρ, θ))
                (deriv X θ, deriv Y θ) (deriv X θ, deriv Y θ) +
            collarCurvature X Y θ *
              fderiv ℝ v (boundaryCollarMap2D X Y (ρ, θ)) (-deriv Y θ, deriv X θ)) := by
  have hX2 : ContDiff ℝ 2 X := hX.of_le (by decide)
  have hY2 : ContDiff ℝ 2 Y := hY.of_le (by decide)
  have hκ_cd : ContDiff ℝ 1 (collarCurvature X Y) := contDiff_collarCurvature hX hY
  simp only [planarIteratedPartial_def, iteratedDeriv_zero, iteratedDeriv_succ']
  have hstep : (deriv fun r ↦ (v ∘ boundaryCollarMap2D X Y) (ρ, r)) =
      fun s ↦ collarJacobian X Y ρ s *
        fderiv ℝ v (boundaryCollarMap2D X Y (ρ, s)) (deriv X s, deriv Y s) := funext fun s ↦ by
    have hfd := (hv.differentiable (by decide) (boundaryCollarMap2D X Y (ρ, s))).hasFDerivAt
    exact (hfd.comp_hasDerivAt s (hasDerivAt_collar_snd hX2 hY2 hunit ρ s)).deriv.trans
      (by rw [map_smul, smul_eq_mul])
  rw [hstep]
  have hJ_der : HasDerivAt (fun s ↦ collarJacobian X Y ρ s)
      (-ρ * deriv (collarCurvature X Y) θ) θ := by
    have heq : (fun s ↦ collarJacobian X Y ρ s) = fun s ↦ 1 - ρ * collarCurvature X Y s :=
      funext fun s ↦ collarJacobian_def X Y ρ s
    rw [heq]
    have hκ_der : HasDerivAt (collarCurvature X Y) (deriv (collarCurvature X Y) θ) θ :=
      (hκ_cd.differentiable (by decide) θ).hasDerivAt
    exact ((hasDerivAt_const θ (1 : ℝ)).fun_sub (hκ_der.const_mul ρ)).congr_deriv (by ring)
  exact (hJ_der.fun_mul (hasDerivAt_fderiv_collar_tangent hX2 hY2 hunit hv ρ θ)).deriv.trans
    (by ring)

/-- Exact planar Laplacian in inward normal--arclength collar coordinates:
$\Delta v(\psi(\rho, \theta)) = \partial_\rho^2 \tilde{v} - \kappa J^{-1} \partial_\rho \tilde{v} +
J^{-2} \partial_\theta^2 \tilde{v} + \rho \kappa' J^{-3} \partial_\theta \tilde{v}$. -/
theorem collar_laplacian_eq {X Y : ℝ → ℝ} (hX : ContDiff ℝ 3 X)
    (hY : ContDiff ℝ 3 Y) (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 2 v) {ρ θ : ℝ}
    (hJ : collarJacobian X Y ρ θ ≠ 0) :
    let ψ := boundaryCollarMap2D X Y
    planarLaplacian v (ψ (ρ, θ)) =
      planarIteratedPartial 2 0 (v ∘ ψ) ρ θ -
        collarCurvature X Y θ * (collarJacobian X Y ρ θ)⁻¹ * planarPartialX (v ∘ ψ) ρ θ +
        (collarJacobian X Y ρ θ)⁻¹ ^ 2 * planarIteratedPartial 0 2 (v ∘ ψ) ρ θ +
        ρ * deriv (collarCurvature X Y) θ * (collarJacobian X Y ρ θ)⁻¹ ^ 3 *
          planarPartialY (v ∘ ψ) ρ θ := by
  intro ψ
  have hX2 : ContDiff ℝ 2 X := hX.of_le (by decide)
  have hY2 : ContDiff ℝ 2 Y := hY.of_le (by decide)
  have hlap_frame := planarLaplacian_eq_sndFDeriv_frame hv (deriv X θ) (deriv Y θ) (hunit θ)
    (ψ (ρ, θ))
  have hvrr := collar_planarIteratedPartial_2_0 X Y hv ρ θ
  have hvtt := collar_planarIteratedPartial_0_2 hX hY hunit hv ρ θ
  have hvr_eq : planarPartialX (v ∘ ψ) ρ θ =
      fderiv ℝ v (ψ (ρ, θ)) (-deriv Y θ, deriv X θ) := by
    rw [planarPartialX_def]
    exact ((hv.differentiable (by decide) (ψ (ρ, θ))).hasFDerivAt.comp_hasDerivAt ρ
      (hasDerivAt_collar_fst X Y θ ρ)).deriv
  have hvt_eq : planarPartialY (v ∘ ψ) ρ θ =
      collarJacobian X Y ρ θ * fderiv ℝ v (ψ (ρ, θ)) (deriv X θ, deriv Y θ) := by
    rw [planarPartialY_def]
    exact ((hv.differentiable (by decide) (ψ (ρ, θ))).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_collar_snd hX2 hY2 hunit ρ θ)).deriv.trans (by rw [map_smul, smul_eq_mul])
  rw [hlap_frame, ← hvrr, hvr_eq]
  have hH_tt :
      fderiv ℝ (fderiv ℝ v) (ψ (ρ, θ)) (deriv X θ, deriv Y θ) (deriv X θ, deriv Y θ) =
        (collarJacobian X Y ρ θ)⁻¹ ^ 2 * planarIteratedPartial 0 2 (v ∘ ψ) ρ θ -
          collarCurvature X Y θ * (collarJacobian X Y ρ θ)⁻¹ *
            fderiv ℝ v (ψ (ρ, θ)) (-deriv Y θ, deriv X θ) +
          ρ * deriv (collarCurvature X Y) θ * (collarJacobian X Y ρ θ)⁻¹ ^ 3 *
            planarPartialY (v ∘ ψ) ρ θ := by
    rw [hvtt, hvt_eq]
    field_simp [hJ]
    ring
  rw [hH_tt]
  ring

private lemma finPartition_sum_bound {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (k : ℕ) {r : ℕ} (hr : r ≤ k) (y : ℝ × ℝ) :
    ∑ c : OrderedFinpartition r, ‖iteratedFDeriv ℝ c.length g y‖ ≤
      ((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ) * (2 : ℝ) ^ k *
        ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
          |planarIteratedPartial α₁ α₂ g y.1 y.2| := by
  have hpart : ∀ c : OrderedFinpartition r,
      ‖iteratedFDeriv ℝ c.length g y‖ ≤ (2 : ℝ) ^ k *
        ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
          |planarIteratedPartial α₁ α₂ g y.1 y.2| := fun c ↦ by
    have hc_le : c.length ≤ k := c.length_le.trans hr
    have hnorm := norm_iteratedFDeriv_le_sum_planarIteratedPartial hg c.length y
    have h2 : (2 : ℝ) ^ c.length ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hc_le
    have hs : ∑ j ∈ Finset.range (c.length + 1),
          |planarIteratedPartial j (c.length - j) g y.1 y.2| ≤
        ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
          |planarIteratedPartial α₁ α₂ g y.1 y.2| := by
      refine (Finset.sum_le_sum fun α₁ hα₁ ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hc_le))
          (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      exact Finset.single_le_sum
        (f := fun α₂ ↦ |planarIteratedPartial α₁ α₂ g y.1 y.2|)
        (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hα₁
          omega))
    exact hnorm.trans (mul_le_mul h2 hs (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
  refine (Finset.sum_le_sum fun c _ ↦ hpart c).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Uniform higher-order forward chain-rule bound on any compact strip $[a, b] \times \mathbb{R}$:
derivatives of $v \circ \psi$ up to order $k$ are bounded by derivatives of $v$ up to order $k$. -/
theorem exists_collar_chain_forward_bound {L : ℝ} (hL : 0 < L) {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hX_per : Function.Periodic X L) (hY_per : Function.Periodic Y L)
    (a b : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → ∀ m q : ℕ, m + q ≤ k →
      ∀ ρ ∈ Icc a b, ∀ θ : ℝ,
        |planarIteratedPartial m q (v ∘ boundaryCollarMap2D X Y) ρ θ| ≤
          C * ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
            |planarIteratedPartial α₁ α₂ v
              (boundaryCollarMap2D X Y (ρ, θ)).1 (boundaryCollarMap2D X Y (ρ, θ)).2| := by
  let ψ := boundaryCollarMap2D X Y
  have hψ_cd := contDiff_boundaryCollarMap2D hX hY
  let K_box : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 L
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  have hbd : ∀ j : Fin (k + 1), ∃ B : ℝ, ∀ p ∈ K_box, ‖iteratedFDeriv ℝ j ψ p‖ ≤ B := fun j ↦
    hK_cpt.exists_bound_of_continuousOn
      ((hψ_cd.continuous_iteratedFDeriv (by simp : (j : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuousOn)
  choose B₀ hB₀ using hbd
  let B : ℝ := max 1 (∑ j : Fin (k + 1), max (B₀ j) 0)
  have hB_ge : 1 ≤ B := le_max_left _ _
  have hB_nn : 0 ≤ B := zero_le_one.trans hB_ge
  have hψ_bd : ∀ j : ℕ, j ≤ k → ∀ p ∈ K_box, ‖iteratedFDeriv ℝ j ψ p‖ ≤ B := fun j hj p hp ↦ by
    let jf : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (hB₀ jf p hp).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ jf)).trans
        (le_max_right _ _)))
  let maxCard : ℝ := ∑ r ∈ Finset.range (k + 1),
    ((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ)
  have hmaxCard_nn : 0 ≤ maxCard := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let C : ℝ := B ^ k * maxCard * (2 : ℝ) ^ k + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ B ^ k * maxCard * (2 : ℝ) ^ k :=
      mul_nonneg (mul_nonneg (pow_nonneg hB_nn k) hmaxCard_nn) (pow_nonneg zero_le_two k)
    dsimp [C]
    linarith
  refine ⟨C, hC_pos, fun v hv m q hmq ρ hρ θ ↦ ?_⟩
  obtain ⟨n_per, hn_per⟩ := collar_mod_period hL θ
  let θ' := θ - (n_per : ℝ) * L
  have hψ_per : boundaryCollarMap2D X Y (ρ, θ') = boundaryCollarMap2D X Y (ρ, θ) := by
    have hm := boundaryCollarMap2D_add_int_mul (hX := hX_per) (hY := hY_per) ρ θ (-n_per)
    simpa [θ', sub_eq_add_neg, neg_mul] using hm
  have hvψ_per : planarIteratedPartial m q (v ∘ ψ) ρ θ' =
      planarIteratedPartial m q (v ∘ ψ) ρ θ := by
    have hp : ∀ r s : ℝ, (v ∘ ψ) (r, s + L) = (v ∘ ψ) (r, s) := fun r s ↦ by
      simp [ψ, boundaryCollarMap2D_periodic_snd hX_per hY_per r s]
    have hfun : Function.Periodic (fun s ↦ planarIteratedPartial m q (v ∘ ψ) ρ s) L := fun s ↦
      planarIteratedPartial_periodic_snd hp m q ρ s
    have hi := hfun.int_mul (-n_per) θ
    simpa [θ', sub_eq_add_neg, neg_mul] using hi
  rw [← hvψ_per, ← hψ_per]
  let p : ℝ × ℝ := (ρ, θ')
  have hp_box : p ∈ K_box := ⟨hρ, Ico_subset_Icc_self hn_per⟩
  let r : ℕ := m + q
  have hcomp := norm_iteratedFDeriv_comp_le_sum_bound
    ((hv.contDiffAt (x := ψ p)).of_le (nat_le_top_enat r))
    ((hψ_cd.contDiffAt (x := p)).of_le (nat_le_top_enat r)) hB_ge
    (fun j _ hj ↦ hψ_bd j (hj.trans hmq) p hp_box)
  have h1 : |planarIteratedPartial m q (v ∘ ψ) ρ θ'| ≤ ‖iteratedFDeriv ℝ r (v ∘ ψ) p‖ :=
    abs_planarIteratedPartial_le_norm_iteratedFDeriv (hv.comp hψ_cd) m q ρ θ'
  have hsum := finPartition_sum_bound hv k hmq (ψ p)
  have hBr : B ^ r ≤ B ^ k := pow_le_pow_right₀ hB_ge hmq
  have hcard : ((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ) ≤ maxCard :=
    Finset.single_le_sum
      (f := fun r ↦ ((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmq))
  have hsum_nn : 0 ≤ ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
      |planarIteratedPartial α₁ α₂ v (ψ p).1 (ψ p).2| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc |planarIteratedPartial m q (v ∘ ψ) ρ θ'|
      ≤ ‖iteratedFDeriv ℝ r (v ∘ ψ) p‖ := h1
    _ ≤ B ^ r * ∑ c : OrderedFinpartition r, ‖iteratedFDeriv ℝ c.length v (ψ p)‖ := hcomp
    _ ≤ B ^ r * (((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ) * (2 : ℝ) ^ k *
          ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
            |planarIteratedPartial α₁ α₂ v (ψ p).1 (ψ p).2|) :=
          mul_le_mul_of_nonneg_left hsum (pow_nonneg hB_nn r)
    _ = B ^ r * ((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ) * (2 : ℝ) ^ k *
          ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
            |planarIteratedPartial α₁ α₂ v (ψ p).1 (ψ p).2| := by ring
    _ ≤ C * ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
          |planarIteratedPartial α₁ α₂ v (ψ p).1 (ψ p).2| := by
        refine mul_le_mul_of_nonneg_right ?_ hsum_nn
        have hm1 : B ^ r * ((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ) ≤
            B ^ k * maxCard :=
          mul_le_mul hBr hcard (Nat.cast_nonneg _) (pow_nonneg hB_nn k)
        have hm2 : B ^ r * ((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ) *
            (2 : ℝ) ^ k ≤ B ^ k * maxCard * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hm1 (pow_nonneg zero_le_two k)
        exact hm2.trans (by dsimp [C]; linarith)

/-- Uniform higher-order inverse chain-rule bound on any compact strip $[a, b] \times \mathbb{R}$
where the collar Jacobian does not vanish: planar derivatives of $v$ up to order $k$ at
$\psi(\rho, \theta)$ are bounded by collar derivatives of $v \circ \psi$ up to order $k$. -/
theorem exists_collar_chain_inverse_bound {L : ℝ} (hL : 0 < L) {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hX_per : Function.Periodic X L) (hY_per : Function.Periodic Y L)
    (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1)
    {a b : ℝ} (hJ : ∀ ρ ∈ Icc a b, ∀ θ : ℝ, collarJacobian X Y ρ θ ≠ 0) (k : ℕ) :
    ∃ C > 0, ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → ∀ α₁ α₂ : ℕ, α₁ + α₂ ≤ k →
      ∀ ρ ∈ Icc a b, ∀ θ : ℝ,
        |planarIteratedPartial α₁ α₂ v
            (boundaryCollarMap2D X Y (ρ, θ)).1 (boundaryCollarMap2D X Y (ρ, θ)).2| ≤
          C * ∑ m ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (k + 1 - m),
            |planarIteratedPartial m q (v ∘ boundaryCollarMap2D X Y) ρ θ| := by
  classical
  let ψ := boundaryCollarMap2D X Y
  have hX2 : ContDiff ℝ 2 X := hX.of_le (by simp)
  have hY2 : ContDiff ℝ 2 Y := hY.of_le (by simp)
  have hψ_cd := contDiff_boundaryCollarMap2D hX hY
  have hJ_cont : Continuous (fun p : ℝ × ℝ ↦ collarJacobian X Y p.1 p.2) :=
    continuous_collarJacobian hX2 hY2
  let J_ne_zero : Set (ℝ × ℝ) := {p : ℝ × ℝ | collarJacobian X Y p.1 p.2 ≠ 0}
  have hJ_ne_open : IsOpen J_ne_zero := isOpen_ne.preimage hJ_cont
  let K_box : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 L
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  let chart : K_box → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) := fun q ↦
    have hJq : collarJacobian X Y q.1.1 q.1.2 ≠ 0 := hJ q.1.1 q.2.1 q.1.2
    have hfd := hasFDerivAt_boundaryCollarMap2D_equiv X Y hX2 hY2 q.1.1 q.1.2 hJq (hunit q.1.2)
    (hψ_cd.contDiffAt (x := q.1)).toOpenPartialHomeomorph ψ hfd (by simp)
  have hq_src : ∀ q : K_box, q.1 ∈ (chart q).source := fun q ↦ by
    dsimp [chart]
    exact (hψ_cd.contDiffAt (x := q.1)).mem_toOpenPartialHomeomorph_source _ (by simp)
  have hq_tgt : ∀ q : K_box, ψ q.1 ∈ (chart q).target := fun q ↦ by
    dsimp [chart]
    exact (hψ_cd.contDiffAt (x := q.1)).image_mem_toOpenPartialHomeomorph_target _ (by simp)
  let W : K_box → Set (ℝ × ℝ) := fun q ↦ (chart q).target ∩ (chart q).symm ⁻¹' J_ne_zero
  have hW_open : ∀ q : K_box, IsOpen (W q) := fun q ↦
    (chart q).continuousOn_symm.isOpen_inter_preimage (chart q).open_target hJ_ne_open
  have hψq_W : ∀ q : K_box, ψ q.1 ∈ W q := fun q ↦ by
    refine ⟨hq_tgt q, ?_⟩
    change (chart q).symm ((chart q) q.1) ∈ J_ne_zero
    rw [(chart q).left_inv (hq_src q)]
    exact hJ q.1.1 q.2.1 q.1.2
  have hsymm_cd_W : ∀ (q : K_box) (y : ℝ × ℝ), y ∈ W q →
      ContDiffAt ℝ (⊤ : ℕ∞) (chart q).symm y := fun q y hy ↦ by
    let p_pre := (chart q).symm y
    have hJp : collarJacobian X Y p_pre.1 p_pre.2 ≠ 0 := hy.2
    have hfd := hasFDerivAt_boundaryCollarMap2D_equiv X Y hX2 hY2 p_pre.1 p_pre.2 hJp
      (hunit p_pre.2)
    have hcoe : ((chart q) : ℝ × ℝ → ℝ × ℝ) = ψ := rfl
    exact (chart q).contDiffAt_symm hy.1 (by simpa only [hcoe] using hfd)
      (by simpa only [hcoe] using hψ_cd.contDiffAt (x := p_pre))
  have hex_r : ∀ q : K_box, ∃ r > 0, closedBall (ψ q.1) r ⊆ W q := fun q ↦ by
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (hW_open q) (ψ q.1) (hψq_W q)
    exact ⟨r₀ / 2, half_pos hr₀, (closedBall_subset_ball (half_lt_self hr₀)).trans hball⟩
  choose r_q hr_q_pos hr_q_sub using hex_r
  have hex_U : ∀ q : K_box, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ q.1 ∈ U ∧
      U ⊆ (chart q).source ∧ ψ '' U ⊆ ball (ψ q.1) (r_q q) := fun q ↦ by
    let U := (chart q).source ∩ ψ ⁻¹' ball (ψ q.1) (r_q q)
    refine ⟨U, (chart q).open_source.inter (isOpen_ball.preimage hψ_cd.continuous),
      ⟨hq_src q, mem_ball_self (hr_q_pos q)⟩, inter_subset_left, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  choose U_q hU_open hq_U hU_src hU_img using hex_U
  obtain ⟨t_cov, ht_cov⟩ := hK_cpt.elim_finite_subcover U_q hU_open fun p hp ↦
    mem_iUnion.mpr ⟨⟨p, hp⟩, hq_U ⟨p, hp⟩⟩
  have hbd_q : ∀ (q : K_box) (j : Fin (k + 1)),
      ∃ B : ℝ, ∀ y ∈ closedBall (ψ q.1) (r_q q),
        ‖iteratedFDeriv ℝ j (chart q).symm y‖ ≤ B := fun q j ↦ by
    have hcd_W : ContDiffOn ℝ (⊤ : ℕ∞) (chart q).symm (W q) :=
      (hW_open q).contDiffOn_iff.mpr fun y hy ↦ hsymm_cd_W q y hy
    have hcont : ContinuousOn (iteratedFDeriv ℝ (j : ℕ) (chart q).symm)
        (closedBall (ψ q.1) (r_q q)) := by
      have hc1 := (hcd_W.continuousOn_iteratedFDerivWithin (m := j)
        (by simp : ((j : ℕ) : ℕ∞ω) ≤ (⊤ : ℕ∞)) (hW_open q).uniqueDiffOn).mono (hr_q_sub q)
      refine hc1.congr fun y hy ↦ ?_
      exact (iteratedFDerivWithin_of_isOpen (j : ℕ) (hW_open q) (hr_q_sub q hy)).symm
    exact (isCompact_closedBall (ψ q.1) (r_q q)).exists_bound_of_continuousOn hcont
  choose B_q hB_q using hbd_q
  let B : ℝ := max 1 (∑ q ∈ t_cov, ∑ j : Fin (k + 1), max (B_q q j) 0)
  have hB_ge : 1 ≤ B := le_max_left _ _
  have hB_nn : 0 ≤ B := zero_le_one.trans hB_ge
  let maxCard : ℝ := ∑ r ∈ Finset.range (k + 1),
    ((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ)
  have hmaxCard_nn : 0 ≤ maxCard := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let C : ℝ := B ^ k * maxCard * (2 : ℝ) ^ k + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ B ^ k * maxCard * (2 : ℝ) ^ k :=
      mul_nonneg (mul_nonneg (pow_nonneg hB_nn k) hmaxCard_nn) (pow_nonneg zero_le_two k)
    dsimp [C]
    linarith
  refine ⟨C, hC_pos, fun v hv α₁ α₂ hα ρ hρ θ ↦ ?_⟩
  obtain ⟨n_per, hn_per⟩ := collar_mod_period hL θ
  let θ' := θ - (n_per : ℝ) * L
  have hψ_per : boundaryCollarMap2D X Y (ρ, θ') = boundaryCollarMap2D X Y (ρ, θ) := by
    have hm := boundaryCollarMap2D_add_int_mul (hX := hX_per) (hY := hY_per) ρ θ (-n_per)
    simpa [θ', sub_eq_add_neg, neg_mul] using hm
  have hvψ_per : ∀ m s_idx : ℕ,
      planarIteratedPartial m s_idx (v ∘ boundaryCollarMap2D X Y) ρ θ' =
        planarIteratedPartial m s_idx (v ∘ boundaryCollarMap2D X Y) ρ θ := fun m s_idx ↦ by
    have hp : ∀ r s : ℝ, (v ∘ ψ) (r, s + L) = (v ∘ ψ) (r, s) := fun r s ↦ by
      simp [ψ, boundaryCollarMap2D_periodic_snd hX_per hY_per r s]
    have hfun : Function.Periodic (fun s ↦ planarIteratedPartial m s_idx (v ∘ ψ) ρ s) L :=
      fun s ↦ planarIteratedPartial_periodic_snd hp m s_idx ρ s
    have hi := hfun.int_mul (-n_per) θ
    simpa [ψ, θ', sub_eq_add_neg, neg_mul] using hi
  rw [← hψ_per]
  simp_rw [← hvψ_per]
  let p : ℝ × ℝ := (ρ, θ')
  have hp_box : p ∈ K_box := ⟨hρ, Ico_subset_Icc_self hn_per⟩
  rcases mem_iUnion₂.mp (ht_cov hp_box) with ⟨q, hq_t, hp_Uq⟩
  have hp_src : p ∈ (chart q).source := hU_src q hp_Uq
  have hψp_ball : ψ p ∈ ball (ψ q.1) (r_q q) := hU_img q ⟨p, hp_Uq, rfl⟩
  have hψp_cb : ψ p ∈ closedBall (ψ q.1) (r_q q) := ball_subset_closedBall hψp_ball
  have hψp_W : ψ p ∈ W q := hr_q_sub q hψp_cb
  have hsymm_p : (chart q).symm (ψ p) = p := (chart q).left_inv hp_src
  have hev_v : ((v ∘ ψ) ∘ (chart q).symm) =ᶠ[𝓝 (ψ p)] v := by
    refine Filter.eventually_of_mem ((hW_open q).mem_nhds hψp_W) fun y hy ↦ ?_
    change v (ψ ((chart q).symm y)) = v y
    have hy_map : ((chart q) : ℝ × ℝ → ℝ × ℝ) ((chart q).symm y) = y := (chart q).right_inv hy.1
    rw [show ψ ((chart q).symm y) = ((chart q) : ℝ × ℝ → ℝ × ℝ) ((chart q).symm y) from rfl,
      hy_map]
  let r : ℕ := α₁ + α₂
  have hsymm_bd : ∀ j : ℕ, 1 ≤ j → j ≤ r → ‖iteratedFDeriv ℝ j (chart q).symm (ψ p)‖ ≤ B :=
    fun j _ hj ↦ by
      let jf : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le (hj.trans hα)⟩
      have h1 := hB_q q jf (ψ p) hψp_cb
      have h2 : max (B_q q jf) 0 ≤ ∑ l : Fin (k + 1), max (B_q q l) 0 :=
        Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ jf)
      have h3 : ∑ l : Fin (k + 1), max (B_q q l) 0 ≤
          ∑ q' ∈ t_cov, ∑ l : Fin (k + 1), max (B_q q' l) 0 :=
        Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) hq_t
      exact h1.trans ((le_max_left _ _).trans (h2.trans (h3.trans (le_max_right _ _))))
  have hcomp := norm_iteratedFDeriv_comp_le_sum_bound
    ((hv.comp hψ_cd).contDiffAt (x := (chart q).symm (ψ p)) |>.of_le (nat_le_top_enat r))
    ((hsymm_cd_W q (ψ p) hψp_W).of_le (nat_le_top_enat r)) hB_ge hsymm_bd
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev_v r).eq_of_nhds, hsymm_p] at hcomp
  have h1 : |planarIteratedPartial α₁ α₂ v (ψ p).1 (ψ p).2| ≤ ‖iteratedFDeriv ℝ r v (ψ p)‖ :=
    abs_planarIteratedPartial_le_norm_iteratedFDeriv hv α₁ α₂ (ψ p).1 (ψ p).2
  have hsum := finPartition_sum_bound (hv.comp hψ_cd) k hα p
  have hBr : B ^ r ≤ B ^ k := pow_le_pow_right₀ hB_ge hα
  have hcard : ((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ) ≤ maxCard :=
    Finset.single_le_sum
      (f := fun r ↦ ((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hα))
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (k + 1), ∑ s_idx ∈ Finset.range (k + 1 - m),
      |planarIteratedPartial m s_idx (v ∘ ψ) ρ θ'| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc |planarIteratedPartial α₁ α₂ v (ψ p).1 (ψ p).2|
      ≤ ‖iteratedFDeriv ℝ r v (ψ p)‖ := h1
    _ ≤ B ^ r * ∑ c : OrderedFinpartition r, ‖iteratedFDeriv ℝ c.length (v ∘ ψ) p‖ := hcomp
    _ ≤ B ^ r * (((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ) * (2 : ℝ) ^ k *
          ∑ m ∈ Finset.range (k + 1), ∑ s_idx ∈ Finset.range (k + 1 - m),
            |planarIteratedPartial m s_idx (v ∘ ψ) ρ θ'|) :=
          mul_le_mul_of_nonneg_left hsum (pow_nonneg hB_nn r)
    _ = B ^ r * ((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ) * (2 : ℝ) ^ k *
          ∑ m ∈ Finset.range (k + 1), ∑ s_idx ∈ Finset.range (k + 1 - m),
            |planarIteratedPartial m s_idx (v ∘ ψ) ρ θ'| := by ring
    _ ≤ C * ∑ m ∈ Finset.range (k + 1), ∑ s_idx ∈ Finset.range (k + 1 - m),
          |planarIteratedPartial m s_idx (v ∘ ψ) ρ θ'| := by
        refine mul_le_mul_of_nonneg_right ?_ hsum_nn
        have hm1 : B ^ r * ((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ) ≤
            B ^ k * maxCard :=
          mul_le_mul hBr hcard (Nat.cast_nonneg _) (pow_nonneg hB_nn k)
        have hm2 : B ^ r * ((Finset.univ : Finset (OrderedFinpartition r)).card : ℝ) *
            (2 : ℝ) ^ k ≤ B ^ k * maxCard * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hm1 (pow_nonneg zero_le_two k)
        exact hm2.trans (by dsimp [C]; linarith)

end CurvilinearCalculus

/-! ### 2. Collar Change of Variables and Interior-Collar Cover -/

section CollarIntegrationAndCover

/-- Exact Jacobian change-of-variables formula on any measurable collar rectangle
$A \times B$ on which $\psi$ is injective and $J(\rho, \theta) \ge 0$:
$\int_{\psi(A \times B)} g(x)\,dx =
\int_{A \times B} J(\rho, \theta) g(\psi(\rho, \theta))\,d(\rho,\theta)$. -/
theorem setIntegral_collar_image_eq {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y)
    (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1)
    {A B : Set ℝ} (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hinj : InjOn (boundaryCollarMap2D X Y) (A ×ˢ B))
    (hJ_nn : ∀ p ∈ A ×ˢ B, 0 ≤ collarJacobian X Y p.1 p.2) (g : ℝ × ℝ → ℝ) :
    ∫ x in boundaryCollarMap2D X Y '' (A ×ˢ B), g x =
      ∫ p in A ×ˢ B, collarJacobian X Y p.1 p.2 * g (boundaryCollarMap2D X Y p) := by
  let ψ := boundaryCollarMap2D X Y
  have hs_meas : MeasurableSet (A ×ˢ B) := hA_meas.prod hB_meas
  have hf' : ∀ p ∈ A ×ˢ B, HasFDerivWithinAt ψ (fderiv ℝ ψ p) (A ×ˢ B) p := fun p _ ↦
    (differentiable_boundaryCollarMap2D X Y hX hY p).hasFDerivAt.hasFDerivWithinAt
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs_meas hf' hinj g]
  refine setIntegral_congr_fun hs_meas fun p hp ↦ ?_
  have hdet : (fderiv ℝ ψ p).det = -collarJacobian X Y p.1 p.2 :=
    det_fderiv_boundaryCollarMap2D X Y hX hY hunit p.1 p.2
  rw [hdet, abs_neg, abs_of_nonneg (hJ_nn p hp), smul_eq_mul]

/-- Upper collar integral bound for nonnegative functions: whenever
$0 \le J(\rho, \theta) \le C$ on $A \times B$,
$\int_{\psi(A \times B)} g \le C \int_{A \times B} g \circ \psi$. -/
theorem setIntegral_collar_image_le {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y)
    (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1)
    {A B : Set ℝ} (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hinj : InjOn (boundaryCollarMap2D X Y) (A ×ˢ B))
    {C : ℝ} (hJ_nn : ∀ p ∈ A ×ˢ B, 0 ≤ collarJacobian X Y p.1 p.2)
    (hJ_le : ∀ p ∈ A ×ˢ B, collarJacobian X Y p.1 p.2 ≤ C)
    {g : ℝ × ℝ → ℝ}
    (hg_nn : ∀ p ∈ A ×ˢ B, 0 ≤ g (boundaryCollarMap2D X Y p))
    (hg_int : IntegrableOn (fun p ↦ g (boundaryCollarMap2D X Y p)) (A ×ˢ B)) :
    ∫ x in boundaryCollarMap2D X Y '' (A ×ˢ B), g x ≤
      C * ∫ p in A ×ˢ B, g (boundaryCollarMap2D X Y p) := by
  let ψ := boundaryCollarMap2D X Y
  have hs_meas : MeasurableSet (A ×ˢ B) := hA_meas.prod hB_meas
  have hJ_cont : Continuous (fun p : ℝ × ℝ ↦ collarJacobian X Y p.1 p.2) :=
    continuous_collarJacobian hX hY
  have hJ_int : IntegrableOn (fun p : ℝ × ℝ ↦ collarJacobian X Y p.1 p.2 * g (ψ p)) (A ×ˢ B) := by
    refine (hg_int.const_mul C).mono'
      ((hJ_cont.aestronglyMeasurable.restrict).mul hg_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hs_meas] with p hp
    dsimp only [ψ]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ_nn p hp), abs_of_nonneg (hg_nn p hp)]
    exact mul_le_mul_of_nonneg_right (hJ_le p hp) (hg_nn p hp)
  rw [setIntegral_collar_image_eq hX hY hunit hA_meas hB_meas hinj hJ_nn g, ← integral_const_mul]
  refine setIntegral_mono_on hJ_int (hg_int.const_mul C) hs_meas fun p hp ↦ ?_
  exact mul_le_mul_of_nonneg_right (hJ_le p hp) (hg_nn p hp)

/-- Lower collar integral bound for nonnegative functions: whenever
$0 \le c \le J(\rho, \theta) \le C$ on $A \times B$,
$c \int_{A \times B} g \circ \psi \le \int_{\psi(A \times B)} g$. -/
theorem setIntegral_collar_image_ge {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y)
    (hunit : ∀ θ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1)
    {A B : Set ℝ} (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hinj : InjOn (boundaryCollarMap2D X Y) (A ×ˢ B))
    {c C : ℝ} (hc : 0 ≤ c)
    (hJ_ge : ∀ p ∈ A ×ˢ B, c ≤ collarJacobian X Y p.1 p.2)
    (hJ_le : ∀ p ∈ A ×ˢ B, collarJacobian X Y p.1 p.2 ≤ C)
    {g : ℝ × ℝ → ℝ}
    (hg_nn : ∀ p ∈ A ×ˢ B, 0 ≤ g (boundaryCollarMap2D X Y p))
    (hg_int : IntegrableOn (fun p ↦ g (boundaryCollarMap2D X Y p)) (A ×ˢ B)) :
    c * ∫ p in A ×ˢ B, g (boundaryCollarMap2D X Y p) ≤
      ∫ x in boundaryCollarMap2D X Y '' (A ×ˢ B), g x := by
  let ψ := boundaryCollarMap2D X Y
  have hs_meas : MeasurableSet (A ×ˢ B) := hA_meas.prod hB_meas
  have hJ_nn : ∀ p ∈ A ×ˢ B, 0 ≤ collarJacobian X Y p.1 p.2 := fun p hp ↦
    hc.trans (hJ_ge p hp)
  have hJ_cont : Continuous (fun p : ℝ × ℝ ↦ collarJacobian X Y p.1 p.2) :=
    continuous_collarJacobian hX hY
  have hJ_int : IntegrableOn (fun p : ℝ × ℝ ↦ collarJacobian X Y p.1 p.2 * g (ψ p)) (A ×ˢ B) := by
    refine (hg_int.const_mul C).mono'
      ((hJ_cont.aestronglyMeasurable.restrict).mul hg_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hs_meas] with p hp
    dsimp only [ψ]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ_nn p hp), abs_of_nonneg (hg_nn p hp)]
    exact mul_le_mul_of_nonneg_right (hJ_le p hp) (hg_nn p hp)
  rw [setIntegral_collar_image_eq hX hY hunit hA_meas hB_meas hinj hJ_nn g, ← integral_const_mul]
  refine setIntegral_mono_on (hg_int.const_mul c) hJ_int hs_meas fun p hp ↦ ?_
  exact mul_le_mul_of_nonneg_right (hJ_ge p hp) (hg_nn p hp)

/-- **Interior ball + boundary collar cover of $\Omega$**: for every collar thickness
$a \in (0, \rho_0)$, $\Omega$ is covered by the inward collar strip
$\psi((0, a) \times [0, L))$ together with finitely many open Euclidean balls
$B(x_i, r_i)$ whose concentric double closed balls $\overline{B}(x_i, 2 r_i)$ lie strictly inside
$\Omega_E = \mathrm{planarEucSet}(\Omega)$. -/
theorem exists_interior_ball_cover_union_collar {Ω : Set (ℝ × ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < ρ₀) :
    ∃ (N : ℕ) (x₀ : Fin N → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ),
      (∀ i, 0 < r i) ∧
      (∀ i, closedBall (x₀ i) (2 * r i) ⊆ planarEucSet Ω) ∧
      Ω ⊆ boundaryCollarMap2D X Y '' (Ioo 0 a ×ˢ Ico 0 L) ∪
        ⋃ i : Fin N, eucTwoToProd '' ball (x₀ i) (r i) := by
  let ψ := boundaryCollarMap2D X Y
  have hcol' := isAnalyticCollarExtension2D_iff.mp hcol
  have hchart := isBoundaryCollarChart2D_iff.mp hcol'.1
  have hL : 0 < L := hchart.1
  have hX_cd := hchart.2.2.2.2.1
  have hY_cd := hchart.2.2.2.2.2.1
  have hX_per := hchart.2.2.2.2.2.2.2.1
  have hY_per := hchart.2.2.2.2.2.2.2.2.1
  have hunit := hchart.2.2.2.2.2.2.2.2.2.1
  have hfr_eq := hchart.2.2.2.2.2.2.2.2.2.2.2.1
  have hψ_cd := contDiff_boundaryCollarMap2D hX_cd hY_cd
  let U_a : Set (ℝ × ℝ) := ψ '' (Ioo (-a) a ×ˢ (univ : Set ℝ))
  have hUa_open : IsOpen U_a := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q, hq, rfl⟩
    have hq_cc : q.1 ∈ Icc (-ρ₀) ρ₀ := ⟨by linarith [hq.1.1, ha1], by linarith [hq.1.2, ha1]⟩
    have hJ : collarJacobian X Y q.1 q.2 ≠ 0 := by
      linarith [(hcol'.2.2.1 q.1 hq_cc q.2).1]
    have hfd := hasFDerivAt_boundaryCollarMap2D_equiv X Y (hX_cd.of_le (by simp))
      (hY_cd.of_le (by simp)) q.1 q.2 hJ (hunit q.2)
    let φh := (hψ_cd.contDiffAt (x := q)).toOpenPartialHomeomorph ψ hfd (by simp)
    have hq_src : q ∈ φh.source :=
      (hψ_cd.contDiffAt (x := q)).mem_toOpenPartialHomeomorph_source hfd (by simp)
    let V : Set (ℝ × ℝ) := φh.source ∩ (Ioo (-a) a ×ˢ (univ : Set ℝ))
    have hV_open : IsOpen V := φh.open_source.inter (isOpen_Ioo.prod isOpen_univ)
    have himg_open : IsOpen (φh '' V) :=
      φh.isOpen_image_iff_of_subset_source inter_subset_left |>.mpr hV_open
    have hψq_mem : ψ q ∈ φh '' V := ⟨q, ⟨hq_src, hq⟩, rfl⟩
    refine Filter.mem_of_superset (himg_open.mem_nhds hψq_mem) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.2, rfl⟩
  have hfr_sub : frontier Ω ⊆ U_a := by
    rw [← hfr_eq]
    rintro _ ⟨θ, _hθ, rfl⟩
    refine ⟨(0, θ), ⟨⟨by linarith, ha0⟩, mem_univ θ⟩, ?_⟩
    simp [ψ, boundaryCollarMap2D_def]
  let K_int : Set (ℝ × ℝ) := closure Ω \ U_a
  have hK_cpt : IsCompact K_int :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset (isClosed_closure.sdiff hUa_open) sdiff_subset
  have hK_sub_Ω : K_int ⊆ Ω := fun x hx ↦ by
    by_contra hx_not
    have hx_fr : x ∈ frontier Ω := by rw [hΩ_open.frontier_eq]; exact ⟨hx.1, hx_not⟩
    exact hx.2 (hfr_sub hx_fr)
  let ΩE : Set (EuclideanSpace ℝ (Fin 2)) := planarEucSet Ω
  have hΩE_open : IsOpen ΩE := hΩ_open.preimage eucTwoEquivProd.continuous
  let K_E : Set (EuclideanSpace ℝ (Fin 2)) := prodToEucTwo '' K_int
  have hKE_cpt : IsCompact K_E := hK_cpt.image eucTwoEquivProd.symm.continuous
  have hKE_sub : K_E ⊆ ΩE := by
    rintro _ ⟨p, hp, rfl⟩
    change eucTwoToProd (prodToEucTwo p) ∈ Ω
    simpa [eucTwoToProd_prodToEucTwo] using hK_sub_Ω hp
  have hex_rad : ∀ y : K_E, ∃ r > 0, closedBall y.1 (2 * r) ⊆ ΩE := fun y ↦ by
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩE_open y.1 (hKE_sub y.2)
    refine ⟨R / 4, by positivity, ?_⟩
    exact (closedBall_subset_ball (by linarith : 2 * (R / 4) < R)).trans hball
  choose rad hrad_pos hrad_sub using hex_rad
  obtain ⟨t_balls, ht_balls⟩ := hKE_cpt.elim_finite_subcover
    (fun y : K_E ↦ ball y.1 (rad y)) (fun _ ↦ isOpen_ball) fun z hz ↦
      mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hrad_pos ⟨z, hz⟩)⟩
  let N : ℕ := t_balls.card
  let e_fin : Fin N ≃ t_balls := t_balls.equivFin.symm
  refine ⟨N, fun i ↦ (e_fin i).1.1, fun i ↦ rad (e_fin i).1,
    fun i ↦ hrad_pos (e_fin i).1, fun i ↦ hrad_sub (e_fin i).1, fun x hx ↦ ?_⟩
  by_cases hx_Ua : x ∈ U_a
  · left
    rcases hx_Ua with ⟨⟨ρ, θ⟩, ⟨hρ_oo, _⟩, rfl⟩
    obtain ⟨k_per, hk_per⟩ := collar_mod_period hL θ
    let θ' := θ - (k_per : ℝ) * L
    have hψ_eq : ψ (ρ, θ') = ψ (ρ, θ) := by
      have hm := boundaryCollarMap2D_add_int_mul (hX := hX_per) (hY := hY_per) ρ θ (-k_per)
      simpa [ψ, θ', sub_eq_add_neg, neg_mul] using hm
    rcases lt_or_ge ρ 0 with hneg | hnn
    · exfalso
      have hx_out : ψ (ρ, θ') ∈ (closure Ω)ᶜ :=
        hcol'.2.2.2.2.2 ⟨(ρ, θ'), ⟨⟨by linarith [hρ_oo.1, ha1], hneg⟩, hk_per⟩, rfl⟩
      rw [hψ_eq] at hx_out
      exact hx_out (subset_closure hx)
    · rcases eq_or_lt_of_le hnn with rfl | hpos
      · exfalso
        have hx_fr : ψ (0, θ') ∈ frontier Ω := by
          rw [← hfr_eq]
          exact ⟨θ', hk_per, by simp [ψ, boundaryCollarMap2D_def]⟩
        rw [hψ_eq, hΩ_open.frontier_eq] at hx_fr
        exact hx_fr.2 hx
      · exact ⟨(ρ, θ'), ⟨⟨hpos, hρ_oo.2⟩, hk_per⟩, hψ_eq⟩
  · right
    have hx_K : x ∈ K_int := ⟨subset_closure hx, hx_Ua⟩
    have hx_KE : prodToEucTwo x ∈ K_E := ⟨x, hx_K, rfl⟩
    rcases mem_iUnion₂.mp (ht_balls hx_KE) with ⟨y, hy_t, hx_ball⟩
    let idx : Fin N := e_fin.symm ⟨y, hy_t⟩
    have he_idx : e_fin idx = ⟨y, hy_t⟩ := e_fin.apply_symm_apply ⟨y, hy_t⟩
    refine mem_iUnion.mpr ⟨idx, prodToEucTwo x, ?_, eucTwoToProd_prodToEucTwo x⟩
    simpa only [he_idx] using hx_ball

end CollarIntegrationAndCover

end PaperLib.SingularReactionDiffusion

end
