/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Infinite Fibers of Regular Submersions

Submersion infinite-fiber theorems in real Banach and finite-dimensional normed spaces, derived
from the complemented-kernel implicit function theorem
(`HasStrictFDerivAt.implicitFunctionDataOfComplemented` and
`HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented`). All results in this module are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `HasStrictFDerivAt.infinite_fiber_of_surjective`: if $f \colon E \to F$ between real Banach
  spaces is strictly differentiable at $x_0$ with surjective derivative $f'$ whose kernel is
  closed complemented and nontrivial, then the fiber $\{x \in E \mid f(x) = f(x_0)\}$ is infinite.
* `HasStrictFDerivAt.infinite_fiber_of_surjective_of_finrank_lt`: finite-dimensional specialization
  assuming $\dim_{\mathbb{R}} F < \dim_{\mathbb{R}} E$, $f$ strictly differentiable at $x_0$, and
  $f'$ surjective.
* `HasStrictFDerivAt.exists_infinite_fiber_submersion_witness`: concrete witness for
  $x \mapsto \|x\|^2$ on $\mathbb{R}^2$ at $e_0 = (1, 0)$.
* `HasStrictFDerivAt.finite_fiber_norm_sq_at_zero`: sharpness witness showing a finite fiber
  ($\{0\}$) at the critical point $0 \in \mathbb{R}^2$ where surjectivity of $Df(0)$ fails.
* `HasStrictFDerivAt.finite_fiber_id_real`: sharpness witness showing a finite fiber ($\{0\}$) for
  `id : ℝ → ℝ` where the dimension gap $\dim_{\mathbb{R}} F < \dim_{\mathbb{R}} E$ fails.

## References

* R. Abraham, J. E. Marsden, and T. Ratiu, *Manifolds, Tensor Analysis, and Applications*, 2nd ed.,
  Springer, New York, 1988, `doi:10.1007/978-1-4612-1029-0`.
* J. Dieudonné, *Foundations of Modern Analysis*, Academic Press, New York, 1969,
  `doi:10.1016/s0079-8169(08)x6009-x`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics **218**,
  Springer, New York, 2012, `doi:10.1007/978-1-4419-9982-5`.
* M. Berger, *Geometry I*, Universitext, Springer, Berlin, 1987,
  `doi:10.1007/978-3-540-93815-6`.

## Tags

submersion, implicit function theorem, infinite fiber, Banach space, Euclidean space
-/

public section

namespace HasStrictFDerivAt

private lemma infinite_ball_of_nontrivial {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [Nontrivial K] {r : ℝ} (hr : 0 < r) : (Metric.ball (0 : K) r).Infinite := by
  obtain ⟨v, hv⟩ := exists_ne (0 : K)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let g : ℕ → K := fun n ↦ (r / (2 * ((n : ℝ) + 1) * ‖v‖)) • v
  refine Set.infinite_of_injective_forall_mem (f := g) ?_ ?_
  · intro m n hmn
    have hcoeff := smul_left_injective ℝ hv hmn
    have hden : ∀ k : ℕ, (0 : ℝ) < 2 * ((k : ℝ) + 1) * ‖v‖ := fun k ↦ by positivity
    have hmul : 2 * ((m : ℝ) + 1) * ‖v‖ = 2 * ((n : ℝ) + 1) * ‖v‖ := by
      rw [div_eq_div_iff (hden m).ne' (hden n).ne'] at hcoeff
      exact mul_left_cancel₀ hr.ne' hcoeff.symm
    have hnat : (m : ℝ) + 1 = (n : ℝ) + 1 :=
      mul_left_cancel₀ two_ne_zero (mul_right_cancel₀ hvn.ne' hmul)
    exact Nat.cast_injective (add_right_cancel hnat)
  · intro n
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      ← div_div, div_mul_cancel₀ _ hvn.ne']
    exact div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- If a map `f : E → F` between real Banach spaces is strictly differentiable at `x₀` with
surjective derivative `f'` whose kernel is closed complemented and nontrivial, then the fiber
`{x : E | f x = f x₀}` is infinite. -/
theorem infinite_fiber_of_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {f' : E →L[ℝ] F} {x₀ : E}
    (hf : HasStrictFDerivAt f f' x₀)
    (hrange : LinearMap.range (f' : E →ₗ[ℝ] F) = ⊤)
    (hker : (LinearMap.ker (f' : E →ₗ[ℝ] F)).ClosedComplemented)
    (hnt : Nontrivial (LinearMap.ker (f' : E →ₗ[ℝ] F))) :
    {x : E | f x = f x₀}.Infinite := by
  let e := hf.implicitToOpenPartialHomeomorphOfComplemented f f' hrange hker
  let U : Set (LinearMap.ker (f' : E →ₗ[ℝ] F)) := {y | (f x₀, y) ∈ e.target}
  have hUopen : IsOpen U := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have h0U : (0 : LinearMap.ker (f' : E →ₗ[ℝ] F)) ∈ U :=
    hf.mem_implicitToOpenPartialHomeomorphOfComplemented_target hrange hker
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
  have hUinf : U.Infinite := (infinite_ball_of_nontrivial hr).mono hball
  let φ : LinearMap.ker (f' : E →ₗ[ℝ] F) → E := fun y ↦ e.symm (f x₀, y)
  have hinj : Set.InjOn φ U := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have h1 := e.right_inv hy₁
    have h2 := e.right_inv hy₂
    have hpair : (f x₀, y₁) = (f x₀, y₂) := h1.symm.trans (congrArg e hEq |>.trans h2)
    exact congrArg Prod.snd hpair
  have hmaps : Set.MapsTo φ U {x : E | f x = f x₀} := by
    intro y hy
    have hfst := congrArg Prod.fst (e.right_inv hy)
    simpa only [e, φ, Set.mem_ofPred_eq,
      implicitToOpenPartialHomeomorphOfComplemented_fst] using hfst
  exact (hUinf.image hinj).mono hmaps.image_subset

/-- Finite-dimensional submersion infinite-fiber theorem: if `f : E → F` between finite-dimensional
real normed spaces has `finrank ℝ F < finrank ℝ E`, is strictly differentiable at `x₀`, and has
surjective derivative `f'`, then `{x : E | f x = f x₀}` is infinite. -/
theorem infinite_fiber_of_surjective_of_finrank_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x₀ : E}
    (hf : HasStrictFDerivAt f f' x₀)
    (hrange : LinearMap.range (f' : E →ₗ[ℝ] F) = ⊤)
    (hlt : Module.finrank ℝ F < Module.finrank ℝ E) :
    {x : E | f x = f x₀}.Infinite := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hker : (LinearMap.ker (f' : E →ₗ[ℝ] F)).ClosedComplemented :=
    f'.ker_closedComplemented_of_finiteDimensional_range
  have hrn := LinearMap.finrank_range_add_finrank_ker (f' : E →ₗ[ℝ] F)
  rw [hrange, finrank_top] at hrn
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker (f' : E →ₗ[ℝ] F)) := by omega
  have hnt : Nontrivial (LinearMap.ker (f' : E →ₗ[ℝ] F)) := Module.finrank_pos_iff.mp hpos
  exact hf.infinite_fiber_of_surjective hrange hker hnt

/-- Concrete submersion infinite-fiber witness: the squared-norm map `x ↦ ‖x‖ ^ 2` on
`EuclideanSpace ℝ (Fin 2)` has an infinite fiber through `e₀ = (1, 0)`. -/
theorem exists_infinite_fiber_submersion_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    {x : EuclideanSpace ℝ (Fin 2) |
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = ‖e₀‖ ^ 2}.Infinite := by
  intro e₀
  have hf : HasStrictFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      (2 • innerSL ℝ e₀) e₀ := hasStrictFDerivAt_norm_sq e₀
  have he₀ : ‖e₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
      add_zero, e₀]
  have hrange : LinearMap.range ((2 • innerSL ℝ e₀ :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨(r / 2) • e₀, ?_⟩
    simp only [ContinuousLinearMap.coe_coe, smul_apply, innerSL_apply_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he₀, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hlt : Module.finrank ℝ ℝ < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_self]
    norm_num
  exact hf.infinite_fiber_of_surjective_of_finrank_lt hrange hlt

/-- Sharpness witness for surjectivity: at the critical point `0`, `x ↦ ‖x‖ ^ 2` on
`EuclideanSpace ℝ (Fin 2)` has a finite (singleton) fiber `{0}`. -/
theorem finite_fiber_norm_sq_at_zero :
    ({x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 = ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2}).Finite := by
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_eq_zero_iff,
    norm_eq_zero, Set.ofPred_eq_eq_singleton, Set.finite_singleton]

/-- Sharpness witness for the dimension gap `finrank F < finrank E`: the identity map `id : ℝ → ℝ`
is strictly differentiable with surjective derivative, yet its fiber at `0` is finite (`{0}`). -/
theorem finite_fiber_id_real : ({x : ℝ | id x = id 0}).Finite := by
  simp only [id_eq, Set.ofPred_eq_eq_singleton, Set.finite_singleton]

end HasStrictFDerivAt
