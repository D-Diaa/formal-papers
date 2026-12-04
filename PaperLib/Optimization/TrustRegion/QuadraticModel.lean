module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gradient Hessian, Quadratic Models, and Segment-Oscillation Taylor Bounds

Second-order local quadratic models on real inner product and Hilbert spaces together with
oscillation-based Taylor remainder bounds along line segments, supporting trust-region
optimization theory.

## Main declarations

- **Gradient Hessian**: `Optimization.gradHessian`, `Optimization.gradHessian_def`,
  `Optimization.gradHessian_eq_of_hasFDerivAt`,
  `Optimization.gradHessian_eq_zero_of_not_differentiableAt`,
  `Optimization.hasFDerivAt_gradHessian`, `Optimization.gradHessian_const`,
  `Optimization.differentiableAt_gradient_iff_differentiableAt_fderiv`,
  `Optimization.fderiv_fderiv_eq_innerSL_comp_gradHessian`,
  `Optimization.inner_gradHessian_apply_left`, `Optimization.inner_gradHessian_apply_right`,
  `Optimization.norm_gradHessian_eq_norm_fderiv_fderiv`,
  `Optimization.isSymmetric_gradHessian_of_eventually`, `Optimization.isSymmetric_gradHessian`.
- **Quadratic model**: `Optimization.quadraticModel`, `Optimization.quadraticModel_def`,
  `Optimization.quadraticModel_self`, `Optimization.quadraticModel_sub_self`,
  `Optimization.quadraticModel_add`, `Optimization.quadraticModel_zero_operator`,
  `Optimization.quadraticModel_diff_eq`, `Optimization.hasFDerivAt_quadraticModel_general`,
  `Optimization.hasFDerivAt_quadraticModel`, `Optimization.hasDerivAt_quadraticModel_line`,
  `Optimization.hasGradientAt_quadraticModel_adjoint`,
  `Optimization.hasGradientAt_quadraticModel`,
  `Optimization.gradient_quadraticModel_eq_adjoint`, `Optimization.gradient_quadraticModel`,
  `Optimization.gradHessian_quadraticModel_eq_symmPart`,
  `Optimization.gradHessian_quadraticModel`.
- **Segment oscillation**: `Optimization.segmentOscillation`,
  `Optimization.segmentOscillation_def`, `Optimization.segmentOscillation_zero`,
  `Optimization.segmentOscillation_const`, `Optimization.segmentOscillation_nonneg`,
  `Optimization.bddAbove_image_segmentOscillation`,
  `Optimization.bddAbove_image_segmentOscillation_of_convex`,
  `Optimization.norm_sub_le_segmentOscillation`, `Optimization.segmentOscillation_le`,
  `Optimization.segmentOscillation_smul_le`,
  `Optimization.segmentOscillation_le_of_lipschitzOnWith`,
  `Optimization.tendsto_segmentOscillation_zero_of_continuousWithinAt`,
  `Optimization.tendsto_segmentOscillation_zero_of_continuousOn`,
  `Optimization.tendsto_segmentOscillation_zero`.
- **Taylor bounds**: `Optimization.norm_sub_fderiv_le_segmentOscillation_of_bddAbove`,
  `Optimization.norm_sub_fderiv_le_segmentOscillation`,
  `Optimization.norm_grad_sub_gradHessian_le_segmentOscillation`,
  `Optimization.abs_sub_quadraticModel_le_half_segmentOscillation_of_bddAbove`,
  `Optimization.abs_sub_quadraticModel_gradHessian_le_half_segmentOscillation`.
- **Witnesses**: `Optimization.gradHessian_half_norm_sq`,
  `Optimization.exists_quadratic_zero_remainder_witness`,
  `Optimization.exists_cubic_nonzero_oscillation_witness`,
  `Optimization.exists_nonsymmetric_quadraticModel_counterexample`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Gradient InnerProductSpace Topology

namespace Optimization

section GradHessian

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The Hilbert-space gradient Hessian `fderiv ℝ (gradient L) x`. Defaults to `0` when
`gradient L` is not differentiable at `x`. -/
noncomputable def gradHessian (L : X → ℝ) (x : X) : X →L[ℝ] X :=
  fderiv ℝ (gradient L) x

lemma gradHessian_def (L : X → ℝ) (x : X) :
    gradHessian L x = fderiv ℝ (gradient L) x := rfl

/-- If `gradient L` has Fréchet derivative `H` at `x`, then `gradHessian L x = H`. -/
theorem gradHessian_eq_of_hasFDerivAt {L : X → ℝ} {x : X} {H : X →L[ℝ] X}
    (h : HasFDerivAt (gradient L) H x) : gradHessian L x = H := h.fderiv

/-- Totalized-value guard: `gradHessian L x = 0` when `gradient L` is not differentiable. -/
theorem gradHessian_eq_zero_of_not_differentiableAt {L : X → ℝ} {x : X}
    (h : ¬ DifferentiableAt ℝ (gradient L) x) : gradHessian L x = 0 :=
  fderiv_zero_of_not_differentiableAt h

/-- When `gradient L` is differentiable at `x`, its Fréchet derivative is `gradHessian L x`. -/
theorem hasFDerivAt_gradHessian {L : X → ℝ} {x : X}
    (h : DifferentiableAt ℝ (gradient L) x) :
    HasFDerivAt (gradient L) (gradHessian L x) x := h.hasFDerivAt

@[simp]
lemma gradHessian_const (c : ℝ) (x : X) :
    gradHessian (fun _ : X ↦ c) x = 0 := by
  have hgrad : gradient (fun _ : X ↦ c) = fun _ : X ↦ (0 : X) :=
    funext fun y ↦ gradient_fun_const y c
  rw [gradHessian_def, hgrad]
  exact (hasFDerivAt_const (0 : X) x).fderiv

private lemma innerSL_comp_gradient (L : X → ℝ) :
    (innerSL ℝ : X → StrongDual ℝ X) ∘ (gradient L) = fderiv ℝ L := by
  ext y v
  change innerSL ℝ (gradient L y) v = fderiv ℝ L y v
  rw [innerSL_apply_apply]
  exact congr_arg (fun φ : StrongDual ℝ X ↦ φ v)
    (toDual_gradient (𝕜 := ℝ) (f := L) (x := y))

/-- Differentiability of `gradient L` at `x` is equivalent to differentiability of
`fderiv ℝ L` at `x` via the real Riesz duality isomorphism. -/
theorem differentiableAt_gradient_iff_differentiableAt_fderiv {L : X → ℝ} {x : X} :
    DifferentiableAt ℝ (gradient L) x ↔ DifferentiableAt ℝ (fderiv ℝ L) x := by
  constructor
  · intro h
    let ι : X →L[ℝ] StrongDual ℝ X := innerSL ℝ
    have hc : DifferentiableAt ℝ (ι ∘ gradient L) x := ι.differentiableAt.comp x h
    rwa [innerSL_comp_gradient L] at hc
  · intro h
    let e : StrongDual ℝ X →L[ℝ] X :=
      (InnerProductSpace.toDual ℝ X).symm.toLinearIsometry.toContinuousLinearMap
    exact e.differentiableAt.comp x h

/-- Unconditional identification
`fderiv ℝ (fderiv ℝ L) x = (innerSL ℝ).comp (gradHessian L x)`. Both sides vanish when
`gradient L` is not differentiable at `x`. -/
theorem fderiv_fderiv_eq_innerSL_comp_gradHessian (L : X → ℝ) (x : X) :
    fderiv ℝ (fderiv ℝ L) x = (innerSL ℝ).comp (gradHessian L x) := by
  by_cases h : DifferentiableAt ℝ (gradient L) x
  · have hf := (innerSL ℝ : X →L[ℝ] StrongDual ℝ X).hasFDerivAt.comp x
      (hasFDerivAt_gradHessian h)
    rw [innerSL_comp_gradient L] at hf
    exact hf.fderiv
  · have hf : ¬ DifferentiableAt ℝ (fderiv ℝ L) x := by
      rwa [← differentiableAt_gradient_iff_differentiableAt_fderiv]
    rw [fderiv_zero_of_not_differentiableAt hf,
      gradHessian_eq_zero_of_not_differentiableAt h, ContinuousLinearMap.comp_zero]

/-- Unconditional inner-product bridge `⟪gradHessian L x u, v⟫_ℝ = fderiv² L x u v`. -/
theorem inner_gradHessian_apply_left (L : X → ℝ) (x u v : X) :
    ⟪gradHessian L x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ L) x u v := by
  rw [fderiv_fderiv_eq_innerSL_comp_gradHessian L x]; rfl

/-- Unconditional inner-product bridge `⟪u, gradHessian L x v⟫_ℝ = fderiv² L x v u`. -/
theorem inner_gradHessian_apply_right (L : X → ℝ) (x u v : X) :
    ⟪u, gradHessian L x v⟫_ℝ = fderiv ℝ (fderiv ℝ L) x v u := by
  rw [real_inner_comm, inner_gradHessian_apply_left]

/-- Operator-norm equality `‖gradHessian L x‖ = ‖fderiv ℝ (fderiv ℝ L) x‖`. -/
theorem norm_gradHessian_eq_norm_fderiv_fderiv (L : X → ℝ) (x : X) :
    ‖gradHessian L x‖ = ‖fderiv ℝ (fderiv ℝ L) x‖ := by
  rw [fderiv_fderiv_eq_innerSL_comp_gradHessian L x]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v ↦ ?_
    rw [← (InnerProductSpace.toDualMap ℝ X).norm_map (gradHessian L x v)]
    exact ContinuousLinearMap.le_opNorm ((innerSL ℝ).comp (gradHessian L x)) v
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v ↦ ?_
    change ‖InnerProductSpace.toDualMap ℝ X (gradHessian L x v)‖ ≤ _
    rw [(InnerProductSpace.toDualMap ℝ X).norm_map]
    exact ContinuousLinearMap.le_opNorm (gradHessian L x) v

/-- **Schwarz symmetry**: if `L` is differentiable near `x`, then `gradHessian L x` is symmetric
(no differentiability assumption on `gradient L` is needed since `gradHessian L x = 0`
otherwise). -/
theorem isSymmetric_gradHessian_of_eventually {L : X → ℝ} {x : X}
    (hL : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ L y) :
    (gradHessian L x : X →ₗ[ℝ] X).IsSymmetric := by
  intro u v
  change ⟪gradHessian L x u, v⟫_ℝ = ⟪u, gradHessian L x v⟫_ℝ
  by_cases hd : DifferentiableAt ℝ (gradient L) x
  · have hfd := differentiableAt_gradient_iff_differentiableAt_fderiv.mp hd
    have hsym := second_derivative_symmetric_of_eventually
      (hL.mono fun y hy ↦ hy.hasFDerivAt) hfd.hasFDerivAt u v
    rw [inner_gradHessian_apply_left, inner_gradHessian_apply_right, hsym]
  · rw [gradHessian_eq_zero_of_not_differentiableAt hd]; simp

/-- If `L : X → ℝ` is `C^n` at `x` with `2 ≤ n`, then `gradHessian L x` is symmetric. -/
theorem isSymmetric_gradHessian {L : X → ℝ} {x : X} {n : ℕ∞ω}
    (hL : ContDiffAt ℝ n L x) (hn : (2 : ℕ∞ω) ≤ n) :
    (gradHessian L x : X →ₗ[ℝ] X).IsSymmetric := by
  intro u v
  change ⟪gradHessian L x u, v⟫_ℝ = ⟪u, gradHessian L x v⟫_ℝ
  have hsym : IsSymmSndFDerivAt ℝ L x := hL.isSymmSndFDerivAt (by simpa using hn)
  rw [inner_gradHessian_apply_left, inner_gradHessian_apply_right]
  exact hsym u v

end GradHessian

section QuadraticModel

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Second-order quadratic model around `x : X` with value `f : ℝ`, slope `g : X`, and
curvature operator `B : X →L[ℝ] X`. -/
noncomputable def quadraticModel (f : ℝ) (g : X) (B : X →L[ℝ] X) (x y : X) : ℝ :=
  f + ⟪g, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪y - x, B (y - x)⟫_ℝ

lemma quadraticModel_def (f : ℝ) (g : X) (B : X →L[ℝ] X) (x y : X) :
    quadraticModel f g B x y =
      f + ⟪g, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪y - x, B (y - x)⟫_ℝ := rfl

@[simp, grind =]
lemma quadraticModel_self (f : ℝ) (g : X) (B : X →L[ℝ] X) (x : X) :
    quadraticModel f g B x x = f := by simp [quadraticModel]

lemma quadraticModel_sub_self (f : ℝ) (g : X) (B : X →L[ℝ] X) (x y : X) :
    quadraticModel f g B x y - f =
      ⟪g, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪y - x, B (y - x)⟫_ℝ := by
  rw [quadraticModel_def]; ring

lemma quadraticModel_add (f : ℝ) (g : X) (B : X →L[ℝ] X) (x p : X) :
    quadraticModel f g B x (x + p) = f + ⟪g, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, B p⟫_ℝ := by
  simp [quadraticModel]

@[simp, grind =]
lemma quadraticModel_zero_operator (f : ℝ) (g : X) (x y : X) :
    quadraticModel f g 0 x y = f + ⟪g, y - x⟫_ℝ := by simp [quadraticModel]

/-- Recentering difference identity when `B` is symmetric:
`q y - q z = ⟪g + B (z - x), y - z⟫_ℝ + (1 / 2) * ⟪y - z, B (y - z)⟫_ℝ`. -/
theorem quadraticModel_diff_eq (f : ℝ) (g : X) {B : X →L[ℝ] X}
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (x y z : X) :
    quadraticModel f g B x y - quadraticModel f g B x z =
      ⟪g + B (z - x), y - z⟫_ℝ + (1 / 2 : ℝ) * ⟪y - z, B (y - z)⟫_ℝ := by
  have hyx : y - x = (y - z) + (z - x) := by abel
  have hsym : ⟪z - x, B (y - z)⟫_ℝ = ⟪B (z - x), y - z⟫_ℝ := (hB (z - x) (y - z)).symm
  rw [quadraticModel_def, quadraticModel_def, hyx, map_add, inner_add_left, inner_add_right,
    inner_add_right, inner_add_right, hsym, real_inner_comm (y - z) (B (z - x)),
    inner_add_left (g) (B (z - x)) (y - z)]
  rw [real_inner_comm (y - z) (B (z - x))]
  ring

/-- Fréchet derivative of `quadraticModel f g B x` at `y` for an arbitrary operator `B`. -/
theorem hasFDerivAt_quadraticModel_general (f : ℝ) (g : X) (B : X →L[ℝ] X) (x y : X) :
    HasFDerivAt (quadraticModel f g B x)
      (innerSL ℝ g +
        (1 / 2 : ℝ) • (innerSL ℝ (B (y - x)) + (innerSL ℝ (y - x)).comp B)) y := by
  have hsub : HasFDerivAt (fun w : X ↦ w - x) (ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id y).sub_const x
  have hlin : HasFDerivAt (fun w : X ↦ f + ⟪g, w - x⟫_ℝ) (innerSL ℝ g) y := by
    have h1 : HasFDerivAt (fun w : X ↦ ⟪g, w - x⟫_ℝ) (innerSL ℝ g) y := by
      have hc := (innerSL ℝ g).hasFDerivAt.comp y hsub
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id, innerSL_apply_apply] using hc
    exact h1.const_add f
  have hBsub : HasFDerivAt (fun w : X ↦ B (w - x)) B y := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using B.hasFDerivAt.comp y hsub
  have hquad : HasFDerivAt (fun w : X ↦ ⟪w - x, B (w - x)⟫_ℝ)
      (innerSL ℝ (B (y - x)) + (innerSL ℝ (y - x)).comp B) y := by
    refine (hsub.inner ℝ hBsub).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      add_apply]
    rw [real_inner_comm v (B (y - x))]
    ring
  exact hlin.add (hquad.const_mul (1 / 2 : ℝ))

/-- Fréchet derivative of `quadraticModel f g B x` at `y` when `B` is symmetric. -/
theorem hasFDerivAt_quadraticModel (f : ℝ) (g : X) {B : X →L[ℝ] X}
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (x y : X) :
    HasFDerivAt (quadraticModel f g B x) (innerSL ℝ (g + B (y - x))) y := by
  refine (hasFDerivAt_quadraticModel_general f g B x y).congr_fderiv ?_
  ext v
  have hsym : ⟪y - x, B v⟫_ℝ = ⟪B (y - x), v⟫_ℝ := (hB (y - x) v).symm
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, inner_add_left, hsym]
  ring

/-- Derivative of `quadraticModel f g B x` along the line `τ ↦ x + τ • p`, valid for any
operator `B` without requiring symmetry. -/
theorem hasDerivAt_quadraticModel_line (f : ℝ) (g : X) (B : X →L[ℝ] X) (x p : X) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ quadraticModel f g B x (x + τ • p))
      (⟪g, p⟫_ℝ + t * ⟪p, B p⟫_ℝ) t := by
  have heq : (fun τ : ℝ ↦ quadraticModel f g B x (x + τ • p)) =
      fun τ : ℝ ↦ f + τ * ⟪g, p⟫_ℝ + (1 / 2 : ℝ) * (τ ^ 2 * ⟪p, B p⟫_ℝ) := by
    ext τ
    rw [quadraticModel_add, inner_smul_right, map_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  rw [heq]
  have h1 : HasDerivAt (fun τ : ℝ ↦ f + τ * ⟪g, p⟫_ℝ) ⟪g, p⟫_ℝ t := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const ⟪g, p⟫_ℝ).const_add f
  have h2 : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * (τ ^ 2 * ⟪p, B p⟫_ℝ))
      (t * ⟪p, B p⟫_ℝ) t := by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert (hsq.mul_const ⟪p, B p⟫_ℝ).const_mul (1 / 2 : ℝ) using 1; ring
  exact h1.add h2

end QuadraticModel

section QuadraticModelHilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma adjoint_eq_of_isSymmetric {B : X →L[ℝ] X}
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) : B.adjoint = B := by
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (hB u v).symm

/-- Exact gradient of `quadraticModel f g B x` at `y` for an arbitrary operator `B`, via the
symmetrized part `(1 / 2) • (B + B.adjoint)`. -/
theorem hasGradientAt_quadraticModel_adjoint (f : ℝ) (g : X) (B : X →L[ℝ] X) (x y : X) :
    HasGradientAt (quadraticModel f g B x)
      (g + (1 / 2 : ℝ) • (B (y - x) + B.adjoint (y - x))) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_quadraticModel_general f g B x y).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_add_left, inner_smul_left,
    conj_trivial]
  rw [← ContinuousLinearMap.adjoint_inner_left B v (y - x)]

/-- Gradient of `quadraticModel f g B x` at `y` when `B` is symmetric. -/
theorem hasGradientAt_quadraticModel (f : ℝ) (g : X) {B : X →L[ℝ] X}
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (x y : X) :
    HasGradientAt (quadraticModel f g B x) (g + B (y - x)) y := by
  have h := hasGradientAt_quadraticModel_adjoint f g B x y
  rw [adjoint_eq_of_isSymmetric hB, ← two_smul ℝ (B (y - x)), smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
  exact h

/-- Formula for `∇ (quadraticModel f g B x) y` for an arbitrary operator `B`. -/
theorem gradient_quadraticModel_eq_adjoint (f : ℝ) (g : X) (B : X →L[ℝ] X) (x y : X) :
    ∇ (quadraticModel f g B x) y = g + (1 / 2 : ℝ) • (B (y - x) + B.adjoint (y - x)) :=
  (hasGradientAt_quadraticModel_adjoint f g B x y).gradient

/-- Formula for `∇ (quadraticModel f g B x) y` when `B` is symmetric. -/
theorem gradient_quadraticModel (f : ℝ) (g : X) {B : X →L[ℝ] X}
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (x y : X) :
    ∇ (quadraticModel f g B x) y = g + B (y - x) :=
  (hasGradientAt_quadraticModel f g hB x y).gradient

/-- Formula for `gradHessian (quadraticModel f g B x) y` for an arbitrary operator `B`:
it recovers the symmetric part `(1 / 2) • (B + B.adjoint)`. -/
theorem gradHessian_quadraticModel_eq_symmPart (f : ℝ) (g : X) (B : X →L[ℝ] X) (x y : X) :
    gradHessian (quadraticModel f g B x) y = (1 / 2 : ℝ) • (B + B.adjoint) := by
  let S : X →L[ℝ] X := (1 / 2 : ℝ) • (B + B.adjoint)
  have hfun : gradient (quadraticModel f g B x) = fun w : X ↦ g + S (w - x) := by
    ext w; rw [gradient_quadraticModel_eq_adjoint]; simp [S]
  have hsub : HasFDerivAt (fun w : X ↦ w - x) (ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id y).sub_const x
  have hf : HasFDerivAt (gradient (quadraticModel f g B x)) S y := by
    rw [hfun]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      (S.hasFDerivAt.comp y hsub).const_add g
  exact gradHessian_eq_of_hasFDerivAt hf

/-- Formula for `gradHessian (quadraticModel f g B x) y` when `B` is symmetric. -/
theorem gradHessian_quadraticModel (f : ℝ) (g : X) {B : X →L[ℝ] X}
    (hB : (B : X →ₗ[ℝ] X).IsSymmetric) (x y : X) :
    gradHessian (quadraticModel f g B x) y = B := by
  rw [gradHessian_quadraticModel_eq_symmPart, adjoint_eq_of_isSymmetric hB,
    ← two_smul ℝ B, smul_smul]
  norm_num

end QuadraticModelHilbert

section SegmentOscillation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y]

/-- Oscillation of `A : X → Y` along `[x, x + p]`: supremum of `‖A (x + τ • p) - A x‖`
over `τ ∈ [0, 1]`. Defaults to `0` if the image is unbounded above; use
`bddAbove_image_segmentOscillation` for upper-bound lemmas. -/
noncomputable def segmentOscillation (A : X → Y) (x p : X) : ℝ :=
  sSup ((fun τ : ℝ ↦ ‖A (x + τ • p) - A x‖) '' Set.Icc (0 : ℝ) 1)

lemma segmentOscillation_def (A : X → Y) (x p : X) :
    segmentOscillation A x p =
      sSup ((fun τ : ℝ ↦ ‖A (x + τ • p) - A x‖) '' Set.Icc (0 : ℝ) 1) := rfl

private lemma image_segmentOscillation_nonempty (A : X → Y) (x p : X) :
    ((fun τ : ℝ ↦ ‖A (x + τ • p) - A x‖) '' Set.Icc (0 : ℝ) 1).Nonempty :=
  ⟨‖A (x + (0 : ℝ) • p) - A x‖, 0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩

private lemma add_smul_mem_of_convex {Ω : Set X} (hΩ : Convex ℝ Ω) {x p : X}
    (hx : x ∈ Ω) (hxp : x + p ∈ Ω) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    x + τ • p ∈ Ω := by
  have heq : x + τ • p = (1 - τ) • x + τ • (x + p) := by
    rw [smul_add, sub_smul, one_smul]; abel
  rw [heq]
  exact hΩ hx hxp (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)

private lemma mul_mem_Icc_unit {τ t : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : τ * t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hτ.1 ht.1, by nlinarith [hτ.1, hτ.2, ht.1, ht.2]⟩

/-- `segmentOscillation A x p` is unconditionally nonnegative. -/
theorem segmentOscillation_nonneg (A : X → Y) (x p : X) :
    0 ≤ segmentOscillation A x p := by
  rw [segmentOscillation_def]
  apply Real.sSup_nonneg
  rintro _ ⟨τ, -, rfl⟩
  exact norm_nonneg _

/-- Upper bound criterion for `segmentOscillation A x p`. -/
theorem segmentOscillation_le {A : X → Y} {x p : X} {C : ℝ}
    (h : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖A (x + τ • p) - A x‖ ≤ C) :
    segmentOscillation A x p ≤ C := by
  rw [segmentOscillation_def]
  refine csSup_le (image_segmentOscillation_nonempty A x p) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact h τ hτ

@[simp, grind =]
lemma segmentOscillation_zero (A : X → Y) (x : X) :
    segmentOscillation A x 0 = 0 :=
  le_antisymm (segmentOscillation_le fun _ _ ↦ by simp) (segmentOscillation_nonneg A x 0)

@[simp]
lemma segmentOscillation_const (c : Y) (x p : X) :
    segmentOscillation (fun _ : X ↦ c) x p = 0 :=
  le_antisymm (segmentOscillation_le fun _ _ ↦ by simp) (segmentOscillation_nonneg _ x p)

/-- Continuity of `τ ↦ A (x + τ • p)` on `[0, 1]` yields `BddAbove` for the image. -/
theorem bddAbove_image_segmentOscillation {A : X → Y} {x p : X}
    (hcont : ContinuousOn (fun τ : ℝ ↦ A (x + τ • p)) (Set.Icc (0 : ℝ) 1)) :
    BddAbove ((fun τ : ℝ ↦ ‖A (x + τ • p) - A x‖) '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn (hcont.sub continuousOn_const).norm).bddAbove

/-- Continuity of `A` on a convex set `Ω` containing `x` and `x + p` yields `BddAbove`. -/
theorem bddAbove_image_segmentOscillation_of_convex {Ω : Set X} {A : X → Y} {x p : X}
    (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hxp : x + p ∈ Ω) (hA : ContinuousOn A Ω) :
    BddAbove ((fun τ : ℝ ↦ ‖A (x + τ • p) - A x‖) '' Set.Icc (0 : ℝ) 1) :=
  bddAbove_image_segmentOscillation <| hA.comp
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    (fun _ hτ ↦ add_smul_mem_of_convex hΩ hx hxp hτ)

/-- Pointwise upper bound on `[0, 1]` by `segmentOscillation A x p`, guarded by `BddAbove`. -/
theorem norm_sub_le_segmentOscillation {A : X → Y} {x p : X}
    (hbdd : BddAbove ((fun τ : ℝ ↦ ‖A (x + τ • p) - A x‖) '' Set.Icc (0 : ℝ) 1))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ‖A (x + τ • p) - A x‖ ≤ segmentOscillation A x p :=
  le_csSup hbdd ⟨τ, hτ, rfl⟩

/-- Scaling the step `p` by `t ∈ [0, 1]` cannot increase `segmentOscillation`. -/
theorem segmentOscillation_smul_le {A : X → Y} {x p : X}
    (hbdd : BddAbove ((fun τ : ℝ ↦ ‖A (x + τ • p) - A x‖) '' Set.Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segmentOscillation A x (t • p) ≤ segmentOscillation A x p := by
  refine segmentOscillation_le fun τ hτ ↦ ?_
  rw [smul_smul]
  exact norm_sub_le_segmentOscillation hbdd (mul_mem_Icc_unit hτ ht)

/-- For a `K`-Lipschitz map `A` on convex `Ω` containing `x` and `x + p`,
`segmentOscillation A x p ≤ K * ‖p‖`. -/
theorem segmentOscillation_le_of_lipschitzOnWith {Ω : Set X} {A : X → Y} {K : NNReal}
    {x p : X} (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hxp : x + p ∈ Ω)
    (hL : LipschitzOnWith K A Ω) :
    segmentOscillation A x p ≤ (K : ℝ) * ‖p‖ := by
  refine segmentOscillation_le fun τ hτ ↦ ?_
  have hdist := hL.dist_le_mul (x + τ • p) (add_smul_mem_of_convex hΩ hx hxp hτ) x hx
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hτ.1] at hdist
  have hτ_le : τ * ‖p‖ ≤ ‖p‖ := by nlinarith [hτ.2, norm_nonneg p]
  exact hdist.trans (mul_le_mul_of_nonneg_left hτ_le K.coe_nonneg)

/-- If `A` is continuous within convex `Ω` at `xStar`, `x k → xStar`, `p k → 0`, and
eventually `x k ∈ Ω` and `x k + p k ∈ Ω`, then `segmentOscillation A (x k) (p k) → 0`. -/
theorem tendsto_segmentOscillation_zero_of_continuousWithinAt {ι : Type*} {l : Filter ι}
    {Ω : Set X} {A : X → Y} {xStar : X} {x p : ι → X}
    (hΩ : Convex ℝ Ω) (hA : ContinuousWithinAt A Ω xStar)
    (hx : Tendsto x l (𝓝 xStar)) (hp : Tendsto p l (𝓝 0))
    (hx_mem : ∀ᶠ k in l, x k ∈ Ω) (hxp_mem : ∀ᶠ k in l, x k + p k ∈ Ω) :
    Tendsto (fun k ↦ segmentOscillation A (x k) (p k)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hA (ε / 4) (by linarith)
  have hx_near : ∀ᶠ k in l, ‖x k - xStar‖ < δ / 2 :=
    ((Metric.tendsto_nhds.mp hx) (δ / 2) (by linarith)).mono fun k hk ↦ by
      simpa [dist_eq_norm] using hk
  have hp_near : ∀ᶠ k in l, ‖p k‖ < δ / 2 :=
    ((Metric.tendsto_nhds.mp hp) (δ / 2) (by linarith)).mono fun k hk ↦ by
      simpa [dist_eq_norm] using hk
  filter_upwards [hx_mem, hxp_mem, hx_near, hp_near] with k hxk hxpk hxk_d hpk_d
  have hosc_le : segmentOscillation A (x k) (p k) ≤ ε / 2 := by
    refine segmentOscillation_le fun τ hτ ↦ ?_
    have hseg_dist : dist (x k + τ • p k) xStar < δ := by
      rw [dist_eq_norm]
      have htri : ‖x k + τ • p k - xStar‖ ≤ ‖x k - xStar‖ + τ * ‖p k‖ := by
        calc ‖x k + τ • p k - xStar‖ = ‖(x k - xStar) + τ • p k‖ := by abel_nf
          _ ≤ ‖x k - xStar‖ + ‖τ • p k‖ := norm_add_le _ _
          _ = ‖x k - xStar‖ + τ * ‖p k‖ := by rw [norm_smul, Real.norm_of_nonneg hτ.1]
      nlinarith [htri, hτ.2, norm_nonneg (p k)]
    have h1 : ‖A (x k + τ • p k) - A xStar‖ < ε / 4 := by
      simpa [dist_eq_norm] using hδ (add_smul_mem_of_convex hΩ hxk hxpk hτ) hseg_dist
    have h2 : ‖A (x k) - A xStar‖ < ε / 4 := by
      simpa [dist_eq_norm] using hδ hxk (by rw [dist_eq_norm]; linarith)
    calc ‖A (x k + τ • p k) - A (x k)‖
        = ‖(A (x k + τ • p k) - A xStar) - (A (x k) - A xStar)‖ := by abel_nf
      _ ≤ ‖A (x k + τ • p k) - A xStar‖ + ‖A (x k) - A xStar‖ := norm_sub_le _ _
      _ ≤ ε / 2 := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (segmentOscillation_nonneg A (x k) (p k))]
  linarith

/-- `ContinuousOn` version of `tendsto_segmentOscillation_zero_of_continuousWithinAt`. -/
theorem tendsto_segmentOscillation_zero_of_continuousOn {ι : Type*} {l : Filter ι}
    {Ω : Set X} {A : X → Y} {xStar : X} {x p : ι → X}
    (hΩ : Convex ℝ Ω) (hxStar : xStar ∈ Ω) (hA : ContinuousOn A Ω)
    (hx : Tendsto x l (𝓝 xStar)) (hp : Tendsto p l (𝓝 0))
    (hx_mem : ∀ᶠ k in l, x k ∈ Ω) (hxp_mem : ∀ᶠ k in l, x k + p k ∈ Ω) :
    Tendsto (fun k ↦ segmentOscillation A (x k) (p k)) l (𝓝 0) :=
  tendsto_segmentOscillation_zero_of_continuousWithinAt hΩ (hA.continuousWithinAt hxStar)
    hx hp hx_mem hxp_mem

/-- If `A` is continuous at `xStar`, `x k → xStar`, and `p k → 0` along any filter `l`, then
`segmentOscillation A (x k) (p k) → 0`. -/
theorem tendsto_segmentOscillation_zero {ι : Type*} {l : Filter ι}
    {A : X → Y} {xStar : X} {x p : ι → X}
    (hA : ContinuousAt A xStar) (hx : Tendsto x l (𝓝 xStar)) (hp : Tendsto p l (𝓝 0)) :
    Tendsto (fun k ↦ segmentOscillation A (x k) (p k)) l (𝓝 0) :=
  tendsto_segmentOscillation_zero_of_continuousWithinAt convex_univ hA.continuousWithinAt hx
    hp (Eventually.of_forall fun _ ↦ mem_univ _) (Eventually.of_forall fun _ ↦ mem_univ _)

end SegmentOscillation

section TaylorBounds

section FirstOrder

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- First-order Taylor remainder bound via `segmentOscillation`, guarded by `BddAbove`. -/
theorem norm_sub_fderiv_le_segmentOscillation_of_bddAbove
    {g : X → Y} {A : X → (X →L[ℝ] Y)} {x p : X}
    (hbdd : BddAbove ((fun τ : ℝ ↦ ‖A (x + τ • p) - A x‖) '' Set.Icc (0 : ℝ) 1))
    (hg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt g (A (x + τ • p)) (x + τ • p)) :
    ‖g (x + p) - g x - A x p‖ ≤ segmentOscillation A x p * ‖p‖ := by
  let φ : ℝ → Y := fun τ ↦ g (x + τ • p) - g x - τ • (A x p)
  have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ ((A (x + τ • p) - A x) p) (Set.Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • p) p τ := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id τ).smul_const p).const_add x
    have h1 := (hg τ hτ).comp_hasDerivAt τ hline
    have h2 : HasDerivAt (fun t : ℝ ↦ t • (A x p)) (A x p) τ := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id τ).smul_const (A x p)
    exact ((h1.sub_const (g x)).sub h2).hasDerivWithinAt
  have hbound : ∀ τ ∈ Set.Ico (0 : ℝ) 1,
      ‖(A (x + τ • p) - A x) p‖ ≤ segmentOscillation A x p * ‖p‖ := fun τ hτ ↦
    (ContinuousLinearMap.le_opNorm _ p).trans <| mul_le_mul_of_nonneg_right
      (norm_sub_le_segmentOscillation hbdd (Set.Ico_subset_Icc_self hτ)) (norm_nonneg p)
  simpa [φ] using norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound

/-- First-order segment-oscillation Taylor remainder bound on convex `Ω`. -/
theorem norm_sub_fderiv_le_segmentOscillation {Ω : Set X}
    {g : X → Y} {A : X → (X →L[ℝ] Y)} {x p : X}
    (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hxp : x + p ∈ Ω) (hA : ContinuousOn A Ω)
    (hg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt g (A (x + τ • p)) (x + τ • p)) :
    ‖g (x + p) - g x - A x p‖ ≤ segmentOscillation A x p * ‖p‖ :=
  norm_sub_fderiv_le_segmentOscillation_of_bddAbove
    (bddAbove_image_segmentOscillation_of_convex hΩ hx hxp hA) hg

end FirstOrder

section SecondOrder

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- First-order gradient remainder bound via `gradHessian` and `segmentOscillation`. -/
theorem norm_grad_sub_gradHessian_le_segmentOscillation {Ω : Set X} {L : X → ℝ} {x p : X}
    (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hxp : x + p ∈ Ω)
    (hH : ContinuousOn (gradHessian L) Ω)
    (hgrad : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (gradient L) (x + τ • p)) :
    ‖∇ L (x + p) - ∇ L x - gradHessian L x p‖ ≤
      segmentOscillation (gradHessian L) x p * ‖p‖ :=
  norm_sub_fderiv_le_segmentOscillation hΩ hx hxp hH
    (fun τ hτ ↦ hasFDerivAt_gradHessian (hgrad τ hτ))

/-- Second-order Taylor remainder bound via `segmentOscillation` for any operator family `A`
representing `fderiv (gradient L)` along `[x, x + p]`, under `BddAbove`. Symmetry of `A x`
is not required since the radial derivative of `(1/2) * ⟪τ • p, A x (τ • p)⟫_ℝ` equals
`⟪p, A x (τ • p)⟫_ℝ` directly via `real_inner_comm`. -/
theorem abs_sub_quadraticModel_le_half_segmentOscillation_of_bddAbove
    {L : X → ℝ} {A : X → (X →L[ℝ] X)} {x p : X}
    (hbdd : BddAbove ((fun τ : ℝ ↦ ‖A (x + τ • p) - A x‖) '' Set.Icc (0 : ℝ) 1))
    (hL : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (x + τ • p))
    (hgrad : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt (gradient L) (A (x + τ • p)) (x + τ • p)) :
    |L (x + p) - quadraticModel (L x) (∇ L x) (A x) x (x + p)| ≤
      (1 / 2 : ℝ) * segmentOscillation A x p * ‖p‖ ^ 2 := by
  let M : ℝ := segmentOscillation A x p
  let r : ℝ → ℝ := fun τ ↦
    L (x + τ • p) - quadraticModel (L x) (∇ L x) (A x) x (x + τ • p)
  let r' : ℝ → ℝ := fun τ ↦ ⟪p, ∇ L (x + τ • p) - ∇ L x - A x (τ • p)⟫_ℝ
  have hr_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r' t) t := by
    intro t ht
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • p) p t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const p).const_add x
    have hL_d : HasDerivAt (fun τ ↦ L (x + τ • p)) ⟪∇ L (x + t • p), p⟫_ℝ t := by
      have hfd := (hL t ht).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd
    refine (hL_d.sub (hasDerivAt_quadraticModel_line (L x) (∇ L x) (A x) x p t)).congr_deriv ?_
    change ⟪∇ L (x + t • p), p⟫_ℝ - (⟪∇ L x, p⟫_ℝ + t * ⟪p, A x p⟫_ℝ) = r' t
    simp only [r', map_smul, inner_sub_right, inner_smul_right]
    rw [real_inner_comm (∇ L (x + t • p)) p, real_inner_comm (∇ L x) p]; ring
  let B : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * M * ‖p‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ M * ‖p‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert hsq.const_mul ((1 / 2 : ℝ) * M * ‖p‖ ^ 2) using 1
    simp only [B']; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖r' t‖ ≤ B' t := by
    intro t ht
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have hbdd_t : BddAbove
        ((fun τ : ℝ ↦ ‖A (x + τ • (t • p)) - A x‖) '' Set.Icc 0 1) := by
      refine hbdd.mono ?_
      rintro _ ⟨τ, hτ, rfl⟩
      exact ⟨τ * t, mul_mem_Icc_unit hτ ht_cc, by dsimp only; rw [smul_smul]⟩
    have h1 := norm_sub_fderiv_le_segmentOscillation_of_bddAbove hbdd_t fun τ hτ ↦ by
      rw [smul_smul]; exact hgrad (τ * t) (mul_mem_Icc_unit hτ ht_cc)
    have hcs : ‖r' t‖ ≤ ‖p‖ * ‖∇ L (x + t • p) - ∇ L x - A x (t • p)‖ := by
      simpa only [r', Real.norm_eq_abs] using
        abs_real_inner_le_norm p (∇ L (x + t • p) - ∇ L x - A x (t • p))
    calc ‖r' t‖ ≤ ‖p‖ * (segmentOscillation A x (t • p) * ‖t • p‖) :=
          hcs.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg p))
      _ ≤ ‖p‖ * (M * ‖t • p‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (segmentOscillation_smul_le hbdd ht_cc)
            (norm_nonneg _)) (norm_nonneg p)
      _ = B' t := by rw [norm_smul, Real.norm_of_nonneg ht_cc.1]; simp only [B']; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hr_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hr_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [r, B]) hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [r, B, one_smul, one_pow, mul_one, Real.norm_eq_abs] using hres

/-- Second-order segment-oscillation Taylor remainder bound on convex `Ω`. -/
theorem abs_sub_quadraticModel_gradHessian_le_half_segmentOscillation
    {Ω : Set X} {L : X → ℝ} {x p : X}
    (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hxp : x + p ∈ Ω)
    (hH : ContinuousOn (gradHessian L) Ω)
    (hL : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (x + τ • p))
    (hgrad : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (gradient L) (x + τ • p)) :
    |L (x + p) - quadraticModel (L x) (∇ L x) (gradHessian L x) x (x + p)| ≤
      (1 / 2 : ℝ) * segmentOscillation (gradHessian L) x p * ‖p‖ ^ 2 :=
  abs_sub_quadraticModel_le_half_segmentOscillation_of_bddAbove
    (bddAbove_image_segmentOscillation_of_convex hΩ hx hxp hH)
    hL (fun τ hτ ↦ hasFDerivAt_gradHessian (hgrad τ hτ))

end SecondOrder

end TaylorBounds

section Witnesses

/-- On any real Hilbert space `X`, `w ↦ (1 / 2) * ‖w‖ ^ 2` has gradient `id` and gradient
Hessian `ContinuousLinearMap.id ℝ X`. -/
theorem gradHessian_half_norm_sq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (x : X) :
    gradient (fun w : X ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x = x ∧
      gradHessian (fun w : X ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x = ContinuousLinearMap.id ℝ X := by
  have hgrad_all : ∀ w : X, HasGradientAt (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) w w := by
    intro w
    rw [hasGradientAt_iff_hasFDerivAt]
    have hnsq : HasFDerivAt (fun z : X ↦ ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ w) w := by
      simpa only [id_eq, ContinuousLinearMap.comp_id] using (hasFDerivAt_id w).norm_sq
    refine (hnsq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply]
    ring
  have hgrad_eq : gradient (fun z : X ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = id :=
    funext fun w ↦ (hgrad_all w).gradient
  refine ⟨by simpa using congr_fun hgrad_eq x, ?_⟩
  rw [gradHessian_def, hgrad_eq]
  exact (hasFDerivAt_id x).fderiv

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `L w = (1 / 2) * ‖w‖ ^ 2` with nonzero
`x, p` has `gradHessian L x = id`, `segmentOscillation = 0`, and zero model remainder. -/
theorem exists_quadratic_zero_remainder_witness :
    ∃ (L : EuclideanSpace ℝ (Fin 2) → ℝ) (x p : EuclideanSpace ℝ (Fin 2)),
      x ≠ 0 ∧ p ≠ 0 ∧
      gradHessian L x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      segmentOscillation (gradHessian L) x p = 0 ∧
      L (x + p) - quadraticModel (L x) (∇ L x) (gradHessian L x) x (x + p) = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hx : x ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0; simp [x] at h0
  have hp : p ≠ 0 := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1; simp [p] at h1
  have hH : gradHessian L = fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    funext fun w ↦ (gradHessian_half_norm_sq w).2
  refine ⟨L, x, p, hx, hp, (gradHessian_half_norm_sq x).2, by rw [hH, segmentOscillation_const],
    ?_⟩
  rw [(gradHessian_half_norm_sq x).1, (gradHessian_half_norm_sq x).2, quadraticModel_add]
  simp only [L, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [norm_add_sq_real]; ring

/-- Positive witness with nonzero oscillation and nonzero Taylor remainder: for
`L t = (1 / 6) * t ^ 3` on `ℝ` at `x = 0`, `p = 1`, `segmentOscillation = 1` and the
remainder is `1 / 6 ≤ 1 / 2`. -/
theorem exists_cubic_nonzero_oscillation_witness :
    ∃ (L : ℝ → ℝ) (x p : ℝ),
      p ≠ 0 ∧
      segmentOscillation (gradHessian L) x p = 1 ∧
      |L (x + p) - quadraticModel (L x) (∇ L x) (gradHessian L x) x (x + p)| = 1 / 6 ∧
      |L (x + p) - quadraticModel (L x) (∇ L x) (gradHessian L x) x (x + p)| ≤
        (1 / 2 : ℝ) * segmentOscillation (gradHessian L) x p * ‖p‖ ^ 2 := by
  let L : ℝ → ℝ := fun t ↦ (1 / 6 : ℝ) * t ^ 3
  have hgrad : ∀ t : ℝ, ∇ L t = (1 / 2 : ℝ) * t ^ 2 := fun t ↦
    ((by convert (hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ) using 1; ring :
      HasDerivAt L ((1 / 2 : ℝ) * t ^ 2) t).hasGradientAt').gradient
  have hhess : ∀ t : ℝ,
      gradHessian L t = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) t := fun t ↦ by
    have hd : HasDerivAt (gradient L) t t := by
      rw [show gradient L = fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 from funext hgrad]
      convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring
    exact gradHessian_eq_of_hasFDerivAt hd.hasFDerivAt
  have hnorm : ∀ τ : ℝ,
      ‖gradHessian L (0 + τ • (1 : ℝ)) - gradHessian L 0‖ = |τ| := fun τ ↦ by
    rw [hhess, hhess, zero_add, smul_eq_mul, mul_one]
    have hzero : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ) = 0 := by ext; simp
    have hsm : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) τ =
        τ • (1 : ℝ →L[ℝ] ℝ) := by ext; simp
    rw [hzero, sub_zero, hsm, norm_smul, Real.norm_eq_abs, norm_one, mul_one]
  have hosc : segmentOscillation (gradHessian L) 0 1 = 1 := by
    refine le_antisymm (segmentOscillation_le fun τ hτ ↦ by
      rw [hnorm τ, abs_of_nonneg hτ.1]; exact hτ.2) ?_
    have hbdd : BddAbove
        ((fun τ : ℝ ↦ ‖gradHessian L (0 + τ • (1 : ℝ)) - gradHessian L 0‖) ''
          Set.Icc (0 : ℝ) 1) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      dsimp only
      rw [hnorm τ, abs_of_nonneg hτ.1]
      exact hτ.2
    have h1 := norm_sub_le_segmentOscillation hbdd (Set.right_mem_Icc.mpr zero_le_one)
    rwa [hnorm 1, abs_one] at h1
  have hq : quadraticModel (L 0) (∇ L 0) (gradHessian L 0) 0 (0 + 1) = 0 := by
    rw [quadraticModel_add, hgrad 0, hhess 0]; simp [L]
  exact ⟨L, 0, 1, one_ne_zero, hosc, by rw [hq]; norm_num [L], by rw [hq, hosc]; norm_num [L]⟩

/-- Negative sharpness witness: on `EuclideanSpace ℝ (Fin 2)`, the skew-symmetric rotation
`B (u₀, u₁) = (-u₁, u₀)` is not symmetric, satisfies `quadraticModel 0 0 B 0 y = 0`
identically, and violates `gradient_quadraticModel`, `gradHessian_quadraticModel`, and
`quadraticModel_diff_eq`. -/
theorem exists_nonsymmetric_quadraticModel_counterexample :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (y z : EuclideanSpace ℝ (Fin 2)),
      ¬ (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      ∇ (quadraticModel 0 0 B 0) y ≠ 0 + B (y - 0) ∧
      gradHessian (quadraticModel 0 0 B 0) y ≠ B ∧
      quadraticModel 0 0 B 0 y - quadraticModel 0 0 B 0 z ≠
        ⟪0 + B (z - 0), y - z⟫_ℝ + (1 / 2 : ℝ) * ⟪y - z, B (y - z)⟫_ℝ := by
  let rotLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun u ↦ WithLp.toLp 2 ![-u 1, u 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp }
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    rotLin.toContinuousLinearMap
  have hB0 : ∀ u, (B u) 0 = -u 1 := fun _ ↦ rfl
  have hB1 : ∀ u, (B u) 1 = u 0 := fun _ ↦ rfl
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hskew : ∀ u : EuclideanSpace ℝ (Fin 2), ⟪u, B u⟫_ℝ = 0 := fun u ↦ by
    rw [hinner, hB0, hB1]; ring
  have hq_zero : quadraticModel 0 0 B 0 = fun _ ↦ (0 : ℝ) := by
    ext u; rw [quadraticModel_def, sub_zero, inner_zero_left, hskew]; ring
  have hnot_sym : ¬ (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)).IsSymmetric := fun hsym ↦ by
    have h := hsym e0 e1
    change ⟪B e0, e1⟫_ℝ = ⟪e0, B e1⟫_ℝ at h
    rw [hinner, hinner, hB0, hB1, hB0, hB1] at h
    simp [e0, e1] at h; norm_num at h
  have hBe0_ne : B e0 ≠ 0 := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1; simp [B, rotLin, e0] at h1
  refine ⟨B, e0, e1, hnot_sym, ?_, ?_, ?_⟩
  · rw [hq_zero, gradient_fun_const, sub_zero, zero_add]; exact hBe0_ne.symm
  · rw [hq_zero, gradHessian_const]
    exact fun h ↦ hBe0_ne (by simpa using congr_arg (fun T : _ →L[ℝ] _ ↦ T e0) h.symm)
  · rw [hq_zero, sub_self, zero_add, sub_zero, hskew (e0 - e1), mul_zero, add_zero,
      hinner, hB0, hB1]
    simp [e0, e1]

end Witnesses

end Optimization
