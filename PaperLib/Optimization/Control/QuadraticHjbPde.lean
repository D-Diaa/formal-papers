module

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Control-Affine Quadratic Hamilton–Jacobi–Bellman Equations and Pontryagin Bridge

Continuous-time stochastic optimal control on state space $\mathbb{R}^{d_x}$ and control space
$\mathbb{R}^{d_u}$ over $[0, T]$ ($T \ge 0$) in the `Optimization` namespace:

1. **Inverse-weighted control norm, running Hamiltonian, and HJB–Pontryagin operators**:
   `Optimization.invWeightedNormSq`, `Optimization.controlAffineHamiltonian`,
   `Optimization.optimalFeedbackControl`, `Optimization.classicalHjbSpatialOp`,
   `Optimization.IsClassicalHjbSolution`, `Optimization.pontryaginPdeSpatialOp`, and
   `Optimization.IsPontryaginPdeSolution`.
2. **Definiteness, completion of squares, and Hamiltonian gradient chain rule**:
   positivity and definiteness of `Optimization.invWeightedNormSq` for positive definite $R$, the
   dual quadratic identity `Optimization.invWeightedNormSq_mul_transpose_gradient`, completion of
   squares `Optimization.controlAffineHamiltonian_eq_completion_of_squares`, unique global
   minimization at `Optimization.optimalFeedbackControl`, and the multivariable gradient chain rule
   `Optimization.gradient_invWeightedNormSq_chain_rule`.
3. **Differentiated HJB gradient identity and two-way HJB–Pontryagin bridge**:
   the exact spatial gradient identity
   `Optimization.gradient_classicalHjbSpatialOp_eq_pontryaginPdeSpatialOp`, forward passage from
   $C^3$ classical HJB solutions to reverse-time Pontryagin PDE solutions
   (`Optimization.IsClassicalHjbSolution.gradient_isPontryaginPdeSolution`), and converse spatial
   integration on $\mathbb{R}^{d_x}$ via the origin residual integral
   (`Optimization.exists_classicalHjbSolution_shift_of_gradient_isPontryaginPdeSolution`,
   compare Fleming–Soner, *Controlled Markov Processes and Viscosity Solutions*, 2006).

## Main declarations

- `Optimization.invWeightedNormSq`, `Optimization.controlAffineHamiltonian`,
  `Optimization.optimalFeedbackControl`, `Optimization.classicalHjbSpatialOp`,
  `Optimization.IsClassicalHjbSolution`, `Optimization.pontryaginPdeSpatialOp`,
  `Optimization.IsPontryaginPdeSolution`.
- `Optimization.invWeightedNormSq_nonneg`, `Optimization.invWeightedNormSq_pos`,
  `Optimization.invWeightedNormSq_eq_zero_iff`,
  `Optimization.invWeightedNormSq_mul_transpose_gradient`,
  `Optimization.controlAffineHamiltonian_eq_completion_of_squares`,
  `Optimization.controlAffineHamiltonian_optimalFeedbackControl_le`,
  `Optimization.controlAffineHamiltonian_eq_optimalFeedbackControl_iff`,
  `Optimization.gradient_invWeightedNormSq_chain_rule`.
- `Optimization.gradient_classicalHjbSpatialOp_eq_pontryaginPdeSpatialOp`,
  `Optimization.IsClassicalHjbSolution.gradient_isPontryaginPdeSolution`,
  `Optimization.exists_classicalHjbSolution_shift_of_gradient_isPontryaginPdeSolution`.
-/

@[expose] public section

open Filter InnerProductSpace Matrix RealInnerProductSpace Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace Optimization

/-! ### Private rectangular matrix-vector and Euclidean calculus helpers -/

section PrivateHelpers

private noncomputable def rectMatVecMul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanLin (𝕜 := ℝ) A v

private lemma rectMatVecMul_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    rectMatVecMul A v i = ∑ j : Fin n, A i j * v j := rfl

private lemma rectMatVecMul_sq_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    rectMatVecMul A v = EuclideanGeometry.matVecMul A v := rfl

private lemma inner_rectMatVecMul_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪rectMatVecMul A u, v⟫ = ⟪u, rectMatVecMul Aᵀ v⟫ := by
  simp only [PiLp.inner_apply, rectMatVecMul_apply, RCLike.inner_apply, conj_trivial,
    Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma rectMatVecMul_rectMatVecMul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    rectMatVecMul A (rectMatVecMul B v) = rectMatVecMul (A * B) v := by
  ext i
  simp only [rectMatVecMul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma matVecMul_rectMatVecMul {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanGeometry.matVecMul A (rectMatVecMul B v) = rectMatVecMul (A * B) v :=
  rectMatVecMul_rectMatVecMul A B v

private lemma contDiffAt_gradient_of_two {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 1 (gradient φ) x :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry
    |>.toContinuousLinearMap).contDiff.contDiffAt.comp x
    (hφ.fderiv_right (m := 1) (by norm_num))

private lemma differentiableAt_gradient_of_two {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (gradient φ) x :=
  (contDiffAt_gradient_of_two hφ).differentiableAt one_ne_zero

private lemma fderiv_apply_eq_inner_gradient {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ φ x v = ⟪gradient φ x, v⟫ := by
  change fderiv ℝ φ x v = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient φ x)) v
  rw [toDual_gradient]

private lemma gradient_eq_of_forall_inner_eq {d : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (h : ∀ v, ⟪u₁, v⟫ = ⟪u₂, v⟫) : u₁ = u₂ := by
  ext i
  have hi := h (EuclideanGeometry.stdBasisVec i)
  rwa [EuclideanGeometry.inner_stdBasisVec_right, EuclideanGeometry.inner_stdBasisVec_right] at hi

private lemma gradient_add_at {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun z ↦ f z + g z) x = gradient f x + gradient g x := by
  refine gradient_eq_of_forall_inner_eq fun v ↦ ?_
  have hfadd : (fun z ↦ f z + g z) = f + g := rfl
  rw [hfadd, ← fderiv_apply_eq_inner_gradient, fderiv_add hf hg,
    add_apply, inner_add_left,
    fderiv_apply_eq_inner_gradient, fderiv_apply_eq_inner_gradient]

private lemma gradient_sub_at {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun z ↦ f z - g z) x = gradient f x - gradient g x := by
  refine gradient_eq_of_forall_inner_eq fun v ↦ ?_
  have hfsub : (fun z ↦ f z - g z) = f - g := rfl
  rw [hfsub, ← fderiv_apply_eq_inner_gradient, fderiv_sub hf hg,
    sub_apply, inner_sub_left,
    fderiv_apply_eq_inner_gradient, fderiv_apply_eq_inner_gradient]

private lemma gradient_const_mul_at {d : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    gradient (fun z ↦ c * f z) x = c • gradient f x := by
  refine gradient_eq_of_forall_inner_eq fun v ↦ ?_
  rw [← fderiv_apply_eq_inner_gradient, fderiv_const_mul hf c,
    smul_apply, smul_eq_mul, real_inner_smul_left,
    fderiv_apply_eq_inner_gradient]

private lemma gradient_const_add_at {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ f z + c) x = gradient f x := by
  refine gradient_eq_of_forall_inner_eq fun v ↦ ?_
  rw [← fderiv_apply_eq_inner_gradient, fderiv_add_const c,
    fderiv_apply_eq_inner_gradient]

private lemma gradient_const_fn {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  refine gradient_eq_of_forall_inner_eq fun v ↦ ?_
  have hfc : (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = Function.const _ c := rfl
  rw [← fderiv_apply_eq_inner_gradient, hfc]
  simp

end PrivateHelpers

/-! ### Inverse-weighted control norm, running Hamiltonian, and HJB–Pontryagin operators -/

section Definitions

variable {dx du : ℕ}

/-- Inverse-weighted squared Euclidean norm $\|u\|_R^2 := \langle u, R^{-1} u \rangle$ on
$\mathbb{R}^{d_u}$ for a weight matrix $R \in \mathbb{R}^{d_u \times d_u}$. -/
noncomputable def invWeightedNormSq (R : Matrix (Fin du) (Fin du) ℝ)
    (u : EuclideanSpace ℝ (Fin du)) : ℝ :=
  ⟪u, EuclideanGeometry.matVecMul R⁻¹ u⟫

lemma invWeightedNormSq_def (R : Matrix (Fin du) (Fin du) ℝ) (u : EuclideanSpace ℝ (Fin du)) :
    invWeightedNormSq R u = ⟪u, EuclideanGeometry.matVecMul R⁻¹ u⟫ := rfl

@[simp, grind =]
lemma invWeightedNormSq_apply (R : Matrix (Fin du) (Fin du) ℝ) (u : EuclideanSpace ℝ (Fin du)) :
    invWeightedNormSq R u = ∑ i : Fin du, u i * ∑ j : Fin du, R⁻¹ i j * u j := by
  rw [invWeightedNormSq_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanGeometry.matVecMul_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Control-affine running Hamiltonian
$\mathcal{K}(x, p, u) := \langle G(x) u, p \rangle + \frac{1}{2}\|u\|_R^2$ for control gain
$G \colon \mathbb{R}^{d_x} \to \mathbb{R}^{d_x \times d_u}$ and weight
$R \in \mathbb{R}^{d_u \times d_u}$. -/
noncomputable def controlAffineHamiltonian
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : Matrix (Fin du) (Fin du) ℝ) (x p : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) : ℝ :=
  ⟪Matrix.toEuclideanLin (𝕜 := ℝ) (G x) u, p⟫ + (1 / 2 : ℝ) * invWeightedNormSq R u

lemma controlAffineHamiltonian_def
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : Matrix (Fin du) (Fin du) ℝ) (x p : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) :
    controlAffineHamiltonian G R x p u =
      ⟪Matrix.toEuclideanLin (𝕜 := ℝ) (G x) u, p⟫ + (1 / 2 : ℝ) * invWeightedNormSq R u := rfl

@[simp, grind =]
lemma controlAffineHamiltonian_apply
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : Matrix (Fin du) (Fin du) ℝ) (x p : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) :
    controlAffineHamiltonian G R x p u =
      (∑ i : Fin dx, (∑ j : Fin du, G x i j * u j) * p i) +
        2⁻¹ * ∑ i : Fin du, u i * ∑ j : Fin du, R⁻¹ i j * u j := by
  rw [controlAffineHamiltonian_def, PiLp.inner_apply, invWeightedNormSq_apply, one_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]
  exact congrArg (· * p i) (rectMatVecMul_apply (G x) u i)

/-- Linear costate feedback law $u^*(x, p) := -R G(x)^\top p \in \mathbb{R}^{d_u}$ minimizing the
control-affine running Hamiltonian $\mathcal{K}(x, p, \cdot)$. -/
noncomputable def optimalFeedbackControl
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : Matrix (Fin du) (Fin du) ℝ) (x p : EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin du) :=
  -Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G x)ᵀ) p

lemma optimalFeedbackControl_def
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : Matrix (Fin du) (Fin du) ℝ) (x p : EuclideanSpace ℝ (Fin dx)) :
    optimalFeedbackControl G R x p = -Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G x)ᵀ) p := rfl

@[simp, grind =]
lemma optimalFeedbackControl_apply
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : Matrix (Fin du) (Fin du) ℝ) (x p : EuclideanSpace ℝ (Fin dx)) (i : Fin du) :
    optimalFeedbackControl G R x p i = -∑ j : Fin dx, (R * (G x)ᵀ) i j * p j := by
  rw [optimalFeedbackControl_def, PiLp.neg_apply]
  exact congrArg Neg.neg (rectMatVecMul_apply (R * (G x)ᵀ) p i)

/-- Classical Hamilton–Jacobi–Bellman spatial operator
$$\mathcal{F}_{\mathrm{HJB}}(\varphi)(x)
  := q(x) + \langle b(x), \nabla \varphi(x) \rangle
     - \frac{1}{2}\|R G(x)^\top \nabla \varphi(x)\|_R^2
     + \frac{1}{2}\,\mathrm{tr}\bigl(S^\top D^2 \varphi(x)\bigr).$$ -/
noncomputable def classicalHjbSpatialOp
    (q : EuclideanSpace ℝ (Fin dx) → ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : Matrix (Fin du) (Fin du) ℝ)
    (S : Matrix (Fin dx) (Fin dx) ℝ)
    (φ : EuclideanSpace ℝ (Fin dx) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  q x + ⟪b x, gradient φ x⟫ -
    (1 / 2 : ℝ) * invWeightedNormSq R
      (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G x)ᵀ) (gradient φ x)) +
    (1 / 2 : ℝ) * (Sᵀ * EuclideanGeometry.euclideanHessian φ x).trace

lemma classicalHjbSpatialOp_def
    (q : EuclideanSpace ℝ (Fin dx) → ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : Matrix (Fin du) (Fin du) ℝ)
    (S : Matrix (Fin dx) (Fin dx) ℝ)
    (φ : EuclideanSpace ℝ (Fin dx) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    classicalHjbSpatialOp q b G R S φ x =
      q x + ⟪b x, gradient φ x⟫ -
        (1 / 2 : ℝ) * invWeightedNormSq R
          (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G x)ᵀ) (gradient φ x)) +
        (1 / 2 : ℝ) * (Sᵀ * EuclideanGeometry.euclideanHessian φ x).trace := rfl

/-- Predicate asserting that $v \colon \mathbb{R} \times \mathbb{R}^{d_x} \to \mathbb{R}$ is a
classical HJB solution on $[0, T] \times \mathbb{R}^{d_x}$ with terminal datum $f$: $v$ is
jointly continuous on $[0, T] \times \mathbb{R}^{d_x}$, $C^2$ in $x$ and differentiable in $t$ on
$(0, T) \times \mathbb{R}^{d_x}$, satisfies
$\partial_t v_t(x) + \mathcal{F}_{\mathrm{HJB}, t}(v_t)(x) = 0$ on $(0, T) \times \mathbb{R}^{d_x}$,
and satisfies $v_T(x) = f(x)$ for all $x \in \mathbb{R}^{d_x}$. -/
def IsClassicalHjbSolution
    (q : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : ℝ → EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : ℝ → Matrix (Fin du) (Fin du) ℝ)
    (S : ℝ → Matrix (Fin dx) (Fin dx) ℝ)
    (f : EuclideanSpace ℝ (Fin dx) → ℝ)
    (T : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      deriv (fun s ↦ v s x) t + classicalHjbSpatialOp (q t) (b t) (G t) (R t) (S t) (v t) x = 0) ∧
    (∀ x, v T x = f x)

lemma isClassicalHjbSolution_def
    (q : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : ℝ → EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : ℝ → Matrix (Fin du) (Fin du) ℝ)
    (S : ℝ → Matrix (Fin dx) (Fin dx) ℝ)
    (f : EuclideanSpace ℝ (Fin dx) → ℝ)
    (T : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ) :
    IsClassicalHjbSolution q b G R S f T v =
      (ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) ∧
        (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x) ∧
        (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t) ∧
        (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
          deriv (fun s ↦ v s x) t +
            classicalHjbSpatialOp (q t) (b t) (G t) (R t) (S t) (v t) x = 0) ∧
        (∀ x, v T x = f x)) := rfl

@[simp, grind =]
lemma isClassicalHjbSolution_iff
    {q : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : ℝ → EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {R : ℝ → Matrix (Fin du) (Fin du) ℝ}
    {S : ℝ → Matrix (Fin dx) (Fin dx) ℝ}
    {f : EuclideanSpace ℝ (Fin dx) → ℝ}
    {T : ℝ} {v : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ} :
    IsClassicalHjbSolution q b G R S f T v ↔
      ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) ∧
        (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x) ∧
        (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t) ∧
        (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
          deriv (fun s ↦ v s x) t +
            classicalHjbSpatialOp (q t) (b t) (G t) (R t) (S t) (v t) x = 0) ∧
        (∀ x, v T x = f x) := Iff.rfl

/-- Reverse-time differentiated HJB (Pontryagin) PDE spatial operator acting on a vector field
$y \colon \mathbb{R}^{d_x} \to \mathbb{R}^{d_x}$:
$$\mathcal{F}_{\mathrm{PMP}}(y)(x)
  := \nabla q(x) + Db(x)^\top y(x) + Dy(x)^\top b(x)
     - \frac{1}{2}\Bigl(\nabla_z \|R G(z)^\top p\|_R^2\Bigr)\Big|_{z = x,\, p = y(x)}
     - Dy(x)^\top G(x) R G(x)^\top y(x) + \frac{1}{2}\,\Delta_S y(x),$$
where $(\Delta_S y(x))_k := \mathrm{tr}(S^\top D^2 y_k(x))$. -/
noncomputable def pontryaginPdeSpatialOp
    (q : EuclideanSpace ℝ (Fin dx) → ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : Matrix (Fin du) (Fin du) ℝ)
    (S : Matrix (Fin dx) (Fin dx) ℝ)
    (y : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (x : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  gradient q x +
    ContinuousLinearMap.adjoint (fderiv ℝ b x) (y x) +
    ContinuousLinearMap.adjoint (fderiv ℝ y x) (b x) -
    (1 / 2 : ℝ) • gradient
      (fun z ↦ invWeightedNormSq R (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) (y x))) x -
    ContinuousLinearMap.adjoint (fderiv ℝ y x)
      (EuclideanGeometry.matVecMul (G x * R * (G x)ᵀ) (y x)) +
    (1 / 2 : ℝ) • WithLp.toLp 2
      (fun k : Fin dx ↦ (Sᵀ * EuclideanGeometry.euclideanHessian (fun z ↦ y z k) x).trace)

lemma pontryaginPdeSpatialOp_def
    (q : EuclideanSpace ℝ (Fin dx) → ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : Matrix (Fin du) (Fin du) ℝ)
    (S : Matrix (Fin dx) (Fin dx) ℝ)
    (y : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (x : EuclideanSpace ℝ (Fin dx)) :
    pontryaginPdeSpatialOp q b G R S y x =
      gradient q x +
        ContinuousLinearMap.adjoint (fderiv ℝ b x) (y x) +
        ContinuousLinearMap.adjoint (fderiv ℝ y x) (b x) -
        (1 / 2 : ℝ) • gradient
          (fun z ↦ invWeightedNormSq R (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) (y x))) x -
        ContinuousLinearMap.adjoint (fderiv ℝ y x)
          (EuclideanGeometry.matVecMul (G x * R * (G x)ᵀ) (y x)) +
        (1 / 2 : ℝ) • WithLp.toLp 2
          (fun k : Fin dx ↦
            (Sᵀ * EuclideanGeometry.euclideanHessian (fun z ↦ y z k) x).trace) := rfl

/-- Predicate asserting that $y \colon \mathbb{R} \times \mathbb{R}^{d_x} \to \mathbb{R}^{d_x}$
solves the reverse-time Pontryagin PDE on $[0, T] \times \mathbb{R}^{d_x}$ with terminal datum
$y_T = \nabla f$. -/
def IsPontryaginPdeSolution
    (q : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : ℝ → EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : ℝ → Matrix (Fin du) (Fin du) ℝ)
    (S : ℝ → Matrix (Fin dx) (Fin dx) ℝ)
    (f : EuclideanSpace ℝ (Fin dx) → ℝ)
    (T : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)) : Prop :=
  (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (y t) x) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ y s x) t) ∧
    (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      deriv (fun s ↦ y s x) t + pontryaginPdeSpatialOp (q t) (b t) (G t) (R t) (S t) (y t) x = 0) ∧
    (∀ x, y T x = gradient f x)

lemma isPontryaginPdeSolution_def
    (q : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : ℝ → EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (R : ℝ → Matrix (Fin du) (Fin du) ℝ)
    (S : ℝ → Matrix (Fin dx) (Fin dx) ℝ)
    (f : EuclideanSpace ℝ (Fin dx) → ℝ)
    (T : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)) :
    IsPontryaginPdeSolution q b G R S f T y =
      ((∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (y t) x) ∧
        (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ y s x) t) ∧
        (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
          deriv (fun s ↦ y s x) t +
            pontryaginPdeSpatialOp (q t) (b t) (G t) (R t) (S t) (y t) x = 0) ∧
        (∀ x, y T x = gradient f x)) := rfl

@[simp, grind =]
lemma isPontryaginPdeSolution_iff
    {q : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : ℝ → EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {R : ℝ → Matrix (Fin du) (Fin du) ℝ}
    {S : ℝ → Matrix (Fin dx) (Fin dx) ℝ}
    {f : EuclideanSpace ℝ (Fin dx) → ℝ}
    {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)} :
    IsPontryaginPdeSolution q b G R S f T y ↔
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (y t) x) ∧
        (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ y s x) t) ∧
        (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
          deriv (fun s ↦ y s x) t +
            pontryaginPdeSpatialOp (q t) (b t) (G t) (R t) (S t) (y t) x = 0) ∧
        (∀ x, y T x = gradient f x) := Iff.rfl

end Definitions

/-! ### Definiteness, completion of squares, and Hamiltonian gradient chain rule -/

section DefinitenessAndHamiltonian

variable {dx du : ℕ}

private lemma invWeightedNormSq_eq_dotProduct (R : Matrix (Fin du) (Fin du) ℝ)
    (u : EuclideanSpace ℝ (Fin du)) :
    invWeightedNormSq R u = u.ofLp ⬝ᵥ (R⁻¹ *ᵥ u.ofLp) := by
  rw [invWeightedNormSq_apply]
  simp only [dotProduct, Matrix.mulVec]

/-- When $R$ is symmetric positive definite, $\|u\|_R^2 \ge 0$ for every
$u \in \mathbb{R}^{d_u}$. -/
theorem invWeightedNormSq_nonneg {R : Matrix (Fin du) (Fin du) ℝ} (hR : R.PosDef)
    (u : EuclideanSpace ℝ (Fin du)) : 0 ≤ invWeightedNormSq R u := by
  rw [invWeightedNormSq_eq_dotProduct]
  exact hR.inv.posSemidef.dotProduct_mulVec_nonneg u.ofLp

/-- When $R$ is symmetric positive definite and $u \ne 0$, $\|u\|_R^2 > 0$. -/
theorem invWeightedNormSq_pos {R : Matrix (Fin du) (Fin du) ℝ} (hR : R.PosDef)
    {u : EuclideanSpace ℝ (Fin du)} (hu : u ≠ 0) : 0 < invWeightedNormSq R u := by
  rw [invWeightedNormSq_eq_dotProduct]
  have hof : u.ofLp ≠ 0 := fun h ↦ hu (WithLp.ofLp_injective _ h)
  have hinv_pos : (R⁻¹).PosDef := hR.inv
  convert hinv_pos.dotProduct_mulVec_pos hof

/-- When $R$ is symmetric positive definite, $\|u\|_R^2 = 0$ if and only if $u = 0$. -/
theorem invWeightedNormSq_eq_zero_iff {R : Matrix (Fin du) (Fin du) ℝ} (hR : R.PosDef)
    (u : EuclideanSpace ℝ (Fin du)) : invWeightedNormSq R u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hu
  exact (invWeightedNormSq_pos hR hu).ne' h

/-- Dual quadratic identity $\|R G(x)^\top p\|_R^2 = \langle p, G(x) R G(x)^\top p \rangle$ for
invertible $R$. -/
theorem invWeightedNormSq_mul_transpose_gradient
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    {R : Matrix (Fin du) (Fin du) ℝ} (hR_unit : IsUnit R.det)
    (x p : EuclideanSpace ℝ (Fin dx)) :
    invWeightedNormSq R (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G x)ᵀ) p) =
      ⟪p, EuclideanGeometry.matVecMul (G x * R * (G x)ᵀ) p⟫ := by
  rw [invWeightedNormSq_def]
  change ⟪rectMatVecMul (R * (G x)ᵀ) p,
    EuclideanGeometry.matVecMul R⁻¹ (rectMatVecMul (R * (G x)ᵀ) p)⟫ = _
  rw [matVecMul_rectMatVecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR_unit,
    Matrix.one_mul, real_inner_comm, inner_rectMatVecMul_left, Matrix.transpose_transpose,
    rectMatVecMul_rectMatVecMul, ← Matrix.mul_assoc, rectMatVecMul_sq_eq]

/-- Completion-of-squares factorization of the control-affine running Hamiltonian:
$$\mathcal{K}(x, p, u)
  = -\frac{1}{2}\|R G(x)^\top p\|_R^2 + \frac{1}{2}\|u - u^*(x, p)\|_R^2.$$ -/
theorem controlAffineHamiltonian_eq_completion_of_squares
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    {R : Matrix (Fin du) (Fin du) ℝ} (hR_symm : R.IsSymm) (hR_unit : IsUnit R.det)
    (x p : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    controlAffineHamiltonian G R x p u =
      -(1 / 2 : ℝ) *
          invWeightedNormSq R (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G x)ᵀ) p) +
        (1 / 2 : ℝ) * invWeightedNormSq R (u - optimalFeedbackControl G R x p) := by
  set w : EuclideanSpace ℝ (Fin du) := rectMatVecMul (R * (G x)ᵀ) p
  have hopt : optimalFeedbackControl G R x p = -w := rfl
  have hRinv_symm : R⁻¹.IsSymm := hR_symm.inv
  have hRinv_w : EuclideanGeometry.matVecMul R⁻¹ w = rectMatVecMul (G x)ᵀ p := by
    rw [matVecMul_rectMatVecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR_unit,
      Matrix.one_mul]
  have hsym_wu :
      ⟪w, EuclideanGeometry.matVecMul R⁻¹ u⟫ = ⟪u, EuclideanGeometry.matVecMul R⁻¹ w⟫ := by
    rw [← real_inner_comm w (EuclideanGeometry.matVecMul R⁻¹ u),
      EuclideanGeometry.inner_matVecMul_of_isSymm hRinv_symm u w]
  have hquad :
      invWeightedNormSq R (u - optimalFeedbackControl G R x p) =
        invWeightedNormSq R u + 2 * ⟪rectMatVecMul (G x) u, p⟫ + invWeightedNormSq R w := by
    rw [hopt, sub_neg_eq_add, invWeightedNormSq_def, invWeightedNormSq_def, invWeightedNormSq_def,
      EuclideanGeometry.matVecMul_add, inner_add_left, inner_add_right, inner_add_right,
      hsym_wu, hRinv_w, ← inner_rectMatVecMul_left (G x) u p]
    ring
  rw [controlAffineHamiltonian_def, hquad]
  change ⟪rectMatVecMul (G x) u, p⟫ + (1 / 2 : ℝ) * invWeightedNormSq R u =
    -(1 / 2 : ℝ) * invWeightedNormSq R w +
      (1 / 2 : ℝ) * (invWeightedNormSq R u + 2 * ⟪rectMatVecMul (G x) u, p⟫ +
        invWeightedNormSq R w)
  ring

/-- Global optimality of the linear costate feedback law $u^*(x, p) = -R G(x)^\top p$ when
$R$ is symmetric positive definite. -/
theorem controlAffineHamiltonian_optimalFeedbackControl_le
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    {R : Matrix (Fin du) (Fin du) ℝ} (hR : R.PosDef)
    (x p : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    controlAffineHamiltonian G R x p (optimalFeedbackControl G R x p) ≤
      controlAffineHamiltonian G R x p u := by
  have hR_symm : R.IsSymm := hR.isHermitian.isSymm
  have hR_unit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hopt_zero :
      invWeightedNormSq R
        (optimalFeedbackControl G R x p - optimalFeedbackControl G R x p) = 0 := by
    simp
  rw [controlAffineHamiltonian_eq_completion_of_squares G hR_symm hR_unit x p,
    controlAffineHamiltonian_eq_completion_of_squares G hR_symm hR_unit x p u,
    hopt_zero, mul_zero, add_zero]
  have hnonneg : 0 ≤ invWeightedNormSq R (u - optimalFeedbackControl G R x p) :=
    invWeightedNormSq_nonneg hR _
  linarith

/-- Uniqueness of the global minimizer $u^*(x, p)$ when $R$ is symmetric positive definite. -/
theorem controlAffineHamiltonian_eq_optimalFeedbackControl_iff
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    {R : Matrix (Fin du) (Fin du) ℝ} (hR : R.PosDef)
    (x p : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    controlAffineHamiltonian G R x p u =
        controlAffineHamiltonian G R x p (optimalFeedbackControl G R x p) ↔
      u = optimalFeedbackControl G R x p := by
  have hR_symm : R.IsSymm := hR.isHermitian.isSymm
  have hR_unit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hopt_zero :
      invWeightedNormSq R
        (optimalFeedbackControl G R x p - optimalFeedbackControl G R x p) = 0 := by
    simp
  rw [controlAffineHamiltonian_eq_completion_of_squares G hR_symm hR_unit x p u,
    controlAffineHamiltonian_eq_completion_of_squares G hR_symm hR_unit x p,
    hopt_zero, mul_zero, add_zero, add_eq_left, mul_eq_zero, invWeightedNormSq_eq_zero_iff hR,
    sub_eq_zero]
  norm_num

private noncomputable def matToClm (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ({ toFun := fun A ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A
     map_add' := fun A B ↦ map_add (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) A B
     map_smul' := fun c A ↦ map_smul (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) c A } :
      Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).toContinuousLinearMap

private lemma differentiableAt_matEntry {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin dx) → Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin dx)} (hA : DifferentiableAt ℝ A x) (i : Fin m) (j : Fin n) :
    DifferentiableAt ℝ (fun z ↦ A z i j) x :=
  (differentiableAt_pi.mp (differentiableAt_pi.mp hA i)) j

private lemma differentiableAt_matMul {m n k : ℕ}
    {A : EuclideanSpace ℝ (Fin dx) → Matrix (Fin m) (Fin n) ℝ}
    {B : EuclideanSpace ℝ (Fin dx) → Matrix (Fin n) (Fin k) ℝ}
    {x : EuclideanSpace ℝ (Fin dx)}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun z ↦ A z * B z) x := by
  refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
  have hsum : ∀ s : Finset (Fin n),
      DifferentiableAt ℝ (fun z ↦ ∑ l ∈ s, A z i l * B z l j) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [differentiableAt_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((differentiableAt_matEntry hA i a).mul (differentiableAt_matEntry hB a j)).add ih
  exact hsum Finset.univ

private lemma differentiableAt_matTranspose {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin dx) → Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin dx)} (hA : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun z ↦ (A z)ᵀ) x :=
  differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦
    differentiableAt_matEntry hA j i

private lemma differentiableAt_quad_matVecMul {d : ℕ}
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hM : DifferentiableAt ℝ M x) (hy : DifferentiableAt ℝ y x) :
    DifferentiableAt ℝ (fun z ↦ ⟪y z, EuclideanGeometry.matVecMul (M z) (y z)⟫) x := by
  have hMv : DifferentiableAt ℝ (fun z ↦ EuclideanGeometry.matVecMul (M z) (y z)) x :=
    ((matToClm d).differentiableAt.comp x hM).clm_apply hy
  exact hy.inner ℝ hMv

/-- Spatial gradient chain rule for $\|R G(z)^\top \nabla \varphi(z)\|_R^2$:
$$\nabla_z \bigl(\|R G(z)^\top \nabla \varphi(z)\|_R^2\bigr)\Big|_{z = x}
  = \Bigl(\nabla_z \|R G(z)^\top p\|_R^2\Bigr)\Big|_{z = x,\, p = \nabla \varphi(x)}
    + 2\,D^2 \varphi(x)\,G(x) R G(x)^\top \nabla \varphi(x).$$ -/
theorem gradient_invWeightedNormSq_chain_rule
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {R : Matrix (Fin du) (Fin du) ℝ} (hR_symm : R.IsSymm) (hR_unit : IsUnit R.det)
    {φ : EuclideanSpace ℝ (Fin dx) → ℝ} {x : EuclideanSpace ℝ (Fin dx)}
    (hG : DifferentiableAt ℝ G x) (hφ : ContDiffAt ℝ 2 φ x) :
    gradient
        (fun z ↦ invWeightedNormSq R
          (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) (gradient φ z))) x =
      gradient
        (fun z ↦ invWeightedNormSq R
          (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) (gradient φ x))) x +
        (2 : ℝ) • EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian φ x)
          (EuclideanGeometry.matVecMul (G x * R * (G x)ᵀ) (gradient φ x)) := by
  let M : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin dx) ℝ := fun z ↦ G z * R * (G z)ᵀ
  let p₀ : EuclideanSpace ℝ (Fin dx) := gradient φ x
  have hM : DifferentiableAt ℝ M x :=
    differentiableAt_matMul (differentiableAt_matMul hG (differentiableAt_const R))
      (differentiableAt_matTranspose hG)
  have hp : DifferentiableAt ℝ (gradient φ) x := differentiableAt_gradient_of_two hφ
  have hMsymm : (M x).IsSymm := by
    dsimp only [M, Matrix.IsSymm]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hR_symm.eq,
      Matrix.mul_assoc]
  have heq_full :
      (fun z ↦ invWeightedNormSq R (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) (gradient φ z))) =
      (fun z ↦ ⟪gradient φ z, EuclideanGeometry.matVecMul (M z) (gradient φ z)⟫) :=
    funext fun z ↦ invWeightedNormSq_mul_transpose_gradient G hR_unit z _
  have heq_frozen :
      (fun z ↦ invWeightedNormSq R (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) p₀)) =
      (fun z ↦ ⟪p₀, EuclideanGeometry.matVecMul (M z) p₀⟫) :=
    funext fun z ↦ invWeightedNormSq_mul_transpose_gradient G hR_unit z p₀
  rw [heq_full, heq_frozen]
  have hdiff_full := differentiableAt_quad_matVecMul hM hp
  have hdiff_frozen := differentiableAt_quad_matVecMul hM (differentiableAt_const p₀)
  refine gradient_eq_of_forall_inner_eq fun v ↦ ?_
  rw [← fderiv_apply_eq_inner_gradient, inner_add_left,
    ← fderiv_apply_eq_inner_gradient, real_inner_smul_left]
  have hL_apply : ∀ (A : Matrix (Fin dx) (Fin dx) ℝ) (w : EuclideanSpace ℝ (Fin dx)),
      matToClm dx A w = EuclideanGeometry.matVecMul A w := fun _ _ ↦ rfl
  have hclm_full :
      HasFDerivAt (fun z ↦ EuclideanGeometry.matVecMul (M z) (gradient φ z))
        ((matToClm dx (M x)).comp (fderiv ℝ (gradient φ) x) +
          ((matToClm dx).comp (fderiv ℝ M x)).flip p₀) x := by
    have h1 : HasFDerivAt (fun z ↦ matToClm dx (M z)) ((matToClm dx).comp (fderiv ℝ M x)) x :=
      (matToClm dx).hasFDerivAt.comp x hM.hasFDerivAt
    simpa only [hL_apply] using h1.clm_apply hp.hasFDerivAt
  have hclm_frozen :
      HasFDerivAt (fun z ↦ EuclideanGeometry.matVecMul (M z) p₀)
        ((matToClm dx (M x)).comp (0 : EuclideanSpace ℝ (Fin dx) →L[ℝ] EuclideanSpace ℝ (Fin dx)) +
          ((matToClm dx).comp (fderiv ℝ M x)).flip p₀) x := by
    have h1 : HasFDerivAt (fun z ↦ matToClm dx (M z)) ((matToClm dx).comp (fderiv ℝ M x)) x :=
      (matToClm dx).hasFDerivAt.comp x hM.hasFDerivAt
    simpa only [hL_apply] using h1.clm_apply (hasFDerivAt_const p₀ x)
  rw [(hp.hasFDerivAt.inner ℝ hclm_full).fderiv,
    ((hasFDerivAt_const p₀ x).inner ℝ hclm_frozen).fderiv]
  simp only [fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, inner_zero_left, hL_apply]
  rw [EuclideanGeometry.fderiv_gradient_eq_matVecMul_euclideanHessian hp v]
  change ⟪p₀, EuclideanGeometry.matVecMul (M x)
      (EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian φ x) v) +
      EuclideanGeometry.matVecMul (fderiv ℝ M x v) p₀⟫ +
    ⟪EuclideanGeometry.euclideanHessian φ x |> fun H ↦ EuclideanGeometry.matVecMul H v,
      EuclideanGeometry.matVecMul (M x) p₀⟫ = _
  rw [inner_add_right, ← EuclideanGeometry.inner_matVecMul_of_isSymm hMsymm p₀
      (EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian φ x) v),
    real_inner_comm (EuclideanGeometry.matVecMul (M x) p₀),
    EuclideanGeometry.inner_matVecMul_of_isSymm
      (EuclideanGeometry.euclideanHessian_isSymm hφ)
      (EuclideanGeometry.matVecMul (G x * R * (G x)ᵀ) (gradient φ x)) v]
  have h0 : EuclideanGeometry.matVecMul (M x) 0 = 0 := by ext i; simp
  rw [h0, zero_add]
  dsimp only [M, p₀]
  ring

end DefinitenessAndHamiltonian

/-! ### Differentiated HJB gradient identity and two-way HJB–Pontryagin bridge -/

section HjbPontryaginBridge

variable {dx du : ℕ}

private lemma contDiffAt_gradient_of_three {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 3 φ x) :
    ContDiffAt ℝ 2 (gradient φ) x :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry
    |>.toContinuousLinearMap).contDiff.contDiffAt.comp x
    (hφ.fderiv_right (m := 2) (by norm_num))

private lemma differentiableAt_euclideanHessian_entry {φ : EuclideanSpace ℝ (Fin dx) → ℝ}
    {x : EuclideanSpace ℝ (Fin dx)} (hφ : ContDiffAt ℝ 3 φ x) (i j : Fin dx) :
    DifferentiableAt ℝ (fun z ↦ EuclideanGeometry.euclideanHessian φ z i j) x := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hφ.contDiffOn (by decide : (3 : WithTop ℕ∞) ≤ 3) (by simp)
  obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hU_nhds
  have hcd3 : ContDiffOn ℝ 3 φ V := hU_cd.mono hV_sub
  have hcd1_fderiv2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ φ)) V :=
    (hcd3.fderiv_of_isOpen hV_open (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3)).fderiv_of_isOpen
      hV_open (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdiff_entry :
      DifferentiableAt ℝ
        (fun z ↦ fderiv ℝ (fderiv ℝ φ) z (EuclideanGeometry.stdBasisVec j)
          (EuclideanGeometry.stdBasisVec i)) x :=
    (((hcd1_fderiv2 x hxV).contDiffAt (hV_open.mem_nhds hxV)).differentiableAt one_ne_zero
      |>.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have hev : (fun z ↦ EuclideanGeometry.euclideanHessian φ z i j) =ᶠ[𝓝 x]
      (fun z ↦ fderiv ℝ (fderiv ℝ φ) z (EuclideanGeometry.stdBasisVec j)
        (EuclideanGeometry.stdBasisVec i)) := by
    filter_upwards [hV_open.mem_nhds hxV] with z hz
    have hgz := differentiableAt_gradient_of_two
      ((hcd3 z hz).contDiffAt (hV_open.mem_nhds hz) |>.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3))
    exact EuclideanGeometry.euclideanHessian_apply_eq_fderiv_fderiv hgz i j
  exact hdiff_entry.congr_of_eventuallyEq hev

private lemma fderiv_euclideanHessian_entry_symm {φ : EuclideanSpace ℝ (Fin dx) → ℝ}
    {x : EuclideanSpace ℝ (Fin dx)} (hφ : ContDiffAt ℝ 3 φ x) (i j k : Fin dx) :
    fderiv ℝ (fun z ↦ EuclideanGeometry.euclideanHessian φ z i j) x
        (EuclideanGeometry.stdBasisVec k) =
      EuclideanGeometry.euclideanHessian (fun z ↦ gradient φ z k) x i j := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hφ.contDiffOn (by decide : (3 : WithTop ℕ∞) ≤ 3) (by simp)
  obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hU_nhds
  have hcd3 : ContDiffOn ℝ 3 φ V := hU_cd.mono hV_sub
  have hcd2_fderiv : ContDiffOn ℝ 2 (fderiv ℝ φ) V :=
    hcd3.fderiv_of_isOpen hV_open (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hcd1_fderiv2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ φ)) V :=
    hcd2_fderiv.fderiv_of_isOpen hV_open (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) x :=
    ((hcd1_fderiv2 x hxV).contDiffAt (hV_open.mem_nhds hxV)).differentiableAt one_ne_zero
  set T := fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x
  have hstep_lhs :
      fderiv ℝ (fun z ↦ EuclideanGeometry.euclideanHessian φ z i j) x
          (EuclideanGeometry.stdBasisVec k) =
        T (EuclideanGeometry.stdBasisVec k) (EuclideanGeometry.stdBasisVec j)
          (EuclideanGeometry.stdBasisVec i) := by
    have hev : (fun z ↦ EuclideanGeometry.euclideanHessian φ z i j) =ᶠ[𝓝 x]
        (fun z ↦ fderiv ℝ (fderiv ℝ φ) z (EuclideanGeometry.stdBasisVec j)
          (EuclideanGeometry.stdBasisVec i)) := by
      filter_upwards [hV_open.mem_nhds hxV] with z hz
      have hgz := differentiableAt_gradient_of_two
        ((hcd3 z hz).contDiffAt (hV_open.mem_nhds hz) |>.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3))
      exact EuclideanGeometry.euclideanHessian_apply_eq_fderiv_fderiv hgz i j
    rw [hev.fderiv_eq,
      ((hdiff2.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).clm_apply
        (hasFDerivAt_const _ x)).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add]
    rfl
  have hstep_rhs :
      EuclideanGeometry.euclideanHessian (fun z ↦ gradient φ z k) x i j =
        T (EuclideanGeometry.stdBasisVec j) (EuclideanGeometry.stdBasisVec i)
          (EuclideanGeometry.stdBasisVec k) := by
    have hcoord_cd2 : ContDiffAt ℝ 2 (fun z ↦ gradient φ z k) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin dx ↦ ℝ) k).contDiff.contDiffAt.comp x
        (contDiffAt_gradient_of_three hφ)
    rw [EuclideanGeometry.euclideanHessian_apply_eq_fderiv_fderiv
      (differentiableAt_gradient_of_two hcoord_cd2) i j]
    have hev_f1 : fderiv ℝ (fun z ↦ gradient φ z k) =ᶠ[𝓝 x]
        (fun z ↦ (fderiv ℝ (fderiv ℝ φ) z).flip (EuclideanGeometry.stdBasisVec k)) := by
      filter_upwards [hV_open.mem_nhds hxV] with z hz
      have hdz : DifferentiableAt ℝ (fderiv ℝ φ) z :=
        ((hcd2_fderiv z hz).contDiffAt (hV_open.mem_nhds hz)).differentiableAt
          (by decide : (2 : WithTop ℕ∞) ≠ 0)
      have hev_loc : (fun w ↦ gradient φ w k) =
          (fun w ↦ fderiv ℝ φ w (EuclideanGeometry.stdBasisVec k)) := funext fun w ↦ by
        rw [← EuclideanGeometry.inner_stdBasisVec_right, ← fderiv_apply_eq_inner_gradient]
      rw [hev_loc, (hdz.hasFDerivAt.clm_apply (hasFDerivAt_const _ z)).fderiv]
      ext w
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        zero_apply, map_zero, zero_add]
    let hflip_clm :
        (EuclideanSpace ℝ (Fin dx) →L[ℝ] EuclideanSpace ℝ (Fin dx) →L[ℝ] ℝ) →L[ℝ]
          EuclideanSpace ℝ (Fin dx) →L[ℝ] ℝ :=
      ({ toFun := fun B ↦ B.flip (EuclideanGeometry.stdBasisVec k)
         map_add' := fun B₁ B₂ ↦ by ext w; simp
         map_smul' := fun c B ↦ by ext w; simp } :
          (EuclideanSpace ℝ (Fin dx) →L[ℝ] EuclideanSpace ℝ (Fin dx) →L[ℝ] ℝ) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin dx) →L[ℝ] ℝ).toContinuousLinearMap
    have hflip_fd :
        HasFDerivAt (fun z ↦ (fderiv ℝ (fderiv ℝ φ) z).flip (EuclideanGeometry.stdBasisVec k))
          (hflip_clm.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x)) x :=
      hflip_clm.hasFDerivAt.comp x hdiff2.hasFDerivAt
    rw [hev_f1.fderiv_eq, hflip_fd.fderiv]
    dsimp only [hflip_clm, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, T]
  have hsym12 :
      T (EuclideanGeometry.stdBasisVec k) (EuclideanGeometry.stdBasisVec j) =
        T (EuclideanGeometry.stdBasisVec j) (EuclideanGeometry.stdBasisVec k) :=
    ((hcd2_fderiv x hxV).contDiffAt (hV_open.mem_nhds hxV)).isSymmSndFDerivAt
      (by norm_num) (EuclideanGeometry.stdBasisVec k)
      (EuclideanGeometry.stdBasisVec j)
  have hsym23 :
      T (EuclideanGeometry.stdBasisVec j) (EuclideanGeometry.stdBasisVec k)
          (EuclideanGeometry.stdBasisVec i) =
        T (EuclideanGeometry.stdBasisVec j) (EuclideanGeometry.stdBasisVec i)
          (EuclideanGeometry.stdBasisVec k) := by
    have hev_eq :
        (fun z ↦ fderiv ℝ (fderiv ℝ φ) z (EuclideanGeometry.stdBasisVec k)
          (EuclideanGeometry.stdBasisVec i)) =ᶠ[𝓝 x]
        (fun z ↦ fderiv ℝ (fderiv ℝ φ) z (EuclideanGeometry.stdBasisVec i)
          (EuclideanGeometry.stdBasisVec k)) := by
      filter_upwards [hV_open.mem_nhds hxV] with z hz
      exact ((hcd3 z hz).contDiffAt (hV_open.mem_nhds hz)).isSymmSndFDerivAt
        (by norm_num) (EuclideanGeometry.stdBasisVec k)
        (EuclideanGeometry.stdBasisVec i)
    have hfeq := hev_eq.fderiv_eq (𝕜 := ℝ)
    rw [((hdiff2.hasFDerivAt.clm_apply
          (hasFDerivAt_const (EuclideanGeometry.stdBasisVec k) x)).clm_apply
          (hasFDerivAt_const (EuclideanGeometry.stdBasisVec i) x)).fderiv,
        ((hdiff2.hasFDerivAt.clm_apply
          (hasFDerivAt_const (EuclideanGeometry.stdBasisVec i) x)).clm_apply
          (hasFDerivAt_const (EuclideanGeometry.stdBasisVec k) x)).fderiv] at hfeq
    have happ := DFunLike.congr_fun hfeq (EuclideanGeometry.stdBasisVec j)
    simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add] using happ
  rw [hstep_lhs, hstep_rhs, hsym12, hsym23]

private lemma differentiableAt_trace_hessian {φ : EuclideanSpace ℝ (Fin dx) → ℝ}
    {x : EuclideanSpace ℝ (Fin dx)} (hφ : ContDiffAt ℝ 3 φ x)
    (S : Matrix (Fin dx) (Fin dx) ℝ) :
    DifferentiableAt ℝ (fun z ↦ (Sᵀ * EuclideanGeometry.euclideanHessian φ z).trace) x := by
  have htr_eq :
      (fun z ↦ (Sᵀ * EuclideanGeometry.euclideanHessian φ z).trace) =
      (fun z ↦ ∑ i : Fin dx, ∑ j : Fin dx,
        S j i * EuclideanGeometry.euclideanHessian φ z j i) :=
    funext fun z ↦ by simp [Matrix.trace, Matrix.mul_apply]
  rw [htr_eq]
  have hsum_i : ∀ s : Finset (Fin dx),
      DifferentiableAt ℝ (fun z ↦ ∑ i ∈ s, ∑ j : Fin dx,
        S j i * EuclideanGeometry.euclideanHessian φ z j i) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [differentiableAt_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hsum_j : ∀ t : Finset (Fin dx),
          DifferentiableAt ℝ (fun z ↦ ∑ j ∈ t,
            S j a * EuclideanGeometry.euclideanHessian φ z j a) x := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [differentiableAt_const]
        | @insert b t hb ihj =>
          simp only [Finset.sum_insert hb]
          exact ((differentiableAt_euclideanHessian_entry hφ b a).const_mul (S b a)).add ihj
      exact (hsum_j Finset.univ).add ih
  exact hsum_i Finset.univ

private lemma differentiableAt_classicalHjbSpatialOp
    {q : EuclideanSpace ℝ (Fin dx) → ℝ}
    {b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {R : Matrix (Fin du) (Fin du) ℝ} (hR_unit : IsUnit R.det)
    (S : Matrix (Fin dx) (Fin dx) ℝ)
    {φ : EuclideanSpace ℝ (Fin dx) → ℝ} {x : EuclideanSpace ℝ (Fin dx)}
    (hq : DifferentiableAt ℝ q x) (hb : DifferentiableAt ℝ b x)
    (hG : DifferentiableAt ℝ G x) (hφ : ContDiffAt ℝ 3 φ x) :
    DifferentiableAt ℝ (classicalHjbSpatialOp q b G R S φ) x := by
  have hp : DifferentiableAt ℝ (gradient φ) x :=
    differentiableAt_gradient_of_two (hφ.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3))
  have hM : DifferentiableAt ℝ (fun z ↦ G z * R * (G z)ᵀ) x :=
    differentiableAt_matMul (differentiableAt_matMul hG (differentiableAt_const R))
      (differentiableAt_matTranspose hG)
  have hquad :
      (fun z ↦ invWeightedNormSq R (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) (gradient φ z))) =
      (fun z ↦ ⟪gradient φ z, EuclideanGeometry.matVecMul (G z * R * (G z)ᵀ) (gradient φ z)⟫) :=
    funext fun z ↦ invWeightedNormSq_mul_transpose_gradient G hR_unit z _
  have hdiff_quad :
      DifferentiableAt ℝ
        (fun z ↦ invWeightedNormSq R
          (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) (gradient φ z))) x := by
    rw [hquad]; exact differentiableAt_quad_matVecMul hM hp
  have hdiff_tr := differentiableAt_trace_hessian hφ S
  have hfn : classicalHjbSpatialOp q b G R S φ =
      fun z ↦ q z + ⟪b z, gradient φ z⟫ -
        (1 / 2 : ℝ) * invWeightedNormSq R
          (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) (gradient φ z)) +
        (1 / 2 : ℝ) * (Sᵀ * EuclideanGeometry.euclideanHessian φ z).trace := rfl
  rw [hfn]
  exact ((hq.add (hb.inner ℝ hp)).sub (hdiff_quad.const_mul (1 / 2 : ℝ))).add
    (hdiff_tr.const_mul (1 / 2 : ℝ))

/-- Exact spatial gradient identity $\nabla_x (\mathcal{F}_{\mathrm{HJB}}(\varphi)(x))
= \mathcal{F}_{\mathrm{PMP}}(\nabla \varphi)(x)$ for $C^1$ coefficients $(q, b, G)$, symmetric
invertible $R$, constant $S$, and $\varphi \in C^3$. -/
theorem gradient_classicalHjbSpatialOp_eq_pontryaginPdeSpatialOp
    {q : EuclideanSpace ℝ (Fin dx) → ℝ}
    {b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {R : Matrix (Fin du) (Fin du) ℝ} (hR_symm : R.IsSymm) (hR_unit : IsUnit R.det)
    (S : Matrix (Fin dx) (Fin dx) ℝ)
    {φ : EuclideanSpace ℝ (Fin dx) → ℝ} {x : EuclideanSpace ℝ (Fin dx)}
    (hq : DifferentiableAt ℝ q x) (hb : DifferentiableAt ℝ b x)
    (hG : DifferentiableAt ℝ G x) (hφ : ContDiffAt ℝ 3 φ x) :
    gradient (classicalHjbSpatialOp q b G R S φ) x =
      pontryaginPdeSpatialOp q b G R S (gradient φ) x := by
  have hφ2 : ContDiffAt ℝ 2 φ x := hφ.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
  have hp : DifferentiableAt ℝ (gradient φ) x := differentiableAt_gradient_of_two hφ2
  have hM : DifferentiableAt ℝ (fun z ↦ G z * R * (G z)ᵀ) x :=
    differentiableAt_matMul (differentiableAt_matMul hG (differentiableAt_const R))
      (differentiableAt_matTranspose hG)
  have hquad_eq :
      (fun z ↦ invWeightedNormSq R (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) (gradient φ z))) =
      (fun z ↦ ⟪gradient φ z, EuclideanGeometry.matVecMul (G z * R * (G z)ᵀ) (gradient φ z)⟫) :=
    funext fun z ↦ invWeightedNormSq_mul_transpose_gradient G hR_unit z _
  have hdiff_quad :
      DifferentiableAt ℝ
        (fun z ↦ invWeightedNormSq R
          (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) (gradient φ z))) x := by
    rw [hquad_eq]; exact differentiableAt_quad_matVecMul hM hp
  have htr_eq :
      (fun z ↦ (Sᵀ * EuclideanGeometry.euclideanHessian φ z).trace) =
      (fun z ↦ ∑ i : Fin dx, ∑ j : Fin dx,
        S j i * EuclideanGeometry.euclideanHessian φ z j i) :=
    funext fun z ↦ by simp [Matrix.trace, Matrix.mul_apply]
  have hdiff_tr := differentiableAt_trace_hessian hφ S
  have hfn : classicalHjbSpatialOp q b G R S φ =
      fun z ↦ q z + ⟪b z, gradient φ z⟫ -
        (1 / 2 : ℝ) * invWeightedNormSq R
          (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) (gradient φ z)) +
        (1 / 2 : ℝ) * (Sᵀ * EuclideanGeometry.euclideanHessian φ z).trace := rfl
  rw [hfn,
    gradient_add_at
      (f := fun z ↦ q z + ⟪b z, gradient φ z⟫ -
        (1 / 2 : ℝ) * invWeightedNormSq R
          (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) (gradient φ z)))
      (g := fun z ↦ (1 / 2 : ℝ) * (Sᵀ * EuclideanGeometry.euclideanHessian φ z).trace)
      ((hq.add (hb.inner ℝ hp)).sub (hdiff_quad.const_mul (1 / 2 : ℝ)))
      (hdiff_tr.const_mul (1 / 2 : ℝ)),
    gradient_sub_at
      (f := fun z ↦ q z + ⟪b z, gradient φ z⟫)
      (g := fun z ↦ (1 / 2 : ℝ) * invWeightedNormSq R
        (Matrix.toEuclideanLin (𝕜 := ℝ) (R * (G z)ᵀ) (gradient φ z)))
      (hq.add (hb.inner ℝ hp)) (hdiff_quad.const_mul (1 / 2 : ℝ)),
    gradient_add_at hq (hb.inner ℝ hp),
    gradient_const_mul_at (1 / 2 : ℝ) hdiff_quad,
    gradient_const_mul_at (1 / 2 : ℝ) hdiff_tr,
    gradient_invWeightedNormSq_chain_rule hR_symm hR_unit hG hφ2,
    pontryaginPdeSpatialOp_def]
  have hgrad_inner :
      gradient (fun z ↦ ⟪b z, gradient φ z⟫) x =
        ContinuousLinearMap.adjoint (fderiv ℝ b x) (gradient φ x) +
          ContinuousLinearMap.adjoint (fderiv ℝ (gradient φ) x) (b x) := by
    refine gradient_eq_of_forall_inner_eq fun v ↦ ?_
    rw [← fderiv_apply_eq_inner_gradient,
      (hb.hasFDerivAt.inner ℝ hp.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left]
    rw [real_inner_comm (gradient φ x), add_comm]
  have hadj_hess :
      EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian φ x)
          (EuclideanGeometry.matVecMul (G x * R * (G x)ᵀ) (gradient φ x)) =
        ContinuousLinearMap.adjoint (fderiv ℝ (gradient φ) x)
          (EuclideanGeometry.matVecMul (G x * R * (G x)ᵀ) (gradient φ x)) := by
    refine gradient_eq_of_forall_inner_eq fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left,
      EuclideanGeometry.fderiv_gradient_eq_matVecMul_euclideanHessian hp v,
      EuclideanGeometry.inner_matVecMul_of_isSymm (EuclideanGeometry.euclideanHessian_isSymm hφ2)]
  have hgrad_tr :
      gradient (fun z ↦ (Sᵀ * EuclideanGeometry.euclideanHessian φ z).trace) x =
        WithLp.toLp 2 (fun k : Fin dx ↦
          (Sᵀ * EuclideanGeometry.euclideanHessian (fun z ↦ gradient φ z k) x).trace) := by
    ext k
    rw [← EuclideanGeometry.inner_stdBasisVec_right,
      ← fderiv_apply_eq_inner_gradient, htr_eq,
      fderiv_fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_euclideanHessian_entry hφ j i).const_mul (S j i)]
    simp only [sum_apply, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_fun_sum fun j _ ↦
      (differentiableAt_euclideanHessian_entry hφ j i).const_mul (S j i)]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_const_mul (differentiableAt_euclideanHessian_entry hφ j i) (S j i),
      smul_apply, smul_eq_mul, fderiv_euclideanHessian_entry_symm hφ j i k]
    simp only [Matrix.transpose_apply]
  rw [hgrad_inner, hadj_hess, hgrad_tr]
  module

/-- **Forward HJB–Pontryagin bridge**: if $v$ is a classical HJB solution with $v_t \in C^3$ and
commuting space-time derivatives $\partial_t (\nabla v_t) = \nabla_x (\partial_t v_t)$, then
$y_t := \nabla v_t$ solves the reverse-time Pontryagin PDE with terminal datum $y_T = \nabla f$. -/
theorem IsClassicalHjbSolution.gradient_isPontryaginPdeSolution
    {q : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : ℝ → EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {R : ℝ → Matrix (Fin du) (Fin du) ℝ}
    {S : ℝ → Matrix (Fin dx) (Fin dx) ℝ}
    {f : EuclideanSpace ℝ (Fin dx) → ℝ} {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ}
    (hv : IsClassicalHjbSolution q b G R S f T v)
    (hq : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (q t) x)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (b t) x)
    (hG : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (G t) x)
    (hR_symm : ∀ ⦃t⦄, t ∈ Ioo 0 T → (R t).IsSymm)
    (hR_unit : ∀ ⦃t⦄, t ∈ Ioo 0 T → IsUnit (R t).det)
    (hv3 : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 3 (v t) x)
    (hv_grad_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      DifferentiableAt ℝ (fun s ↦ gradient (v s) x) t)
    (hv_tdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      DifferentiableAt ℝ (fun z ↦ deriv (fun s ↦ v s z) t) x)
    (hv_comm : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      deriv (fun s ↦ gradient (v s) x) t = gradient (fun z ↦ deriv (fun s ↦ v s z) t) x) :
    IsPontryaginPdeSolution q b G R S f T (fun t ↦ gradient (v t)) := by
  refine ⟨fun t ht x ↦ contDiffAt_gradient_of_three (hv3 ht x),
    hv_grad_diff, fun t ht x ↦ ?_, fun x ↦ ?_⟩
  · rw [hv_comm ht x,
      ← gradient_classicalHjbSpatialOp_eq_pontryaginPdeSpatialOp (hR_symm ht) (hR_unit ht) (S t)
        (hq ht x) (hb ht x) (hG ht x) (hv3 ht x),
      ← gradient_add_at (hv_tdiff ht x)
        (differentiableAt_classicalHjbSpatialOp (hR_unit ht) (S t)
          (hq ht x) (hb ht x) (hG ht x) (hv3 ht x))]
    have hzero :
        (fun z ↦ deriv (fun s ↦ v s z) t +
          classicalHjbSpatialOp (q t) (b t) (G t) (R t) (S t) (v t) z) =
        (fun _ ↦ (0 : ℝ)) := funext fun z ↦ hv.2.2.2.1 ht z
    rw [hzero, gradient_const_fn]
  · have hvT : v T = f := funext hv.2.2.2.2
    change gradient (v T) x = gradient f x
    rw [hvT]

private lemma hasDerivAt_integral_sub_right {r : ℝ → ℝ} {T c t : ℝ}
    (hr : ContinuousOn r (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ c + ∫ u in s..T, r u) (-r t) t := by
  have h0leT : 0 ≤ T := (ht.1.trans ht.2).le
  have hint : IntervalIntegrable r MeasureTheory.volume 0 T := hr.intervalIntegrable_of_Icc h0leT
  have h0T : (0 : ℝ) ∈ Set.uIcc 0 T := Set.left_mem_uIcc
  have hTT : T ∈ Set.uIcc 0 T := Set.right_mem_uIcc
  have ht_u : t ∈ Set.uIcc 0 T := Set.mem_uIcc.mpr (Or.inl ⟨ht.1.le, ht.2.le⟩)
  have hsplit_nhds : (fun s ↦ c + ∫ u in s..T, r u) =ᶠ[𝓝 t]
      fun s ↦ (c + ∫ u in 0..T, r u) - ∫ u in 0..s, r u := by
    filter_upwards [Icc_mem_nhds (a := 0) (b := T) ht.1 ht.2] with s hs
    have hs_u : s ∈ Set.uIcc 0 T := Set.mem_uIcc.mpr (Or.inl hs)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (b := s) (hint.mono_set (Set.uIcc_subset_uIcc h0T hs_u))
      (hint.mono_set (Set.uIcc_subset_uIcc hs_u hTT))
    linarith
  have hprim := intervalIntegral.integral_hasDerivAt_right
    (hint.mono_set (Set.uIcc_subset_uIcc h0T ht_u))
    ((hr.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hr.continuousAt (Icc_mem_nhds (a := 0) (b := T) ht.1 ht.2))
  have hd : HasDerivAt (fun s ↦ (c + ∫ u in 0..T, r u) - ∫ u in 0..s, r u) (-r t) t := by
    convert (hasDerivAt_const t (c + ∫ u in 0..T, r u)).sub hprim using 1
    ring
  exact hd.congr_of_eventuallyEq hsplit_nhds

/-- **Converse spatial integration on $\mathbb{R}^{d_x}$**: if $\varphi$ has $C^3$ spatial slices
with commuting space-time derivatives, continuous origin residual
$r(t) := \partial_t \varphi_t(0) + \mathcal{F}_{\mathrm{HJB}, t}(\varphi_t)(0)$, and
$y_t := \nabla \varphi_t$ solves the reverse-time Pontryagin PDE with $\nabla \varphi_T = \nabla f$,
then shifting $\varphi_t$ by $c_0(t) := (f(0) - \varphi_T(0)) + \int_t^T r(s)\,\mathrm{d}s$
yields a classical HJB solution $\hat{\varphi}_t(x) := \varphi_t(x) + c_0(t)$ with
$\nabla \hat{\varphi}_t = \nabla \varphi_t$ and $\hat{\varphi}_T = f$. -/
theorem exists_classicalHjbSolution_shift_of_gradient_isPontryaginPdeSolution
    {q : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : ℝ → EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {R : ℝ → Matrix (Fin du) (Fin du) ℝ}
    {S : ℝ → Matrix (Fin dx) (Fin dx) ℝ}
    {f : EuclideanSpace ℝ (Fin dx) → ℝ} {T : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ}
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hq : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (q t) x)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (b t) x)
    (hG : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (G t) x)
    (hR_symm : ∀ ⦃t⦄, t ∈ Ioo 0 T → (R t).IsSymm)
    (hR_unit : ∀ ⦃t⦄, t ∈ Ioo 0 T → IsUnit (R t).det)
    (hφ3 : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 3 (φ t) x)
    (hφ_sdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ φ s x) t)
    (hφ_tdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      DifferentiableAt ℝ (fun z ↦ deriv (fun s ↦ φ s z) t) x)
    (hφ_comm : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      deriv (fun s ↦ gradient (φ s) x) t = gradient (fun z ↦ deriv (fun s ↦ φ s z) t) x)
    (hr_cont : ContinuousOn
      (fun t ↦ deriv (fun s ↦ φ s 0) t +
        classicalHjbSpatialOp (q t) (b t) (G t) (R t) (S t) (φ t) 0) (Icc 0 T))
    (hφT_diff : Differentiable ℝ (φ T)) (hf_diff : Differentiable ℝ f)
    (hpmp : IsPontryaginPdeSolution q b G R S f T (fun t ↦ gradient (φ t))) :
    ∃ c₀ : ℝ → ℝ, ContinuousOn c₀ (Icc 0 T) ∧
      IsClassicalHjbSolution q b G R S f T (fun t x ↦ φ t x + c₀ t) ∧
      (∀ t x, gradient (fun z ↦ φ t z + c₀ t) x = gradient (φ t) x) := by
  let r : ℝ → ℝ := fun t ↦
    deriv (fun s ↦ φ s 0) t + classicalHjbSpatialOp (q t) (b t) (G t) (R t) (S t) (φ t) 0
  let c₀ : ℝ → ℝ := fun t ↦ (f 0 - φ T 0) + ∫ s in t..T, r s
  have hc₀_cont : ContinuousOn c₀ (Icc 0 T) := by
    by_cases hT : 0 ≤ T
    · have h0T : (0 : ℝ) ∈ Set.uIcc 0 T := Set.left_mem_uIcc
      have hTT : T ∈ Set.uIcc 0 T := Set.right_mem_uIcc
      have hint : IntervalIntegrable r MeasureTheory.volume 0 T :=
        hr_cont.intervalIntegrable_of_Icc hT
      have hsplit : ∀ t ∈ Icc 0 T,
          c₀ t = ((f 0 - φ T 0) + ∫ s in 0..T, r s) - ∫ s in 0..t, r s := fun t ht ↦ by
        dsimp only [c₀]
        have ht_u : t ∈ Set.uIcc 0 T := Set.mem_uIcc.mpr (Or.inl ht)
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (b := t) (hint.mono_set (Set.uIcc_subset_uIcc h0T ht_u))
          (hint.mono_set (Set.uIcc_subset_uIcc ht_u hTT))
        linarith
      let g₀ : ℝ → ℝ := fun s ↦ ((f 0 - φ T 0) + ∫ u in 0..T, r u) - ∫ u in 0..s, r u
      have hg₀_cont : ContinuousOn g₀ (Set.uIcc 0 T) :=
        continuousOn_const.sub (intervalIntegral.continuousOn_primitive_interval' hint h0T)
      rw [← Set.uIcc_of_le hT]
      refine hg₀_cont.congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT] at ht
      exact hsplit t ht
    · simp [Icc_eq_empty hT]
  refine ⟨c₀, hc₀_cont, ⟨?_, ?_, ?_, ?_, ?_⟩, fun t x ↦ gradient_const_add_at (c₀ t) (φ t) x⟩
  · exact hφ_cont.add (hc₀_cont.comp continuousOn_fst fun p hp ↦ hp.1)
  · intro t ht x
    exact ((hφ3 ht x).of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).add contDiffAt_const
  · intro t ht x
    exact (hφ_sdiff ht x).add (hasDerivAt_integral_sub_right hr_cont ht).differentiableAt
  · intro t ht x
    have hc₀_hd := hasDerivAt_integral_sub_right (c := f 0 - φ T 0) hr_cont ht
    have hg_eq : gradient (fun z ↦ φ t z + c₀ t) = gradient (φ t) := funext fun z ↦
      gradient_const_add_at (c₀ t) (φ t) z
    have hh_eq : EuclideanGeometry.euclideanHessian (fun z ↦ φ t z + c₀ t) x =
        EuclideanGeometry.euclideanHessian (φ t) x := by
      ext i j; simp only [EuclideanGeometry.euclideanHessian_apply, hg_eq]
    have hres_const :
        deriv (fun s ↦ φ s x) t +
          classicalHjbSpatialOp (q t) (b t) (G t) (R t) (S t) (φ t) x = r t := by
      let g : EuclideanSpace ℝ (Fin dx) → ℝ := fun z ↦
        deriv (fun s ↦ φ s z) t + classicalHjbSpatialOp (q t) (b t) (G t) (R t) (S t) (φ t) z
      have hg_diff : Differentiable ℝ g := fun z ↦
        (hφ_tdiff ht z).add (differentiableAt_classicalHjbSpatialOp (hR_unit ht) (S t)
          (hq ht z) (hb ht z) (hG ht z) (hφ3 ht z))
      have hg_fderiv : ∀ z ∈ univ, fderivWithin ℝ g univ z = 0 := fun z _ ↦ by
        rw [fderivWithin_univ]
        ext v
        rw [fderiv_apply_eq_inner_gradient, zero_apply,
          gradient_add_at (hφ_tdiff ht z)
            (differentiableAt_classicalHjbSpatialOp (hR_unit ht) (S t)
              (hq ht z) (hb ht z) (hG ht z) (hφ3 ht z)),
          ← hφ_comm ht z,
          gradient_classicalHjbSpatialOp_eq_pontryaginPdeSpatialOp (hR_symm ht) (hR_unit ht) (S t)
            (hq ht z) (hb ht z) (hG ht z) (hφ3 ht z),
          hpmp.2.2.1 ht z, inner_zero_left]
      exact convex_univ.is_const_of_fderivWithin_eq_zero hg_diff.differentiableOn hg_fderiv
        (mem_univ x) (mem_univ 0)
    dsimp only [r] at hres_const
    rw [deriv_fun_add (hφ_sdiff ht x) hc₀_hd.differentiableAt, hc₀_hd.deriv]
    simp only [classicalHjbSpatialOp_def, hg_eq, hh_eq] at hres_const ⊢
    linarith
  · intro x
    dsimp only
    have hc₀T : c₀ T = f 0 - φ T 0 := by simp [c₀]
    have hdiff_sub : Differentiable ℝ (fun z ↦ f z - φ T z) := hf_diff.sub hφT_diff
    have hfderiv_sub : ∀ z ∈ univ, fderivWithin ℝ (fun z ↦ f z - φ T z) univ z = 0 := fun z _ ↦ by
      rw [fderivWithin_univ]
      ext v
      rw [fderiv_apply_eq_inner_gradient, zero_apply,
        gradient_sub_at (hf_diff z) (hφT_diff z), ← hpmp.2.2.2 z, sub_self, inner_zero_left]
    have hconstT := convex_univ.is_const_of_fderivWithin_eq_zero hdiff_sub.differentiableOn
      hfderiv_sub (mem_univ x) (mem_univ 0)
    change f x - φ T x = f 0 - φ T 0 at hconstT
    rw [hc₀T]
    linarith

end HjbPontryaginBridge

end Optimization
