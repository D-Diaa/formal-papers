module

public import PaperLib.Probability.Diffusion.LangevinFokkerPlanck.Basic
public import PaperLib.Probability.ReversibleDiffusion.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Euclidean Parabolic Diffusion Generators and the Langevin Bochner Identity

Foundational Euclidean second-order non-divergence diffusion generators, backward parabolic
operators, classical parabolic solution predicates with $C([0, T] \times \mathbb{R}^d) \cap
C^{1, 2}([0, T) \times \mathbb{R}^d)$ regularity, the pointwise Euclidean Bochner /
Bakry–Émery $\Gamma_2$ identity, and a parabolic maximum-principle uniqueness theorem on
`EuclideanSpace ℝ (Fin d)` (all proved under standard Lean axioms):

1. **Hessian matrix calculus**: `eucHessianMatrix`, algebraic linearity (`eucHessianMatrix_const`,
   `eucHessianMatrix_zero`, `eucHessianMatrix_add`, `eucHessianMatrix_smul`,
   `eucHessianMatrix_neg`, `eucHessianMatrix_sub`), trace–Laplacian identity
   `trace_eucHessianMatrix`, and Schwarz symmetry (`eucHessian_comm`, `eucHessianMatrix_isSymm`).
2. **Non-divergence diffusion generator and backward parabolic operator**: `eucDiffusionGenerator`,
   `eucParabolicOp`, `IsClassicalParabolicSolution`, `IsClassicalLinearParabolicSolution`,
   `eucLangevinOp`, trace–inner-product representations
   (`eucDiffusionGenerator_eq_trace_add_inner`, `eucDiffusionGenerator_eq_trace_mul_add_inner`),
   bridge to the overdamped Langevin generator (`eucDiffusionGenerator_one_neg_eucGrad`,
   `eucLangevinOp_eq_langevinGenerator`), and linearity of classical linear parabolic solutions
   (`IsClassicalLinearParabolicSolution.sub`).
3. **Pointwise Euclidean Bochner / Bakry–Émery $\Gamma_2$ identities**:
   `eucLaplacian_norm_sq_eucGrad` for the Euclidean Laplacian ($v \in C^3(\mathbb{R}^d)$) and
   `bochner_eucLangevinOp` for the Langevin generator $\mathcal{L}_h v = \Delta v -
   \langle \nabla h, \nabla v \rangle$ ($h \in C^2(\mathbb{R}^d)$, $v \in C^3(\mathbb{R}^d)$).
4. **Harmonic-potential and regularity benchmarks**: explicit evaluations of `eucLangevinOp`,
   `bochner_eucLangevinOp`, a time-varying backward Ornstein–Uhlenbeck classical parabolic
   solution for the quadratic potential $q(x) = \frac{1}{2}\|x\|^2$, and a negative regularity
   witness `not_isClassicalLinearParabolicSolution_jump` ruling out discontinuous jump solutions.
5. **Parabolic maximum principle and Ornstein–Uhlenbeck uniqueness**: Phragmén–Lindelöf uniqueness
   `IsClassicalLinearParabolicSolution.eqOn_Icc_of_ornsteinUhlenbeck` for polynomially growing
   classical solutions of the backward Ornstein–Uhlenbeck linear parabolic terminal-value problem.

## Main declarations

* `ProbabilityTheory.eucHessianMatrix`, `ProbabilityTheory.trace_eucHessianMatrix`,
  `ProbabilityTheory.eucHessian_comm`, `ProbabilityTheory.eucHessianMatrix_isSymm`:
  Hessian matrix, trace identity, and Schwarz symmetry for $C^2$ functions.
* `ProbabilityTheory.eucDiffusionGenerator`, `ProbabilityTheory.eucParabolicOp`,
  `ProbabilityTheory.IsClassicalParabolicSolution`,
  `ProbabilityTheory.IsClassicalLinearParabolicSolution`, `ProbabilityTheory.eucLangevinOp`:
  non-divergence diffusion generator, parabolic operator, classical $C([0, T] \times \mathbb{R}^d)
  \cap C^{1, 2}([0, T) \times \mathbb{R}^d)$ solution predicates, and Langevin generator.
* `ProbabilityTheory.eucDiffusionGenerator_eq_trace_add_inner`,
  `ProbabilityTheory.eucDiffusionGenerator_one_neg_eucGrad`,
  `ProbabilityTheory.eucLangevinOp_eq_langevinGenerator`,
  `ProbabilityTheory.IsClassicalLinearParabolicSolution.sub`:
  operator representations, Langevin bridge, and linear parabolic solution differences.
* `ProbabilityTheory.eucLaplacian_norm_sq_eucGrad`, `ProbabilityTheory.bochner_eucLangevinOp`:
  pointwise Euclidean Laplacian and Langevin Bochner / Bakry–Émery $\Gamma_2$ identities.
* `ProbabilityTheory.eucLangevinOp_half_norm_sq`,
  `ProbabilityTheory.bochner_eucLangevinOp_half_norm_sq`,
  `ProbabilityTheory.isClassicalLinearParabolicSolution_ornsteinUhlenbeck_half_norm_sq`,
  `ProbabilityTheory.isClassicalParabolicSolution_ornsteinUhlenbeck_half_norm_sq`,
  `ProbabilityTheory.not_isClassicalLinearParabolicSolution_jump`:
  concrete quadratic-potential, backward Ornstein–Uhlenbeck, and jump-discontinuity witnesses.
* `ProbabilityTheory.IsClassicalLinearParabolicSolution.eqOn_Icc_of_ornsteinUhlenbeck`:
  Phragmén–Lindelöf uniqueness for backward Ornstein–Uhlenbeck linear parabolic solutions with
  polynomial growth.
-/

public section

noncomputable section

open Matrix Set
open scoped InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Euclidean Hessian Matrix and Schwarz Symmetry -/

section HessianMatrix

variable {d : ℕ}

/-- Euclidean Hessian matrix $(\partial_i \partial_j f(x))_{i, j}$ of a scalar function on
`EuclideanSpace ℝ (Fin d)`. -/
def eucHessianMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ eucHessian i j f x

/-- Definitional unfolding of `ProbabilityTheory.eucHessianMatrix`. -/
theorem eucHessianMatrix_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucHessianMatrix f = fun x ↦ Matrix.of fun i j ↦ eucHessian i j f x := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.eucHessianMatrix`. -/
@[simp, grind =]
theorem eucHessianMatrix_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    eucHessianMatrix f x i j = eucHessian i j f x := by rfl

private lemma eucPartial_const_fun (i : Fin d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucPartial i (fun _ ↦ c) x = 0 := by
  simp [eucPartial_apply]

private lemma eucPartial_zero_fun (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucPartial i (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
  eucPartial_const_fun i 0 x

private lemma eucPartial_smul_fun (i : Fin d) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucPartial i (c • f) x = c * eucPartial i f x := by
  rw [eucPartial_apply, eucPartial_apply, fderiv_const_smul_field]
  simp

private lemma eucPartial_neg_fun (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucPartial i (-f) x = -eucPartial i f x := by
  rw [eucPartial_apply, eucPartial_apply, fderiv_neg]
  simp

private lemma eucPartial_add_fun (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    eucPartial i (f + g) x = eucPartial i f x + eucPartial i g x :=
  eucPartial_add i hf hg

private lemma eucPartial_sub_fun (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    eucPartial i (f - g) x = eucPartial i f x - eucPartial i g x := by
  rw [sub_eq_add_neg, eucPartial_add_fun i hf hg.neg, eucPartial_neg_fun, sub_eq_add_neg]

private lemma eucPartial_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    eucPartial i (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, eucPartial i (F k) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (F a) x := hF a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun y ↦ ∑ k ∈ s, F k y) x :=
      DifferentiableAt.fun_sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    have hsum : (fun y ↦ ∑ k ∈ insert a s, F k y) =
        fun y ↦ F a y + ∑ k ∈ s, F k y := by
      ext y; exact Finset.sum_insert ha
    rw [hsum, eucPartial_add i ha_diff hs_diff, Finset.sum_insert ha,
      ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]

private lemma eucHessian_const_fun (i j : Fin d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (fun _ ↦ c) x = 0 := by
  have h1 : eucPartial j (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ 0 :=
    funext fun y ↦ eucPartial_const_fun j c y
  rw [eucHessian_apply, h1, eucPartial_const_fun]

private lemma eucHessian_smul_fun (i j : Fin d) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (c • f) x = c * eucHessian i j f x := by
  have h1 : eucPartial j (c • f) = c • eucPartial j f :=
    funext fun y ↦ eucPartial_smul_fun j c f y
  rw [eucHessian_apply, h1, eucPartial_smul_fun, eucHessian_apply]

private lemma eucHessian_neg_fun (i j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (-f) x = -eucHessian i j f x := by
  have h1 : eucPartial j (-f) = -eucPartial j f :=
    funext fun y ↦ eucPartial_neg_fun j f y
  rw [eucHessian_apply, h1, eucPartial_neg_fun, eucHessian_apply]

private lemma eucHessian_add_fun (i j : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (f + g) x = eucHessian i j f x + eucHessian i j g x := by
  have h1 : eucPartial j (f + g) = eucPartial j f + eucPartial j g :=
    funext fun y ↦ eucPartial_add_fun j
      ((hf.contDiffAt (x := y)).differentiableAt (by norm_num))
      ((hg.contDiffAt (x := y)).differentiableAt (by norm_num))
  rw [eucHessian_apply, h1,
    eucPartial_add_fun i
      ((contDiff_one_eucPartial hf j).contDiffAt.differentiableAt one_ne_zero)
      ((contDiff_one_eucPartial hg j).contDiffAt.differentiableAt one_ne_zero),
    eucHessian_apply, eucHessian_apply]

private lemma eucHessian_sub_fun (i j : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (f - g) x = eucHessian i j f x - eucHessian i j g x := by
  have hng : ContDiff ℝ 2 (-g) := hg.neg
  rw [sub_eq_add_neg, eucHessian_add_fun i j hf hng x, eucHessian_neg_fun, sub_eq_add_neg]

private lemma contDiff_eucPartial {n : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (i : Fin d) :
    ContDiff ℝ (n : ℕ) (eucPartial i f) := by
  have hle : (n : WithTop ℕ∞) + 1 ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
    norm_cast
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
    (hf.fderiv_right (m := (n : WithTop ℕ∞)) hle)

private lemma eucHessian_eq_sndFDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (i j : Fin d) :
    eucHessian i j f x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [eucHessian_apply, eucPartial_apply, eucPartial_def]
  have h := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
    hf.hasFDerivAt).fderiv
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ f) x
    (EuclideanSpace.single i 1) = _
  rw [h]
  rfl

/-- The Hessian matrix of a constant function vanishes. -/
@[simp]
theorem eucHessianMatrix_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessianMatrix (fun _ ↦ c) x = 0 := by
  ext i j
  rw [eucHessianMatrix_apply, Matrix.zero_apply, eucHessian_const_fun]

/-- The Hessian matrix of the zero function vanishes. -/
@[simp]
theorem eucHessianMatrix_zero (x : EuclideanSpace ℝ (Fin d)) :
    eucHessianMatrix (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
  eucHessianMatrix_const 0 x

/-- Additivity of `ProbabilityTheory.eucHessianMatrix` on $C^2(\mathbb{R}^d)$. -/
theorem eucHessianMatrix_add {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessianMatrix (f + g) x = eucHessianMatrix f x + eucHessianMatrix g x := by
  ext i j
  rw [eucHessianMatrix_apply, Matrix.add_apply, eucHessianMatrix_apply, eucHessianMatrix_apply,
    eucHessian_add_fun i j hf hg x]

/-- Scalar homogeneity of `ProbabilityTheory.eucHessianMatrix`. -/
theorem eucHessianMatrix_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucHessianMatrix (c • f) x = c • eucHessianMatrix f x := by
  ext i j
  rw [eucHessianMatrix_apply, Matrix.smul_apply, smul_eq_mul, eucHessianMatrix_apply,
    eucHessian_smul_fun]

/-- Negation law for `ProbabilityTheory.eucHessianMatrix`. -/
theorem eucHessianMatrix_neg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucHessianMatrix (-f) x = -eucHessianMatrix f x := by
  ext i j
  rw [eucHessianMatrix_apply, Matrix.neg_apply, eucHessianMatrix_apply, eucHessian_neg_fun]

/-- Subtraction law for `ProbabilityTheory.eucHessianMatrix` on $C^2(\mathbb{R}^d)$. -/
theorem eucHessianMatrix_sub {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessianMatrix (f - g) x = eucHessianMatrix f x - eucHessianMatrix g x := by
  ext i j
  rw [eucHessianMatrix_apply, Matrix.sub_apply, eucHessianMatrix_apply, eucHessianMatrix_apply,
    eucHessian_sub_fun i j hf hg x]

/-- The trace of `ProbabilityTheory.eucHessianMatrix` equals `ProbabilityTheory.eucLaplacian`. -/
theorem trace_eucHessianMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (eucHessianMatrix f x).trace = eucLaplacian f x := by
  simp [Matrix.trace, Matrix.diag, eucLaplacian_apply]

/-- Schwarz's theorem for coordinate second partial derivatives:
$\partial_i \partial_j f(x) = \partial_j \partial_i f(x)$ for $f \in C^2(\mathbb{R}^d)$. -/
theorem eucHessian_comm {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j f x = eucHessian j i f x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [eucHessian_eq_sndFDeriv hdiff i j, eucHessian_eq_sndFDeriv hdiff j i]
  exact hsymm.eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Symmetry of the Euclidean Hessian matrix of a $C^2(\mathbb{R}^d)$ function. -/
theorem eucHessianMatrix_isSymm {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) :
    (eucHessianMatrix f x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, eucHessianMatrix_apply, eucHessianMatrix_apply]
  exact eucHessian_comm hf j i x

end HessianMatrix

/-! ### 2. Non-Divergence Diffusion Generator, Parabolic Operator, and Classical Solutions -/

section GeneratorAndParabolic

variable {d : ℕ}

/-- Second-order non-divergence Euclidean diffusion generator
$\mathcal{L}_{a, b}\varphi(x) = \sum_{i, j} a_{ij}(x)\,\partial_i \partial_j \varphi(x)
  + \sum_i b_i(x)\,\partial_i \varphi(x)$ on `EuclideanSpace ℝ (Fin d)`. -/
def eucDiffusionGenerator (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j φ x) +
    ∑ i : Fin d, b x i * eucPartial i φ x

/-- Definitional unfolding of `ProbabilityTheory.eucDiffusionGenerator`. -/
theorem eucDiffusionGenerator_def (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucDiffusionGenerator a b φ = fun x ↦
      (∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j φ x) +
        ∑ i : Fin d, b x i * eucPartial i φ x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.eucDiffusionGenerator`. -/
@[simp, grind =]
theorem eucDiffusionGenerator_apply (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucDiffusionGenerator a b φ x =
      (∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j φ x) +
        ∑ i : Fin d, b x i * eucPartial i φ x := by rfl

/-- Backward parabolic differential operator
$(\partial_t + \mathcal{L}_{a, b}) v(t, x)$ on $\mathbb{R} \times \mathbb{R}^d$. -/
def eucParabolicOp (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ v s x) t + eucDiffusionGenerator a b (v t) x

/-- Definitional unfolding of `ProbabilityTheory.eucParabolicOp`. -/
theorem eucParabolicOp_def (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    eucParabolicOp a b v = fun t x ↦
      deriv (fun s ↦ v s x) t + eucDiffusionGenerator a b (v t) x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.eucParabolicOp`. -/
@[simp, grind =]
theorem eucParabolicOp_apply (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucParabolicOp a b v t x =
      deriv (fun s ↦ v s x) t + eucDiffusionGenerator a b (v t) x := by rfl

/-- Classical solution predicate for the backward fully nonlinear parabolic terminal-value problem
$(\partial_t + \mathcal{L}_{a, b}) v(t, x) + f(x, v(t, x), \nabla v(t, x), D^2 v(t, x)) = 0$
on $[0, T) \times \mathbb{R}^d$ with terminal condition $v(T, x) = g(x)$ and classical regularity
$v \in C([0, T] \times \mathbb{R}^d) \cap C^{1, 2}([0, T) \times \mathbb{R}^d)$. -/
def IsClassicalParabolicSolution (T : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (v t)) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ x,
      eucParabolicOp a b v t x +
        f x (v t x) (eucGrad (v t) x) (eucHessianMatrix (v t) x) = 0) ∧
    (∀ x, v T x = g x)

/-- Definitional unfolding of `ProbabilityTheory.IsClassicalParabolicSolution`. -/
theorem isClassicalParabolicSolution_def (T : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalParabolicSolution T a b f g v =
      (ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (v t)) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x,
          eucParabolicOp a b v t x +
            f x (v t x) (eucGrad (v t) x) (eucHessianMatrix (v t) x) = 0) ∧
        (∀ x, v T x = g x)) := by rfl

/-- Characterization of `ProbabilityTheory.IsClassicalParabolicSolution`. -/
@[simp, grind =]
theorem isClassicalParabolicSolution_iff {T : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalParabolicSolution T a b f g v ↔
      ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (v t)) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x,
          eucParabolicOp a b v t x +
            f x (v t x) (eucGrad (v t) x) (eucHessianMatrix (v t) x) = 0) ∧
        (∀ x, v T x = g x) := by rfl

/-- Classical solution predicate for the backward linear parabolic terminal-value problem
$(\partial_t + \mathcal{L}_{a, b}) u(t, x) + \mathrm{source}(t, x) = 0$ on
$[0, T) \times \mathbb{R}^d$ with terminal condition $u(T, x) = g(x)$ and classical regularity
$u \in C([0, T] \times \mathbb{R}^d) \cap C^{1, 2}([0, T) \times \mathbb{R}^d)$. -/
def IsClassicalLinearParabolicSolution (T : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (source : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (u t)) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ x, eucParabolicOp a b u t x + source t x = 0) ∧
    (∀ x, u T x = g x)

/-- Definitional unfolding of `ProbabilityTheory.IsClassicalLinearParabolicSolution`. -/
theorem isClassicalLinearParabolicSolution_def (T : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (source : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalLinearParabolicSolution T a b source g u =
      (ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (u t)) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x, eucParabolicOp a b u t x + source t x = 0) ∧
        (∀ x, u T x = g x)) := by rfl

/-- Characterization of `ProbabilityTheory.IsClassicalLinearParabolicSolution`. -/
@[simp, grind =]
theorem isClassicalLinearParabolicSolution_iff {T : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {source : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalLinearParabolicSolution T a b source g u ↔
      ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (u t)) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x, eucParabolicOp a b u t x + source t x = 0) ∧
        (∀ x, u T x = g x) := by rfl

/-- Unit-diffusivity Euclidean Langevin generator
$\mathcal{L}_h \varphi(x) = \Delta \varphi(x) - \langle \nabla h(x), \nabla \varphi(x) \rangle$
on `EuclideanSpace ℝ (Fin d)`. -/
def eucLangevinOp (h : EuclideanSpace ℝ (Fin d) → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  eucLaplacian φ x - ⟪eucGrad h x, eucGrad φ x⟫_ℝ

/-- Definitional unfolding of `ProbabilityTheory.eucLangevinOp`. -/
theorem eucLangevinOp_def (h : EuclideanSpace ℝ (Fin d) → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucLangevinOp h φ = fun x ↦ eucLaplacian φ x - ⟪eucGrad h x, eucGrad φ x⟫_ℝ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.eucLangevinOp`. -/
@[simp, grind =]
theorem eucLangevinOp_apply (h : EuclideanSpace ℝ (Fin d) → ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucLangevinOp h φ x = eucLaplacian φ x - ⟪eucGrad h x, eucGrad φ x⟫_ℝ := by rfl

/-- `ProbabilityTheory.eucDiffusionGenerator` annihilates constant functions. -/
theorem eucDiffusionGenerator_const (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiffusionGenerator a b (fun _ ↦ c) x = 0 := by
  simp only [eucDiffusionGenerator_apply, eucHessian_const_fun, eucPartial_const_fun, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- `ProbabilityTheory.eucDiffusionGenerator` annihilates the zero function. -/
theorem eucDiffusionGenerator_zero (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiffusionGenerator a b 0 x = 0 :=
  eucDiffusionGenerator_const a b 0 x

/-- Additivity of `ProbabilityTheory.eucDiffusionGenerator` on $C^2(\mathbb{R}^d)$. -/
theorem eucDiffusionGenerator_add (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (x : EuclideanSpace ℝ (Fin d)) :
    eucDiffusionGenerator a b (φ + ψ) x =
      eucDiffusionGenerator a b φ x + eucDiffusionGenerator a b ψ x := by
  have hφ_diff : DifferentiableAt ℝ φ x :=
    (hφ.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hψ_diff : DifferentiableAt ℝ ψ x :=
    (hψ.contDiffAt (x := x)).differentiableAt (by norm_num)
  simp only [eucDiffusionGenerator_apply]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j (φ + ψ) x) =
      (∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j φ x) +
        ∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j ψ x := by
    simp_rw [eucHessian_add_fun _ _ hφ hψ x, mul_add, Finset.sum_add_distrib]
  have h2 : (∑ i : Fin d, b x i * eucPartial i (φ + ψ) x) =
      (∑ i : Fin d, b x i * eucPartial i φ x) + ∑ i : Fin d, b x i * eucPartial i ψ x := by
    simp_rw [eucPartial_add_fun _ hφ_diff hψ_diff, mul_add, Finset.sum_add_distrib]
  rw [h1, h2]
  ring

/-- Scalar homogeneity of `ProbabilityTheory.eucDiffusionGenerator`. -/
theorem eucDiffusionGenerator_smul (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucDiffusionGenerator a b (c • φ) x = c * eucDiffusionGenerator a b φ x := by
  simp only [eucDiffusionGenerator_apply]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j (c • φ) x) =
      c * ∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j φ x := by
    simp_rw [eucHessian_smul_fun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : Fin d, b x i * eucPartial i (c • φ) x) =
      c * ∑ i : Fin d, b x i * eucPartial i φ x := by
    simp_rw [eucPartial_smul_fun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]
  ring

/-- Negation law for `ProbabilityTheory.eucDiffusionGenerator`. -/
theorem eucDiffusionGenerator_neg (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucDiffusionGenerator a b (-φ) x = -eucDiffusionGenerator a b φ x := by
  have h : -φ = (-1 : ℝ) • φ := by ext y; simp
  rw [h, eucDiffusionGenerator_smul]
  ring

/-- Subtraction law for `ProbabilityTheory.eucDiffusionGenerator` on $C^2(\mathbb{R}^d)$. -/
theorem eucDiffusionGenerator_sub (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (x : EuclideanSpace ℝ (Fin d)) :
    eucDiffusionGenerator a b (φ - ψ) x =
      eucDiffusionGenerator a b φ x - eucDiffusionGenerator a b ψ x := by
  have hnψ : ContDiff ℝ 2 (-ψ) := hψ.neg
  rw [sub_eq_add_neg, eucDiffusionGenerator_add a b hφ hnψ x, eucDiffusionGenerator_neg,
    sub_eq_add_neg]

/-- Matrix trace and inner-product representation of `ProbabilityTheory.eucDiffusionGenerator`:
$\mathcal{L}_{a, b}\varphi(x) = \mathrm{tr}\bigl(a(x)\, (D^2 \varphi(x))^\top\bigr) +
\langle b(x), \nabla \varphi(x) \rangle$. -/
theorem eucDiffusionGenerator_eq_trace_add_inner
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucDiffusionGenerator a b φ x =
      (a x * (eucHessianMatrix φ x)ᵀ).trace + ⟪b x, eucGrad φ x⟫_ℝ := by
  rw [eucDiffusionGenerator_apply, Matrix.trace, real_inner_comm, inner_eucGrad_eq_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Matrix trace and inner-product representation for $C^2(\mathbb{R}^d)$ functions using symmetry
of the Hessian matrix:
$\mathcal{L}_{a, b}\varphi(x) = \mathrm{tr}\bigl(a(x)\, D^2 \varphi(x)\bigr) +
\langle b(x), \nabla \varphi(x) \rangle$. -/
theorem eucDiffusionGenerator_eq_trace_mul_add_inner
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiffusionGenerator a b φ x =
      (a x * eucHessianMatrix φ x).trace + ⟪b x, eucGrad φ x⟫_ℝ := by
  rw [eucDiffusionGenerator_eq_trace_add_inner, (eucHessianMatrix_isSymm hφ x).eq]

/-- Specialization of `ProbabilityTheory.eucDiffusionGenerator` to unit diffusivity $a \equiv I_d$
and gradient drift $b = -\nabla h$ recovers `ProbabilityTheory.eucLangevinOp`. -/
theorem eucDiffusionGenerator_one_neg_eucGrad (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucDiffusionGenerator (fun _ ↦ 1) (fun y ↦ -eucGrad h y) φ x = eucLangevinOp h φ x := by
  rw [eucDiffusionGenerator_eq_trace_add_inner, one_mul, Matrix.trace_transpose,
    trace_eucHessianMatrix, inner_neg_left, eucLangevinOp_apply, sub_eq_add_neg]

/-- Exact identification of `ProbabilityTheory.eucLangevinOp` with the diffusion-coefficient-$2$
overdamped Langevin generator `ProbabilityTheory.langevinGenerator h 2`. -/
theorem eucLangevinOp_eq_langevinGenerator (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucLangevinOp h φ x = langevinGenerator h 2 φ x := by
  simp only [eucLangevinOp_apply, langevinGenerator_apply]
  ring

/-- A classical solution of a linear parabolic problem with time-independent source is a classical
solution of the corresponding general parabolic problem. -/
theorem IsClassicalLinearParabolicSolution.toIsClassicalParabolicSolution {T : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalLinearParabolicSolution T a b (fun _ x ↦ s x) g u) :
    IsClassicalParabolicSolution T a b (fun x _ _ _ ↦ s x) g u := by
  simpa [isClassicalLinearParabolicSolution_iff, isClassicalParabolicSolution_iff] using hu

/-- Difference of two classical linear parabolic solutions sharing the same terminal datum solves
the linear parabolic equation with source $s_1 - s_2$ and zero terminal datum. -/
theorem IsClassicalLinearParabolicSolution.sub {T : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₁ s₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsClassicalLinearParabolicSolution T a b s₁ g u₁)
    (h₂ : IsClassicalLinearParabolicSolution T a b s₂ g u₂) :
    IsClassicalLinearParabolicSolution T a b (s₁ - s₂) 0 (u₁ - u₂) := by
  rw [isClassicalLinearParabolicSolution_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨h₁_cont, h₁_x, h₁_t, h₁_pde, h₁_T⟩
  rcases h₂ with ⟨h₂_cont, h₂_x, h₂_t, h₂_pde, h₂_T⟩
  refine ⟨?_, fun t ht ↦ (h₁_x t ht).sub (h₂_x t ht),
    fun t ht x ↦ (h₁_t t ht x).sub (h₂_t t ht x), fun t ht x ↦ ?_, fun x ↦ ?_⟩
  · have huncurry : Function.uncurry (u₁ - u₂) = Function.uncurry u₁ - Function.uncurry u₂ := by
      ext ⟨t, x⟩; rfl
    rw [huncurry]
    exact h₁_cont.sub h₂_cont
  · have hdt : deriv (fun s ↦ (u₁ - u₂) s x) t =
        deriv (fun s ↦ u₁ s x) t - deriv (fun s ↦ u₂ s x) t :=
      ((h₁_t t ht x).hasDerivAt.sub (h₂_t t ht x).hasDerivAt).deriv
    have hL : eucDiffusionGenerator a b ((u₁ - u₂) t) x =
        eucDiffusionGenerator a b (u₁ t) x - eucDiffusionGenerator a b (u₂ t) x :=
      eucDiffusionGenerator_sub a b (h₁_x t ht) (h₂_x t ht) x
    have hpde₁ := h₁_pde t ht x
    have hpde₂ := h₂_pde t ht x
    simp only [eucParabolicOp_apply] at hpde₁ hpde₂ ⊢
    rw [hdt, hL]
    change (deriv (fun s ↦ u₁ s x) t - deriv (fun s ↦ u₂ s x) t) +
        (eucDiffusionGenerator a b (u₁ t) x - eucDiffusionGenerator a b (u₂ t) x) +
        (s₁ t x - s₂ t x) = 0
    linarith
  · simp [h₁_T x, h₂_T x]

end GeneratorAndParabolic

/-! ### 3. Pointwise Euclidean Bochner / Bakry–Émery $\Gamma_2$ Identity -/

section BochnerIdentity

variable {d : ℕ}

private lemma eucLaplacian_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ k ∈ s, ContDiff ℝ 2 (F k)) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, eucLaplacian (F k) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha2 : ContDiff ℝ 2 (F a) := hF a (Finset.mem_insert_self a s)
    have hs2 : ContDiff ℝ 2 (fun y ↦ ∑ k ∈ s, F k y) :=
      ContDiff.sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    have hsum : (fun y ↦ ∑ k ∈ insert a s, F k y) = F a + (fun y ↦ ∑ k ∈ s, F k y) := by
      ext y; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha, ← ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]
    simp only [eucLaplacian_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ eucHessian_add_fun i i ha2 hs2 x

private lemma eucPartial_sq {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (hg : DifferentiableAt ℝ g x) :
    eucPartial i (fun y ↦ (g y) ^ 2) x = 2 * g x * eucPartial i g x := by
  have hsq : (fun y ↦ (g y) ^ 2) = fun y ↦ g y * g y := by ext y; ring
  rw [hsq, eucPartial_mul i hg hg]
  ring

private lemma eucLaplacian_sq {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ (g y) ^ 2) x =
      2 * ‖eucGrad g x‖ ^ 2 + 2 * g x * eucLaplacian g x := by
  have hd1 : ∀ t : ℝ, deriv (fun u : ℝ ↦ u ^ 2) t = 2 * t := fun t ↦ by simp
  have hd2 : deriv (deriv (fun u : ℝ ↦ u ^ 2)) (g x) = 2 := by
    have hfun : deriv (fun u : ℝ ↦ u ^ 2) = fun u : ℝ ↦ 2 * u := funext hd1
    rw [hfun]
    simp
  have hdiff1 : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun u : ℝ ↦ u ^ 2) (g y) :=
    Filter.Eventually.of_forall fun y ↦ (hasDerivAt_pow 2 (g y)).differentiableAt
  have hdiff2 : DifferentiableAt ℝ (deriv (fun u : ℝ ↦ u ^ 2)) (g x) := by
    have hfun : deriv (fun u : ℝ ↦ u ^ 2) = fun u : ℝ ↦ 2 * u := funext hd1
    rw [hfun]
    exact ((hasDerivAt_id (g x)).const_mul 2).differentiableAt
  rw [eucLaplacian_comp_scalar hg hdiff1 hdiff2, hd2, hd1]

private lemma eucPartial_eucHessian_comm {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 3 v) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i i (eucPartial j v) x = eucPartial j (eucHessian i i v) x := by
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have h_inner : eucPartial i (eucPartial j v) = eucPartial j (eucPartial i v) :=
    funext fun y ↦ eucHessian_comm hv2 i j y
  have hpi2 : ContDiff ℝ 2 (eucPartial i v) := contDiff_eucPartial (n := 2) hv i
  calc eucHessian i i (eucPartial j v) x
      = eucPartial i (eucPartial i (eucPartial j v)) x := rfl
    _ = eucPartial i (eucPartial j (eucPartial i v)) x := by rw [h_inner]
    _ = eucHessian i j (eucPartial i v) x := rfl
    _ = eucHessian j i (eucPartial i v) x := eucHessian_comm hpi2 i j x
    _ = eucPartial j (eucHessian i i v) x := rfl

/-- Pointwise Euclidean Bochner identity for the Laplacian: for $v \in C^3(\mathbb{R}^d)$,
$$\frac{1}{2}\,\Delta\bigl(\|\nabla v\|^2\bigr)(x)
  - \langle \nabla v(x), \nabla(\Delta v)(x) \rangle
  = \sum_{i, j} (\partial_i \partial_j v(x))^2.$$ -/
theorem eucLaplacian_norm_sq_eucGrad {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 3 v) (x : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * eucLaplacian (fun y ↦ ‖eucGrad v y‖ ^ 2) x -
        ⟪eucGrad v x, eucGrad (eucLaplacian v) x⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, (eucHessian i j v x) ^ 2 := by
  have hp2 : ∀ j : Fin d, ContDiff ℝ 2 (eucPartial j v) :=
    fun j ↦ contDiff_eucPartial (n := 2) hv j
  have hsq2 : ∀ j : Fin d, ContDiff ℝ 2 (fun y ↦ (eucPartial j v y) ^ 2) :=
    fun j ↦ (hp2 j).pow 2
  have hnorm : (fun y ↦ ‖eucGrad v y‖ ^ 2) = fun y ↦ ∑ j : Fin d, (eucPartial j v y) ^ 2 :=
    funext fun y ↦ norm_sq_eucGrad_eq_sum v y
  have hlap : eucLaplacian (fun y ↦ ‖eucGrad v y‖ ^ 2) x =
      2 * (∑ j : Fin d, ∑ i : Fin d, (eucHessian i j v x) ^ 2) +
        2 * ∑ j : Fin d, eucPartial j v x * eucLaplacian (eucPartial j v) x := by
    rw [hnorm, eucLaplacian_finset_sum Finset.univ _ (fun j _ ↦ hsq2 j) x]
    have hterm : ∀ j : Fin d,
        eucLaplacian (fun y ↦ (eucPartial j v y) ^ 2) x =
          2 * (∑ i : Fin d, (eucHessian i j v x) ^ 2) +
            2 * (eucPartial j v x * eucLaplacian (eucPartial j v) x) := fun j ↦ by
      rw [eucLaplacian_sq (hp2 j) x, norm_sq_eucGrad_eq_sum]
      simp only [eucHessian_apply]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hhess_diff : ∀ i : Fin d, DifferentiableAt ℝ (eucHessian i i v) x := fun i ↦
    ((contDiff_eucPartial (n := 1) (hp2 i) i).contDiffAt (x := x)).differentiableAt one_ne_zero
  have hinner : ⟪eucGrad v x, eucGrad (eucLaplacian v) x⟫_ℝ =
      ∑ j : Fin d, eucPartial j v x * eucLaplacian (eucPartial j v) x := by
    rw [inner_eucGrad_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eucGrad_coord, eucLaplacian_def,
      eucPartial_finset_sum Finset.univ _ j (fun i _ ↦ hhess_diff i), eucLaplacian_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (eucPartial_eucHessian_comm hv i j x).symm
  rw [hlap, hinner, Finset.sum_comm]
  ring

/-- Pointwise Euclidean Bochner / Bakry–Émery $\Gamma_2$ identity for the Langevin generator
$\mathcal{L}_h v = \Delta v - \langle \nabla h, \nabla v \rangle$: for $h \in C^2(\mathbb{R}^d)$
and $v \in C^3(\mathbb{R}^d)$,
$$\frac{1}{2}\,\mathcal{L}_h\bigl(\|\nabla v\|^2\bigr)(x)
  - \langle \nabla v(x), \nabla(\mathcal{L}_h v)(x) \rangle
  = \sum_{i, j} (\partial_i \partial_j v(x))^2
  + \sum_{i, j} \partial_i v(x)\,\partial_i \partial_j h(x)\,\partial_j v(x).$$ -/
theorem bochner_eucLangevinOp {h v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ 2 h) (hv : ContDiff ℝ 3 v) (x : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * eucLangevinOp h (fun y ↦ ‖eucGrad v y‖ ^ 2) x -
        ⟪eucGrad v x, eucGrad (eucLangevinOp h v) x⟫_ℝ =
      (∑ i : Fin d, ∑ j : Fin d, (eucHessian i j v x) ^ 2) +
        ∑ i : Fin d, ∑ j : Fin d, eucPartial i v x * eucHessian i j h x * eucPartial j v x := by
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hph1 : ∀ j : Fin d, ContDiff ℝ 1 (eucPartial j h) :=
    fun j ↦ contDiff_one_eucPartial hh j
  have hpv2 : ∀ j : Fin d, ContDiff ℝ 2 (eucPartial j v) :=
    fun j ↦ contDiff_eucPartial (n := 2) hv j
  have hph_diff : ∀ j : Fin d, DifferentiableAt ℝ (eucPartial j h) x :=
    fun j ↦ ((hph1 j).contDiffAt (x := x)).differentiableAt one_ne_zero
  have hpv_diff : ∀ j : Fin d, DifferentiableAt ℝ (eucPartial j v) x :=
    fun j ↦ ((hpv2 j).contDiffAt (x := x)).differentiableAt (by norm_num)
  have hlap_diff : DifferentiableAt ℝ (eucLaplacian v) x := by
    rw [eucLaplacian_def]
    exact DifferentiableAt.fun_sum fun i _ ↦
      ((contDiff_eucPartial (n := 1) (hpv2 i) i).contDiffAt (x := x)).differentiableAt one_ne_zero
  have hpair_eq : (fun y ↦ ⟪eucGrad h y, eucGrad v y⟫_ℝ) =
      fun y ↦ ∑ j : Fin d, eucPartial j h y * eucPartial j v y := funext fun y ↦ by
    rw [inner_eucGrad_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [eucGrad_coord]
  have hpair_diff : DifferentiableAt ℝ (fun y ↦ ⟪eucGrad h y, eucGrad v y⟫_ℝ) x := by
    rw [hpair_eq]
    exact DifferentiableAt.fun_sum fun j _ ↦ (hph_diff j).mul (hpv_diff j)
  have hterm1 : (1 / 2 : ℝ) * ⟪eucGrad h x, eucGrad (fun y ↦ ‖eucGrad v y‖ ^ 2) x⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, eucPartial i h x * eucPartial j v x * eucHessian i j v x := by
    rw [inner_eucGrad_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnorm : (fun y ↦ ‖eucGrad v y‖ ^ 2) = fun y ↦ ∑ j : Fin d, (eucPartial j v y) ^ 2 :=
      funext fun y ↦ norm_sq_eucGrad_eq_sum v y
    rw [eucGrad_coord, hnorm,
      eucPartial_finset_sum Finset.univ (fun j y ↦ (eucPartial j v y) ^ 2) i
        (fun j _ ↦ (hpv_diff j).pow 2)]
    simp_rw [eucPartial_sq i (hpv_diff _), eucHessian_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm2 : ⟪eucGrad v x, eucGrad (eucLangevinOp h v) x⟫_ℝ =
      ⟪eucGrad v x, eucGrad (eucLaplacian v) x⟫_ℝ -
        ((∑ i : Fin d, ∑ j : Fin d, eucPartial i v x * eucHessian i j h x * eucPartial j v x) +
          ∑ i : Fin d, ∑ j : Fin d, eucPartial i v x * eucPartial j h x * eucHessian i j v x) := by
    have hL_eq : eucLangevinOp h v =
        eucLaplacian v - fun y ↦ ⟪eucGrad h y, eucGrad v y⟫_ℝ := rfl
    rw [inner_eucGrad_eq_sum, inner_eucGrad_eq_sum]
    have hsplit : (∑ i : Fin d, eucPartial i v x * eucGrad (eucLangevinOp h v) x i) =
        (∑ i : Fin d, eucPartial i v x * eucGrad (eucLaplacian v) x i) -
          ∑ i : Fin d, eucPartial i v x *
            eucPartial i (fun y ↦ ⟪eucGrad h y, eucGrad v y⟫_ℝ) x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eucGrad_coord, eucGrad_coord, hL_eq, eucPartial_sub_fun i hlap_diff hpair_diff]
      ring
    rw [hsplit]
    congr 1
    have hpart : ∀ i : Fin d,
        eucPartial i (fun y ↦ ⟪eucGrad h y, eucGrad v y⟫_ℝ) x =
          (∑ j : Fin d, eucHessian i j h x * eucPartial j v x) +
            ∑ j : Fin d, eucPartial j h x * eucHessian i j v x := fun i ↦ by
      rw [hpair_eq,
        eucPartial_finset_sum Finset.univ (fun j y ↦ eucPartial j h y * eucPartial j v y) i
          (fun j _ ↦ (hph_diff j).mul (hpv_diff j)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eucPartial_mul i (hph_diff j) (hpv_diff j), eucHessian_apply, eucHessian_apply]
    simp_rw [hpart, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcancel :
      (∑ i : Fin d, ∑ j : Fin d, eucPartial i v x * eucPartial j h x * eucHessian i j v x) =
        ∑ i : Fin d, ∑ j : Fin d, eucPartial i h x * eucPartial j v x * eucHessian i j v x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eucHessian_comm hv2 j i x]
    ring
  have hboch := eucLaplacian_norm_sq_eucGrad hv x
  rw [eucLangevinOp_apply, mul_sub, hterm1, hterm2, hcancel]
  linarith

end BochnerIdentity

/-! ### 4. Quadratic-Potential and Ornstein–Uhlenbeck Witnesses -/

section Witnesses

variable {d : ℕ}

private lemma eucPartial_half_norm_sq (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucPartial i (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x i := by
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • innerSL ℝ x ∘L ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    ((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)
  rw [eucPartial_apply, hf.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    conj_trivial, smul_eq_mul]
  ring

private lemma eucGrad_half_norm_sq (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
  ext i
  rw [eucGrad_coord, eucPartial_half_norm_sq]

private lemma eucHessian_half_norm_sq (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x =
      if i = j then 1 else 0 := by
  have h1 : eucPartial j (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
      fun y ↦ y j := funext fun y ↦ eucPartial_half_norm_sq j y
  rw [eucHessian_apply, h1, eucPartial_apply]
  let P : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) P x := P.hasFDerivAt
  rw [hproj.fderiv]
  change (EuclideanSpace.single i (1 : ℝ)) j = _
  rw [PiLp.single_apply]
  split_ifs with h₁ h₂ h₃
  · rfl
  · exact absurd h₁.symm h₂
  · exact absurd h₃.symm h₁
  · rfl

private lemma eucLaplacian_half_norm_sq (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = (d : ℝ) := by
  rw [eucLaplacian_apply]
  simp only [eucHessian_half_norm_sq, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Exact evaluation of `ProbabilityTheory.eucLangevinOp` for the quadratic potential
$q(x) = \frac{1}{2}\|x\|^2$ acting on itself: $\mathcal{L}_q q(x) = d - \|x\|^2$. -/
theorem eucLangevinOp_half_norm_sq (x : EuclideanSpace ℝ (Fin d)) :
    eucLangevinOp (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x =
      (d : ℝ) - ‖x‖ ^ 2 := by
  rw [eucLangevinOp_apply, eucLaplacian_half_norm_sq, eucGrad_half_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Concrete witness for `ProbabilityTheory.bochner_eucLangevinOp` on the quadratic potential
$h(x) = v(x) = \frac{1}{2}\|x\|^2$, yielding the exact Bakry–Émery quantity $d + \|x\|^2$. -/
theorem bochner_eucLangevinOp_half_norm_sq (x : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) *
        eucLangevinOp (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
          (fun y ↦ ‖eucGrad (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) y‖ ^ 2) x -
        ⟪eucGrad (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x,
          eucGrad (eucLangevinOp (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
            (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)) x⟫_ℝ =
      (d : ℝ) + ‖x‖ ^ 2 := by
  have hq3 : ContDiff ℝ 3 (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hq2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) :=
    hq3.of_le (by norm_num)
  rw [bochner_eucLangevinOp hq2 hq3 x]
  have hsum1 : (∑ i : Fin d, ∑ j : Fin d,
      (eucHessian i j (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x) ^ 2) =
      (d : ℝ) := by
    simp only [eucHessian_half_norm_sq, ite_pow, one_pow, zero_pow two_ne_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum2 : (∑ i : Fin d, ∑ j : Fin d,
      eucPartial i (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x *
        eucHessian i j (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x *
        eucPartial j (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x) =
      ‖x‖ ^ 2 := by
    simp only [eucPartial_half_norm_sq, eucHessian_half_norm_sq, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hsum1, hsum2]

/-- Concrete classical linear parabolic solution for the backward Ornstein–Uhlenbeck generator
$\partial_t u + \Delta u - \langle x, \nabla u \rangle = 0$ with quadratic terminal datum
$u(T, x) = \frac{1}{2}\|x\|^2$:
$$u(t, x) = e^{2(t - T)}\,\frac{1}{2}\|x\|^2 + \frac{d}{2}\bigl(1 - e^{2(t - T)}\bigr).$$ -/
theorem isClassicalLinearParabolicSolution_ornsteinUhlenbeck_half_norm_sq (T : ℝ) :
    IsClassicalLinearParabolicSolution T (fun _ : EuclideanSpace ℝ (Fin d) ↦ 1) (fun x ↦ -x) 0
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun t x ↦ Real.exp (2 * (t - T)) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) +
        ((d : ℝ) / 2) * (1 - Real.exp (2 * (t - T)))) := by
  have hderiv : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s ↦ Real.exp (2 * (s - T)) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) +
          ((d : ℝ) / 2) * (1 - Real.exp (2 * (s - T))))
        (Real.exp (2 * (t - T)) * (‖x‖ ^ 2 - (d : ℝ))) t := fun t x ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (2 * (s - T)))
        (Real.exp (2 * (t - T)) * 2) t := by
      have hlin : HasDerivAt (fun s ↦ 2 * (s - T)) 2 t := by
        simpa using ((hasDerivAt_id t).sub_const T).const_mul 2
      exact hlin.exp
    have h1 : HasDerivAt (fun s ↦ Real.exp (2 * (s - T)) * ((1 / 2 : ℝ) * ‖x‖ ^ 2))
        ((Real.exp (2 * (t - T)) * 2) * ((1 / 2 : ℝ) * ‖x‖ ^ 2)) t :=
      hexp.mul_const _
    have h2 : HasDerivAt (fun s ↦ ((d : ℝ) / 2) * (1 - Real.exp (2 * (s - T))))
        (((d : ℝ) / 2) * (-(Real.exp (2 * (t - T)) * 2))) t := by
      simpa using (hexp.const_sub 1).const_mul ((d : ℝ) / 2)
    convert h1.add h2 using 1
    ring
  have hq2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  rw [isClassicalLinearParabolicSolution_iff]
  refine ⟨?_, fun t _ ↦ ?_, fun t _ x ↦ (hderiv t x).differentiableAt, fun t _ x ↦ ?_,
    fun x ↦ by simp⟩
  · have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (2 * (p.1 - T)) * ((1 / 2 : ℝ) * ‖p.2‖ ^ 2) +
          ((d : ℝ) / 2) * (1 - Real.exp (2 * (p.1 - T)))) := by
      have hexp : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          Real.exp (2 * (p.1 - T))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
      exact (hexp.mul (continuous_const.mul (continuous_snd.norm.pow 2))).add
        (continuous_const.mul (continuous_const.sub hexp))
    exact hcont.continuousOn
  · exact (hq2.const_smul (Real.exp (2 * (t - T)))).add contDiff_const
  · have hneg : (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) =
        fun y ↦ -eucGrad (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) y :=
      funext fun y ↦ by rw [eucGrad_half_norm_sq]
    have hsplit : (fun y : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (2 * (t - T)) * ((1 / 2 : ℝ) * ‖y‖ ^ 2) +
            ((d : ℝ) / 2) * (1 - Real.exp (2 * (t - T)))) =
        (Real.exp (2 * (t - T)) •
          fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) +
        (fun _ ↦ ((d : ℝ) / 2) * (1 - Real.exp (2 * (t - T)))) := rfl
    have hq_smul : ContDiff ℝ 2 (Real.exp (2 * (t - T)) •
        fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) :=
      hq2.const_smul (Real.exp (2 * (t - T)))
    simp only [eucParabolicOp_apply, Pi.zero_apply, add_zero]
    rw [(hderiv t x).deriv, hsplit,
      eucDiffusionGenerator_add _ _ hq_smul contDiff_const x,
      eucDiffusionGenerator_smul, eucDiffusionGenerator_const, add_zero, hneg,
      eucDiffusionGenerator_one_neg_eucGrad, eucLangevinOp_half_norm_sq]
    ring

/-- Concrete classical parabolic solution witness for
`ProbabilityTheory.IsClassicalParabolicSolution` (backward Ornstein–Uhlenbeck equation with
quadratic terminal datum). -/
theorem isClassicalParabolicSolution_ornsteinUhlenbeck_half_norm_sq (T : ℝ) :
    IsClassicalParabolicSolution T (fun _ : EuclideanSpace ℝ (Fin d) ↦ 1) (fun x ↦ -x)
      (fun _ _ _ _ ↦ 0)
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun t x ↦ Real.exp (2 * (t - T)) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) +
        ((d : ℝ) / 2) * (1 - Real.exp (2 * (t - T)))) :=
  (isClassicalLinearParabolicSolution_ornsteinUhlenbeck_half_norm_sq
    T).toIsClassicalParabolicSolution

/-- Negative regularity witness: for $T > 0$, the discontinuous jump function
$u(t, x) = \mathbf{1}_{t < T}$ is not a classical linear parabolic solution on
$[0, T] \times \mathbb{R}^d$, even though its pointwise PDE and terminal value vanish. -/
theorem not_isClassicalLinearParabolicSolution_jump {T : ℝ} (hT : 0 < T)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ¬ IsClassicalLinearParabolicSolution T a b 0 0
      (fun t (_ : EuclideanSpace ℝ (Fin d)) ↦ if t < T then (1 : ℝ) else 0) := by
  intro h
  rw [isClassicalLinearParabolicSolution_iff] at h
  have hcont := h.1 (T, (0 : EuclideanSpace ℝ (Fin d))) ⟨⟨hT.le, le_rfl⟩, trivial⟩
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (1 / 2) (by norm_num)
  let t : ℝ := T - min (T / 2) (δ / 2)
  have hmin_pos : 0 < min (T / 2) (δ / 2) := lt_min (half_pos hT) (half_pos hδ)
  have ht_mem : (t, (0 : EuclideanSpace ℝ (Fin d))) ∈ Set.Icc 0 T ×ˢ Set.univ := by
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · have : min (T / 2) (δ / 2) ≤ T / 2 := min_le_left _ _
      linarith
    · linarith
  have hdist : dist (t, (0 : EuclideanSpace ℝ (Fin d)))
      (T, (0 : EuclideanSpace ℝ (Fin d))) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
    have hsub : t - T = -min (T / 2) (δ / 2) := by simp [t]
    rw [hsub, abs_neg, abs_of_pos hmin_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hlt := hball ht_mem hdist
  have htT : t < T := by linarith
  simp only [Function.uncurry_apply_pair, htT, ↓reduceIte, lt_irrefl, Real.dist_eq, sub_zero,
    abs_one] at hlt
  norm_num at hlt

end Witnesses

/-! ### 5. Parabolic Maximum Principle and Ornstein–Uhlenbeck Uniqueness -/

section ParabolicUniqueness

private lemma deriv_nonpos_of_isMaxOn_Icc_right {g : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀ : t₀ < T) (hg : DifferentiableAt ℝ g t₀)
    (hmax : ∀ s ∈ Set.Icc t₀ T, g s ≤ g t₀) :
    deriv g t₀ ≤ 0 := by
  have htend := hg.hasDerivAt.tendsto_slope_zero_right
  have hle : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), h⁻¹ • (g (t₀ + h) - g t₀) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht₀)] with h hh
    have hs : t₀ + h ∈ Set.Icc t₀ T := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.1.le)
      (sub_nonpos.mpr (hmax (t₀ + h) hs))
  exact le_of_tendsto htend hle

private lemma ouBarrier_generator_le {d : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    eucDiffusionGenerator (fun _ ↦ 1) (fun y ↦ -y)
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖y‖ ^ 2) ^ (q + 2)) x ≤
      (2 * ((q + 2 : ℕ) : ℝ) * (d : ℝ) + 4 * ((q + 2 : ℕ) : ℝ) ^ 2) *
        (1 + ‖x‖ ^ 2) ^ (q + 2) := by
  let m : ℕ := q + 2
  let f : ℝ → ℝ := fun u ↦ (1 + 2 * u) ^ m
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  have hcomp : (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖y‖ ^ 2) ^ (q + 2)) =
      fun y ↦ f (h y) := by
    ext y
    change (1 + ‖y‖ ^ 2) ^ m = (1 + 2 * ((1 / 2 : ℝ) * ‖y‖ ^ 2)) ^ m
    ring
  have hh2 : ContDiff ℝ 2 h := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hf1 : ∀ u : ℝ, HasDerivAt f (2 * (m : ℝ) * (1 + 2 * u) ^ (q + 1)) u := fun u ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul 2).const_add 1
    have hpow : HasDerivAt (fun s : ℝ ↦ (1 + 2 * s) ^ m)
        ((m : ℝ) * (1 + 2 * u) ^ (m - 1) * 2) u := hlin.pow m
    have hm1 : m - 1 = q + 1 := by omega
    rw [hm1] at hpow
    convert hpow using 1
    ring
  have hf_deriv : deriv f = fun u ↦ 2 * (m : ℝ) * (1 + 2 * u) ^ (q + 1) :=
    funext fun u ↦ (hf1 u).deriv
  have hf2 : ∀ u : ℝ,
      HasDerivAt (deriv f) (4 * (m : ℝ) * ((q + 1 : ℕ) : ℝ) * (1 + 2 * u) ^ q) u := fun u ↦ by
    rw [hf_deriv]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul 2).const_add 1
    have hpow : HasDerivAt (fun s : ℝ ↦ (1 + 2 * s) ^ (q + 1))
        (((q + 1 : ℕ) : ℝ) * (1 + 2 * u) ^ ((q + 1) - 1) * 2) u := hlin.pow (q + 1)
    have hq0 : (q + 1) - 1 = q := by omega
    rw [hq0] at hpow
    convert hpow.const_mul (2 * (m : ℝ)) using 1
    ring
  have hneg : (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) = fun y ↦ -eucGrad h y :=
    funext fun y ↦ by rw [eucGrad_half_norm_sq]
  have hgrad : eucGrad (fun y ↦ f (h y)) x =
      (2 * (m : ℝ) * (1 + ‖x‖ ^ 2) ^ (q + 1)) • x := by
    rw [eucGrad_comp_scalar (hf1 (h x)).differentiableAt
      ((hh2.contDiffAt (x := x)).differentiableAt (by norm_num)),
      (hf1 (h x)).deriv, eucGrad_half_norm_sq]
    congr 1
    simp only [h]
    ring
  have hlap : eucLaplacian (fun y ↦ f (h y)) x =
      4 * (m : ℝ) * ((q + 1 : ℕ) : ℝ) * (1 + ‖x‖ ^ 2) ^ q * ‖x‖ ^ 2 +
        2 * (m : ℝ) * (1 + ‖x‖ ^ 2) ^ (q + 1) * (d : ℝ) := by
    rw [eucLaplacian_comp_scalar hh2
      (Filter.Eventually.of_forall fun y ↦ (hf1 (h y)).differentiableAt)
      (hf2 (h x)).differentiableAt,
      (hf2 (h x)).deriv, (hf1 (h x)).deriv, eucGrad_half_norm_sq, eucLaplacian_half_norm_sq]
    simp only [h]
    ring
  rw [hcomp, hneg, eucDiffusionGenerator_one_neg_eucGrad, eucLangevinOp_apply,
    eucGrad_half_norm_sq, hgrad, hlap, inner_smul_right, real_inner_self_eq_norm_sq]
  set r : ℝ := 1 + ‖x‖ ^ 2
  have hr1 : 1 ≤ r := by simp only [r]; linarith [sq_nonneg ‖x‖]
  have hr0 : 0 ≤ r := by linarith
  have hdrift_nn : 0 ≤ 2 * (m : ℝ) * r ^ (q + 1) * ‖x‖ ^ 2 := by positivity
  have hterm1 : 4 * (m : ℝ) * ((q + 1 : ℕ) : ℝ) * r ^ q * ‖x‖ ^ 2 ≤
      4 * (m : ℝ) ^ 2 * r ^ (q + 2) := by
    have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ (q + 1)
    have hrq : r ^ q * ‖x‖ ^ 2 ≤ r ^ (q + 2) := by
      have h1 : r ^ q * ‖x‖ ^ 2 ≤ r ^ q * r :=
        mul_le_mul_of_nonneg_left (by simp only [r]; linarith) (pow_nonneg hr0 q)
      have h2 : r ^ (q + 1) ≤ r ^ (q + 2) :=
        pow_le_pow_right₀ hr1 (Nat.le_succ (q + 1))
      simpa [pow_succ] using h1.trans h2
    have hcoeff : 4 * (m : ℝ) * ((q + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    calc 4 * (m : ℝ) * ((q + 1 : ℕ) : ℝ) * r ^ q * ‖x‖ ^ 2
        = (4 * (m : ℝ) * ((q + 1 : ℕ) : ℝ)) * (r ^ q * ‖x‖ ^ 2) := by ring
      _ ≤ (4 * (m : ℝ) ^ 2) * r ^ (q + 2) :=
        mul_le_mul hcoeff hrq (by positivity) (by positivity)
  have hterm2 : 2 * (m : ℝ) * r ^ (q + 1) * (d : ℝ) ≤
      2 * (m : ℝ) * (d : ℝ) * r ^ (q + 2) := by
    have hpow : r ^ (q + 1) ≤ r ^ (q + 2) := pow_le_pow_right₀ hr1 (Nat.le_succ (q + 1))
    calc 2 * (m : ℝ) * r ^ (q + 1) * (d : ℝ)
        = (2 * (m : ℝ) * (d : ℝ)) * r ^ (q + 1) := by ring
      _ ≤ (2 * (m : ℝ) * (d : ℝ)) * r ^ (q + 2) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith

private lemma ouBarrier_parabolicOp_le {d : ℕ} (T : ℝ) (q : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    let lam : ℝ := 2 * ((q + 2 : ℕ) : ℝ) * (d : ℝ) + 4 * ((q + 2 : ℕ) : ℝ) ^ 2 + 1
    let ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun s y ↦ Real.exp (lam * (T - s)) * (1 + ‖y‖ ^ 2) ^ (q + 2)
    eucParabolicOp (fun _ ↦ 1) (fun y ↦ -y) ψ t x ≤ -ψ t x := by
  intro lam ψ
  have hdt : HasDerivAt (fun s ↦ ψ s x) (-lam * ψ t x) t := by
    have hlin : HasDerivAt (fun s ↦ lam * (T - s)) (-lam) t := by
      simpa using ((hasDerivAt_id t).const_sub T).const_mul lam
    convert (hlin.exp).mul_const ((1 + ‖x‖ ^ 2) ^ (q + 2)) using 1
    simp only [ψ]
    ring
  have hL : eucDiffusionGenerator (fun _ ↦ 1) (fun y ↦ -y) (ψ t) x ≤ (lam - 1) * ψ t x := by
    have hL_eq : eucDiffusionGenerator (fun _ ↦ 1) (fun y ↦ -y) (ψ t) x =
        Real.exp (lam * (T - t)) *
          eucDiffusionGenerator (fun _ ↦ 1) (fun y ↦ -y)
            (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖y‖ ^ 2) ^ (q + 2)) x :=
      eucDiffusionGenerator_smul (fun _ ↦ 1) (fun y ↦ -y) (Real.exp (lam * (T - t)))
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖y‖ ^ 2) ^ (q + 2)) x
    have hgen := ouBarrier_generator_le (d := d) q x
    have hmul := mul_le_mul_of_nonneg_left hgen (Real.exp_pos (lam * (T - t))).le
    calc eucDiffusionGenerator (fun _ ↦ 1) (fun y ↦ -y) (ψ t) x
        = Real.exp (lam * (T - t)) *
            eucDiffusionGenerator (fun _ ↦ 1) (fun y ↦ -y)
              (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖y‖ ^ 2) ^ (q + 2)) x := hL_eq
      _ ≤ Real.exp (lam * (T - t)) *
            ((2 * ((q + 2 : ℕ) : ℝ) * (d : ℝ) + 4 * ((q + 2 : ℕ) : ℝ) ^ 2) *
              (1 + ‖x‖ ^ 2) ^ (q + 2)) := hmul
      _ = (lam - 1) * ψ t x := by simp only [lam, ψ]; ring
  rw [eucParabolicOp_apply, hdt.deriv]
  linarith

private lemma nonpos_of_ornsteinUhlenbeck_zero {d : ℕ} {T : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsClassicalLinearParabolicSolution T (fun _ ↦ 1) (fun x ↦ -x) 0 0 w)
    {C : ℝ} {q : ℕ} (hC : 0 ≤ C)
    (hgrowth : ∀ t ∈ Set.Icc 0 T, ∀ x, w t x ≤ C * (1 + ‖x‖ ^ q)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, w t x ≤ 0 := by
  rw [isClassicalLinearParabolicSolution_iff] at hw
  rcases hw with ⟨hw_cont, hw_x, hw_t, hw_pde, hw_T⟩
  let lam : ℝ := 2 * ((q + 2 : ℕ) : ℝ) * (d : ℝ) + 4 * ((q + 2 : ℕ) : ℝ) ^ 2 + 1
  let ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s y ↦ Real.exp (lam * (T - s)) * (1 + ‖y‖ ^ 2) ^ (q + 2)
  have hlam_pos : 0 < lam := by positivity
  have hψ_pos : ∀ s y, 0 < ψ s y := fun s y ↦ by
    have : 0 < 1 + ‖y‖ ^ 2 := by positivity
    exact mul_pos (Real.exp_pos _) (pow_pos this _)
  have hψ_cont : Continuous (Function.uncurry ψ) := by
    have hexp : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (lam * (T - p.1))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_fst))
    exact hexp.mul ((continuous_const.add (continuous_snd.norm.pow 2)).pow (q + 2))
  have hψ_x : ∀ s, ContDiff ℝ 2 (ψ s) := fun s ↦
    contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).pow (q + 2))
  have hψ_t : ∀ s y, DifferentiableAt ℝ (fun r ↦ ψ r y) s := fun s y ↦ by
    have hlin : HasDerivAt (fun r ↦ lam * (T - r)) (-lam) s := by
      simpa using ((hasDerivAt_id s).const_sub T).const_mul lam
    exact ((hlin.exp).mul_const _).differentiableAt
  intro t ht x
  by_contra hpos
  push Not at hpos
  let ε : ℝ := w t x / (2 * ψ t x)
  have hε : 0 < ε := div_pos hpos (mul_pos two_pos (hψ_pos t x))
  let z : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ w s y - ε * ψ s y
  let R : ℝ := max 1 (max (2 * C / ε) (‖x‖ + 1))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRC : 2 * C / ε ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hRx : ‖x‖ + 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have htail : ∀ s ∈ Set.Icc 0 T, ∀ y : EuclideanSpace ℝ (Fin d), R ≤ ‖y‖ → z s y ≤ 0 := by
    intro s hs y hy
    have h1y : 1 ≤ ‖y‖ := le_trans hR1 hy
    have hy_le : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith
    have h1_le : 1 ≤ 1 + ‖y‖ ^ 2 := by nlinarith
    have hpow_q : ‖y‖ ^ q ≤ (1 + ‖y‖ ^ 2) ^ q := pow_le_pow_left₀ (norm_nonneg y) hy_le q
    have h1_pow : 1 ≤ (1 + ‖y‖ ^ 2) ^ q := one_le_pow₀ h1_le
    have hR_le_sq : R ≤ (1 + ‖y‖ ^ 2) ^ 2 := by
      have : R ≤ 1 + ‖y‖ ^ 2 := le_trans hy hy_le
      nlinarith
    have h2C : 2 * C ≤ ε * R := (div_le_iff₀ hε).mp hRC |> fun h ↦ by linarith
    have hexp_ge : 1 ≤ Real.exp (lam * (T - s)) :=
      Real.one_le_exp (mul_nonneg hlam_pos.le (sub_nonneg.mpr hs.2))
    have hψ_ge : (1 + ‖y‖ ^ 2) ^ (q + 2) ≤ ψ s y := by
      simpa [ψ] using mul_le_mul_of_nonneg_right hexp_ge (pow_nonneg (by positivity) (q + 2))
    have hbound : C * (1 + ‖y‖ ^ q) ≤ ε * ψ s y := by
      calc C * (1 + ‖y‖ ^ q)
          ≤ C * (2 * (1 + ‖y‖ ^ 2) ^ q) :=
            mul_le_mul_of_nonneg_left (by linarith) hC
        _ = (2 * C) * (1 + ‖y‖ ^ 2) ^ q := by ring
        _ ≤ (ε * R) * (1 + ‖y‖ ^ 2) ^ q :=
            mul_le_mul_of_nonneg_right h2C (by positivity)
        _ ≤ (ε * (1 + ‖y‖ ^ 2) ^ 2) * (1 + ‖y‖ ^ 2) ^ q :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le_sq hε.le) (by positivity)
        _ = ε * (1 + ‖y‖ ^ 2) ^ (q + 2) := by rw [pow_add]; ring
        _ ≤ ε * ψ s y := mul_le_mul_of_nonneg_left hψ_ge hε.le
    have hw_le := hgrowth s hs y
    change w s y - ε * ψ s y ≤ 0
    linarith
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ Metric.closedBall 0 R
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R)
  have htx_mem : (t, x) ∈ K := ⟨ht, by rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩
  have hK_sub : K ⊆ Set.Icc 0 T ×ˢ Set.univ :=
    Set.prod_mono_right (Set.subset_univ _)
  have hz_cont : ContinuousOn (Function.uncurry z) K := by
    have huncurry : Function.uncurry z =
        Function.uncurry w - fun p ↦ ε * Function.uncurry ψ p := by
      ext ⟨s, y⟩; rfl
    rw [huncurry]
    exact (hw_cont.mono hK_sub).sub (continuous_const.mul hψ_cont).continuousOn
  obtain ⟨⟨t₀, x₀⟩, hp₀_mem, hmax⟩ := hK_comp.exists_isMaxOn ⟨(t, x), htx_mem⟩ hz_cont
  have hmax_le : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      z s y ≤ z t₀ x₀ := fun s hs y hy ↦ isMaxOn_iff.mp hmax (s, y) ⟨hs, hy⟩
  have hz_pos : 0 < z t₀ x₀ := by
    have hzx : 0 < z t x := by
      have hεψ : ε * ψ t x = w t x / 2 := by
        simp only [ε]
        field_simp [(hψ_pos t x).ne']
      change 0 < w t x - ε * ψ t x
      linarith
    exact lt_of_lt_of_le hzx (hmax_le t ht x htx_mem.2)
  have ht₀_lt : t₀ < T := by
    by_contra hge
    push Not at hge
    have ht₀_eq : t₀ = T := le_antisymm hp₀_mem.1.2 hge
    have hzT : z t₀ x₀ = -ε * ψ T x₀ := by
      change w t₀ x₀ - ε * ψ t₀ x₀ = -ε * ψ T x₀
      rw [ht₀_eq, hw_T x₀]
      simp
    have hneg : -ε * ψ T x₀ < 0 := by nlinarith [hψ_pos T x₀]
    linarith
  have ht₀_Ico : t₀ ∈ Set.Ico 0 T := ⟨hp₀_mem.1.1, ht₀_lt⟩
  have hx₀_lt : ‖x₀‖ < R := by
    by_contra hge
    push Not at hge
    linarith [htail t₀ hp₀_mem.1 x₀ hge]
  have hx_localMax : IsLocalMax (z t₀) x₀ := by
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∈ nhds x₀ :=
      Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right])
    filter_upwards [hball] with y hy
    exact hmax_le t₀ hp₀_mem.1 y (Metric.ball_subset_closedBall hy)
  have hz_x2 : ContDiff ℝ 2 (z t₀) := (hw_x t₀ ht₀_Ico).sub ((hψ_x t₀).const_smul ε)
  have hz_t_diff : DifferentiableAt ℝ (fun s ↦ z s x₀) t₀ :=
    (hw_t t₀ ht₀_Ico x₀).sub ((hψ_t t₀ x₀).const_mul ε)
  have hdt_le : deriv (fun s ↦ z s x₀) t₀ ≤ 0 :=
    deriv_nonpos_of_isMaxOn_Icc_right ht₀_lt hz_t_diff fun s hs ↦
      hmax_le s ⟨le_trans hp₀_mem.1.1 hs.1, hs.2⟩ x₀ hp₀_mem.2
  have hgrad_zero : eucGrad (z t₀) x₀ = 0 := by
    ext i
    rw [eucGrad_coord, eucPartial_apply, hx_localMax.fderiv_eq_zero]
    simp
  have hlap_le : eucLaplacian (z t₀) x₀ ≤ 0 := by
    rw [eucLaplacian_eq_laplacian hz_x2 x₀]
    exact TauCeti.laplacian_nonpos_of_isLocalMax hz_x2.contDiffAt hx_localMax
  have hneg_grad : (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) =
      fun y ↦ -eucGrad (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) y :=
    funext fun y ↦ by rw [eucGrad_half_norm_sq]
  have hL_le : eucDiffusionGenerator (fun _ ↦ 1) (fun y ↦ -y) (z t₀) x₀ ≤ 0 := by
    rw [hneg_grad, eucDiffusionGenerator_one_neg_eucGrad, eucLangevinOp_apply, hgrad_zero,
      inner_zero_right, sub_zero]
    exact hlap_le
  have hpar_le : eucParabolicOp (fun _ ↦ 1) (fun y ↦ -y) z t₀ x₀ ≤ 0 := by
    rw [eucParabolicOp_apply]
    linarith
  have hpar_eq : eucParabolicOp (fun _ ↦ 1) (fun y ↦ -y) z t₀ x₀ =
      eucParabolicOp (fun _ ↦ 1) (fun y ↦ -y) w t₀ x₀ -
        ε * eucParabolicOp (fun _ ↦ 1) (fun y ↦ -y) ψ t₀ x₀ := by
    have hdt_eq : deriv (fun s ↦ z s x₀) t₀ =
        deriv (fun s ↦ w s x₀) t₀ - ε * deriv (fun s ↦ ψ s x₀) t₀ := by
      have h1 : HasDerivAt (fun s ↦ w s x₀) (deriv (fun s ↦ w s x₀) t₀) t₀ :=
        (hw_t t₀ ht₀_Ico x₀).hasDerivAt
      have h2 : HasDerivAt (fun s ↦ ε * ψ s x₀) (ε * deriv (fun s ↦ ψ s x₀) t₀) t₀ :=
        (hψ_t t₀ x₀).hasDerivAt.const_mul ε
      exact (h1.sub h2).deriv
    have hL_eq : eucDiffusionGenerator (fun _ ↦ 1) (fun y ↦ -y) (z t₀) x₀ =
        eucDiffusionGenerator (fun _ ↦ 1) (fun y ↦ -y) (w t₀) x₀ -
          ε * eucDiffusionGenerator (fun _ ↦ 1) (fun y ↦ -y) (ψ t₀) x₀ := by
      have hz_split : z t₀ = w t₀ - ε • ψ t₀ := rfl
      have hεψ_x : ContDiff ℝ 2 (ε • ψ t₀) := (hψ_x t₀).const_smul ε
      rw [hz_split, eucDiffusionGenerator_sub _ _ (hw_x t₀ ht₀_Ico) hεψ_x,
        eucDiffusionGenerator_smul]
    simp only [eucParabolicOp_apply]
    rw [hdt_eq, hL_eq]
    ring
  have hw_par_zero : eucParabolicOp (fun _ ↦ 1) (fun y ↦ -y) w t₀ x₀ = 0 := by
    simpa using hw_pde t₀ ht₀_Ico x₀
  have hψ_par_le := ouBarrier_parabolicOp_le (d := d) T q t₀ x₀
  have hpar_pos : 0 < eucParabolicOp (fun _ ↦ 1) (fun y ↦ -y) z t₀ x₀ := by
    rw [hpar_eq, hw_par_zero, zero_sub]
    have hneg_pos : 0 < ε * ψ t₀ x₀ := mul_pos hε (hψ_pos t₀ x₀)
    have hmul : ε * eucParabolicOp (fun _ ↦ 1) (fun y ↦ -y) ψ t₀ x₀ ≤ -(ε * ψ t₀ x₀) := by
      nlinarith [hψ_par_le]
    linarith
  linarith

/-- Phragmén–Lindelöf parabolic maximum-principle uniqueness for the backward Ornstein–Uhlenbeck
linear parabolic terminal-value problem: any two classical solutions on $[0, T] \times \mathbb{R}^d$
with identical source and terminal datum whose difference grows at most polynomially in $\|x\|$
coincide everywhere on $[0, T] \times \mathbb{R}^d$. -/
theorem IsClassicalLinearParabolicSolution.eqOn_Icc_of_ornsteinUhlenbeck {d : ℕ} {T : ℝ}
    {source : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : IsClassicalLinearParabolicSolution T (fun _ ↦ 1) (fun x ↦ -x) source g u₁)
    (hu₂ : IsClassicalLinearParabolicSolution T (fun _ ↦ 1) (fun x ↦ -x) source g u₂)
    (hgrowth : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x, |u₁ t x - u₂ t x| ≤ C * (1 + ‖x‖ ^ q)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u₁ t x = u₂ t x := by
  obtain ⟨C, q, hC, hbound⟩ := hgrowth
  have hsub₁ : IsClassicalLinearParabolicSolution T (fun _ ↦ 1) (fun x ↦ -x) 0 0 (u₁ - u₂) := by
    simpa only [sub_self] using hu₁.sub hu₂
  have hsub₂ : IsClassicalLinearParabolicSolution T (fun _ ↦ 1) (fun x ↦ -x) 0 0 (u₂ - u₁) := by
    simpa only [sub_self] using hu₂.sub hu₁
  have hle₁ := nonpos_of_ornsteinUhlenbeck_zero hsub₁ hC fun t ht x ↦
    le_trans (le_abs_self (u₁ t x - u₂ t x)) (hbound t ht x)
  have hle₂ := nonpos_of_ornsteinUhlenbeck_zero hsub₂ hC fun t ht x ↦ by
    have h1 : (u₂ - u₁) t x ≤ |u₁ t x - u₂ t x| := by
      change u₂ t x - u₁ t x ≤ |u₁ t x - u₂ t x|
      rw [abs_sub_comm]
      exact le_abs_self _
    exact le_trans h1 (hbound t ht x)
  intro t ht x
  have h1 : u₁ t x - u₂ t x ≤ 0 := hle₁ t ht x
  have h2 : u₂ t x - u₁ t x ≤ 0 := hle₂ t ht x
  linarith

end ParabolicUniqueness

end ProbabilityTheory
