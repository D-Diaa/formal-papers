module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Worst-Case Information Complexity, Adaptive Symmetrization, and Polynomial Tractability

Abstract framework of worst-case information-based complexity for approximating real-valued
operators $I : F \to \mathbb{R}$ over subsets $B \subseteq F$ of functions on a domain $\Omega$
from $n$ function evaluations. All results in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Quadrature.SampleRule`: $n$-point linear sampling (quadrature) rule on a domain
  $\Omega$, with evaluation `PaperLib.Quadrature.SampleRule.eval`, $\ell^1$ weight norm
  `PaperLib.Quadrature.SampleRule.weightNorm`, zero rule `PaperLib.Quadrature.SampleRule.zero`,
  and zero-weight padding `PaperLib.Quadrature.SampleRule.castLE`.
* `PaperLib.Quadrature.worstCaseError`, `PaperLib.Quadrature.minimalError`: worst-case error of a
  linear sampling rule and $n$-th minimal worst-case linear error.
* `PaperLib.Quadrature.AdaptiveRule`: $n$-step adaptive nonlinear evaluation tree, with
  zero-response node trajectory `PaperLib.Quadrature.AdaptiveRule.zeroNodes`, linear embedding
  `PaperLib.Quadrature.SampleRule.toAdaptiveRule`, `PaperLib.Quadrature.adaptiveWorstCaseError`,
  and `PaperLib.Quadrature.adaptiveMinimalError`.
* `PaperLib.Quadrature.infoComplexity`: worst-case linear information complexity
  $n(\varepsilon, I, B) \in \mathbb{N} \cup \{\infty\}$.
* `PaperLib.Quadrature.IsPolynomiallyTractable`,
  `PaperLib.Quadrature.IsStronglyPolynomiallyTractable`: polynomial and strong polynomial
  tractability for dimension-indexed problem families.
* `PaperLib.Quadrature.originEvalFunctional`, `PaperLib.Quadrature.contCubeUnitBall`,
  `PaperLib.Quadrature.originEvalRule`: concrete origin-evaluation benchmark on
  $C([0, 1]^d, \mathbb{R})$.

## Main results

* `PaperLib.Quadrature.minimalError_anti`, `PaperLib.Quadrature.minimalError_zero_eq`,
  `PaperLib.Quadrature.abs_le_worstCaseError_of_apply_eq_zero`,
  `PaperLib.Quadrature.le_minimalError_of_forall_nodes`: monotonicity, initial error identity, and
  zero-kernel lower bounds for linear sampling rules.
* `PaperLib.Quadrature.adaptiveMinimalError_le_minimalError`,
  `PaperLib.Quadrature.abs_le_adaptiveWorstCaseError_of_apply_eq_zero`,
  `PaperLib.Quadrature.le_adaptiveMinimalError_of_forall_nodes`: Bakhvalov's symmetric lower bound
  for adaptive nonlinear algorithms.
* `PaperLib.Quadrature.IsStronglyPolynomiallyTractable.isPolynomiallyTractable`,
  `PaperLib.Quadrature.isStronglyPolynomiallyTractable_iff_exists_polynomial`,
  `PaperLib.Quadrature.isStronglyPolynomiallyTractable_iff_minimalError`,
  `PaperLib.Quadrature.not_isStronglyPolynomiallyTractable_of_tendsto_minimalError`: tractability
  equivalences and asymptotic minimal-error barrier.
* `PaperLib.Quadrature.isStronglyPolynomiallyTractable_originEvalFunctional`: strong polynomial
  tractability of origin evaluation on $C([0, 1]^d, \mathbb{R})$.

## References

* Erich Novak and Henryk Woźniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Press, 2008 (`doi:10.4171/026`).
* Erich Novak, *Deterministic and Stochastic Error Bounds in Numerical Analysis*, Springer, 1988
  (`doi:10.1007/bfb0079792`).
* Henryk Woźniakowski, *Tractability of Multivariate Problems*, in *Foundations of Computational
  Mathematics, Hong Kong 2008*, Cambridge University Press, 2009
  (`doi:10.1017/cbo9781139107068.009`).
* Erich Novak, *On the Power of Adaption*, Journal of Complexity, 1996
  (`doi:10.1006/jcom.1996.0015`).
* Nikolai S. Bakhvalov, *On the optimality of linear methods for operator approximation in convex
  classes of functions*, USSR Computational Mathematics and Mathematical Physics, 1971
  (`doi:10.1016/0041-5553(71)90017-6`).

## Tags

information-based complexity, quadrature, worst-case error, adaptive algorithms, Bakhvalov's
theorem, polynomial tractability, strong polynomial tractability
-/

public section

noncomputable section

open scoped ENNReal Polynomial Topology

namespace PaperLib.Quadrature

/-! ### 1. Linear $n$-Point Sampling Rules -/

/-- An $n$-point linear sampling (quadrature) rule on a domain $\Omega$, specified by $n$ sample
nodes in $\Omega$ and $n$ real quadrature weights. -/
@[ext]
structure SampleRule (n : ℕ) (Ω : Type*) where
  /-- The $n$ sample points in $\Omega$. -/
  nodes : Fin n → Ω
  /-- The $n$ real weights associated with the sample points. -/
  weights : Fin n → ℝ

namespace SampleRule

/-- Evaluate an $n$-point linear sampling rule $A$ on a real-valued function $f$ via
$\sum_{j=0}^{n-1} a_j f(x_j)$. -/
def eval {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ] (A : SampleRule n Ω) (f : F) : ℝ :=
  ∑ j : Fin n, A.weights j * f (A.nodes j)

/-- Definitional unfolding of `PaperLib.Quadrature.SampleRule.eval`. -/
theorem eval_def {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ] (A : SampleRule n Ω) :
    A.eval (F := F) = fun f ↦ ∑ j : Fin n, A.weights j * f (A.nodes j) := by rfl

@[grind =]
theorem eval_apply {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ] (A : SampleRule n Ω) (f : F) :
    A.eval f = ∑ j : Fin n, A.weights j * f (A.nodes j) := by rfl

@[simp, grind =]
theorem eval_mk {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (x : Fin n → Ω) (w : Fin n → ℝ) (f : F) :
    (SampleRule.mk x w).eval f = ∑ j : Fin n, w j * f (x j) := by rfl

/-- Two functions taking equal values at all nodes of $A$ have identical `SampleRule.eval`. -/
theorem eval_congr {n : ℕ} {Ω F₁ F₂ : Type*} [FunLike F₁ Ω ℝ] [FunLike F₂ Ω ℝ]
    (A : SampleRule n Ω) {f : F₁} {g : F₂}
    (hfg : ∀ j : Fin n, f (A.nodes j) = g (A.nodes j)) :
    A.eval f = A.eval g :=
  Finset.sum_congr rfl fun j _ ↦ by rw [hfg j]

/-- If $f$ vanishes at every sample node of $A$, then $A(f) = 0$. -/
theorem eval_eq_zero_of_forall_apply_eq_zero {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (A : SampleRule n Ω) {f : F} (hf : ∀ j : Fin n, f (A.nodes j) = 0) :
    A.eval f = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by rw [hf j, mul_zero]

/-- The $\ell^1$ weight norm $\sum_{j=0}^{n-1} |a_j|$ of an $n$-point linear sampling rule. -/
def weightNorm {n : ℕ} {Ω : Type*} (A : SampleRule n Ω) : ℝ :=
  ∑ j : Fin n, |A.weights j|

/-- Definitional unfolding of `PaperLib.Quadrature.SampleRule.weightNorm`. -/
theorem weightNorm_def {n : ℕ} {Ω : Type*} (A : SampleRule n Ω) :
    A.weightNorm = ∑ j : Fin n, |A.weights j| := by rfl

@[simp, grind =]
theorem weightNorm_mk {n : ℕ} {Ω : Type*} (x : Fin n → Ω) (w : Fin n → ℝ) :
    (SampleRule.mk x w).weightNorm = ∑ j : Fin n, |w j| := by rfl

/-- The $\ell^1$ weight norm of any linear sampling rule is nonnegative. -/
theorem weightNorm_nonneg {n : ℕ} {Ω : Type*} (A : SampleRule n Ω) :
    0 ≤ A.weightNorm :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Nodewise stability bound $|A(f)| \le \|A\|_1 M$ when $|f(x_j)| \le M$ at all nodes of $A$. -/
theorem abs_eval_le_weightNorm_mul_of_nodes {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (A : SampleRule n Ω) {f : F} {M : ℝ} (hf : ∀ j : Fin n, |f (A.nodes j)| ≤ M) :
    |A.eval f| ≤ A.weightNorm * M := by
  calc |A.eval f|
    _ ≤ ∑ j : Fin n, |A.weights j * f (A.nodes j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |A.weights j| * |f (A.nodes j)| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin n, |A.weights j| * M :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
    _ = A.weightNorm * M := by rw [← Finset.sum_mul, weightNorm_def]

/-- Uniform stability bound $|A(f)| \le \|A\|_1 M$ when $|f(x)| \le M$ for all $x \in \Omega$. -/
theorem abs_eval_le_weightNorm_mul {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (A : SampleRule n Ω) {f : F} {M : ℝ} (hf : ∀ x : Ω, |f x| ≤ M) :
    |A.eval f| ≤ A.weightNorm * M :=
  A.abs_eval_le_weightNorm_mul_of_nodes fun j ↦ hf (A.nodes j)

/-- The zero $n$-point linear sampling rule on a nonempty domain $\Omega$, assigning weight $0$ to
all $n$ indices. -/
def zero (n : ℕ) (Ω : Type*) [Nonempty Ω] : SampleRule n Ω where
  nodes := fun _ ↦ Classical.arbitrary Ω
  weights := 0

/-- Definitional unfolding of `PaperLib.Quadrature.SampleRule.zero`. -/
theorem zero_def (n : ℕ) (Ω : Type*) [Nonempty Ω] :
    SampleRule.zero n Ω = ⟨fun _ ↦ Classical.arbitrary Ω, 0⟩ := by rfl

@[simp, grind =]
theorem zero_weights {n : ℕ} {Ω : Type*} [Nonempty Ω] (j : Fin n) :
    (SampleRule.zero n Ω).weights j = 0 := by rfl

@[simp, grind =]
theorem weightNorm_zero (n : ℕ) (Ω : Type*) [Nonempty Ω] :
    (SampleRule.zero n Ω).weightNorm = 0 := by simp [weightNorm_def]

/-- Evaluating the zero $n$-point rule on any function returns $0$. -/
@[simp, grind =]
theorem eval_zero_rule {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ] [Nonempty Ω] (f : F) :
    (SampleRule.zero n Ω).eval f = 0 := by simp [eval_apply]

/-- Zero-weight padding extension of an $m$-point sampling rule to an $n$-point sampling rule for
$m \le n$ on a nonempty domain $\Omega$. -/
def castLE {m n : ℕ} {Ω : Type*} (hmn : m ≤ n) [Nonempty Ω]
    (A : SampleRule m Ω) : SampleRule n Ω where
  nodes := Function.extend (Fin.castLE hmn) A.nodes (fun _ ↦ Classical.arbitrary Ω)
  weights := Function.extend (Fin.castLE hmn) A.weights 0

/-- Definitional unfolding of `PaperLib.Quadrature.SampleRule.castLE`. -/
theorem castLE_def {m n : ℕ} {Ω : Type*} (hmn : m ≤ n) [Nonempty Ω] (A : SampleRule m Ω) :
    A.castLE hmn =
      ⟨Function.extend (Fin.castLE hmn) A.nodes (fun _ ↦ Classical.arbitrary Ω),
       Function.extend (Fin.castLE hmn) A.weights 0⟩ :=
  by rfl

/-- Zero-weight padding preserves the evaluation of a sampling rule on every function. -/
@[simp, grind =]
theorem eval_castLE {m n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ] [Nonempty Ω]
    (hmn : m ≤ n) (A : SampleRule m Ω) (f : F) :
    (A.castLE hmn).eval f = A.eval f := by
  rw [eval_apply, eval_apply]
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hmn
  have hinj : Function.Injective (Fin.castLE hmn) := emb.injective
  have hsub : Finset.map emb Finset.univ ⊆ (Finset.univ : Finset (Fin n)) :=
    Finset.subset_univ _
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ∉ Finset.map emb Finset.univ →
      (A.castLE hmn).weights j * f ((A.castLE hmn).nodes j) = 0 := by
    intro j _ hj
    have hno : ¬ ∃ i : Fin m, Fin.castLE hmn i = j := by
      rintro ⟨i, rfl⟩
      exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hw : (A.castLE hmn).weights j = 0 := by
      simpa [castLE_def] using Function.extend_apply' A.weights (0 : Fin n → ℝ) j hno
    rw [hw, zero_mul]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw : (A.castLE hmn).weights (emb i) = A.weights i :=
    hinj.extend_apply A.weights 0 i
  have hn : (A.castLE hmn).nodes (emb i) = A.nodes i :=
    hinj.extend_apply A.nodes (fun _ ↦ Classical.arbitrary Ω) i
  rw [hw, hn]

end SampleRule

/-! ### 2. Worst-Case Error of a Linear Sampling Rule -/

/-- Worst-case error $\sup_{f \in B} |I(f) - A(f)|$ of an $n$-point linear sampling rule $A$ for a
real-valued functional $I : F \to \mathbb{R}$ over a subset $B \subseteq F$. -/
def worstCaseError {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) (A : SampleRule n Ω) : ℝ :=
  sSup ((fun f : F ↦ |I f - A.eval f|) '' B)

/-- Definitional unfolding of `PaperLib.Quadrature.worstCaseError`. -/
theorem worstCaseError_def {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) (A : SampleRule n Ω) :
    worstCaseError I B A = sSup ((fun f : F ↦ |I f - A.eval f|) '' B) := by rfl

/-- The worst-case error of any linear sampling rule is nonnegative. -/
theorem worstCaseError_nonneg {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) (A : SampleRule n Ω) :
    0 ≤ worstCaseError I B A :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)

/-- Zero-weight padding preserves `worstCaseError`. -/
@[simp, grind =]
theorem worstCaseError_castLE {m n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ] [Nonempty Ω]
    (I : F → ℝ) (B : Set F) (hmn : m ≤ n) (A : SampleRule m Ω) :
    worstCaseError I B (A.castLE hmn) = worstCaseError I B A := by
  simp only [worstCaseError_def, SampleRule.eval_castLE]

/-- Uniform bounds on $|I(f)|$ and $\sup_{x \in \Omega} |f(x)|$ across $f \in B$ ensure that the
error set $\{|I(f) - A(f)| : f \in B\}$ is bounded above. -/
theorem bddAbove_worstCaseError_image {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    {I : F → ℝ} {B : Set F} (A : SampleRule n Ω)
    (hB : ∃ M₁ M₂ : ℝ, ∀ f ∈ B, |I f| ≤ M₁ ∧ ∀ x : Ω, |f x| ≤ M₂) :
    BddAbove ((fun f : F ↦ |I f - A.eval f|) '' B) := by
  rcases hB with ⟨M₁, M₂, hM⟩
  refine ⟨M₁ + A.weightNorm * M₂, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact (abs_sub (I f) (A.eval f)).trans
    (add_le_add (hM f hf).1 (A.abs_eval_le_weightNorm_mul (hM f hf).2))

/-- For every $f \in B$, $|I(f) - A(f)|$ is at most `worstCaseError I B A` when the error image is
bounded above. -/
theorem le_worstCaseError {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    {I : F → ℝ} {B : Set F} {A : SampleRule n Ω}
    (hbdd : BddAbove ((fun f : F ↦ |I f - A.eval f|) '' B)) {f : F} (hf : f ∈ B) :
    |I f - A.eval f| ≤ worstCaseError I B A :=
  le_csSup hbdd (Set.mem_image_of_mem _ hf)

/-- Upper bound criterion for `worstCaseError` by a nonnegative threshold $c \ge 0$. -/
theorem worstCaseError_le {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    {I : F → ℝ} {B : Set F} {A : SampleRule n Ω} {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ f ∈ B, |I f - A.eval f| ≤ c) :
    worstCaseError I B A ≤ c :=
  Real.sSup_le (by rintro _ ⟨f, hf, rfl⟩; exact hc f hf) hc0

/-- Zero-kernel lower bound: if $f \in B$ vanishes at every node of $A$, then
$|I(f)| \le \mathrm{err}(I, B, A)$. -/
theorem abs_le_worstCaseError_of_apply_eq_zero {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    {I : F → ℝ} {B : Set F} {A : SampleRule n Ω}
    (hbdd : BddAbove ((fun f : F ↦ |I f - A.eval f|) '' B))
    {f : F} (hf : f ∈ B) (hzero : ∀ j : Fin n, f (A.nodes j) = 0) :
    |I f| ≤ worstCaseError I B A := by
  have heval : A.eval f = 0 := A.eval_eq_zero_of_forall_apply_eq_zero hzero
  simpa [heval] using le_worstCaseError hbdd hf

/-- The worst-case error of the zero $n$-point rule equals the initial supremum
$\sup_{f \in B} |I(f)|$. -/
@[simp, grind =]
theorem worstCaseError_zero_rule {Ω F : Type*} [FunLike F Ω ℝ] [Nonempty Ω]
    (I : F → ℝ) (B : Set F) (n : ℕ) :
    worstCaseError I B (SampleRule.zero n Ω) = sSup ((fun f : F ↦ |I f|) '' B) := by
  simp only [worstCaseError_def, SampleRule.eval_zero_rule, sub_zero]

/-! ### 3. Minimal Linear Error $e(n, I, B)$ -/

/-- The $n$-th minimal worst-case linear error
$e(n, I, B) = \inf_{A \in \mathcal{A}_n^{\mathrm{lin}}(\Omega)} \mathrm{err}(I, B, A)$. -/
def minimalError {Ω F : Type*} [FunLike F Ω ℝ] (I : F → ℝ) (B : Set F) (n : ℕ) : ℝ :=
  sInf (Set.range (worstCaseError I B (n := n)))

/-- Definitional unfolding of `PaperLib.Quadrature.minimalError`. -/
theorem minimalError_def {Ω F : Type*} [FunLike F Ω ℝ] (I : F → ℝ) (B : Set F) (n : ℕ) :
    minimalError I B n = sInf (Set.range (worstCaseError I B (n := n))) := by rfl

/-- The set of worst-case errors of $n$-point linear rules is bounded below by $0$. -/
theorem bddBelow_range_worstCaseError {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) (n : ℕ) : BddBelow (Set.range (worstCaseError I B (n := n))) :=
  ⟨0, by rintro _ ⟨A, rfl⟩; exact worstCaseError_nonneg I B A⟩

/-- Lower bound criterion for `minimalError` on a nonempty domain $\Omega$. -/
theorem le_minimalError {Ω F : Type*} [FunLike F Ω ℝ] [Nonempty Ω] {I : F → ℝ} {B : Set F}
    {n : ℕ} {c : ℝ} (hc : ∀ A : SampleRule n Ω, c ≤ worstCaseError I B A) :
    c ≤ minimalError I B n :=
  le_csInf ⟨_, ⟨SampleRule.zero n Ω, rfl⟩⟩ (by rintro _ ⟨A, rfl⟩; exact hc A)

/-- On a nonempty domain $\Omega$, the $n$-th minimal linear error is nonnegative. -/
theorem minimalError_nonneg {Ω F : Type*} [FunLike F Ω ℝ] [Nonempty Ω]
    (I : F → ℝ) (B : Set F) (n : ℕ) : 0 ≤ minimalError I B n :=
  le_minimalError fun A ↦ worstCaseError_nonneg I B A

/-- The $n$-th minimal linear error is bounded above by the worst-case error of any $n$-point
linear rule. -/
theorem minimalError_le_worstCaseError {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) (A : SampleRule n Ω) : minimalError I B n ≤ worstCaseError I B A :=
  csInf_le (bddBelow_range_worstCaseError I B n) ⟨A, rfl⟩

/-- Antitonicity of minimal linear error: $e(n, I, B) \le e(m, I, B)$ whenever $m \le n$ on a
nonempty domain $\Omega$. -/
theorem minimalError_anti {Ω F : Type*} [FunLike F Ω ℝ] [Nonempty Ω]
    (I : F → ℝ) (B : Set F) {m n : ℕ} (hmn : m ≤ n) : minimalError I B n ≤ minimalError I B m :=
  le_minimalError fun A ↦
    (minimalError_le_worstCaseError I B (A.castLE hmn)).trans_eq (worstCaseError_castLE I B hmn A)

/-- Universal upper bound $e(n, I, B) \le \sup_{f \in B} |I(f)|$ via the zero $n$-point rule. -/
theorem minimalError_le_sSup_abs {Ω F : Type*} [FunLike F Ω ℝ] [Nonempty Ω]
    (I : F → ℝ) (B : Set F) (n : ℕ) : minimalError I B n ≤ sSup ((fun f : F ↦ |I f|) '' B) :=
  (minimalError_le_worstCaseError I B (SampleRule.zero n Ω)).trans_eq
    (worstCaseError_zero_rule I B n)

/-- At $n = 0$ sample evaluations on a nonempty domain $\Omega$, the minimal error equals the
initial error $\sup_{f \in B} |I(f)|$. -/
@[simp, grind =]
theorem minimalError_zero_eq {Ω F : Type*} [FunLike F Ω ℝ] [Nonempty Ω]
    (I : F → ℝ) (B : Set F) : minimalError I B 0 = sSup ((fun f : F ↦ |I f|) '' B) := by
  refine le_antisymm (minimalError_le_sSup_abs I B 0) (le_minimalError fun A ↦ ?_)
  have hA : A = SampleRule.zero 0 Ω := by ext j <;> exact Fin.elim0 j
  rw [hA, worstCaseError_zero_rule]

/-- Uniform zero-kernel lower bound for `minimalError`: if for every $n$-tuple of nodes in $\Omega$
there exists $f \in B$ vanishing at those nodes with $c \le |I(f)|$, then $c \le e(n, I, B)$. -/
theorem le_minimalError_of_forall_nodes {Ω F : Type*} [FunLike F Ω ℝ] [Nonempty Ω]
    {I : F → ℝ} {B : Set F} {n : ℕ} {c : ℝ}
    (hbdd : ∀ A : SampleRule n Ω, BddAbove ((fun f : F ↦ |I f - A.eval f|) '' B))
    (h : ∀ x : Fin n → Ω, ∃ f ∈ B, (∀ j : Fin n, f (x j) = 0) ∧ c ≤ |I f|) :
    c ≤ minimalError I B n :=
  le_minimalError fun A ↦ by
    rcases h A.nodes with ⟨f, hfB, hfx, hcf⟩
    exact hcf.trans (abs_le_worstCaseError_of_apply_eq_zero (hbdd A) hfB hfx)

/-! ### 4. Adaptive Nonlinear $n$-Step Algorithms and Bakhvalov's Symmetric Lower Bound -/

/-- An $n$-step adaptive nonlinear algorithm on $\Omega$, represented inductively as an evaluation
decision tree of depth $n$. -/
inductive AdaptiveRule (Ω : Type*) : ℕ → Type _
  /-- Output a real number directly using $0$ function evaluations. -/
  | done : ℝ → AdaptiveRule Ω 0
  /-- Query the input function at a point in $\Omega$ and branch on the returned real value. -/
  | step {n : ℕ} : Ω → (ℝ → AdaptiveRule Ω n) → AdaptiveRule Ω (n + 1)

namespace AdaptiveRule

/-- Recursively evaluate an $n$-step adaptive algorithm on an input function $f$. -/
def eval {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ] : AdaptiveRule Ω n → F → ℝ
  | .done y, _ => y
  | .step x next, f => (next (f x)).eval f

@[simp, grind =]
theorem eval_done {Ω F : Type*} [FunLike F Ω ℝ] (y : ℝ) (f : F) :
    (AdaptiveRule.done (Ω := Ω) y).eval f = y := by rfl

@[simp, grind =]
theorem eval_step {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (x : Ω) (next : ℝ → AdaptiveRule Ω n) (f : F) :
    (AdaptiveRule.step x next).eval f = (next (f x)).eval f := by rfl

/-- Two functions agreeing on all of $\Omega$ produce identical adaptive evaluations. -/
theorem eval_congr {n : ℕ} {Ω F₁ F₂ : Type*} [FunLike F₁ Ω ℝ] [FunLike F₂ Ω ℝ]
    (T : AdaptiveRule Ω n) {f : F₁} {g : F₂} (hfg : ∀ x : Ω, f x = g x) :
    T.eval f = T.eval g := by
  induction T with
  | done y => rfl
  | step x next ih => rw [eval_step, eval_step, hfg x, ih (g x)]

/-- The output produced by an adaptive algorithm $T$ when every queried function evaluation returns
$0$. -/
def zeroOutput {n : ℕ} {Ω : Type*} : AdaptiveRule Ω n → ℝ
  | .done y => y
  | .step _ next => (next 0).zeroOutput

@[simp, grind =]
theorem zeroOutput_done {Ω : Type*} (y : ℝ) :
    (AdaptiveRule.done (Ω := Ω) y).zeroOutput = y := by rfl

@[simp, grind =]
theorem zeroOutput_step {n : ℕ} {Ω : Type*} (x : Ω) (next : ℝ → AdaptiveRule Ω n) :
    (AdaptiveRule.step x next).zeroOutput = (next 0).zeroOutput := by rfl

/-- The zero-response node trajectory $(z_1, \dots, z_n) \in \Omega^n$ recording the $n$ points
queried by $T$ when every sample response equals $0$. -/
def zeroNodes {n : ℕ} {Ω : Type*} : AdaptiveRule Ω n → Fin n → Ω
  | .done _, j => Fin.elim0 j
  | .step x next, j => Fin.cases x (fun i ↦ (next 0).zeroNodes i) j

@[simp, grind =]
theorem zeroNodes_step_zero {n : ℕ} {Ω : Type*} (x : Ω) (next : ℝ → AdaptiveRule Ω n) :
    (AdaptiveRule.step x next).zeroNodes 0 = x := by rfl

@[simp, grind =]
theorem zeroNodes_step_succ {n : ℕ} {Ω : Type*}
    (x : Ω) (next : ℝ → AdaptiveRule Ω n) (i : Fin n) :
    (AdaptiveRule.step x next).zeroNodes i.succ = (next 0).zeroNodes i := by rfl

/-- Any function $f$ vanishing along the entire zero-response node trajectory `T.zeroNodes` causes
the adaptive algorithm $T$ to output `T.zeroOutput`. -/
theorem eval_eq_zeroOutput_of_forall_zeroNodes {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (T : AdaptiveRule Ω n) {f : F} (hf : ∀ j : Fin n, f (T.zeroNodes j) = 0) :
    T.eval f = T.zeroOutput := by
  induction T with
  | done y => rfl
  | step x next ih =>
    have hx : f x = 0 := hf 0
    rw [eval_step, hx, zeroOutput_step]
    exact ih 0 fun i ↦ hf (Fin.succ i)

/-- Post-compose a function $g : \mathbb{R} \to \mathbb{R}$ onto the leaf output of an $n$-step
adaptive algorithm. -/
def mapOutput {n : ℕ} {Ω : Type*} (g : ℝ → ℝ) : AdaptiveRule Ω n → AdaptiveRule Ω n
  | .done y => .done (g y)
  | .step x next => .step x fun y ↦ (next y).mapOutput g

@[simp, grind =]
theorem eval_mapOutput {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (g : ℝ → ℝ) (T : AdaptiveRule Ω n) (f : F) :
    (T.mapOutput g).eval f = g (T.eval f) := by
  induction T with
  | done y => rfl
  | step x _ ih => exact ih (f x)

end AdaptiveRule

namespace SampleRule

/-- Canonical embedding of an $n$-point linear sampling rule as an $n$-step non-adaptive
`AdaptiveRule`. -/
def toAdaptiveRule {Ω : Type*} : {n : ℕ} → SampleRule n Ω → AdaptiveRule Ω n
  | 0, _ => .done 0
  | _ + 1, A =>
    .step (A.nodes 0) fun y ↦
      (toAdaptiveRule ⟨fun i ↦ A.nodes i.succ, fun i ↦ A.weights i.succ⟩).mapOutput
        (fun s ↦ A.weights 0 * y + s)

/-- The embedded adaptive algorithm agrees pointwise with `SampleRule.eval`. -/
@[simp, grind =]
theorem eval_toAdaptiveRule {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (A : SampleRule n Ω) (f : F) :
    A.toAdaptiveRule.eval f = A.eval f := by
  induction n with
  | zero =>
    simp [toAdaptiveRule, eval_apply]
  | succ m ih =>
    simp only [toAdaptiveRule, AdaptiveRule.eval_step, AdaptiveRule.eval_mapOutput]
    rw [ih, eval_mk, eval_apply A, Fin.sum_univ_succ]

end SampleRule

/-- Worst-case error $\sup_{f \in B} |I(f) - A(f)|$ of an $n$-step adaptive nonlinear algorithm $A$
for $I : F \to \mathbb{R}$ over $B \subseteq F$. -/
def adaptiveWorstCaseError {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) (A : AdaptiveRule Ω n) : ℝ :=
  sSup ((fun f : F ↦ |I f - A.eval f|) '' B)

/-- Definitional unfolding of `PaperLib.Quadrature.adaptiveWorstCaseError`. -/
theorem adaptiveWorstCaseError_def {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) (A : AdaptiveRule Ω n) :
    adaptiveWorstCaseError I B A = sSup ((fun f : F ↦ |I f - A.eval f|) '' B) := by rfl

/-- The worst-case error of any adaptive algorithm is nonnegative. -/
theorem adaptiveWorstCaseError_nonneg {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) (A : AdaptiveRule Ω n) :
    0 ≤ adaptiveWorstCaseError I B A :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)

/-- Pointwise bound $|I(f) - A(f)| \le \mathrm{err}^{\mathrm{adap}}(I, B, A)$ for $f \in B$ when the
error set is bounded above. -/
theorem le_adaptiveWorstCaseError {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    {I : F → ℝ} {B : Set F} {A : AdaptiveRule Ω n}
    (hbdd : BddAbove ((fun f : F ↦ |I f - A.eval f|) '' B)) {f : F} (hf : f ∈ B) :
    |I f - A.eval f| ≤ adaptiveWorstCaseError I B A :=
  le_csSup hbdd (Set.mem_image_of_mem _ hf)

/-- Upper bound criterion for `adaptiveWorstCaseError` by $c \ge 0$. -/
theorem adaptiveWorstCaseError_le {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    {I : F → ℝ} {B : Set F} {A : AdaptiveRule Ω n} {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ f ∈ B, |I f - A.eval f| ≤ c) :
    adaptiveWorstCaseError I B A ≤ c :=
  Real.sSup_le (by rintro _ ⟨f, hf, rfl⟩; exact hc f hf) hc0

/-- Embedding a linear rule into `AdaptiveRule` preserves worst-case error. -/
@[simp, grind =]
theorem adaptiveWorstCaseError_toAdaptiveRule {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) (A : SampleRule n Ω) :
    adaptiveWorstCaseError I B A.toAdaptiveRule = worstCaseError I B A := by
  simp only [adaptiveWorstCaseError_def, worstCaseError_def, SampleRule.eval_toAdaptiveRule]

/-- The $n$-th minimal worst-case error over all $n$-step adaptive nonlinear algorithms whose error
on $B$ is bounded above. -/
def adaptiveMinimalError {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) (n : ℕ) : ℝ :=
  sInf (adaptiveWorstCaseError I B ''
    {A : AdaptiveRule Ω n | BddAbove ((fun f : F ↦ |I f - A.eval f|) '' B)})

/-- Definitional unfolding of `PaperLib.Quadrature.adaptiveMinimalError`. -/
theorem adaptiveMinimalError_def {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) (n : ℕ) :
    adaptiveMinimalError I B n =
      sInf (adaptiveWorstCaseError I B ''
        {A : AdaptiveRule Ω n | BddAbove ((fun f : F ↦ |I f - A.eval f|) '' B)}) := by rfl

/-- The set of worst-case errors of finite-error $n$-step adaptive algorithms is bounded below by
$0$. -/
theorem bddBelow_image_adaptiveWorstCaseError {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) (n : ℕ) :
    BddBelow (adaptiveWorstCaseError I B ''
      {A : AdaptiveRule Ω n | BddAbove ((fun f : F ↦ |I f - A.eval f|) '' B)}) :=
  ⟨0, by rintro _ ⟨A, _, rfl⟩; exact adaptiveWorstCaseError_nonneg I B A⟩

/-- Lower bound criterion for `adaptiveMinimalError` on a nonempty domain $\Omega$ when $|I|$ is
bounded above on $B$. -/
theorem le_adaptiveMinimalError {Ω F : Type*} [FunLike F Ω ℝ] [Nonempty Ω]
    {I : F → ℝ} {B : Set F} {n : ℕ} {c : ℝ}
    (hbdd₀ : BddAbove ((fun f : F ↦ |I f|) '' B))
    (hc : ∀ A : AdaptiveRule Ω n,
      BddAbove ((fun f : F ↦ |I f - A.eval f|) '' B) → c ≤ adaptiveWorstCaseError I B A) :
    c ≤ adaptiveMinimalError I B n := by
  have hzero : BddAbove ((fun f : F ↦
      |I f - (SampleRule.zero n Ω).toAdaptiveRule.eval f|) '' B) := by
    simpa only [SampleRule.eval_toAdaptiveRule, SampleRule.eval_zero_rule, sub_zero] using hbdd₀
  exact le_csInf ⟨_, ⟨(SampleRule.zero n Ω).toAdaptiveRule, hzero, rfl⟩⟩
    (by rintro _ ⟨A, hA, rfl⟩; exact hc A hA)

/-- The $n$-th adaptive minimal error is nonnegative. -/
theorem adaptiveMinimalError_nonneg {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) (n : ℕ) :
    0 ≤ adaptiveMinimalError I B n :=
  Real.sInf_nonneg (by rintro _ ⟨A, _, rfl⟩; exact adaptiveWorstCaseError_nonneg I B A)

/-- `adaptiveMinimalError` is bounded above by the error of any finite-error $n$-step adaptive
algorithm. -/
theorem adaptiveMinimalError_le_adaptiveWorstCaseError {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    {I : F → ℝ} {B : Set F} {A : AdaptiveRule Ω n}
    (hbdd : BddAbove ((fun f : F ↦ |I f - A.eval f|) '' B)) :
    adaptiveMinimalError I B n ≤ adaptiveWorstCaseError I B A :=
  csInf_le (bddBelow_image_adaptiveWorstCaseError I B n) ⟨A, hbdd, rfl⟩

/-- Adaptive minimal error never exceeds linear minimal error when every $n$-point linear rule has
bounded error on $B$: $e^{\mathrm{adap}}(n, I, B) \le e(n, I, B)$. -/
theorem adaptiveMinimalError_le_minimalError {Ω F : Type*} [FunLike F Ω ℝ]
    {I : F → ℝ} {B : Set F} {n : ℕ}
    (hbdd : ∀ A : SampleRule n Ω, BddAbove ((fun f : F ↦ |I f - A.eval f|) '' B)) :
    adaptiveMinimalError I B n ≤ minimalError I B n := by
  by_cases hA : Nonempty (SampleRule n Ω)
  · rcases hA with ⟨A₀⟩
    refine le_csInf ⟨_, ⟨A₀, rfl⟩⟩ ?_
    rintro _ ⟨A, rfl⟩
    have hA_adap : BddAbove ((fun f : F ↦ |I f - A.toAdaptiveRule.eval f|) '' B) := by
      simpa only [SampleRule.eval_toAdaptiveRule] using hbdd A
    exact (adaptiveMinimalError_le_adaptiveWorstCaseError hA_adap).trans_eq
      (adaptiveWorstCaseError_toAdaptiveRule I B A)
  · have hEmptyΩ : IsEmpty Ω :=
      ⟨fun ω ↦ hA ⟨⟨fun _ ↦ ω, 0⟩⟩⟩
    have hEmptyAdap : IsEmpty (AdaptiveRule Ω n) := by
      cases n with
      | zero => exact False.elim (hA ⟨⟨Fin.elim0, Fin.elim0⟩⟩)
      | succ m => exact ⟨fun T ↦ by cases T with | step x _ => exact hEmptyΩ.false x⟩
    have hRangeLin : Set.range (worstCaseError I B (n := n)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨A, _⟩ ↦ hA ⟨A⟩
    have hImgAdap : adaptiveWorstCaseError I B ''
        {A : AdaptiveRule Ω n | BddAbove ((fun f : F ↦ |I f - A.eval f|) '' B)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨T, _, _⟩ ↦ hEmptyAdap.false T
    simp [adaptiveMinimalError_def, minimalError_def, hRangeLin, hImgAdap]

/-- **Bakhvalov's symmetric lower bound** for an $n$-step adaptive nonlinear algorithm: if
$f, \mathrm{neg\_f} \in B$ satisfy $\mathrm{neg\_f}(x) = -f(x)$ on $\Omega$,
$I(\mathrm{neg\_f}) = -I(f)$, and $f$ vanishes along the zero-response trajectory `A.zeroNodes`,
then $|I(f)| \le \mathrm{err}^{\mathrm{adap}}(I, B, A)$. -/
theorem abs_le_adaptiveWorstCaseError_of_apply_eq_zero {n : ℕ} {Ω F : Type*} [FunLike F Ω ℝ]
    {I : F → ℝ} {B : Set F} {A : AdaptiveRule Ω n}
    (hbdd : BddAbove ((fun f : F ↦ |I f - A.eval f|) '' B))
    {f neg_f : F} (hf : f ∈ B) (hneg_f : neg_f ∈ B)
    (hneg_apply : ∀ x : Ω, neg_f x = -f x) (hneg_I : I neg_f = -I f)
    (hzero : ∀ j : Fin n, f (A.zeroNodes j) = 0) :
    |I f| ≤ adaptiveWorstCaseError I B A := by
  have hzero_neg : ∀ j : Fin n, neg_f (A.zeroNodes j) = 0 := fun j ↦ by
    rw [hneg_apply, hzero j, neg_zero]
  have heval_f : A.eval f = A.zeroOutput :=
    A.eval_eq_zeroOutput_of_forall_zeroNodes hzero
  have heval_neg : A.eval neg_f = A.zeroOutput :=
    A.eval_eq_zeroOutput_of_forall_zeroNodes hzero_neg
  have h1 : |I f - A.zeroOutput| ≤ adaptiveWorstCaseError I B A := by
    simpa [heval_f] using le_adaptiveWorstCaseError hbdd hf
  have h2 : |I f + A.zeroOutput| ≤ adaptiveWorstCaseError I B A := by
    have hneg_err : |I neg_f - A.eval neg_f| ≤ adaptiveWorstCaseError I B A :=
      le_adaptiveWorstCaseError hbdd hneg_f
    have habs : |I neg_f - A.eval neg_f| = |I f + A.zeroOutput| := by
      rw [hneg_I, heval_neg, show -I f - A.zeroOutput = -(I f + A.zeroOutput) by ring, abs_neg]
    rwa [← habs]
  have htwo : 2 * |I f| ≤ 2 * adaptiveWorstCaseError I B A := by
    have h2abs : |(2 : ℝ) * I f| = 2 * |I f| := by
      rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    calc 2 * |I f|
      _ = |(2 : ℝ) * I f| := h2abs.symm
      _ = |(I f - A.zeroOutput) + (I f + A.zeroOutput)| := by ring_nf
      _ ≤ |I f - A.zeroOutput| + |I f + A.zeroOutput| := abs_add_le _ _
      _ ≤ adaptiveWorstCaseError I B A + adaptiveWorstCaseError I B A := add_le_add h1 h2
      _ = 2 * adaptiveWorstCaseError I B A := by ring
  linarith

/-- Uniform node-vanishing symmetric lower bound for `adaptiveMinimalError`: if $|I|$ is bounded
above on $B$ and every $n$-tuple of points in $\Omega$ admits a symmetric pair
$f, \mathrm{neg\_f} \in B$ vanishing at those points with $c \le |I(f)|$, then
$c \le e^{\mathrm{adap}}(n, I, B)$. -/
theorem le_adaptiveMinimalError_of_forall_nodes {Ω F : Type*} [FunLike F Ω ℝ] [Nonempty Ω]
    {I : F → ℝ} {B : Set F} {n : ℕ} {c : ℝ}
    (hbdd₀ : BddAbove ((fun f : F ↦ |I f|) '' B))
    (h : ∀ x : Fin n → Ω, ∃ f ∈ B, ∃ neg_f ∈ B,
      (∀ ω : Ω, neg_f ω = -f ω) ∧ I neg_f = -I f ∧
      (∀ j : Fin n, f (x j) = 0) ∧ c ≤ |I f|) :
    c ≤ adaptiveMinimalError I B n :=
  le_adaptiveMinimalError hbdd₀ fun A hbddA ↦ by
    rcases h A.zeroNodes with ⟨f, hfB, neg_f, hnegB, hneg_app, hneg_I, hfx, hcf⟩
    exact hcf.trans
      (abs_le_adaptiveWorstCaseError_of_apply_eq_zero hbddA hfB hnegB hneg_app hneg_I hfx)

/-! ### 5. Worst-Case Information Complexity, Tractability, and Asymptotic Barrier -/

/-- Worst-case linear information complexity $n(\varepsilon, I, B) \in \mathbb{N} \cup \{\infty\}$,
defined as the minimal number of sample evaluations required for an $n$-point linear rule to
achieve worst-case error at most $\varepsilon$. -/
def infoComplexity {Ω F : Type*} [FunLike F Ω ℝ] (I : F → ℝ) (B : Set F) (ε : ℝ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ A : SampleRule n Ω, worstCaseError I B A ≤ ε), (n : ℕ∞)

/-- Definitional unfolding of `PaperLib.Quadrature.infoComplexity`. -/
theorem infoComplexity_def {Ω F : Type*} [FunLike F Ω ℝ] (I : F → ℝ) (B : Set F) (ε : ℝ) :
    infoComplexity I B ε =
      ⨅ (n : ℕ) (_ : ∃ A : SampleRule n Ω, worstCaseError I B A ≤ ε), (n : ℕ∞) := by rfl

/-- Without any domain nonemptiness assumption, $n(\varepsilon, I, B) \le n$ holds if and only if
some $m \le n$ admits an $m$-point rule with worst-case error at most $\varepsilon$. -/
theorem infoComplexity_le_coe_iff_exists_le {Ω F : Type*} [FunLike F Ω ℝ]
    {I : F → ℝ} {B : Set F} {ε : ℝ} {n : ℕ} :
    infoComplexity I B ε ≤ (n : ℕ∞) ↔
      ∃ m ≤ n, ∃ A : SampleRule m Ω, worstCaseError I B A ≤ ε := by
  constructor
  · intro hle
    by_contra! hno
    have hge : ((n + 1 : ℕ) : ℕ∞) ≤ infoComplexity I B ε := by
      rw [infoComplexity_def]
      refine le_iInf₂ fun m ⟨A, hA⟩ ↦ ?_
      exact Nat.cast_le.mpr (Nat.lt_of_not_ge fun hmn ↦ (hno m hmn A).not_ge hA)
    exact Nat.not_succ_le_self n (Nat.cast_le.mp (hge.trans hle))
  · rintro ⟨m, hmn, A, hA⟩
    rw [infoComplexity_def]
    exact (iInf₂_le m ⟨A, hA⟩).trans (Nat.cast_le.mpr hmn)

/-- On a nonempty domain $\Omega$, $n(\varepsilon, I, B) \le n$ holds if and only if there exists
an $n$-point linear rule with worst-case error at most $\varepsilon$. -/
@[grind =]
theorem infoComplexity_le_coe_iff {Ω F : Type*} [FunLike F Ω ℝ] [Nonempty Ω]
    {I : F → ℝ} {B : Set F} {ε : ℝ} {n : ℕ} :
    infoComplexity I B ε ≤ (n : ℕ∞) ↔ ∃ A : SampleRule n Ω, worstCaseError I B A ≤ ε := by
  rw [infoComplexity_le_coe_iff_exists_le]
  exact ⟨fun ⟨_, hmn, A, hA⟩ ↦ ⟨A.castLE hmn, (worstCaseError_castLE I B hmn A).trans_le hA⟩,
    fun ⟨A, hA⟩ ↦ ⟨n, le_rfl, A, hA⟩⟩

/-- Antitonicity of information complexity with respect to the error threshold $\varepsilon$. -/
theorem infoComplexity_anti {Ω F : Type*} [FunLike F Ω ℝ]
    (I : F → ℝ) (B : Set F) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    infoComplexity I B ε₂ ≤ infoComplexity I B ε₁ := by
  rw [infoComplexity_def, infoComplexity_def]
  exact le_iInf₂ fun n ⟨A, hA⟩ ↦ iInf₂_le n ⟨A, hA.trans hε⟩

/-- Worst-case **polynomial tractability** of a dimension-indexed problem family
$\{(I_d, B_d)\}_{d \ge 1}$: $n(\varepsilon, I_d, B_d) \le C \varepsilon^{-p} d^q$ for all $d \ge 1$
and $\varepsilon \in (0, 1)$. -/
def IsPolynomiallyTractable {Ω F : ℕ → Type*} [∀ d, FunLike (F d) (Ω d) ℝ]
    (I : ∀ d, F d → ℝ) (B : ∀ d, Set (F d)) : Prop :=
  ∃ C ≥ (0 : ℝ), ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (infoComplexity (I d) (B d) ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * ε⁻¹ ^ p * (d : ℝ) ^ q)

/-- Definitional unfolding of `PaperLib.Quadrature.IsPolynomiallyTractable`. -/
theorem isPolynomiallyTractable_def {Ω F : ℕ → Type*} [∀ d, FunLike (F d) (Ω d) ℝ]
    (I : ∀ d, F d → ℝ) (B : ∀ d, Set (F d)) :
    IsPolynomiallyTractable I B =
      (∃ C ≥ (0 : ℝ), ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (I d) (B d) ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * ε⁻¹ ^ p * (d : ℝ) ^ q)) :=
  by rfl

@[grind =]
theorem isPolynomiallyTractable_iff {Ω F : ℕ → Type*} [∀ d, FunLike (F d) (Ω d) ℝ]
    {I : ∀ d, F d → ℝ} {B : ∀ d, Set (F d)} :
    IsPolynomiallyTractable I B ↔
      ∃ C ≥ (0 : ℝ), ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (I d) (B d) ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * ε⁻¹ ^ p * (d : ℝ) ^ q) :=
  Iff.rfl

/-- Worst-case **strong polynomial tractability** of a dimension-indexed problem family
$\{(I_d, B_d)\}_{d \ge 1}$: $n(\varepsilon, I_d, B_d) \le C \varepsilon^{-p}$ uniformly across all
$d \ge 1$ and $\varepsilon \in (0, 1)$. -/
def IsStronglyPolynomiallyTractable {Ω F : ℕ → Type*} [∀ d, FunLike (F d) (Ω d) ℝ]
    (I : ∀ d, F d → ℝ) (B : ∀ d, Set (F d)) : Prop :=
  ∃ C ≥ (0 : ℝ), ∃ p ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (infoComplexity (I d) (B d) ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * ε⁻¹ ^ p)

/-- Definitional unfolding of `PaperLib.Quadrature.IsStronglyPolynomiallyTractable`. -/
theorem isStronglyPolynomiallyTractable_def {Ω F : ℕ → Type*} [∀ d, FunLike (F d) (Ω d) ℝ]
    (I : ∀ d, F d → ℝ) (B : ∀ d, Set (F d)) :
    IsStronglyPolynomiallyTractable I B =
      (∃ C ≥ (0 : ℝ), ∃ p ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (I d) (B d) ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * ε⁻¹ ^ p)) := by rfl

@[grind =]
theorem isStronglyPolynomiallyTractable_iff {Ω F : ℕ → Type*} [∀ d, FunLike (F d) (Ω d) ℝ]
    {I : ∀ d, F d → ℝ} {B : ∀ d, Set (F d)} :
    IsStronglyPolynomiallyTractable I B ↔
      ∃ C ≥ (0 : ℝ), ∃ p ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (I d) (B d) ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * ε⁻¹ ^ p) := Iff.rfl

/-- Strong polynomial tractability implies polynomial tractability (with dimension exponent
$q = 0$). -/
theorem IsStronglyPolynomiallyTractable.isPolynomiallyTractable
    {Ω F : ℕ → Type*} [∀ d, FunLike (F d) (Ω d) ℝ] {I : ∀ d, F d → ℝ} {B : ∀ d, Set (F d)}
    (h : IsStronglyPolynomiallyTractable I B) : IsPolynomiallyTractable I B := by
  rcases h with ⟨C, hC, p, hp, hbound⟩
  refine ⟨C, hC, p, hp, 0, le_rfl, fun d hd ε hε ↦ ?_⟩
  simpa using hbound d hd ε hε

/-- Strong polynomial tractability is equivalent to bounding $n(\varepsilon, I_d, B_d)$ by a
univariate real polynomial evaluated at $\varepsilon^{-1}$ uniformly for $d \ge 1$ and
$\varepsilon \in (0, 1)$. -/
theorem isStronglyPolynomiallyTractable_iff_exists_polynomial
    {Ω : ℕ → Type*} {F : ℕ → Type*} [∀ d, FunLike (F d) (Ω d) ℝ]
    (I : ∀ d, F d → ℝ) (B : ∀ d, Set (F d)) :
    IsStronglyPolynomiallyTractable I B ↔
      ∃ P : ℝ[X], ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (I d) (B d) ε : ℝ≥0∞) ≤ ENNReal.ofReal (P.eval ε⁻¹) := by
  constructor
  · rintro ⟨C, hC, p, _, hbound⟩
    let m : ℕ := ⌈p⌉₊
    refine ⟨Polynomial.C C * Polynomial.X ^ m, fun d hd ε hε ↦ ?_⟩
    have hinv_ge : 1 ≤ ε⁻¹ := by simpa using inv_anti₀ hε.1 hε.2.le
    have hpow : ε⁻¹ ^ p ≤ ε⁻¹ ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hinv_ge (Nat.le_ceil p)
    have hmul : C * ε⁻¹ ^ p ≤ (Polynomial.C C * Polynomial.X ^ m).eval ε⁻¹ := by
      simpa using mul_le_mul_of_nonneg_left hpow hC
    exact (hbound d hd ε hε).trans (ENNReal.ofReal_le_ofReal hmul)
  · rintro ⟨P, hP⟩
    let m : ℕ := P.natDegree
    let C : ℝ := ∑ k ∈ Finset.range (m + 1), |P.coeff k|
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨C, hC, (m : ℝ), Nat.cast_nonneg m, fun d hd ε hε ↦ ?_⟩
    have hinv_ge : 1 ≤ ε⁻¹ := by simpa using inv_anti₀ hε.1 hε.2.le
    have hinv_nonneg : 0 ≤ ε⁻¹ := zero_le_one.trans hinv_ge
    have heval_le : P.eval ε⁻¹ ≤ C * ε⁻¹ ^ (m : ℝ) := by
      rw [Polynomial.eval_eq_sum_range, Real.rpow_natCast]
      calc ∑ k ∈ Finset.range (m + 1), P.coeff k * ε⁻¹ ^ k
        _ ≤ ∑ k ∈ Finset.range (m + 1), |P.coeff k * ε⁻¹ ^ k| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ = ∑ k ∈ Finset.range (m + 1), |P.coeff k| * ε⁻¹ ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hinv_nonneg k)]
        _ ≤ ∑ k ∈ Finset.range (m + 1), |P.coeff k| * ε⁻¹ ^ m := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv_ge hkm) (abs_nonneg _)
        _ = C * ε⁻¹ ^ m := by rw [← Finset.sum_mul]
    exact (hP d hd ε hε).trans (ENNReal.ofReal_le_ofReal heval_le)

/-- Minimal-error characterization of strong polynomial tractability on nonempty domains. -/
theorem isStronglyPolynomiallyTractable_iff_minimalError
    {Ω : ℕ → Type*} {F : ℕ → Type*} [∀ d, FunLike (F d) (Ω d) ℝ]
    [∀ d, Nonempty (Ω d)]
    (I : ∀ d, F d → ℝ) (B : ∀ d, Set (F d)) :
    IsStronglyPolynomiallyTractable I B ↔
      ∃ C ≥ (0 : ℝ), ∃ p ≥ (0 : ℝ),
        ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          ∃ n : ℕ, (n : ℝ) ≤ C * ε⁻¹ ^ p ∧ minimalError (I d) (B d) n ≤ ε := by
  constructor
  · rintro ⟨C, hC, p, hp, hbound⟩
    refine ⟨C, hC, p, hp, fun d hd ε hε ↦ ?_⟩
    have hM_nonneg : 0 ≤ C * ε⁻¹ ^ p :=
      mul_nonneg hC (Real.rpow_nonneg (inv_nonneg.mpr hε.1.le) p)
    have hlt_top : (infoComplexity (I d) (B d) ε : ℝ≥0∞) < ⊤ :=
      (hbound d hd ε hε).trans_lt ENNReal.ofReal_lt_top
    have hne_top : infoComplexity (I d) (B d) ε ≠ ⊤ :=
      ENat.toENNReal_ne_top.mp hlt_top.ne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
    have hn_le_enn : (n : ℝ≥0∞) ≤ ENNReal.ofReal (C * ε⁻¹ ^ p) := by
      simpa [← hn] using hbound d hd ε hε
    have hn_le_real : (n : ℝ) ≤ C * ε⁻¹ ^ p := by
      have hof : ENNReal.ofReal (n : ℝ) ≤ ENNReal.ofReal (C * ε⁻¹ ^ p) := by
        simpa using hn_le_enn
      exact (ENNReal.ofReal_le_ofReal_iff hM_nonneg).mp hof
    have hexistsA : ∃ A : SampleRule n (Ω d), worstCaseError (I d) (B d) A ≤ ε := by
      rw [← infoComplexity_le_coe_iff, ← hn]
    rcases hexistsA with ⟨A, hA⟩
    exact ⟨n, hn_le_real, (minimalError_le_worstCaseError (I d) (B d) A).trans hA⟩
  · rintro ⟨C, hC, p, hp, hmin⟩
    refine ⟨C * (2 : ℝ) ^ p, mul_nonneg hC (Real.rpow_nonneg zero_le_two p), p, hp,
      fun d hd ε hε ↦ ?_⟩
    have hε2 : ε / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hε.1, by linarith [hε.2]⟩
    rcases hmin d hd (ε / 2) hε2 with ⟨n, hn_le, hmin_le⟩
    have hlt_min : minimalError (I d) (B d) n < ε := by linarith [hε.1]
    rw [minimalError_def] at hlt_min
    have hrange_ne : (Set.range (worstCaseError (I d) (B d) (n := n))).Nonempty :=
      ⟨_, ⟨SampleRule.zero n (Ω d), rfl⟩⟩
    obtain ⟨_, ⟨A, rfl⟩, hA_lt⟩ := (csInf_lt_iff (bddBelow_range_worstCaseError _ _ _) hrange_ne).mp
      hlt_min
    have hinfo_le : infoComplexity (I d) (B d) ε ≤ (n : ℕ∞) :=
      infoComplexity_le_coe_iff.mpr ⟨A, hA_lt.le⟩
    have hpow_eq : C * (ε / 2)⁻¹ ^ p = C * (2 : ℝ) ^ p * ε⁻¹ ^ p := by
      have hinv : (ε / 2)⁻¹ = 2 * ε⁻¹ := by rw [inv_div, div_eq_mul_inv]
      rw [hinv, Real.mul_rpow zero_le_two (inv_nonneg.mpr hε.1.le), mul_assoc]
    have hn_bound : (n : ℝ) ≤ C * (2 : ℝ) ^ p * ε⁻¹ ^ p := hn_le.trans_eq hpow_eq
    calc (infoComplexity (I d) (B d) ε : ℝ≥0∞)
      _ ≤ (n : ℝ≥0∞) := ENat.toENNReal_le.mpr hinfo_le
      _ = ENNReal.ofReal (n : ℝ) := by simp
      _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ p * ε⁻¹ ^ p) := ENNReal.ofReal_le_ofReal hn_bound

/-- **Asymptotic minimal-error barrier theorem**: if $\lim_{d \to \infty} e(n, I_d, B_d) = c > 0$
for every positive evaluation budget $n \ge 1$, then the problem family $\{(I_d, B_d)\}_{d \ge 1}$
is not strongly polynomially tractable. -/
theorem not_isStronglyPolynomiallyTractable_of_tendsto_minimalError
    {Ω : ℕ → Type*} {F : ℕ → Type*} [∀ d, FunLike (F d) (Ω d) ℝ]
    [∀ d, Nonempty (Ω d)]
    {I : ∀ d, F d → ℝ} {B : ∀ d, Set (F d)} {c : ℝ} (hc : 0 < c)
    (hlim : ∀ {n : ℕ}, 0 < n →
      Filter.Tendsto (fun d ↦ minimalError (I d) (B d) n) Filter.atTop (nhds c)) :
    ¬ IsStronglyPolynomiallyTractable I B := by
  intro htract
  rcases (isStronglyPolynomiallyTractable_iff_minimalError I B).mp htract with ⟨C, _, p, _, hmin⟩
  let ε : ℝ := min (1 / 2) (c / 2)
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_min (by norm_num) (half_pos hc), ?_⟩
    exact (min_le_left _ _).trans_lt (by norm_num)
  let N : ℕ := ⌈C * ε⁻¹ ^ p⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hev : ∀ᶠ d in Filter.atTop, c / 2 < minimalError (I d) (B d) N :=
    (hlim hN_pos).eventually (Ioi_mem_nhds (half_lt_self hc))
  rcases Filter.eventually_atTop.mp hev with ⟨D, hD⟩
  let d : ℕ := max D 1
  have hd1 : 1 ≤ d := le_max_right D 1
  have hDd : D ≤ d := le_max_left D 1
  rcases hmin d hd1 ε hε with ⟨n, hn_le, hmin_n⟩
  have hnN : n ≤ N := by
    have hcast : (n : ℝ) ≤ (N : ℝ) := by
      calc (n : ℝ)
        _ ≤ C * ε⁻¹ ^ p := hn_le
        _ ≤ (⌈C * ε⁻¹ ^ p⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
    exact Nat.cast_le.mp hcast
  have hle_c2 : minimalError (I d) (B d) N ≤ c / 2 :=
    (minimalError_anti (I d) (B d) hnN).trans (hmin_n.trans (min_le_right _ _))
  exact (hD d hDd).not_ge hle_c2

/-! ### 6. Positive Benchmark: Point Evaluation at the Origin on $C([0, 1]^d, \mathbb{R})$ -/

/-- The origin $0 \in [0, 1]^d$ of the $d$-dimensional closed unit cube. -/
def cubeOriginPoint (d : ℕ) : Set.Icc (0 : Fin d → ℝ) 1 :=
  ⟨0, ⟨le_rfl, zero_le_one⟩⟩

/-- Definitional unfolding of `PaperLib.Quadrature.cubeOriginPoint`. -/
theorem cubeOriginPoint_def (d : ℕ) :
    cubeOriginPoint d = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by rfl

/-- Nonemptiness of the $d$-dimensional closed unit cube $[0, 1]^d$. -/
local instance instNonemptyIccZeroOnePi (d : ℕ) : Nonempty (Set.Icc (0 : Fin d → ℝ) 1) :=
  ⟨cubeOriginPoint d⟩

/-- Point-evaluation functional $I_d(f) = f(0)$ at the origin on $C([0, 1]^d, \mathbb{R})$. -/
def originEvalFunctional (d : ℕ) (f : C(Set.Icc (0 : Fin d → ℝ) 1, ℝ)) : ℝ :=
  f (cubeOriginPoint d)

/-- Definitional unfolding of `PaperLib.Quadrature.originEvalFunctional`. -/
theorem originEvalFunctional_def (d : ℕ) (f : C(Set.Icc (0 : Fin d → ℝ) 1, ℝ)) :
    originEvalFunctional d f = f (cubeOriginPoint d) := by rfl

/-- Closed uniform unit ball $\{f \in C([0, 1]^d, \mathbb{R}) : \forall x,\ |f(x)| \le 1\}$. -/
def contCubeUnitBall (d : ℕ) : Set C(Set.Icc (0 : Fin d → ℝ) 1, ℝ) :=
  {f | ∀ x, |f x| ≤ 1}

/-- Definitional unfolding of `PaperLib.Quadrature.contCubeUnitBall`. -/
theorem contCubeUnitBall_def (d : ℕ) :
    contCubeUnitBall d = {f | ∀ x, |f x| ≤ 1} := by rfl

@[grind =]
theorem mem_contCubeUnitBall_iff {d : ℕ} {f : C(Set.Icc (0 : Fin d → ℝ) 1, ℝ)} :
    f ∈ contCubeUnitBall d ↔ ∀ x, |f x| ≤ 1 := Iff.rfl

/-- Exact $1$-point sampling rule querying the origin $0 \in [0, 1]^d$ with weight $1$. -/
def originEvalRule (d : ℕ) : SampleRule 1 (Set.Icc (0 : Fin d → ℝ) 1) where
  nodes := fun _ ↦ cubeOriginPoint d
  weights := fun _ ↦ 1

/-- Definitional unfolding of `PaperLib.Quadrature.originEvalRule`. -/
theorem originEvalRule_def (d : ℕ) :
    originEvalRule d = ⟨fun _ ↦ cubeOriginPoint d, fun _ ↦ 1⟩ := by rfl

@[simp, grind =]
theorem eval_originEvalRule (d : ℕ) (f : C(Set.Icc (0 : Fin d → ℝ) 1, ℝ)) :
    (originEvalRule d).eval f = originEvalFunctional d f := by
  simp [originEvalRule_def, originEvalFunctional_def]

/-- The $1$-point origin rule achieves zero worst-case error for `originEvalFunctional` on
`contCubeUnitBall`. -/
@[simp, grind =]
theorem worstCaseError_originEvalRule (d : ℕ) :
    worstCaseError (originEvalFunctional d) (contCubeUnitBall d) (originEvalRule d) = 0 := by
  refine le_antisymm (worstCaseError_le le_rfl fun f _ ↦ ?_) (worstCaseError_nonneg _ _ _)
  simp

/-- At $n = 0$ evaluations, the minimal error of `originEvalFunctional` over `contCubeUnitBall`
equals $1$. -/
theorem minimalError_originEvalFunctional_zero (d : ℕ) :
    minimalError (originEvalFunctional d) (contCubeUnitBall d) 0 = 1 := by
  rw [minimalError_zero_eq]
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ zero_le_one
    rintro _ ⟨f, hf, rfl⟩
    exact hf (cubeOriginPoint d)
  · have hbdd : BddAbove ((fun f : C(Set.Icc (0 : Fin d → ℝ) 1, ℝ) ↦
        |originEvalFunctional d f|) '' contCubeUnitBall d) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      exact hf (cubeOriginPoint d)
    have hconst : ContinuousMap.const (Set.Icc (0 : Fin d → ℝ) 1) (1 : ℝ) ∈ contCubeUnitBall d :=
      fun _ ↦ by simp
    have hmem : (1 : ℝ) ∈ (fun f : C(Set.Icc (0 : Fin d → ℝ) 1, ℝ) ↦
        |originEvalFunctional d f|) '' contCubeUnitBall d :=
      ⟨ContinuousMap.const _ 1, hconst, by simp [originEvalFunctional_def]⟩
    exact le_csSup hbdd hmem

/-- For every positive sample budget $n \ge 1$, the minimal error of `originEvalFunctional` over
`contCubeUnitBall` vanishes identically. -/
theorem minimalError_originEvalFunctional_of_pos (d : ℕ) {n : ℕ} (hn : 0 < n) :
    minimalError (originEvalFunctional d) (contCubeUnitBall d) n = 0 := by
  refine le_antisymm ?_ (minimalError_nonneg _ _ _)
  calc minimalError (originEvalFunctional d) (contCubeUnitBall d) n
    _ ≤ minimalError (originEvalFunctional d) (contCubeUnitBall d) 1 :=
        minimalError_anti _ _ hn
    _ ≤ worstCaseError (originEvalFunctional d) (contCubeUnitBall d) (originEvalRule d) :=
        minimalError_le_worstCaseError _ _ _
    _ = 0 := worstCaseError_originEvalRule d

/-- For every $\varepsilon \in [0, 1)$, the worst-case information complexity of
`originEvalFunctional` over `contCubeUnitBall` equals $1$ independently of the dimension $d$. -/
theorem infoComplexity_originEvalFunctional (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    infoComplexity (originEvalFunctional d) (contCubeUnitBall d) ε = 1 := by
  have hle1 : infoComplexity (originEvalFunctional d) (contCubeUnitBall d) ε ≤ (1 : ℕ) := by
    rw [infoComplexity_le_coe_iff]
    exact ⟨originEvalRule d, by simpa using hε0⟩
  have hnot0 : ¬ infoComplexity (originEvalFunctional d) (contCubeUnitBall d) ε ≤ (0 : ℕ) := by
    rw [infoComplexity_le_coe_iff]
    rintro ⟨A, hA⟩
    have h1 : (1 : ℝ) ≤ worstCaseError (originEvalFunctional d) (contCubeUnitBall d) A := by
      rw [← minimalError_originEvalFunctional_zero d]
      exact minimalError_le_worstCaseError _ _ A
    linarith
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle1 (ENat.natCast_lt_top 1)).ne
  rw [← hk] at hle1 hnot0 ⊢
  have hk1 : k ≤ 1 := Nat.cast_le.mp hle1
  have hk0 : ¬ k ≤ 0 := fun h0 ↦ hnot0 (Nat.cast_le.mpr h0)
  have hkeq : k = 1 := by omega
  simp [hkeq]

/-- Point evaluation at the origin on $C([0, 1]^d, \mathbb{R})$ is strongly polynomially tractable,
demonstrating that `IsStronglyPolynomiallyTractable` is inhabited on concrete $d$-dimensional
function spaces. -/
theorem isStronglyPolynomiallyTractable_originEvalFunctional :
    IsStronglyPolynomiallyTractable originEvalFunctional contCubeUnitBall := by
  refine ⟨1, zero_le_one, 0, le_rfl, fun d _ ε hε ↦ ?_⟩
  rw [infoComplexity_originEvalFunctional d hε.1.le hε.2]
  simp

/-- Point evaluation at the origin on $C([0, 1]^d, \mathbb{R})$ is polynomially tractable. -/
theorem isPolynomiallyTractable_originEvalFunctional :
    IsPolynomiallyTractable originEvalFunctional contCubeUnitBall :=
  isStronglyPolynomiallyTractable_originEvalFunctional.isPolynomiallyTractable

end PaperLib.Quadrature
