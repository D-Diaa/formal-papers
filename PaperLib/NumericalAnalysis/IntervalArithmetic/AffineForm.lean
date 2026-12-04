module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symbolic Affine Forms and Enclosure Operations

Symbolic affine forms $\hat{x}(v, \epsilon) = x_0(v) + \sum_{i=0}^{n-1} x_i(v)\,\epsilon_i$
parameterized by symbolic input variables $v \in V$ and bounded noise symbols
$\epsilon \in [-1, 1]^n$, together with standard real affine forms `AffineForm n`, exact affine
combinators, noise-dimension extension (`embedSucc`, `appendNoise`), radius and interval
enclosures (`radius`, `intervalAt`), supremum-norm bounds (`supAbsOn`), and a concrete
correlation-cancellation witness against naive interval subtraction.

## Main declarations

- `PaperLib.NumericalAnalysis.SymAffineForm`, `PaperLib.NumericalAnalysis.AffineForm`,
  `PaperLib.NumericalAnalysis.SymAffineForm.instNontrivialSymAffineForm`.
- `PaperLib.NumericalAnalysis.SymAffineForm.IsNoise`,
  `PaperLib.NumericalAnalysis.SymAffineForm.isNoise_def`,
  `PaperLib.NumericalAnalysis.SymAffineForm.isNoise_iff`,
  `PaperLib.NumericalAnalysis.SymAffineForm.isNoise_zero`,
  `PaperLib.NumericalAnalysis.SymAffineForm.isNoise_neg`,
  `PaperLib.NumericalAnalysis.SymAffineForm.IsNoise.castSucc`,
  `PaperLib.NumericalAnalysis.SymAffineForm.exists_isNoise`,
  `PaperLib.NumericalAnalysis.SymAffineForm.exists_not_isNoise`.
- `PaperLib.NumericalAnalysis.SymAffineForm.eval`,
  `PaperLib.NumericalAnalysis.SymAffineForm.eval_def`,
  `PaperLib.NumericalAnalysis.SymAffineForm.eval_zero`.
- `PaperLib.NumericalAnalysis.SymAffineForm.const`,
  `PaperLib.NumericalAnalysis.SymAffineForm.var`,
  `PaperLib.NumericalAnalysis.SymAffineForm.add`,
  `PaperLib.NumericalAnalysis.SymAffineForm.neg`,
  `PaperLib.NumericalAnalysis.SymAffineForm.sub`,
  `PaperLib.NumericalAnalysis.SymAffineForm.smul`,
  `PaperLib.NumericalAnalysis.SymAffineForm.affineComb`,
  `PaperLib.NumericalAnalysis.SymAffineForm.embedSucc`,
  `PaperLib.NumericalAnalysis.SymAffineForm.appendNoise`,
  `PaperLib.NumericalAnalysis.SymAffineForm.extendNoise`,
  `PaperLib.NumericalAnalysis.SymAffineForm.exists_noise_mul_eq_of_abs_le`.
- `PaperLib.NumericalAnalysis.SymAffineForm.radius`,
  `PaperLib.NumericalAnalysis.SymAffineForm.radius_nonneg`,
  `PaperLib.NumericalAnalysis.SymAffineForm.radius_add_le`,
  `PaperLib.NumericalAnalysis.SymAffineForm.radius_smul`,
  `PaperLib.NumericalAnalysis.SymAffineForm.radius_appendNoise`.
- `PaperLib.NumericalAnalysis.SymAffineForm.intervalAt`,
  `PaperLib.NumericalAnalysis.SymAffineForm.abs_eval_sub_center_le_radius`,
  `PaperLib.NumericalAnalysis.SymAffineForm.abs_eval_le_abs_center_add_radius`,
  `PaperLib.NumericalAnalysis.SymAffineForm.mem_intervalAt`,
  `PaperLib.NumericalAnalysis.SymAffineForm.supAbsOn`,
  `PaperLib.NumericalAnalysis.SymAffineForm.bddAbove_abs_eval_on`,
  `PaperLib.NumericalAnalysis.SymAffineForm.abs_eval_le_supAbsOn`,
  `PaperLib.NumericalAnalysis.SymAffineForm.supAbsOn_le_of_forall`,
  `PaperLib.NumericalAnalysis.SymAffineForm.exists_cancellation_strictly_tighter_than_interval`.

## References

- L. H. de Figueiredo and J. Stolfi, *Affine Arithmetic: Concepts and Applications*,
  Numerical Algorithms 37 (2004), 147–158, `doi:10.1023/b:numa.0000049462.70970.b6`.
- J. Stolfi and L. H. de Figueiredo, *An Introduction to Affine Arithmetic*,
  TEMA - Tendências em Matemática Aplicada e Computacional 4 (2003),
  `doi:10.5540/tema.2003.04.03.0297`.
- R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*,
  SIAM, 2009, `doi:10.1137/1.9780898717716`.
-/

public section

open NumericalAnalysis

namespace PaperLib.NumericalAnalysis

noncomputable section

/-! ### Symbolic affine forms and noise vectors -/

/-- A symbolic affine form $\hat{x}(v, \epsilon) = x_0(v) + \sum_{i=0}^{n-1} x_i(v)\,\epsilon_i$
with symbolic center $x_0 : V \to \mathbb{R}$ and $n$ symbolic noise coefficients
$x_i : V \to \mathbb{R}$. -/
@[ext]
structure SymAffineForm (V : Type*) (n : ℕ) where
  /-- Central value function $x_0 : V \to \mathbb{R}$. -/
  center : V → ℝ
  /-- Noise coefficient functions $x_i : V \to \mathbb{R}$ for $0 \le i < n$. -/
  coeffs : Fin n → V → ℝ

/-- Standard non-symbolic real affine form with $n$ noise symbols. -/
abbrev AffineForm (n : ℕ) := SymAffineForm Unit n

namespace SymAffineForm

/-- Admissibility predicate for noise vectors: every coordinate satisfies $|\epsilon_i| \le 1$. -/
def IsNoise {n : ℕ} (eps : Fin n → ℝ) : Prop :=
  ∀ i, |eps i| ≤ 1

/-- Definitional characterization of `SymAffineForm.IsNoise`. -/
theorem isNoise_def {n : ℕ} (eps : Fin n → ℝ) :
    IsNoise eps = (∀ i, |eps i| ≤ 1) := by rfl

/-- Characterization of `SymAffineForm.IsNoise`. -/
@[grind =]
theorem isNoise_iff {n : ℕ} (eps : Fin n → ℝ) :
    IsNoise eps ↔ ∀ i, |eps i| ≤ 1 := by rfl

/-- The zero vector is an admissible noise vector. -/
theorem isNoise_zero {n : ℕ} : IsNoise (0 : Fin n → ℝ) :=
  fun i ↦ by simp

/-- Negating an admissible noise vector yields an admissible noise vector. -/
theorem isNoise_neg {n : ℕ} {eps : Fin n → ℝ} (h : IsNoise eps) : IsNoise (-eps) :=
  fun i ↦ by simpa using h i

/-- Restricting an `(n + 1)`-dimensional noise vector to its first `n` coordinates preserves
`IsNoise`. -/
theorem IsNoise.castSucc {n : ℕ} {eps : Fin (n + 1) → ℝ} (h : IsNoise eps) :
    IsNoise (fun i : Fin n ↦ eps i.castSucc) :=
  fun i ↦ h i.castSucc

/-- Non-vacuity witness for `IsNoise`. -/
theorem exists_isNoise (n : ℕ) : ∃ eps : Fin n → ℝ, IsNoise eps :=
  ⟨0, isNoise_zero⟩

/-- Negative witness showing `IsNoise` is nontrivial in positive dimension. -/
theorem exists_not_isNoise : ∃ eps : Fin 1 → ℝ, ¬ IsNoise eps := by
  refine ⟨fun _ ↦ 2, fun h ↦ ?_⟩
  have h0 := h 0
  norm_num at h0

/-- Evaluation of a symbolic affine form at input parameter `v : V` and noise vector
`eps : Fin n → ℝ`. -/
def eval {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) (eps : Fin n → ℝ) : ℝ :=
  x.center v + ∑ i, x.coeffs i v * eps i

/-- Definitional formula for symbolic affine evaluation. -/
theorem eval_def {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) (eps : Fin n → ℝ) :
    x.eval v eps = x.center v + ∑ i, x.coeffs i v * eps i := by rfl

/-- Evaluating a symbolic affine form at zero noise returns its center. -/
@[simp, grind =]
theorem eval_zero {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) :
    x.eval v 0 = x.center v := by
  simp [eval_def]

/-! ### Constructors and algebraic combinators -/

/-- Constant (noise-free) symbolic affine form with center `c`. -/
def const {V : Type*} {n : ℕ} (c : V → ℝ) : SymAffineForm V n :=
  ⟨c, 0⟩

/-- Center of `const c`. -/
@[simp, grind =]
lemma const_center {V : Type*} {n : ℕ} (c : V → ℝ) :
    (const (n := n) c).center = c := by rfl

/-- Noise coefficients of `const c`. -/
@[simp, grind =]
lemma const_coeffs {V : Type*} {n : ℕ} (c : V → ℝ) :
    (const (n := n) c).coeffs = 0 := by rfl

/-- Evaluation of `const c`. -/
@[simp, grind =]
theorem eval_const {V : Type*} {n : ℕ} (c : V → ℝ) (v : V) (eps : Fin n → ℝ) :
    (const (n := n) c).eval v eps = c v := by
  simp [eval_def]

/-- `SymAffineForm V n` is nontrivial whenever `V` is nonempty. -/
instance instNontrivialSymAffineForm {V : Type*} [Nonempty V] {n : ℕ} :
    Nontrivial (SymAffineForm V n) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨⟨const (fun _ ↦ 0), const (fun _ ↦ 1), fun h ↦ ?_⟩⟩
  have hc := congrFun (congrArg center h) v₀
  simp at hc

/-- Pure noise-symbol term $c(v)\,\epsilon_i$ with zero center. -/
def var {V : Type*} {n : ℕ} (c : V → ℝ) (i : Fin n) : SymAffineForm V n :=
  ⟨0, Pi.single i c⟩

/-- Center of `var c i`. -/
@[simp, grind =]
lemma var_center {V : Type*} {n : ℕ} (c : V → ℝ) (i : Fin n) :
    (var c i).center = 0 := by rfl

/-- Noise coefficients of `var c i`. -/
@[simp, grind =]
lemma var_coeffs {V : Type*} {n : ℕ} (c : V → ℝ) (i : Fin n) :
    (var c i).coeffs = Pi.single i c := by rfl

/-- Evaluation of `var c i`. -/
@[simp, grind =]
theorem eval_var {V : Type*} {n : ℕ} (c : V → ℝ) (i : Fin n) (v : V) (eps : Fin n → ℝ) :
    (var c i).eval v eps = c v * eps i := by
  rw [eval_def, var_center, var_coeffs]
  simp [Pi.single_apply, ite_apply]

/-- Pointwise addition of two symbolic affine forms sharing the same noise symbols. -/
def add {V : Type*} {n : ℕ} (x y : SymAffineForm V n) : SymAffineForm V n :=
  ⟨fun v ↦ x.center v + y.center v, fun i v ↦ x.coeffs i v + y.coeffs i v⟩

/-- Center of `x.add y`. -/
@[simp, grind =]
lemma add_center {V : Type*} {n : ℕ} (x y : SymAffineForm V n) (v : V) :
    (x.add y).center v = x.center v + y.center v := by rfl

/-- Noise coefficients of `x.add y`. -/
@[simp, grind =]
lemma add_coeffs {V : Type*} {n : ℕ} (x y : SymAffineForm V n) (i : Fin n) (v : V) :
    (x.add y).coeffs i v = x.coeffs i v + y.coeffs i v := by rfl

/-- Evaluation of `x.add y`. -/
@[simp, grind =]
theorem eval_add {V : Type*} {n : ℕ} (x y : SymAffineForm V n) (v : V) (eps : Fin n → ℝ) :
    (x.add y).eval v eps = x.eval v eps + y.eval v eps := by
  rw [eval_def, eval_def, eval_def, add_center]
  simp_rw [add_coeffs, add_mul, Finset.sum_add_distrib]
  ring

/-- Negation of a symbolic affine form. -/
def neg {V : Type*} {n : ℕ} (x : SymAffineForm V n) : SymAffineForm V n :=
  ⟨fun v ↦ -x.center v, fun i v ↦ -x.coeffs i v⟩

/-- Center of `x.neg`. -/
@[simp, grind =]
lemma neg_center {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) :
    x.neg.center v = -x.center v := by rfl

/-- Noise coefficients of `x.neg`. -/
@[simp, grind =]
lemma neg_coeffs {V : Type*} {n : ℕ} (x : SymAffineForm V n) (i : Fin n) (v : V) :
    x.neg.coeffs i v = -x.coeffs i v := by rfl

/-- Evaluation of `x.neg`. -/
@[simp, grind =]
theorem eval_neg {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) (eps : Fin n → ℝ) :
    x.neg.eval v eps = -x.eval v eps := by
  rw [eval_def, eval_def, neg_center]
  simp_rw [neg_coeffs, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Double negation of a symbolic affine form is the identity. -/
@[simp, grind =]
theorem neg_neg {V : Type*} {n : ℕ} (x : SymAffineForm V n) :
    x.neg.neg = x := by
  ext v <;> simp

/-- Pointwise subtraction of two symbolic affine forms sharing the same noise symbols. -/
def sub {V : Type*} {n : ℕ} (x y : SymAffineForm V n) : SymAffineForm V n :=
  ⟨fun v ↦ x.center v - y.center v, fun i v ↦ x.coeffs i v - y.coeffs i v⟩

/-- Center of `x.sub y`. -/
@[simp, grind =]
lemma sub_center {V : Type*} {n : ℕ} (x y : SymAffineForm V n) (v : V) :
    (x.sub y).center v = x.center v - y.center v := by rfl

/-- Noise coefficients of `x.sub y`. -/
@[simp, grind =]
lemma sub_coeffs {V : Type*} {n : ℕ} (x y : SymAffineForm V n) (i : Fin n) (v : V) :
    (x.sub y).coeffs i v = x.coeffs i v - y.coeffs i v := by rfl

/-- Evaluation of `x.sub y`. -/
@[simp, grind =]
theorem eval_sub {V : Type*} {n : ℕ} (x y : SymAffineForm V n) (v : V) (eps : Fin n → ℝ) :
    (x.sub y).eval v eps = x.eval v eps - y.eval v eps := by
  rw [eval_def, eval_def, eval_def, sub_center]
  simp_rw [sub_coeffs, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Pointwise symbolic scalar multiplication `a(v) * x(v, eps)`. -/
def smul {V : Type*} {n : ℕ} (a : V → ℝ) (x : SymAffineForm V n) : SymAffineForm V n :=
  ⟨fun v ↦ a v * x.center v, fun i v ↦ a v * x.coeffs i v⟩

/-- Center of `smul a x`. -/
@[simp, grind =]
lemma smul_center {V : Type*} {n : ℕ} (a : V → ℝ) (x : SymAffineForm V n) (v : V) :
    (smul a x).center v = a v * x.center v := by rfl

/-- Noise coefficients of `smul a x`. -/
@[simp, grind =]
lemma smul_coeffs {V : Type*} {n : ℕ} (a : V → ℝ) (x : SymAffineForm V n) (i : Fin n) (v : V) :
    (smul a x).coeffs i v = a v * x.coeffs i v := by rfl

/-- Evaluation of `smul a x`. -/
@[simp, grind =]
theorem eval_smul {V : Type*} {n : ℕ} (a : V → ℝ) (x : SymAffineForm V n)
    (v : V) (eps : Fin n → ℝ) :
    (smul a x).eval v eps = a v * x.eval v eps := by
  rw [eval_def, eval_def, smul_center]
  simp_rw [smul_coeffs, mul_assoc, ← Finset.mul_sum]
  ring

/-- General affine combination $\alpha(v)\,\hat{x}(v,\epsilon) + \beta(v)\,\hat{y}(v,\epsilon) +
\zeta(v)$. -/
def affineComb {V : Type*} {n : ℕ} (a b z : V → ℝ) (x y : SymAffineForm V n) :
    SymAffineForm V n :=
  ⟨fun v ↦ a v * x.center v + b v * y.center v + z v,
    fun i v ↦ a v * x.coeffs i v + b v * y.coeffs i v⟩

/-- Center of `affineComb a b z x y`. -/
@[simp, grind =]
lemma affineComb_center {V : Type*} {n : ℕ} (a b z : V → ℝ) (x y : SymAffineForm V n) (v : V) :
    (affineComb a b z x y).center v = a v * x.center v + b v * y.center v + z v := by rfl

/-- Noise coefficients of `affineComb a b z x y`. -/
@[simp, grind =]
lemma affineComb_coeffs {V : Type*} {n : ℕ} (a b z : V → ℝ) (x y : SymAffineForm V n)
    (i : Fin n) (v : V) :
    (affineComb a b z x y).coeffs i v = a v * x.coeffs i v + b v * y.coeffs i v := by rfl

/-- Evaluation of `affineComb a b z x y`. -/
@[simp, grind =]
theorem eval_affineComb {V : Type*} {n : ℕ} (a b z : V → ℝ) (x y : SymAffineForm V n)
    (v : V) (eps : Fin n → ℝ) :
    (affineComb a b z x y).eval v eps = a v * x.eval v eps + b v * y.eval v eps + z v := by
  rw [eval_def, eval_def, eval_def, affineComb_center]
  simp_rw [affineComb_coeffs, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-! ### Noise-dimension extension and fresh noise allocation -/

/-- Embed an `n`-noise symbolic affine form into `(n + 1)` noise symbols with zero fresh
coefficient. -/
def embedSucc {V : Type*} {n : ℕ} (x : SymAffineForm V n) : SymAffineForm V (n + 1) :=
  ⟨x.center, Fin.snoc x.coeffs 0⟩

/-- Center of `x.embedSucc`. -/
@[simp, grind =]
lemma embedSucc_center {V : Type*} {n : ℕ} (x : SymAffineForm V n) :
    x.embedSucc.center = x.center := by rfl

/-- Noise coefficients of `x.embedSucc`. -/
@[simp, grind =]
lemma embedSucc_coeffs {V : Type*} {n : ℕ} (x : SymAffineForm V n) :
    x.embedSucc.coeffs = Fin.snoc x.coeffs 0 := by rfl

/-- Evaluation of `x.embedSucc`. -/
@[simp, grind =]
theorem eval_embedSucc {V : Type*} {n : ℕ} (x : SymAffineForm V n)
    (v : V) (eps : Fin (n + 1) → ℝ) :
    x.embedSucc.eval v eps = x.eval v (fun i ↦ eps i.castSucc) := by
  rw [eval_def, embedSucc_center, embedSucc_coeffs, Fin.sum_univ_castSucc]
  simp [eval_def]

/-- Append a fresh noise term $c(v)\,\epsilon_n$ to an `n`-noise symbolic affine form. -/
def appendNoise {V : Type*} {n : ℕ} (x : SymAffineForm V n) (c : V → ℝ) :
    SymAffineForm V (n + 1) :=
  ⟨x.center, Fin.snoc x.coeffs c⟩

/-- Center of `x.appendNoise c`. -/
@[simp, grind =]
lemma appendNoise_center {V : Type*} {n : ℕ} (x : SymAffineForm V n) (c : V → ℝ) :
    (x.appendNoise c).center = x.center := by rfl

/-- Noise coefficients of `x.appendNoise c`. -/
@[simp, grind =]
lemma appendNoise_coeffs {V : Type*} {n : ℕ} (x : SymAffineForm V n) (c : V → ℝ) :
    (x.appendNoise c).coeffs = Fin.snoc x.coeffs c := by rfl

/-- Evaluation of `x.appendNoise c`. -/
@[simp, grind =]
theorem eval_appendNoise {V : Type*} {n : ℕ} (x : SymAffineForm V n) (c : V → ℝ)
    (v : V) (eps : Fin (n + 1) → ℝ) :
    (x.appendNoise c).eval v eps =
      x.eval v (fun i ↦ eps i.castSucc) + c v * eps (Fin.last n) := by
  rw [eval_def, appendNoise_center, appendNoise_coeffs, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, eval_def]
  ring

/-- Extend an `n`-dimensional noise vector `eps` by appending a fresh scalar `η`. -/
def extendNoise {n : ℕ} (eps : Fin n → ℝ) (η : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc eps η

/-- Restricting `extendNoise eps η` to `Fin n` recovers `eps`. -/
@[simp, grind =]
lemma extendNoise_castSucc {n : ℕ} (eps : Fin n → ℝ) (η : ℝ) (i : Fin n) :
    extendNoise eps η i.castSucc = eps i := by
  simp [extendNoise]

/-- The last coordinate of `extendNoise eps η` is `η`. -/
@[simp, grind =]
lemma extendNoise_last {n : ℕ} (eps : Fin n → ℝ) (η : ℝ) :
    extendNoise eps η (Fin.last n) = η := by
  simp [extendNoise]

/-- Extending an admissible noise vector by `η` with `|η| ≤ 1` produces an admissible noise
vector. -/
theorem isNoise_extendNoise {n : ℕ} {eps : Fin n → ℝ} (heps : IsNoise eps)
    {η : ℝ} (hη : |η| ≤ 1) : IsNoise (extendNoise eps η) := by
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simpa using hη
  · intro j
    simpa using heps j

/-- Evaluating `x.appendNoise c` on `extendNoise eps η` yields `x.eval v eps + c v * η`. -/
theorem eval_appendNoise_extendNoise {V : Type*} {n : ℕ} (x : SymAffineForm V n) (c : V → ℝ)
    (v : V) (eps : Fin n → ℝ) (η : ℝ) :
    (x.appendNoise c).eval v (extendNoise eps η) = x.eval v eps + c v * η := by
  rw [eval_appendNoise]
  simp

/-- Evaluating `x.embedSucc` on `extendNoise eps η` yields `x.eval v eps`. -/
theorem eval_embedSucc_extendNoise {V : Type*} {n : ℕ} (x : SymAffineForm V n)
    (v : V) (eps : Fin n → ℝ) (η : ℝ) :
    x.embedSucc.eval v (extendNoise eps η) = x.eval v eps := by
  rw [eval_embedSucc]
  simp

/-- Fresh noise allocation lemma: whenever `|rem| ≤ Q`, any admissible noise vector `eps` extends
to an admissible `(n + 1)`-dimensional noise vector `eps'` satisfying `Q * eps' (Fin.last n) = rem`.
Handles the degenerate case `Q = 0` (where `rem = 0`) seamlessly. -/
theorem exists_noise_mul_eq_of_abs_le {n : ℕ} (eps : Fin n → ℝ) (heps : IsNoise eps)
    (rem Q : ℝ) (h : |rem| ≤ Q) :
    ∃ eps' : Fin (n + 1) → ℝ, IsNoise eps' ∧
      (∀ i : Fin n, eps' i.castSucc = eps i) ∧ Q * eps' (Fin.last n) = rem := by
  have hQ0 : 0 ≤ Q := le_trans (abs_nonneg rem) h
  refine ⟨extendNoise eps (rem / Q), isNoise_extendNoise heps ?_,
    extendNoise_castSucc eps (rem / Q), ?_⟩
  · rcases eq_or_ne Q 0 with rfl | hQ
    · simp
    · have hQpos : 0 < Q := lt_of_le_of_ne hQ0 (Ne.symm hQ)
      rw [abs_div, abs_of_pos hQpos]
      exact (div_le_one hQpos).mpr h
  · rw [extendNoise_last]
    rcases eq_or_ne Q 0 with rfl | hQ
    · have hrem : rem = 0 := abs_nonpos_iff.mp (by simpa using h)
      simp [hrem]
    · exact mul_div_cancel₀ rem hQ

/-! ### Radius, interval enclosure, and supremum bounds -/

/-- Noise radius $\sum_{i=0}^{n-1} |x_i(v)|$ of a symbolic affine form at `v : V`. -/
def radius {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) : ℝ :=
  ∑ i, |x.coeffs i v|

/-- Definitional formula for `SymAffineForm.radius`. -/
theorem radius_def {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) :
    x.radius v = ∑ i, |x.coeffs i v| := by rfl

/-- The radius of any symbolic affine form is nonnegative. -/
theorem radius_nonneg {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) :
    0 ≤ x.radius v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Radius of a constant symbolic affine form is zero. -/
@[simp, grind =]
theorem radius_const {V : Type*} {n : ℕ} (c : V → ℝ) (v : V) :
    (const (n := n) c).radius v = 0 := by
  simp [radius_def]

/-- Radius of a pure noise variable `var c i` is `|c v|`. -/
@[simp, grind =]
theorem radius_var {V : Type*} {n : ℕ} (c : V → ℝ) (i : Fin n) (v : V) :
    (var c i).radius v = |c v| := by
  rw [radius_def, var_coeffs]
  simp_rw [Pi.single_apply, ite_apply, apply_ite abs]
  simp

/-- Subadditivity of noise radius under addition. -/
theorem radius_add_le {V : Type*} {n : ℕ} (x y : SymAffineForm V n) (v : V) :
    (x.add y).radius v ≤ x.radius v + y.radius v := by
  rw [radius_def, radius_def, radius_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [add_coeffs]
  exact abs_add_le _ _

/-- Radius of a negated symbolic affine form equals the original radius. -/
@[simp, grind =]
theorem radius_neg {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) :
    x.neg.radius v = x.radius v := by
  simp [radius_def]

/-- Subadditivity of noise radius under subtraction. -/
theorem radius_sub_le {V : Type*} {n : ℕ} (x y : SymAffineForm V n) (v : V) :
    (x.sub y).radius v ≤ x.radius v + y.radius v := by
  rw [radius_def, radius_def, radius_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sub_coeffs]
  exact abs_sub _ _

/-- Homogeneity of noise radius under pointwise symbolic scalar multiplication. -/
@[simp, grind =]
theorem radius_smul {V : Type*} {n : ℕ} (a : V → ℝ) (x : SymAffineForm V n) (v : V) :
    (smul a x).radius v = |a v| * x.radius v := by
  rw [radius_def, radius_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_coeffs, abs_mul]

/-- Embedding into `n + 1` noise symbols with zero coefficient preserves the radius. -/
@[simp, grind =]
theorem radius_embedSucc {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) :
    x.embedSucc.radius v = x.radius v := by
  rw [radius_def, embedSucc_coeffs, Fin.sum_univ_castSucc]
  simp [radius_def]

/-- Appending a fresh noise term with coefficient `c` adds `|c v|` to the radius. -/
@[simp, grind =]
theorem radius_appendNoise {V : Type*} {n : ℕ} (x : SymAffineForm V n) (c : V → ℝ) (v : V) :
    (x.appendNoise c).radius v = x.radius v + |c v| := by
  rw [radius_def, appendNoise_coeffs, Fin.sum_univ_castSucc]
  simp [radius_def]

/-- Interval enclosure `[x.center v - x.radius v, x.center v + x.radius v]` at `v : V`. -/
def intervalAt {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) : RealInterval :=
  ⟨x.center v - x.radius v, x.center v + x.radius v, by linarith [x.radius_nonneg v]⟩

/-- Lower endpoint of `x.intervalAt v`. -/
@[simp, grind =]
lemma intervalAt_lo {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) :
    (x.intervalAt v).lo = x.center v - x.radius v := by rfl

/-- Upper endpoint of `x.intervalAt v`. -/
@[simp, grind =]
lemma intervalAt_hi {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) :
    (x.intervalAt v).hi = x.center v + x.radius v := by rfl

/-- Midpoint of `x.intervalAt v`. -/
@[simp, grind =]
theorem mid_intervalAt {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) :
    (x.intervalAt v).mid = x.center v := by
  rw [RealInterval.mid_def, intervalAt_lo, intervalAt_hi]
  ring

/-- Radius of `x.intervalAt v`. -/
@[simp, grind =]
theorem rad_intervalAt {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V) :
    (x.intervalAt v).rad = x.radius v := by
  rw [RealInterval.rad_def, intervalAt_lo, intervalAt_hi]
  ring

/-- Fundamental deviation bound: for any admissible noise vector, `|x.eval v eps - x.center v|` is
at most `x.radius v`. -/
theorem abs_eval_sub_center_le_radius {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V)
    {eps : Fin n → ℝ} (heps : IsNoise eps) :
    |x.eval v eps - x.center v| ≤ x.radius v := by
  rw [eval_def, add_sub_cancel_left, radius_def]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (heps i)

/-- Magnitude bound: for any admissible noise vector, `|x.eval v eps| ≤ |x.center v| + x.radius v`.
-/
theorem abs_eval_le_abs_center_add_radius {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V)
    {eps : Fin n → ℝ} (heps : IsNoise eps) :
    |x.eval v eps| ≤ |x.center v| + x.radius v := by
  calc |x.eval v eps|
      = |(x.eval v eps - x.center v) + x.center v| := by ring_nf
    _ ≤ |x.eval v eps - x.center v| + |x.center v| := abs_add_le _ _
    _ ≤ x.radius v + |x.center v| := add_le_add (x.abs_eval_sub_center_le_radius v heps) le_rfl
    _ = |x.center v| + x.radius v := add_comm _ _

/-- Soundness of the interval enclosure `x.intervalAt v` for every admissible noise vector. -/
theorem mem_intervalAt {V : Type*} {n : ℕ} (x : SymAffineForm V n) (v : V)
    {eps : Fin n → ℝ} (heps : IsNoise eps) :
    (x.intervalAt v).mem (x.eval v eps) := by
  rw [RealInterval.mem_def, intervalAt_lo, intervalAt_hi]
  have h := abs_sub_le_iff.mp (x.abs_eval_sub_center_le_radius v heps)
  constructor <;> linarith [h.1, h.2]

/-- Supremum of `|x.eval v eps|` over `v ∈ D` and admissible noise vectors `eps`. -/
def supAbsOn {V : Type*} {n : ℕ} (x : SymAffineForm V n) (D : Set V) : ℝ :=
  sSup {r | ∃ v ∈ D, ∃ eps, IsNoise eps ∧ r = |x.eval v eps|}

/-- Definitional formula for `SymAffineForm.supAbsOn`. -/
theorem supAbsOn_def {V : Type*} {n : ℕ} (x : SymAffineForm V n) (D : Set V) :
    x.supAbsOn D = sSup {r | ∃ v ∈ D, ∃ eps, IsNoise eps ∧ r = |x.eval v eps|} := by rfl

/-- Pointwise bound on `|x.center v| + x.radius v` over `D` implies `BddAbove` for the set of
evaluated magnitudes on `D`. -/
theorem bddAbove_abs_eval_on {V : Type*} {n : ℕ} (x : SymAffineForm V n) (D : Set V)
    (M : ℝ) (hM : ∀ v ∈ D, |x.center v| + x.radius v ≤ M) :
    BddAbove {r | ∃ v ∈ D, ∃ eps, IsNoise eps ∧ r = |x.eval v eps|} := by
  refine ⟨M, ?_⟩
  rintro r ⟨v, hv, eps, heps, rfl⟩
  exact le_trans (x.abs_eval_le_abs_center_add_radius v heps) (hM v hv)

/-- Any evaluation magnitude `|x.eval v eps|` on `D` under admissible noise is bounded above by
`x.supAbsOn D` when bounded above. -/
theorem abs_eval_le_supAbsOn {V : Type*} {n : ℕ} (x : SymAffineForm V n) (D : Set V)
    (hbdd : BddAbove {r | ∃ v ∈ D, ∃ eps, IsNoise eps ∧ r = |x.eval v eps|})
    {v : V} (hv : v ∈ D) {eps : Fin n → ℝ} (heps : IsNoise eps) :
    |x.eval v eps| ≤ x.supAbsOn D :=
  le_csSup hbdd ⟨v, hv, eps, heps, rfl⟩

/-- Uniform upper bound for `x.supAbsOn D` from a uniform bound on `|x.center v| + x.radius v`
over `v ∈ D` and nonnegativity `0 ≤ M`. -/
theorem supAbsOn_le_of_forall {V : Type*} {n : ℕ} (x : SymAffineForm V n) (D : Set V)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ v ∈ D, |x.center v| + x.radius v ≤ M) :
    x.supAbsOn D ≤ M := by
  rw [supAbsOn_def]
  rcases D.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · have hempty : {r | ∃ v ∈ (∅ : Set V), ∃ eps, IsNoise eps ∧ r = |x.eval v eps|} = ∅ := by
      ext r
      simp
    rw [hempty, Real.sSup_empty]
    exact hM0
  · refine csSup_le ⟨|x.eval v 0|, v, hv, 0, isNoise_zero, rfl⟩ ?_
    rintro r ⟨w, hw, eps, heps, rfl⟩
    exact le_trans (x.abs_eval_le_abs_center_add_radius w heps) (hM w hw)

/-! ### Correlation-cancellation benchmark witness -/

/-- Correlation-cancellation witness: for the standard noise symbol $\hat{x} = \epsilon_0$,
symbolic affine subtraction $\hat{x} - \hat{x}$ yields the exact degenerate interval $[0, 0]$ of
radius $0$, whereas naive interval subtraction $[-1, 1] - [-1, 1] = [-2, 2]$ incurs dependency
inflation of radius $2$. -/
theorem exists_cancellation_strictly_tighter_than_interval :
    ∃ x : AffineForm 1,
      (x.sub x).intervalAt () = RealInterval.singleton 0 ∧
      ((x.intervalAt ()).sub (x.intervalAt ())).rad = 2 ∧
      (x.sub x).radius () < ((x.intervalAt ()).sub (x.intervalAt ())).rad := by
  refine ⟨var (fun _ ↦ 1) 0, ?_, ?_, ?_⟩
  · ext <;> simp [intervalAt, radius]
  · simp [RealInterval.rad_def, intervalAt, radius]
    norm_num
  · simp [RealInterval.rad_def, intervalAt, radius]
    norm_num

end SymAffineForm

end

end PaperLib.NumericalAnalysis
