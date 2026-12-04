module

public import PaperLib.Analysis.Complex.LaguerrePolya.Basic

import PaperLib.Algebra.Polynomial.DerivativeSplits
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Differential Operators and the Finite Polynomial Multiplier Theorem

This module develops diagonal multiplier transforms (`PaperLib.Polynomial.multiplierTransform`,
`PaperLib.Polynomial.factorialMultiplierTransform`), constant-coefficient polynomial and analytic
differential operators (`PaperLib.Polynomial.diffOpPoly`, `PaperLib.Polynomial.diffOp`), Rolle
root-counting for
linear combinations `C β * P + C c * P.derivative`, derivative closure of the Laguerre–Pólya
classes, the Hermite–Poulain theorem, and the finite polynomial multiplier theorem.

## Main declarations

- Diagonal multiplier transforms: `PaperLib.Polynomial.multiplierTransform`,
  `PaperLib.Polynomial.multiplierTransform_def`, `PaperLib.Polynomial.coeff_multiplierTransform`,
  `PaperLib.Polynomial.factorialMultiplierTransform`,
  `PaperLib.Polynomial.factorialMultiplierTransform_def`,
  `PaperLib.Polynomial.coeff_factorialMultiplierTransform`, and algebraic/evaluation identities.
- Polynomial differential operator: `PaperLib.Polynomial.diffOpPoly`,
  `PaperLib.Polynomial.diffOpPoly_def`,
  bilinearity, multiplicativity (`PaperLib.Polynomial.diffOpPoly_mul_left`), linear-factor expansion
  (`PaperLib.Polynomial.diffOpPoly_prod_X_add_C`), and evaluation at zero
  (`PaperLib.Polynomial.eval_diffOpPoly_zero`, `PaperLib.Polynomial.aeval_diffOpPoly_zero`).
- Analytic differential operator: `PaperLib.Polynomial.diffOp`, `PaperLib.Polynomial.diffOp_def`,
  bilinearity,
  multiplicativity (`PaperLib.Polynomial.diffOp_mul_left`,
  `PaperLib.Polynomial.diffOp_mul_left_of_differentiable`),
  linear-factor expansion (`PaperLib.Polynomial.diffOp_prod_X_add_C`), and evaluation bridges
  (`PaperLib.Polynomial.diffOp_eval_eq_eval_diffOpPoly`,
  `PaperLib.Polynomial.diffOp_eval_zero_eq_eval_factorialMultiplierTransform`,
  `PaperLib.Polynomial.diffOp_aeval_zero`).
- Rolle root-counting, derivative closure, and Hermite–Poulain:
  `PaperLib.Polynomial.IsNonposRoots.derivative` (using `Polynomial.Splits.derivative` from
  `PaperLib.Algebra.Polynomial.DerivativeSplits`), `PaperLib.Complex.IsLaguerrePolya.deriv`,
  `PaperLib.Complex.IsLaguerrePolyaINeg.deriv`, `PaperLib.Complex.IsLaguerrePolyaI.deriv`,
  `PaperLib.Polynomial.Splits.C_mul_add_C_mul_derivative_of_pos`,
  `PaperLib.Polynomial.IsNonposRoots.C_mul_add_C_mul_derivative`,
  `PaperLib.Polynomial.Splits.C_mul_add_C_mul_derivative`, `PaperLib.Polynomial.Splits.diffOpPoly`,
  `PaperLib.Polynomial.IsNonposRoots.diffOpPoly`, and
  `PaperLib.Polynomial.upperHalfPlane_C_mul_add_C_mul_derivative`.
- Finite polynomial multiplier theorem and sharpness counterexample:
  `PaperLib.Polynomial.IsNonposRoots.splits_factorialMultiplierTransform`,
  `PaperLib.Polynomial.IsNonposRoots.factorialMultiplierTransform`,
  `PaperLib.Polynomial.factorialMultiplierTransform_X_sq_sub_one_eq`, and
  `PaperLib.Polynomial.not_splits_factorialMultiplierTransform_X_sq_sub_one`.
-/

public section

open Filter Topology
open scoped Polynomial

/-! ### 1. Diagonal multiplier transforms -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section MultiplierTransform

/-- The diagonal multiplier transform of `p : R[X]` by a sequence `γ : ℕ → R`, sending
`∑ k, p.coeff k * X ^ k` to `∑ k, γ k * p.coeff k * X ^ k`. -/
noncomputable def multiplierTransform {R : Type*} [Semiring R] (γ : ℕ → R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), C (γ k * p.coeff k) * X ^ k

/-- Definitional expansion of `PaperLib.Polynomial.multiplierTransform`. -/
lemma multiplierTransform_def {R : Type*} [Semiring R] (γ : ℕ → R) (p : R[X]) :
    multiplierTransform γ p =
      ∑ k ∈ Finset.range (p.natDegree + 1), C (γ k * p.coeff k) * X ^ k := by rfl

/-- The `k`-th coefficient of `multiplierTransform γ p` is `γ k * p.coeff k`. -/
@[simp, grind =] lemma coeff_multiplierTransform {R : Type*} [Semiring R] (γ : ℕ → R) (p : R[X])
    (k : ℕ) : (multiplierTransform γ p).coeff k = γ k * p.coeff k := by
  classical
  rw [multiplierTransform_def, finsetSum_coeff]
  simp only [C_mul_X_pow_eq_monomial, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- Applying `multiplierTransform` to `0` yields `0`. -/
@[simp, grind =] lemma multiplierTransform_zero {R : Type*} [Semiring R] (γ : ℕ → R) :
    multiplierTransform γ (0 : R[X]) = 0 := by ext k; simp

/-- Applying `multiplierTransform` to `1` yields `C (γ 0)`. -/
@[simp, grind =] lemma multiplierTransform_one {R : Type*} [Semiring R] (γ : ℕ → R) :
    multiplierTransform γ (1 : R[X]) = C (γ 0) := by ext k; cases k <;> simp [coeff_one]

/-- Applying `multiplierTransform` to a constant polynomial `C a` yields `C (γ 0 * a)`. -/
@[simp, grind =] lemma multiplierTransform_C {R : Type*} [Semiring R] (γ : ℕ → R) (a : R) :
    multiplierTransform γ (C a) = C (γ 0 * a) := by ext k; cases k <;> simp

/-- Applying `multiplierTransform` to `X` yields `C (γ 1) * X`. -/
@[simp, grind =] lemma multiplierTransform_X {R : Type*} [Semiring R] (γ : ℕ → R) :
    multiplierTransform γ (X : R[X]) = C (γ 1) * X := by
  ext k; rcases k with _ | _ | k <;> simp [coeff_X]

/-- `multiplierTransform γ` is additive in the polynomial argument. -/
lemma multiplierTransform_add {R : Type*} [Semiring R] (γ : ℕ → R) (p q : R[X]) :
    multiplierTransform γ (p + q) = multiplierTransform γ p + multiplierTransform γ q := by
  ext k; simp [mul_add]

/-- Over a commutative semiring, `multiplierTransform γ` commutes with `C a * ·`. -/
lemma multiplierTransform_C_mul {R : Type*} [CommSemiring R] (γ : ℕ → R) (a : R) (p : R[X]) :
    multiplierTransform γ (C a * p) = C a * multiplierTransform γ p := by
  ext k; simp [mul_left_comm]

/-- `multiplierTransform γ` commutes with variable scaling `p ↦ p.comp (C a * X)`. -/
lemma multiplierTransform_comp_C_mul_X {R : Type*} [Semiring R] (γ : ℕ → R) (a : R) (p : R[X]) :
    multiplierTransform γ (p.comp (C a * X)) = (multiplierTransform γ p).comp (C a * X) := by
  ext k; simp [mul_assoc]

/-- Over a ring, `multiplierTransform γ` commutes with reflection `p ↦ p.comp (-X)`. -/
lemma multiplierTransform_comp_neg_X {R : Type*} [Ring R] (γ : ℕ → R) (p : R[X]) :
    multiplierTransform γ (p.comp (-X)) = (multiplierTransform γ p).comp (-X) := by
  rw [show (-X : R[X]) = C (-1 : R) * X by simp]; exact multiplierTransform_comp_C_mul_X γ (-1) p

/-- `multiplierTransform` commutes with polynomial coefficient maps induced by `f : R →+* S`. -/
lemma multiplierTransform_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (γ : ℕ → R) (p : R[X]) :
    (multiplierTransform γ p).map f = multiplierTransform (fun k ↦ f (γ k)) (p.map f) := by
  ext k; simp [coeff_map, map_mul]

/-- Evaluation formula for `multiplierTransform γ p` at `x : R`. -/
lemma eval_multiplierTransform {R : Type*} [Semiring R] (γ : ℕ → R) (p : R[X]) (x : R) :
    (multiplierTransform γ p).eval x =
      ∑ k ∈ Finset.range (p.natDegree + 1), γ k * p.coeff k * x ^ k := by
  rw [multiplierTransform_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [C_mul_X_pow_eq_monomial, eval_monomial]

/-- Algebra evaluation formula for `multiplierTransform γ p` at `x : A`. -/
lemma aeval_multiplierTransform {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (γ : ℕ → R) (p : R[X]) (x : A) :
    aeval x (multiplierTransform γ p) =
      ∑ k ∈ Finset.range (p.natDegree + 1), algebraMap R A (γ k * p.coeff k) * x ^ k := by
  rw [multiplierTransform_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [C_mul_X_pow_eq_monomial, aeval_monomial]

end MultiplierTransform

section FactorialMultiplierTransform

/-- The factorial diagonal multiplier transform associated to `Φ : R[X]`, acting on `q : R[X]`
by `T_Φ(q)(z) = ∑ k, k! * Φ.coeff k * q.coeff k * z ^ k`. -/
noncomputable def factorialMultiplierTransform {R : Type*} [Semiring R] (Φ q : R[X]) : R[X] :=
  multiplierTransform (fun k ↦ (k.factorial : R) * Φ.coeff k) q

/-- Definitional expansion of `PaperLib.Polynomial.factorialMultiplierTransform`. -/
lemma factorialMultiplierTransform_def {R : Type*} [Semiring R] (Φ q : R[X]) :
    factorialMultiplierTransform Φ q =
      multiplierTransform (fun k ↦ (k.factorial : R) * Φ.coeff k) q := by rfl

/-- The `k`-th coefficient of `factorialMultiplierTransform Φ q` is `k! * Φ.coeff k * q.coeff k`. -/
@[simp, grind =] lemma coeff_factorialMultiplierTransform {R : Type*} [Semiring R] (Φ q : R[X])
    (k : ℕ) :
    (factorialMultiplierTransform Φ q).coeff k = (k.factorial : R) * Φ.coeff k * q.coeff k := by
  rw [factorialMultiplierTransform_def, coeff_multiplierTransform]

/-- Left zero law for `factorialMultiplierTransform`. -/
@[simp, grind =] lemma factorialMultiplierTransform_zero_left {R : Type*} [Semiring R] (q : R[X]) :
    factorialMultiplierTransform (0 : R[X]) q = 0 := by ext k; simp

/-- Right zero law for `factorialMultiplierTransform`. -/
@[simp, grind =] lemma factorialMultiplierTransform_zero_right {R : Type*} [Semiring R] (Φ : R[X]) :
    factorialMultiplierTransform Φ (0 : R[X]) = 0 := by ext k; simp

/-- Over a commutative semiring, `factorialMultiplierTransform` is symmetric in its arguments. -/
lemma factorialMultiplierTransform_comm {R : Type*} [CommSemiring R] (Φ q : R[X]) :
    factorialMultiplierTransform Φ q = factorialMultiplierTransform q Φ := by
  ext k; simp only [coeff_factorialMultiplierTransform]; ring

/-- Left scalar multiplication pulls out of `factorialMultiplierTransform`. -/
lemma factorialMultiplierTransform_C_mul_left {R : Type*} [Semiring R] (a : R) (Φ q : R[X]) :
    factorialMultiplierTransform (C a * Φ) q = C a * factorialMultiplierTransform Φ q := by
  ext k; simp only [coeff_factorialMultiplierTransform, coeff_C_mul]
  rw [← mul_assoc (k.factorial : R) a (Φ.coeff k), (Nat.cast_commute k.factorial a).eq,
    mul_assoc, mul_assoc, mul_assoc]

/-- Over a commutative semiring, right scalar multiplication pulls out of
`factorialMultiplierTransform`. -/
lemma factorialMultiplierTransform_C_mul_right {R : Type*} [CommSemiring R] (a : R) (Φ q : R[X]) :
    factorialMultiplierTransform Φ (C a * q) = C a * factorialMultiplierTransform Φ q := by
  rw [factorialMultiplierTransform_comm, factorialMultiplierTransform_C_mul_left,
    factorialMultiplierTransform_comm]

/-- `factorialMultiplierTransform` commutes with polynomial coefficient maps induced by ring
homomorphisms. -/
lemma factorialMultiplierTransform_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (Φ q : R[X]) :
    (factorialMultiplierTransform Φ q).map f =
      factorialMultiplierTransform (Φ.map f) (q.map f) := by ext k; simp [coeff_map, map_mul]

end FactorialMultiplierTransform

/-! ### 2. Polynomial differential operator -/

section DiffOpPoly

/-- The constant-coefficient differential operator `D(q, c, P) = ∑ k, q_k c^k P^{(k)}`
acting on polynomials `P : R[X]`. -/
noncomputable def diffOpPoly {R : Type*} [Semiring R] (q : R[X]) (c : R) (P : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k * c ^ k) * derivative^[k] P

/-- Definitional expansion of `PaperLib.Polynomial.diffOpPoly`. -/
lemma diffOpPoly_def {R : Type*} [Semiring R] (q : R[X]) (c : R) (P : R[X]) :
    diffOpPoly q c P =
      ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k * c ^ k) * derivative^[k] P := by rfl

private lemma diffOpPoly_eq_sum_range_of_le {R : Type*} [Semiring R] (q : R[X]) (c : R)
    (P : R[X]) {n : ℕ} (hn : q.natDegree ≤ n) :
    diffOpPoly q c P = ∑ k ∈ Finset.range (n + 1), C (q.coeff k * c ^ k) * derivative^[k] P := by
  rw [diffOpPoly_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [coeff_eq_zero_of_natDegree_lt hk, zero_mul, C_0, zero_mul]

private lemma diffOpPoly_monomial {R : Type*} [Semiring R] (n : ℕ) (a c : R) (P : R[X]) :
    diffOpPoly (monomial n a) c P = C (a * c ^ n) * derivative^[n] P := by
  rw [diffOpPoly_eq_sum_range_of_le (monomial n a) c P (natDegree_monomial_le a),
    Finset.sum_eq_single n (fun k _ hk ↦ by simp [coeff_monomial, hk.symm])
      (fun hn ↦ False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))))]; simp

/-- Left zero law for `diffOpPoly`. -/
@[simp, grind =] lemma diffOpPoly_zero_left {R : Type*} [Semiring R] (c : R) (P : R[X]) :
    diffOpPoly (0 : R[X]) c P = 0 := by simp [diffOpPoly_def]

/-- Right zero law for `diffOpPoly`. -/
@[simp, grind =] lemma diffOpPoly_zero_right {R : Type*} [Semiring R] (q : R[X]) (c : R) :
    diffOpPoly q c (0 : R[X]) = 0 := by simp [diffOpPoly_def]

/-- Applying `diffOpPoly 1 c` leaves `P` unchanged. -/
@[simp, grind =] lemma diffOpPoly_one_left {R : Type*} [Semiring R] (c : R) (P : R[X]) :
    diffOpPoly (1 : R[X]) c P = P := by simpa using diffOpPoly_monomial 0 (1 : R) c P

/-- Applying `diffOpPoly (C a) c` multiplies `P` by `C a`. -/
@[simp, grind =] lemma diffOpPoly_C {R : Type*} [Semiring R] (a c : R) (P : R[X]) :
    diffOpPoly (C a) c P = C a * P := by
  simpa [← monomial_zero_left] using diffOpPoly_monomial 0 a c P

/-- Applying `diffOpPoly X c` produces `C c * P.derivative`. -/
@[simp, grind =] lemma diffOpPoly_X {R : Type*} [Semiring R] (c : R) (P : R[X]) :
    diffOpPoly (X : R[X]) c P = C c * P.derivative := by
  simpa [← monomial_one_one_eq_X] using diffOpPoly_monomial 1 (1 : R) c P

/-- Applying `diffOpPoly (X ^ n) c` produces `C (c ^ n) * derivative^[n] P`. -/
lemma diffOpPoly_X_pow {R : Type*} [Semiring R] (n : ℕ) (c : R) (P : R[X]) :
    diffOpPoly (X ^ n : R[X]) c P = C (c ^ n) * derivative^[n] P := by
  simpa [← monomial_one_right_eq_X_pow] using diffOpPoly_monomial n (1 : R) c P

/-- `diffOpPoly` is additive in its polynomial operator argument. -/
lemma diffOpPoly_add_left {R : Type*} [Semiring R] (q₁ q₂ : R[X]) (c : R) (P : R[X]) :
    diffOpPoly (q₁ + q₂) c P = diffOpPoly q₁ c P + diffOpPoly q₂ c P := by
  rw [diffOpPoly_eq_sum_range_of_le (q₁ + q₂) c P (natDegree_add_le q₁ q₂),
    diffOpPoly_eq_sum_range_of_le q₁ c P (le_max_left _ _),
    diffOpPoly_eq_sum_range_of_le q₂ c P (le_max_right _ _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_add, add_mul, map_add, add_mul]

/-- Left scalar multiplication pulls out of the operator argument of `diffOpPoly`. -/
lemma diffOpPoly_C_mul_left {R : Type*} [Semiring R] (a : R) (q : R[X]) (c : R) (P : R[X]) :
    diffOpPoly (C a * q) c P = C a * diffOpPoly q c P := by
  rw [diffOpPoly_eq_sum_range_of_le (C a * q) c P (natDegree_C_mul_le a q),
    diffOpPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_C_mul, mul_assoc, map_mul, mul_assoc]

private lemma iterate_derivative_add {R : Type*} [Semiring R] (k : ℕ) (P₁ P₂ : R[X]) :
    derivative^[k] (P₁ + P₂) = derivative^[k] P₁ + derivative^[k] P₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, derivative_add]

/-- `diffOpPoly` is additive in the polynomial operand `P`. -/
lemma diffOpPoly_add_right {R : Type*} [Semiring R] (q : R[X]) (c : R) (P₁ P₂ : R[X]) :
    diffOpPoly q c (P₁ + P₂) = diffOpPoly q c P₁ + diffOpPoly q c P₂ := by
  simp only [diffOpPoly_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iterate_derivative_add, mul_add]

/-- Over a commutative semiring, scalar multiplication `C a * ·` commutes with `diffOpPoly q c`. -/
lemma diffOpPoly_C_mul_right {R : Type*} [CommSemiring R] (q : R[X]) (c a : R) (P : R[X]) :
    diffOpPoly q c (C a * P) = C a * diffOpPoly q c P := by
  simp only [diffOpPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iterate_derivative_C_mul, mul_left_comm]

/-- Over a commutative semiring, `diffOpPoly` turns multiplication of differential symbols into
operator composition: `D(u * v, c, P) = D(u, c, D(v, c, P))`. -/
theorem diffOpPoly_mul_left {R : Type*} [CommSemiring R] (u v : R[X]) (c : R) (P : R[X]) :
    diffOpPoly (u * v) c P = diffOpPoly u c (diffOpPoly v c P) := by
  induction u using Polynomial.induction_on' with
  | add u₁ u₂ ih₁ ih₂ => rw [add_mul, diffOpPoly_add_left, diffOpPoly_add_left, ih₁, ih₂]
  | monomial n a =>
    induction v using Polynomial.induction_on' with
    | add v₁ v₂ ih₁ ih₂ =>
      rw [mul_add, diffOpPoly_add_left, diffOpPoly_add_left, diffOpPoly_add_right, ih₁, ih₂]
    | monomial m b =>
      rw [monomial_mul_monomial, diffOpPoly_monomial, diffOpPoly_monomial, diffOpPoly_monomial,
        iterate_derivative_C_mul, ← Function.iterate_add_apply, ← mul_assoc, ← C_mul]
      congr 2; rw [pow_add]; ring

/-- Expansion of `diffOpPoly` for a product of linear factors `∏ (X + C β)` as a composition of
first-order operators `Q ↦ C β * Q + C c * Q.derivative`. -/
theorem diffOpPoly_prod_X_add_C {R : Type*} [CommSemiring R] (L : List R) (c : R) (P : R[X]) :
    diffOpPoly (L.map fun β ↦ X + C β).prod c P =
      L.foldr (fun β Q ↦ C β * Q + C c * Q.derivative) P := by
  induction L with
  | nil => simp
  | cons β L ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons]
    rw [diffOpPoly_mul_left, diffOpPoly_add_left, diffOpPoly_X, diffOpPoly_C, ih]; ring

/-- `diffOpPoly` commutes with polynomial coefficient maps induced by ring homomorphisms. -/
lemma diffOpPoly_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (q : R[X]) (c : R) (P : R[X]) :
    (diffOpPoly q c P).map f = diffOpPoly (q.map f) (f c) (P.map f) := by
  rw [diffOpPoly_eq_sum_range_of_le (q.map f) (f c) (P.map f) natDegree_map_le,
    diffOpPoly_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.map_mul, Polynomial.map_C, map_mul, map_pow, coeff_map, iterate_derivative_map]

private lemma eval_zero_iterate_derivative {R : Type*} [Semiring R] (P : R[X]) (k : ℕ) :
    (derivative^[k] P).eval 0 = (k.factorial : R) * P.coeff k := by
  induction k generalizing P with
  | zero => simp [← coeff_zero_eq_eval_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, coeff_derivative, Nat.factorial_succ, Nat.cast_mul,
      ← Nat.cast_add_one, ← (Nat.cast_commute (k + 1) (P.coeff (k + 1))).eq,
      ← mul_assoc, (Nat.cast_commute k.factorial ((k + 1 : ℕ) : R)).eq, mul_assoc]

/-- Evaluating `diffOpPoly q c P` at `0` recovers `(factorialMultiplierTransform q P).eval c`. -/
theorem eval_diffOpPoly_zero {R : Type*} [CommSemiring R] (q : R[X]) (c : R) (P : R[X]) :
    (diffOpPoly q c P).eval 0 = (factorialMultiplierTransform q P).eval c := by
  rw [diffOpPoly_def, eval_finsetSum, factorialMultiplierTransform_comm,
    factorialMultiplierTransform_def, eval_multiplierTransform]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C, eval_zero_iterate_derivative]; ring

/-- Evaluating `diffOpPoly (Φ.map (algebraMap R A)) z (q.map (algebraMap R A))` at `0` equals
`aeval z (factorialMultiplierTransform Φ q)`. -/
theorem aeval_diffOpPoly_zero {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (Φ q : R[X]) (z : A) :
    (diffOpPoly (Φ.map (algebraMap R A)) z (q.map (algebraMap R A))).eval 0 =
      aeval z (factorialMultiplierTransform Φ q) := by
  rw [eval_diffOpPoly_zero, ← factorialMultiplierTransform_map, eval_map_algebraMap]

end DiffOpPoly

/-! ### 3. Analytic differential operator -/

section DiffOp

/-- The constant-coefficient differential operator `D(q, z, f)(y) = ∑ k, q_k z^k f^{(k)}(y)`
acting on functions `f : 𝕜 → 𝕜` over a nontrivially normed field `𝕜`. -/
noncomputable def diffOp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜[X]) (z : 𝕜) (f : 𝕜 → 𝕜) (y : 𝕜) : 𝕜 :=
  ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * z ^ k * iteratedDeriv k f y

/-- Definitional expansion of `PaperLib.Polynomial.diffOp`. -/
lemma diffOp_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜[X]) (z : 𝕜) (f : 𝕜 → 𝕜) (y : 𝕜) :
    diffOp q z f y =
      ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * z ^ k * iteratedDeriv k f y := by rfl

private lemma diffOp_eq_sum_range_of_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜[X]) (z : 𝕜) (f : 𝕜 → 𝕜) (y : 𝕜) {n : ℕ} (hn : q.natDegree ≤ n) :
    diffOp q z f y =
      ∑ k ∈ Finset.range (n + 1), q.coeff k * z ^ k * iteratedDeriv k f y := by
  rw [diffOp_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk; rw [coeff_eq_zero_of_natDegree_lt hk, zero_mul, zero_mul]

private lemma diffOp_monomial {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (n : ℕ) (a z : 𝕜) (f : 𝕜 → 𝕜) (y : 𝕜) :
    diffOp (monomial n a) z f y = a * z ^ n * iteratedDeriv n f y := by
  rw [diffOp_eq_sum_range_of_le (monomial n a) z f y (natDegree_monomial_le a),
    Finset.sum_eq_single n (fun k _ hk ↦ by simp [coeff_monomial, hk.symm])
      (fun hn ↦ False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))))]; simp

/-- Left zero law for `diffOp`. -/
@[simp, grind =] lemma diffOp_zero_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (z : 𝕜) (f : 𝕜 → 𝕜) (y : 𝕜) : diffOp (0 : 𝕜[X]) z f y = 0 := by simp [diffOp_def]

/-- Applying `diffOp 1 z` evaluates `f` at `y`. -/
@[simp, grind =] lemma diffOp_one_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (z : 𝕜) (f : 𝕜 → 𝕜) (y : 𝕜) : diffOp (1 : 𝕜[X]) z f y = f y := by
  simpa using diffOp_monomial 0 (1 : 𝕜) z f y

/-- Applying `diffOp (C a) z` scales `f y` by `a`. -/
@[simp, grind =] lemma diffOp_C {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a z : 𝕜) (f : 𝕜 → 𝕜) (y : 𝕜) : diffOp (C a) z f y = a * f y := by
  simpa [← monomial_zero_left] using diffOp_monomial 0 a z f y

/-- Applying `diffOp X z` yields `z * deriv f y`. -/
@[simp, grind =] lemma diffOp_X {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (z : 𝕜) (f : 𝕜 → 𝕜) (y : 𝕜) : diffOp (X : 𝕜[X]) z f y = z * deriv f y := by
  simpa [← monomial_one_one_eq_X, iteratedDeriv_one] using diffOp_monomial 1 (1 : 𝕜) z f y

/-- Applying `diffOp (X ^ n) z` yields `z ^ n * iteratedDeriv n f y`. -/
lemma diffOp_X_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (n : ℕ) (z : 𝕜) (f : 𝕜 → 𝕜) (y : 𝕜) :
    diffOp (X ^ n : 𝕜[X]) z f y = z ^ n * iteratedDeriv n f y := by
  simpa [← monomial_one_right_eq_X_pow] using diffOp_monomial n (1 : 𝕜) z f y

/-- `diffOp` is additive in its polynomial operator argument. -/
lemma diffOp_add_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q₁ q₂ : 𝕜[X]) (z : 𝕜) (f : 𝕜 → 𝕜) (y : 𝕜) :
    diffOp (q₁ + q₂) z f y = diffOp q₁ z f y + diffOp q₂ z f y := by
  rw [diffOp_eq_sum_range_of_le (q₁ + q₂) z f y (natDegree_add_le q₁ q₂),
    diffOp_eq_sum_range_of_le q₁ z f y (le_max_left _ _),
    diffOp_eq_sum_range_of_le q₂ z f y (le_max_right _ _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_add, add_mul, add_mul]

/-- Left scalar multiplication pulls out of the polynomial operator argument of `diffOp`. -/
lemma diffOp_C_mul_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a : 𝕜) (q : 𝕜[X]) (z : 𝕜) (f : 𝕜 → 𝕜) (y : 𝕜) :
    diffOp (C a * q) z f y = a * diffOp q z f y := by
  rw [diffOp_eq_sum_range_of_le (C a * q) z f y (natDegree_C_mul_le a q),
    diffOp_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_C_mul]; ring

/-- `diffOp` is additive in the function argument when `f` and `g` are `C^{deg q}` at `y`. -/
lemma diffOp_add_right {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜[X]) (z : 𝕜) {f g : 𝕜 → 𝕜} {y : 𝕜}
    (hf : ContDiffAt 𝕜 q.natDegree f y) (hg : ContDiffAt 𝕜 q.natDegree g y) :
    diffOp q z (f + g) y = diffOp q z f y + diffOp q z g y := by
  simp only [diffOp_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : (k : WithTop ℕ∞) ≤ q.natDegree :=
    Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [iteratedDeriv_add (hf.of_le hk_le) (hg.of_le hk_le), mul_add]

/-- Scalar multiplication pulls out of the function argument of `diffOp`. -/
lemma diffOp_smul_right {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜[X]) (z a : 𝕜) (f : 𝕜 → 𝕜) (y : 𝕜) :
    diffOp q z (a • f) y = a • diffOp q z f y := by
  simp only [diffOp_def, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDeriv_const_smul_field, smul_eq_mul]; ring

private lemma contDiff_top_iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} (hf : ContDiff 𝕜 ⊤ f) (k : ℕ) : ContDiff 𝕜 ⊤ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv'

private lemma contDiff_top_diffOp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜[X]) (z : 𝕜) {f : 𝕜 → 𝕜} (hf : ContDiff 𝕜 ⊤ f) :
    ContDiff 𝕜 ⊤ (diffOp q z f) := by
  classical
  have hsum : ∀ s : Finset ℕ, ContDiff 𝕜 ⊤
      (fun y ↦ ∑ k ∈ s, (q.coeff k * z ^ k) • iteratedDeriv k f y) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert k s hk ih =>
      have hterm : ContDiff 𝕜 ⊤ (fun y ↦ (q.coeff k * z ^ k) • iteratedDeriv k f y) :=
        (contDiff_top_iteratedDeriv hf k).const_smul (q.coeff k * z ^ k)
      simpa [Finset.sum_insert hk] using hterm.add ih
  convert hsum (Finset.range (q.natDegree + 1)) using 1
  ext y; simp [diffOp_def, smul_eq_mul]

/-- Over a nontrivially normed field, `diffOp` turns polynomial multiplication into operator
composition on smooth (`ContDiff 𝕜 ⊤`) functions. -/
theorem diffOp_mul_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (u v : 𝕜[X]) (z : 𝕜) {f : 𝕜 → 𝕜} (hf : ContDiff 𝕜 ⊤ f) (y : 𝕜) :
    diffOp (u * v) z f y = diffOp u z (diffOp v z f) y := by
  induction u using Polynomial.induction_on' with
  | add u₁ u₂ ih₁ ih₂ => rw [add_mul, diffOp_add_left, diffOp_add_left, ih₁, ih₂]
  | monomial n a =>
    induction v using Polynomial.induction_on' with
    | add v₁ v₂ ih₁ ih₂ =>
      have hv : diffOp (v₁ + v₂) z f = diffOp v₁ z f + diffOp v₂ z f :=
        _root_.funext fun w ↦ diffOp_add_left v₁ v₂ z f w
      rw [mul_add, diffOp_add_left, hv,
        diffOp_add_right _ _ ((contDiff_top_diffOp v₁ z hf).contDiffAt.of_le le_top)
          ((contDiff_top_diffOp v₂ z hf).contDiffAt.of_le le_top), ih₁, ih₂]
    | monomial m b =>
      have hv : diffOp (monomial m b) z f = (b * z ^ m) • iteratedDeriv m f := by
        ext w; simp [diffOp_monomial, smul_eq_mul]
      rw [monomial_mul_monomial, diffOp_monomial, diffOp_monomial, hv,
        iteratedDeriv_const_smul_field, smul_eq_mul, iteratedDeriv_eq_iterate,
        iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, pow_add]
      ring

/-- Specialization of `PaperLib.Polynomial.diffOp_mul_left` to entire functions `f : ℂ → ℂ`. -/
theorem diffOp_mul_left_of_differentiable (u v : ℂ[X]) (z : ℂ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (y : ℂ) :
    diffOp (u * v) z f y = diffOp u z (diffOp v z f) y :=
  diffOp_mul_left u v z hf.contDiff y

/-- Expansion of `diffOp` for a product of linear factors `∏ (X + C β)` on smooth functions. -/
theorem diffOp_prod_X_add_C {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (L : List 𝕜) (z : 𝕜) {f : 𝕜 → 𝕜} (hf : ContDiff 𝕜 ⊤ f) (y : 𝕜) :
    diffOp (L.map fun β ↦ X + C β).prod z f y =
      L.foldr (fun β g w ↦ β * g w + z * deriv g w) f y := by
  induction L generalizing y with
  | nil => simp
  | cons β L ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons]
    have hfun : diffOp (L.map fun γ ↦ X + C γ).prod z f =
        L.foldr (fun γ g w ↦ γ * g w + z * deriv g w) f := _root_.funext fun w ↦ ih w
    rw [diffOp_mul_left _ _ z hf, diffOp_add_left, diffOp_X, diffOp_C, hfun]; ring

/-- On a polynomial function `w ↦ P.eval w`, `diffOp` coincides with `diffOpPoly`. -/
theorem diffOp_eval_eq_eval_diffOpPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q P : 𝕜[X]) (z y : 𝕜) :
    diffOp q z (fun w ↦ P.eval w) y = (diffOpPoly q z P).eval y := by
  rw [diffOp_def, diffOpPoly_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.iteratedDeriv, eval_mul, eval_C]

/-- Evaluating `diffOp Φ z (fun w ↦ q.eval w)` at `0` recovers
`(factorialMultiplierTransform Φ q).eval z`. -/
theorem diffOp_eval_zero_eq_eval_factorialMultiplierTransform {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] (Φ q : 𝕜[X]) (z : 𝕜) :
    diffOp Φ z (fun w ↦ q.eval w) 0 = (factorialMultiplierTransform Φ q).eval z := by
  rw [diffOp_eval_eq_eval_diffOpPoly, eval_diffOpPoly_zero]

/-- Evaluating `diffOp (Φ.map (algebraMap ℝ ℂ)) z (fun y ↦ aeval y q)` at `0` recovers
`aeval z (factorialMultiplierTransform Φ q)` for real polynomials `Φ, q : ℝ[X]`. -/
theorem diffOp_aeval_zero (Φ q : ℝ[X]) (z : ℂ) :
    diffOp (Φ.map (algebraMap ℝ ℂ)) z (fun y ↦ aeval y q) 0 =
      aeval z (factorialMultiplierTransform Φ q) := by
  have heq : (fun y : ℂ ↦ aeval y q) = fun y : ℂ ↦ (q.map (algebraMap ℝ ℂ)).eval y := by
    ext y; rw [aeval_def, eval₂_eq_eval_map]
  rw [heq, diffOp_eval_eq_eval_diffOpPoly, aeval_diffOpPoly_zero]

end DiffOp

end PaperLib.Polynomial

/-! ### 4. Rolle root-counting, Laguerre–Pólya derivative closure, and Hermite–Poulain -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section RolleAndHermitePoulain

/-- **Rolle root-counting for nonpositive roots**: if `P : ℝ[X]` has nonpositive real roots, then
so does `P.derivative`. -/
theorem IsNonposRoots.derivative {P : ℝ[X]} (hP : IsNonposRoots P) :
    IsNonposRoots P.derivative := by
  refine isNonposRoots_of_splits_of_coeff_same_sign hP.splits.derivative ?_
  rcases hP.coeff_same_sign with hpos | hneg
  · left; intro k; rw [coeff_derivative]; exact mul_nonneg (hpos (k + 1)) (by positivity)
  · right; intro k; rw [coeff_derivative]
    exact mul_nonpos_of_nonpos_of_nonneg (hneg (k + 1)) (by positivity)

end RolleAndHermitePoulain

end PaperLib.Polynomial

namespace PaperLib.Complex

open _root_.Complex

section LaguerrePolyaDeriv

/-- Differentiation preserves `PaperLib.Complex.IsLaguerrePolya`. -/
theorem IsLaguerrePolya.deriv {f : ℂ → ℂ} (hf : IsLaguerrePolya f) :
    IsLaguerrePolya (_root_.deriv f) := by
  rcases (isLaguerrePolya_iff f).mp hf with ⟨hre, p, hp, hconv⟩
  refine (isLaguerrePolya_iff _).mpr ⟨hre.deriv, fun n ↦ (p n).derivative,
    fun n ↦ (hp n).derivative, ?_⟩
  have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (fun z ↦ Polynomial.aeval z (p n)) Set.univ :=
    Eventually.of_forall fun n ↦ (p n).differentiable_aeval.differentiableOn
  exact (hconv.deriv hdiff isOpen_univ).congr fun n z _ ↦ by
    simp only [Function.comp_apply, Polynomial.deriv_aeval]

/-- Differentiation preserves `PaperLib.Complex.IsLaguerrePolyaINeg`. -/
theorem IsLaguerrePolyaINeg.deriv {f : ℂ → ℂ} (hf : IsLaguerrePolyaINeg f) :
    IsLaguerrePolyaINeg (_root_.deriv f) := by
  rcases (isLaguerrePolyaINeg_iff f).mp hf with ⟨hre, p, hp, hconv⟩
  refine (isLaguerrePolyaINeg_iff _).mpr ⟨hre.deriv, fun n ↦ (p n).derivative,
    fun n ↦ (hp n).derivative, ?_⟩
  have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (fun z ↦ Polynomial.aeval z (p n)) Set.univ :=
    Eventually.of_forall fun n ↦ (p n).differentiable_aeval.differentiableOn
  exact (hconv.deriv hdiff isOpen_univ).congr fun n z _ ↦ by
    simp only [Function.comp_apply, Polynomial.deriv_aeval]

/-- Differentiation preserves `PaperLib.Complex.IsLaguerrePolyaI`. -/
theorem IsLaguerrePolyaI.deriv {f : ℂ → ℂ} (hf : IsLaguerrePolyaI f) :
    IsLaguerrePolyaI (_root_.deriv f) := by
  rcases (isLaguerrePolyaI_iff f).mp hf with h | h
  · exact (isLaguerrePolyaI_iff _).mpr (Or.inl h.deriv)
  · have hfd : Differentiable ℂ f := hf.isRealEntire.differentiable
    have hneg_deriv : (fun z ↦ _root_.deriv f (-z)) =
        fun z ↦ ((-1 : ℝ) : ℂ) * _root_.deriv (fun w ↦ f (-w)) z := by
      ext z
      have hd : HasDerivAt (fun w : ℂ ↦ f (-w)) (-_root_.deriv f (-z)) z := by
        simpa [Function.comp_def] using (hfd (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
      rw [hd.deriv]; simp
    refine (isLaguerrePolyaI_iff _).mpr (Or.inr ?_)
    rw [hneg_deriv]; exact h.deriv.smul_real (-1)

end LaguerrePolyaDeriv

end PaperLib.Complex

namespace PaperLib.Polynomial

open _root_.Polynomial

section RolleLinearComb

private lemma linearComb_derivative_ne_zero_and_deg {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0)
    {β c : K} (hβ : β ≠ 0) :
    C β * P + C c * P.derivative ≠ 0 ∧ (C β * P + C c * P.derivative).natDegree = P.natDegree := by
  have hdegβ : (C β * P).natDegree = P.natDegree := natDegree_C_mul hβ
  by_cases h0 : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h0, derivative_C, mul_zero, add_zero]
    have hC0 : P.coeff 0 ≠ 0 := fun hc ↦ hP (by rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero])
    exact ⟨mul_ne_zero (C_ne_zero.mpr hβ) (C_ne_zero.mpr hC0),
      by rw [← map_mul, natDegree_C, natDegree_C]⟩
  · have hlt : (C c * P.derivative).natDegree < (C β * P).natDegree := by
      rw [hdegβ]
      by_cases hd : P.derivative = 0
      · simp [hd]; omega
      · exact (natDegree_C_mul_le c _).trans_lt (natDegree_derivative_lt h0)
    have hne : C β * P + C c * P.derivative ≠ 0 := fun hzero ↦ by
      have h1 : (C β * P).degree = (-(C c * P.derivative)).degree := by
        rw [eq_neg_of_add_eq_zero_left hzero]
      rw [degree_neg] at h1; exact (degree_lt_degree hlt).ne h1.symm
    exact ⟨hne, by rw [natDegree_add_eq_left_of_natDegree_lt hlt, hdegβ]⟩

private lemma rootMultiplicity_linearComb_derivative {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (hP : P ≠ 0) {β c : K} (hc : c ≠ 0)
    (hne : C β * P + C c * P.derivative ≠ 0) {r : K} (hr : P.eval r = 0) :
    (C β * P + C c * P.derivative).rootMultiplicity r = P.rootMultiplicity r - 1 := by
  set m := P.rootMultiplicity r
  have hm : 1 ≤ m := Nat.succ_le_of_lt ((rootMultiplicity_pos hP).mpr hr)
  obtain ⟨Q, hPQ, hQr⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP r
  have hQne : Q.eval r ≠ 0 := fun h0 ↦ hQr (dvd_iff_isRoot.mpr h0)
  have hP1 : C β * P + C c * P.derivative = (X - C r) ^ (m - 1) *
      (C β * (X - C r) * Q + C c * (C (m : K) * Q + (X - C r) * Q.derivative)) := by
    have hpow : (X - C r) ^ m = (X - C r) ^ (m - 1) * (X - C r) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    have hder : derivative ((X - C r) ^ m) = C (m : K) * (X - C r) ^ (m - 1) := by
      rw [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
        C_eq_natCast]
    rw [hPQ, derivative_mul, hder, hpow]; ring
  set R := C β * (X - C r) * Q + C c * (C (m : K) * Q + (X - C r) * Q.derivative)
  have hRr : R.eval r ≠ 0 := by
    simp only [R, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, zero_mul,
      zero_add, add_zero]
    exact mul_ne_zero hc (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hQne)
  rw [hP1, rootMultiplicity_mul (hP1 ▸ hne), rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_eq_zero hRr, add_zero]

private lemma exists_hasDerivAt_eq_zero_Ioi {f f' : ℝ → ℝ} {a : ℝ}
    (hf : Continuous f) (ha0 : f a = 0) (htop : Tendsto f atTop (𝓝 0))
    (hdiff : ∀ x > a, HasDerivAt f (f' x) x) : ∃ c > a, f' c = 0 := by
  have hpos : ∀ (g g' : ℝ → ℝ) (x₀ : ℝ), Continuous g → g a = 0 →
      Tendsto g atTop (𝓝 0) → (∀ x > a, HasDerivAt g (g' x) x) →
      a < x₀ → 0 < g x₀ → ∃ c > a, g' c = 0 := fun g g' x₀ hg hga hgtop hgdiff hx₀a hgt ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hgtop.eventually (gt_mem_nhds hgt))
    set b := max M (x₀ + 1)
    have hxb : x₀ < b := by linarith [le_max_right M (x₀ + 1)]
    obtain ⟨c, hcIcc, hcmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (hx₀a.trans hxb).le) hg.continuousOn
    have hcge : g x₀ ≤ g c := hcmax ⟨hx₀a.le, hxb.le⟩
    have hcIoo : c ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne hcIcc.1 (fun h ↦ by linarith [h ▸ hcge]),
       lt_of_le_of_ne hcIcc.2 (fun h ↦ by linarith [h ▸ hcge, hM b (le_max_left M (x₀ + 1))])⟩
    exact ⟨c, hcIoo.1,
      (hcmax.isLocalMax (Icc_mem_nhds hcIoo.1 hcIoo.2)).hasDerivAt_eq_zero (hgdiff c hcIoo.1)⟩
  by_cases hzero : ∀ x > a, f x = 0
  · exact ⟨a + 1, by linarith, (hdiff (a + 1) (by linarith)).unique
      ((hasDerivAt_const (a + 1) (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds (by linarith)) fun x hx ↦ hzero x hx))⟩
  · push Not at hzero; obtain ⟨x₀, hx₀a, hx₀ne⟩ := hzero
    rcases lt_or_gt_of_ne hx₀ne with hneg | hgt
    · obtain ⟨c, hc, hfc⟩ := hpos (fun x ↦ -f x) (fun x ↦ -f' x) x₀ hf.neg (by simp [ha0])
        (by simpa using htop.neg) (fun x hx ↦ (hdiff x hx).fun_neg) hx₀a (neg_pos.mpr hneg)
      exact ⟨c, hc, neg_eq_zero.mp hfc⟩
    · exact hpos f f' x₀ hf ha0 htop hdiff hx₀a hgt

private lemma tendsto_exp_neg_mul_eval_atTop (P : ℝ[X]) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Real.exp (-a * x) * P.eval x) atTop (𝓝 0) := by
  have heq : (fun x : ℝ ↦ Real.exp (-a * x) * P.eval x) =
      fun x ↦ (P.comp (C a⁻¹ * X)).eval (a * x) / Real.exp (a * x) := by
    ext x; rw [eval_comp, eval_mul, eval_C, eval_X, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul,
      neg_mul, Real.exp_neg, div_eq_inv_mul]
  rw [heq]; exact (P.comp (C a⁻¹ * X)).tendsto_div_exp_atTop.comp (tendsto_id.const_mul_atTop ha)

private lemma finset_sort_strict {s : Finset ℝ} {i j : ℕ}
    (hi : i < (s.sort (· ≤ ·)).length) (hj : j < (s.sort (· ≤ ·)).length) (hij : i < j) :
    (s.sort (· ≤ ·))[i] < (s.sort (· ≤ ·))[j] :=
  lt_of_le_of_ne (List.pairwise_iff_getElem.mp (Finset.pairwise_sort s (· ≤ ·)) _ _ hi hj hij)
    fun heq ↦ by
      have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup s (· ≤ ·))).mp heq; omega

private lemma finset_sort_le_of_le {s : Finset ℝ} {i j : ℕ}
    (hi : i < (s.sort (· ≤ ·)).length) (hj : j < (s.sort (· ≤ ·)).length) (hij : i ≤ j) :
    (s.sort (· ≤ ·))[i] ≤ (s.sort (· ≤ ·))[j] :=
  (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl)
    fun h ↦ (finset_sort_strict hi hj h).le

private lemma card_multiset_ge_sum_count {M : Multiset ℝ} (U : Finset ℝ) :
    ∑ a ∈ U, M.count a ≤ M.card := by
  classical
  have hsub : ∑ a ∈ U, M.count a = ∑ a ∈ U ∩ M.toFinset, M.count a := by
    refine (Finset.sum_subset Finset.inter_subset_left fun a ha hnot ↦ ?_).symm
    exact Multiset.count_eq_zero_of_notMem fun hm ↦
      hnot (Finset.mem_inter.mpr ⟨ha, Multiset.mem_toFinset.mpr hm⟩)
  rw [hsub, ← Multiset.toFinset_sum_count_eq M]
  exact Finset.sum_le_sum_of_subset Finset.inter_subset_right

private lemma splits_C_mul_add_C_mul_derivative_of_pos_of_neg {P : ℝ[X]} (hP : P.Splits)
    {β c : ℝ} (hβ : 0 < β) (hc : c < 0) :
    (C β * P + C c * P.derivative).Splits := by
  classical
  by_cases hP0 : P = 0
  · subst hP0; simp
  by_cases hdeg0 : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdeg0, derivative_C, mul_zero, add_zero, ← C_mul]
    exact Splits.C _
  set P₁ := C β * P + C c * P.derivative
  obtain ⟨hP₁, hdeg⟩ := linearComb_derivative_ne_zero_and_deg hP0 hβ.ne' (c := c)
  set s := P.roots.toFinset
  have hs_ne : s.Nonempty := Multiset.toFinset_nonempty.mpr (hP.roots_ne_zero hdeg0)
  have hLlen : (s.sort (· ≤ ·)).length = s.card := Finset.length_sort _
  have hk_pos : 0 < (s.sort (· ≤ ·)).length := hLlen ▸ hs_ne.card_pos
  let F : ℝ → ℝ := fun x ↦ Real.exp (β / c * x) * P.eval x
  let F' : ℝ → ℝ := fun x ↦ Real.exp (β / c * x) / c * P₁.eval x
  have hFderiv : ∀ x, HasDerivAt F (F' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.exp (β / c * t)) (Real.exp (β / c * x) * (β / c)) x :=
      (by simpa using (hasDerivAt_id x).const_mul (β / c) :
        HasDerivAt (fun t ↦ β / c * t) _ x).exp
    convert h1.mul (Polynomial.hasDerivAt P x) using 1
    simp only [F', P₁, eval_add, eval_mul, eval_C]; field_simp [hc.ne]
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hFderiv x).continuousAt
  have hFzero : ∀ r ∈ s, F r = 0 := fun r hr ↦ by
    have h0 : P.eval r = 0 := (mem_roots hP0).mp (Multiset.mem_toFinset.mp hr); simp [F, h0]
  have hF'zero : ∀ {x}, F' x = 0 → P₁.eval x = 0 := fun hx ↦
    (mul_eq_zero.mp hx).resolve_left (div_ne_zero (Real.exp_pos _).ne' hc.ne)
  have hmid : ∀ i : Fin ((s.sort (· ≤ ·)).length - 1),
      ∃ y ∈ Set.Ioo (s.sort (· ≤ ·))[i.val] (s.sort (· ≤ ·))[i.val + 1], P₁.eval y = 0 := fun i ↦ by
    have hi : i.val < (s.sort (· ≤ ·)).length := by omega
    have hi1 : i.val + 1 < (s.sort (· ≤ ·)).length := by omega
    have h1 := hFzero _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    have h2 := hFzero _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi1))
    obtain ⟨y, hy, hFy⟩ := exists_hasDerivAt_eq_zero (finset_sort_strict hi hi1 (by omega))
      hFcont.continuousOn (h1.trans h2.symm) (fun t _ ↦ hFderiv t)
    exact ⟨y, hy, hF'zero hFy⟩
  choose ym hym_Ioo hym_root using hmid
  have hym_inj : Function.Injective ym := fun i j hij ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle := finset_sort_le_of_le (s := s) (by omega) (by omega) (Nat.succ_le_of_lt hlt)
      linarith [hle, (hym_Ioo i).2, (hym_Ioo j).1]
    · have hle := finset_sort_le_of_le (s := s) (by omega) (by omega) (Nat.succ_le_of_lt hgt)
      linarith [hle, (hym_Ioo j).2, (hym_Ioo i).1]
  have hym_not_s : ∀ i, ym i ∉ s := fun i hmem ↦ by
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hmem)
    rcases lt_or_ge j (i.val + 1) with hlt | hge
    · have hle := finset_sort_le_of_le (s := s) hj (by omega) (Nat.le_of_lt_succ hlt)
      linarith [hle, (hym_Ioo i).1]
    · have hle := finset_sort_le_of_le (s := s) (by omega) hj hge
      linarith [hle, (hym_Ioo i).2]
  have hlast : (s.sort (· ≤ ·)).length - 1 < (s.sort (· ≤ ·)).length := by omega
  obtain ⟨ye, hye_gt, hFy⟩ := exists_hasDerivAt_eq_zero_Ioi
    (a := (s.sort (· ≤ ·))[(s.sort (· ≤ ·)).length - 1]) hFcont
    (hFzero _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlast)))
    (by simpa [F, neg_neg] using
      tendsto_exp_neg_mul_eval_atTop P (neg_pos.mpr (div_neg_of_pos_of_neg hβ hc)))
    (fun x _ ↦ hFderiv x)
  have hye_not_s : ye ∉ s := fun hmem ↦ by
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hmem)
    have hle := finset_sort_le_of_le (s := s) hj hlast (Nat.le_sub_one_of_lt hj)
    linarith [hle, hye_gt]
  have hye_ne_ym : ∀ i, ye ≠ ym i := fun i heq ↦ by
    have hle := finset_sort_le_of_le (s := s) (by omega) hlast
      (show i.val + 1 ≤ (s.sort (· ≤ ·)).length - 1 by omega)
    linarith [hle, hye_gt, (hym_Ioo i).2]
  set T := insert ye (Finset.univ.image ym)
  have hTcard : T.card = s.card := by
    rw [Finset.card_insert_of_notMem (fun hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩; exact hye_ne_ym i hi.symm),
      Finset.card_image_of_injective _ hym_inj, Finset.card_fin]
    omega
  have hdisj : Disjoint s T := Finset.disjoint_right.mpr fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hmem
    · exact hye_not_s
    · rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩; exact hym_not_s i
  have hsum_s : (∑ r ∈ s, P₁.roots.count r) + s.card = P.natDegree := by
    have h1 : ∀ r ∈ s, P₁.roots.count r + 1 = P.roots.count r := fun r hr ↦ by
      rw [count_roots, rootMultiplicity_linearComb_derivative hP0 hc.ne hP₁
        ((mem_roots hP0).mp (Multiset.mem_toFinset.mp hr)), ← count_roots]
      have hpos : 1 ≤ P.roots.count r := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr); omega
    have h2 := Finset.sum_congr rfl h1
    rwa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Multiset.toFinset_sum_count_eq, ← hP.natDegree_eq_card_roots] at h2
  have hsum_T : T.card ≤ ∑ y ∈ T, P₁.roots.count y := by
    calc T.card = ∑ _y ∈ T, 1 := by simp
      _ ≤ ∑ y ∈ T, P₁.roots.count y := Finset.sum_le_sum fun y hy ↦ by
          refine Multiset.count_pos.mpr ((mem_roots hP₁).mpr ?_)
          rcases Finset.mem_insert.mp hy with rfl | hmem
          · exact hF'zero hFy
          · rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩; exact hym_root i
  have hle_deg : P₁.natDegree ≤ P₁.roots.card := by
    calc P₁.natDegree = P.natDegree := hdeg
      _ = (∑ r ∈ s, P₁.roots.count r) + T.card := by rw [hTcard, hsum_s]
      _ ≤ (∑ r ∈ s, P₁.roots.count r) + ∑ y ∈ T, P₁.roots.count y := add_le_add le_rfl hsum_T
      _ = ∑ a ∈ s ∪ T, P₁.roots.count a := (Finset.sum_union hdisj).symm
      _ ≤ P₁.roots.card := card_multiset_ge_sum_count (s ∪ T)
  exact splits_iff_card_roots.mpr (le_antisymm (card_roots' P₁) hle_deg)

/-- **Rolle linear-combination theorem (`0 < β`)**: if `P : ℝ[X]` splits over `ℝ`, `0 < β`, and
`c : ℝ`, then `C β * P + C c * P.derivative` splits over `ℝ`. -/
theorem Splits.C_mul_add_C_mul_derivative_of_pos {P : ℝ[X]} (hP : P.Splits)
    {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    (C β * P + C c * P.derivative).Splits := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · exact splits_C_mul_add_C_mul_derivative_of_pos_of_neg hP hβ hc
  · simpa using hP.C_mul β
  · have hcomp : ((C β * P + C c * P.derivative).comp (-X)).Splits := by
      have heq : (C β * P + C c * P.derivative).comp (-X) =
          C β * (P.comp (-X)) + C (-c) * (P.comp (-X)).derivative := by
        rw [add_comp, mul_comp_neg_X, mul_comp_neg_X, C_comp, C_comp, derivative_comp,
          derivative_neg, derivative_X, map_neg]; ring
      rw [heq]
      exact splits_C_mul_add_C_mul_derivative_of_pos_of_neg hP.comp_neg_X hβ (neg_lt_zero.mpr hc)
    exact (splits_iff_comp_splits_of_natDegree_eq_one (g := -X) (by simp)).mpr hcomp

/-- **Rolle linear-combination theorem (`0 ≤ β, 0 ≤ c`) for nonpositive roots**: if
`P : ℝ[X]` satisfies `IsNonposRoots`, `0 ≤ β`, and `0 ≤ c`, then `C β * P + C c * P.derivative`
satisfies `IsNonposRoots`. -/
theorem IsNonposRoots.C_mul_add_C_mul_derivative {P : ℝ[X]} (hP : IsNonposRoots P)
    {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 ≤ c) :
    IsNonposRoots (C β * P + C c * P.derivative) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simpa using (isNonposRoots_C c).mul hP.derivative
  refine isNonposRoots_of_splits_of_coeff_same_sign
    (Splits.C_mul_add_C_mul_derivative_of_pos hP.splits hβ_pos c) ?_
  rcases hP.coeff_same_sign with hnonneg | hnonpos
  · left; intro k; rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_derivative]
    exact add_nonneg (mul_nonneg hβ (hnonneg k))
      (mul_nonneg hc (mul_nonneg (hnonneg (k + 1)) (by positivity)))
  · right; intro k; rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_derivative]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hβ (hnonpos k))
      (mul_nonpos_of_nonneg_of_nonpos hc (mul_nonpos_of_nonpos_of_nonneg (hnonpos (k + 1))
        (by positivity)))

/-- **General Rolle linear-combination theorem**: if `P : ℝ[X]` splits over `ℝ`, then
`C α * P + C c * P.derivative` splits over `ℝ` for all `α c : ℝ`. -/
theorem Splits.C_mul_add_C_mul_derivative {P : ℝ[X]} (hP : P.Splits) (α c : ℝ) :
    (C α * P + C c * P.derivative).Splits := by
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · have hneg : (-(C α * P + C c * P.derivative)).Splits := by
      rw [show -(C α * P + C c * P.derivative) = C (-α) * P + C (-c) * P.derivative by
        simp [map_neg, add_comm]]
      exact Splits.C_mul_add_C_mul_derivative_of_pos hP (neg_pos.mpr hα) (-c)
    exact splits_neg_iff.mp hneg
  · simpa using hP.derivative.C_mul c
  · exact Splits.C_mul_add_C_mul_derivative_of_pos hP hα c

/-- **Hermite–Poulain theorem (splitting)**: if `q, P : ℝ[X]` both split over `ℝ` and `c : ℝ`,
then `diffOpPoly q c P` splits over `ℝ`. -/
theorem Splits.diffOpPoly {q P : ℝ[X]} (hq : q.Splits) (hP : P.Splits) (c : ℝ) :
    (diffOpPoly q c P).Splits := by
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset'.mp hq
  rw [hm, diffOpPoly_C_mul_left]; clear hm; refine Splits.C_mul ?_ _
  induction m using Multiset.induction_on with
  | empty => simpa using hP
  | cons β m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, diffOpPoly_mul_left, diffOpPoly_add_left,
      diffOpPoly_X, diffOpPoly_C, add_comm]
    exact Splits.C_mul_add_C_mul_derivative ih β c

/-- **Hermite–Poulain theorem (nonpositive roots)**: if `q, P : ℝ[X]` both satisfy
`IsNonposRoots` and `0 ≤ c`, then `diffOpPoly q c P` satisfies `IsNonposRoots`. -/
theorem IsNonposRoots.diffOpPoly {q P : ℝ[X]} (hq : IsNonposRoots q) (hP : IsNonposRoots P)
    {c : ℝ} (hc : 0 ≤ c) :
    IsNonposRoots (diffOpPoly q c P) := by
  by_cases hq0 : q = 0
  · subst hq0; simpa using isNonposRoots_zero
  set m := q.roots.map Neg.neg
  have hm_nonneg : ∀ β ∈ m, 0 ≤ β := fun β hβ ↦ by
    rcases Multiset.mem_map.mp hβ with ⟨r, hr, rfl⟩; exact neg_nonneg.mpr (hq.root_le_zero hr)
  have hqfac : q = C q.leadingCoeff * (m.map fun β ↦ X + C β).prod := by
    conv_lhs => rw [hq.splits.eq_prod_roots]
    simp only [m, Multiset.map_map, Function.comp_def, map_neg, sub_eq_add_neg]
  rw [hqfac, diffOpPoly_C_mul_left]
  refine (isNonposRoots_C q.leadingCoeff).mul ?_
  have hprod : ∀ s : Multiset ℝ, (∀ β ∈ s, 0 ≤ β) →
      IsNonposRoots (PaperLib.Polynomial.diffOpPoly (s.map fun β ↦ X + C β).prod c P) :=
      fun s hs ↦ by
    induction s using Multiset.induction_on with
    | empty => simpa using hP
    | cons β s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, diffOpPoly_mul_left, diffOpPoly_add_left,
        diffOpPoly_X, diffOpPoly_C, add_comm]
      exact (ih fun γ hγ ↦ hs γ (Multiset.mem_cons_of_mem hγ)).C_mul_add_C_mul_derivative
        (hs β (Multiset.mem_cons_self β s)) hc
  exact hprod m hm_nonneg

/-- **Upper-half-plane step**: if `P : ℂ[X]` is nonzero with all roots in `{r | r.im ≤ 0}`,
`0 < β`, and `0 < z.im`, then `P₁ := C (β : ℂ) * P + C z * P.derivative` is nonzero, has all roots
in `{r | r.im ≤ 0}`, and satisfies `P₁.rootMultiplicity y = P.rootMultiplicity y - 1` for every
`y : ℂ` with `0 ≤ y.im`. -/
theorem upperHalfPlane_C_mul_add_C_mul_derivative {P : ℂ[X]} (hP : P ≠ 0)
    (hIm : ∀ r ∈ P.roots, r.im ≤ 0) {β : ℝ} (hβ : 0 < β) {z : ℂ} (hz : 0 < z.im) :
    let P₁ := C (β : ℂ) * P + C z * P.derivative
    P₁ ≠ 0 ∧ (∀ r ∈ P₁.roots, r.im ≤ 0) ∧
      ∀ y : ℂ, 0 ≤ y.im → P₁.rootMultiplicity y = P.rootMultiplicity y - 1 := by
  set P₁ := C (β : ℂ) * P + C z * P.derivative
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hP₁ : P₁ ≠ 0 :=
    (linearComb_derivative_ne_zero_and_deg hP (Complex.ofReal_ne_zero.mpr hβ.ne') (c := z)).1
  have hmult : ∀ y : ℂ, 0 ≤ y.im → P₁.rootMultiplicity y = P.rootMultiplicity y - 1 := by
    intro y hyim
    by_cases hPy : P.eval y = 0
    · exact rootMultiplicity_linearComb_derivative hP hz0 hP₁ hPy
    · have hP1y : P₁.eval y ≠ 0 := fun h0 ↦ by
        have hev : (β : ℂ) * P.eval y + z * P.derivative.eval y = 0 := by simpa [P₁] using h0
        have hlog : P.derivative.eval y / P.eval y = -(β : ℂ) / z := by
          field_simp; linear_combination hev
        have hrhs_pos : 0 < (-(β : ℂ) / z).im := by
          rw [div_eq_mul_inv, neg_mul, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im, neg_div, mul_neg, neg_neg]
          exact mul_pos hβ (div_pos hz (Complex.normSq_pos.mpr hz0))
        have hlhs_le : (P.derivative.eval y / P.eval y).im ≤ 0 := by
          rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hPy]
          have hsum_im : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im ≤ 0) →
              (s.map fun r ↦ 1 / (y - r)).sum.im ≤ 0 := fun s hs ↦ by
            induction s using Multiset.induction_on with
            | empty => simp
            | cons r s ih =>
              rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
              have h1 : (1 / (y - r)).im ≤ 0 := by
                rw [one_div, Complex.inv_im, Complex.sub_im]
                exact div_nonpos_of_nonpos_of_nonneg
                  (by linarith [hs r (Multiset.mem_cons_self r s)]) (Complex.normSq_nonneg _)
              exact add_nonpos h1 (ih fun t ht ↦ hs t (Multiset.mem_cons_of_mem ht))
          exact hsum_im P.roots hIm
        linarith [congrArg Complex.im hlog]
      rw [rootMultiplicity_eq_zero hPy, rootMultiplicity_eq_zero hP1y]
  refine ⟨hP₁, fun r hr ↦ ?_, hmult⟩
  by_contra hgt; push Not at hgt
  have h1 : 1 ≤ P₁.rootMultiplicity r := (rootMultiplicity_pos hP₁).mpr ((mem_roots hP₁).mp hr)
  rw [hmult r hgt.le] at h1
  have hrP : r ∈ P.roots := (mem_roots hP).mpr ((rootMultiplicity_pos hP).mp (by omega))
  linarith [hIm r hrP]

end RolleLinearComb

/-! ### 5. Finite polynomial multiplier theorem -/

section FiniteMultiplier

private lemma diffOpPoly_prod_upperHalfPlane (M : Multiset ℝ) (hM : ∀ β ∈ M, 0 < β)
    {z : ℂ} (hz : 0 < z.im) :
    ∀ H : ℂ[X], H ≠ 0 → (∀ r ∈ H.roots, r.im ≤ 0) →
      let Q := diffOpPoly (M.map fun β : ℝ ↦ (X + C (β : ℂ) : ℂ[X])).prod z H
      Q ≠ 0 ∧ (∀ r ∈ Q.roots, r.im ≤ 0) ∧ Q.rootMultiplicity 0 = H.rootMultiplicity 0 - M.card := by
  induction M using Multiset.induction_on with
  | empty =>
    intro H hH hIm; rw [Multiset.map_zero, Multiset.prod_zero, diffOpPoly_one_left]
    exact ⟨hH, hIm, by simp⟩
  | cons β M ih =>
    intro H hH hIm
    have hprod : ((β ::ₘ M).map fun γ : ℝ ↦ (X + C (γ : ℂ) : ℂ[X])).prod =
        (M.map fun γ : ℝ ↦ (X + C (γ : ℂ) : ℂ[X])).prod * (X + C (β : ℂ)) := by
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    rw [hprod, diffOpPoly_mul_left, diffOpPoly_add_left, diffOpPoly_X, diffOpPoly_C, add_comm]
    obtain ⟨hH₁, hIm₁, hmult₁⟩ := upperHalfPlane_C_mul_add_C_mul_derivative hH hIm
      (hM β (Multiset.mem_cons_self β M)) hz
    obtain ⟨hQ, hImQ, hmQ⟩ := ih (fun γ hγ ↦ hM γ (Multiset.mem_cons_of_mem hγ))
      (C (β : ℂ) * H + C z * H.derivative) hH₁ hIm₁
    exact ⟨hQ, hImQ, by rw [hmQ, hmult₁ 0 (by simp), Nat.sub_sub, Multiset.card_cons, Nat.add_comm]⟩

/-- **Finite polynomial multiplier theorem (real-rootedness)**: if `Φ : ℝ[X]` has nonpositive real
roots (`IsNonposRoots`) and `q : ℝ[X]` splits over `ℝ`, then `factorialMultiplierTransform Φ q`
splits over `ℝ`. -/
theorem IsNonposRoots.splits_factorialMultiplierTransform {Φ q : ℝ[X]}
    (hΦ : IsNonposRoots Φ) (hq : q.Splits) :
    (factorialMultiplierTransform Φ q).Splits := by
  classical
  set T := factorialMultiplierTransform Φ q
  by_cases hΦ0 : Φ = 0
  · subst hΦ0; simp [T]
  by_cases hT0 : T = 0
  · rw [hT0]; exact Splits.zero
  obtain ⟨k, hk⟩ : ∃ k, T.coeff k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hT0 (by ext k; rw [hall k, coeff_zero])
  rw [coeff_factorialMultiplierTransform] at hk
  have hΦk : Φ.coeff k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hk)
  have hqk : q.coeff k ≠ 0 := right_ne_zero_of_mul hk
  set s := Φ.rootMultiplicity 0
  set M := (Φ.roots.filter (0 ≠ ·)).map Neg.neg
  have hMpos : ∀ β ∈ M, 0 < β := fun β hβ ↦ by
    rcases Multiset.mem_map.mp hβ with ⟨r, hr, rfl⟩
    rcases Multiset.mem_filter.mp hr with ⟨hrm, hr0⟩
    linarith [lt_of_le_of_ne (hΦ.root_le_zero hrm) hr0.symm]
  have hsplit : Φ.roots = Φ.roots.filter (0 = ·) + Φ.roots.filter (0 ≠ ·) :=
    (Multiset.filter_add_not (0 = ·) Φ.roots).symm
  have hfilt0 : Φ.roots.filter (0 = ·) = Multiset.replicate s 0 := by
    rw [Multiset.filter_eq, count_roots]
  have hΦdeg : Φ.natDegree = s + M.card := by
    rw [hΦ.splits.natDegree_eq_card_roots, hsplit, Multiset.card_add, hfilt0,
      Multiset.card_replicate, Multiset.card_map]
  have hΦfac : Φ = C Φ.leadingCoeff * ((M.map fun β ↦ X + C β).prod * X ^ s) := by
    conv_lhs => rw [hΦ.splits.eq_prod_roots, hsplit, Multiset.map_add, Multiset.prod_add, hfilt0]
    simp only [Multiset.map_replicate, Multiset.prod_replicate, map_zero, M, Multiset.map_map,
      Function.comp_def, map_neg, sub_eq_add_neg]; ring
  have hs_le_k : s ≤ k := by
    by_contra hlt; push Not at hlt
    exact hΦk ((X_pow_dvd_iff.mp (by simpa [s] using pow_rootMultiplicity_dvd Φ 0)) k hlt)
  have hk_le_Φ : k ≤ Φ.natDegree := le_natDegree_of_ne_zero hΦk
  set H₀_real := Polynomial.derivative^[s] q
  have hH₀_real_splits : H₀_real.Splits := hq.iterate_derivative s
  have hH₀_real_coeff : H₀_real.coeff (k - s) ≠ 0 := by
    dsimp only [H₀_real]; rw [coeff_iterate_derivative, Nat.sub_add_cancel hs_le_k, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hs_le_k).ne') hqk
  have hH₀_real_ne : H₀_real ≠ 0 := fun h0 ↦ hH₀_real_coeff (by simp [h0])
  have hH₀_real_m0 : H₀_real.rootMultiplicity 0 ≤ M.card := by
    by_contra hgt; push Not at hgt
    have hdvd : X ^ (H₀_real.rootMultiplicity 0) ∣ H₀_real := by
      simpa using pow_rootMultiplicity_dvd H₀_real 0
    exact hH₀_real_coeff ((X_pow_dvd_iff.mp hdvd) (k - s) (by omega))
  refine (splits_iff_aeval_im_eq_zero hT0).mpr fun z hz ↦ ?_
  by_contra hzim
  have hne_zero_of_im_pos : ∀ w : ℂ, 0 < w.im → aeval w T ≠ 0 := fun w hw haw ↦ by
    set H₀ := H₀_real.map (algebraMap ℝ ℂ)
    have hH₀_ne : H₀ ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hH₀_real_ne
    have hH₀_Im : ∀ r ∈ H₀.roots, r.im ≤ 0 := fun r hr ↦ by
      dsimp only [H₀] at hr; rw [hH₀_real_splits.roots_map (algebraMap ℝ ℂ), Multiset.mem_map] at hr
      obtain ⟨a, _, rfl⟩ := hr; simp
    have hH₀_m0 : H₀.rootMultiplicity 0 ≤ M.card := by
      change (H₀_real.map (algebraMap ℝ ℂ)).rootMultiplicity (algebraMap ℝ ℂ 0) ≤ M.card
      rw [← eq_rootMultiplicity_map Complex.ofReal_injective]; exact hH₀_real_m0
    set P_M : ℂ[X] := (M.map fun β : ℝ ↦ (X + C (β : ℂ) : ℂ[X])).prod
    obtain ⟨hQ_ne, _, hQ_m0⟩ := diffOpPoly_prod_upperHalfPlane M hMpos hw H₀ hH₀_ne hH₀_Im
    have hQ_eval0 : (PaperLib.Polynomial.diffOpPoly P_M w H₀).eval 0 ≠ 0 := fun h0 ↦ by
      have hpos := (rootMultiplicity_pos hQ_ne).mpr h0; omega
    rw [← aeval_diffOpPoly_zero] at haw
    have hΦ_map : Φ.map (algebraMap ℝ ℂ) = C (Φ.leadingCoeff : ℂ) * (P_M * X ^ s) := by
      conv_lhs => rw [hΦfac]
      simp [P_M, Polynomial.map_mul, Polynomial.map_multiset_prod, Multiset.map_map]
    rw [hΦ_map, diffOpPoly_C_mul_left, diffOpPoly_mul_left, diffOpPoly_X_pow,
      iterate_derivative_map, diffOpPoly_C_mul_right, eval_mul, eval_C, eval_mul, eval_C] at haw
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hΦ0))
      (mul_ne_zero (pow_ne_zero s fun h0 ↦ by simp [h0] at hw) hQ_eval0) haw
  rcases lt_or_gt_of_ne hzim with hlt | hgt
  · have hstar_im : 0 < ((starRingEnd ℂ) z).im := by simp [hlt]
    have hstar_eval : aeval ((starRingEnd ℂ) z) T = 0 := by rw [aeval_conj, hz, map_zero]
    exact hne_zero_of_im_pos _ hstar_im hstar_eval
  · exact hne_zero_of_im_pos z hgt hz

/-- **Finite polynomial multiplier theorem (nonpositive roots)**: if `Φ, q : ℝ[X]` both satisfy
`IsNonposRoots`, then `factorialMultiplierTransform Φ q` satisfies `IsNonposRoots`. -/
theorem IsNonposRoots.factorialMultiplierTransform {Φ q : ℝ[X]}
    (hΦ : IsNonposRoots Φ) (hq : IsNonposRoots q) :
    IsNonposRoots (factorialMultiplierTransform Φ q) := by
  refine isNonposRoots_of_splits_of_coeff_same_sign
    (hΦ.splits_factorialMultiplierTransform hq.splits) ?_
  rcases hΦ.coeff_same_sign with hΦ_pos | hΦ_neg <;>
    rcases hq.coeff_same_sign with hq_pos | hq_neg
  · left; intro k; rw [coeff_factorialMultiplierTransform]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΦ_pos k)) (hq_pos k)
  · right; intro k; rw [coeff_factorialMultiplierTransform]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (hΦ_pos k)) (hq_neg k)
  · right; intro k; rw [coeff_factorialMultiplierTransform]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hΦ_neg k)) (hq_pos k)
  · left; intro k; rw [coeff_factorialMultiplierTransform]
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hΦ_neg k)) (hq_neg k)

/-- Explicit formula for the mixed-sign counterexample:
`factorialMultiplierTransform (X ^ 2 - 1) (X ^ 2 - 1) = 2 * X ^ 2 + 1`. -/
theorem factorialMultiplierTransform_X_sq_sub_one_eq {R : Type*} [Ring R] :
    factorialMultiplierTransform (X ^ 2 - 1 : R[X]) (X ^ 2 - 1) = 2 * X ^ 2 + 1 := by
  ext k; rcases k with _ | _ | _ | k <;> simp [coeff_one, coeff_X_pow, Nat.factorial_succ]

/-- Sharpness for mixed-sign roots: `X ^ 2 - 1` splits over `ℝ`, yet
`factorialMultiplierTransform (X ^ 2 - 1) (X ^ 2 - 1)` does not split over `ℝ`. -/
theorem not_splits_factorialMultiplierTransform_X_sq_sub_one :
    ¬ (factorialMultiplierTransform (X ^ 2 - 1 : ℝ[X]) (X ^ 2 - 1)).Splits := by
  rw [factorialMultiplierTransform_X_sq_sub_one_eq]
  intro hsp
  have hdeg : (2 * X ^ 2 + 1 : ℝ[X]).degree ≠ 0 := by
    have hnd : (2 * X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
    intro h0; have := natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; omega
  obtain ⟨x, hx⟩ := hsp.exists_eval_eq_zero hdeg
  simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one] at hx
  nlinarith [sq_nonneg x]

end FiniteMultiplier

end PaperLib.Polynomial
