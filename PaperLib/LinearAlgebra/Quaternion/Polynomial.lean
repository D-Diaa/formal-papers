module

public import PaperLib.Algebra.Polynomial.RightDivision
public import Mathlib.Analysis.Quaternion

/-!
# Noncommutative Polynomial Evaluation, Reversal, and Quaternionic Symmetrization

This module develops the theory of univariate polynomials over noncommutative rings, division
rings, and the Hamilton quaternions `ℍ[ℝ]`:

1. **Right-coefficient polynomial evaluation (`Polynomial.rightCoeffEval`)**: over any semiring `R`,
   `p.rightCoeffEval a = p.sum fun e c ↦ a ^ e * c` evaluates `∑ i, X ^ i * C (p.coeff i)` at
   `a : R` on the left of the coefficients (dual to `Polynomial.eval`, which places powers on
   the right). Transport along `Polynomial.opRingEquiv` (`rightCoeffEval_opRingEquiv`) transfers
   the entire `@[simp, grind =]` API and yields the left linear factor theorem
   `Polynomial.exists_X_sub_C_mul_iff_rightCoeffEval_eq_zero`.
2. **Noncommutative Cauchy product zero laws (Gentili–Struppa product rules)**: over a semiring `R`
   and division ring `D`, evaluation of products `p * q` under both `Polynomial.eval` and
   `Polynomial.rightCoeffEval` via conjugate-point substitution, characterizing product zeros
   (`Polynomial.eval_mul_eq_zero_iff`, `Polynomial.rightCoeffEval_mul_eq_zero_iff`).
3. **Monic reversal polynomials over division rings**: `Polynomial.leftMonicReversal` and
   `Polynomial.rightMonicReversal` built on `Polynomial.reverse`, with degree, monicity, and
   reciprocal-root equivalences (`Polynomial.eval_leftMonicReversal_inv_iff`,
   `Polynomial.rightCoeffEval_rightMonicReversal_inv_iff`) guarded by `p.coeff 0 ≠ 0`.
4. **Quaternion conjugate polynomial and real symmetrization**: `Polynomial.quatConj` (reversing
   multiplication order) and `Polynomial.quatNormPoly : ℍ[ℝ][X] → ℝ[X]` satisfying
   `(quatNormPoly p).map (algebraMap ℝ ℍ[ℝ]) = p * p.quatConj = p.quatConj * p`, real-evaluation
   nonnegativity `Polynomial.eval_quatNormPoly_coe_real`, monicity, degree doubling, and the
   real quadratic divisibility and complex-root theorems for both `Polynomial.eval` and
   `Polynomial.rightCoeffEval`.
5. **Non-vacuity and noncommutativity witnesses on `ℍ[ℝ]`**: infinitely many roots of `X ^ 2 + 1`
   and explicit non-real product root conjugacy witnesses for `rightCoeffEval` and `eval`.

## Main declarations

* `Polynomial.rightCoeffEval`, `Polynomial.rightCoeffEval_def`, `Polynomial.rightCoeffEval_eq_sum`,
  `Polynomial.rightCoeffEval_eq_sum_range`, `Polynomial.rightCoeffEval_opRingEquiv`,
  `Polynomial.rightCoeffEval_X_sub_C_mul`,
  `Polynomial.exists_X_sub_C_mul_iff_rightCoeffEval_eq_zero`.
* `Polynomial.eval_mul_eq_zero_of_eval_eq_zero`, `Polynomial.eval_mul_eq_of_ne_zero`,
  `Polynomial.eval_mul_eq_zero_iff`, `Polynomial.eval_mul_eq_zero_iff_imp`.
* `Polynomial.rightCoeffEval_mul_eq_zero_of_eq_zero`,
  `Polynomial.rightCoeffEval_mul_eq_of_ne_zero`,
  `Polynomial.rightCoeffEval_mul_eq_zero_iff`,
  `Polynomial.rightCoeffEval_mul_eq_zero_iff_imp`.
* `Polynomial.leftMonicReversal`, `Polynomial.rightMonicReversal`,
  `Polynomial.monic_leftMonicReversal`, `Polynomial.monic_rightMonicReversal`,
  `Polynomial.natDegree_leftMonicReversal`, `Polynomial.natDegree_rightMonicReversal`,
  `Polynomial.ne_zero_of_eval_eq_zero`, `Polynomial.ne_zero_of_rightCoeffEval_eq_zero`,
  `Polynomial.eval_reverse_inv_mul_pow`, `Polynomial.eval_leftMonicReversal_inv_iff`,
  `Polynomial.pow_mul_rightCoeffEval_reverse_inv`,
  `Polynomial.rightCoeffEval_rightMonicReversal_inv_iff`.
* `Polynomial.quatConj`, `Polynomial.quatNormPoly`, `Polynomial.quatNormPoly_mul_quatConj_comm`,
  `Polynomial.map_coe_quatNormPoly`, `Polynomial.eval_quatNormPoly_coe_real`,
  `Polynomial.monic_quatNormPoly`, `Polynomial.natDegree_quatNormPoly`,
  `Polynomial.quadratic_dvd_quatNormPoly_of_eval_eq_zero`,
  `Polynomial.quadratic_dvd_quatNormPoly_of_rightCoeffEval_eq_zero`,
  `Polynomial.isRoot_quatNormPoly_of_eval_eq_zero`,
  `Polynomial.isRoot_quatNormPoly_star_of_eval_eq_zero`,
  `Polynomial.isRoot_quatNormPoly_of_rightCoeffEval_eq_zero`,
  `Polynomial.isRoot_quatNormPoly_star_of_rightCoeffEval_eq_zero`.
* `Polynomial.eval_X_sq_add_one_i`, `Polynomial.eval_X_sq_add_one_j`,
  `Polynomial.rightCoeffEval_X_sq_add_one_i`, `Polynomial.rightCoeffEval_X_sq_add_one_j`,
  `Polynomial.infinite_isRoot_X_sq_add_one`,
  `Polynomial.infinite_rightCoeffEval_X_sq_add_one`,
  `Polynomial.rightCoeffEval_noncomm_product_witness`,
  `Polynomial.eval_noncomm_product_witness`.
-/

public section

namespace Polynomial

open MulOpposite
open scoped Quaternion

/-! ### 1. Right-coefficient polynomial evaluation -/

section RightCoeffEvalSemiring

variable {R : Type*} [Semiring R]

/-- Over a possibly noncommutative semiring `R`, right-coefficient evaluation of `p : R[X]` at
`a : R` substitutes powers of `a` on the left of coefficients, sending `∑ i, c_i X^i` to
`∑ i, a ^ i * c_i`. -/
@[expose] noncomputable def rightCoeffEval (p : R[X]) (a : R) : R :=
  p.sum fun e c ↦ a ^ e * c

/-- Unapplied unfolding equation for `Polynomial.rightCoeffEval`. -/
theorem rightCoeffEval_def :
    (rightCoeffEval : R[X] → R → R) = fun p a ↦ p.sum fun e c ↦ a ^ e * c := rfl

/-- Explicit `Finsupp` sum expansion of `Polynomial.rightCoeffEval`. -/
theorem rightCoeffEval_eq_sum (p : R[X]) (a : R) :
    p.rightCoeffEval a = p.sum fun e c ↦ a ^ e * c := rfl

private lemma op_finset_sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    op (∑ i ∈ s, f i) = ∑ i ∈ s, op (f i) :=
  map_sum (opAddEquiv : R ≃+ Rᵐᵒᵖ) f s

/-- Transport of `Polynomial.rightCoeffEval` across `Polynomial.opRingEquiv`: evaluating
`opRingEquiv R (op p)` at `op a` in `Rᵐᵒᵖ` yields `op (p.rightCoeffEval a)`. -/
theorem rightCoeffEval_opRingEquiv (p : R[X]) (a : R) :
    (opRingEquiv R (op p)).eval (op a) = op (p.rightCoeffEval a) := by
  rw [rightCoeffEval_eq_sum, eval_eq_sum, sum_def, sum_def, support_opRingEquiv, unop_op,
    op_finset_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [coeff_opRingEquiv, unop_op, ← op_pow, ← op_mul]

/-- Extended `Finset.range` sum expansion of `Polynomial.rightCoeffEval` for `n > p.natDegree`. -/
theorem rightCoeffEval_eq_sum_range' {p : R[X]} {n : ℕ} (hn : p.natDegree < n) (a : R) :
    p.rightCoeffEval a = ∑ i ∈ Finset.range n, a ^ i * p.coeff i := by
  apply op_injective
  rw [← rightCoeffEval_opRingEquiv, eval_eq_sum_range' (by simpa using hn), op_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_opRingEquiv, unop_op, ← op_pow, ← op_mul]

/-- Explicit `Finset.range` sum expansion of `Polynomial.rightCoeffEval`. -/
theorem rightCoeffEval_eq_sum_range (p : R[X]) (a : R) :
    p.rightCoeffEval a = ∑ i ∈ Finset.range (p.natDegree + 1), a ^ i * p.coeff i :=
  rightCoeffEval_eq_sum_range' (Nat.lt_succ_self _) a

/-- Right-coefficient evaluation of `0 : R[X]` at `a` equals `0`. -/
@[simp, grind =] theorem rightCoeffEval_zero (a : R) : (0 : R[X]).rightCoeffEval a = 0 :=
  op_injective (by simp [← rightCoeffEval_opRingEquiv])

/-- Right-coefficient evaluation of `1 : R[X]` at `a` equals `1`. -/
@[simp, grind =] theorem rightCoeffEval_one (a : R) : (1 : R[X]).rightCoeffEval a = 1 :=
  op_injective (by simp [← rightCoeffEval_opRingEquiv])

/-- Right-coefficient evaluation of a constant polynomial `C c` at `a` equals `c`. -/
@[simp, grind =] theorem rightCoeffEval_C (c a : R) : (C c).rightCoeffEval a = c :=
  op_injective (by simp [← rightCoeffEval_opRingEquiv])

/-- Right-coefficient evaluation of `X` at `a` equals `a`. -/
@[simp, grind =] theorem rightCoeffEval_X (a : R) : (X : R[X]).rightCoeffEval a = a :=
  op_injective (by simp [← rightCoeffEval_opRingEquiv])

/-- Right-coefficient evaluation of `X ^ n` at `a` equals `a ^ n`. -/
@[simp, grind =] theorem rightCoeffEval_X_pow (n : ℕ) (a : R) :
    (X ^ n : R[X]).rightCoeffEval a = a ^ n :=
  op_injective <| by
    rw [← rightCoeffEval_opRingEquiv, op_pow, map_pow, opRingEquiv_op_X, eval_X_pow, op_pow]

/-- Right-coefficient evaluation of `monomial n c` at `a` equals `a ^ n * c`. -/
@[simp, grind =] theorem rightCoeffEval_monomial (n : ℕ) (c a : R) :
    (monomial n c).rightCoeffEval a = a ^ n * c :=
  op_injective (by simp [← rightCoeffEval_opRingEquiv])

/-- Right-coefficient evaluation commutes with right multiplication by `C c`. -/
@[simp, grind =] theorem rightCoeffEval_mul_C (p : R[X]) (c a : R) :
    (p * C c).rightCoeffEval a = p.rightCoeffEval a * c :=
  op_injective <| by
    rw [← rightCoeffEval_opRingEquiv, op_mul, map_mul, opRingEquiv_op_C, eval_C_mul,
      rightCoeffEval_opRingEquiv, op_mul]

/-- Right-coefficient evaluation of `X * p` at `a` equals `a * p.rightCoeffEval a`. -/
@[simp, grind =] theorem rightCoeffEval_X_mul (p : R[X]) (a : R) :
    (X * p).rightCoeffEval a = a * p.rightCoeffEval a :=
  op_injective <| by
    rw [← rightCoeffEval_opRingEquiv, op_mul, map_mul, opRingEquiv_op_X, eval_mul_X,
      rightCoeffEval_opRingEquiv, op_mul]

/-- Right-coefficient evaluation of `X ^ n * p` at `a` equals `a ^ n * p.rightCoeffEval a`. -/
@[simp, grind =] theorem rightCoeffEval_X_pow_mul (n : ℕ) (p : R[X]) (a : R) :
    (X ^ n * p).rightCoeffEval a = a ^ n * p.rightCoeffEval a :=
  op_injective <| by
    rw [← rightCoeffEval_opRingEquiv, op_mul, map_mul, op_pow, map_pow, opRingEquiv_op_X,
      eval_mul_X_pow, rightCoeffEval_opRingEquiv, op_mul, op_pow]

/-- Right-coefficient evaluation is additive in the polynomial argument. -/
@[simp, grind =] theorem rightCoeffEval_add (p q : R[X]) (a : R) :
    (p + q).rightCoeffEval a = p.rightCoeffEval a + q.rightCoeffEval a :=
  op_injective <| by
    rw [← rightCoeffEval_opRingEquiv, op_add, map_add, eval_add,
      rightCoeffEval_opRingEquiv, rightCoeffEval_opRingEquiv, op_add]

/-- Over any semiring `R`, `p.eval 0 = p.coeff 0`. -/
theorem eval_zero_eq_coeff_zero (p : R[X]) : p.eval 0 = p.coeff 0 := by
  rw [eval_eq_sum_range, Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [zero_pow hi]) (by simp)]
  simp

/-- Over any semiring `R`, `p.rightCoeffEval 0 = p.coeff 0`. -/
theorem rightCoeffEval_zero_eq_coeff_zero (p : R[X]) : p.rightCoeffEval 0 = p.coeff 0 := by
  apply op_injective
  have hz : (0 : Rᵐᵒᵖ) = op 0 := rfl
  rw [← rightCoeffEval_opRingEquiv, ← hz, eval_zero_eq_coeff_zero, coeff_opRingEquiv, unop_op]

end RightCoeffEvalSemiring

section RightCoeffEvalRing

variable {R : Type*} [Ring R]

/-- Right-coefficient evaluation commutes with negation in the polynomial argument. -/
@[simp, grind =] theorem rightCoeffEval_neg (p : R[X]) (a : R) :
    (-p).rightCoeffEval a = -p.rightCoeffEval a :=
  op_injective <| by
    rw [← rightCoeffEval_opRingEquiv, op_neg, map_neg, eval_neg, rightCoeffEval_opRingEquiv,
      op_neg]

/-- Right-coefficient evaluation commutes with subtraction in the polynomial argument. -/
@[simp, grind =] theorem rightCoeffEval_sub (p q : R[X]) (a : R) :
    (p - q).rightCoeffEval a = p.rightCoeffEval a - q.rightCoeffEval a :=
  op_injective <| by
    rw [← rightCoeffEval_opRingEquiv, op_sub, map_sub, eval_sub,
      rightCoeffEval_opRingEquiv, rightCoeffEval_opRingEquiv, op_sub]

/-- Over any ring `R`, right-coefficient evaluation of `(X - C a) * p` at `a` vanishes. -/
@[simp, grind =] theorem rightCoeffEval_X_sub_C_mul (p : R[X]) (a : R) :
    ((X - C a) * p).rightCoeffEval a = 0 :=
  op_injective <| by
    rw [← rightCoeffEval_opRingEquiv, op_mul, map_mul, op_sub, map_sub, opRingEquiv_op_X,
      opRingEquiv_op_C, eval_mul_X_sub_C, op_zero]

/-- **Noncommutative Left Factor Theorem**: over any ring `R`, `X - C a` is a left factor of
`p : R[X]` if and only if `p.rightCoeffEval a = 0`. -/
theorem exists_X_sub_C_mul_iff_rightCoeffEval_eq_zero (p : R[X]) (a : R) :
    (∃ q : R[X], p = (X - C a) * q) ↔ p.rightCoeffEval a = 0 := by
  refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ rightCoeffEval_X_sub_C_mul q a, fun ha ↦ ?_⟩
  have hEval : (opRingEquiv R (op p)).eval (op a) = 0 := by
    rw [rightCoeffEval_opRingEquiv, ha, op_zero]
  obtain ⟨Q, hQ⟩ := (PaperLib.Polynomial.exists_mul_X_sub_C_iff_eval_eq_zero
    (opRingEquiv R (op p)) (op a)).mpr hEval
  refine ⟨unop ((opRingEquiv R).symm Q), op_injective ((opRingEquiv R).injective ?_)⟩
  rw [op_mul, map_mul, op_unop, RingEquiv.apply_symm_apply, op_sub, map_sub, opRingEquiv_op_X,
    opRingEquiv_op_C, hQ]

end RightCoeffEvalRing

section RightCoeffEvalAlgebra

/-- Right-coefficient evaluation of a mapped scalar polynomial `M.map (algebraMap S R)` at
`algebraMap S R s` equals `algebraMap S R (M.eval s)`. -/
@[simp, grind =] theorem rightCoeffEval_map_algebraMap {S R : Type*} [CommSemiring S] [Semiring R]
    [Algebra S R] (M : S[X]) (s : S) :
    (M.map (algebraMap S R)).rightCoeffEval (algebraMap S R s) = algebraMap S R (M.eval s) := by
  rw [rightCoeffEval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le), eval_eq_sum_range,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_map, ← map_pow, ← map_mul, mul_comm]

/-- Over an `S`-algebra `R` with commutative `S`, `rightCoeffEval` and `eval` agree on every
central polynomial `M.map (algebraMap S R)` at any `a : R`. -/
theorem rightCoeffEval_map_algebraMap_eq_eval {S R : Type*} [CommSemiring S] [Semiring R]
    [Algebra S R] (M : S[X]) (a : R) :
    (M.map (algebraMap S R)).rightCoeffEval a = (M.map (algebraMap S R)).eval a := by
  rw [rightCoeffEval_eq_sum_range, eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [coeff_map, Algebra.commutes]

/-- Over an `S`-algebra `R` with commutative `S`, left-multiplying by a central polynomial
`M.map (algebraMap S R)` factors out under `Polynomial.rightCoeffEval` at any `a : R`. -/
theorem rightCoeffEval_map_algebraMap_mul {S R : Type*} [CommSemiring S] [Semiring R]
    [Algebra S R] (M : S[X]) (p : R[X]) (a : R) :
    (M.map (algebraMap S R) * p).rightCoeffEval a =
      (M.map (algebraMap S R)).rightCoeffEval a * p.rightCoeffEval a := by
  apply op_injective
  rw [← rightCoeffEval_opRingEquiv, op_mul, map_mul, eval, eval₂_mul_noncomm, ← eval, ← eval,
    rightCoeffEval_opRingEquiv, rightCoeffEval_opRingEquiv, op_mul]
  intro k
  rw [coeff_opRingEquiv, unop_op, coeff_map]
  exact congrArg op (Algebra.commutes (M.coeff k) a).symm

/-- Over any commutative semiring `R`, `Polynomial.rightCoeffEval` agrees with `Polynomial.eval`.
-/
@[simp, grind =] theorem rightCoeffEval_eq_eval_of_comm {R : Type*} [CommSemiring R] (p : R[X])
    (a : R) : p.rightCoeffEval a = p.eval a := by
  rw [rightCoeffEval_eq_sum_range, eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end RightCoeffEvalAlgebra

/-! ### 2. Noncommutative Cauchy product zero laws (Gentili–Struppa product rules) -/

section ProductRules

/-- Over any semiring `R`, if `q.eval z = 0` then `(p * q).eval z = 0`. -/
theorem eval_mul_eq_zero_of_eval_eq_zero {R : Type*} [Semiring R] (p : R[X]) {q : R[X]} {z : R}
    (hq : q.eval z = 0) : (p * q).eval z = 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp only [add_mul, eval_add, ih₁, ih₂, add_zero]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, (commute_X_pow q n).eq, ← mul_assoc, mul_assoc (C c),
      eval_C_mul, eval_mul_X_pow, hq, zero_mul, mul_zero]

/-- Over a division ring `D`, if `q.eval z ≠ 0`, then evaluating `p * q` at `z` conjugates the
evaluation point of `p` by `q.eval z`:
`(p * q).eval z = p.eval (q.eval z * z * (q.eval z)⁻¹) * q.eval z`. -/
theorem eval_mul_eq_of_ne_zero {D : Type*} [DivisionRing D] (p : D[X]) {q : D[X]} {z : D}
    (hq : q.eval z ≠ 0) :
    (p * q).eval z = p.eval (q.eval z * z * (q.eval z)⁻¹) * q.eval z := by
  set w : D := q.eval z
  have hw_pow : ∀ n : ℕ, (w * z * w⁻¹) ^ n * w = w * z ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_assoc (w * z), ← mul_assoc w⁻¹ w, inv_mul_cancel₀ hq,
        one_mul, mul_assoc, ← pow_succ']
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp only [add_mul, eval_add, ih₁, ih₂]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, (commute_X_pow q n).eq, ← mul_assoc, mul_assoc (C c),
      eval_C_mul, eval_mul_X_pow, eval_C_mul, eval_X_pow, mul_assoc c _ w, hw_pow n]

/-- **Left-coefficient noncommutative product zero law**: over a division ring `D`,
`(p * q).eval z = 0` if and only if either `q.eval z = 0` or
`p.eval (q.eval z * z * (q.eval z)⁻¹) = 0`. -/
theorem eval_mul_eq_zero_iff {D : Type*} [DivisionRing D] (p q : D[X]) (z : D) :
    (p * q).eval z = 0 ↔ q.eval z = 0 ∨ p.eval (q.eval z * z * (q.eval z)⁻¹) = 0 := by
  by_cases hq : q.eval z = 0
  · simp [eval_mul_eq_zero_of_eval_eq_zero p hq, hq]
  · rw [eval_mul_eq_of_ne_zero p hq, mul_eq_zero]; simp [hq]

/-- Implication form of `Polynomial.eval_mul_eq_zero_iff`, guarding the conjugation point
`q.eval z * z * (q.eval z)⁻¹` by `q.eval z ≠ 0`. -/
theorem eval_mul_eq_zero_iff_imp {D : Type*} [DivisionRing D] (p q : D[X]) (z : D) :
    (p * q).eval z = 0 ↔ (q.eval z ≠ 0 → p.eval (q.eval z * z * (q.eval z)⁻¹) = 0) := by
  rw [eval_mul_eq_zero_iff, or_iff_not_imp_left]

/-- Over any semiring `R`, if `p.rightCoeffEval z = 0` then `(p * q).rightCoeffEval z = 0`. -/
theorem rightCoeffEval_mul_eq_zero_of_eq_zero {R : Type*} [Semiring R] {p : R[X]} (q : R[X])
    {z : R} (hp : p.rightCoeffEval z = 0) : (p * q).rightCoeffEval z = 0 :=
  op_injective (by
    rw [← rightCoeffEval_opRingEquiv, op_mul, map_mul, eval_mul_eq_zero_of_eval_eq_zero _
      (by rw [rightCoeffEval_opRingEquiv, hp, op_zero]), op_zero])

/-- **Gentili–Struppa right-coefficient product formula**: over a division ring `D`, if
`p.rightCoeffEval z ≠ 0`, then `(p * q).rightCoeffEval z` equals
`p.rightCoeffEval z * q.rightCoeffEval ((p.rightCoeffEval z)⁻¹ * z * p.rightCoeffEval z)`. -/
theorem rightCoeffEval_mul_eq_of_ne_zero {D : Type*} [DivisionRing D] {p : D[X]} (q : D[X])
    {z : D} (hp : p.rightCoeffEval z ≠ 0) :
    (p * q).rightCoeffEval z =
      p.rightCoeffEval z * q.rightCoeffEval ((p.rightCoeffEval z)⁻¹ * z * p.rightCoeffEval z) := by
  have hpOp : (opRingEquiv D (op p)).eval (op z) ≠ 0 := by
    rw [rightCoeffEval_opRingEquiv]; exact fun h ↦ hp (op_injective (h.trans op_zero.symm))
  have hpt : op (p.rightCoeffEval z) * op z * (op (p.rightCoeffEval z))⁻¹ =
      op ((p.rightCoeffEval z)⁻¹ * z * p.rightCoeffEval z) := by
    simp only [op_mul, op_inv, mul_assoc]
  exact op_injective (by
    rw [← rightCoeffEval_opRingEquiv, op_mul, map_mul, eval_mul_eq_of_ne_zero _ hpOp,
      rightCoeffEval_opRingEquiv, hpt, rightCoeffEval_opRingEquiv, op_mul])

/-- **Gentili–Struppa product zero law**: over a division ring `D`, `(p * q).rightCoeffEval z = 0`
if and only if either `p.rightCoeffEval z = 0` or
`q.rightCoeffEval ((p.rightCoeffEval z)⁻¹ * z * p.rightCoeffEval z) = 0`. -/
theorem rightCoeffEval_mul_eq_zero_iff {D : Type*} [DivisionRing D] (p q : D[X]) (z : D) :
    (p * q).rightCoeffEval z = 0 ↔
      p.rightCoeffEval z = 0 ∨
        q.rightCoeffEval ((p.rightCoeffEval z)⁻¹ * z * p.rightCoeffEval z) = 0 := by
  by_cases hp : p.rightCoeffEval z = 0
  · simp [rightCoeffEval_mul_eq_zero_of_eq_zero q hp, hp]
  · rw [rightCoeffEval_mul_eq_of_ne_zero q hp, mul_eq_zero]

/-- Implication form of `Polynomial.rightCoeffEval_mul_eq_zero_iff`, guarding the conjugation
point `(p.rightCoeffEval z)⁻¹ * z * p.rightCoeffEval z` by `p.rightCoeffEval z ≠ 0`. -/
theorem rightCoeffEval_mul_eq_zero_iff_imp {D : Type*} [DivisionRing D] (p q : D[X]) (z : D) :
    (p * q).rightCoeffEval z = 0 ↔
      (p.rightCoeffEval z ≠ 0 →
        q.rightCoeffEval ((p.rightCoeffEval z)⁻¹ * z * p.rightCoeffEval z) = 0) := by
  rw [rightCoeffEval_mul_eq_zero_iff, or_iff_not_imp_left]

end ProductRules

/-! ### 3. Monic reversal polynomials over division rings -/

section MonicReversal

section NonzeroRoot

variable {R : Type*} [Semiring R]

/-- Over any semiring `R`, a root of a polynomial with nonzero constant term is nonzero. -/
theorem ne_zero_of_eval_eq_zero {p : R[X]} {z : R} (hp : p.coeff 0 ≠ 0) (hz : p.eval z = 0) :
    z ≠ 0 := by
  rintro rfl; exact hp (eval_zero_eq_coeff_zero p ▸ hz)

/-- Over any semiring `R`, a right-coefficient root of a polynomial with nonzero constant term is
nonzero. -/
theorem ne_zero_of_rightCoeffEval_eq_zero {p : R[X]} {z : R} (hp : p.coeff 0 ≠ 0)
    (hz : p.rightCoeffEval z = 0) : z ≠ 0 := by
  rintro rfl; exact hp (rightCoeffEval_zero_eq_coeff_zero p ▸ hz)

end NonzeroRoot

section DivisionRingReversal

variable {D : Type*} [DivisionRing D]

/-- Left monic reversal `C (p.coeff 0)⁻¹ * p.reverse` of a polynomial `p : D[X]` over a division
ring `D` (monic whenever `p.coeff 0 ≠ 0`). -/
@[expose] noncomputable def leftMonicReversal (p : D[X]) : D[X] := C (p.coeff 0)⁻¹ * p.reverse

/-- Right monic reversal `p.reverse * C (p.coeff 0)⁻¹` of a polynomial `p : D[X]` over a division
ring `D` (monic whenever `p.coeff 0 ≠ 0`). -/
@[expose] noncomputable def rightMonicReversal (p : D[X]) : D[X] := p.reverse * C (p.coeff 0)⁻¹

/-- Defining equation for `Polynomial.leftMonicReversal`. -/
theorem leftMonicReversal_def (p : D[X]) :
    p.leftMonicReversal = C (p.coeff 0)⁻¹ * p.reverse := rfl

/-- Defining equation for `Polynomial.rightMonicReversal`. -/
theorem rightMonicReversal_def (p : D[X]) :
    p.rightMonicReversal = p.reverse * C (p.coeff 0)⁻¹ := rfl

/-- Coefficient formula for `Polynomial.leftMonicReversal`. -/
@[simp, grind =] theorem coeff_leftMonicReversal (p : D[X]) (k : ℕ) :
    p.leftMonicReversal.coeff k = (p.coeff 0)⁻¹ * p.coeff (revAt p.natDegree k) := by
  rw [leftMonicReversal_def, coeff_C_mul, coeff_reverse]

/-- Coefficient formula for `Polynomial.leftMonicReversal` for indices `k ≤ p.natDegree`. -/
theorem coeff_leftMonicReversal_of_le (p : D[X]) {k : ℕ} (hk : k ≤ p.natDegree) :
    p.leftMonicReversal.coeff k = (p.coeff 0)⁻¹ * p.coeff (p.natDegree - k) := by
  rw [coeff_leftMonicReversal, revAt_le hk]

/-- Coefficient formula for `Polynomial.rightMonicReversal`. -/
@[simp, grind =] theorem coeff_rightMonicReversal (p : D[X]) (k : ℕ) :
    p.rightMonicReversal.coeff k = p.coeff (revAt p.natDegree k) * (p.coeff 0)⁻¹ := by
  rw [rightMonicReversal_def, coeff_mul_C, coeff_reverse]

/-- Coefficient formula for `Polynomial.rightMonicReversal` for indices `k ≤ p.natDegree`. -/
theorem coeff_rightMonicReversal_of_le (p : D[X]) {k : ℕ} (hk : k ≤ p.natDegree) :
    p.rightMonicReversal.coeff k = p.coeff (p.natDegree - k) * (p.coeff 0)⁻¹ := by
  rw [coeff_rightMonicReversal, revAt_le hk]

private lemma opRingEquiv_reverse (p : D[X]) :
    opRingEquiv D (op p.reverse) = (opRingEquiv D (op p)).reverse := by
  ext n; simp [coeff_reverse, natDegree_opRingEquiv]

private lemma opRingEquiv_rightMonicReversal (p : D[X]) :
    opRingEquiv D (op p.rightMonicReversal) = (opRingEquiv D (op p)).leftMonicReversal := by
  rw [rightMonicReversal_def, op_mul, map_mul, opRingEquiv_op_C, opRingEquiv_reverse,
    leftMonicReversal_def, coeff_opRingEquiv, unop_op, op_inv]

private lemma leadingCoeff_inv_mul_reverse_ne_zero {p : D[X]} (hp : p.coeff 0 ≠ 0) :
    (C (p.coeff 0)⁻¹).leadingCoeff * p.reverse.leadingCoeff ≠ 0 := by
  rw [leadingCoeff_C, reverse_leadingCoeff, trailingCoeff,
    natTrailingDegree_eq_zero.mpr (Or.inr hp), inv_mul_cancel₀ hp]
  exact one_ne_zero

/-- Whenever `p.coeff 0 ≠ 0`, `p.leftMonicReversal` is monic. -/
theorem monic_leftMonicReversal {p : D[X]} (hp : p.coeff 0 ≠ 0) : p.leftMonicReversal.Monic := by
  rw [leftMonicReversal_def, Monic.def, leadingCoeff_mul' (leadingCoeff_inv_mul_reverse_ne_zero hp),
    leadingCoeff_C, reverse_leadingCoeff, trailingCoeff, natTrailingDegree_eq_zero.mpr (Or.inr hp),
    inv_mul_cancel₀ hp]

/-- Whenever `p.coeff 0 ≠ 0`, `p.rightMonicReversal` is monic. -/
theorem monic_rightMonicReversal {p : D[X]} (hp : p.coeff 0 ≠ 0) : p.rightMonicReversal.Monic := by
  refine (PaperLib.Polynomial.monic_opRingEquiv_iff (p := op p.rightMonicReversal)).mp ?_
  rw [opRingEquiv_rightMonicReversal]
  exact monic_leftMonicReversal (by
    rw [coeff_opRingEquiv, unop_op]; exact fun h ↦ hp (op_injective (h.trans op_zero.symm)))

/-- Whenever `p.coeff 0 ≠ 0`, `p.leftMonicReversal` has the same natural degree as `p`. -/
theorem natDegree_leftMonicReversal {p : D[X]} (hp : p.coeff 0 ≠ 0) :
    p.leftMonicReversal.natDegree = p.natDegree := by
  rw [leftMonicReversal_def, natDegree_mul' (leadingCoeff_inv_mul_reverse_ne_zero hp), natDegree_C,
    zero_add, reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hp), tsub_zero]

/-- Whenever `p.coeff 0 ≠ 0`, `p.rightMonicReversal` has the same natural degree as `p`. -/
theorem natDegree_rightMonicReversal {p : D[X]} (hp : p.coeff 0 ≠ 0) :
    p.rightMonicReversal.natDegree = p.natDegree := by
  have h1 := natDegree_opRingEquiv (op p.rightMonicReversal)
  rw [unop_op] at h1
  rw [← h1, opRingEquiv_rightMonicReversal, natDegree_leftMonicReversal (by
      rw [coeff_opRingEquiv, unop_op]; exact fun h ↦ hp (op_injective (h.trans op_zero.symm))),
    natDegree_opRingEquiv, unop_op]

/-- Over a division ring `D`, for any `z ≠ 0`,
`p.reverse.eval z⁻¹ * z ^ p.natDegree = p.eval z`. -/
theorem eval_reverse_inv_mul_pow (p : D[X]) {z : D} (hz : z ≠ 0) :
    p.reverse.eval z⁻¹ * z ^ p.natDegree = p.eval z := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.reverse_natDegree_le), eval_eq_sum_range,
    Finset.sum_mul, ← Finset.sum_range_reflect (fun i ↦ p.coeff i * z ^ i) (p.natDegree + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel_right, coeff_reverse, revAt_le hj_le, mul_assoc]
  congr 1
  rw [show z ^ p.natDegree = z ^ j * z ^ (p.natDegree - j) by
    rw [← pow_add, Nat.add_sub_cancel' hj_le], ← mul_assoc, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero j hz), one_mul]

/-- Over a division ring `D`, if `p.coeff 0 ≠ 0`, then `z⁻¹` is a root of `p.leftMonicReversal`
under `Polynomial.eval` if and only if `z` is a root of `p` under `Polynomial.eval`. -/
theorem eval_leftMonicReversal_inv_iff {p : D[X]} (hp : p.coeff 0 ≠ 0) (z : D) :
    p.leftMonicReversal.eval z⁻¹ = 0 ↔ p.eval z = 0 := by
  have hp0 : p ≠ 0 := fun h ↦ hp (by simp [h])
  have hlc0 : p.leftMonicReversal.coeff 0 ≠ 0 := by
    rw [coeff_leftMonicReversal, revAt_zero]
    exact mul_ne_zero (inv_ne_zero hp) (leadingCoeff_ne_zero.mpr hp0)
  refine ⟨fun hzInv ↦ ?_, fun hz ↦ ?_⟩
  · have hz : z ≠ 0 := fun h ↦ ne_zero_of_eval_eq_zero hlc0 hzInv (by simp [h])
    rw [leftMonicReversal_def, eval_C_mul, mul_eq_zero, or_iff_right (inv_ne_zero hp)] at hzInv
    rw [← eval_reverse_inv_mul_pow p hz, hzInv, zero_mul]
  · have hz0 : z ≠ 0 := ne_zero_of_eval_eq_zero hp hz
    rw [leftMonicReversal_def, eval_C_mul, mul_eq_zero]
    right
    exact (mul_eq_zero.mp (by rw [eval_reverse_inv_mul_pow p hz0, hz])).resolve_right
      (pow_ne_zero p.natDegree hz0)

/-- Over a division ring `D`, for any `z ≠ 0`,
`z ^ p.natDegree * p.reverse.rightCoeffEval z⁻¹ = p.rightCoeffEval z`. -/
theorem pow_mul_rightCoeffEval_reverse_inv (p : D[X]) {z : D} (hz : z ≠ 0) :
    z ^ p.natDegree * p.reverse.rightCoeffEval z⁻¹ = p.rightCoeffEval z := by
  have hdeg : (opRingEquiv D (op p)).natDegree = p.natDegree := natDegree_opRingEquiv (op p)
  exact op_injective (by
    rw [op_mul, op_pow, ← rightCoeffEval_opRingEquiv, opRingEquiv_reverse, op_inv, ← hdeg,
      eval_reverse_inv_mul_pow _ (fun h ↦ hz (op_injective (h.trans op_zero.symm))),
      rightCoeffEval_opRingEquiv])

/-- Over a division ring `D`, if `p.coeff 0 ≠ 0`, then `z⁻¹` is a root of `p.rightMonicReversal`
under `Polynomial.rightCoeffEval` if and only if `z` is a root of `p` under
`Polynomial.rightCoeffEval`. -/
theorem rightCoeffEval_rightMonicReversal_inv_iff {p : D[X]} (hp : p.coeff 0 ≠ 0) (z : D) :
    p.rightMonicReversal.rightCoeffEval z⁻¹ = 0 ↔ p.rightCoeffEval z = 0 := by
  have hpOp : (opRingEquiv D (op p)).coeff 0 ≠ 0 := by
    rw [coeff_opRingEquiv, unop_op]; exact fun h ↦ hp (op_injective (h.trans op_zero.symm))
  have hlhs : p.rightMonicReversal.rightCoeffEval z⁻¹ = 0 ↔
      (opRingEquiv D (op p)).leftMonicReversal.eval (op z)⁻¹ = 0 := by
    rw [← op_inv, ← opRingEquiv_rightMonicReversal, rightCoeffEval_opRingEquiv, ← op_zero,
      op_injective.eq_iff]
  have hrhs : p.rightCoeffEval z = 0 ↔ (opRingEquiv D (op p)).eval (op z) = 0 := by
    rw [rightCoeffEval_opRingEquiv, ← op_zero, op_injective.eq_iff]
  rw [hlhs, hrhs]
  exact eval_leftMonicReversal_inv_iff hpOp (op z)

end DivisionRingReversal

end MonicReversal

/-! ### 4. Quaternion conjugate polynomial and real symmetrization -/

section QuatConjAndNormPoly

/-- Coefficientwise quaternion conjugate polynomial `p.quatConj` of `p : ℍ[ℝ][X]`. -/
@[expose] noncomputable def quatConj (p : ℍ[ℝ][X]) : ℍ[ℝ][X] :=
  unop ((opRingEquiv ℍ[ℝ]).symm (p.map Quaternion.starAe.toRingHom))

/-- Defining equation for `Polynomial.quatConj`. -/
theorem quatConj_def (p : ℍ[ℝ][X]) :
    p.quatConj = unop ((opRingEquiv ℍ[ℝ]).symm (p.map Quaternion.starAe.toRingHom)) :=
  rfl

private lemma op_quatConj (p : ℍ[ℝ][X]) :
    op p.quatConj = (opRingEquiv ℍ[ℝ]).symm (p.map Quaternion.starAe.toRingHom) :=
  rfl

/-- Coefficient formula for `Polynomial.quatConj`. -/
@[simp, grind =]
theorem coeff_quatConj (p : ℍ[ℝ][X]) (k : ℕ) : p.quatConj.coeff k = star (p.coeff k) := by
  rw [quatConj_def, PaperLib.Polynomial.coeff_opRingEquiv_symm, coeff_map]
  rfl

/-- Quaternion conjugation of `0 : ℍ[ℝ][X]` is `0`. -/
@[simp, grind =] theorem quatConj_zero : (0 : ℍ[ℝ][X]).quatConj = 0 :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by simp

/-- Quaternion conjugation of `1 : ℍ[ℝ][X]` is `1`. -/
@[simp, grind =] theorem quatConj_one : (1 : ℍ[ℝ][X]).quatConj = 1 :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by simp [coeff_one, apply_ite star]

/-- Quaternion conjugation of a constant polynomial `C q` is `C (star q)`. -/
@[simp, grind =] theorem quatConj_C (q : ℍ[ℝ]) : (C q).quatConj = C (star q) :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by simp [coeff_C, apply_ite star]

/-- Quaternion conjugation fixes `X`. -/
@[simp, grind =] theorem quatConj_X : (X : ℍ[ℝ][X]).quatConj = X :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by simp [coeff_X, apply_ite star]

/-- Quaternion conjugation fixes `X ^ n`. -/
@[simp, grind =] theorem quatConj_X_pow (n : ℕ) : (X ^ n : ℍ[ℝ][X]).quatConj = X ^ n :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by simp [coeff_X_pow, apply_ite star]

/-- Quaternion conjugation is additive. -/
@[simp, grind =] theorem quatConj_add (p q : ℍ[ℝ][X]) :
    (p + q).quatConj = p.quatConj + q.quatConj :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by simp

/-- Quaternion conjugation commutes with negation. -/
@[simp, grind =] theorem quatConj_neg (p : ℍ[ℝ][X]) : (-p).quatConj = -p.quatConj :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by simp

/-- Quaternion conjugation commutes with subtraction. -/
@[simp, grind =] theorem quatConj_sub (p q : ℍ[ℝ][X]) :
    (p - q).quatConj = p.quatConj - q.quatConj :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by simp

/-- Quaternion conjugation is anti-multiplicative: `(p * q).quatConj = q.quatConj * p.quatConj`.
-/
@[simp, grind =] theorem quatConj_mul (p q : ℍ[ℝ][X]) :
    (p * q).quatConj = q.quatConj * p.quatConj :=
  op_injective (by rw [op_quatConj, Polynomial.map_mul, map_mul, op_mul, op_quatConj, op_quatConj])

/-- Quaternion conjugation is an involution. -/
@[simp, grind =] theorem quatConj_quatConj (p : ℍ[ℝ][X]) : p.quatConj.quatConj = p :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by simp

/-- Quaternion conjugation fixes polynomials with real coefficients. -/
@[simp, grind =] theorem quatConj_map_coe (m : ℝ[X]) :
    (m.map (algebraMap ℝ ℍ[ℝ])).quatConj = m.map (algebraMap ℝ ℍ[ℝ]) :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by simp

/-- `p.quatConj = 0` if and only if `p = 0`. -/
@[simp, grind =] theorem quatConj_eq_zero_iff (p : ℍ[ℝ][X]) : p.quatConj = 0 ↔ p = 0 :=
  ⟨fun h ↦ by rw [← quatConj_quatConj p, h, quatConj_zero], fun h ↦ by rw [h, quatConj_zero]⟩

/-- Support of `p.quatConj` equals the support of `p`. -/
@[simp, grind =] theorem support_quatConj (p : ℍ[ℝ][X]) : p.quatConj.support = p.support := by
  ext n; simp [mem_support_iff]

/-- Degree of `p.quatConj` equals `p.degree`. -/
@[simp, grind =] theorem degree_quatConj (p : ℍ[ℝ][X]) : p.quatConj.degree = p.degree := by
  simp only [degree, support_quatConj]

/-- Natural degree of `p.quatConj` equals `p.natDegree`. -/
@[simp, grind =] theorem natDegree_quatConj (p : ℍ[ℝ][X]) : p.quatConj.natDegree = p.natDegree := by
  simp only [natDegree, degree_quatConj]

/-- `p.quatConj` is monic if and only if `p` is monic. -/
@[simp, grind =] theorem monic_quatConj_iff (p : ℍ[ℝ][X]) : p.quatConj.Monic ↔ p.Monic := by
  simp only [Monic.def, leadingCoeff, natDegree_quatConj, coeff_quatConj]
  rw [← star_one (R := ℍ[ℝ]), star_inj, star_one]

/-- Evaluating `p.quatConj` at `star z` via `Polynomial.eval` equals
`star (p.rightCoeffEval z)`. -/
theorem eval_quatConj_star (p : ℍ[ℝ][X]) (z : ℍ[ℝ]) :
    p.quatConj.eval (star z) = star (p.rightCoeffEval z) := by
  rw [eval_eq_sum_range, natDegree_quatConj, rightCoeffEval_eq_sum_range, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_quatConj, ← star_pow, ← star_mul]

/-- Evaluating `p.quatConj` at `star z` via `Polynomial.rightCoeffEval` equals `star (p.eval z)`.
-/
theorem rightCoeffEval_quatConj_star (p : ℍ[ℝ][X]) (z : ℍ[ℝ]) :
    p.quatConj.rightCoeffEval (star z) = star (p.eval z) := by
  rw [rightCoeffEval_eq_sum_range, natDegree_quatConj, eval_eq_sum_range, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_quatConj, ← star_pow, ← star_mul]

/-- Real symmetrization polynomial `quatNormPoly p : ℝ[X]` of `p : ℍ[ℝ][X]`, whose `k`-th
coefficient is the real part of `(p * p.quatConj).coeff k`. -/
@[expose] noncomputable def quatNormPoly (p : ℍ[ℝ][X]) : ℝ[X] :=
  (p * p.quatConj).sum fun k c ↦ monomial k c.re

/-- Defining equation for `Polynomial.quatNormPoly`. -/
theorem quatNormPoly_def (p : ℍ[ℝ][X]) :
    p.quatNormPoly = (p * p.quatConj).sum fun k c ↦ monomial k c.re := rfl

/-- Coefficient formula for `Polynomial.quatNormPoly`. -/
@[simp, grind =] theorem coeff_quatNormPoly (p : ℍ[ℝ][X]) (k : ℕ) :
    (quatNormPoly p).coeff k = ((p * p.quatConj).coeff k).re := by
  rw [quatNormPoly_def, sum_def, finsetSum_coeff]
  simp_rw [coeff_monomial_apply]
  by_cases hk : k ∈ (p * p.quatConj).support
  · simp [hk]
  · simp [hk, notMem_support_iff.mp hk]

/-- Every polynomial `p : ℍ[ℝ][X]` commutes with its quaternion conjugate `p.quatConj`. -/
theorem quatNormPoly_mul_quatConj_comm (p : ℍ[ℝ][X]) : p * p.quatConj = p.quatConj * p := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ ?_
  have h1 : star ((p * p.quatConj).coeff k) = (p * p.quatConj).coeff k := by
    rw [← coeff_quatConj, quatConj_mul, quatConj_quatConj]
  have h2 : star ((p.quatConj * p).coeff k) = (p.quatConj * p).coeff k := by
    rw [← coeff_quatConj, quatConj_mul, quatConj_quatConj]
  rw [Quaternion.star_eq_self.mp h1, Quaternion.star_eq_self.mp h2, Quaternion.coe_inj, coeff_mul,
    coeff_mul]
  change (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1 : ℝ)) _ =
    (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1 : ℝ)) _
  rw [map_sum, map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  dsimp only [Prod.swap_prod_mk, QuaternionAlgebra.reₗ_apply]; rw [coeff_quatConj]
  change (p.coeff j * star (p.coeff i)).re = (star (p.coeff i) * p.coeff j).re
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]; ring

/-- Mapping `quatNormPoly p : ℝ[X]` to `ℍ[ℝ][X]` recovers `p * p.quatConj`. -/
theorem map_coe_quatNormPoly (p : ℍ[ℝ][X]) :
    (quatNormPoly p).map (algebraMap ℝ ℍ[ℝ]) = p * p.quatConj := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ ?_
  have hstar : star ((p * p.quatConj).coeff k) = (p * p.quatConj).coeff k := by
    rw [← coeff_quatConj, quatConj_mul, quatConj_quatConj]
  rw [coeff_map, coeff_quatNormPoly, Quaternion.algebraMap_def, ← Quaternion.star_eq_self.mp hstar]

/-- Evaluating `quatNormPoly p` at a real scalar `r : ℝ` equals `Quaternion.normSq (p.eval ↑r)`.
-/
theorem eval_quatNormPoly_coe_real (p : ℍ[ℝ][X]) (r : ℝ) :
    (quatNormPoly p).eval r = Quaternion.normSq (p.eval (r : ℍ[ℝ])) := by
  apply Quaternion.coe_injective
  rw [← Quaternion.algebraMap_def, ← eval_map_apply, map_coe_quatNormPoly, eval,
    eval₂_mul_noncomm _ _ (fun i ↦ (Quaternion.coe_commute r (p.quatConj.coeff i)).symm),
    ← eval, ← eval]
  have hrc : p.quatConj.eval (r : ℍ[ℝ]) = star (p.eval (r : ℍ[ℝ])) := by
    nth_rw 1 [(Quaternion.star_coe r).symm]
    rw [eval_quatConj_star, rightCoeffEval_eq_sum_range, eval_eq_sum_range]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Quaternion.coe_pow, Quaternion.coe_commutes]
  rw [Quaternion.algebraMap_def, hrc, Quaternion.self_mul_star]

/-- `quatNormPoly p` is pointwise nonnegative on `ℝ`. -/
theorem eval_quatNormPoly_nonneg (p : ℍ[ℝ][X]) (r : ℝ) : 0 ≤ (quatNormPoly p).eval r := by
  rw [eval_quatNormPoly_coe_real]; exact Quaternion.normSq_nonneg

private lemma quatNormPoly_eq_of_map {p : ℍ[ℝ][X]} {m : ℝ[X]}
    (h : p * p.quatConj = m.map (algebraMap ℝ ℍ[ℝ])) : quatNormPoly p = m :=
  map_injective (algebraMap ℝ ℍ[ℝ]) Quaternion.algebraMap_injective
    (by rw [map_coe_quatNormPoly, h])

/-- `quatNormPoly 0 = 0`. -/
@[simp, grind =] theorem quatNormPoly_zero : quatNormPoly 0 = 0 := by
  ext k; simp

/-- `quatNormPoly 1 = 1`. -/
@[simp, grind =] theorem quatNormPoly_one : quatNormPoly 1 = 1 :=
  quatNormPoly_eq_of_map (by rw [quatConj_one, mul_one, Polynomial.map_one])

/-- `quatNormPoly (C q) = C (Quaternion.normSq q)`. -/
@[simp, grind =] theorem quatNormPoly_C (q : ℍ[ℝ]) :
    quatNormPoly (C q) = C (Quaternion.normSq q) :=
  quatNormPoly_eq_of_map
    (by rw [quatConj_C, ← C_mul, Quaternion.self_mul_star, map_C, Quaternion.algebraMap_def])

/-- `quatNormPoly X = X ^ 2`. -/
@[simp, grind =] theorem quatNormPoly_X : quatNormPoly X = X ^ 2 :=
  quatNormPoly_eq_of_map (by rw [quatConj_X, ← sq, Polynomial.map_pow, map_X])

/-- `quatNormPoly (X ^ n) = X ^ (2 * n)`. -/
@[simp, grind =] theorem quatNormPoly_X_pow (n : ℕ) : quatNormPoly (X ^ n) = X ^ (2 * n) :=
  quatNormPoly_eq_of_map
    (by rw [quatConj_X_pow, ← pow_add, ← two_mul, Polynomial.map_pow, map_X])

/-- `quatNormPoly (-p) = quatNormPoly p`. -/
@[simp, grind =] theorem quatNormPoly_neg (p : ℍ[ℝ][X]) : quatNormPoly (-p) = quatNormPoly p :=
  quatNormPoly_eq_of_map (by rw [map_coe_quatNormPoly, quatConj_neg, neg_mul_neg])

/-- `quatNormPoly p.quatConj = quatNormPoly p`. -/
@[simp, grind =] theorem quatNormPoly_quatConj (p : ℍ[ℝ][X]) :
    quatNormPoly p.quatConj = quatNormPoly p :=
  quatNormPoly_eq_of_map
    (by rw [map_coe_quatNormPoly, quatConj_quatConj, ← quatNormPoly_mul_quatConj_comm])

/-- `quatNormPoly` is multiplicative: `quatNormPoly (p * q) = quatNormPoly p * quatNormPoly q`.
-/
@[simp, grind =] theorem quatNormPoly_mul (p q : ℍ[ℝ][X]) :
    quatNormPoly (p * q) = quatNormPoly p * quatNormPoly q :=
  quatNormPoly_eq_of_map <| by
    rw [Polynomial.map_mul, map_coe_quatNormPoly, map_coe_quatNormPoly, quatConj_mul, mul_assoc p,
      ← mul_assoc q, ← map_coe_quatNormPoly q,
      (PaperLib.Polynomial.commute_map_algebraMap p.quatConj (quatNormPoly q)).symm.eq,
      map_coe_quatNormPoly q, ← mul_assoc]

/-- `quatNormPoly p = 0` if and only if `p = 0`. -/
@[simp, grind =] theorem quatNormPoly_eq_zero_iff (p : ℍ[ℝ][X]) : quatNormPoly p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ quatNormPoly_zero⟩
  have h0 : p * p.quatConj = 0 := by rw [← map_coe_quatNormPoly, h, Polynomial.map_zero]
  exact (mul_eq_zero.mp h0).elim id (quatConj_eq_zero_iff p).mp

/-- If `p : ℍ[ℝ][X]` is monic, then `quatNormPoly p : ℝ[X]` is monic. -/
theorem monic_quatNormPoly {p : ℍ[ℝ][X]} (hp : p.Monic) : (quatNormPoly p).Monic := by
  have hmul : ((quatNormPoly p).map (algebraMap ℝ ℍ[ℝ])).Monic := by
    rw [map_coe_quatNormPoly]; exact hp.mul ((monic_quatConj_iff p).mpr hp)
  have hdeg : ((quatNormPoly p).map (algebraMap ℝ ℍ[ℝ])).natDegree = (quatNormPoly p).natDegree :=
    natDegree_map_eq_of_injective Quaternion.algebraMap_injective _
  have h1 : (algebraMap ℝ ℍ[ℝ]) (quatNormPoly p).leadingCoeff = 1 := by
    rw [leadingCoeff, ← coeff_map, ← hdeg]; exact hmul.leadingCoeff
  rw [Monic.def]
  exact Quaternion.algebraMap_injective (by simpa using h1)

/-- For any nonzero `p : ℍ[ℝ][X]`, `(quatNormPoly p).natDegree = 2 * p.natDegree`. -/
theorem natDegree_quatNormPoly {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (quatNormPoly p).natDegree = 2 * p.natDegree := by
  have hdeg : ((quatNormPoly p).map (algebraMap ℝ ℍ[ℝ])).natDegree = (quatNormPoly p).natDegree :=
    natDegree_map_eq_of_injective Quaternion.algebraMap_injective _
  rw [← hdeg, map_coe_quatNormPoly, natDegree_mul hp (mt (quatConj_eq_zero_iff p).mp hp),
    natDegree_quatConj, two_mul]

private lemma map_realQuadratic_eq_mul_quat (z : ℍ[ℝ]) :
    (X ^ 2 - C (2 * z.re) * X + C (Quaternion.normSq z)).map (algebraMap ℝ ℍ[ℝ]) =
      (X - C z) * (X - C (star z)) := by
  rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, map_X,
    map_C, map_C, Quaternion.algebraMap_def, ← Quaternion.self_add_star',
    ← Quaternion.self_mul_star, C_add]
  simp only [sub_mul, mul_sub, X_mul_C, add_mul, ← sq, ← C_mul]
  abel

private lemma map_realQuadratic_eq_mul_quat_symm (z : ℍ[ℝ]) :
    (X ^ 2 - C (2 * z.re) * X + C (Quaternion.normSq z)).map (algebraMap ℝ ℍ[ℝ]) =
      (X - C (star z)) * (X - C z) := by
  rw [map_realQuadratic_eq_mul_quat]
  simp only [sub_mul, mul_sub, X_mul_C, ← sq, ← C_mul, Quaternion.self_mul_star,
    Quaternion.star_mul_self]
  abel

/-- If `z : ℍ[ℝ]` is a root of `p : ℍ[ℝ][X]` under `Polynomial.eval`, then the minimal real
quadratic `X ^ 2 - C (2 * z.re) * X + C (Quaternion.normSq z)` divides `quatNormPoly p` in `ℝ[X]`.
-/
theorem quadratic_dvd_quatNormPoly_of_eval_eq_zero {p : ℍ[ℝ][X]} {z : ℍ[ℝ]}
    (hz : p.eval z = 0) :
    X ^ 2 - C (2 * z.re) * X + C (Quaternion.normSq z) ∣ quatNormPoly p := by
  obtain ⟨q, hq⟩ := (PaperLib.Polynomial.exists_mul_X_sub_C_iff_eval_eq_zero p z).mpr hz
  refine ⟨quatNormPoly q, quatNormPoly_eq_of_map ?_⟩
  rw [Polynomial.map_mul, map_coe_quatNormPoly, map_realQuadratic_eq_mul_quat]
  conv_lhs => rw [hq]
  rw [quatConj_mul, quatConj_sub, quatConj_X, quatConj_C, mul_assoc q,
    ← mul_assoc (X - C z) (X - C (star z)) q.quatConj, ← map_realQuadratic_eq_mul_quat z,
    ← mul_assoc q,
    (PaperLib.Polynomial.commute_map_algebraMap q
      (X ^ 2 - C (2 * z.re) * X + C (Quaternion.normSq z))).eq,
    mul_assoc, map_realQuadratic_eq_mul_quat z]

/-- If `z : ℍ[ℝ]` is a root of `p : ℍ[ℝ][X]` under `Polynomial.rightCoeffEval`, then the minimal
real quadratic `X ^ 2 - C (2 * z.re) * X + C (Quaternion.normSq z)` divides `quatNormPoly p` in
`ℝ[X]`. -/
theorem quadratic_dvd_quatNormPoly_of_rightCoeffEval_eq_zero {p : ℍ[ℝ][X]} {z : ℍ[ℝ]}
    (hz : p.rightCoeffEval z = 0) :
    X ^ 2 - C (2 * z.re) * X + C (Quaternion.normSq z) ∣ quatNormPoly p := by
  obtain ⟨q, hq⟩ := (exists_X_sub_C_mul_iff_rightCoeffEval_eq_zero p z).mpr hz
  refine ⟨quatNormPoly q, quatNormPoly_eq_of_map ?_⟩
  rw [Polynomial.map_mul, map_coe_quatNormPoly, quatNormPoly_mul_quatConj_comm,
    quatNormPoly_mul_quatConj_comm q, map_realQuadratic_eq_mul_quat_symm]
  conv_lhs => rw [hq]
  rw [quatConj_mul, quatConj_sub, quatConj_X, quatConj_C, mul_assoc q.quatConj,
    ← mul_assoc (X - C (star z)) (X - C z) q, ← map_realQuadratic_eq_mul_quat_symm z,
    ← mul_assoc q.quatConj,
    (PaperLib.Polynomial.commute_map_algebraMap q.quatConj
      (X ^ 2 - C (2 * z.re) * X + C (Quaternion.normSq z))).eq,
    mul_assoc, map_realQuadratic_eq_mul_quat_symm z]

private lemma map_realQuadratic_complex (z : ℍ[ℝ]) :
    (X ^ 2 - C (2 * z.re) * X + C (Quaternion.normSq z)).map (algebraMap ℝ ℂ) =
      (X - C (⟨z.re, ‖z.im‖⟩ : ℂ)) * (X - C (star (⟨z.re, ‖z.im‖⟩ : ℂ))) := by
  let w : ℂ := ⟨z.re, ‖z.im‖⟩
  have hw_add : w + star w = (2 * z.re : ℝ) := by apply Complex.ext <;> simp [w, two_mul]
  have hw_mul : w * star w = (Quaternion.normSq z : ℝ) := by
    have him : ‖z.im‖ * ‖z.im‖ = z.imI ^ 2 + z.imJ ^ 2 + z.imK ^ 2 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
        sub_neg_eq_add, Complex.ofReal_re, Quaternion.normSq_def', w]
      rw [him]; ring
    · simp [w, mul_comm]
  rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, map_X,
    map_C, map_C, Complex.coe_algebraMap, ← hw_add, ← hw_mul, C_add, C_mul]
  ring

private lemma isRoot_quatNormPoly_of_dvd {p : ℍ[ℝ][X]} {z : ℍ[ℝ]}
    (hdvd : X ^ 2 - C (2 * z.re) * X + C (Quaternion.normSq z) ∣ quatNormPoly p)
    {w : ℂ} (hw : w = ⟨z.re, ‖z.im‖⟩ ∨ w = star ⟨z.re, ‖z.im‖⟩) :
    ((quatNormPoly p).map (algebraMap ℝ ℂ)).IsRoot w := by
  refine IsRoot.dvd ?_ (Polynomial.map_dvd (algebraMap ℝ ℂ) hdvd)
  rw [map_realQuadratic_complex]
  rcases hw with rfl | rfl <;> simp [IsRoot]

/-- Complex-root theorem for left-coefficient zeros: if `p.eval z = 0`, then `⟨z.re, ‖z.im‖⟩` is
a complex root of `quatNormPoly p`. -/
theorem isRoot_quatNormPoly_of_eval_eq_zero {p : ℍ[ℝ][X]} {z : ℍ[ℝ]} (hz : p.eval z = 0) :
    ((quatNormPoly p).map (algebraMap ℝ ℂ)).IsRoot ⟨z.re, ‖z.im‖⟩ :=
  isRoot_quatNormPoly_of_dvd (quadratic_dvd_quatNormPoly_of_eval_eq_zero hz) (Or.inl rfl)

/-- Conjugate complex-root theorem for left-coefficient zeros: if `p.eval z = 0`, then
`star ⟨z.re, ‖z.im‖⟩` is a complex root of `quatNormPoly p`. -/
theorem isRoot_quatNormPoly_star_of_eval_eq_zero {p : ℍ[ℝ][X]} {z : ℍ[ℝ]} (hz : p.eval z = 0) :
    ((quatNormPoly p).map (algebraMap ℝ ℂ)).IsRoot (star ⟨z.re, ‖z.im‖⟩) :=
  isRoot_quatNormPoly_of_dvd (quadratic_dvd_quatNormPoly_of_eval_eq_zero hz) (Or.inr rfl)

/-- Complex-root theorem for right-coefficient zeros: if `p.rightCoeffEval z = 0`, then
`⟨z.re, ‖z.im‖⟩` is a complex root of `quatNormPoly p`. -/
theorem isRoot_quatNormPoly_of_rightCoeffEval_eq_zero {p : ℍ[ℝ][X]} {z : ℍ[ℝ]}
    (hz : p.rightCoeffEval z = 0) :
    ((quatNormPoly p).map (algebraMap ℝ ℂ)).IsRoot ⟨z.re, ‖z.im‖⟩ :=
  isRoot_quatNormPoly_of_dvd (quadratic_dvd_quatNormPoly_of_rightCoeffEval_eq_zero hz) (Or.inl rfl)

/-- Conjugate complex-root theorem for right-coefficient zeros: if `p.rightCoeffEval z = 0`, then
`star ⟨z.re, ‖z.im‖⟩` is a complex root of `quatNormPoly p`. -/
theorem isRoot_quatNormPoly_star_of_rightCoeffEval_eq_zero {p : ℍ[ℝ][X]} {z : ℍ[ℝ]}
    (hz : p.rightCoeffEval z = 0) :
    ((quatNormPoly p).map (algebraMap ℝ ℂ)).IsRoot (star ⟨z.re, ‖z.im‖⟩) :=
  isRoot_quatNormPoly_of_dvd (quadratic_dvd_quatNormPoly_of_rightCoeffEval_eq_zero hz) (Or.inr rfl)

end QuatConjAndNormPoly

/-! ### 5. Non-vacuity and noncommutativity witnesses on `ℍ[ℝ]` -/

section Witnesses

private lemma X_sq_add_one_eval_eq_zero_of_pure_unit {z : ℍ[ℝ]} (hre : z.re = 0)
    (hnorm : Quaternion.normSq z = 1) : (X ^ 2 + 1 : ℍ[ℝ][X]).eval z = 0 := by
  rw [eval_add, eval_X_pow, eval_one, Quaternion.sq_eq_neg_normSq.mpr hre, hnorm,
    Quaternion.coe_one, neg_add_cancel]

/-- `X ^ 2 + 1 : ℍ[ℝ][X]` vanishes at `i = ⟨0, 1, 0, 0⟩` under `Polynomial.eval`. -/
theorem eval_X_sq_add_one_i : (X ^ 2 + 1 : ℍ[ℝ][X]).eval ⟨0, 1, 0, 0⟩ = 0 :=
  X_sq_add_one_eval_eq_zero_of_pure_unit rfl (by simp [Quaternion.normSq_def'])

/-- `X ^ 2 + 1 : ℍ[ℝ][X]` vanishes at `j = ⟨0, 0, 1, 0⟩` under `Polynomial.eval`. -/
theorem eval_X_sq_add_one_j : (X ^ 2 + 1 : ℍ[ℝ][X]).eval ⟨0, 0, 1, 0⟩ = 0 :=
  X_sq_add_one_eval_eq_zero_of_pure_unit rfl (by simp [Quaternion.normSq_def'])

/-- `X ^ 2 + 1 : ℍ[ℝ][X]` vanishes at `i = ⟨0, 1, 0, 0⟩` under `Polynomial.rightCoeffEval`. -/
theorem rightCoeffEval_X_sq_add_one_i :
    (X ^ 2 + 1 : ℍ[ℝ][X]).rightCoeffEval ⟨0, 1, 0, 0⟩ = 0 := by
  simpa [eval_X_pow] using eval_X_sq_add_one_i

/-- `X ^ 2 + 1 : ℍ[ℝ][X]` vanishes at `j = ⟨0, 0, 1, 0⟩` under `Polynomial.rightCoeffEval`. -/
theorem rightCoeffEval_X_sq_add_one_j :
    (X ^ 2 + 1 : ℍ[ℝ][X]).rightCoeffEval ⟨0, 0, 1, 0⟩ = 0 := by
  simpa [eval_X_pow] using eval_X_sq_add_one_j

private noncomputable def unitPureCircle (t : ℝ) : ℍ[ℝ] :=
  ⟨0, (1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2), 0⟩

private lemma unitPureCircle_injective : Function.Injective unitPureCircle := by
  intro t₁ t₂ h
  have h1 : 0 < 1 + t₁ ^ 2 := by positivity
  have h2 : 0 < 1 + t₂ ^ 2 := by positivity
  have himI := congrArg QuaternionAlgebra.imI h
  have himJ := congrArg QuaternionAlgebra.imJ h
  dsimp [unitPureCircle] at himI himJ
  have hadd (t : ℝ) (ht : 0 < 1 + t ^ 2) : 1 + (1 - t ^ 2) / (1 + t ^ 2) = 2 / (1 + t ^ 2) := by
    field_simp; ring
  have heq : 2 / (1 + t₁ ^ 2) = 2 / (1 + t₂ ^ 2) := by rw [← hadd t₁ h1, himI, hadd t₂ h2]
  have hdenom : 1 + t₁ ^ 2 = 1 + t₂ ^ 2 := by field_simp at heq; linarith
  rw [hdenom] at himJ; linarith [(div_left_inj₀ h2.ne').mp himJ]

/-- Over `ℍ[ℝ]`, `X ^ 2 + 1` has infinitely many roots under `Polynomial.eval`. -/
theorem infinite_isRoot_X_sq_add_one :
    Set.Infinite {z : ℍ[ℝ] | (X ^ 2 + 1 : ℍ[ℝ][X]).eval z = 0} := by
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective unitPureCircle_injective)
  rintro _ ⟨t, rfl⟩
  refine X_sq_add_one_eval_eq_zero_of_pure_unit rfl ?_
  have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [unitPureCircle, Quaternion.normSq_def', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, add_zero]
  field_simp; ring

/-- Over `ℍ[ℝ]`, `X ^ 2 + 1` has infinitely many roots under `Polynomial.rightCoeffEval`. -/
theorem infinite_rightCoeffEval_X_sq_add_one :
    Set.Infinite {z : ℍ[ℝ] | (X ^ 2 + 1 : ℍ[ℝ][X]).rightCoeffEval z = 0} := by
  convert infinite_isRoot_X_sq_add_one using 2 with z; simp [eval_X_pow]

/-- Noncommutativity witness for `Polynomial.rightCoeffEval` on a product:
`(X - C ⟨-1, -1, 0, 1⟩) * (X - C ⟨0, 0, 1, 0⟩)` vanishes at `z = ⟨0, 0, 0, 1⟩` while neither
factor vanishes at `z`; the right factor vanishes at the conjugate point
`(p.rightCoeffEval z)⁻¹ * z * p.rightCoeffEval z`. -/
theorem rightCoeffEval_noncomm_product_witness :
    let a : ℍ[ℝ] := ⟨-1, -1, 0, 1⟩; let b : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    let z : ℍ[ℝ] := ⟨0, 0, 0, 1⟩; let p : ℍ[ℝ][X] := X - C a; let q : ℍ[ℝ][X] := X - C b
    (p * q).rightCoeffEval z = 0 ∧ p.rightCoeffEval z ≠ 0 ∧ q.rightCoeffEval z ≠ 0 ∧
      q.rightCoeffEval ((p.rightCoeffEval z)⁻¹ * z * p.rightCoeffEval z) = 0 := by
  dsimp only
  set a : ℍ[ℝ] := ⟨-1, -1, 0, 1⟩; set b : ℍ[ℝ] := ⟨0, 0, 1, 0⟩; set z : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  have hpz : (X - C a).rightCoeffEval z = ⟨1, 1, 0, 0⟩ := by
    rw [rightCoeffEval_sub, rightCoeffEval_X, rightCoeffEval_C]; ext <;> norm_num [a, z]
  have hp0 : (X - C a).rightCoeffEval z ≠ 0 := fun h ↦ by
    have hre := congrArg QuaternionAlgebra.re (hpz.symm.trans h); norm_num at hre
  have hqz0 : (X - C b).rightCoeffEval z ≠ 0 := fun h ↦ by
    rw [rightCoeffEval_sub, rightCoeffEval_X, rightCoeffEval_C] at h
    have himJ := congrArg QuaternionAlgebra.imJ h; norm_num [b, z] at himJ
  have hconj : ((X - C a).rightCoeffEval z)⁻¹ * z * (X - C a).rightCoeffEval z = b := by
    rw [hpz, Quaternion.inv_def, show Quaternion.normSq (⟨1, 1, 0, 0⟩ : ℍ[ℝ]) = 2 by
      simp [Quaternion.normSq_def']; norm_num]
    have hhalf : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
    ext <;> simp [b, z, hhalf]
  have hqconj : (X - C b).rightCoeffEval
      (((X - C a).rightCoeffEval z)⁻¹ * z * (X - C a).rightCoeffEval z) = 0 := by
    rw [hconj, rightCoeffEval_sub, rightCoeffEval_X, rightCoeffEval_C, sub_self]
  exact ⟨by rw [rightCoeffEval_mul_eq_of_ne_zero _ hp0, hqconj, mul_zero], hp0, hqz0, hqconj⟩

/-- Noncommutativity witness for `Polynomial.eval` on a product:
`(X - C ⟨0, 0, 1, 0⟩) * (X - C ⟨-1, 1, 0, 1⟩)` vanishes at `z = ⟨0, 0, 0, 1⟩` while neither
factor vanishes at `z`; the left factor vanishes at `q.eval z * z * (q.eval z)⁻¹`. -/
theorem eval_noncomm_product_witness :
    let a : ℍ[ℝ] := ⟨0, 0, 1, 0⟩; let b : ℍ[ℝ] := ⟨-1, 1, 0, 1⟩
    let z : ℍ[ℝ] := ⟨0, 0, 0, 1⟩; let p : ℍ[ℝ][X] := X - C a; let q : ℍ[ℝ][X] := X - C b
    (p * q).eval z = 0 ∧ p.eval z ≠ 0 ∧ q.eval z ≠ 0 ∧
      p.eval (q.eval z * z * (q.eval z)⁻¹) = 0 := by
  dsimp only
  set a : ℍ[ℝ] := ⟨0, 0, 1, 0⟩; set b : ℍ[ℝ] := ⟨-1, 1, 0, 1⟩; set z : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  have hqz : (X - C b).eval z = ⟨1, -1, 0, 0⟩ := by
    rw [eval_sub, eval_X, eval_C]; ext <;> norm_num [b, z]
  have hq0 : (X - C b).eval z ≠ 0 := fun h ↦ by
    have hre := congrArg QuaternionAlgebra.re (hqz.symm.trans h); norm_num at hre
  have hp0 : (X - C a).eval z ≠ 0 := fun h ↦ by
    rw [eval_sub, eval_X, eval_C] at h
    have himJ := congrArg QuaternionAlgebra.imJ h; norm_num [a, z] at himJ
  have hconj : (X - C b).eval z * z * ((X - C b).eval z)⁻¹ = a := by
    rw [hqz, Quaternion.inv_def, show Quaternion.normSq (⟨1, -1, 0, 0⟩ : ℍ[ℝ]) = 2 by
      simp [Quaternion.normSq_def']; norm_num]
    have hhalf : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
    ext <;> simp [a, z, hhalf]
  have hpconj : (X - C a).eval ((X - C b).eval z * z * ((X - C b).eval z)⁻¹) = 0 := by
    rw [hconj, eval_sub, eval_X, eval_C, sub_self]
  exact ⟨by rw [eval_mul_eq_of_ne_zero _ hq0, hpconj, zero_mul], hp0, hq0, hpconj⟩

end Witnesses

end Polynomial
