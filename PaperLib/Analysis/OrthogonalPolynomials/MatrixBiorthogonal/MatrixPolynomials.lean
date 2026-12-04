module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Matrix Polynomial Operations, Hasse Derivatives, and Left-Linear Functionals

Algebraic operations on univariate matrix polynomials `Polynomial (Matrix ι ι K)` over a
commutative semiring or ring: scalar evaluation, coefficientwise transposition, Hasse derivative
compatibility (Leibniz rule, transpose commutation, scalar-shift powers), entrywise polynomial
isomorphism `polyEntry` / `ofEntryMatrix`, and left `Matrix ι ι K`-linear functionals determined
by their moment sequences.

All results are proved under standard Lean axioms.

## Main declarations

* `MatrixBiorthogonal.evalScalar`, `MatrixBiorthogonal.evalScalar_mul`,
  `MatrixBiorthogonal.evalScalar_map_scalar`: evaluation of matrix polynomials at central scalar
  matrices.
* `MatrixBiorthogonal.polyTranspose`, `MatrixBiorthogonal.polyTranspose_mul`,
  `MatrixBiorthogonal.hasseDeriv_polyTranspose`: coefficientwise matrix transposition and its
  interaction with multiplication, evaluation, and Hasse derivatives.
* `MatrixBiorthogonal.hasseDeriv_mul_C`, `MatrixBiorthogonal.hasseDeriv_mul_eq_sum_range`,
  `MatrixBiorthogonal.factorial_smul_hasseDeriv_eq_iterate_derivative`,
  `MatrixBiorthogonal.hasseDeriv_X_sub_scalar_pow`,
  `MatrixBiorthogonal.evalScalar_hasseDeriv_X_sub_scalar_pow`: Hasse derivative calculus on
  matrix polynomials.
* `MatrixBiorthogonal.polyEntry`, `MatrixBiorthogonal.ofEntryMatrix`: entrywise equivalence
  between `Polynomial (Matrix ι ι K)` and `Matrix ι ι (Polynomial K)`.
* `MatrixBiorthogonal.leftFunctionalOfMoments`, `MatrixBiorthogonal.rightMulFunctional`: left
  `Matrix ι ι K`-linear functionals on matrix polynomials and their right `Matrix ι ι K`-action.
-/

public section

noncomputable section

open Finset
open scoped Matrix

namespace MatrixBiorthogonal

/-! ### Matrix polynomial operations -/

section MatrixPolyOps

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluate a matrix polynomial `P` at a scalar `a : K` via the central scalar matrix
`Matrix.scalar ι a = a • 1`. -/
def evalScalar [CommSemiring K] (P : Polynomial (Matrix ι ι K)) (a : K) : Matrix ι ι K :=
  P.eval (Matrix.scalar ι a)

/-- Defining formula for `evalScalar`. -/
theorem evalScalar_def [CommSemiring K] (P : Polynomial (Matrix ι ι K)) (a : K) :
    evalScalar P a = P.eval (Matrix.scalar ι a) := by
  rfl

@[simp]
theorem evalScalar_zero [CommSemiring K] (a : K) :
    evalScalar (0 : Polynomial (Matrix ι ι K)) a = 0 := by
  simp [evalScalar_def]

@[simp]
theorem evalScalar_one [CommSemiring K] (a : K) :
    evalScalar (1 : Polynomial (Matrix ι ι K)) a = 1 := by
  simp [evalScalar_def]

@[simp]
theorem evalScalar_C [CommSemiring K] (A : Matrix ι ι K) (a : K) :
    evalScalar (Polynomial.C A) a = A := by
  simp [evalScalar_def]

@[simp]
theorem evalScalar_X [CommSemiring K] (a : K) :
    evalScalar (Polynomial.X : Polynomial (Matrix ι ι K)) a = Matrix.scalar ι a := by
  simp [evalScalar_def]

@[simp]
theorem evalScalar_monomial [CommSemiring K] (k : ℕ) (A : Matrix ι ι K) (a : K) :
    evalScalar (Polynomial.monomial k A) a = (a ^ k) • A := by
  rw [evalScalar_def, Polynomial.eval_monomial, ← map_pow, Matrix.scalar_apply]
  ext i j
  simp [Matrix.mul_diagonal, mul_comm]

@[simp]
theorem evalScalar_add [CommSemiring K] (P Q : Polynomial (Matrix ι ι K)) (a : K) :
    evalScalar (P + Q) a = evalScalar P a + evalScalar Q a := by
  simp [evalScalar_def]

@[simp]
theorem evalScalar_sub [CommRing K] (P Q : Polynomial (Matrix ι ι K)) (a : K) :
    evalScalar (P - Q) a = evalScalar P a - evalScalar Q a := by
  simp [evalScalar_def]

@[simp]
theorem evalScalar_neg [CommRing K] (P : Polynomial (Matrix ι ι K)) (a : K) :
    evalScalar (-P) a = -evalScalar P a := by
  simp [evalScalar_def]

/-- Scalar evaluation of a matrix polynomial as a finite sum over its support. -/
theorem evalScalar_eq_sum [CommSemiring K] (P : Polynomial (Matrix ι ι K)) (a : K) :
    evalScalar P a = ∑ k ∈ P.support, (a ^ k) • P.coeff k := by
  rw [evalScalar_def, Polynomial.eval_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [← map_pow, Matrix.scalar_apply]
  ext i j
  simp [Matrix.mul_diagonal, mul_comm]

/-- Scalar evaluation respects matrix polynomial multiplication because `Matrix.scalar ι a` is
central in `Matrix ι ι K`. -/
@[simp]
theorem evalScalar_mul [CommSemiring K] (P Q : Polynomial (Matrix ι ι K)) (a : K) :
    evalScalar (P * Q) a = evalScalar P a * evalScalar Q a := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro P₁ P₂ h₁ h₂
    rw [add_mul, evalScalar_add, evalScalar_add, add_mul, h₁, h₂]
  · intro k A
    refine Polynomial.induction_on' Q ?_ ?_
    · intro Q₁ Q₂ h₁ h₂
      rw [mul_add, evalScalar_add, evalScalar_add, mul_add, h₁, h₂]
    · intro l B
      rw [Polynomial.monomial_mul_monomial, evalScalar_monomial, evalScalar_monomial,
        evalScalar_monomial, pow_add, smul_mul_smul_comm]

@[simp]
theorem evalScalar_pow [CommSemiring K] (P : Polynomial (Matrix ι ι K)) (n : ℕ) (a : K) :
    evalScalar (P ^ n) a = evalScalar P a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, evalScalar_mul, ih]

@[simp]
theorem evalScalar_smul [CommSemiring K] (c : K) (P : Polynomial (Matrix ι ι K)) (a : K) :
    evalScalar (c • P) a = c • evalScalar P a := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro P₁ P₂ h₁ h₂
    rw [smul_add, evalScalar_add, evalScalar_add, smul_add, h₁, h₂]
  · intro k A
    rw [Polynomial.smul_monomial, evalScalar_monomial, evalScalar_monomial, smul_comm]

/-- Scalar evaluation pulls out left constant matrix factors. -/
theorem evalScalar_C_mul [CommSemiring K] (A : Matrix ι ι K) (P : Polynomial (Matrix ι ι K))
    (a : K) : evalScalar (Polynomial.C A * P) a = A * evalScalar P a := by
  simp

/-- Scalar evaluation pulls out right constant matrix factors. -/
theorem evalScalar_mul_C [CommSemiring K] (P : Polynomial (Matrix ι ι K)) (A : Matrix ι ι K)
    (a : K) : evalScalar (P * Polynomial.C A) a = evalScalar P a * A := by
  simp

/-- Scalar evaluation distributes over finite sums. -/
theorem evalScalar_sum [CommSemiring K] {α : Type*} (s : Finset α)
    (f : α → Polynomial (Matrix ι ι K)) (a : K) :
    evalScalar (∑ x ∈ s, f x) a = ∑ x ∈ s, evalScalar (f x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, evalScalar_add, ih]

@[simp]
theorem evalScalar_map_scalar [CommSemiring K] (f : Polynomial K) (a : K) :
    evalScalar (f.map (Matrix.scalar ι)) a = Matrix.scalar ι (f.eval a) := by
  rw [evalScalar_def, Polynomial.eval_map, Polynomial.eval₂_hom]

/-- Coefficientwise transpose of a matrix polynomial. -/
def polyTranspose [Semiring K] (P : Polynomial (Matrix ι ι K)) : Polynomial (Matrix ι ι K) :=
  P.sum fun k A ↦ Polynomial.monomial k Aᵀ

/-- Defining formula for `polyTranspose`. -/
theorem polyTranspose_def [Semiring K] (P : Polynomial (Matrix ι ι K)) :
    polyTranspose P = P.sum fun k A ↦ Polynomial.monomial k Aᵀ := by
  rfl

@[simp]
theorem coeff_polyTranspose [Semiring K] (P : Polynomial (Matrix ι ι K)) (k : ℕ) :
    (polyTranspose P).coeff k = (P.coeff k)ᵀ := by
  rw [polyTranspose_def, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [Polynomial.coeff_monomial, hbk]
    · intro h
      exact (h hk).elim
  · rw [Finset.sum_eq_zero]
    · simp [Polynomial.notMem_support_iff.mp hk]
    · intro b hb
      have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
      simp [Polynomial.coeff_monomial, hbk]

@[simp]
theorem polyTranspose_zero [Semiring K] :
    polyTranspose (0 : Polynomial (Matrix ι ι K)) = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  simp

@[simp]
theorem polyTranspose_one [Semiring K] :
    polyTranspose (1 : Polynomial (Matrix ι ι K)) = 1 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_polyTranspose, Polynomial.coeff_one]
  split_ifs <;> simp

@[simp]
theorem polyTranspose_C [Semiring K] (A : Matrix ι ι K) :
    polyTranspose (Polynomial.C A) = Polynomial.C Aᵀ := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_polyTranspose, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

@[simp]
theorem polyTranspose_X [Semiring K] :
    polyTranspose (Polynomial.X : Polynomial (Matrix ι ι K)) = Polynomial.X := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_polyTranspose, Polynomial.coeff_X]
  split_ifs <;> simp

@[simp]
theorem polyTranspose_monomial [Semiring K] (k : ℕ) (A : Matrix ι ι K) :
    polyTranspose (Polynomial.monomial k A) = Polynomial.monomial k Aᵀ := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  rw [coeff_polyTranspose, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

@[simp]
theorem polyTranspose_add [Semiring K] (P Q : Polynomial (Matrix ι ι K)) :
    polyTranspose (P + Q) = polyTranspose P + polyTranspose Q := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  simp

@[simp]
theorem polyTranspose_sub [Ring K] (P Q : Polynomial (Matrix ι ι K)) :
    polyTranspose (P - Q) = polyTranspose P - polyTranspose Q := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  simp

@[simp]
theorem polyTranspose_neg [Ring K] (P : Polynomial (Matrix ι ι K)) :
    polyTranspose (-P) = -polyTranspose P := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  simp

@[simp]
theorem polyTranspose_smul [CommSemiring K] (c : K) (P : Polynomial (Matrix ι ι K)) :
    polyTranspose (c • P) = c • polyTranspose P := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  simp

@[simp]
theorem polyTranspose_polyTranspose [Semiring K] (P : Polynomial (Matrix ι ι K)) :
    polyTranspose (polyTranspose P) = P := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  simp

/-- Coefficientwise transpose reverses multiplication of matrix polynomials. -/
@[simp]
theorem polyTranspose_mul [CommSemiring K] (P Q : Polynomial (Matrix ι ι K)) :
    polyTranspose (P * Q) = polyTranspose Q * polyTranspose P := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  rw [coeff_polyTranspose, Polynomial.coeff_mul, Polynomial.coeff_mul, Matrix.transpose_sum]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Matrix.transpose_mul]

@[simp]
theorem polyTranspose_pow [CommSemiring K] (P : Polynomial (Matrix ι ι K)) (n : ℕ) :
    polyTranspose (P ^ n) = polyTranspose P ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ', polyTranspose_mul, ih]

/-- Coefficientwise transpose distributes over finite sums. -/
theorem polyTranspose_sum [Semiring K] {α : Type*} (s : Finset α)
    (f : α → Polynomial (Matrix ι ι K)) :
    polyTranspose (∑ x ∈ s, f x) = ∑ x ∈ s, polyTranspose (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, polyTranspose_add, ih]

@[simp]
theorem evalScalar_polyTranspose [CommSemiring K] (P : Polynomial (Matrix ι ι K)) (a : K) :
    evalScalar (polyTranspose P) a = (evalScalar P a)ᵀ := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro P₁ P₂ h₁ h₂
    rw [polyTranspose_add, evalScalar_add, evalScalar_add, Matrix.transpose_add, h₁, h₂]
  · intro k A
    rw [polyTranspose_monomial, evalScalar_monomial, evalScalar_monomial, Matrix.transpose_smul]

@[simp]
theorem support_polyTranspose [Semiring K] (P : Polynomial (Matrix ι ι K)) :
    (polyTranspose P).support = P.support := by
  ext k
  simp only [Polynomial.mem_support_iff, coeff_polyTranspose, ne_eq]
  exact ⟨fun h h0 ↦ h (by simp [h0]), fun h h0 ↦ h (by
    have := congrArg Matrix.transpose h0
    simpa using this)⟩

@[simp]
theorem natDegree_polyTranspose [Semiring K] (P : Polynomial (Matrix ι ι K)) :
    (polyTranspose P).natDegree = P.natDegree := by
  classical
  simp only [Polynomial.natDegree, Polynomial.degree, support_polyTranspose]

/-- Hasse differentiation commutes with coefficientwise transposition of matrix polynomials. -/
theorem hasseDeriv_polyTranspose [Semiring K] (m : ℕ) (P : Polynomial (Matrix ι ι K)) :
    Polynomial.hasseDeriv m (polyTranspose P) = polyTranspose (Polynomial.hasseDeriv m P) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  rw [Polynomial.hasseDeriv_coeff, coeff_polyTranspose, coeff_polyTranspose,
    Polynomial.hasseDeriv_coeff, ← nsmul_eq_mul, ← nsmul_eq_mul, Matrix.transpose_smul]

/-- Hasse differentiation is right `Matrix ι ι K`-linear. -/
theorem hasseDeriv_mul_C [Semiring K] (m : ℕ) (P : Polynomial (Matrix ι ι K))
    (A : Matrix ι ι K) :
    Polynomial.hasseDeriv m (P * Polynomial.C A) =
      Polynomial.hasseDeriv m P * Polynomial.C A := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  simp only [Polynomial.hasseDeriv_coeff, Polynomial.coeff_mul_C, mul_assoc]

/-- Leibniz rule for Hasse derivatives written as a sum over `Finset.range (m + 1)`. -/
theorem hasseDeriv_mul_eq_sum_range [Semiring K] (m : ℕ)
    (P Q : Polynomial (Matrix ι ι K)) :
    Polynomial.hasseDeriv m (P * Q) =
      ∑ r ∈ Finset.range (m + 1),
        Polynomial.hasseDeriv r P * Polynomial.hasseDeriv (m - r) Q := by
  rw [Polynomial.hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ Polynomial.hasseDeriv a P * Polynomial.hasseDeriv b Q)]

/-- Relation between the `m`-th Hasse derivative and the `m`-fold formal derivative on matrix
polynomials. -/
theorem factorial_smul_hasseDeriv_eq_iterate_derivative [CommSemiring K] (m : ℕ)
    (P : Polynomial (Matrix ι ι K)) :
    (m.factorial : K) • Polynomial.hasseDeriv m P = Polynomial.derivative^[m] P := by
  have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := Matrix ι ι K) m) P
  rw [LinearMap.smul_apply] at h
  rw [Nat.cast_smul_eq_nsmul K m.factorial, h]

/-- Hasse derivative of `(X - a I)^κ` over `Matrix ι ι K`. -/
theorem hasseDeriv_X_sub_scalar_pow [CommRing K] (m κ : ℕ) (a : K) :
    Polynomial.hasseDeriv m ((Polynomial.X - Polynomial.C (Matrix.scalar ι a)) ^ κ) =
      (κ.choose m : K) •
        (Polynomial.X - Polynomial.C (Matrix.scalar ι a)) ^ (κ - m) := by
  induction κ generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      rw [pow_zero, Polynomial.hasseDeriv_apply_one (m + 1) (Nat.succ_pos m),
        Nat.choose_zero_succ, Nat.cast_zero, zero_smul]
  | succ κ ih =>
    rw [pow_succ, Polynomial.hasseDeriv_mul]
    have hX : ∀ r, Polynomial.hasseDeriv r (Polynomial.X - Polynomial.C (Matrix.scalar ι a)) =
        if r = 0 then Polynomial.X - Polynomial.C (Matrix.scalar ι a)
        else if r = 1 then 1 else 0 := by
      intro r
      match r with
      | 0 => simp
      | 1 => simp
      | r + 2 =>
        rw [map_sub, Polynomial.hasseDeriv_X (r + 2) (by omega),
          Polynomial.hasseDeriv_C (r + 2) _ (by omega), sub_zero]
        simp
    cases m with
    | zero =>
      simp [pow_succ]
    | succ m =>
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hrest :
          ∑ x ∈ Finset.range m,
            Polynomial.hasseDeriv x ((Polynomial.X - Polynomial.C (Matrix.scalar ι a)) ^ κ) *
              Polynomial.hasseDeriv (m + 1 - x)
                (Polynomial.X - Polynomial.C (Matrix.scalar ι a)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hgt : 1 < m + 1 - x := by
          have := Finset.mem_range.mp hx
          omega
        rw [hX, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), mul_zero]
      rw [hrest, zero_add, hX, hX]
      simp only [Nat.sub_self, ↓reduceIte, show m + 1 - m = 1 by omega, one_ne_zero, mul_one]
      rw [ih (m + 1), ih m, smul_mul_assoc, ← pow_succ]
      by_cases hmk : m + 1 ≤ κ
      · have hsub : κ - m = κ - (m + 1) + 1 := by omega
        rw [← hsub, Nat.choose_succ_succ, Nat.cast_add, add_smul,
          show κ + 1 - (m + 1) = κ - m by omega, add_comm]
      · have h1 : κ.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h1, Nat.cast_zero, zero_smul, add_zero, Nat.choose_succ_succ, h1, add_zero,
          show κ + 1 - (m + 1) = κ - m by omega]

/-- Scalar evaluation of the `m`-th Hasse derivative of `(X - a I)^κ` at `a`. -/
theorem evalScalar_hasseDeriv_X_sub_scalar_pow [CommRing K] (m κ : ℕ) (a : K) :
    evalScalar
      (Polynomial.hasseDeriv m ((Polynomial.X - Polynomial.C (Matrix.scalar ι a)) ^ κ)) a =
      if m = κ then 1 else 0 := by
  rw [hasseDeriv_X_sub_scalar_pow, evalScalar_smul, evalScalar_pow, evalScalar_sub,
    evalScalar_X, evalScalar_C, sub_self]
  by_cases hm : m = κ
  · subst hm
    simp
  · by_cases hlt : m < κ
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim), zero_pow (by omega), smul_zero]
    · have hgt : κ < m := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim), Nat.choose_eq_zero_of_lt hgt,
        Nat.cast_zero, zero_smul]

/-- Vanishing of Hasse derivatives of order `< κ` at `a` for right multiples of `(X - a I)^κ`. -/
theorem evalScalar_hasseDeriv_mul_X_sub_scalar_pow_of_lt [CommRing K] {m κ : ℕ} (hm : m < κ)
    (P : Polynomial (Matrix ι ι K)) (a : K) :
    evalScalar
      (Polynomial.hasseDeriv m (P * (Polynomial.X - Polynomial.C (Matrix.scalar ι a)) ^ κ)) a =
      0 := by
  rw [hasseDeriv_mul_eq_sum_range, evalScalar_sum]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [evalScalar_mul, evalScalar_hasseDeriv_X_sub_scalar_pow,
    ite_eq_right_iff.mpr (by have := Finset.mem_range.mp hr; omega), mul_zero]

/-- Vanishing of Hasse derivatives of order `< κ` at `a` for left multiples of `(X - a I)^κ`. -/
theorem evalScalar_hasseDeriv_X_sub_scalar_pow_mul_of_lt [CommRing K] {m κ : ℕ} (hm : m < κ)
    (P : Polynomial (Matrix ι ι K)) (a : K) :
    evalScalar
      (Polynomial.hasseDeriv m ((Polynomial.X - Polynomial.C (Matrix.scalar ι a)) ^ κ * P)) a =
      0 := by
  rw [hasseDeriv_mul_eq_sum_range, evalScalar_sum]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [evalScalar_mul, evalScalar_hasseDeriv_X_sub_scalar_pow,
    ite_eq_right_iff.mpr (by have := Finset.mem_range.mp hr; omega), zero_mul]

/-- The `(i, j)` scalar polynomial entry of a matrix polynomial `P`. -/
def polyEntry [Semiring K] (P : Polynomial (Matrix ι ι K)) (i j : ι) : Polynomial K :=
  P.sum fun k A ↦ Polynomial.monomial k (A i j)

/-- Defining formula for `polyEntry`. -/
theorem polyEntry_def [Semiring K] (P : Polynomial (Matrix ι ι K)) (i j : ι) :
    polyEntry P i j = P.sum fun k A ↦ Polynomial.monomial k (A i j) := by
  rfl

@[simp]
theorem coeff_polyEntry [Semiring K] (P : Polynomial (Matrix ι ι K)) (i j : ι) (k : ℕ) :
    (polyEntry P i j).coeff k = P.coeff k i j := by
  rw [polyEntry_def, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [Polynomial.coeff_monomial, hbk]
    · intro h
      exact (h hk).elim
  · rw [Finset.sum_eq_zero]
    · simp [Polynomial.notMem_support_iff.mp hk]
    · intro b hb
      have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
      simp [Polynomial.coeff_monomial, hbk]

@[simp]
theorem polyEntry_zero [Semiring K] (i j : ι) :
    polyEntry (0 : Polynomial (Matrix ι ι K)) i j = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  simp

@[simp]
theorem polyEntry_one [Semiring K] (i j : ι) :
    polyEntry (1 : Polynomial (Matrix ι ι K)) i j = if i = j then 1 else 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_polyEntry, Polynomial.coeff_one]
  split_ifs with hk hij
  · subst hk; simp [Matrix.one_apply, hij]
  · simp [hij]
  · simp [Polynomial.coeff_one, hk]
  · simp

@[simp]
theorem polyEntry_C [Semiring K] (A : Matrix ι ι K) (i j : ι) :
    polyEntry (Polynomial.C A) i j = Polynomial.C (A i j) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_polyEntry, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

@[simp]
theorem polyEntry_X [Semiring K] (i j : ι) :
    polyEntry (Polynomial.X : Polynomial (Matrix ι ι K)) i j =
      if i = j then Polynomial.X else 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_polyEntry, Polynomial.coeff_X]
  split_ifs with hk hij
  · subst hk; simp [Matrix.one_apply, hij]
  · simp [hij]
  · simp [Polynomial.coeff_X, hk]
  · simp

@[simp]
theorem polyEntry_monomial [Semiring K] (k : ℕ) (A : Matrix ι ι K) (i j : ι) :
    polyEntry (Polynomial.monomial k A) i j = Polynomial.monomial k (A i j) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  rw [coeff_polyEntry, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

@[simp]
theorem polyEntry_add [Semiring K] (P Q : Polynomial (Matrix ι ι K)) (i j : ι) :
    polyEntry (P + Q) i j = polyEntry P i j + polyEntry Q i j := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  simp

@[simp]
theorem polyEntry_sub [Ring K] (P Q : Polynomial (Matrix ι ι K)) (i j : ι) :
    polyEntry (P - Q) i j = polyEntry P i j - polyEntry Q i j := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  simp

@[simp]
theorem polyEntry_neg [Ring K] (P : Polynomial (Matrix ι ι K)) (i j : ι) :
    polyEntry (-P) i j = -polyEntry P i j := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  simp

@[simp]
theorem polyEntry_smul [CommSemiring K] (c : K) (P : Polynomial (Matrix ι ι K)) (i j : ι) :
    polyEntry (c • P) i j = c • polyEntry P i j := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  simp

@[simp]
theorem polyEntry_polyTranspose [Semiring K] (P : Polynomial (Matrix ι ι K)) (i j : ι) :
    polyEntry (polyTranspose P) i j = polyEntry P j i := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  simp

/-- Matrix polynomial multiplication corresponds entrywise to matrix multiplication of scalar
polynomial entries. -/
theorem polyEntry_mul [Semiring K] (P Q : Polynomial (Matrix ι ι K)) (i j : ι) :
    polyEntry (P * Q) i j = ∑ a : ι, polyEntry P i a * polyEntry Q a j := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_polyEntry, Polynomial.coeff_mul, Matrix.sum_apply, Polynomial.finsetSum_coeff]
  simp_rw [Matrix.mul_apply, Polynomial.coeff_mul, coeff_polyEntry]
  rw [Finset.sum_comm]

@[simp]
theorem eval_polyEntry [CommSemiring K] (P : Polynomial (Matrix ι ι K)) (i j : ι) (a : K) :
    (polyEntry P i j).eval a = evalScalar P a i j := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro P₁ P₂ h₁ h₂
    rw [polyEntry_add, Polynomial.eval_add, evalScalar_add, Matrix.add_apply, h₁, h₂]
  · intro k A
    rw [polyEntry_monomial, Polynomial.eval_monomial, evalScalar_monomial, Matrix.smul_apply,
      smul_eq_mul, mul_comm]

/-- Assemble a matrix polynomial from a matrix of scalar polynomials. -/
def ofEntryMatrix [Semiring K] (M : Matrix ι ι (Polynomial K)) : Polynomial (Matrix ι ι K) :=
  ∑ k ∈ Finset.univ.biUnion (fun p : ι × ι ↦ (M p.1 p.2).support),
    Polynomial.monomial k (Matrix.of fun i j ↦ (M i j).coeff k)

/-- Defining formula for `ofEntryMatrix`. -/
theorem ofEntryMatrix_def [Semiring K] (M : Matrix ι ι (Polynomial K)) :
    ofEntryMatrix M =
      ∑ k ∈ Finset.univ.biUnion (fun p : ι × ι ↦ (M p.1 p.2).support),
        Polynomial.monomial k (Matrix.of fun i j ↦ (M i j).coeff k) := by
  rfl

@[simp]
theorem coeff_ofEntryMatrix [Semiring K] (M : Matrix ι ι (Polynomial K)) (k : ℕ) (i j : ι) :
    (ofEntryMatrix M).coeff k i j = (M i j).coeff k := by
  rw [ofEntryMatrix_def, Polynomial.finsetSum_coeff, Matrix.sum_apply]
  by_cases hk : k ∈ Finset.univ.biUnion (fun p : ι × ι ↦ (M p.1 p.2).support)
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [Polynomial.coeff_monomial, hbk]
    · intro h
      exact (h hk).elim
  · rw [Finset.sum_eq_zero]
    · symm
      by_contra hne
      exact hk (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
        Polynomial.mem_support_iff.mpr hne⟩)
    · intro b hb
      have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
      simp [Polynomial.coeff_monomial, hbk]

@[simp]
theorem polyEntry_ofEntryMatrix [Semiring K] (M : Matrix ι ι (Polynomial K)) (i j : ι) :
    polyEntry (ofEntryMatrix M) i j = M i j := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  simp

@[simp]
theorem ofEntryMatrix_polyEntry [Semiring K] (P : Polynomial (Matrix ι ι K)) :
    ofEntryMatrix (Matrix.of fun i j ↦ polyEntry P i j) = P := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  ext i j
  simp

end MatrixPolyOps

/-! ### Left-linear matrix functionals -/

section LeftFunctionals

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring K]

/-- Construct a left `Matrix ι ι K`-linear functional on `Polynomial (Matrix ι ι K)` from its
sequence of matrix moments `m k = β (monomial k 1)`. -/
def leftFunctionalOfMoments (m : ℕ → Matrix ι ι K) :
    Polynomial (Matrix ι ι K) →ₗ[Matrix ι ι K] Matrix ι ι K where
  toFun P := ∑ k ∈ P.support, P.coeff k * m k
  map_add' P Q := by
    classical
    have hsub₁ : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
    have hsub₂ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
    have hsub₃ : (P + Q).support ⊆ P.support ∪ Q.support := Polynomial.support_add
    rw [Finset.sum_subset hsub₃ (fun k _ hk ↦ by
          rw [Polynomial.notMem_support_iff.mp hk, zero_mul]),
      Finset.sum_subset hsub₁ (fun k _ hk ↦ by
          rw [Polynomial.notMem_support_iff.mp hk, zero_mul]),
      Finset.sum_subset hsub₂ (fun k _ hk ↦ by
          rw [Polynomial.notMem_support_iff.mp hk, zero_mul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_add, add_mul]
  map_smul' A P := by
    classical
    have hsub : (A • P).support ⊆ P.support := by
      intro k hk
      rw [Polynomial.mem_support_iff] at hk ⊢
      intro h0
      apply hk
      simp [h0]
    rw [Finset.sum_subset hsub (fun k _ hk ↦ by
          rw [Polynomial.notMem_support_iff.mp hk, zero_mul]),
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc]

/-- Evaluation formula for `leftFunctionalOfMoments`. -/
theorem leftFunctionalOfMoments_apply (m : ℕ → Matrix ι ι K) (P : Polynomial (Matrix ι ι K)) :
    leftFunctionalOfMoments m P = ∑ k ∈ P.support, P.coeff k * m k := by
  rfl

@[simp]
theorem leftFunctionalOfMoments_monomial (m : ℕ → Matrix ι ι K) (k : ℕ) (A : Matrix ι ι K) :
    leftFunctionalOfMoments m (Polynomial.monomial k A) = A * m k := by
  classical
  rw [leftFunctionalOfMoments_apply]
  by_cases hA : A = 0
  · subst hA
    simp
  · rw [Polynomial.support_monomial k hA, Finset.sum_singleton, Polynomial.coeff_monomial_same]

/-- Every left `Matrix ι ι K`-linear functional is determined by its values on basis monomials. -/
theorem leftFunctional_eq_sum
    (β : Polynomial (Matrix ι ι K) →ₗ[Matrix ι ι K] Matrix ι ι K)
    (P : Polynomial (Matrix ι ι K)) :
    β P = ∑ k ∈ P.support, P.coeff k * β (Polynomial.monomial k 1) := by
  conv_lhs => rw [P.as_sum_support]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmon : Polynomial.monomial k (P.coeff k) = P.coeff k • Polynomial.monomial k 1 := by
    rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, LinearMap.map_smul, smul_eq_mul]

/-- Two left `Matrix ι ι K`-linear functionals agreeing on all basis monomials are equal. -/
theorem leftFunctional_ext
    {β₁ β₂ : Polynomial (Matrix ι ι K) →ₗ[Matrix ι ι K] Matrix ι ι K}
    (h : ∀ k, β₁ (Polynomial.monomial k 1) = β₂ (Polynomial.monomial k 1)) :
    β₁ = β₂ := by
  refine LinearMap.ext fun P ↦ ?_
  rw [leftFunctional_eq_sum β₁, leftFunctional_eq_sum β₂]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h k]

/-- Right multiplication action `(β * C)(P) = β(P) * C` on left-linear matrix functionals. -/
def rightMulFunctional
    (β : Polynomial (Matrix ι ι K) →ₗ[Matrix ι ι K] Matrix ι ι K)
    (C : Matrix ι ι K) :
    Polynomial (Matrix ι ι K) →ₗ[Matrix ι ι K] Matrix ι ι K where
  toFun P := β P * C
  map_add' P Q := by rw [map_add, add_mul]
  map_smul' A P := by rw [LinearMap.map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

@[simp]
theorem rightMulFunctional_apply
    (β : Polynomial (Matrix ι ι K) →ₗ[Matrix ι ι K] Matrix ι ι K)
    (C : Matrix ι ι K) (P : Polynomial (Matrix ι ι K)) :
    rightMulFunctional β C P = β P * C := by
  rfl

@[simp]
theorem rightMulFunctional_one
    (β : Polynomial (Matrix ι ι K) →ₗ[Matrix ι ι K] Matrix ι ι K) :
    rightMulFunctional β 1 = β := by
  refine LinearMap.ext fun P ↦ ?_
  simp

@[simp]
theorem rightMulFunctional_zero
    (β : Polynomial (Matrix ι ι K) →ₗ[Matrix ι ι K] Matrix ι ι K) :
    rightMulFunctional β 0 = 0 := by
  refine LinearMap.ext fun P ↦ ?_
  simp

theorem rightMulFunctional_mul
    (β : Polynomial (Matrix ι ι K) →ₗ[Matrix ι ι K] Matrix ι ι K)
    (C₁ C₂ : Matrix ι ι K) :
    rightMulFunctional (rightMulFunctional β C₁) C₂ = rightMulFunctional β (C₁ * C₂) := by
  refine LinearMap.ext fun P ↦ ?_
  simp [mul_assoc]

theorem rightMulFunctional_add
    (β : Polynomial (Matrix ι ι K) →ₗ[Matrix ι ι K] Matrix ι ι K)
    (C₁ C₂ : Matrix ι ι K) :
    rightMulFunctional β (C₁ + C₂) = rightMulFunctional β C₁ + rightMulFunctional β C₂ := by
  refine LinearMap.ext fun P ↦ ?_
  simp [mul_add]

end LeftFunctionals

end MatrixBiorthogonal
