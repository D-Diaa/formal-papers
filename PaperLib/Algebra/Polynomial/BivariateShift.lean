module

public import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Bivariate Polynomials, Variable Shifts, Geometric Factors, and Root-Cone Linear Forms

This module develops shared infrastructure for iterated bivariate polynomial rings
`R[X][Y] ≃ₐ[R] MvPolynomial (Fin 2) R` over commutative semirings, building on
`Polynomial.evalEval`,
`Polynomial.evalEvalRingHom`, and `Polynomial.Bivariate`:
univariate and bivariate coefficient nonnegativity over ordered semirings and ordered rings,
diagonal and partial evaluation ring homomorphisms, variable-shift ring homomorphisms, shifted
geometric series factor polynomials and telescoping identities, and additive linear functional
evaluation on finite `ℕ`-cone combinations.

## Main declarations

* `Polynomial.HasNonnegCoeffs`, `Polynomial.Bivariate.HasBivarNonnegCoeffs`: univariate and
  bivariate coefficient nonnegativity over partially ordered semirings.
* `Polynomial.Bivariate.bivarX`, `Polynomial.Bivariate.embedY`: inner coordinate generator
  `C X : R[X][Y]` and outer variable-embedding ring homomorphism `R[X] →+* R[X][Y]`
  (complementing `Polynomial.C` and `Y`).
* `Polynomial.Bivariate.evalBivarXRingHom`, `Polynomial.Bivariate.evalBivarYRingHom`,
  `Polynomial.Bivariate.diagPoly`: bundled partial and diagonal evaluation ring homomorphisms on
  `R[X][Y]` complementing `Polynomial.evalEvalRingHom`.
* `Polynomial.shiftPolyRingHom`, `Polynomial.Bivariate.shiftBivarRingHom`: univariate and bivariate
  polynomial shift ring homomorphisms `X ↦ X + 1` and `(X, Y) ↦ (X + 1, Y + 1)`.
* `Polynomial.shiftedGeometricFactorPoly`, `Polynomial.shiftedGeometricPartialSum`: shifted
  geometric series factor polynomials and telescoping identities.
* `AddMonoidHom.map_eq_mul_sum_of_sum_nsmul_eq`: constant additive-homomorphism evaluation on
  finite `ℕ`-combinations.
-/

@[expose] public section

open scoped Polynomial.Bivariate

namespace Polynomial

section UnivariateCoefficientNonnegativity

/-- Predicate asserting that a univariate polynomial `f : R[X]` over a partially ordered semiring
`R` has nonnegative coefficients (`∀ n : ℕ, 0 ≤ f.coeff n`). -/
def HasNonnegCoeffs {R : Type*} [Semiring R] [PartialOrder R] (f : R[X]) : Prop :=
  ∀ n : ℕ, 0 ≤ f.coeff n

/-- Unapplied unfolding equation for `Polynomial.HasNonnegCoeffs`. -/
theorem hasNonnegCoeffs_def {R : Type*} [Semiring R] [PartialOrder R] :
    HasNonnegCoeffs (R := R) = fun f ↦ ∀ n : ℕ, 0 ≤ f.coeff n :=
  rfl

/-- Unfolding characterization of `Polynomial.HasNonnegCoeffs`: `f : R[X]` has nonnegative
coefficients if and only if `0 ≤ f.coeff n` for all `n : ℕ`. -/
@[simp, grind =]
theorem hasNonnegCoeffs_iff {R : Type*} [Semiring R] [PartialOrder R] {f : R[X]} :
    f.HasNonnegCoeffs ↔ ∀ n : ℕ, 0 ≤ f.coeff n :=
  Iff.rfl

/-- Dot-notation projection extracting `0 ≤ f.coeff n` from `hf : f.HasNonnegCoeffs`. -/
theorem HasNonnegCoeffs.coeff_nonneg {R : Type*} [Semiring R] [PartialOrder R]
    {f : R[X]} (hf : f.HasNonnegCoeffs) (n : ℕ) : 0 ≤ f.coeff n :=
  hf n

/-- The zero univariate polynomial in `R[X]` over any partially ordered semiring `R` has
nonnegative coefficients. -/
theorem hasNonnegCoeffs_zero {R : Type*} [Semiring R] [PartialOrder R] :
    (0 : R[X]).HasNonnegCoeffs := fun _ ↦ by simp

/-- A constant univariate polynomial `C c : R[X]` with `0 ≤ c` over a partially ordered semiring
`R` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_C {R : Type*} [Semiring R] [PartialOrder R] {c : R} (hc : 0 ≤ c) :
    (C c).HasNonnegCoeffs := by
  intro n
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact le_rfl

/-- A monomial `monomial k c : R[X]` with `0 ≤ c` over a partially ordered semiring `R` has
nonnegative coefficients. -/
theorem hasNonnegCoeffs_monomial {R : Type*} [Semiring R] [PartialOrder R] (k : ℕ) {c : R}
    (hc : 0 ≤ c) : (monomial k c).HasNonnegCoeffs := by
  intro n
  rw [coeff_monomial, Finsupp.single_apply]
  split_ifs
  · exact hc
  · exact le_rfl

/-- The constant univariate polynomial `1 : R[X]` has nonnegative coefficients over any partially
ordered semiring `R` with `0 ≤ 1`. -/
theorem hasNonnegCoeffs_one {R : Type*} [Semiring R] [PartialOrder R] [ZeroLEOneClass R] :
    (1 : R[X]).HasNonnegCoeffs := by
  intro n
  rw [coeff_one]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Every monomial power `X ^ k : R[X]` has nonnegative coefficients over any partially ordered
semiring `R` with `0 ≤ 1`. -/
theorem hasNonnegCoeffs_X_pow {R : Type*} [Semiring R] [PartialOrder R] [ZeroLEOneClass R]
    (k : ℕ) : ((X : R[X]) ^ k).HasNonnegCoeffs := by
  rw [X_pow_eq_monomial]
  exact hasNonnegCoeffs_monomial k zero_le_one

/-- The univariate indeterminate `X : R[X]` has nonnegative coefficients over any partially
ordered semiring `R` with `0 ≤ 1`. -/
theorem hasNonnegCoeffs_X {R : Type*} [Semiring R] [PartialOrder R] [ZeroLEOneClass R] :
    (X : R[X]).HasNonnegCoeffs := by
  simpa using hasNonnegCoeffs_X_pow (R := R) 1

/-- Univariate coefficient nonnegativity is closed under addition. -/
theorem HasNonnegCoeffs.add {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {f g : R[X]} (hf : f.HasNonnegCoeffs) (hg : g.HasNonnegCoeffs) :
    (f + g).HasNonnegCoeffs := by
  intro n
  rw [coeff_add]
  exact add_nonneg (hf n) (hg n)

/-- Univariate coefficient nonnegativity is closed under natural scalar multiplication. -/
theorem HasNonnegCoeffs.nsmul {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {f : R[X]} (hf : f.HasNonnegCoeffs) (k : ℕ) :
    (k • f).HasNonnegCoeffs := by
  intro n
  rw [AddMonoidAlgebra.coeff_smul_apply]
  exact nsmul_nonneg (hf n) k

/-- Univariate coefficient nonnegativity is closed under finite sums. -/
theorem HasNonnegCoeffs.sum {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {ι : Type*} (s : Finset ι) {f : ι → R[X]}
    (hf : ∀ i ∈ s, (f i).HasNonnegCoeffs) : (∑ i ∈ s, f i).HasNonnegCoeffs := by
  intro n
  rw [finsetSum_coeff]
  exact Finset.sum_nonneg fun i hi ↦ hf i hi n

/-- Univariate coefficient nonnegativity is closed under multiplication. -/
theorem HasNonnegCoeffs.mul {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f g : R[X]} (hf : f.HasNonnegCoeffs) (hg : g.HasNonnegCoeffs) :
    (f * g).HasNonnegCoeffs := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

/-- Univariate coefficient nonnegativity is closed under natural powers. -/
theorem HasNonnegCoeffs.pow {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f : R[X]} (hf : f.HasNonnegCoeffs) (k : ℕ) :
    (f ^ k).HasNonnegCoeffs := by
  induction k with
  | zero => exact hasNonnegCoeffs_one
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul hf

/-- Any univariate polynomial with nonnegative coefficients over an ordered semiring evaluates to a
nonnegative element on inputs `0 ≤ x`. -/
theorem HasNonnegCoeffs.eval_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f : R[X]} (hf : f.HasNonnegCoeffs) {x : R} (hx : 0 ≤ x) :
    0 ≤ f.eval x := by
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hf i) (pow_nonneg hx i)

/-- Univariate coefficient nonnegativity is closed under polynomial composition. -/
theorem HasNonnegCoeffs.comp {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f g : R[X]} (hf : f.HasNonnegCoeffs) (hg : g.HasNonnegCoeffs) :
    (f.comp g).HasNonnegCoeffs := by
  rw [Polynomial.comp, eval₂_eq_sum_range]
  exact HasNonnegCoeffs.sum _ fun i _ ↦ (hasNonnegCoeffs_C (hf i)).mul (hg.pow i)

/-- Univariate coefficient nonnegativity is closed under scaling by a nonnegative integer. -/
theorem HasNonnegCoeffs.zsmul_of_nonneg {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    {f : R[X]} (hf : f.HasNonnegCoeffs) {c : ℤ} (hc : 0 ≤ c) :
    (c • f).HasNonnegCoeffs := by
  intro n
  rw [AddMonoidAlgebra.coeff_smul_apply]
  exact zsmul_nonneg (hf n) hc

/-- Over any ordered semiring `R` with `0 ≤ 1`, the linear polynomial `X + 1 : R[X]` has
nonnegative coefficients. -/
theorem hasNonnegCoeffs_X_add_one {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] : (X + 1 : R[X]).HasNonnegCoeffs :=
  hasNonnegCoeffs_X.add hasNonnegCoeffs_one

/-- Non-vacuity witness: over any nontrivial ordered semiring `R`, there exists a degree-`1`
univariate polynomial in `R[X]` satisfying `Polynomial.HasNonnegCoeffs`. -/
theorem exists_hasNonnegCoeffs {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] [Nontrivial R] :
    ∃ f : R[X], f.natDegree = 1 ∧ f.HasNonnegCoeffs :=
  ⟨X + 1, by simp, hasNonnegCoeffs_X_add_one⟩

/-- Over any nontrivial ordered ring `R`, the constant univariate polynomial `C (-1) : R[X]` does
not have nonnegative coefficients. -/
theorem not_hasNonnegCoeffs_C_neg_one {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [Nontrivial R] : ¬ (C (-1 : R)).HasNonnegCoeffs := by
  intro h
  have h0 : (0 : R) ≤ -1 := by simpa using h 0
  have h1 : (1 : R) ≤ 0 := by simpa using add_le_add_right h0 1
  exact one_ne_zero (le_antisymm h1 zero_le_one)

/-- Negative non-tautology witness: over any nontrivial ordered ring `R`, not every polynomial in
`R[X]` satisfies `Polynomial.HasNonnegCoeffs`. -/
theorem exists_not_hasNonnegCoeffs {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [Nontrivial R] : ∃ f : R[X], ¬ f.HasNonnegCoeffs :=
  ⟨C (-1), not_hasNonnegCoeffs_C_neg_one⟩

end UnivariateCoefficientNonnegativity

section UnivariateShiftAndGeometricFactors

/-- Univariate polynomial shift ring homomorphism `f(X) ↦ f(X + 1)` on `R[X]`. -/
noncomputable def shiftPolyRingHom {R : Type*} [CommSemiring R] : R[X] →+* R[X] :=
  eval₂RingHom C (X + 1)

/-- Unapplied unfolding equation for `Polynomial.shiftPolyRingHom`. -/
theorem shiftPolyRingHom_def {R : Type*} [CommSemiring R] :
    (shiftPolyRingHom : R[X] →+* R[X]) = eval₂RingHom C (X + 1) :=
  rfl

/-- Applying `Polynomial.shiftPolyRingHom` to `f : R[X]` composes `f` with `X + 1`. -/
theorem shiftPolyRingHom_apply {R : Type*} [CommSemiring R] (f : R[X]) :
    shiftPolyRingHom f = f.comp (X + 1) :=
  rfl

/-- `Polynomial.shiftPolyRingHom` fixes constant polynomials `C c`. -/
@[simp, grind =]
theorem shiftPolyRingHom_C {R : Type*} [CommSemiring R] (c : R) :
    shiftPolyRingHom (C c) = C c := by
  simp [shiftPolyRingHom]

/-- `Polynomial.shiftPolyRingHom` maps `X` to `X + 1`. -/
@[simp, grind =]
theorem shiftPolyRingHom_X {R : Type*} [CommSemiring R] :
    shiftPolyRingHom (X : R[X]) = X + 1 := by
  simp [shiftPolyRingHom]

/-- Evaluating the shifted univariate polynomial `shiftPolyRingHom f` at `x : R` equals
`f.eval (x + 1)`. -/
@[simp, grind =]
theorem eval_shiftPolyRingHom {R : Type*} [CommSemiring R] (f : R[X]) (x : R) :
    (shiftPolyRingHom f).eval x = f.eval (x + 1) := by
  rw [shiftPolyRingHom_apply, eval_comp, eval_add, eval_X, eval_one]

/-- Shifting `X ↦ X + 1` preserves coefficient nonnegativity in `R[X]` over any ordered
commutative semiring `R`. -/
theorem hasNonnegCoeffs_shiftPolyRingHom {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {f : R[X]} (hf : f.HasNonnegCoeffs) :
    (shiftPolyRingHom f).HasNonnegCoeffs := by
  rw [shiftPolyRingHom_apply]
  exact hf.comp hasNonnegCoeffs_X_add_one

/-- The `k`-th shifted geometric factor polynomial `g_k(X) ∈ R[X]`, equal to `1` at `k = 0` and
`X * (X + 1) ^ (k - 1)` for `k ≥ 1`. -/
noncomputable def shiftedGeometricFactorPoly {R : Type*} [Semiring R] : ℕ → R[X]
  | 0 => 1
  | k + 1 => X * (X + 1) ^ k

/-- At `k = 0`, `Polynomial.shiftedGeometricFactorPoly 0` equals `1`. -/
@[simp, grind =]
theorem shiftedGeometricFactorPoly_zero {R : Type*} [Semiring R] :
    (shiftedGeometricFactorPoly 0 : R[X]) = 1 :=
  rfl

/-- At `k + 1`, `Polynomial.shiftedGeometricFactorPoly (k + 1)` equals `X * (X + 1) ^ k`. -/
@[simp, grind =]
theorem shiftedGeometricFactorPoly_succ {R : Type*} [Semiring R] (k : ℕ) :
    (shiftedGeometricFactorPoly (k + 1) : R[X]) = X * (X + 1) ^ k :=
  rfl

/-- Every shifted geometric factor polynomial `shiftedGeometricFactorPoly k` over an ordered
semiring `R` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_shiftedGeometricFactorPoly {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (k : ℕ) :
    (shiftedGeometricFactorPoly k : R[X]).HasNonnegCoeffs := by
  cases k with
  | zero => exact hasNonnegCoeffs_one
  | succ m =>
    rw [shiftedGeometricFactorPoly_succ]
    exact hasNonnegCoeffs_X.mul (hasNonnegCoeffs_X_add_one.pow m)

/-- The `n`-th partial sum `∑ k ∈ Finset.range (n + 1), shiftedGeometricFactorPoly k` in `R[X]` of
the shifted geometric factor polynomials. -/
noncomputable def shiftedGeometricPartialSum {R : Type*} [Semiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), shiftedGeometricFactorPoly k

/-- Unapplied unfolding equation for `Polynomial.shiftedGeometricPartialSum`. -/
theorem shiftedGeometricPartialSum_def {R : Type*} [Semiring R] :
    (shiftedGeometricPartialSum : ℕ → R[X]) =
      fun n ↦ ∑ k ∈ Finset.range (n + 1), shiftedGeometricFactorPoly k :=
  rfl

/-- Evaluates `Polynomial.shiftedGeometricPartialSum` as the finite sum over `Finset.range (n + 1)`.
-/
@[simp, grind =]
theorem shiftedGeometricPartialSum_apply {R : Type*} [Semiring R] (n : ℕ) :
    (shiftedGeometricPartialSum n : R[X]) =
      ∑ k ∈ Finset.range (n + 1), shiftedGeometricFactorPoly k :=
  rfl

/-- Over an ordered semiring `R`, every partial sum `shiftedGeometricPartialSum n` has nonnegative
coefficients. -/
theorem hasNonnegCoeffs_shiftedGeometricPartialSum {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (n : ℕ) :
    (shiftedGeometricPartialSum n : R[X]).HasNonnegCoeffs :=
  HasNonnegCoeffs.sum _ fun k _ ↦ hasNonnegCoeffs_shiftedGeometricFactorPoly k

/-- Over any semiring `R`, the `n`-th partial sum `shiftedGeometricPartialSum n` of the shifted
geometric factor polynomials equals `(X + 1) ^ n`. -/
theorem shiftedGeometricPartialSum_eq_add_one_pow {R : Type*} [Semiring R] (n : ℕ) :
    (shiftedGeometricPartialSum n : R[X]) = (X + 1) ^ n := by
  induction n with
  | zero =>
    simp [shiftedGeometricPartialSum]
  | succ m ih =>
    rw [shiftedGeometricPartialSum_apply, Finset.sum_range_succ, ← shiftedGeometricPartialSum_apply,
      ih, shiftedGeometricFactorPoly_succ, pow_succ', add_one_mul, add_comm]

/-- Algebraic telescoping identity over any commutative ring `R` underlying the shifted geometric
factor expansion:
`(1 + ∑ j ∈ Finset.range n, p * (p + 1) ^ j * t ^ (j + 1)) * (1 - (p + 1) * t) =
(1 - t) - p * (p + 1) ^ n * t ^ (n + 1)`. -/
theorem shiftedGeometricFactor_sum_mul_one_sub_shift {R : Type*} [CommRing R] (n : ℕ)
    (p t : R[X]) :
    (1 + ∑ j ∈ Finset.range n, p * (p + 1) ^ j * t ^ (j + 1)) * (1 - (p + 1) * t) =
      (1 - t) - p * (p + 1) ^ n * t ^ (n + 1) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, add_zero, one_mul, pow_zero, pow_one, mul_one,
      add_one_mul, sub_add_eq_sub_sub, sub_right_comm]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, add_mul, ih]
    ring

end UnivariateShiftAndGeometricFactors

namespace Bivariate

section BivariateCoreAndSpecializations

variable {R : Type*} [CommSemiring R]

/-- The first coordinate generator `C X : R[X][Y]`, represented as the constant polynomial in the
outer indeterminate `Y` equal to `X : R[X]`. -/
noncomputable def bivarX : R[X][Y] := C X

/-- Unfolding equation for `Polynomial.Bivariate.bivarX`. -/
theorem bivarX_def : (bivarX : R[X][Y]) = C X := rfl

/-- The constant outer coefficient of `Polynomial.Bivariate.bivarX` is `X : R[X]`. -/
@[simp, grind =]
theorem coeff_bivarX_zero : (bivarX : R[X][Y]).coeff 0 = X := by
  simp [bivarX_def]

/-- All positive-degree outer coefficients of `Polynomial.Bivariate.bivarX` vanish. -/
@[simp, grind =]
theorem coeff_bivarX_succ (n : ℕ) : (bivarX : R[X][Y]).coeff (n + 1) = 0 := by
  simp [bivarX_def]

/-- Evaluating `Polynomial.Bivariate.bivarX` at `(x, y) : R × R` yields `x`. -/
@[simp, grind =]
theorem evalEval_bivarX (x y : R) : (bivarX : R[X][Y]).evalEval x y = x := by
  rw [bivarX_def, evalEval_C, eval_X]

/-- Evaluating `Polynomial.Bivariate.bivarX` via `Polynomial.aeval z` in an `R[X]`-algebra `S`
yields `algebraMap R[X] S X`. -/
@[simp, grind =]
theorem aeval_bivarX {S : Type*} [Semiring S] [Algebra R[X] S] (z : S) :
    aeval z (bivarX : R[X][Y]) = algebraMap R[X] S X := by
  simp [bivarX_def]

/-- Evaluating `Polynomial.Bivariate.bivarX` via `aevalAeval x y` in a commutative `R`-algebra `A`
yields `x`. -/
@[grind =]
theorem aevalAeval_bivarX {A : Type*} [CommSemiring A] [Algebra R A] (x y : A) :
    (bivarX : R[X][Y]).aevalAeval x y = x := by
  simp

/-- Swapping variables sends `Polynomial.Bivariate.bivarX` to `Y`. -/
@[simp, grind =]
theorem swap_bivarX : swap (bivarX : R[X][Y]) = Y := by
  rw [bivarX_def, swap_X]

/-- Swapping variables sends `Y : R[X][Y]` to `C X`. -/
@[simp, grind =]
theorem swap_Y_eq_bivarX : swap (Y : R[X][Y]) = C X :=
  swap_Y

/-- The outer formal derivative of `Polynomial.Bivariate.bivarX` vanishes. -/
@[simp, grind =]
theorem derivative_bivarX : Polynomial.derivative (bivarX : R[X][Y]) = 0 := by
  rw [bivarX_def, derivative_C]

/-- Under `Polynomial.Bivariate.equivMvPolynomial R`, `bivarX` maps to `MvPolynomial.X 0`. -/
@[simp, grind =]
theorem equivMvPolynomial_bivarX :
    equivMvPolynomial R (bivarX : R[X][Y]) = MvPolynomial.X 0 := by
  simp [bivarX_def]

/-- Canonical ring homomorphism `g ↦ g.map C` embedding univariate polynomials into the outer
indeterminate `Y` of `R[X][Y]` via coefficientwise scalar inclusion `C : R →+* R[X]`. -/
noncomputable def embedY : R[X] →+* R[X][Y] :=
  mapRingHom C

/-- Unapplied unfolding equation for `Polynomial.Bivariate.embedY`. -/
theorem embedY_def : (embedY : R[X] →+* R[X][Y]) = mapRingHom C := rfl

/-- Applying `Polynomial.Bivariate.embedY` maps coefficients along `Polynomial.C`. -/
theorem embedY_apply (g : R[X]) : (embedY g : R[X][Y]) = g.map C := rfl

/-- The `n`-th outer coefficient of `Polynomial.Bivariate.embedY g` is `C (g.coeff n)`. -/
@[simp, grind =]
theorem coeff_embedY (g : R[X]) (n : ℕ) : (embedY g).coeff n = C (g.coeff n) := by
  simp [embedY_def]

/-- `Polynomial.Bivariate.embedY` sends a constant polynomial `C c` to `C (C c)`. -/
@[simp, grind =]
theorem embedY_C (c : R) : embedY (C c) = C (C c) := by
  simp [embedY_def]

/-- `Polynomial.Bivariate.embedY` sends the indeterminate `X : R[X]` to `Y : R[X][Y]`. -/
@[simp, grind =]
theorem embedY_X : embedY (X : R[X]) = Y := by
  simp [embedY_def]

/-- Evaluating `Polynomial.Bivariate.embedY g` at `(x, y) : R × R` equals `g.eval y`. -/
@[simp, grind =]
theorem evalEval_embedY (x y : R) (g : R[X]) : (embedY g).evalEval x y = g.eval y := by
  rw [embedY_apply, evalEval_map_C]

/-- Swapping variables sends `C p : R[X][Y]` to `embedY p`. -/
theorem swap_C_eq_embedY (p : R[X]) : swap (C p : R[X][Y]) = embedY p := by
  rw [swap_C, embedY_apply]

/-- Swapping variables sends `embedY p : R[X][Y]` to `C p`. -/
@[simp, grind =]
theorem swap_embedY (p : R[X]) : swap (embedY p) = C p := by
  rw [← swap_C_eq_embedY, swap_swap_apply]

/-- Partial `X`-evaluation ring homomorphism `R[X][Y] →+* R[X]` sending
`F(X, Y) = ∑ m, f_m(X) Y^m` to `F(x, Y) = ∑ m, f_m(x) Y^m`. -/
noncomputable def evalBivarXRingHom (x : R) : R[X][Y] →+* R[X] :=
  mapRingHom (evalRingHom x)

/-- Unapplied unfolding equation for `Polynomial.Bivariate.evalBivarXRingHom`. -/
theorem evalBivarXRingHom_def (x : R) :
    evalBivarXRingHom x = mapRingHom (evalRingHom x) :=
  rfl

/-- Applying `Polynomial.Bivariate.evalBivarXRingHom x` maps coefficients by `evalRingHom x`. -/
theorem evalBivarXRingHom_apply (x : R) (F : R[X][Y]) :
    evalBivarXRingHom x F = F.map (evalRingHom x) :=
  rfl

/-- The `m`-th coefficient of `Polynomial.Bivariate.evalBivarXRingHom x F` is `(F.coeff m).eval x`.
-/
@[simp, grind =]
theorem coeff_evalBivarXRingHom (x : R) (F : R[X][Y]) (m : ℕ) :
    (evalBivarXRingHom x F).coeff m = (F.coeff m).eval x := by
  simp [evalBivarXRingHom_def]

/-- Partial `Y`-evaluation ring homomorphism `R[X][Y] →+* R[X]` sending
`F(X, Y) = ∑ m, f_m(X) Y^m` to `F(X, y) = ∑ m, f_m(X) y^m`. -/
noncomputable def evalBivarYRingHom (y : R) : R[X][Y] →+* R[X] :=
  evalRingHom (C y)

/-- Unapplied unfolding equation for `Polynomial.Bivariate.evalBivarYRingHom`. -/
theorem evalBivarYRingHom_def (y : R) :
    evalBivarYRingHom y = evalRingHom (C y) :=
  rfl

/-- Applying `Polynomial.Bivariate.evalBivarYRingHom y` evaluates `F` at `C y : R[X]`. -/
theorem evalBivarYRingHom_apply (y : R) (F : R[X][Y]) :
    evalBivarYRingHom y F = F.eval (C y) :=
  rfl

/-- Diagonal specialization ring homomorphism `Δ : R[X][Y] →+* R[X]` sending `F(X, Y)` to
`F(X, X)`. -/
noncomputable def diagPoly : R[X][Y] →+* R[X] :=
  evalRingHom X

/-- Unapplied unfolding equation for `Polynomial.Bivariate.diagPoly`. -/
theorem diagPoly_def : (diagPoly : R[X][Y] →+* R[X]) = evalRingHom X := rfl

/-- Applying `Polynomial.Bivariate.diagPoly` evaluates `F : R[X][Y]` at `X : R[X]`. -/
theorem diagPoly_apply (F : R[X][Y]) : diagPoly F = F.eval X := rfl

/-- Partial `X`-evaluation maps a `Y`-constant polynomial `C f` to `C (f.eval x)`. -/
@[simp, grind =]
theorem evalBivarXRingHom_C (x : R) (f : R[X]) :
    evalBivarXRingHom x (C f) = C (f.eval x) := by
  simp [evalBivarXRingHom_def]

/-- Partial `X`-evaluation maps the outer indeterminate `Y : R[X][Y]` to `X : R[X]`. -/
@[simp, grind =]
theorem evalBivarXRingHom_X (x : R) :
    evalBivarXRingHom x (Y : R[X][Y]) = X := by
  simp [evalBivarXRingHom_def]

/-- Partial `X`-evaluation is a left inverse to `Polynomial.Bivariate.embedY`. -/
@[simp, grind =]
theorem evalBivarXRingHom_embedY (x : R) (g : R[X]) :
    evalBivarXRingHom x (embedY g) = g := by
  have hcomp : (evalRingHom x).comp C = RingHom.id R := by
    ext r
    simp
  simp [embedY_def, evalBivarXRingHom_def, Polynomial.map_map, hcomp]

/-- Partial `X`-evaluation at `x` maps `Polynomial.Bivariate.bivarX` to `C x`. -/
@[simp, grind =]
theorem evalBivarXRingHom_bivarX (x : R) :
    evalBivarXRingHom x (bivarX : R[X][Y]) = C x := by
  simp [bivarX_def]

/-- Partial `X`-evaluation commutes with outer formal differentiation `Polynomial.derivative`. -/
@[simp, grind =]
theorem evalBivarXRingHom_derivative (x : R) (F : R[X][Y]) :
    evalBivarXRingHom x (Polynomial.derivative F) =
      Polynomial.derivative (evalBivarXRingHom x F) := by
  rw [evalBivarXRingHom_apply, evalBivarXRingHom_apply, derivative_map]

/-- Partial `Y`-evaluation maps a `Y`-constant polynomial `C f` to `f`. -/
@[simp, grind =]
theorem evalBivarYRingHom_C (y : R) (f : R[X]) :
    evalBivarYRingHom y (C f) = f := by
  simp [evalBivarYRingHom_def]

/-- Partial `Y`-evaluation at `y` maps the outer indeterminate `Y : R[X][Y]` to `C y`. -/
@[simp, grind =]
theorem evalBivarYRingHom_X (y : R) :
    evalBivarYRingHom y (Y : R[X][Y]) = C y := by
  simp [evalBivarYRingHom_def]

/-- Partial `Y`-evaluation at `y` maps `Polynomial.Bivariate.embedY g` to `C (g.eval y)`. -/
@[simp, grind =]
theorem evalBivarYRingHom_embedY (y : R) (g : R[X]) :
    evalBivarYRingHom y (embedY g) = C (g.eval y) := by
  induction g using Polynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add, map_add, hf₁, hf₂, eval_add, C_add]
  | monomial n a =>
    rw [embedY_apply, evalBivarYRingHom_apply, map_monomial, eval_monomial, eval_monomial,
      ← C_pow, ← C_mul]

/-- Partial `Y`-evaluation maps `Polynomial.Bivariate.bivarX` to `X : R[X]`. -/
@[simp, grind =]
theorem evalBivarYRingHom_bivarX (y : R) :
    evalBivarYRingHom y (bivarX : R[X][Y]) = X := by
  simp [bivarX_def]

/-- Evaluating `evalBivarXRingHom x F` at `y : R` equals `F.evalEval x y`. -/
@[simp, grind =]
theorem eval_evalBivarXRingHom (F : R[X][Y]) (x y : R) :
    (evalBivarXRingHom x F).eval y = F.evalEval x y :=
  map_evalRingHom_eval x y F

/-- Evaluating `evalBivarYRingHom y F` at `x : R` equals `F.evalEval x y`. -/
@[simp, grind =]
theorem eval_evalBivarYRingHom (F : R[X][Y]) (x y : R) :
    (evalBivarYRingHom y F).eval x = F.evalEval x y :=
  rfl

/-- Diagonal specialization maps a `Y`-constant polynomial `C f` to `f`. -/
@[simp, grind =]
theorem diagPoly_C (f : R[X]) : diagPoly (C f) = f := by
  simp [diagPoly_def]

/-- Diagonal specialization maps the outer indeterminate `Y : R[X][Y]` to `X : R[X]`. -/
@[simp, grind =]
theorem diagPoly_X : diagPoly (Y : R[X][Y]) = X := by
  simp [diagPoly_def]

/-- Diagonal specialization is a left inverse to `Polynomial.Bivariate.embedY`. -/
@[simp, grind =]
theorem diagPoly_embedY (g : R[X]) : diagPoly (embedY g) = g := by
  simp [embedY_def, diagPoly_def, eval_map]

/-- Diagonal specialization maps `Polynomial.Bivariate.bivarX` to `X : R[X]`. -/
@[simp, grind =]
theorem diagPoly_bivarX : diagPoly (bivarX : R[X][Y]) = X := by
  simp [bivarX_def]

/-- Evaluating the diagonal specialization `diagPoly F` at `x : R` equals `F.evalEval x x`. -/
@[simp, grind =]
theorem eval_diagPoly (F : R[X][Y]) (x : R) :
    (diagPoly F).eval x = F.evalEval x x := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    simp [diagPoly_def, evalEval, eval_monomial]

/-- Evaluating `diagPoly F` via `aeval` in an `R`-algebra `A` at `v : A` equals
`F.aevalAeval v v`. -/
@[simp, grind =]
theorem aeval_diagPoly {A : Type*} [CommSemiring A] [Algebra R A] (F : R[X][Y]) (v : A) :
    (diagPoly F).aeval v = F.aevalAeval v v := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    simp [diagPoly_def, ← C_mul_X_pow_eq_monomial]

end BivariateCoreAndSpecializations

section BivariateCoefficientNonnegativity

/-- Predicate asserting that a bivariate polynomial `F : R[X][Y]` over a partially ordered
semiring `R` has nonnegative coefficients (`∀ m n : ℕ, 0 ≤ (F.coeff m).coeff n`). -/
def HasBivarNonnegCoeffs {R : Type*} [Semiring R] [PartialOrder R] (F : R[X][Y]) : Prop :=
  ∀ m n : ℕ, 0 ≤ (F.coeff m).coeff n

/-- Unapplied unfolding equation for `Polynomial.Bivariate.HasBivarNonnegCoeffs`. -/
theorem hasBivarNonnegCoeffs_def {R : Type*} [Semiring R] [PartialOrder R] :
    HasBivarNonnegCoeffs (R := R) = fun F ↦ ∀ m n : ℕ, 0 ≤ (F.coeff m).coeff n :=
  rfl

/-- Unfolding characterization of `Polynomial.Bivariate.HasBivarNonnegCoeffs`: `F : R[X][Y]` has
nonnegative coefficients if and only if `0 ≤ (F.coeff m).coeff n` for all `m n : ℕ`. -/
@[simp, grind =]
theorem hasBivarNonnegCoeffs_iff {R : Type*} [Semiring R] [PartialOrder R] {F : R[X][Y]} :
    HasBivarNonnegCoeffs F ↔ ∀ m n : ℕ, 0 ≤ (F.coeff m).coeff n :=
  Iff.rfl

/-- Equivalence between `HasBivarNonnegCoeffs F` and univariate `HasNonnegCoeffs` on every outer
coefficient `F.coeff m`. -/
theorem hasBivarNonnegCoeffs_iff_forall_coeff {R : Type*} [Semiring R] [PartialOrder R]
    {F : R[X][Y]} :
    HasBivarNonnegCoeffs F ↔ ∀ m : ℕ, (F.coeff m).HasNonnegCoeffs :=
  Iff.rfl

/-- The zero bivariate polynomial in `R[X][Y]` over any partially ordered semiring `R` has
nonnegative coefficients. -/
theorem hasBivarNonnegCoeffs_zero {R : Type*} [Semiring R] [PartialOrder R] :
    HasBivarNonnegCoeffs (0 : R[X][Y]) := fun _ _ ↦ by simp

/-- Embedding a nonnegative-coefficient polynomial into the first indeterminate via `Polynomial.C`
preserves coefficient nonnegativity. -/
theorem hasBivarNonnegCoeffs_C {R : Type*} [Semiring R] [PartialOrder R] {f : R[X]}
    (hf : f.HasNonnegCoeffs) : HasBivarNonnegCoeffs (C f) := by
  rw [hasBivarNonnegCoeffs_iff_forall_coeff]
  intro m
  rw [coeff_C]
  split_ifs
  · exact hf
  · exact hasNonnegCoeffs_zero

/-- The constant polynomial `1 : R[X][Y]` has nonnegative coefficients over any ordered semiring
with `0 ≤ 1`. -/
theorem hasBivarNonnegCoeffs_one {R : Type*} [Semiring R] [PartialOrder R] [ZeroLEOneClass R] :
    HasBivarNonnegCoeffs (1 : R[X][Y]) := by
  rw [hasBivarNonnegCoeffs_iff_forall_coeff]
  intro m
  rw [coeff_one]
  split_ifs
  · exact hasNonnegCoeffs_one
  · exact hasNonnegCoeffs_zero

/-- The outer indeterminate `Y : R[X][Y]` has nonnegative coefficients over any ordered semiring
with `0 ≤ 1`. -/
theorem hasBivarNonnegCoeffs_X {R : Type*} [Semiring R] [PartialOrder R] [ZeroLEOneClass R] :
    HasBivarNonnegCoeffs (Y : R[X][Y]) := by
  rw [hasBivarNonnegCoeffs_iff_forall_coeff]
  intro m
  rw [coeff_X]
  split_ifs
  · exact hasNonnegCoeffs_one
  · exact hasNonnegCoeffs_zero

/-- Embedding a nonnegative-coefficient polynomial into the second indeterminate via `embedY`
preserves coefficient nonnegativity. -/
theorem hasBivarNonnegCoeffs_embedY {R : Type*} [CommSemiring R] [PartialOrder R] {g : R[X]}
    (hg : g.HasNonnegCoeffs) : HasBivarNonnegCoeffs (embedY g) := by
  rw [hasBivarNonnegCoeffs_iff_forall_coeff]
  intro m
  rw [coeff_embedY]
  exact hasNonnegCoeffs_C (hg m)

/-- The inner indeterminate `bivarX : R[X][Y]` has nonnegative coefficients over any commutative
ordered semiring with `0 ≤ 1`. -/
theorem hasBivarNonnegCoeffs_bivarX {R : Type*} [CommSemiring R] [PartialOrder R]
    [ZeroLEOneClass R] : HasBivarNonnegCoeffs (bivarX : R[X][Y]) :=
  hasBivarNonnegCoeffs_C hasNonnegCoeffs_X

/-- Bivariate coefficient nonnegativity is closed under addition. -/
theorem HasBivarNonnegCoeffs.add {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {F G : R[X][Y]} (hF : HasBivarNonnegCoeffs F) (hG : HasBivarNonnegCoeffs G) :
    HasBivarNonnegCoeffs (F + G) := by
  rw [hasBivarNonnegCoeffs_iff_forall_coeff] at hF hG ⊢
  intro m
  rw [coeff_add]
  exact (hF m).add (hG m)

/-- Bivariate coefficient nonnegativity is closed under natural scalar multiplication. -/
theorem HasBivarNonnegCoeffs.nsmul {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {F : R[X][Y]} (hF : HasBivarNonnegCoeffs F) (k : ℕ) :
    HasBivarNonnegCoeffs (k • F) := by
  rw [hasBivarNonnegCoeffs_iff_forall_coeff] at hF ⊢
  intro m
  rw [AddMonoidAlgebra.coeff_smul_apply]
  exact (hF m).nsmul k

/-- Bivariate coefficient nonnegativity is closed under finite sums. -/
theorem HasBivarNonnegCoeffs.sum {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {ι : Type*} (s : Finset ι) {f : ι → R[X][Y]}
    (hf : ∀ i ∈ s, HasBivarNonnegCoeffs (f i)) :
    HasBivarNonnegCoeffs (∑ i ∈ s, f i) := by
  rw [hasBivarNonnegCoeffs_iff_forall_coeff]
  intro m
  rw [finsetSum_coeff]
  exact HasNonnegCoeffs.sum s fun i hi ↦ hf i hi m

/-- Bivariate coefficient nonnegativity is closed under multiplication. -/
theorem HasBivarNonnegCoeffs.mul {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {F G : R[X][Y]} (hF : HasBivarNonnegCoeffs F) (hG : HasBivarNonnegCoeffs G) :
    HasBivarNonnegCoeffs (F * G) := by
  rw [hasBivarNonnegCoeffs_iff_forall_coeff] at hF hG ⊢
  intro m
  rw [coeff_mul]
  exact HasNonnegCoeffs.sum _ fun p _ ↦ (hF p.1).mul (hG p.2)

/-- Bivariate coefficient nonnegativity is closed under natural powers. -/
theorem HasBivarNonnegCoeffs.pow {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {F : R[X][Y]} (hF : HasBivarNonnegCoeffs F) (k : ℕ) :
    HasBivarNonnegCoeffs (F ^ k) := by
  induction k with
  | zero => exact hasBivarNonnegCoeffs_one
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul hF

/-- Bivariate coefficient nonnegativity is closed under scaling by a nonnegative integer. -/
theorem HasBivarNonnegCoeffs.zsmul_of_nonneg {R : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] {F : R[X][Y]} (hF : HasBivarNonnegCoeffs F) {c : ℤ}
    (hc : 0 ≤ c) : HasBivarNonnegCoeffs (c • F) := by
  rw [hasBivarNonnegCoeffs_iff_forall_coeff] at hF ⊢
  intro m
  rw [AddMonoidAlgebra.coeff_smul_apply]
  exact (hF m).zsmul_of_nonneg hc

/-- Any bivariate polynomial with nonnegative coefficients over a commutative ordered semiring
evaluates to a nonnegative element on inputs `0 ≤ x`, `0 ≤ y`. -/
theorem HasBivarNonnegCoeffs.evalEval_nonneg {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {F : R[X][Y]} (hF : HasBivarNonnegCoeffs F)
    {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ F.evalEval x y := by
  rw [← eval_evalBivarXRingHom]
  refine HasNonnegCoeffs.eval_nonneg (fun m ↦ ?_) hy
  rw [coeff_evalBivarXRingHom]
  exact HasNonnegCoeffs.eval_nonneg (hF m) hx

/-- Diagonal specialization preserves coefficient nonnegativity. -/
theorem HasBivarNonnegCoeffs.diagPoly {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {F : R[X][Y]} (hF : HasBivarNonnegCoeffs F) :
    (Bivariate.diagPoly F).HasNonnegCoeffs := by
  rw [diagPoly_apply, eval_eq_sum_range]
  exact HasNonnegCoeffs.sum _ fun i _ ↦ HasNonnegCoeffs.mul (hF i) (hasNonnegCoeffs_X_pow i)

/-- Partial `X`-specialization at any `0 ≤ x` preserves coefficient nonnegativity. -/
theorem HasBivarNonnegCoeffs.evalBivarXRingHom {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {F : R[X][Y]} (hF : HasBivarNonnegCoeffs F)
    {x : R} (hx : 0 ≤ x) :
    (Bivariate.evalBivarXRingHom x F).HasNonnegCoeffs := by
  intro m
  rw [coeff_evalBivarXRingHom]
  exact HasNonnegCoeffs.eval_nonneg (hF m) hx

/-- Partial `Y`-specialization at any `0 ≤ y` preserves coefficient nonnegativity. -/
theorem HasBivarNonnegCoeffs.evalBivarYRingHom {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {F : R[X][Y]} (hF : HasBivarNonnegCoeffs F)
    {y : R} (hy : 0 ≤ y) :
    (Bivariate.evalBivarYRingHom y F).HasNonnegCoeffs := by
  rw [evalBivarYRingHom_apply, eval_eq_sum_range]
  refine HasNonnegCoeffs.sum _ fun i _ ↦ ?_
  rw [← C_pow]
  exact HasNonnegCoeffs.mul (hF i) (hasNonnegCoeffs_C (pow_nonneg hy i))

/-- Over any nontrivial commutative semiring `R`, `bivarX + Y : R[X][Y]` has outer natural
degree `1`. -/
theorem natDegree_bivarX_add_X {R : Type*} [CommSemiring R] [Nontrivial R] :
    ((bivarX : R[X][Y]) + Y).natDegree = 1 := by
  rw [bivarX_def, add_comm]
  exact natDegree_X_add_C X

/-- Over any commutative ordered semiring `R` with `0 ≤ 1`, `bivarX + Y : R[X][Y]` has
nonnegative coefficients. -/
theorem hasBivarNonnegCoeffs_bivarX_add_X {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] :
    HasBivarNonnegCoeffs ((bivarX : R[X][Y]) + Y) :=
  hasBivarNonnegCoeffs_bivarX.add hasBivarNonnegCoeffs_X

/-- Non-vacuity witness: over any nontrivial ordered commutative semiring `R`, there exists a
degree-`1` bivariate polynomial in `R[X][Y]` satisfying
`Polynomial.Bivariate.HasBivarNonnegCoeffs`. -/
theorem exists_nontrivial_hasBivarNonnegCoeffs {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] [Nontrivial R] :
    ∃ F : R[X][Y], F.natDegree = 1 ∧ HasBivarNonnegCoeffs F :=
  ⟨bivarX + Y, natDegree_bivarX_add_X, hasBivarNonnegCoeffs_bivarX_add_X⟩

/-- Over any nontrivial ordered ring `R`, the constant bivariate polynomial `C (C (-1)) : R[X][Y]`
does not have nonnegative coefficients. -/
theorem not_hasBivarNonnegCoeffs_C_C_neg_one {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [Nontrivial R] : ¬ HasBivarNonnegCoeffs (C (C (-1 : R))) := by
  intro h
  have h00 : (0 : R) ≤ -1 := by simpa using h 0 0
  have h1 : (1 : R) ≤ 0 := by simpa using add_le_add_right h00 1
  exact one_ne_zero (le_antisymm h1 zero_le_one)

/-- Negative non-tautology witness: over any nontrivial ordered ring `R`, not every bivariate
polynomial in `R[X][Y]` satisfies `Polynomial.Bivariate.HasBivarNonnegCoeffs`. -/
theorem exists_not_hasBivarNonnegCoeffs {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [Nontrivial R] : ∃ F : R[X][Y], ¬ HasBivarNonnegCoeffs F :=
  ⟨C (C (-1)), not_hasBivarNonnegCoeffs_C_C_neg_one⟩

end BivariateCoefficientNonnegativity

section BivariateShift

/-- Bivariate polynomial shift ring homomorphism `F(X, Y) ↦ F(X + 1, Y + 1)` on `R[X][Y]`. -/
noncomputable def shiftBivarRingHom {R : Type*} [CommSemiring R] : R[X][Y] →+* R[X][Y] :=
  eval₂RingHom (C.comp shiftPolyRingHom) (Y + 1)

/-- Unapplied unfolding equation for `Polynomial.Bivariate.shiftBivarRingHom`. -/
theorem shiftBivarRingHom_def {R : Type*} [CommSemiring R] :
    (shiftBivarRingHom : R[X][Y] →+* R[X][Y]) =
      eval₂RingHom (C.comp shiftPolyRingHom) (Y + 1) :=
  rfl

/-- Applying `Polynomial.Bivariate.shiftBivarRingHom` evaluates `F` via `eval₂` along
`C.comp shiftPolyRingHom` at `Y + 1`. -/
theorem shiftBivarRingHom_apply {R : Type*} [CommSemiring R] (F : R[X][Y]) :
    shiftBivarRingHom F = F.eval₂ (C.comp shiftPolyRingHom) (Y + 1) :=
  rfl

/-- `Polynomial.Bivariate.shiftBivarRingHom` maps `C f` to `C (shiftPolyRingHom f)`. -/
@[simp, grind =]
theorem shiftBivarRingHom_C {R : Type*} [CommSemiring R] (f : R[X]) :
    shiftBivarRingHom (C f) = C (shiftPolyRingHom f) := by
  simp [shiftBivarRingHom_def]

/-- `Polynomial.Bivariate.shiftBivarRingHom` maps `Y : R[X][Y]` to `Y + 1`. -/
@[simp, grind =]
theorem shiftBivarRingHom_X {R : Type*} [CommSemiring R] :
    shiftBivarRingHom (Y : R[X][Y]) = Y + 1 := by
  simp [shiftBivarRingHom_def]

/-- `Polynomial.Bivariate.shiftBivarRingHom` maps `embedY g` to `embedY (shiftPolyRingHom g)`. -/
@[simp, grind =]
theorem shiftBivarRingHom_embedY {R : Type*} [CommSemiring R] (g : R[X]) :
    shiftBivarRingHom (embedY g) = embedY (shiftPolyRingHom g) := by
  induction g using Polynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add, map_add, hf₁, hf₂, map_add, map_add]
  | monomial n a =>
    simp [embedY_def, shiftBivarRingHom_def, shiftPolyRingHom_def, eval₂_monomial]

/-- `Polynomial.Bivariate.shiftBivarRingHom` maps `bivarX` to `bivarX + 1`. -/
@[simp, grind =]
theorem shiftBivarRingHom_bivarX {R : Type*} [CommSemiring R] :
    shiftBivarRingHom (bivarX : R[X][Y]) = bivarX + 1 := by
  simp [bivarX_def, C_add]

/-- Evaluating `shiftBivarRingHom F` at `(x, y) : R × R` equals `F.evalEval (x + 1) (y + 1)`. -/
@[simp, grind =]
theorem evalEval_shiftBivarRingHom {R : Type*} [CommSemiring R]
    (F : R[X][Y]) (x y : R) :
    (shiftBivarRingHom F).evalEval x y = F.evalEval (x + 1) (y + 1) := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, evalEval_add, hf, hg]
  | monomial n a =>
    simp [shiftBivarRingHom_def, evalEval, eval_monomial]

/-- Diagonal specialization commutes with bivariate shift:
`diagPoly (shiftBivarRingHom F) = shiftPolyRingHom (diagPoly F)`. -/
@[simp, grind =]
theorem diagPoly_shiftBivarRingHom {R : Type*} [CommSemiring R] (F : R[X][Y]) :
    diagPoly (shiftBivarRingHom F) = shiftPolyRingHom (diagPoly F) := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, hf, hg]
  | monomial n a =>
    simp [shiftBivarRingHom_def, diagPoly_def, shiftPolyRingHom_def, eval_monomial]

/-- Partial `X = 1` specialization of `shiftBivarRingHom F` equals `shiftPolyRingHom` of the
`X = 2` specialization of `F`. -/
@[simp, grind =]
theorem evalBivarXRingHom_one_shiftBivarRingHom {R : Type*} [CommSemiring R] (F : R[X][Y]) :
    evalBivarXRingHom 1 (shiftBivarRingHom F) =
      shiftPolyRingHom (evalBivarXRingHom 2 F) := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, hf, hg]
  | monomial n a =>
    have h1 : (shiftPolyRingHom a).eval 1 = a.eval 2 := by
      rw [eval_shiftPolyRingHom, one_add_one_eq_two]
    dsimp [shiftPolyRingHom] at h1
    simp [shiftBivarRingHom_def, evalBivarXRingHom_def, map_monomial, shiftPolyRingHom_def, h1]

/-- Shifting `(X, Y) ↦ (X + 1, Y + 1)` preserves coefficient nonnegativity in `R[X][Y]` over any
ordered commutative semiring `R`. -/
theorem hasBivarNonnegCoeffs_shiftBivarRingHom {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {F : R[X][Y]} (hF : HasBivarNonnegCoeffs F) :
    HasBivarNonnegCoeffs (shiftBivarRingHom F) := by
  rw [shiftBivarRingHom_apply, eval₂_eq_sum_range]
  refine HasBivarNonnegCoeffs.sum _ fun i _ ↦ ?_
  refine HasBivarNonnegCoeffs.mul ?_ ?_
  · exact hasBivarNonnegCoeffs_C (hasNonnegCoeffs_shiftPolyRingHom (hF i))
  · exact (hasBivarNonnegCoeffs_X.add hasBivarNonnegCoeffs_one).pow i

end BivariateShift

end Bivariate

end Polynomial

section RootConeLinearForms

namespace AddMonoidHom

variable {P R : Type*} [AddCommMonoid P] [CommSemiring R]

/-- For any additive homomorphism `φ : P →+ R` taking a constant value `c : R` on a finite subset
`A : Finset P`, if `γ = ∑ α ∈ A, a α • α`, then `φ γ = c * ∑ α ∈ A, (a α : R)`. -/
theorem map_eq_mul_sum_of_sum_nsmul_eq {A : Finset P} (φ : P →+ R) (c : R)
    (hφ : ∀ α ∈ A, φ α = c) (a : P → ℕ) {γ : P} (hγ : γ = ∑ α ∈ A, a α • α) :
    φ γ = c * ∑ α ∈ A, (a α : R) := by
  rw [hγ, map_sum]
  have hsum : (∑ α ∈ A, φ (a α • α)) = ∑ α ∈ A, (a α : R) * c := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [map_nsmul, hφ α hα, nsmul_eq_mul]
  rw [hsum, ← Finset.sum_mul, mul_comm]

end AddMonoidHom

end RootConeLinearForms
