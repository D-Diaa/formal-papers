module

public import PaperLib.Algebra.Polynomial.BivariateShift
public import PaperLib.Algebra.Polynomial.RealNonnegative

import PaperLib.FieldTheory.IsRealClosed.Polynomial

/-!
# One-Dimensional Pólya--Meissner Positivity for Univariate Polynomials

This module develops the one-dimensional Pólya--Meissner positivity theorem for univariate
polynomials over `ℝ` and `ℤ`, together with the surrounding positivity predicates and coefficient
positivity infrastructure on `R[X]`:

1. **Positivity on `[0, ∞)`**:
   `PaperLib.Polynomial.IsNonnegOnNonneg` and `PaperLib.Polynomial.IsPosOnNonneg` assert pointwise
   nonnegativity and strict positivity of `p : ℝ[X]` on `[0, ∞)`. We provide unfolding APIs,
   algebraic closure under addition, multiplication, powers, multiset products, and positive scalar
   scaling, automatic nonvanishing and leading-coefficient positivity
   (`PaperLib.Polynomial.IsPosOnNonneg.ne_zero`,
   `PaperLib.Polynomial.IsPosOnNonneg.leadingCoeff_pos`), bridges from global positivity
   (`PaperLib.Polynomial.IsPosRealPoly.isPosOnNonneg`), and explicit positive and negative
   witnesses.
2. **Coefficient Positivity up to Degree `N`**:
   `PaperLib.Polynomial.HasPosCoeffsUpTo` asserts `∀ k ≤ N, 0 < p.coeff k` over any partially
   ordered semiring `R`. We establish unfolding APIs, degree-bounded implication to
   `Polynomial.HasNonnegCoeffs`, preservation under multiplication by `1 + X`
   (`PaperLib.Polynomial.hasPosCoeffsUpTo_one_add_X_mul`), and multiplicative persistence under
   products of nonnegative-coefficient polynomials (`PaperLib.Polynomial.hasPosCoeffsUpTo_mul`).
3. **One-Dimensional Pólya--Meissner Theorem**:
   Every real polynomial `p : ℝ[X]` strictly positive on `[0, ∞)` admits a threshold `M₀ : ℕ` such
   that for all `M ≥ M₀`, the product `(1 + X) ^ M * p` has nonnegative coefficients everywhere and
   strictly positive coefficients in every degree `k ≤ M + p.natDegree`
   (`PaperLib.Polynomial.exists_polya_pos_coeffs`). We also deduce the even-exponent variant
   (`PaperLib.Polynomial.exists_polya_even_pow`) and the integer-polynomial variant
   (`PaperLib.Polynomial.exists_polya_int_even_pow`), together with explicit witnesses showing
   sharpness (`X ^ 2 - X + 1` succeeds at `M = 3`, `(X - 1) ^ 2` fails for every `M`, and
   `X ^ 2 - 3 * X + 1` fails `PaperLib.Polynomial.IsPosOnNonneg` at `x = 1`).

## Main definitions

* `PaperLib.Polynomial.IsNonnegOnNonneg`, `PaperLib.Polynomial.IsPosOnNonneg`: pointwise
  nonnegativity and strict positivity of `p : ℝ[X]` on `[0, ∞)`.
* `PaperLib.Polynomial.HasPosCoeffsUpTo`: strict positivity of all coefficients in degrees `k ≤ N`
  over a partially ordered semiring `R`.

## Main results

* `PaperLib.Polynomial.IsPosOnNonneg.ne_zero`, `PaperLib.Polynomial.IsPosOnNonneg.leadingCoeff_pos`:
  every real polynomial strictly positive on `[0, ∞)` is nonzero and has strictly positive leading
  coefficient.
* `PaperLib.Polynomial.hasPosCoeffsUpTo_one_add_X_mul`,
  `PaperLib.Polynomial.hasPosCoeffsUpTo_mul`: persistence of `PaperLib.Polynomial.HasPosCoeffsUpTo`
  under multiplication by `1 + X` and under products of nonnegative-coefficient polynomials.
* `PaperLib.Polynomial.exists_polya_pos_coeffs`: 1D Pólya--Meissner theorem over `ℝ[X]`.
* `PaperLib.Polynomial.exists_polya_even_pow`, `PaperLib.Polynomial.exists_polya_int_even_pow`:
  even-exponent and integer-polynomial variants of the 1D Pólya--Meissner theorem.

## References

* G. Pólya and G. Szegő, *Problems and Theorems in Analysis*, Springer-Verlag, New York, 1972,
  `doi:10.1007/978-1-4757-1640-5`.
* A. Prestel and C. N. Delzell, *Positive Polynomials*, Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, 2001, `doi:10.1007/978-3-662-04648-7`.
* V. Powers and B. Reznick, *A new bound for Pólya's Theorem with applications to polynomials
  positive on polyhedra*, Journal of Pure and Applied Algebra 164 (2001), 221--229,
  `doi:10.1016/s0022-4049(00)00155-9`.

## Tags

polynomial, positive polynomial, Pólya theorem, Meissner theorem, half-line positivity
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section PositivityOnNonneg

/-- A real polynomial `p : ℝ[X]` is pointwise nonnegative on `[0, ∞)`
(`PaperLib.Polynomial.IsNonnegOnNonneg`) if `0 ≤ p.eval x` for every `x ≥ 0`. -/
@[expose] def IsNonnegOnNonneg (p : ℝ[X]) : Prop :=
  ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x

/-- Unapplied unfolding equation for `PaperLib.Polynomial.IsNonnegOnNonneg`. -/
theorem isNonnegOnNonneg_def :
    IsNonnegOnNonneg = fun p : ℝ[X] ↦ ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x :=
  rfl

/-- Characterization of `PaperLib.Polynomial.IsNonnegOnNonneg`: `p` is nonnegative on `[0, ∞)` iff
`0 ≤ p.eval x` for every `x ≥ 0`. -/
@[grind =]
theorem isNonnegOnNonneg_iff {p : ℝ[X]} :
    IsNonnegOnNonneg p ↔ ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x :=
  Iff.rfl

/-- A real polynomial `p : ℝ[X]` is strictly positive on `[0, ∞)`
(`PaperLib.Polynomial.IsPosOnNonneg`) if `0 < p.eval x` for every `x ≥ 0`. -/
@[expose] def IsPosOnNonneg (p : ℝ[X]) : Prop :=
  ∀ x : ℝ, 0 ≤ x → 0 < p.eval x

/-- Unapplied unfolding equation for `PaperLib.Polynomial.IsPosOnNonneg`. -/
theorem isPosOnNonneg_def :
    IsPosOnNonneg = fun p : ℝ[X] ↦ ∀ x : ℝ, 0 ≤ x → 0 < p.eval x :=
  rfl

/-- Characterization of `PaperLib.Polynomial.IsPosOnNonneg`: `p` is strictly positive on `[0, ∞)`
iff `0 < p.eval x` for every `x ≥ 0`. -/
@[grind =]
theorem isPosOnNonneg_iff {p : ℝ[X]} :
    IsPosOnNonneg p ↔ ∀ x : ℝ, 0 ≤ x → 0 < p.eval x :=
  Iff.rfl

/-- Every real polynomial strictly positive on `[0, ∞)` is nonnegative on `[0, ∞)`. -/
theorem IsPosOnNonneg.isNonnegOnNonneg {p : ℝ[X]} (hp : IsPosOnNonneg p) :
    IsNonnegOnNonneg p :=
  fun x hx ↦ (hp x hx).le

/-- Every globally nonnegative real polynomial is nonnegative on `[0, ∞)`. -/
theorem IsNonnegRealPoly.isNonnegOnNonneg {p : ℝ[X]} (hp : p.IsNonnegRealPoly) :
    IsNonnegOnNonneg p :=
  fun x _ ↦ hp x

/-- Every globally strictly positive real polynomial is strictly positive on `[0, ∞)`. -/
theorem IsPosRealPoly.isPosOnNonneg {p : ℝ[X]} (hp : p.IsPosRealPoly) :
    IsPosOnNonneg p :=
  fun x _ ↦ hp x

/-- The zero polynomial is nonnegative on `[0, ∞)`. -/
theorem isNonnegOnNonneg_zero : IsNonnegOnNonneg (0 : ℝ[X]) :=
  fun _ _ ↦ by simp

/-- The constant polynomial `1` is strictly positive on `[0, ∞)`. -/
theorem isPosOnNonneg_one : IsPosOnNonneg (1 : ℝ[X]) :=
  fun _ _ ↦ by simp

/-- The constant polynomial `1` is nonnegative on `[0, ∞)`. -/
theorem isNonnegOnNonneg_one : IsNonnegOnNonneg (1 : ℝ[X]) :=
  isPosOnNonneg_one.isNonnegOnNonneg

/-- A positive constant polynomial `C c` (`0 < c`) is strictly positive on `[0, ∞)`. -/
theorem isPosOnNonneg_C {c : ℝ} (hc : 0 < c) : IsPosOnNonneg (C c) :=
  fun _ _ ↦ by simp [hc]

/-- A nonnegative constant polynomial `C c` (`0 ≤ c`) is nonnegative on `[0, ∞)`. -/
theorem isNonnegOnNonneg_C {c : ℝ} (hc : 0 ≤ c) : IsNonnegOnNonneg (C c) :=
  fun _ _ ↦ by simp [hc]

/-- Sum closure for `PaperLib.Polynomial.IsNonnegOnNonneg`. -/
theorem IsNonnegOnNonneg.add {p q : ℝ[X]} (hp : IsNonnegOnNonneg p) (hq : IsNonnegOnNonneg q) :
    IsNonnegOnNonneg (p + q) :=
  fun x hx ↦ by rw [eval_add]; exact add_nonneg (hp x hx) (hq x hx)

/-- Product closure for `PaperLib.Polynomial.IsNonnegOnNonneg`. -/
theorem IsNonnegOnNonneg.mul {p q : ℝ[X]} (hp : IsNonnegOnNonneg p) (hq : IsNonnegOnNonneg q) :
    IsNonnegOnNonneg (p * q) :=
  fun x hx ↦ by rw [eval_mul]; exact mul_nonneg (hp x hx) (hq x hx)

/-- Power closure for `PaperLib.Polynomial.IsNonnegOnNonneg`. -/
theorem IsNonnegOnNonneg.pow {p : ℝ[X]} (hp : IsNonnegOnNonneg p) (n : ℕ) :
    IsNonnegOnNonneg (p ^ n) :=
  fun x hx ↦ by rw [eval_pow]; exact pow_nonneg (hp x hx) n

/-- Nonnegative scalar closure for `PaperLib.Polynomial.IsNonnegOnNonneg`. -/
theorem IsNonnegOnNonneg.C_mul {p : ℝ[X]} (hp : IsNonnegOnNonneg p) {c : ℝ} (hc : 0 ≤ c) :
    IsNonnegOnNonneg (C c * p) :=
  (isNonnegOnNonneg_C hc).mul hp

/-- Sum closure for `PaperLib.Polynomial.IsPosOnNonneg`. -/
theorem IsPosOnNonneg.add {p q : ℝ[X]} (hp : IsPosOnNonneg p) (hq : IsPosOnNonneg q) :
    IsPosOnNonneg (p + q) :=
  fun x hx ↦ by rw [eval_add]; exact add_pos (hp x hx) (hq x hx)

/-- Adding a polynomial nonnegative on `[0, ∞)` preserves `PaperLib.Polynomial.IsPosOnNonneg`. -/
theorem IsPosOnNonneg.add_nonneg {p q : ℝ[X]} (hp : IsPosOnNonneg p) (hq : IsNonnegOnNonneg q) :
    IsPosOnNonneg (p + q) :=
  fun x hx ↦ by rw [eval_add]; exact add_pos_of_pos_of_nonneg (hp x hx) (hq x hx)

/-- Product closure for `PaperLib.Polynomial.IsPosOnNonneg`. -/
theorem IsPosOnNonneg.mul {p q : ℝ[X]} (hp : IsPosOnNonneg p) (hq : IsPosOnNonneg q) :
    IsPosOnNonneg (p * q) :=
  fun x hx ↦ by rw [eval_mul]; exact mul_pos (hp x hx) (hq x hx)

/-- Power closure for `PaperLib.Polynomial.IsPosOnNonneg`. -/
theorem IsPosOnNonneg.pow {p : ℝ[X]} (hp : IsPosOnNonneg p) (n : ℕ) :
    IsPosOnNonneg (p ^ n) :=
  fun x hx ↦ by rw [eval_pow]; exact pow_pos (hp x hx) n

/-- Positive scalar closure for `PaperLib.Polynomial.IsPosOnNonneg`. -/
theorem IsPosOnNonneg.C_mul {p : ℝ[X]} (hp : IsPosOnNonneg p) {c : ℝ} (hc : 0 < c) :
    IsPosOnNonneg (C c * p) :=
  (isPosOnNonneg_C hc).mul hp

/-- Multiset product closure for `PaperLib.Polynomial.IsPosOnNonneg`. -/
theorem isPosOnNonneg_multisetProd {S : Multiset ℝ[X]}
    (hS : ∀ q ∈ S, IsPosOnNonneg q) : IsPosOnNonneg S.prod := by
  induction S using Multiset.induction_on with
  | empty => exact isPosOnNonneg_one
  | cons q S ih =>
    rw [Multiset.prod_cons]
    exact (hS q (Multiset.mem_cons_self q S)).mul
      (ih fun r hr ↦ hS r (Multiset.mem_cons_of_mem hr))

/-- For `0 < a`, the linear polynomial `X + C a` is strictly positive on `[0, ∞)`. -/
theorem isPosOnNonneg_X_add_C {a : ℝ} (ha : 0 < a) : IsPosOnNonneg (X + C a : ℝ[X]) := by
  intro x hx
  simp only [eval_add, eval_X, eval_C]
  linarith

/-- Every real polynomial strictly positive on `[0, ∞)` is nonzero. -/
theorem IsPosOnNonneg.ne_zero {p : ℝ[X]} (hp : IsPosOnNonneg p) : p ≠ 0 := by
  rintro rfl
  have h0 := hp 0 le_rfl
  simp at h0

/-- Every real polynomial strictly positive on `[0, ∞)` has strictly positive leading coefficient.
-/
theorem IsPosOnNonneg.leadingCoeff_pos {p : ℝ[X]} (hp : IsPosOnNonneg p) :
    0 < p.leadingCoeff := by
  by_cases hdeg : p.degree ≤ 0
  · rw [eq_C_of_degree_le_zero hdeg] at hp ⊢
    rw [leadingCoeff_C]
    simpa using hp 0 le_rfl
  · replace hdeg : 0 < p.degree := not_le.mp hdeg
    by_contra hle
    have hlc : p.leadingCoeff ≤ 0 := not_lt.mp hle
    have htend := p.tendsto_atBot_of_leadingCoeff_nonpos hdeg hlc
    have hge : ∀ᶠ x : ℝ in Filter.atTop, 0 ≤ x := Filter.eventually_ge_atTop 0
    obtain ⟨x, hx0, hxlt⟩ := (hge.and (htend.eventually_lt_atBot 0)).exists
    exact (hp x hx0).not_gt hxlt

/-- Cancellation of a left factor strictly positive on `[0, ∞)` from a product strictly positive on
`[0, ∞)`. -/
theorem IsPosOnNonneg.of_mul_right {p q : ℝ[X]} (hp : IsPosOnNonneg p)
    (hpq : IsPosOnNonneg (p * q)) : IsPosOnNonneg q := by
  intro x hx
  have hprod := hpq x hx
  rw [eval_mul] at hprod
  exact pos_of_mul_pos_right hprod (hp x hx).le

/-- Non-vacuity witness: `X + 1 : ℝ[X]` is strictly positive on `[0, ∞)`. -/
theorem exists_isPosOnNonneg : ∃ p : ℝ[X], IsPosOnNonneg p :=
  ⟨X + C 1, isPosOnNonneg_X_add_C zero_lt_one⟩

/-- Non-vacuity witness for `PaperLib.Polynomial.IsNonnegOnNonneg`. -/
theorem exists_isNonnegOnNonneg : ∃ p : ℝ[X], IsNonnegOnNonneg p :=
  ⟨X + C 1, (isPosOnNonneg_X_add_C zero_lt_one).isNonnegOnNonneg⟩

/-- Non-tautology witness: `X : ℝ[X]` is not strictly positive on `[0, ∞)`. -/
theorem not_isPosOnNonneg_X : ¬ IsPosOnNonneg (X : ℝ[X]) := by
  rw [isPosOnNonneg_iff]
  push Not
  exact ⟨0, le_rfl, by simp⟩

/-- Non-tautology existential witness for `PaperLib.Polynomial.IsPosOnNonneg`. -/
theorem exists_not_isPosOnNonneg : ∃ p : ℝ[X], ¬ IsPosOnNonneg p :=
  ⟨X, not_isPosOnNonneg_X⟩

/-- Non-tautology witness: `X - 1 : ℝ[X]` is not nonnegative on `[0, ∞)`. -/
theorem not_isNonnegOnNonneg_X_sub_one : ¬ IsNonnegOnNonneg (X - 1 : ℝ[X]) := by
  rw [isNonnegOnNonneg_iff]
  push Not
  exact ⟨0, le_rfl, by norm_num⟩

/-- Non-tautology existential witness for `PaperLib.Polynomial.IsNonnegOnNonneg`. -/
theorem exists_not_isNonnegOnNonneg : ∃ p : ℝ[X], ¬ IsNonnegOnNonneg p :=
  ⟨X - 1, not_isNonnegOnNonneg_X_sub_one⟩

end PositivityOnNonneg

section CoeffPositivityUpTo

/-- Predicate asserting that a univariate polynomial `p : R[X]` over a partially ordered semiring
`R` has strictly positive coefficients in every degree `k ≤ N`. -/
@[expose] def HasPosCoeffsUpTo {R : Type*} [Semiring R] [PartialOrder R] (N : ℕ) (p : R[X]) :
    Prop :=
  ∀ k ≤ N, 0 < p.coeff k

/-- Unapplied unfolding equation for `PaperLib.Polynomial.HasPosCoeffsUpTo`. -/
theorem hasPosCoeffsUpTo_def {R : Type*} [Semiring R] [PartialOrder R] (N : ℕ) :
    HasPosCoeffsUpTo (R := R) N = fun p ↦ ∀ k ≤ N, 0 < p.coeff k :=
  rfl

/-- Characterization of `PaperLib.Polynomial.HasPosCoeffsUpTo`: `p` has strictly positive
coefficients up to degree `N` iff `0 < p.coeff k` for every `k ≤ N`. -/
@[grind =]
theorem hasPosCoeffsUpTo_iff {R : Type*} [Semiring R] [PartialOrder R] {N : ℕ} {p : R[X]} :
    HasPosCoeffsUpTo N p ↔ ∀ k ≤ N, 0 < p.coeff k :=
  Iff.rfl

/-- Projection extracting `0 < p.coeff k` from `hp : HasPosCoeffsUpTo N p` and `hk : k ≤ N`. -/
theorem HasPosCoeffsUpTo.coeff_pos {R : Type*} [Semiring R] [PartialOrder R] {N : ℕ} {p : R[X]}
    (hp : HasPosCoeffsUpTo N p) {k : ℕ} (hk : k ≤ N) : 0 < p.coeff k :=
  hp k hk

/-- Monotonicity of `PaperLib.Polynomial.HasPosCoeffsUpTo` in the degree bound. -/
theorem HasPosCoeffsUpTo.mono {R : Type*} [Semiring R] [PartialOrder R] {M N : ℕ} {p : R[X]}
    (hp : HasPosCoeffsUpTo N p) (hMN : M ≤ N) : HasPosCoeffsUpTo M p :=
  fun k hk ↦ hp k (hk.trans hMN)

/-- If `HasPosCoeffsUpTo N p` and `p.natDegree ≤ N`, then `p` has nonnegative coefficients in every
degree. -/
theorem HasPosCoeffsUpTo.hasNonnegCoeffs {R : Type*} [Semiring R] [PartialOrder R] {N : ℕ}
    {p : R[X]} (hp : HasPosCoeffsUpTo N p) (hdeg : p.natDegree ≤ N) :
    p.HasNonnegCoeffs := by
  intro k
  by_cases hk : k ≤ N
  · exact (hp k hk).le
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (not_le.mp hk))]

/-- A constant polynomial `C c` with `0 < c` satisfies `HasPosCoeffsUpTo 0`. -/
theorem hasPosCoeffsUpTo_C {R : Type*} [Semiring R] [PartialOrder R] {c : R} (hc : 0 < c) :
    HasPosCoeffsUpTo 0 (C c) := by
  intro k hk
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
  simpa using hc

/-- The constant polynomial `1` satisfies `HasPosCoeffsUpTo 0` whenever `0 < (1 : R)`. -/
theorem hasPosCoeffsUpTo_one {R : Type*} [Semiring R] [PartialOrder R] [ZeroLEOneClass R]
    [NeZero (1 : R)] : HasPosCoeffsUpTo 0 (1 : R[X]) := by
  rw [← C_1]
  exact hasPosCoeffsUpTo_C zero_lt_one

/-- For every `n : ℕ`, `(1 + X) ^ n` has strictly positive coefficients in every degree `k ≤ n`
over any strictly ordered semiring `R`. -/
theorem hasPosCoeffsUpTo_one_add_X_pow {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] (n : ℕ) :
    HasPosCoeffsUpTo n (((1 : R[X]) + X) ^ n) := by
  intro k hk
  rw [add_comm (1 : R[X]) X, coeff_X_add_one_pow]
  exact Nat.cast_pos.mpr (Nat.choose_pos hk)

/-- Scaling by a strictly positive constant preserves `PaperLib.Polynomial.HasPosCoeffsUpTo`. -/
theorem HasPosCoeffsUpTo.C_mul {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {N : ℕ} {p : R[X]} (hp : HasPosCoeffsUpTo N p) {c : R} (hc : 0 < c) :
    HasPosCoeffsUpTo N (C c * p) := by
  intro k hk
  rw [coeff_C_mul]
  exact mul_pos hc (hp k hk)

/-- Multiplying a nonnegative-coefficient polynomial with `HasPosCoeffsUpTo N p` by `1 + X` yields
strictly positive coefficients up to degree `N + 1`. -/
theorem hasPosCoeffsUpTo_one_add_X_mul {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {N : ℕ} {p : R[X]} (hp_nonneg : p.HasNonnegCoeffs)
    (hp_pos : HasPosCoeffsUpTo N p) :
    HasPosCoeffsUpTo (N + 1) ((1 + X) * p) := by
  intro k hk
  rw [add_mul, one_mul, coeff_add]
  cases k with
  | zero =>
    rw [mul_zero_eq_zero_aux]
    simpa using hp_pos 0 (Nat.zero_le N)
  | succ m =>
    rw [coeff_X_mul]
    exact add_pos_of_nonneg_of_pos (hp_nonneg (m + 1)) (hp_pos m (Nat.le_of_succ_le_succ hk))
where
  mul_zero_eq_zero_aux : (X * p).coeff 0 = 0 := by simp

/-- Multiplying a nonnegative-coefficient polynomial with `HasPosCoeffsUpTo N p` by `(1 + X) ^ m`
yields strictly positive coefficients up to degree `N + m`. -/
theorem hasPosCoeffsUpTo_one_add_X_pow_mul {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {N : ℕ} {p : R[X]} (hp_nonneg : p.HasNonnegCoeffs)
    (hp_pos : HasPosCoeffsUpTo N p) (m : ℕ) :
    HasPosCoeffsUpTo (N + m) ((1 + X) ^ m * p) := by
  induction m with
  | zero =>
    simpa using hp_pos
  | succ m ih =>
    have hpow_nonneg : ((1 + X : R[X]) ^ m * p).HasNonnegCoeffs :=
      ((hasNonnegCoeffs_one.add hasNonnegCoeffs_X).pow m).mul hp_nonneg
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    exact hasPosCoeffsUpTo_one_add_X_mul hpow_nonneg ih

/-- Multiplicative persistence of `PaperLib.Polynomial.HasPosCoeffsUpTo`: if `p` and `q` have
nonnegative coefficients and strictly positive coefficients up to degrees `M` and `N` respectively,
then `p * q` has strictly positive coefficients up to degree `M + N`. -/
theorem hasPosCoeffsUpTo_mul {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {M N : ℕ} {p q : R[X]} (hp_nonneg : p.HasNonnegCoeffs) (hq_nonneg : q.HasNonnegCoeffs)
    (hp_pos : HasPosCoeffsUpTo M p) (hq_pos : HasPosCoeffsUpTo N q) :
    HasPosCoeffsUpTo (M + N) (p * q) := by
  intro k hk
  rw [coeff_mul]
  let i₀ : ℕ := min k M
  let j₀ : ℕ := k - i₀
  have hi₀_le_k : i₀ ≤ k := min_le_left k M
  have hi₀_le_M : i₀ ≤ M := min_le_right k M
  have hj₀_le_N : j₀ ≤ N := by omega
  have hmem : (i₀, j₀) ∈ Finset.antidiagonal k := by
    rw [Finset.mem_antidiagonal]
    omega
  have hterm_pos : 0 < p.coeff i₀ * q.coeff j₀ :=
    mul_pos (hp_pos i₀ hi₀_le_M) (hq_pos j₀ hj₀_le_N)
  have hnonneg : ∀ x ∈ Finset.antidiagonal k, 0 ≤ p.coeff x.1 * q.coeff x.2 :=
    fun x _ ↦ mul_nonneg (hp_nonneg x.1) (hq_nonneg x.2)
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum hnonneg hmem)

/-- Non-vacuity witness: over any strictly ordered semiring `R`, `1 + X` satisfies
`HasPosCoeffsUpTo 1`. -/
theorem exists_hasPosCoeffsUpTo {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] :
    ∃ p : R[X], HasPosCoeffsUpTo 1 p := by
  refine ⟨1 + X, ?_⟩
  simpa using hasPosCoeffsUpTo_one_add_X_pow (R := R) 1

/-- The zero polynomial never satisfies `HasPosCoeffsUpTo N` over any partially ordered semiring. -/
theorem not_hasPosCoeffsUpTo_zero {R : Type*} [Semiring R] [PartialOrder R] (N : ℕ) :
    ¬ HasPosCoeffsUpTo N (0 : R[X]) := by
  intro h
  have h0 := h 0 (Nat.zero_le N)
  simp at h0

/-- Negative non-tautology witness for `PaperLib.Polynomial.HasPosCoeffsUpTo`. -/
theorem exists_not_hasPosCoeffsUpTo {R : Type*} [Semiring R] [PartialOrder R] (N : ℕ) :
    ∃ p : R[X], ¬ HasPosCoeffsUpTo N p :=
  ⟨0, not_hasPosCoeffsUpTo_zero N⟩

end CoeffPositivityUpTo

section PolyaMeissner

private theorem hasNonnegCoeffs_one_add_X {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] : (1 + X : R[X]).HasNonnegCoeffs :=
  hasNonnegCoeffs_one.add hasNonnegCoeffs_X

private theorem coeff_one_add_X_pow_mul_quadratic (M : ℕ) (b c : ℝ) (k : ℕ) :
    (((1 + X) ^ M * (X ^ 2 + C b * X + C c) : ℝ[X]).coeff k) =
      (if 2 ≤ k then (M.choose (k - 2) : ℝ) else 0) +
        (if 1 ≤ k then b * (M.choose (k - 1) : ℝ) else 0) +
        c * (M.choose k : ℝ) := by
  have hbin : ∀ j : ℕ, ((1 + X : ℝ[X]) ^ M).coeff j = (M.choose j : ℝ) := by
    intro j
    rw [add_comm (1 : ℝ[X]) X, coeff_X_add_one_pow]
  have hdist :
      (1 + X : ℝ[X]) ^ M * (X ^ 2 + C b * X + C c) =
        (1 + X) ^ M * X ^ 2 + C b * ((1 + X) ^ M * X) + C c * (1 + X) ^ M := by
    ring
  rw [hdist, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, hbin k]
  congr 1
  congr 1
  · rw [coeff_mul_X_pow']
    split_ifs with hk
    · exact hbin (k - 2)
    · rfl
  · rw [mul_comm ((1 + X : ℝ[X]) ^ M) X]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.one_le_iff_ne_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true, ↓reduceIte,
        Nat.add_sub_cancel, coeff_X_mul, hbin m]

private theorem quadratic_binomial_coeff_pos {b c : ℝ} (hc : 0 < c)
    (hdisc : b ^ 2 < 4 * c) {M : ℕ}
    (hM_quad : 8 * (1 + c) ^ 2 / (4 * c - b ^ 2) < (M : ℝ) + 2)
    (hM_c : -b / c < (M : ℝ)) (hM_b : -b < (M : ℝ)) (hM_ge : 1 ≤ M)
    {k : ℕ} (hk : k ≤ M + 2) :
    0 < (((1 + X) ^ M * (X ^ 2 + C b * X + C c) : ℝ[X]).coeff k) := by
  have hgap : 0 < 4 * c - b ^ 2 := sub_pos.mpr hdisc
  rw [coeff_one_add_X_pow_mul_quadratic]
  by_cases hk0 : k = 0
  · subst hk0
    simpa using hc
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.reduceLeDiff, ↓reduceIte, le_refl, Nat.sub_self, Nat.choose_zero_right,
        Nat.cast_one, mul_one, Nat.choose_one_right, zero_add]
      have : -b < c * (M : ℝ) := by
        have := (div_lt_iff₀ hc).mp hM_c
        linarith
      linarith
    · by_cases hkM2 : k = M + 2
      · subst hkM2
        have h2 : 2 ≤ M + 2 := by omega
        have h1 : 1 ≤ M + 2 := by omega
        simp only [h2, ↓reduceIte, h1, Nat.add_sub_cancel]
        have hch2 : M.choose (M + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch2]
      · by_cases hkM1 : k = M + 1
        · subst hkM1
          have h2 : 2 ≤ M + 1 := by omega
          have h1 : 1 ≤ M + 1 := by omega
          simp only [h2, ↓reduceIte, h1, Nat.add_sub_cancel]
          have hsub : M + 1 - 2 = M - 1 := by omega
          have hch_top : M.choose (M + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hch_prev : M.choose (M - 1) = M := by
            rw [Nat.choose_symm hM_ge, Nat.choose_one_right]
          rw [hsub, hch_prev, Nat.choose_self, hch_top]
          simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero]
          linarith
        · have hk_ge_2 : 2 ≤ k := by omega
          have hk_le_M : k ≤ M := by omega
          have hk_ge_1 : 1 ≤ k := by omega
          simp only [hk_ge_2, ↓reduceIte, hk_ge_1]
          have hchoose_pos : (0 : ℝ) < (M.choose (k - 1) : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          have hrel1 :
              (M.choose (k - 2) : ℝ) * ((M - k + 2 : ℕ) : ℝ) =
                (M.choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
            have hnat : M.choose (k - 1) * (k - 1) = M.choose (k - 2) * (M - (k - 2)) := by
              have hsucc : k - 2 + 1 = k - 1 := by omega
              have := Nat.choose_succ_right_eq M (k - 2)
              rwa [hsucc] at this
            have hsub : M - (k - 2) = M - k + 2 := by omega
            rw [hsub] at hnat
            exact_mod_cast hnat.symm
          have hrel2 :
              (M.choose k : ℝ) * (k : ℝ) =
                (M.choose (k - 1) : ℝ) * ((M - k + 1 : ℕ) : ℝ) := by
            have hnat : M.choose k * k = M.choose (k - 1) * (M - (k - 1)) := by
              have hsucc : k - 1 + 1 = k := by omega
              have := Nat.choose_succ_right_eq M (k - 1)
              rwa [hsucc] at this
            have hsub : M - (k - 1) = M - k + 1 := by omega
            rw [hsub] at hnat
            exact_mod_cast hnat
          have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hcast_k1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub hk_ge_1, Nat.cast_one]
          have hcast_Mk1 : ((M - k + 1 : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hk_le_M, Nat.cast_one]
          have hcast_Mk2 : ((M - k + 2 : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) + 2 := by
            rw [Nat.cast_add, Nat.cast_sub hk_le_M]
            norm_num
          have h1' : (M.choose (k - 2) : ℝ) * ((M : ℝ) - (k : ℝ) + 2) =
              (M.choose (k - 1) : ℝ) * ((k : ℝ) - 1) := by
            rw [← hcast_Mk2, hrel1, hcast_k1]
          have h2' : (M.choose k : ℝ) * (k : ℝ) =
              (M.choose (k - 1) : ℝ) * ((M : ℝ) - (k : ℝ) + 1) := by
            rw [hrel2, hcast_Mk1]
          have hfac :
              ((M.choose (k - 2) : ℝ) + b * (M.choose (k - 1) : ℝ) + c * (M.choose k : ℝ)) *
                ((k : ℝ) * ((M : ℝ) - (k : ℝ) + 2)) =
                (M.choose (k - 1) : ℝ) *
                  ((k : ℝ) * ((k : ℝ) - 1) + b * (k : ℝ) * ((M : ℝ) - (k : ℝ) + 2) +
                    c * ((M : ℝ) - (k : ℝ) + 1) * ((M : ℝ) - (k : ℝ) + 2)) := by
            linear_combination
              (k : ℝ) * h1' + c * ((M : ℝ) - (k : ℝ) + 2) * h2'
          set U : ℝ := (k : ℝ)
          set V : ℝ := (M : ℝ) - (k : ℝ) + 2
          have hU_pos : 0 < U := hk_real_pos
          have hV_pos : 0 < V := by
            have : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_le_M
            simp only [V]
            linarith
          have hUV_sum : U + V = (M : ℝ) + 2 := by
            simp only [U, V]
            ring
          have hinner_pos :
              0 < U * (U - 1) + b * U * V + c * (V - 1) * V := by
            set Q : ℝ := U ^ 2 + b * U * V + c * V ^ 2
            have hsplit : U * (U - 1) + b * U * V + c * (V - 1) * V = Q - (U + c * V) := by
              simp only [Q]
              ring
            rw [hsplit]
            have hlow1 : (4 * c - b ^ 2) * U ^ 2 ≤ 4 * c * Q := by
              have hid : 4 * c * Q - (4 * c - b ^ 2) * U ^ 2 = (2 * c * V + b * U) ^ 2 := by
                simp only [Q]; ring
              linarith [hid, sq_nonneg (2 * c * V + b * U)]
            have hlow2 : (4 * c - b ^ 2) * V ^ 2 ≤ 4 * Q := by
              have hid : 4 * Q - (4 * c - b ^ 2) * V ^ 2 = (2 * U + b * V) ^ 2 := by
                simp only [Q]; ring
              linarith [hid, sq_nonneg (2 * U + b * V)]
            have hsum_sq : (4 * c - b ^ 2) * (U ^ 2 + V ^ 2) ≤ 4 * (1 + c) * Q := by
              linarith [hlow1, hlow2]
            have hUV_sq : (U + V) ^ 2 ≤ 2 * (U ^ 2 + V ^ 2) := by
              have hid : 2 * (U ^ 2 + V ^ 2) - (U + V) ^ 2 = (U - V) ^ 2 := by ring
              linarith [hid, sq_nonneg (U - V)]
            have hsum_low : (4 * c - b ^ 2) * (U + V) ^ 2 ≤ 8 * (1 + c) * Q := by
              have hmul : (4 * c - b ^ 2) * (U + V) ^ 2 ≤
                  (4 * c - b ^ 2) * (2 * (U ^ 2 + V ^ 2)) :=
                mul_le_mul_of_nonneg_left hUV_sq hgap.le
              linarith [hmul, hsum_sq]
            have hlin_le : U + c * V ≤ (1 + c) * (U + V) := by
              have hdiff : (1 + c) * (U + V) - (U + c * V) = c * U + V := by ring
              have hpos_diff : 0 < c * U + V := add_pos (mul_pos hc hU_pos) hV_pos
              linarith [hdiff, hpos_diff]
            have hM_mul : 8 * (1 + c) ^ 2 < (4 * c - b ^ 2) * (U + V) := by
              rw [hUV_sum]
              linarith [(div_lt_iff₀ hgap).mp hM_quad]
            have hUV_pos : 0 < U + V := add_pos hU_pos hV_pos
            have hstep1 : 8 * (1 + c) ^ 2 * (U + V) < (4 * c - b ^ 2) * (U + V) ^ 2 := by
              have := mul_lt_mul_of_pos_right hM_mul hUV_pos
              linarith
            have h8 : 8 * (1 + c) * ((1 + c) * (U + V)) < 8 * (1 + c) * Q := by
              linarith
            have hQ_gt : (1 + c) * (U + V) < Q :=
              lt_of_mul_lt_mul_left h8 (by linarith : (0 : ℝ) ≤ 8 * (1 + c))
            linarith
          have hprod_pos : 0 < U * V := mul_pos hU_pos hV_pos
          have hrhs_pos :
              0 < (M.choose (k - 1) : ℝ) *
                ((k : ℝ) * ((k : ℝ) - 1) + b * (k : ℝ) * ((M : ℝ) - (k : ℝ) + 2) +
                  c * ((M : ℝ) - (k : ℝ) + 1) * ((M : ℝ) - (k : ℝ) + 2)) :=
            mul_pos hchoose_pos (by
              have heq :
                  (k : ℝ) * ((k : ℝ) - 1) + b * (k : ℝ) * ((M : ℝ) - (k : ℝ) + 2) +
                    c * ((M : ℝ) - (k : ℝ) + 1) * ((M : ℝ) - (k : ℝ) + 2) =
                    U * (U - 1) + b * U * V + c * (V - 1) * V := by
                simp only [U, V]; ring
              rwa [heq])
          rw [← hfac] at hrhs_pos
          exact pos_of_mul_pos_left hrhs_pos hprod_pos.le

/-- **Quadratic 1D Pólya--Meissner lemma**: for every real quadratic `X ^ 2 + C b * X + C c` with
`0 < c` and negative discriminant `b ^ 2 < 4 * c`, there exists `M₀ : ℕ` such that for all
`M ≥ M₀`, `(1 + X) ^ M * (X ^ 2 + C b * X + C c)` has nonnegative coefficients everywhere and
strictly positive coefficients up to degree `M + 2`. -/
theorem exists_polya_pos_coeffs_quadratic {b c : ℝ} (hc : 0 < c) (hdisc : b ^ 2 < 4 * c) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ((1 + X) ^ M * (X ^ 2 + C b * X + C c)).HasNonnegCoeffs ∧
        HasPosCoeffsUpTo (M + 2) ((1 + X) ^ M * (X ^ 2 + C b * X + C c)) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt
    (max (max (8 * (1 + c) ^ 2 / (4 * c - b ^ 2)) (-b / c)) (max (-b) 1))
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hM_real :
      max (max (8 * (1 + c) ^ 2 / (4 * c - b ^ 2)) (-b / c)) (max (-b) 1) < (M : ℝ) :=
    lt_of_lt_of_le hM₀ (Nat.cast_le.mpr hM)
  have hM_quad : 8 * (1 + c) ^ 2 / (4 * c - b ^ 2) < (M : ℝ) + 2 := by
    have h1 : 8 * (1 + c) ^ 2 / (4 * c - b ^ 2) < (M : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hM_real
    linarith
  have hM_c : -b / c < (M : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hM_real
  have hM_b : -b < (M : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hM_real
  have hM_ge : 1 ≤ M := by
    have h1 : (1 : ℝ) < (M : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hM_real
    exact_mod_cast h1.le
  have hpos : HasPosCoeffsUpTo (M + 2) ((1 + X) ^ M * (X ^ 2 + C b * X + C c)) :=
    fun _ hk ↦ quadratic_binomial_coeff_pos hc hdisc hM_quad hM_c hM_b hM_ge hk
  have hdeg : ((1 + X : ℝ[X]) ^ M * (X ^ 2 + C b * X + C c)).natDegree ≤ M + 2 := by
    have hq_deg : (X ^ 2 + C b * X + C c : ℝ[X]).natDegree ≤ 2 := by
      compute_degree!
    have hpow_deg : ((1 + X : ℝ[X]) ^ M).natDegree ≤ M := by
      rw [add_comm (1 : ℝ[X]) X, ← C_1, (monic_X_add_C (1 : ℝ)).natDegree_pow, natDegree_X_add_C,
        mul_one]
    exact (natDegree_mul_le).trans (Nat.add_le_add hpow_deg hq_deg)
  exact ⟨hpos.hasNonnegCoeffs hdeg, hpos⟩

private theorem exists_polya_pos_coeffs_of_monic {p : ℝ[X]} (hp_mon : p.Monic)
    (hp_pos : IsPosOnNonneg p) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ((1 + X) ^ M * p).HasNonnegCoeffs ∧
        HasPosCoeffsUpTo (M + p.natDegree) ((1 + X) ^ M * p) := by
  suffices ∀ n : ℕ, ∀ p : ℝ[X], p.natDegree = n → p.Monic → IsPosOnNonneg p →
      ∃ M₀ : ℕ, ∀ M ≥ M₀,
        ((1 + X) ^ M * p).HasNonnegCoeffs ∧
          HasPosCoeffsUpTo (M + p.natDegree) ((1 + X) ^ M * p) from
    this p.natDegree p rfl hp_mon hp_pos
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hnd hp_mon hp_pos
    rcases eq_or_ne n 0 with rfl | hn0
    · have hp1 : p = 1 := hp_mon.natDegree_eq_zero.mp hnd
      subst hp1
      refine ⟨0, fun M _ ↦ ?_⟩
      simpa using ⟨hasNonnegCoeffs_one_add_X.pow M, hasPosCoeffsUpTo_one_add_X_pow (R := ℝ) M⟩
    · have hp1 : p ≠ 1 := fun h ↦ hn0 (by simpa [h] using hnd.symm)
      have h_ufd := leadingCoeff_mul_prod_normalizedFactors p
      rw [hp_mon.leadingCoeff, C_1, one_mul] at h_ufd
      have hne_empty : UniqueFactorizationMonoid.normalizedFactors p ≠ 0 :=
        fun hemp ↦ hp1 (by simpa [hemp] using h_ufd.symm)
      obtain ⟨f, hf_mem⟩ := Multiset.exists_mem_of_ne_zero hne_empty
      obtain ⟨hf_irr, hf_mon, hf_dvd⟩ :=
        (_root_.Polynomial.mem_normalizedFactors_iff hp_mon.ne_zero).mp hf_mem
      obtain ⟨p', hp'_eq⟩ := hf_dvd
      have hp'_mon : p'.Monic := hf_mon.of_mul_monic_left (hp'_eq ▸ hp_mon)
      rcases natDegree_eq_one_or_two_of_irreducible hf_irr with hf1 | hf2
      · set a : ℝ := f.coeff 0
        have hf_eq : f = X + C a := hf_mon.eq_X_add_C hf1
        have ha_pos : 0 < a := by
          by_contra hle
          have hroot_nonneg : 0 ≤ -a := by linarith
          have hev := hp_pos (-a) hroot_nonneg
          rw [hp'_eq, hf_eq, eval_mul, eval_add, eval_X, eval_C, neg_add_cancel, zero_mul] at hev
          exact lt_irrefl 0 hev
        have hf_pos : IsPosOnNonneg f := hf_eq ▸ isPosOnNonneg_X_add_C ha_pos
        have hp'_pos : IsPosOnNonneg p' := hf_pos.of_mul_right (hp'_eq ▸ hp_pos)
        have hmul_nd : p.natDegree = 1 + p'.natDegree := by
          rw [hp'_eq, hf_mon.natDegree_mul hp'_mon, hf1]
        have hp'_lt : p'.natDegree < n := by omega
        obtain ⟨M₁, hM₁⟩ := ih p'.natDegree hp'_lt p' rfl hp'_mon hp'_pos
        have hf_nonneg : f.HasNonnegCoeffs := by
          rw [hf_eq]
          exact hasNonnegCoeffs_X.add (hasNonnegCoeffs_C ha_pos.le)
        have hf_up : HasPosCoeffsUpTo 1 f := by
          rw [hf_eq]
          intro k hk
          interval_cases k
          · simp [ha_pos]
          · simp
        refine ⟨M₁, fun M hM ↦ ?_⟩
        obtain ⟨hM'_nonneg, hM'_up⟩ := hM₁ M hM
        have hprod_eq : (1 + X) ^ M * p = f * ((1 + X) ^ M * p') := by
          rw [hp'_eq]; ring
        rw [hprod_eq, hmul_nd]
        refine ⟨hf_nonneg.mul hM'_nonneg, ?_⟩
        have hres := hasPosCoeffsUpTo_mul hf_nonneg hM'_nonneg hf_up hM'_up
        rwa [show 1 + (M + p'.natDegree) = M + (1 + p'.natDegree) by omega] at hres
      · have hf_quad : f.IsMonicIrreducibleQuadratic := ⟨hf_mon, hf2, hf_irr⟩
        have hf_pos : IsPosOnNonneg f := IsPosRealPoly.isPosOnNonneg hf_quad.isPosRealPoly
        have hp'_pos : IsPosOnNonneg p' := hf_pos.of_mul_right (hp'_eq ▸ hp_pos)
        have hmul_nd : p.natDegree = 2 + p'.natDegree := by
          rw [hp'_eq, hf_mon.natDegree_mul hp'_mon, hf2]
        have hp'_lt : p'.natDegree < n := by omega
        obtain ⟨M₁, hM₁⟩ := ih p'.natDegree hp'_lt p' rfl hp'_mon hp'_pos
        have hf_eq : f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) :=
          monic_natDegree_eq_two_eq hf_mon hf2
        have hc_pos : 0 < f.coeff 0 := by
          have := hf_pos 0 le_rfl
          rwa [← coeff_zero_eq_eval_zero] at this
        have hdisc : (f.coeff 1) ^ 2 < 4 * f.coeff 0 := by
          have hd := (isMonicIrreducibleQuadratic_iff_discrim_lt_zero.mp hf_quad).2.2
          rw [discrim] at hd
          linarith
        obtain ⟨M₂, hM₂⟩ := exists_polya_pos_coeffs_quadratic hc_pos hdisc
        refine ⟨M₂ + M₁, fun M hM ↦ ?_⟩
        have hM_sub : M - M₂ ≥ M₁ := by omega
        obtain ⟨h1_nonneg, h1_up⟩ := hM₂ M₂ le_rfl
        obtain ⟨h2_nonneg, h2_up⟩ := hM₁ (M - M₂) hM_sub
        rw [← hf_eq] at h1_nonneg h1_up
        have hpow_split : (1 + X : ℝ[X]) ^ M = (1 + X) ^ M₂ * (1 + X) ^ (M - M₂) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hprod_eq :
            (1 + X) ^ M * p = ((1 + X) ^ M₂ * f) * ((1 + X) ^ (M - M₂) * p') := by
          rw [hp'_eq, hpow_split]; ring
        rw [hprod_eq, hmul_nd]
        refine ⟨h1_nonneg.mul h2_nonneg, ?_⟩
        have hres := hasPosCoeffsUpTo_mul h1_nonneg h2_nonneg h1_up h2_up
        rwa [show (M₂ + 2) + (M - M₂ + p'.natDegree) = M + (2 + p'.natDegree) by omega] at hres

/-- **One-Dimensional Pólya--Meissner Theorem**: if `p : ℝ[X]` satisfies `p.eval x > 0` for all
`x ≥ 0`, then there exists `M₀ : ℕ` such that for every `M ≥ M₀`, `(1 + X) ^ M * p` has nonnegative
coefficients everywhere and strictly positive coefficients in every degree `k ≤ M + p.natDegree`.
-/
theorem exists_polya_pos_coeffs {p : ℝ[X]} (hp : IsPosOnNonneg p) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ((1 + X) ^ M * p).HasNonnegCoeffs ∧
        HasPosCoeffsUpTo (M + p.natDegree) ((1 + X) ^ M * p) := by
  have hlc_pos : 0 < p.leadingCoeff := hp.leadingCoeff_pos
  let q : ℝ[X] := C p.leadingCoeff⁻¹ * p
  have hq_mon : q.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc_pos.ne']
  have hq_pos : IsPosOnNonneg q := hp.C_mul (inv_pos.mpr hlc_pos)
  have hq_deg : q.natDegree = p.natDegree :=
    natDegree_C_mul (inv_ne_zero hlc_pos.ne')
  have hp_eq : p = C p.leadingCoeff * q := by
    simp only [q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc_pos.ne', C_1, one_mul]
  obtain ⟨M₀, hM₀⟩ := exists_polya_pos_coeffs_of_monic hq_mon hq_pos
  refine ⟨M₀, fun M hM ↦ ?_⟩
  obtain ⟨hq_nonneg, hq_up⟩ := hM₀ M hM
  rw [hq_deg] at hq_up
  have hprod_eq : (1 + X) ^ M * p = C p.leadingCoeff * ((1 + X) ^ M * q) := by
    conv_lhs => rw [hp_eq]
    ring
  rw [hprod_eq]
  exact ⟨(hasNonnegCoeffs_C hlc_pos.le).mul hq_nonneg, hq_up.C_mul hlc_pos⟩

/-- **Even-exponent 1D Pólya--Meissner Theorem**: if `p : ℝ[X]` is strictly positive on `[0, ∞)`,
then there exists `N₀ : ℕ` such that for every `N ≥ N₀`, `(1 + X) ^ (2 * N) * p` has nonnegative
coefficients everywhere and strictly positive coefficients in every degree
`k ≤ 2 * N + p.natDegree`. -/
theorem exists_polya_even_pow {p : ℝ[X]} (hp : IsPosOnNonneg p) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((1 + X) ^ (2 * N) * p).HasNonnegCoeffs ∧
        HasPosCoeffsUpTo (2 * N + p.natDegree) ((1 + X) ^ (2 * N) * p) := by
  obtain ⟨M₀, hM₀⟩ := exists_polya_pos_coeffs hp
  exact ⟨M₀, fun N hN ↦ hM₀ (2 * N) (by omega)⟩

/-- **Integer 1D Pólya--Meissner Theorem (even exponent)**: if `p : ℤ[X]` satisfies
`p.eval x > 0` for all real `x ≥ 0`, then there exists `N₀ : ℕ` such that for every `N ≥ N₀`,
`(1 + X) ^ (2 * N) * p` has nonnegative integer coefficients everywhere and strictly positive
integer coefficients in every degree `k ≤ 2 * N + p.natDegree`. -/
theorem exists_polya_int_even_pow {p : ℤ[X]}
    (hp : IsPosOnNonneg (p.map (Int.castRingHom ℝ))) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((1 + X) ^ (2 * N) * p).HasNonnegCoeffs ∧
        HasPosCoeffsUpTo (2 * N + p.natDegree) ((1 + X) ^ (2 * N) * p) := by
  obtain ⟨N₀, hN₀⟩ := exists_polya_even_pow hp
  have hdeg : (p.map (Int.castRingHom ℝ)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective p
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hreal_nonneg, hreal_up⟩ := hN₀ N hN
  rw [hdeg] at hreal_up
  have hmap :
      (((1 + X) ^ (2 * N) * p).map (Int.castRingHom ℝ)) =
        (1 + X) ^ (2 * N) * p.map (Int.castRingHom ℝ) := by
    simp
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
  · have hck := hreal_nonneg k
    rw [← hmap, coeff_map, eq_intCast] at hck
    exact_mod_cast hck
  · have hck := hreal_up k hk
    rw [← hmap, coeff_map, eq_intCast] at hck
    exact_mod_cast hck

end PolyaMeissner

section Witnesses

/-- Concrete positive witness for the 1D Pólya--Meissner theorem: `X ^ 2 - X + 1 : ℝ[X]` is
strictly positive on `[0, ∞)` and `(1 + X) ^ 3 * (X ^ 2 - X + 1)` has nonnegative coefficients
everywhere and strictly positive coefficients in every degree `k ≤ 5`. -/
theorem polya_witness_X_sq_sub_X_add_one :
    IsPosOnNonneg (X ^ 2 - X + 1 : ℝ[X]) ∧
      ((1 + X) ^ 3 * (X ^ 2 - X + 1 : ℝ[X])).HasNonnegCoeffs ∧
      HasPosCoeffsUpTo 5 ((1 + X) ^ 3 * (X ^ 2 - X + 1 : ℝ[X])) := by
  have hpos : IsPosOnNonneg (X ^ 2 - X + 1 : ℝ[X]) := by
    intro x _
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one]
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hexp :
      (1 + X : ℝ[X]) ^ 3 * (X ^ 2 - X + 1) =
        C 1 + C 2 * X + C 1 * X ^ 2 + C 1 * X ^ 3 + C 2 * X ^ 4 + C 1 * X ^ 5 := by
    simp only [C_1, map_ofNat]
    ring
  have hup : HasPosCoeffsUpTo 5 ((1 + X) ^ 3 * (X ^ 2 - X + 1 : ℝ[X])) := by
    rw [hexp]
    intro k hk
    interval_cases k <;> simp [coeff_X_pow, coeff_one]
  have hdeg : ((1 + X) ^ 3 * (X ^ 2 - X + 1 : ℝ[X])).natDegree ≤ 5 := by
    rw [hexp]
    compute_degree!
  exact ⟨hpos, hup.hasNonnegCoeffs hdeg, hup⟩

/-- Sharpness witness (nonnegativity without strict positivity): `(X - 1) ^ 2 : ℝ[X]` is
nonnegative on `[0, ∞)`. -/
theorem isNonnegOnNonneg_X_sub_one_sq : IsNonnegOnNonneg ((X - 1) ^ 2 : ℝ[X]) := by
  intro x _
  simp [sq_nonneg]

/-- Sharpness counterexample: although `(X - 1) ^ 2` is nonnegative on `[0, ∞)`, for every `M : ℕ`
the product `(1 + X) ^ M * (X - 1) ^ 2` fails `Polynomial.HasNonnegCoeffs`. -/
theorem not_hasNonnegCoeffs_one_add_X_pow_mul_X_sub_one_sq (M : ℕ) :
    ¬ ((1 + X) ^ M * (X - 1) ^ 2 : ℝ[X]).HasNonnegCoeffs := by
  intro hnonneg
  have hev0 : ((1 + X) ^ M * (X - 1) ^ 2 : ℝ[X]).eval 1 = 0 := by simp
  have hsum :
      ∑ i ∈ Finset.range (((1 + X) ^ M * (X - 1) ^ 2 : ℝ[X]).natDegree + 1),
        (((1 + X) ^ M * (X - 1) ^ 2 : ℝ[X]).coeff i) = 0 := by
    simpa [eval_eq_sum_range] using hev0
  have h0_mem : 0 ∈ Finset.range (((1 + X) ^ M * (X - 1) ^ 2 : ℝ[X]).natDegree + 1) :=
    Finset.mem_range.mpr (Nat.succ_pos _)
  have h0_le : (((1 + X) ^ M * (X - 1) ^ 2 : ℝ[X]).coeff 0) ≤ 0 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ ↦ hnonneg i) h0_mem
  have hcoeff0 : (((1 + X) ^ M * (X - 1) ^ 2 : ℝ[X]).coeff 0) = 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp
  rw [hcoeff0] at h0_le
  norm_num at h0_le

/-- Negative witness: `X ^ 2 - 3 * X + 1 : ℝ[X]` is not strictly positive on `[0, ∞)` (failing at
`x = 1`). -/
theorem not_isPosOnNonneg_X_sq_sub_three_mul_X_add_one :
    ¬ IsPosOnNonneg (X ^ 2 - C 3 * X + 1 : ℝ[X]) := by
  rw [isPosOnNonneg_iff]
  push Not
  refine ⟨1, zero_le_one, ?_⟩
  norm_num

end Witnesses

end PaperLib.Polynomial
