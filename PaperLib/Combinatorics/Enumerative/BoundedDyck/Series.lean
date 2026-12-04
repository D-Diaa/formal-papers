module

public import PaperLib.Combinatorics.Enumerative.BoundedDyck.Basic
public import PaperLib.Combinatorics.Enumerative.BoundedDyck.Chebyshev
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Generating Series of Height-Bounded Dyck Paths

Formal ordinary and `(2k + 1)`-weighted generating series of height-bounded Dyck paths over
arbitrary semirings and commutative rings, establishing the continued-fraction recurrence,
rational representations via reciprocal rescaled Chebyshev polynomials
`PaperLib.Polynomial.Chebyshev.recipS`, exact weighted generating series formulas via the
Wronskian derivative identity, low-height specializations (`n = 0, 1, 2`), and finite-degree
stabilization to `PowerSeries.catalanSeries`.

## Main declarations

- `PaperLib.PowerSeries.boundedDyckSeries`: ordinary generating series
  $\sum_{k \ge 0} A(n, k) X^k \in R\llbracket X \rrbracket$, with `_def`,
  `coeff_boundedDyckSeries`, `constantCoeff_boundedDyckSeries`, `map_boundedDyckSeries`, and
  `boundedDyckSeries_zero`.
- `PaperLib.PowerSeries.boundedDyckSeries_succ_eq_one_add_X_mul`,
  `PaperLib.PowerSeries.isUnit_one_sub_X_mul_boundedDyckSeries`,
  `PaperLib.PowerSeries.boundedDyckSeries_succ_mul_sub`,
  `PaperLib.PowerSeries.boundedDyckSeries_succ_eq_invOfUnit`,
  `PaperLib.PowerSeries.boundedDyckSeries_succ_eq_inv`: continued-fraction recurrences
  $(1 - X F_n(X)) F_{n+1}(X) = 1$, unit property, and formal inverse forms.
- `PaperLib.PowerSeries.isUnit_recipS_coe`,
  `PaperLib.PowerSeries.boundedDyckSeries_mul_recipS_succ`,
  `PaperLib.PowerSeries.boundedDyckSeries_eq_recipS_mul_invOfUnit`,
  `PaperLib.PowerSeries.boundedDyckSeries_eq_recipS_div`: Chebyshev rational representations
  $F_n(X) H_{n+1}(X) = H_n(X)$.
- `PaperLib.PowerSeries.weightedBoundedDyckSeries`,
  `PaperLib.PowerSeries.weightedBoundedDyckSeries_def`,
  `PaperLib.PowerSeries.coeff_weightedBoundedDyckSeries`,
  `PaperLib.PowerSeries.constantCoeff_weightedBoundedDyckSeries`,
  `PaperLib.PowerSeries.map_weightedBoundedDyckSeries`,
  `PaperLib.PowerSeries.weightedBoundedDyckSeries_zero`,
  `PaperLib.PowerSeries.weightedBoundedDyckSeries_eq_add_two_mul_X_mul_derivative`: the
  `(2k + 1)`-weighted generating series $W_n(X) = F_n(X) + 2 X F_n'(X)$.
- `PaperLib.PowerSeries.one_sub_four_X_mul_recipS_sq_mul_weightedBoundedDyckSeries`,
  `PaperLib.PowerSeries.weightedBoundedDyckSeries_eq_mul_invOfUnit`,
  `PaperLib.PowerSeries.weightedBoundedDyckSeries_eq_div`: closed Chebyshev-Wronskian identity for
  $(1 - 4X) H_{n+1}(X)^2 W_n(X)$ and rational forms.
- `PaperLib.PowerSeries.one_sub_X_mul_boundedDyckSeries_one`,
  `PaperLib.PowerSeries.one_sub_two_X_mul_boundedDyckSeries_two`,
  `PaperLib.PowerSeries.one_sub_X_sq_mul_weightedBoundedDyckSeries_one`,
  `PaperLib.PowerSeries.one_sub_two_X_sq_mul_weightedBoundedDyckSeries_two`,
  `PaperLib.PowerSeries.boundedDyckSeries_one_eq_inv`,
  `PaperLib.PowerSeries.boundedDyckSeries_two_eq_div`,
  `PaperLib.PowerSeries.weightedBoundedDyckSeries_one_eq_div`,
  `PaperLib.PowerSeries.weightedBoundedDyckSeries_two_eq_div`: low-height specializations for
  `n = 1, 2`.
- `PaperLib.PowerSeries.coeff_boundedDyckSeries_eq_catalan_of_le`,
  `PaperLib.PowerSeries.trunc_boundedDyckSeries_eq_trunc_catalanSeries`,
  `PaperLib.PowerSeries.trunc_boundedDyckSeries_eq_trunc_map_catalanSeries`,
  `PaperLib.PowerSeries.boundedDyckCount_succ_lt_catalan`,
  `PaperLib.PowerSeries.exists_coeff_boundedDyckSeries_ne_catalan`,
  `PaperLib.PowerSeries.boundedDyckSeries_ne_catalanSeries`: Catalan truncation up to degree `n`
  and explicit strict inequality at degree `n + 1`.

## References

- N. G. de Bruijn, D. E. Knuth, and S. O. Rice, *The Average Height of Planted Plane Trees*, in
  *Graph Theory and Computing*, Academic Press, 1972. DOI: `10.1016/b978-1-4832-3187-7.50007-6`.
- P. Flajolet, *Combinatorial aspects of continued fractions*, Discrete Mathematics 32 (1980),
  125–161. DOI: `10.1016/0012-365x(80)90050-3`.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009.
  DOI: `10.1017/cbo9780511801655`.
- C. Krattenthaler, *Permutations with Restricted Patterns and Dyck Paths*, Advances in Applied
  Mathematics 27 (2001), 510–530. DOI: `10.1006/aama.2001.0747`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999.
  DOI: `10.1017/cbo9780511609589`.
- G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, 1939.
  DOI: `10.1090/coll/023`.
-/

public section

namespace PaperLib.PowerSeries

open Finset _root_.PowerSeries PaperLib.DyckWord PaperLib.Polynomial.Chebyshev
open scoped _root_.Polynomial _root_.PowerSeries

/-! ### Ordinary and weighted generating series over semirings -/

section Semiring

variable (R : Type*) [Semiring R]

/-- The ordinary generating series $\sum_{k \ge 0} A(n, k) X^k \in R\llbracket X \rrbracket$ of
Dyck words of height at most `n` over a semiring `R`. -/
def boundedDyckSeries (n : ℕ) : _root_.PowerSeries R :=
  _root_.PowerSeries.mk fun k ↦ (boundedDyckCount n k : R)

/-- Definitional unfolding of `PaperLib.PowerSeries.boundedDyckSeries`. -/
theorem boundedDyckSeries_def (n : ℕ) :
    boundedDyckSeries R n = _root_.PowerSeries.mk fun k ↦ (boundedDyckCount n k : R) := by
  rfl

/-- The `(2k + 1)`-weighted generating series
$\sum_{k \ge 0} (2k + 1) A(n, k) X^k \in R\llbracket X \rrbracket$ of Dyck words of height at
most `n` over a semiring `R`. -/
def weightedBoundedDyckSeries (n : ℕ) : _root_.PowerSeries R :=
  _root_.PowerSeries.mk fun k ↦ (((2 * k + 1) * boundedDyckCount n k : ℕ) : R)

/-- Definitional unfolding of `PaperLib.PowerSeries.weightedBoundedDyckSeries`. -/
theorem weightedBoundedDyckSeries_def (n : ℕ) :
    weightedBoundedDyckSeries R n =
      _root_.PowerSeries.mk fun k ↦ (((2 * k + 1) * boundedDyckCount n k : ℕ) : R) := by
  rfl

variable {R}

/-- The `k`-th coefficient of `boundedDyckSeries R n` is `(boundedDyckCount n k : R)`. -/
@[simp, grind =]
theorem coeff_boundedDyckSeries (n k : ℕ) :
    coeff k (boundedDyckSeries R n) = (boundedDyckCount n k : R) :=
  coeff_mk k _

/-- The constant coefficient of `boundedDyckSeries R n` is `1`. -/
@[simp]
theorem constantCoeff_boundedDyckSeries (n : ℕ) :
    constantCoeff (boundedDyckSeries R n) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_boundedDyckSeries,
    boundedDyckCount_zero_right, Nat.cast_one]

/-- Semiring homomorphisms preserve `PaperLib.PowerSeries.boundedDyckSeries`. -/
@[simp]
theorem map_boundedDyckSeries {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) :
    (boundedDyckSeries R n).map f = boundedDyckSeries S n := by
  ext k
  simp

/-- At height bound `0`, `boundedDyckSeries R 0 = 1`. -/
@[simp]
theorem boundedDyckSeries_zero : boundedDyckSeries R 0 = 1 := by
  ext k
  rcases k with _ | k <;> simp [boundedDyckCount_zero_left]

/-- Semiring first-return functional equation:
`F_{n+1}(X) = 1 + X * F_n(X) * F_{n+1}(X)` in `R⟦X⟧`. -/
theorem boundedDyckSeries_succ_eq_one_add_X_mul (n : ℕ) :
    boundedDyckSeries R (n + 1) =
      1 + X * boundedDyckSeries R n * boundedDyckSeries R (n + 1) := by
  ext k
  rcases k with _ | k
  · simp [mul_assoc]
  · rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero k), zero_add, mul_assoc,
      coeff_succ_X_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ coeff i (boundedDyckSeries R n) * coeff j (boundedDyckSeries R (n + 1))),
      coeff_boundedDyckSeries, boundedDyckCount_succ_succ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_boundedDyckSeries, coeff_boundedDyckSeries, Nat.cast_mul]

/-- The `k`-th coefficient of `weightedBoundedDyckSeries R n` is
`(((2 * k + 1) * boundedDyckCount n k : ℕ) : R)`. -/
@[simp, grind =]
theorem coeff_weightedBoundedDyckSeries (n k : ℕ) :
    coeff k (weightedBoundedDyckSeries R n) =
      (((2 * k + 1) * boundedDyckCount n k : ℕ) : R) :=
  coeff_mk k _

/-- The constant coefficient of `weightedBoundedDyckSeries R n` is `1`. -/
@[simp]
theorem constantCoeff_weightedBoundedDyckSeries (n : ℕ) :
    constantCoeff (weightedBoundedDyckSeries R n) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_weightedBoundedDyckSeries]
  simp

/-- Semiring homomorphisms preserve `PaperLib.PowerSeries.weightedBoundedDyckSeries`. -/
@[simp]
theorem map_weightedBoundedDyckSeries {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) :
    (weightedBoundedDyckSeries R n).map f = weightedBoundedDyckSeries S n := by
  ext k
  simp [map_ofNat]

/-- At height bound `0`, `weightedBoundedDyckSeries R 0 = 1`. -/
@[simp]
theorem weightedBoundedDyckSeries_zero : weightedBoundedDyckSeries R 0 = 1 := by
  ext k
  rcases k with _ | k <;> simp [boundedDyckCount_zero_left]

end Semiring

/-! ### Derivative relation over commutative semirings -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **Differential expression for the weighted generating series:**
`W_n(X) = F_n(X) + 2 * X * d⁄dX (F_n(X))` over any commutative semiring `R`. -/
theorem weightedBoundedDyckSeries_eq_add_two_mul_X_mul_derivative (n : ℕ) :
    weightedBoundedDyckSeries R n =
      boundedDyckSeries R n + 2 * X * d⁄dX (boundedDyckSeries R n) := by
  ext k
  rcases k with _ | k
  · simp [mul_assoc]
  · rw [map_add, coeff_weightedBoundedDyckSeries, coeff_boundedDyckSeries,
      show (2 : R⟦X⟧) * X * d⁄dX (boundedDyckSeries R n) =
        C (2 : R) * (X * d⁄dX (boundedDyckSeries R n)) by rw [map_ofNat, mul_assoc],
      coeff_C_mul, coeff_succ_X_mul, coeff_derivative, coeff_boundedDyckSeries]
    push_cast
    ring

end CommSemiring

/-! ### Continued-fraction recurrence over rings -/

section Ring

variable {R : Type*} [Ring R]

private lemma mul_left_cancel_of_constantCoeff_one {f g h : R⟦X⟧}
    (hf : constantCoeff f = 1) (heq : f * g = f * h) : g = h := by
  have hinv := congrArg (invOfUnit f 1 * ·) heq
  simpa [← mul_assoc, invOfUnit_mul f 1 (by simpa using hf)] using hinv

/-- Since `1 - X * boundedDyckSeries R n` has constant coefficient `1`, it is a unit in `R⟦X⟧`
over any ring `R`. -/
theorem isUnit_one_sub_X_mul_boundedDyckSeries (n : ℕ) :
    IsUnit (1 - X * boundedDyckSeries R n) := by
  rw [isUnit_iff_constantCoeff]
  simp

/-- **Continued-fraction recurrence:** `(1 - X * F_n(X)) * F_{n+1}(X) = 1` over any ring `R`. -/
theorem boundedDyckSeries_succ_mul_sub (n : ℕ) :
    (1 - X * boundedDyckSeries R n) * boundedDyckSeries R (n + 1) = 1 := by
  have h := boundedDyckSeries_succ_eq_one_add_X_mul (R := R) n
  rw [sub_mul, one_mul]
  exact sub_eq_iff_eq_add.mpr h

/-- Formal unit-inverse form of the continued-fraction recurrence over any ring `R`:
`F_{n+1}(X) = invOfUnit (1 - X * F_n(X)) 1`. -/
theorem boundedDyckSeries_succ_eq_invOfUnit (n : ℕ) :
    boundedDyckSeries R (n + 1) = invOfUnit (1 - X * boundedDyckSeries R n) 1 := by
  refine mul_left_cancel_of_constantCoeff_one (f := 1 - X * boundedDyckSeries R n)
    (by simp) ?_
  rw [boundedDyckSeries_succ_mul_sub, mul_invOfUnit _ 1 (by simp)]

end Ring

/-! ### Chebyshev rational representations and Wronskian formulas over commutative rings -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Since `PaperLib.Polynomial.Chebyshev.recipS R n` has constant term `1`, its image in `R⟦X⟧` is
a unit over any commutative ring `R`. -/
theorem isUnit_recipS_coe (n : ℕ) :
    IsUnit (recipS R n : R⟦X⟧) := by
  rw [isUnit_iff_constantCoeff]
  simp

/-- **Chebyshev rational equation:**
`boundedDyckSeries R n * recipS R (n + 1) = recipS R n` inside `R⟦X⟧`. -/
theorem boundedDyckSeries_mul_recipS_succ (n : ℕ) :
    boundedDyckSeries R n * (recipS R (n + 1) : R⟦X⟧) = (recipS R n : R⟦X⟧) := by
  induction n with
  | zero =>
    rw [boundedDyckSeries_zero, one_mul, recipS_one, recipS_zero]
  | succ n ih =>
    have hrec : (recipS R (n + 2) : R⟦X⟧) =
        (1 - X * boundedDyckSeries R n) * (recipS R (n + 1) : R⟦X⟧) := by
      rw [recipS_add_two, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X, ← ih]
      ring
    rw [hrec, ← mul_assoc, mul_comm (boundedDyckSeries R (n + 1)),
      boundedDyckSeries_succ_mul_sub, one_mul]

/-- Division-free unit-inverse rational representation over any commutative ring `R`:
`F_n(X) = H_n(X) * invOfUnit (H_{n+1}(X)) 1`. -/
theorem boundedDyckSeries_eq_recipS_mul_invOfUnit (n : ℕ) :
    boundedDyckSeries R n =
      (recipS R n : R⟦X⟧) * invOfUnit (recipS R (n + 1) : R⟦X⟧) 1 := by
  have hc : constantCoeff (recipS R (n + 1) : R⟦X⟧) = ((1 : Rˣ) : R) := by
    simp
  calc
    boundedDyckSeries R n
        = boundedDyckSeries R n *
            ((recipS R (n + 1) : R⟦X⟧) * invOfUnit (recipS R (n + 1) : R⟦X⟧) 1) := by
      rw [mul_invOfUnit _ 1 hc, mul_one]
    _ = (boundedDyckSeries R n * (recipS R (n + 1) : R⟦X⟧)) *
          invOfUnit (recipS R (n + 1) : R⟦X⟧) 1 := by
      rw [mul_assoc]
    _ = (recipS R n : R⟦X⟧) * invOfUnit (recipS R (n + 1) : R⟦X⟧) 1 := by
      rw [boundedDyckSeries_mul_recipS_succ]

/-- Low-height specialization at `n = 1` for the ordinary generating series:
`(1 - X) * F_1(X) = 1`. -/
theorem one_sub_X_mul_boundedDyckSeries_one : (1 - X) * boundedDyckSeries R 1 = 1 := by
  have h := boundedDyckSeries_mul_recipS_succ (R := R) 1
  rw [recipS_two, recipS_one, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X] at h
  rwa [mul_comm] at h

/-- Low-height specialization at `n = 2` for the ordinary generating series:
`(1 - 2 * X) * F_2(X) = 1 - X`. -/
theorem one_sub_two_X_mul_boundedDyckSeries_two :
    (1 - 2 * X) * boundedDyckSeries R 2 = 1 - X := by
  have h := boundedDyckSeries_mul_recipS_succ (R := R) 2
  rw [recipS_three, recipS_two] at h
  have h3 : ((1 - 2 * Polynomial.X : R[X]) : R⟦X⟧) = 1 - 2 * X := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sub, map_one, map_mul, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [h3, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X] at h
  rwa [mul_comm] at h

/-- **Weighted generating series Wronskian identity:**
`(1 - 4 * X) * H_{n+1}(X)^2 * W_n(X) = (-2n - 3) * X^{n+1} + H_{2n+2}(X)` inside `R⟦X⟧`. -/
theorem one_sub_four_X_mul_recipS_sq_mul_weightedBoundedDyckSeries (n : ℕ) :
    (1 - 4 * X) * (recipS R (n + 1) : R⟦X⟧) ^ 2 * weightedBoundedDyckSeries R n =
      (((-2 * (n : R[X]) - 3) * Polynomial.X ^ (n + 1) +
        recipS R (2 * n + 2) : R[X]) : R⟦X⟧) := by
  set F : R⟦X⟧ := boundedDyckSeries R n
  set H₀ : R⟦X⟧ := (recipS R n : R⟦X⟧)
  set H₁ : R⟦X⟧ := (recipS R (n + 1) : R⟦X⟧)
  set H₀' : R⟦X⟧ := (Polynomial.derivative (recipS R n) : R⟦X⟧)
  set H₁' : R⟦X⟧ := (Polynomial.derivative (recipS R (n + 1)) : R⟦X⟧)
  have hFH : F * H₁ = H₀ := boundedDyckSeries_mul_recipS_succ n
  have hd := congrArg (d⁄dX : R⟦X⟧ → R⟦X⟧) hFH
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_coe, derivative_coe] at hd
  have hsq_deriv : H₁ ^ 2 * d⁄dX F = H₀' * H₁ - H₀ * H₁' := by
    linear_combination H₁ * hd - H₁' * hFH
  have hsq_W : H₁ ^ 2 * weightedBoundedDyckSeries R n =
      H₀ * H₁ + 2 * X * (H₀' * H₁ - H₀ * H₁') := by
    rw [weightedBoundedDyckSeries_eq_add_two_mul_X_mul_derivative]
    calc
      H₁ ^ 2 * (F + 2 * X * d⁄dX F) = (F * H₁) * H₁ + 2 * X * (H₁ ^ 2 * d⁄dX F) := by ring
      _ = H₀ * H₁ + 2 * X * (H₀' * H₁ - H₀ * H₁') := by rw [hFH, hsq_deriv]
  have hwr := congrArg (Polynomial.coeToPowerSeries.ringHom : R[X] →+* R⟦X⟧)
    (one_sub_four_mul_X_mul_recipS_wronskian R n)
  conv_lhs at hwr =>
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  conv_rhs at hwr => rw [Polynomial.coeToPowerSeries.ringHom_apply]
  calc
    (1 - 4 * X) * H₁ ^ 2 * weightedBoundedDyckSeries R n
        = (1 - 4 * X) * (H₁ ^ 2 * weightedBoundedDyckSeries R n) := by ring
    _ = (1 - 4 * X) * (H₀ * H₁ + 2 * X * (H₀' * H₁ - H₀ * H₁')) := by rw [hsq_W]
    _ = (((-2 * (n : R[X]) - 3) * Polynomial.X ^ (n + 1) +
          recipS R (2 * n + 2) : R[X]) : R⟦X⟧) := hwr

/-- Division-free unit-inverse rational representation of `weightedBoundedDyckSeries R n` over any
commutative ring `R`. -/
theorem weightedBoundedDyckSeries_eq_mul_invOfUnit (n : ℕ) :
    weightedBoundedDyckSeries R n =
      (((-2 * (n : R[X]) - 3) * Polynomial.X ^ (n + 1) +
        recipS R (2 * n + 2) : R[X]) : R⟦X⟧) *
        invOfUnit ((1 - 4 * X) * (recipS R (n + 1) : R⟦X⟧) ^ 2) 1 := by
  have hc :
      constantCoeff ((1 - 4 * X) * (recipS R (n + 1) : R⟦X⟧) ^ 2) = ((1 : Rˣ) : R) := by
    simp
  calc
    weightedBoundedDyckSeries R n
        = weightedBoundedDyckSeries R n *
            (((1 - 4 * X) * (recipS R (n + 1) : R⟦X⟧) ^ 2) *
              invOfUnit ((1 - 4 * X) * (recipS R (n + 1) : R⟦X⟧) ^ 2) 1) := by
      rw [mul_invOfUnit _ 1 hc, mul_one]
    _ = ((1 - 4 * X) * (recipS R (n + 1) : R⟦X⟧) ^ 2 * weightedBoundedDyckSeries R n) *
          invOfUnit ((1 - 4 * X) * (recipS R (n + 1) : R⟦X⟧) ^ 2) 1 := by
      ring
    _ = (((-2 * (n : R[X]) - 3) * Polynomial.X ^ (n + 1) +
          recipS R (2 * n + 2) : R[X]) : R⟦X⟧) *
          invOfUnit ((1 - 4 * X) * (recipS R (n + 1) : R⟦X⟧) ^ 2) 1 := by
      rw [one_sub_four_X_mul_recipS_sq_mul_weightedBoundedDyckSeries]

/-- Low-height specialization at `n = 1` for the weighted generating series:
`(1 - X) ^ 2 * W_1(X) = 1 + X`. -/
theorem one_sub_X_sq_mul_weightedBoundedDyckSeries_one :
    (1 - X) ^ 2 * weightedBoundedDyckSeries R 1 = 1 + X := by
  have h := one_sub_four_X_mul_recipS_sq_mul_weightedBoundedDyckSeries (R := R) 1
  rw [recipS_two, recipS_four] at h
  have hL : ((1 - Polynomial.X : R[X]) : R⟦X⟧) = 1 - X := by
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
  have hR : (((-2 * ((1 : ℕ) : R[X]) - 3) * Polynomial.X ^ (1 + 1) +
      (1 - 3 * Polynomial.X + Polynomial.X ^ 2) : R[X]) : R⟦X⟧) = (1 - 4 * X) * (1 + X) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [Nat.cast_one, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    ring
  rw [hL, hR] at h
  exact mul_left_cancel_of_constantCoeff_one (f := 1 - 4 * X) (by simp)
    (by linear_combination h)

/-- Low-height specialization at `n = 2` for the weighted generating series:
`(1 - 2 * X) ^ 2 * W_2(X) = 1 - X + 2 * X ^ 2`. -/
theorem one_sub_two_X_sq_mul_weightedBoundedDyckSeries_two :
    (1 - 2 * X) ^ 2 * weightedBoundedDyckSeries R 2 = 1 - X + 2 * X ^ 2 := by
  have h := one_sub_four_X_mul_recipS_sq_mul_weightedBoundedDyckSeries (R := R) 2
  rw [recipS_three, recipS_six] at h
  have hL : ((1 - 2 * Polynomial.X : R[X]) : R⟦X⟧) = 1 - 2 * X := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sub, map_one, map_mul, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hR : (((-2 * ((2 : ℕ) : R[X]) - 3) * Polynomial.X ^ (2 + 1) +
      (1 - 5 * Polynomial.X + 6 * Polynomial.X ^ 2 - Polynomial.X ^ 3) : R[X]) : R⟦X⟧) =
      (1 - 4 * X) * (1 - X + 2 * X ^ 2) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [Nat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    ring
  rw [hL, hR] at h
  exact mul_left_cancel_of_constantCoeff_one (f := 1 - 4 * X) (by simp)
    (by linear_combination h)

end CommRing

/-! ### Rational representations over fields -/

section Field

variable {K : Type*} [Field K]

/-- Over any field `K`, `F_{n+1}(X) = (1 - X * F_n(X))⁻¹`. -/
theorem boundedDyckSeries_succ_eq_inv (n : ℕ) :
    boundedDyckSeries K (n + 1) = (1 - X * boundedDyckSeries K n)⁻¹ := by
  rw [boundedDyckSeries_succ_eq_invOfUnit, invOfUnit_eq']
  simp

/-- Over any field `K`, `F_n(X) = H_n(X) * H_{n+1}(X)⁻¹`. -/
theorem boundedDyckSeries_eq_recipS_div (n : ℕ) :
    boundedDyckSeries K n = (recipS K n : K⟦X⟧) * (recipS K (n + 1) : K⟦X⟧)⁻¹ := by
  rw [boundedDyckSeries_eq_recipS_mul_invOfUnit, invOfUnit_eq']
  simp

/-- Over any field `K`,
`W_n(X) = ((-2n - 3) * X^{n+1} + H_{2n+2}(X)) * ((1 - 4X) * H_{n+1}(X)^2)⁻¹`. -/
theorem weightedBoundedDyckSeries_eq_div (n : ℕ) :
    weightedBoundedDyckSeries K n =
      (((-2 * (n : K[X]) - 3) * Polynomial.X ^ (n + 1) +
        recipS K (2 * n + 2) : K[X]) : K⟦X⟧) *
        ((1 - 4 * X) * (recipS K (n + 1) : K⟦X⟧) ^ 2)⁻¹ := by
  rw [weightedBoundedDyckSeries_eq_mul_invOfUnit, invOfUnit_eq']
  simp

/-- Over any field `K`, `F_1(X) = (1 - X)⁻¹`. -/
theorem boundedDyckSeries_one_eq_inv :
    boundedDyckSeries K 1 = (1 - X)⁻¹ := by
  refine (eq_inv_iff_mul_eq_one (by simp)).mpr ?_
  rw [mul_comm]
  exact one_sub_X_mul_boundedDyckSeries_one

/-- Over any field `K`, `F_2(X) = (1 - X) * (1 - 2 * X)⁻¹`. -/
theorem boundedDyckSeries_two_eq_div :
    boundedDyckSeries K 2 = (1 - X) * (1 - 2 * X)⁻¹ := by
  refine (eq_mul_inv_iff_mul_eq (by simp)).mpr ?_
  rw [mul_comm]
  exact one_sub_two_X_mul_boundedDyckSeries_two

/-- Over any field `K`, `W_1(X) = (1 + X) * ((1 - X) ^ 2)⁻¹`. -/
theorem weightedBoundedDyckSeries_one_eq_div :
    weightedBoundedDyckSeries K 1 = (1 + X) * ((1 - X) ^ 2)⁻¹ := by
  refine (eq_mul_inv_iff_mul_eq (by simp)).mpr ?_
  rw [mul_comm]
  exact one_sub_X_sq_mul_weightedBoundedDyckSeries_one

/-- Over any field `K`, `W_2(X) = (1 - X + 2 * X ^ 2) * ((1 - 2 * X) ^ 2)⁻¹`. -/
theorem weightedBoundedDyckSeries_two_eq_div :
    weightedBoundedDyckSeries K 2 = (1 - X + 2 * X ^ 2) * ((1 - 2 * X) ^ 2)⁻¹ := by
  refine (eq_mul_inv_iff_mul_eq (by simp)).mpr ?_
  rw [mul_comm]
  exact one_sub_two_X_sq_mul_weightedBoundedDyckSeries_two

end Field

/-! ### Catalan truncation and strict lower bound witness -/

section Catalan

/-- For `k ≤ n`, the `k`-th coefficient of `boundedDyckSeries R n` equals `(catalan k : R)`
over any semiring `R`. -/
theorem coeff_boundedDyckSeries_eq_catalan_of_le {R : Type*} [Semiring R] {n k : ℕ} (h : k ≤ n) :
    coeff k (boundedDyckSeries R n) = (catalan k : R) := by
  rw [coeff_boundedDyckSeries, boundedDyckCount_eq_catalan_of_le h]

/-- Over `ℕ`, `boundedDyckSeries ℕ n` agrees with `catalanSeries` through degree `n`:
`trunc (n + 1) (boundedDyckSeries ℕ n) = trunc (n + 1) catalanSeries`. -/
theorem trunc_boundedDyckSeries_eq_trunc_catalanSeries (n : ℕ) :
    trunc (n + 1) (boundedDyckSeries ℕ n) = trunc (n + 1) catalanSeries := by
  ext k
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hk
  · rw [coeff_boundedDyckSeries, catalanSeries_coeff, Nat.cast_id,
      boundedDyckCount_eq_catalan_of_le (Nat.lt_succ_iff.mp hk)]
  · rfl

/-- Over any semiring `R`, `boundedDyckSeries R n` agrees with the cast of `catalanSeries`
through degree `n`. -/
theorem trunc_boundedDyckSeries_eq_trunc_map_catalanSeries (R : Type*) [Semiring R] (n : ℕ) :
    trunc (n + 1) (boundedDyckSeries R n) =
      trunc (n + 1) (catalanSeries.map (Nat.castRingHom R)) := by
  rw [← map_boundedDyckSeries (Nat.castRingHom R) n, trunc_map, trunc_map,
    trunc_boundedDyckSeries_eq_trunc_catalanSeries]

private def mountainWord : ℕ → DyckWord
  | 0 => 0
  | m + 1 => (mountainWord m).nest

private theorem semilength_mountainWord (m : ℕ) : (mountainWord m).semilength = m := by
  induction m with
  | zero => exact DyckWord.semilength_zero
  | succ m ih => rw [mountainWord, DyckWord.semilength_nest, ih]

private theorem height_mountainWord (m : ℕ) : (mountainWord m).height m = m := by
  induction m with
  | zero => exact DyckWord.height_zero _
  | succ m ih =>
    have hlen : m ≤ (mountainWord m).toList.length := by
      rw [← (mountainWord m).two_mul_semilength_eq_length, semilength_mountainWord]
      omega
    rw [mountainWord, height_nest_succ (mountainWord m) hlen, ih]

/-- For every height bound `n`, `boundedDyckCount n (n + 1) < catalan (n + 1)`. -/
theorem boundedDyckCount_succ_lt_catalan (n : ℕ) :
    boundedDyckCount n (n + 1) < catalan (n + 1) := by
  rw [boundedDyckCount_def, ← DyckWord.card_dyckWord_semilength_eq_catalan (n + 1),
    ← Finset.card_univ]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro hEq
  let d : {d : DyckWord // d.semilength = n + 1} :=
    ⟨mountainWord (n + 1), semilength_mountainWord (n + 1)⟩
  have hd_mem : d ∈ Finset.univ.filter
      (fun x : {d : DyckWord // d.semilength = n + 1} ↦ HeightBounded n x.1) := by
    rw [hEq]
    exact Finset.mem_univ d
  have hbd : HeightBounded n (mountainWord (n + 1)) := (Finset.mem_filter.mp hd_mem).2
  have hle := (heightBounded_def n _).mp hbd (n + 1)
  rw [height_mountainWord (n + 1)] at hle
  omega

/-- For every height bound `n`, there exists a degree `k` (namely `n + 1`) where the `k`-th
coefficient of `boundedDyckSeries ℕ n` differs from `catalan k`. -/
theorem exists_coeff_boundedDyckSeries_ne_catalan (n : ℕ) :
    ∃ k : ℕ, coeff k (boundedDyckSeries ℕ n) ≠ catalan k := by
  refine ⟨n + 1, ?_⟩
  rw [coeff_boundedDyckSeries]
  exact Nat.ne_of_lt (boundedDyckCount_succ_lt_catalan n)

/-- For every height bound `n`, `boundedDyckSeries ℕ n ≠ catalanSeries`. -/
theorem boundedDyckSeries_ne_catalanSeries (n : ℕ) :
    boundedDyckSeries ℕ n ≠ catalanSeries := by
  intro h
  obtain ⟨k, hk⟩ := exists_coeff_boundedDyckSeries_ne_catalan n
  have hcoeff := congrArg (coeff k) h
  rw [catalanSeries_coeff] at hcoeff
  exact hk hcoeff

end Catalan

end PaperLib.PowerSeries

end
