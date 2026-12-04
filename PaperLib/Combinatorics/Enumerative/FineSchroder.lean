module

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.Schroder
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Schroder

import PaperLib.Combinatorics.Enumerative.SchroderPath
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Schröder and Fine Numbers: Binomial Bridges, Recurrences, and Generating Series

This module develops reusable arithmetic, binomial, recurrence, and formal generating-series
infrastructure for the large Schröder numbers `Nat.largeSchroder` (OEIS A006318), the unshifted
small Schröder numbers `PaperLib.Nat.littleSchroder` (OEIS A001003, bridging Mathlib's shifted
`Nat.smallSchroder`), and the Fine numbers `PaperLib.Nat.fineNumber` (OEIS A000957:
`1, 0, 1, 2, 6, 18, ...`):

1. **Schröder number bridges and small Schröder indexing**:
   - `PaperLib.Nat.largeSchroder_eq_sum_choose_catalan`: Catalan-binomial expansion
     `Nat.largeSchroder n = ∑ k ∈ Finset.range (n + 1), (n + k).choose (2 * k) * catalan k`.
   - `PaperLib.Rat.largeSchroder_eq_div_sum_choose`: for `1 ≤ n`,
     `(Nat.largeSchroder n : ℚ) =`
     `(∑ k ∈ Finset.Icc 1 n, (2 ^ k * n.choose k * n.choose (k - 1) : ℚ)) / n`
     (via `PaperLib.Nat.mul_largeSchroder_eq_sum_choose` from
     `PaperLib.Combinatorics.Enumerative.SchroderPath`).
   - `PaperLib.Nat.littleSchroder`: unshifted small Schröder numbers
     `PaperLib.Nat.littleSchroder n = Nat.smallSchroder (n + 1)` (`1, 1, 3, 11, 45, ...`),
     satisfying `2 * PaperLib.Nat.littleSchroder n = Nat.largeSchroder n` for `1 ≤ n`
     (`PaperLib.Nat.two_mul_littleSchroder_eq_largeSchroder`), together with the index-shift
     witness `PaperLib.Nat.not_forall_two_mul_smallSchroder_eq_largeSchroder`.
2. **Schröder formal generating series**:
   - `PaperLib.PowerSeries.largeSchroderSeriesOver`: scalar extension of Mathlib's
     `PowerSeries.largeSchroderSeries` to any semiring `R`, satisfying the quadratic equation
     `X * largeSchroderSeriesOver R ^ 2 - (1 - X) * largeSchroderSeriesOver R + 1 = 0`
     (`PaperLib.PowerSeries.largeSchroderSeriesOver_quadratic_eq`), discriminant identity
     `PaperLib.PowerSeries.one_sub_X_sub_two_mul_X_mul_largeSchroderSeriesOver_sq`, and square-root
     formula `PaperLib.PowerSeries.one_sub_X_sub_two_mul_X_mul_largeSchroderSeriesOver_eq_posSqrt`.
   - `PaperLib.PowerSeries.littleSchroderSeries` and
     `PaperLib.PowerSeries.shiftedSmallSchroderSeries`: generating series for
     `PaperLib.Nat.littleSchroder` and `Nat.smallSchroder`, with
     `PaperLib.PowerSeries.two_mul_littleSchroderSeries_eq`,
     `PaperLib.PowerSeries.littleSchroderSeries_quadratic_eq`, and
     `PaperLib.PowerSeries.one_add_X_sub_four_mul_X_mul_littleSchroderSeries_eq_posSqrt`.
3. **Fine numbers (`PaperLib.Nat.fineNumber`) and Fine series (`PaperLib.PowerSeries.fineSeries`)**:
   - `PaperLib.Nat.fineNumber`: defined via the closed binomial alternating-sum formula
     `3 * ∑ k ∈ Finset.range (n / 2 + 1), (2 * n - 2 * k).choose n - (2 * n + 2).choose (n + 1)`
     for all `n : ℕ` (`1, 0, 1, 2, 6, 18, ...`), together with non-truncation
     `PaperLib.Nat.two_mul_choose_le_three_mul_sum_choose`, the unconditional first-order Catalan
     relation `2 * fineNumber (n + 1) + fineNumber n = catalan (n + 1)`
     (`PaperLib.Nat.two_mul_fineNumber_succ_add`), the Catalan convolution recurrence
     `PaperLib.Nat.fineNumber_succ_eq_catalan_sub_sum`, and the alternating dyadic Catalan
     formula `PaperLib.Nat.fineNumber_succ_eq_half_sum`.
   - `PaperLib.PowerSeries.fineSeries`: formal generating series over any semiring `R`, satisfying
     `PaperLib.PowerSeries.two_add_X_mul_fineSeries`,
     `PaperLib.PowerSeries.one_add_X_mul_catalanSeries_mul_fineSeries`, and
     `PaperLib.PowerSeries.two_mul_X_mul_two_add_X_mul_fineSeries_eq_posSqrt`.

## Main definitions

- `PaperLib.Nat.littleSchroder`, `PaperLib.Nat.fineNumber`.
- `PaperLib.PowerSeries.largeSchroderSeriesOver`, `PaperLib.PowerSeries.littleSchroderSeries`,
  `PaperLib.PowerSeries.shiftedSmallSchroderSeries`, `PaperLib.PowerSeries.fineSeries`.

## Main results

- `PaperLib.Nat.two_mul_littleSchroder_eq_largeSchroder`,
  `PaperLib.Nat.littleSchroder_eq_largeSchroder_div_two`,
  `PaperLib.Nat.not_forall_two_mul_smallSchroder_eq_largeSchroder`,
  `PaperLib.Nat.largeSchroder_eq_sum_choose_catalan`,
  `PaperLib.Rat.largeSchroder_eq_div_sum_choose`.
- `PaperLib.PowerSeries.largeSchroderSeriesOver_eq`,
  `PaperLib.PowerSeries.eq_largeSchroderSeriesOver_iff`,
  `PaperLib.PowerSeries.largeSchroderSeriesOver_quadratic_eq`,
  `PaperLib.PowerSeries.two_mul_littleSchroderSeries_eq`,
  `PaperLib.PowerSeries.littleSchroderSeries_quadratic_eq`,
  `PaperLib.PowerSeries.shiftedSmallSchroderSeries_eq_one_add_X_mul_littleSchroderSeries`,
  `PaperLib.PowerSeries.two_mul_shiftedSmallSchroderSeries_eq`,
  `PaperLib.PowerSeries.shiftedSmallSchroderSeries_quadratic_eq`,
  `PaperLib.PowerSeries.one_sub_X_sub_two_mul_X_mul_largeSchroderSeriesOver_sq`,
  `PaperLib.PowerSeries.one_sub_X_sub_two_mul_X_mul_largeSchroderSeriesOver_eq_posSqrt`,
  `PaperLib.PowerSeries.one_add_X_sub_four_mul_X_mul_littleSchroderSeries_eq_posSqrt`,
  `PaperLib.PowerSeries.five_add_X_sub_four_mul_shiftedSmallSchroderSeries_eq_posSqrt`.
- `PaperLib.Nat.two_mul_choose_le_three_mul_sum_choose`,
  `PaperLib.Nat.two_mul_fineNumber_succ_add`, `PaperLib.Nat.fineNumber_le_catalan`,
  `PaperLib.Nat.sum_range_catalan_mul_fineNumber_le`,
  `PaperLib.Nat.fineNumber_succ_eq_catalan_sub_sum`, `PaperLib.Nat.fineNumber_succ_eq_half_sum`.
- `PaperLib.PowerSeries.two_add_X_mul_fineSeries`,
  `PaperLib.PowerSeries.one_add_X_mul_catalanSeries_mul_fineSeries`,
  `PaperLib.PowerSeries.two_mul_X_mul_two_add_X_mul_fineSeries_eq_posSqrt`.

## References

- E. Deutsch, *A bijective proof of the equation linking the Schröder numbers, large and small*,
  Discrete Math. 241 (2001), 235–240, DOI `10.1016/s0012-365x(01)00122-4`.
- E. Deutsch and L. Shapiro, *A survey of the Fine numbers*, Discrete Math. 241 (2001),
  241–265, DOI `10.1016/s0012-365x(01)00121-2`.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  DOI `10.1017/cbo9780511801655`.
- L. W. Shapiro and R. A. Sulanke, *Bijections for the Schröder numbers*, Math. Mag. 73 (2000),
  369–376, DOI `10.1080/0025570x.2000.11996878`.
- R. P. Stanley, *Catalan Numbers*, Cambridge University Press (2015),
  DOI `10.1017/cbo9781139871495`.
- Z.-W. Sun, *On Delannoy numbers and Schröder numbers*, J. Number Theory 131 (2011), 2387–2397,
  DOI `10.1016/j.jnt.2011.06.005`.
-/

public section

open Finset
open scoped PowerSeries

namespace PaperLib

/-! ### Small Schröder indexing and concrete Schröder values -/

namespace Nat

/-- The unshifted small Schröder number $s_n$ (OEIS A001003, with $s_0 = 1, s_1 = 1, s_2 = 3,
s_3 = 11, \dots$), defined in terms of Mathlib's shifted `Nat.smallSchroder` by
`PaperLib.Nat.littleSchroder n = Nat.smallSchroder (n + 1)`. For all $n \ge 1$, $2 s_n = L_n$. -/
@[expose, oeis A001003]
def littleSchroder (n : ℕ) : ℕ :=
  _root_.Nat.smallSchroder (n + 1)

/-- Definitional unfolding lemma for `PaperLib.Nat.littleSchroder`. -/
theorem littleSchroder_def (n : ℕ) : littleSchroder n = _root_.Nat.smallSchroder (n + 1) := rfl

/-- The zeroth unshifted small Schröder number is `1`. -/
@[simp]
theorem littleSchroder_zero : littleSchroder 0 = 1 := by
  rw [littleSchroder_def, _root_.Nat.smallSchroder_one]

/-- The first unshifted small Schröder number is `1`. -/
@[simp]
theorem littleSchroder_one : littleSchroder 1 = 1 := by
  rw [littleSchroder_def, _root_.Nat.smallSchroder_succ_eq_largeSchroder_div_two one_ne_zero,
    _root_.Nat.largeSchroder_one]

/-- For every `1 ≤ n`, twice the `n`-th unshifted small Schröder number equals the `n`-th large
Schröder number: `2 * PaperLib.Nat.littleSchroder n = Nat.largeSchroder n`. -/
theorem two_mul_littleSchroder_eq_largeSchroder {n : ℕ} (hn : 1 ≤ n) :
    2 * littleSchroder n = _root_.Nat.largeSchroder n := by
  rw [littleSchroder_def]
  exact _root_.Nat.two_mul_smallSchroder_succ (by omega)

/-- For every `1 ≤ n`, `PaperLib.Nat.littleSchroder n = Nat.largeSchroder n / 2`. -/
theorem littleSchroder_eq_largeSchroder_div_two {n : ℕ} (hn : 1 ≤ n) :
    littleSchroder n = _root_.Nat.largeSchroder n / 2 := by
  rw [littleSchroder_def]
  exact _root_.Nat.smallSchroder_succ_eq_largeSchroder_div_two (by omega)

private lemma largeSchroder_succ_range (n : ℕ) :
    _root_.Nat.largeSchroder (n + 1) =
      _root_.Nat.largeSchroder n +
        ∑ i ∈ Finset.range (n + 1),
          _root_.Nat.largeSchroder i * _root_.Nat.largeSchroder (n - i) := by
  rw [_root_.Nat.largeSchroder_succ, ← _root_.Nat.Iio_eq_range, Finset.Iio_add_one_eq_Iic]

private lemma largeSchroder_three_eq : _root_.Nat.largeSchroder 3 = 22 := by
  rw [largeSchroder_succ_range]
  simp [Finset.sum_range_succ]

/-- Concrete evaluation `Nat.smallSchroder 2 = 1` for Mathlib's shifted sequence. -/
theorem smallSchroder_two_eq : _root_.Nat.smallSchroder 2 = 1 := by
  rw [_root_.Nat.smallSchroder_succ_eq_largeSchroder_div_two one_ne_zero,
    _root_.Nat.largeSchroder_one]

/-- Concrete evaluation `Nat.smallSchroder 3 = 3` for Mathlib's shifted sequence. -/
theorem smallSchroder_three_eq : _root_.Nat.smallSchroder 3 = 3 := by
  rw [_root_.Nat.smallSchroder_succ_eq_largeSchroder_div_two (by decide),
    _root_.Nat.largeSchroder_two]

/-- Concrete evaluation `Nat.smallSchroder 4 = 11` for Mathlib's shifted sequence. -/
theorem smallSchroder_four_eq : _root_.Nat.smallSchroder 4 = 11 := by
  rw [_root_.Nat.smallSchroder_succ_eq_largeSchroder_div_two (by decide), largeSchroder_three_eq]

/-- Concrete evaluation $s_2 = 3$ for the second unshifted small Schröder number. -/
@[simp]
theorem littleSchroder_two : littleSchroder 2 = 3 := by
  rw [littleSchroder_def, smallSchroder_three_eq]

/-- Concrete evaluation $s_3 = 11$ for the third unshifted small Schröder number. -/
@[simp]
theorem littleSchroder_three : littleSchroder 3 = 11 := by
  rw [littleSchroder_def, smallSchroder_four_eq]

/-- Sharpness witness for Mathlib's shifted indexing: at `n = 2`,
`2 * Nat.smallSchroder 2 = 2 ≠ 6 = Nat.largeSchroder 2`. -/
theorem two_mul_smallSchroder_two_ne_largeSchroder_two :
    2 * _root_.Nat.smallSchroder 2 ≠ _root_.Nat.largeSchroder 2 := by
  rw [smallSchroder_two_eq, _root_.Nat.largeSchroder_two]
  omega

/-- Because `Nat.smallSchroder` in Mathlib is shifted by one index
(`smallSchroder (n + 1) = L_n / 2` for `n ≥ 1`), the unshifted identity
`2 * smallSchroder n = largeSchroder n` does not hold for all `1 ≤ n`. -/
theorem not_forall_two_mul_smallSchroder_eq_largeSchroder :
    ¬ ∀ n : ℕ, 1 ≤ n → 2 * _root_.Nat.smallSchroder n = _root_.Nat.largeSchroder n := by
  intro h
  exact two_mul_smallSchroder_two_ne_largeSchroder_two (h 2 (by omega))

end Nat

/-! ### Schröder formal generating series -/

namespace PowerSeries

open _root_.PowerSeries

section Semiring

variable (R : Type*) [Semiring R]

/-- Scalar extension of Mathlib's `PowerSeries.largeSchroderSeries` to an arbitrary semiring `R`:
$\sum_{n \ge 0} L_n X^n \in R\llbracket X \rrbracket$. -/
@[expose] noncomputable def largeSchroderSeriesOver : R⟦X⟧ :=
  largeSchroderSeries.map (_root_.Nat.castRingHom R)

/-- Unfolding formula for `PaperLib.PowerSeries.largeSchroderSeriesOver`. -/
theorem largeSchroderSeriesOver_def :
    largeSchroderSeriesOver R = largeSchroderSeries.map (_root_.Nat.castRingHom R) := rfl

variable {R}

/-- The `n`-th coefficient of `PaperLib.PowerSeries.largeSchroderSeriesOver R` is
`(Nat.largeSchroder n : R)`. -/
@[simp]
theorem coeff_largeSchroderSeriesOver (n : ℕ) :
    coeff n (largeSchroderSeriesOver R) = (_root_.Nat.largeSchroder n : R) := by
  rw [largeSchroderSeriesOver_def, coeff_map, coeff_largeSchroderSeries]
  rfl

/-- The constant coefficient of `PaperLib.PowerSeries.largeSchroderSeriesOver R` is `1`. -/
@[simp]
theorem constantCoeff_largeSchroderSeriesOver :
    constantCoeff (largeSchroderSeriesOver R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_largeSchroderSeriesOver,
    _root_.Nat.largeSchroder_zero, _root_.Nat.cast_one]

/-- Semiring homomorphisms preserve `PaperLib.PowerSeries.largeSchroderSeriesOver`. -/
@[simp]
theorem map_largeSchroderSeriesOver {S : Type*} [Semiring S] (φ : R →+* S) :
    (largeSchroderSeriesOver R).map φ = largeSchroderSeriesOver S := by
  ext n
  simp

variable (R)

/-- Over any semiring `R`, `PaperLib.PowerSeries.largeSchroderSeriesOver R` satisfies
`L = 1 + X * L + X * L ^ 2`. -/
theorem largeSchroderSeriesOver_eq :
    largeSchroderSeriesOver R =
      1 + X * largeSchroderSeriesOver R + X * largeSchroderSeriesOver R ^ 2 := by
  have h := congrArg (_root_.PowerSeries.map (_root_.Nat.castRingHom R))
    largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  simpa [largeSchroderSeriesOver_def] using h

variable {R}

private lemma coeff_succ_X_mul_add_X_mul_sq (F : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (1 + X * F + X * F ^ 2) =
      coeff n F + ∑ i ∈ Finset.range (n + 1), coeff i F * coeff (n - i) F := by
  rw [map_add, map_add, coeff_one, ite_eq_right n.succ_ne_zero, zero_add, coeff_succ_X_mul,
    coeff_succ_X_mul, sq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ coeff x F * coeff y F)]

/-- Over any semiring `R`, a formal power series `F : R⟦X⟧` equals `largeSchroderSeriesOver R`
if and only if `F = 1 + X * F + X * F ^ 2`. -/
theorem eq_largeSchroderSeriesOver_iff {F : R⟦X⟧} :
    F = largeSchroderSeriesOver R ↔ F = 1 + X * F + X * F ^ 2 := by
  constructor
  · rintro rfl
    exact largeSchroderSeriesOver_eq R
  · intro hF
    have hcoeff : ∀ n : ℕ, coeff n F = (_root_.Nat.largeSchroder n : R) := by
      intro n
      induction n using _root_.Nat.strong_induction_on with
      | ind n ih =>
        cases n with
        | zero =>
          have h0 := congrArg (coeff 0) hF
          simpa using h0
        | succ m =>
          have hm := congrArg (coeff (m + 1)) hF
          rw [coeff_succ_X_mul_add_X_mul_sq] at hm
          rw [hm, ih m (_root_.Nat.lt_succ_self m), Nat.largeSchroder_succ_range,
            _root_.Nat.cast_add, _root_.Nat.cast_sum]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : i < m + 1 := Finset.mem_range.mp hi
          rw [ih i him, ih (m - i) (by omega), _root_.Nat.cast_mul]
    ext n
    rw [hcoeff n, coeff_largeSchroderSeriesOver]

variable (R)

/-- Ordinary generating series $\sum_{n \ge 0} s_n X^n \in R\llbracket X \rrbracket$ of the
unshifted small Schröder numbers `PaperLib.Nat.littleSchroder` over a semiring `R`. -/
@[expose] def littleSchroderSeries : R⟦X⟧ :=
  mk fun n ↦ (Nat.littleSchroder n : R)

/-- Unfolding formula for `PaperLib.PowerSeries.littleSchroderSeries`. -/
theorem littleSchroderSeries_def :
    littleSchroderSeries R = mk fun n ↦ (Nat.littleSchroder n : R) := rfl

variable {R}

/-- The `n`-th coefficient of `PaperLib.PowerSeries.littleSchroderSeries R` is
`(PaperLib.Nat.littleSchroder n : R)`. -/
@[simp]
theorem coeff_littleSchroderSeries (n : ℕ) :
    coeff n (littleSchroderSeries R) = (Nat.littleSchroder n : R) :=
  coeff_mk n _

/-- The constant coefficient of `PaperLib.PowerSeries.littleSchroderSeries R` is `1`. -/
@[simp]
theorem constantCoeff_littleSchroderSeries :
    constantCoeff (littleSchroderSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_littleSchroderSeries, Nat.littleSchroder_zero,
    _root_.Nat.cast_one]

/-- Semiring homomorphisms preserve `PaperLib.PowerSeries.littleSchroderSeries`. -/
@[simp]
theorem map_littleSchroderSeries {S : Type*} [Semiring S] (φ : R →+* S) :
    (littleSchroderSeries R).map φ = littleSchroderSeries S := by
  ext n
  simp

variable (R)

/-- Ordinary generating series
$\sum_{n \ge 0} \mathrm{smallSchroder}(n)\, X^n \in R\llbracket X \rrbracket$
of Mathlib's shifted small Schröder sequence over a semiring `R`. -/
@[expose] def shiftedSmallSchroderSeries : R⟦X⟧ :=
  mk fun n ↦ (_root_.Nat.smallSchroder n : R)

/-- Unfolding formula for `PaperLib.PowerSeries.shiftedSmallSchroderSeries`. -/
theorem shiftedSmallSchroderSeries_def :
    shiftedSmallSchroderSeries R = mk fun n ↦ (_root_.Nat.smallSchroder n : R) := rfl

variable {R}

/-- The `n`-th coefficient of `PaperLib.PowerSeries.shiftedSmallSchroderSeries R` is
`(Nat.smallSchroder n : R)`. -/
@[simp]
theorem coeff_shiftedSmallSchroderSeries (n : ℕ) :
    coeff n (shiftedSmallSchroderSeries R) = (_root_.Nat.smallSchroder n : R) :=
  coeff_mk n _

/-- The constant coefficient of `PaperLib.PowerSeries.shiftedSmallSchroderSeries R` is `1`. -/
@[simp]
theorem constantCoeff_shiftedSmallSchroderSeries :
    constantCoeff (shiftedSmallSchroderSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_shiftedSmallSchroderSeries,
    _root_.Nat.smallSchroder_zero, _root_.Nat.cast_one]

/-- Semiring homomorphisms preserve `PaperLib.PowerSeries.shiftedSmallSchroderSeries`. -/
@[simp]
theorem map_shiftedSmallSchroderSeries {S : Type*} [Semiring S] (φ : R →+* S) :
    (shiftedSmallSchroderSeries R).map φ = shiftedSmallSchroderSeries S := by
  ext n
  simp

variable (R)

/-- Relationship between Mathlib's shifted series
`PaperLib.PowerSeries.shiftedSmallSchroderSeries R` and
`PaperLib.PowerSeries.littleSchroderSeries R`:
`shiftedSmallSchroderSeries R = 1 + X * littleSchroderSeries R`. -/
theorem shiftedSmallSchroderSeries_eq_one_add_X_mul_littleSchroderSeries :
    shiftedSmallSchroderSeries R = 1 + X * littleSchroderSeries R := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [coeff_succ_X_mul, Nat.littleSchroder_def]

end Semiring

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- Over any commutative semiring `R`,
`2 * littleSchroderSeries R = 1 + largeSchroderSeriesOver R`. -/
theorem two_mul_littleSchroderSeries_eq :
    2 * littleSchroderSeries R = 1 + largeSchroderSeriesOver R := by
  ext n
  cases n with
  | zero =>
    simp [two_mul]
  | succ n =>
    have h := Nat.two_mul_littleSchroder_eq_largeSchroder (_root_.Nat.succ_pos n)
    have hR : (2 : R) * (Nat.littleSchroder (n + 1) : R) =
        (_root_.Nat.largeSchroder (n + 1) : R) := by
      simpa [_root_.Nat.cast_mul, _root_.Nat.cast_ofNat] using
        congrArg (_root_.Nat.cast : ℕ → R) h
    simp [coeff_ofNat_mul, coeff_one, hR]

/-- Over any commutative semiring `R`,
`2 * shiftedSmallSchroderSeries R = 2 + X + X * largeSchroderSeriesOver R`. -/
theorem two_mul_shiftedSmallSchroderSeries_eq :
    2 * shiftedSmallSchroderSeries R = 2 + X + X * largeSchroderSeriesOver R := by
  rw [shiftedSmallSchroderSeries_eq_one_add_X_mul_littleSchroderSeries]
  calc
    2 * (1 + X * littleSchroderSeries R)
        = 2 + X * (2 * littleSchroderSeries R) := by ring
    _ = 2 + X * (1 + largeSchroderSeriesOver R) := by rw [two_mul_littleSchroderSeries_eq]
    _ = 2 + X + X * largeSchroderSeriesOver R := by ring

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- Quadratic functional equation for `PaperLib.PowerSeries.largeSchroderSeriesOver R` over any
commutative ring `R`: `X * L ^ 2 - (1 - X) * L + 1 = 0`. -/
theorem largeSchroderSeriesOver_quadratic_eq :
    X * largeSchroderSeriesOver R ^ 2 - (1 - X) * largeSchroderSeriesOver R + 1 = 0 := by
  have h := largeSchroderSeriesOver_eq R
  linear_combination -h

/-- Quadratic functional equation for `PaperLib.PowerSeries.littleSchroderSeries R` over any
commutative ring `R`: `2 * X * s ^ 2 - (1 + X) * s + 1 = 0`. -/
theorem littleSchroderSeries_quadratic_eq :
    2 * X * littleSchroderSeries R ^ 2 - (1 + X) * littleSchroderSeries R + 1 = 0 := by
  have h2_int :
      2 * (2 * X * littleSchroderSeries ℤ ^ 2 - (1 + X) * littleSchroderSeries ℤ + 1) = 0 := by
    have hLz := largeSchroderSeriesOver_quadratic_eq ℤ
    have hsz := two_mul_littleSchroderSeries_eq ℤ
    have hLz' : largeSchroderSeriesOver ℤ = 2 * littleSchroderSeries ℤ - 1 := by
      linear_combination -hsz
    rw [hLz'] at hLz
    linear_combination hLz
  have h2_ne : (2 : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp only [map_ofNat, map_zero] at hc
    omega
  have hz : 2 * X * littleSchroderSeries ℤ ^ 2 - (1 + X) * littleSchroderSeries ℤ + 1 = 0 :=
    (mul_eq_zero.mp h2_int).resolve_left h2_ne
  have hmap := congrArg (_root_.PowerSeries.map (Int.castRingHom R)) hz
  simpa [map_ofNat] using hmap

/-- Quadratic functional equation for Mathlib's shifted series
`PaperLib.PowerSeries.shiftedSmallSchroderSeries R` over any commutative ring `R`:
`2 * F ^ 2 - (5 + X) * F + (3 + 2 * X) = 0`. -/
theorem shiftedSmallSchroderSeries_quadratic_eq :
    2 * shiftedSmallSchroderSeries R ^ 2 - (5 + X) * shiftedSmallSchroderSeries R + (3 + 2 * X) =
      0 := by
  have hs := littleSchroderSeries_quadratic_eq R
  rw [shiftedSmallSchroderSeries_eq_one_add_X_mul_littleSchroderSeries]
  linear_combination X * hs

/-- Discriminant square identity `(1 - X - 2 * X * L) ^ 2 = 1 - 6 * X + X ^ 2` over any
commutative ring `R`. -/
theorem one_sub_X_sub_two_mul_X_mul_largeSchroderSeriesOver_sq :
    (1 - X - 2 * X * largeSchroderSeriesOver R) ^ 2 = 1 - 6 * X + X ^ 2 := by
  linear_combination 4 * X * largeSchroderSeriesOver_quadratic_eq R

/-- Explicit square-root evaluation `1 - X - 2 * X * L = PowerSeries.posSqrt (1 - 6 * X + X ^ 2)`
over any commutative ring `R` in which `2` is invertible. -/
theorem one_sub_X_sub_two_mul_X_mul_largeSchroderSeriesOver_eq_posSqrt [Invertible (2 : R)] :
    1 - X - 2 * X * largeSchroderSeriesOver R = posSqrt (1 - 6 * X + X ^ 2) := by
  refine eq_posSqrt_of_sq_eq ?_ (one_sub_X_sub_two_mul_X_mul_largeSchroderSeriesOver_sq R)
  simp

/-- Explicit square-root evaluation for `PaperLib.PowerSeries.littleSchroderSeries R`:
`1 + X - 4 * X * s = PowerSeries.posSqrt (1 - 6 * X + X ^ 2)` whenever `2` is invertible in `R`. -/
theorem one_add_X_sub_four_mul_X_mul_littleSchroderSeries_eq_posSqrt [Invertible (2 : R)] :
    1 + X - 4 * X * littleSchroderSeries R = posSqrt (1 - 6 * X + X ^ 2) := by
  rw [← one_sub_X_sub_two_mul_X_mul_largeSchroderSeriesOver_eq_posSqrt R]
  have hs := two_mul_littleSchroderSeries_eq R
  linear_combination -2 * X * hs

/-- Explicit square-root evaluation for Mathlib's shifted series
`PaperLib.PowerSeries.shiftedSmallSchroderSeries R`:
`5 + X - 4 * F = PowerSeries.posSqrt (1 - 6 * X + X ^ 2)` whenever `2` is invertible in `R`. -/
theorem five_add_X_sub_four_mul_shiftedSmallSchroderSeries_eq_posSqrt [Invertible (2 : R)] :
    5 + X - 4 * shiftedSmallSchroderSeries R = posSqrt (1 - 6 * X + X ^ 2) := by
  rw [← one_add_X_sub_four_mul_X_mul_littleSchroderSeries_eq_posSqrt R,
    shiftedSmallSchroderSeries_eq_one_add_X_mul_littleSchroderSeries]
  ring

end CommRing

end PowerSeries

/-! ### Binomial and Catalan expansions for large Schröder numbers -/

namespace Nat

private lemma coeff_X_pow_mul_of_lt {R : Type*} [Semiring R] {m d : ℕ} (hmd : m < d)
    (f : R⟦X⟧) : _root_.PowerSeries.coeff m (_root_.PowerSeries.X ^ d * f) = 0 := by
  rw [_root_.PowerSeries.coeff_mul, Finset.sum_eq_zero]
  intro ⟨a, b⟩ hab
  rw [Finset.mem_antidiagonal] at hab
  rw [_root_.PowerSeries.coeff_X_pow, ite_eq_right (by omega), zero_mul]

/-- Catalan-binomial expansion of the `n`-th large Schröder number:
`Nat.largeSchroder n = ∑ k ∈ Finset.range (n + 1), (n + k).choose (2 * k) * catalan k`. -/
theorem largeSchroder_eq_sum_choose_catalan (n : ℕ) :
    _root_.Nat.largeSchroder n =
      ∑ k ∈ Finset.range (n + 1), (n + k).choose (2 * k) * catalan k := by
  let g : ℤ⟦X⟧ := _root_.PowerSeries.mk 1
  let u : ℤ⟦X⟧ := _root_.PowerSeries.X * g ^ 2
  let C_Z : ℤ⟦X⟧ := _root_.PowerSeries.catalanSeries.map (_root_.Nat.castRingHom ℤ)
  let S : ℤ⟦X⟧ := g * C_Z.subst u
  have hu : _root_.PowerSeries.HasSubst u :=
    _root_.PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have hg : (1 - _root_.PowerSeries.X) * g = 1 := by
    rw [mul_comm]
    exact _root_.PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  have hCS : (1 - _root_.PowerSeries.X) * S = C_Z.subst u := by
    calc
      (1 - _root_.PowerSeries.X) * S = ((1 - _root_.PowerSeries.X) * g) * C_Z.subst u := by
        dsimp [S]
        ring
      _ = C_Z.subst u := by rw [hg, one_mul]
  have hCeq : C_Z ^ 2 * _root_.PowerSeries.X + 1 = C_Z := by
    have h := congrArg (_root_.PowerSeries.map (_root_.Nat.castRingHom ℤ))
      _root_.PowerSeries.catalanSeries_sq_mul_X_add_one
    simpa [C_Z] using h
  have hSeq : C_Z.subst u ^ 2 * u + 1 = C_Z.subst u := by
    have h := congrArg (_root_.PowerSeries.substAlgHom hu) hCeq
    simp only [map_add, map_mul, map_pow, map_one, _root_.PowerSeries.coe_substAlgHom,
      _root_.PowerSeries.subst_X hu] at h
    exact h
  have hS_eq : S = PowerSeries.largeSchroderSeriesOver ℤ := by
    refine PowerSeries.eq_largeSchroderSeriesOver_iff.mpr ?_
    have h1 : C_Z.subst u ^ 2 * u = _root_.PowerSeries.X * S ^ 2 := by
      calc
        C_Z.subst u ^ 2 * u =
            ((1 - _root_.PowerSeries.X) * S) ^ 2 * (_root_.PowerSeries.X * g ^ 2) := by
          rw [hCS]
        _ = _root_.PowerSeries.X * ((1 - _root_.PowerSeries.X) * g) ^ 2 * S ^ 2 := by ring
        _ = _root_.PowerSeries.X * S ^ 2 := by rw [hg, one_pow, mul_one]
    rw [h1, ← hCS] at hSeq
    linear_combination -hSeq
  have hgu : ∀ d : ℕ, d ≤ n →
      _root_.PowerSeries.coeff n (g * u ^ d) = (((n + d).choose (2 * d) : ℕ) : ℤ) := by
    intro d hdn
    have hpow : g * u ^ d = _root_.PowerSeries.X ^ d * g ^ (2 * d + 1) := by
      dsimp [u]
      rw [mul_pow, ← pow_mul]
      ring
    rw [hpow]
    conv_lhs => rw [← _root_.Nat.add_sub_cancel' hdn, add_comm d (n - d)]
    rw [_root_.PowerSeries.coeff_X_pow_mul, _root_.PowerSeries.mk_one_pow_eq_mk_choose_add,
      _root_.PowerSeries.coeff_mk, show 2 * d + (n - d) = n + d by omega]
  have hmul_one_left : ∀ F : ℤ⟦X⟧,
      _root_.PowerSeries.coeff n (g * F) =
        ∑ m ∈ Finset.range (n + 1), _root_.PowerSeries.coeff m F := by
    intro F
    rw [_root_.PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ _root_.PowerSeries.coeff x g * _root_.PowerSeries.coeff y F)]
    simp only [g, _root_.PowerSeries.coeff_mk, Pi.one_apply, one_mul]
    exact Finset.sum_range_reflect (fun m ↦ _root_.PowerSeries.coeff m F) (n + 1)
  have hcoeff_S : _root_.PowerSeries.coeff n S =
      ∑ d ∈ Finset.range (n + 1), (((n + d).choose (2 * d) * catalan d : ℕ) : ℤ) := by
    have hsub : ∀ m ∈ Finset.range (n + 1),
        _root_.PowerSeries.coeff m (C_Z.subst u) =
          ∑ d ∈ Finset.range (n + 1),
            (catalan d : ℤ) * _root_.PowerSeries.coeff m (u ^ d) := by
      intro m hm
      have hmn : m < n + 1 := Finset.mem_range.mp hm
      have hCz : ∀ d : ℕ, _root_.PowerSeries.coeff d C_Z = (catalan d : ℤ) :=
        fun d ↦ by simp [C_Z]
      rw [_root_.PowerSeries.coeff_subst' hu]
      simp_rw [smul_eq_mul, hCz]
      refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hdn
      have hmd : m < d := by omega
      have hud : u ^ d = _root_.PowerSeries.X ^ d * g ^ (2 * d) := by
        dsimp [u]
        rw [mul_pow, ← pow_mul]
      rw [Function.mem_support, hud, coeff_X_pow_mul_of_lt hmd, mul_zero] at hd
      exact hd rfl
    calc
      _root_.PowerSeries.coeff n S
          = _root_.PowerSeries.coeff n (g * C_Z.subst u) := rfl
      _ = ∑ m ∈ Finset.range (n + 1), _root_.PowerSeries.coeff m (C_Z.subst u) :=
          hmul_one_left (C_Z.subst u)
      _ = ∑ m ∈ Finset.range (n + 1),
            ∑ d ∈ Finset.range (n + 1),
              (catalan d : ℤ) * _root_.PowerSeries.coeff m (u ^ d) := by
          exact Finset.sum_congr rfl fun m hm ↦ hsub m hm
      _ = ∑ d ∈ Finset.range (n + 1),
            (catalan d : ℤ) *
              ∑ m ∈ Finset.range (n + 1), _root_.PowerSeries.coeff m (u ^ d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ d ∈ Finset.range (n + 1),
            (catalan d : ℤ) * _root_.PowerSeries.coeff n (g * u ^ d) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [hmul_one_left (u ^ d)]
      _ = ∑ d ∈ Finset.range (n + 1),
            (((n + d).choose (2 * d) * catalan d : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [hgu d (_root_.Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))]
          push_cast
          ring
  have hcast : (_root_.Nat.largeSchroder n : ℤ) =
      ((∑ k ∈ Finset.range (n + 1), (n + k).choose (2 * k) * catalan k : ℕ) : ℤ) := by
    rw [← PowerSeries.coeff_largeSchroderSeriesOver (R := ℤ) n, ← hS_eq, hcoeff_S,
      _root_.Nat.cast_sum]
  exact _root_.Nat.cast_injective hcast

end Nat

namespace Rat

/-- Over `ℚ`, for every `1 ≤ n`, `(Nat.largeSchroder n : ℚ)` equals
`(∑ k ∈ Finset.Icc 1 n, (2 ^ k * n.choose k * n.choose (k - 1) : ℚ)) / n`. -/
theorem largeSchroder_eq_div_sum_choose {n : ℕ} (hn : 1 ≤ n) :
    (_root_.Nat.largeSchroder n : ℚ) =
      (∑ k ∈ Finset.Icc 1 n, (2 ^ k * n.choose k * n.choose (k - 1) : ℚ)) / n := by
  have hnat : n * _root_.Nat.largeSchroder n =
      ∑ k ∈ Finset.Icc 1 n, 2 ^ k * n.choose k * n.choose (k - 1) := by
    rw [PaperLib.Nat.mul_largeSchroder_eq_sum_choose hn]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hq : (n : ℚ) * (_root_.Nat.largeSchroder n : ℚ) =
      ∑ k ∈ Finset.Icc 1 n, (2 ^ k * n.choose k * n.choose (k - 1) : ℚ) := by
    exact_mod_cast hnat
  have hn0 : (n : ℚ) ≠ 0 := _root_.Nat.cast_ne_zero.mpr (by omega)
  exact eq_div_of_mul_eq hn0 (by rw [mul_comm, hq])

end Rat

/-! ### Fine numbers (`PaperLib.Nat.fineNumber`) and Fine generating series -/

namespace Nat

/-- The `n`-th Fine number $f_n$ (OEIS A000957: `1, 0, 1, 2, 6, 18, 57, ...`), defined via the
closed alternating binomial sum
$f_n = 3 \sum_{k = 0}^{\lfloor n / 2 \rfloor} \binom{2n - 2k}{n} - \binom{2n + 2}{n + 1}$. -/
@[expose, oeis A000957]
def fineNumber (n : ℕ) : ℕ :=
  3 * ∑ k ∈ Finset.range (n / 2 + 1), (2 * n - 2 * k).choose n - (2 * n + 2).choose (n + 1)

/-- Definitional unfolding lemma for `PaperLib.Nat.fineNumber`. -/
theorem fineNumber_def (n : ℕ) :
    fineNumber n =
      3 * ∑ k ∈ Finset.range (n / 2 + 1), (2 * n - 2 * k).choose n -
        (2 * n + 2).choose (n + 1) := rfl

private def fineInt (n : ℕ) : ℤ :=
  3 * ∑ k ∈ Finset.range (n / 2 + 1), ((2 * n - 2 * k).choose n : ℤ) -
    ((2 * n + 2).choose (n + 1) : ℤ)

private lemma sum_range_half_choose_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1), (2 * n - 2 * k).choose n =
      ∑ k ∈ Finset.range (n + 1), (2 * n - 2 * k).choose n := by
  have hle : n / 2 + 1 ≤ n + 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hle]
  have hzero : ∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), (2 * n - 2 * k).choose n = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    exact _root_.Nat.choose_eq_zero_of_lt (by omega)
  rw [hzero, add_zero]

private lemma fineInt_eq_sum_range (n : ℕ) :
    fineInt n =
      3 * ∑ k ∈ Finset.range (n + 1), ((2 * n - 2 * k).choose n : ℤ) -
        ((2 * n + 2).choose (n + 1) : ℤ) := by
  rw [fineInt, ← _root_.Nat.cast_sum, sum_range_half_choose_eq n, _root_.Nat.cast_sum]

private lemma two_mul_choose_add_choose_pred {m n : ℕ} (hn : 1 ≤ n) :
    2 * (m.choose n : ℤ) + (m.choose (n - 1) : ℤ) =
      ((m + 2).choose (n + 1) : ℤ) - (m.choose (n + 1) : ℤ) := by
  obtain ⟨r, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn
  have h1 := _root_.Nat.choose_succ_succ (m + 1) (r + 1)
  have h2 := _root_.Nat.choose_succ_succ m (r + 1)
  have h3 := _root_.Nat.choose_succ_succ m r
  simp only [_root_.Nat.succ_eq_add_one] at h1 h2 h3
  have hnat : (m + 2).choose (r + 2) = m.choose (r + 2) + 2 * m.choose (r + 1) + m.choose r := by
    rw [show m + 2 = (m + 1) + 1 by ring, show r + 2 = (r + 1) + 1 by ring, h1, h2, h3]
    ring
  have hz : ((m + 2).choose (r + 2) : ℤ) =
      (m.choose (r + 2) : ℤ) + 2 * (m.choose (r + 1) : ℤ) + (m.choose r : ℤ) := by
    exact_mod_cast hnat
  simp only [_root_.Nat.add_sub_cancel]
  linarith

private lemma two_mul_choose_succ {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n + 2).choose (n + 1) : ℤ) =
      2 * ((2 * n).choose n : ℤ) + 2 * ((2 * n).choose (n + 1) : ℤ) := by
  have h1 := _root_.Nat.choose_succ_succ (2 * n + 1) n
  have h2 := _root_.Nat.choose_succ_succ (2 * n) n
  have h3 : (2 * n + 1).choose n = (2 * n).choose n + (2 * n).choose (n - 1) := by
    obtain ⟨r, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn
    have h := _root_.Nat.choose_succ_succ (2 * (r + 1)) r
    simp only [_root_.Nat.succ_eq_add_one, _root_.Nat.add_sub_cancel] at h ⊢
    rw [show 2 * (r + 1) = 2 * r + 2 by ring] at h ⊢
    rw [h, add_comm]
  simp only [_root_.Nat.succ_eq_add_one] at h1 h2
  have hsymm : (2 * n).choose (n - 1) = (2 * n).choose (n + 1) := by
    have h := (_root_.Nat.choose_symm (by omega : n - 1 ≤ 2 * n)).symm
    rwa [show 2 * n - (n - 1) = n + 1 by omega] at h
  have hnat : (2 * n + 2).choose (n + 1) = 2 * (2 * n).choose n + 2 * (2 * n).choose (n + 1) := by
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by ring, h1, h2, h3, hsymm]
    ring
  exact_mod_cast hnat

private lemma two_mul_fineInt_succ_add (n : ℕ) :
    2 * fineInt (n + 1) + fineInt n = (catalan (n + 1) : ℤ) := by
  rw [fineInt_eq_sum_range (n + 1), fineInt_eq_sum_range n]
  have hsplit :
      ∑ k ∈ Finset.range (n + 2), ((2 * (n + 1) - 2 * k).choose (n + 1) : ℤ) =
        ((2 * n + 2).choose (n + 1) : ℤ) +
          ∑ k ∈ Finset.range (n + 1), ((2 * n - 2 * k).choose (n + 1) : ℤ) := by
    rw [Finset.sum_range_succ']
    have h0 : 2 * (n + 1) - 2 * 0 = 2 * n + 2 := by omega
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : 2 * (n + 1) - 2 * (k + 1) = 2 * n - 2 * k := by omega
    rw [hk]
  have hcomb :
      2 * (∑ k ∈ Finset.range (n + 1), ((2 * n - 2 * k).choose (n + 1) : ℤ)) +
        ∑ k ∈ Finset.range (n + 1), ((2 * n - 2 * k).choose n : ℤ) =
      ((2 * n + 2).choose (n + 2) : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have htel :
        ∑ k ∈ Finset.range (n + 1),
          (2 * ((2 * n - 2 * k).choose (n + 1) : ℤ) + ((2 * n - 2 * k).choose n : ℤ)) =
        ∑ k ∈ Finset.range (n + 1),
          (((2 * n + 2 - 2 * k).choose (n + 2) : ℤ) -
            ((2 * n + 2 - 2 * (k + 1)).choose (n + 2) : ℤ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := _root_.Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpas := two_mul_choose_add_choose_pred (m := 2 * n - 2 * k) (by omega : 1 ≤ n + 1)
      simp only [_root_.Nat.add_sub_cancel] at hpas
      rw [hpas]
      have h1 : 2 * n - 2 * k + 2 = 2 * n + 2 - 2 * k := by omega
      have h2 : 2 * n - 2 * k = 2 * n + 2 - 2 * (k + 1) := by omega
      rw [h1, h2]
    rw [htel,
      Finset.sum_range_sub' (fun k ↦ ((2 * n + 2 - 2 * k).choose (n + 2) : ℤ)) (n + 1)]
    have h0 : 2 * n + 2 - 2 * 0 = 2 * n + 2 := by omega
    have hn0 : 2 * n + 2 - 2 * (n + 1) = 0 := by omega
    rw [h0, hn0, _root_.Nat.choose_eq_zero_of_lt (by omega : 0 < n + 2), _root_.Nat.cast_zero,
      sub_zero]
  have hcat_nat : catalan (n + 1) + (2 * n + 2).choose (n + 2) = (2 * n + 2).choose (n + 1) := by
    have hmul :
        (n + 2) * (catalan (n + 1) + (2 * n + 2).choose (n + 2)) =
          (n + 2) * (2 * n + 2).choose (n + 1) := by
      have hcb : (n + 2) * catalan (n + 1) = (2 * n + 2).choose (n + 1) := by
        simpa [show 2 * (n + 1) = 2 * n + 2 by ring] using
          (succ_mul_catalan_eq_centralBinom (n + 1)).trans
            (_root_.Nat.centralBinom_eq_two_mul_choose (n + 1))
      have hch :
          (2 * n + 2).choose (n + 2) * (n + 2) = (2 * n + 2).choose (n + 1) * (n + 1) := by
        simpa [show 2 * n + 2 - (n + 1) = n + 1 by omega] using
          _root_.Nat.choose_succ_right_eq (2 * n + 2) (n + 1)
      calc
        (n + 2) * (catalan (n + 1) + (2 * n + 2).choose (n + 2))
            = (n + 2) * catalan (n + 1) + (2 * n + 2).choose (n + 2) * (n + 2) := by ring
        _ = (2 * n + 2).choose (n + 1) + (2 * n + 2).choose (n + 1) * (n + 1) := by
            rw [hcb, hch]
        _ = (n + 2) * (2 * n + 2).choose (n + 1) := by ring
    exact _root_.Nat.eq_of_mul_eq_mul_left (_root_.Nat.succ_pos (n + 1)) hmul
  have hcat : (catalan (n + 1) : ℤ) =
      ((2 * n + 2).choose (n + 1) : ℤ) - ((2 * n + 2).choose (n + 2) : ℤ) := by
    have hz :
        (catalan (n + 1) : ℤ) + ((2 * n + 2).choose (n + 2) : ℤ) =
          ((2 * n + 2).choose (n + 1) : ℤ) := by
      exact_mod_cast hcat_nat
    linarith
  have hsucc :
      ((2 * (n + 1) + 2).choose (n + 2) : ℤ) =
        2 * ((2 * n + 2).choose (n + 1) : ℤ) + 2 * ((2 * n + 2).choose (n + 2) : ℤ) := by
    simpa [show 2 * (n + 1) = 2 * n + 2 by ring] using
      two_mul_choose_succ (_root_.Nat.succ_pos n)
  rw [hsplit, hsucc, hcat]
  linear_combination 3 * hcomb

private lemma catalan_le_succ (m : ℕ) : catalan m ≤ catalan (m + 1) := by
  have hmul : (m + 2) * catalan (m + 1) = 2 * (2 * m + 1) * catalan m := by
    have h1 : (m + 1) * ((m + 2) * catalan (m + 1)) =
        (m + 1) * (2 * (2 * m + 1) * catalan m) := by
      calc
        (m + 1) * ((m + 2) * catalan (m + 1))
            = (m + 1) * (m + 1).centralBinom := by
                rw [succ_mul_catalan_eq_centralBinom (m + 1)]
        _ = 2 * (2 * m + 1) * m.centralBinom := _root_.Nat.succ_mul_centralBinom_succ m
        _ = 2 * (2 * m + 1) * ((m + 1) * catalan m) := by
            rw [succ_mul_catalan_eq_centralBinom m]
        _ = (m + 1) * (2 * (2 * m + 1) * catalan m) := by ring
    exact _root_.Nat.eq_of_mul_eq_mul_left (_root_.Nat.succ_pos m) h1
  nlinarith

private lemma fineInt_nonneg_and_le_catalan (n : ℕ) :
    0 ≤ fineInt n ∧ fineInt n ≤ (catalan n : ℤ) := by
  induction n with
  | zero =>
    have hf0 : fineInt 0 = 1 := by simp [fineInt]
    rw [hf0, catalan_zero, _root_.Nat.cast_one]
    exact ⟨zero_le_one, le_rfl⟩
  | succ m ih =>
    have hrec := two_mul_fineInt_succ_add m
    have hcat_le := catalan_le_succ m
    have h0 : 0 ≤ fineInt (m + 1) := by linarith
    have h1 : fineInt (m + 1) ≤ (catalan (m + 1) : ℤ) := by
      have hcat_z : (catalan m : ℤ) ≤ (catalan (m + 1) : ℤ) := Int.ofNat_le.mpr hcat_le
      linarith
    exact ⟨h0, h1⟩

/-- Non-truncation inequality for the closed binomial formula of `PaperLib.Nat.fineNumber`:
for every `n : ℕ`,
`(2 * n + 2).choose (n + 1) ≤ 3 * ∑ k ∈ Finset.range (n / 2 + 1), (2 * n - 2 * k).choose n`. -/
theorem two_mul_choose_le_three_mul_sum_choose (n : ℕ) :
    (2 * n + 2).choose (n + 1) ≤ 3 * ∑ k ∈ Finset.range (n / 2 + 1), (2 * n - 2 * k).choose n := by
  have h0 := (fineInt_nonneg_and_le_catalan n).1
  rw [fineInt] at h0
  exact_mod_cast (sub_nonneg.mp h0)

private lemma natCast_fineNumber_eq_fineInt (n : ℕ) : (fineNumber n : ℤ) = fineInt n := by
  have hle := two_mul_choose_le_three_mul_sum_choose n
  simp only [fineNumber, fineInt]
  rw [Int.ofNat_sub hle]
  push_cast
  rfl

/-- Unconditional first-order recurrence linking `PaperLib.Nat.fineNumber` and `catalan`:
for every `n : ℕ`, `2 * PaperLib.Nat.fineNumber (n + 1) + PaperLib.Nat.fineNumber n =
catalan (n + 1)`. -/
theorem two_mul_fineNumber_succ_add (n : ℕ) :
    2 * fineNumber (n + 1) + fineNumber n = catalan (n + 1) := by
  have hz : ((2 * fineNumber (n + 1) + fineNumber n : ℕ) : ℤ) = (catalan (n + 1) : ℤ) := by
    push_cast
    rw [natCast_fineNumber_eq_fineInt (n + 1), natCast_fineNumber_eq_fineInt n]
    exact two_mul_fineInt_succ_add n
  exact _root_.Nat.cast_injective hz

/-- Every Fine number is bounded above by the corresponding Catalan number:
`PaperLib.Nat.fineNumber n ≤ catalan n`. -/
theorem fineNumber_le_catalan (n : ℕ) : fineNumber n ≤ catalan n := by
  have hz := (fineInt_nonneg_and_le_catalan n).2
  rw [← natCast_fineNumber_eq_fineInt n] at hz
  exact Int.ofNat_le.mp hz

/-- Concrete evaluation $f_0 = 1$. -/
@[simp]
theorem fineNumber_zero : fineNumber 0 = 1 := by
  simp [fineNumber_def]

/-- Concrete evaluation $f_1 = 0$. -/
@[simp]
theorem fineNumber_one : fineNumber 1 = 0 := by
  have h := two_mul_fineNumber_succ_add 0
  rw [fineNumber_zero, catalan_one] at h
  change 2 * fineNumber 1 + 1 = 1 at h
  omega

/-- Concrete evaluation $f_2 = 1$. -/
@[simp]
theorem fineNumber_two : fineNumber 2 = 1 := by
  have h := two_mul_fineNumber_succ_add 1
  rw [fineNumber_one, catalan_two] at h
  change 2 * fineNumber 2 + 0 = 2 at h
  omega

/-- Concrete evaluation $f_3 = 2$. -/
@[simp]
theorem fineNumber_three : fineNumber 3 = 2 := by
  have h := two_mul_fineNumber_succ_add 2
  rw [fineNumber_two, catalan_three] at h
  change 2 * fineNumber 3 + 1 = 5 at h
  omega

private lemma catalan_four_eq : catalan 4 = 14 := by
  rw [catalan_succ, Fin.sum_univ_four]
  simp [catalan_two, catalan_three]

/-- Concrete evaluation $f_4 = 6$. -/
@[simp]
theorem fineNumber_four : fineNumber 4 = 6 := by
  have h := two_mul_fineNumber_succ_add 3
  rw [fineNumber_three, catalan_four_eq] at h
  change 2 * fineNumber 4 + 2 = 14 at h
  omega

/-- Concrete evaluation $f_5 = 18$. -/
@[simp]
theorem fineNumber_five : fineNumber 5 = 18 := by
  have h := two_mul_fineNumber_succ_add 4
  have hcat5 : catalan 5 = 42 := by
    rw [catalan_succ, Fin.sum_univ_five]
    simp [catalan_two, catalan_three, catalan_four_eq]
  rw [fineNumber_four, hcat5] at h
  change 2 * fineNumber 5 + 6 = 42 at h
  omega

/-- Alternating dyadic Catalan sum formula for Fine numbers: over any commutative ring `R` in which
`2` is invertible, for every `n : ℕ`, `(PaperLib.Nat.fineNumber (n + 1) : R)` equals
`⅟(2 : R) * ∑ k ∈ Finset.Icc 2 (n + 1), (catalan k : R) * (-⅟(2 : R)) ^ (n + 1 - k)`. -/
theorem fineNumber_succ_eq_half_sum {R : Type*} [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    (fineNumber (n + 1) : R) =
      ⅟(2 : R) * ∑ k ∈ Finset.Icc 2 (n + 1), (catalan k : R) * (-⅟(2 : R)) ^ (n + 1 - k) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hIcc : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 2 ∉ Finset.Icc 2 (m + 1) := by
      simp
    have hsum :
        ∑ k ∈ Finset.Icc 2 (m + 2), (catalan k : R) * (-⅟(2 : R)) ^ (m + 2 - k) =
          (catalan (m + 2) : R) +
            (-⅟(2 : R)) *
              ∑ k ∈ Finset.Icc 2 (m + 1), (catalan k : R) * (-⅟(2 : R)) ^ (m + 1 - k) := by
      rw [hIcc, Finset.sum_insert hnotmem, _root_.Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
      have hpow : m + 2 - k = (m + 1 - k) + 1 := by omega
      rw [hpow, pow_add, pow_one]
      ring
    have hrec_nat := two_mul_fineNumber_succ_add (m + 1)
    have hrec : (2 : R) * (fineNumber (m + 2) : R) + (fineNumber (m + 1) : R) =
        (catalan (m + 2) : R) := by
      simpa [_root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_ofNat] using
        congrArg (_root_.Nat.cast : ℕ → R) hrec_nat
    rw [hsum]
    calc
      (fineNumber (m + 2) : R)
          = ⅟(2 : R) * ((2 : R) * (fineNumber (m + 2) : R)) := by
              rw [← mul_assoc, invOf_mul_self, one_mul]
      _ = ⅟(2 : R) * ((catalan (m + 2) : R) - (fineNumber (m + 1) : R)) := by
              congr 1
              linear_combination hrec
      _ = ⅟(2 : R) * ((catalan (m + 2) : R) +
            (-⅟(2 : R)) *
              ∑ k ∈ Finset.Icc 2 (m + 1), (catalan k : R) * (-⅟(2 : R)) ^ (m + 1 - k)) := by
              rw [ih]
              ring

end Nat

/-! ### Fine formal generating series and convolution recurrence -/

namespace PowerSeries

open _root_.PowerSeries

section Semiring

variable (R : Type*) [Semiring R]

/-- Ordinary generating series $\sum_{n \ge 0} f_n X^n \in R\llbracket X \rrbracket$ of the Fine
numbers `PaperLib.Nat.fineNumber` (OEIS A000957) over a semiring `R`. -/
@[expose] def fineSeries : R⟦X⟧ :=
  mk fun n ↦ (Nat.fineNumber n : R)

/-- Unfolding formula for `PaperLib.PowerSeries.fineSeries`. -/
theorem fineSeries_def :
    fineSeries R = mk fun n ↦ (Nat.fineNumber n : R) := rfl

variable {R}

/-- The `n`-th coefficient of `PaperLib.PowerSeries.fineSeries R` is
`(PaperLib.Nat.fineNumber n : R)`. -/
@[simp]
theorem coeff_fineSeries (n : ℕ) :
    coeff n (fineSeries R) = (Nat.fineNumber n : R) :=
  coeff_mk n _

/-- The constant coefficient of `PaperLib.PowerSeries.fineSeries R` is `1`. -/
@[simp]
theorem constantCoeff_fineSeries :
    constantCoeff (fineSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_fineSeries, Nat.fineNumber_zero,
    _root_.Nat.cast_one]

/-- Semiring homomorphisms preserve `PaperLib.PowerSeries.fineSeries`. -/
@[simp]
theorem map_fineSeries {S : Type*} [Semiring S] (φ : R →+* S) :
    (fineSeries R).map φ = fineSeries S := by
  ext n
  simp

end Semiring

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- Linear functional equation for `PaperLib.PowerSeries.fineSeries R` over any commutative
semiring `R`: `(2 + X) * fineSeries R = 1 + catalanSeries.map (Nat.castRingHom R)`. -/
theorem two_add_X_mul_fineSeries :
    (2 + X) * fineSeries R = 1 + catalanSeries.map (_root_.Nat.castRingHom R) := by
  ext n
  cases n with
  | zero =>
    rw [add_mul, map_add, coeff_ofNat_mul, coeff_fineSeries, Nat.fineNumber_zero,
      _root_.Nat.cast_one, mul_one, coeff_zero_X_mul, add_zero, map_add, coeff_one]
    simp [catalan_zero, one_add_one_eq_two]
  | succ m =>
    rw [add_mul, map_add, coeff_ofNat_mul, coeff_fineSeries, coeff_succ_X_mul, coeff_fineSeries,
      map_add, coeff_one, ite_eq_right (_root_.Nat.succ_ne_zero m), zero_add, coeff_map,
      catalanSeries_coeff]
    have h := Nat.two_mul_fineNumber_succ_add m
    simpa [_root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_ofNat] using
      congrArg (_root_.Nat.cast : ℕ → R) h

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- Quadratic-Catalan functional equation for `PaperLib.PowerSeries.fineSeries R` over any
commutative ring `R`: `(1 + X * C_R) * F_R = C_R`, where
`C_R = catalanSeries.map (Nat.castRingHom R)`. -/
theorem one_add_X_mul_catalanSeries_mul_fineSeries :
    (1 + X * catalanSeries.map (_root_.Nat.castRingHom R)) * fineSeries R =
      catalanSeries.map (_root_.Nat.castRingHom R) := by
  have hz :
      (2 + X) * ((1 + X * catalanSeries.map (_root_.Nat.castRingHom ℤ)) * fineSeries ℤ -
        catalanSeries.map (_root_.Nat.castRingHom ℤ)) = 0 := by
    let C_Z : ℤ⟦X⟧ := catalanSeries.map (_root_.Nat.castRingHom ℤ)
    have hC : C_Z ^ 2 * X + 1 = C_Z := by
      have h := congrArg (_root_.PowerSeries.map (_root_.Nat.castRingHom ℤ))
        catalanSeries_sq_mul_X_add_one
      simpa [C_Z] using h
    have hF : (2 + X) * fineSeries ℤ = 1 + C_Z :=
      two_add_X_mul_fineSeries ℤ
    calc
      (2 + X) * ((1 + X * C_Z) * fineSeries ℤ - C_Z)
          = (1 + X * C_Z) * ((2 + X) * fineSeries ℤ) - C_Z * (2 + X) := by ring
      _ = (1 + X * C_Z) * (1 + C_Z) - C_Z * (2 + X) := by rw [hF]
      _ = C_Z ^ 2 * X + 1 - C_Z := by ring
      _ = 0 := by rw [hC, sub_self]
  have h2X : (2 + X : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp only [map_add, map_ofNat, constantCoeff_X, add_zero, map_zero] at hc
    omega
  have hz0 :
      (1 + X * catalanSeries.map (_root_.Nat.castRingHom ℤ)) * fineSeries ℤ =
        catalanSeries.map (_root_.Nat.castRingHom ℤ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h2X)
  have hmap := congrArg (_root_.PowerSeries.map (Int.castRingHom R)) hz0
  have hcat_map :
      (catalanSeries.map (_root_.Nat.castRingHom ℤ)).map (Int.castRingHom R) =
        catalanSeries.map (_root_.Nat.castRingHom R) := by
    ext n
    simp
  simpa [hcat_map] using hmap

/-- Explicit square-root evaluation for `PaperLib.PowerSeries.fineSeries R` over any commutative
ring `R` in which `2` is invertible:
`2 * X * (2 + X) * fineSeries R = 1 + 2 * X - PowerSeries.posSqrt (1 - 4 * X)`. -/
theorem two_mul_X_mul_two_add_X_mul_fineSeries_eq_posSqrt [Invertible (2 : R)] :
    2 * X * (2 + X) * fineSeries R = 1 + 2 * X - posSqrt (1 - 4 * X) := by
  rw [posSqrt_one_sub_four_mul_X, mul_assoc (2 * X), two_add_X_mul_fineSeries]
  ring

end CommRing

end PowerSeries

namespace Nat

private lemma coeff_succ_one_add_X_mul_catalan_mul_fine (n : ℕ) :
    _root_.PowerSeries.coeff (n + 1)
        ((1 + _root_.PowerSeries.X *
            _root_.PowerSeries.catalanSeries.map (_root_.Nat.castRingHom ℤ)) *
          PowerSeries.fineSeries ℤ) =
      (fineNumber (n + 1) : ℤ) +
        ∑ k ∈ Finset.range (n + 1), (catalan k : ℤ) * (fineNumber (n - k) : ℤ) := by
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_fineSeries, mul_assoc,
    _root_.PowerSeries.coeff_succ_X_mul, _root_.PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦
        _root_.PowerSeries.coeff x
            (_root_.PowerSeries.catalanSeries.map (_root_.Nat.castRingHom ℤ)) *
          _root_.PowerSeries.coeff y (PowerSeries.fineSeries ℤ))]
  simp

/-- Non-truncation inequality for the Catalan convolution recurrence of `PaperLib.Nat.fineNumber`:
`∑ k ∈ Finset.range (n + 1), catalan k * PaperLib.Nat.fineNumber (n - k) ≤
catalan (n + 1)`. -/
theorem sum_range_catalan_mul_fineNumber_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), catalan k * fineNumber (n - k) ≤ catalan (n + 1) := by
  have h := congrArg (_root_.PowerSeries.coeff (n + 1))
    (PowerSeries.one_add_X_mul_catalanSeries_mul_fineSeries ℤ)
  have hrhs :
      _root_.PowerSeries.coeff (n + 1)
          (_root_.PowerSeries.catalanSeries.map (_root_.Nat.castRingHom ℤ)) =
        (catalan (n + 1) : ℤ) := by
    simp
  rw [coeff_succ_one_add_X_mul_catalan_mul_fine, hrhs] at h
  have hz :
      (∑ k ∈ Finset.range (n + 1), (catalan k : ℤ) * (fineNumber (n - k) : ℤ)) ≤
        (catalan (n + 1) : ℤ) := by
    linarith
  exact_mod_cast hz

/-- Catalan convolution recurrence for `PaperLib.Nat.fineNumber`: for all `n : ℕ`,
`PaperLib.Nat.fineNumber (n + 1)` equals
`catalan (n + 1) - ∑ k ∈ Finset.range (n + 1), catalan k * PaperLib.Nat.fineNumber (n - k)`. -/
theorem fineNumber_succ_eq_catalan_sub_sum (n : ℕ) :
    fineNumber (n + 1) =
      catalan (n + 1) - ∑ k ∈ Finset.range (n + 1), catalan k * fineNumber (n - k) := by
  have h := congrArg (_root_.PowerSeries.coeff (n + 1))
    (PowerSeries.one_add_X_mul_catalanSeries_mul_fineSeries ℤ)
  have hrhs :
      _root_.PowerSeries.coeff (n + 1)
          (_root_.PowerSeries.catalanSeries.map (_root_.Nat.castRingHom ℤ)) =
        (catalan (n + 1) : ℤ) := by
    simp
  rw [coeff_succ_one_add_X_mul_catalan_mul_fine, hrhs] at h
  have hnat :
      fineNumber (n + 1) +
          ∑ k ∈ Finset.range (n + 1), catalan k * fineNumber (n - k) =
        catalan (n + 1) := by
    exact_mod_cast h
  omega

end Nat

end PaperLib
