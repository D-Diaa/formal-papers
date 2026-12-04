module

public import PaperLib.Combinatorics.Enumerative.Mahonian.Basic
public import PaperLib.RingTheory.PowerSeries.Sqrt

/-!
# Generating Functions for Diagonal Mahonian Numbers

This module introduces the diagonal Mahonian formal power series
$S_j(x) = \sum_{n \ge j} i(n, n - j) x^n \in \mathbb{Z}\llbracket X \rrbracket$, establishes
its coefficientwise diagonal recurrence from `PaperLib.Nat.mahonian_succ_rec`, and proves the
Claesson–Franklín–Steingrímsson generating-function identity
$$S_j(x) = (x C(x))^j S_0(x),$$
where $C(x)$ is the Catalan generating series `PowerSeries.catalanSeries`, together with its
square-root form $2^j S_j(x) = (1 - \sqrt{1 - 4x})^j S_0(x)$ over any commutative ring in which
`2` is invertible.

## Main declarations

* `PaperLib.PowerSeries.mahonianDiagSeries`, `PaperLib.PowerSeries.mahonianDiagSeries_def`,
  `PaperLib.PowerSeries.coeff_mahonianDiagSeries`,
  `PaperLib.PowerSeries.coeff_mahonianDiagSeries_add`,
  `PaperLib.PowerSeries.coeff_mahonianDiagSeries_of_lt`,
  `PaperLib.PowerSeries.constantCoeff_mahonianDiagSeries_zero`,
  `PaperLib.PowerSeries.constantCoeff_mahonianDiagSeries_succ`,
  `PaperLib.PowerSeries.X_pow_dvd_mahonianDiagSeries`: diagonal Mahonian generating series
  $S_j(x)$ and its basic coefficient, constant-term, and $X$-divisibility API.
* `PaperLib.PowerSeries.coeff_succ_mahonianDiagSeries_succ`: diagonal partial-sum recurrence
  `coeff (n + 1) (mahonianDiagSeries (j + 1)) =`
  `∑ m ∈ Finset.range (n + 1), coeff n (mahonianDiagSeries (j + m))`.
* `PaperLib.PowerSeries.X_mul_catalanSeries_sq_add`,
  `PaperLib.PowerSeries.X_mul_catalanSeries_sq_sub`: quadratic equations $U^2 + X = U$ and
  $U(1 - U) = X$ for $U = X \cdot \mathrm{catalanSeries.map}\ (\mathrm{Nat.castRingHom}\ R)$.
* `PaperLib.PowerSeries.mahonianDiagSeries_eq`, `PaperLib.PowerSeries.mahonianDiagSeries_succ_sub`,
  `PaperLib.PowerSeries.mahonianDiagSeries_map_eq`: Claesson–Franklín–Steingrímsson identity
  $S_j(x) = (x C(x))^j S_0(x)$, algebraic difference recurrence $S_{j+1} - S_{j+2} = x S_j$, and
  base change to any commutative ring `R`.
* `PaperLib.PowerSeries.two_mul_X_mul_catalanSeries_eq`,
  `PaperLib.PowerSeries.two_pow_mul_mahonianDiagSeries_map`: square-root form over any
  `[CommRing R] [Invertible (2 : R)]` via `PowerSeries.posSqrt`.

## References

* A. Claesson, A. F. Franklín, and E. Steingrímsson, *Permutations with Few Inversions*,
  The Electronic Journal of Combinatorics (2023), `doi:10.37236/12075`.
* P. A. MacMahon, *The Indices of Permutations and the Derivation Therefrom of Functions of a
  Single Variable Associated with the Permutations of any Assemblage of Objects*,
  American Journal of Mathematics **35** (1913), 281–322, `doi:10.2307/2370312`.
* L. Carlitz, *A Combinatorial Property of $q$-Eulerian Numbers*,
  The American Mathematical Monthly **82** (1975), 51–54,
  `doi:10.1080/00029890.1975.11993769`.
-/

public section

namespace PaperLib.PowerSeries

open _root_.PowerSeries PaperLib.Nat
open scoped _root_.PowerSeries

section DiagonalSeries

/-- The diagonal Mahonian generating series
$S_j(x) = \sum_{n \ge j} i(n, n - j) x^n \in \mathbb{Z}\llbracket X \rrbracket$
for a fixed offset `j : ℕ`, with coefficient `0` for degrees `n < j`. -/
def mahonianDiagSeries (j : ℕ) : ℤ⟦X⟧ :=
  mk fun n ↦ if j ≤ n then (PaperLib.Nat.mahonian n (n - j) : ℤ) else 0

/-- Definitional expansion of `PaperLib.PowerSeries.mahonianDiagSeries`. -/
theorem mahonianDiagSeries_def (j : ℕ) :
    mahonianDiagSeries j =
      mk fun n ↦ if j ≤ n then (PaperLib.Nat.mahonian n (n - j) : ℤ) else 0 := by rfl

/-- Coefficient extraction for `PaperLib.PowerSeries.mahonianDiagSeries`. -/
@[simp, grind =]
theorem coeff_mahonianDiagSeries (j n : ℕ) :
    coeff n (mahonianDiagSeries j) =
      if j ≤ n then (PaperLib.Nat.mahonian n (n - j) : ℤ) else 0 := by
  rw [mahonianDiagSeries_def, coeff_mk]

/-- Shifted coefficient of `PaperLib.PowerSeries.mahonianDiagSeries j` at degree `n + j`:
`coeff (n + j) (mahonianDiagSeries j) = (PaperLib.Nat.mahonian (n + j) n : ℤ)`. -/
theorem coeff_mahonianDiagSeries_add (j n : ℕ) :
    coeff (n + j) (mahonianDiagSeries j) = (PaperLib.Nat.mahonian (n + j) n : ℤ) := by
  rw [coeff_mahonianDiagSeries, ite_eq_left (_root_.Nat.le_add_left j n), _root_.Nat.add_sub_cancel]

/-- Vanishing of `coeff n (mahonianDiagSeries j)` below the diagonal offset `n < j`. -/
theorem coeff_mahonianDiagSeries_of_lt {j n : ℕ} (hnj : n < j) :
    coeff n (mahonianDiagSeries j) = 0 := by
  rw [coeff_mahonianDiagSeries, ite_eq_right (not_le_of_gt hnj)]

/-- The constant coefficient of `mahonianDiagSeries 0` is `1`. -/
@[simp, grind =]
theorem constantCoeff_mahonianDiagSeries_zero :
    constantCoeff (mahonianDiagSeries 0) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mahonianDiagSeries, ite_eq_left (le_refl 0),
    _root_.Nat.sub_zero, PaperLib.Nat.mahonian_zero_zero, _root_.Nat.cast_one]

/-- The constant coefficient of `mahonianDiagSeries (j + 1)` is `0`. -/
@[simp, grind =]
theorem constantCoeff_mahonianDiagSeries_succ (j : ℕ) :
    constantCoeff (mahonianDiagSeries (j + 1)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mahonianDiagSeries_of_lt (_root_.Nat.succ_pos j)]

/-- `X ^ j` divides `mahonianDiagSeries j` in `ℤ⟦X⟧`. -/
theorem X_pow_dvd_mahonianDiagSeries (j : ℕ) : (X : ℤ⟦X⟧) ^ j ∣ mahonianDiagSeries j :=
  X_pow_dvd_iff.mpr fun _ hm ↦ coeff_mahonianDiagSeries_of_lt hm

/-- Diagonal recurrence for `mahonianDiagSeries (j + 1)`: for all `j, n : ℕ`,
`coeff (n + 1) (mahonianDiagSeries (j + 1))` equals the partial sum
`∑ m ∈ Finset.range (n + 1), coeff n (mahonianDiagSeries (j + m))`. -/
theorem coeff_succ_mahonianDiagSeries_succ (j n : ℕ) :
    coeff (n + 1) (mahonianDiagSeries (j + 1)) =
      ∑ m ∈ Finset.range (n + 1), coeff n (mahonianDiagSeries (j + m)) := by
  by_cases hjn : j ≤ n
  · have hsub : coeff (n + 1) (mahonianDiagSeries (j + 1)) =
        (PaperLib.Nat.mahonian (n + 1) (n - j) : ℤ) := by
      rw [coeff_mahonianDiagSeries, ite_eq_left (_root_.Nat.succ_le_succ hjn),
        _root_.Nat.succ_sub_succ]
    rw [hsub, PaperLib.Nat.mahonian_succ_rec, _root_.Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_mahonianDiagSeries]
    by_cases hm : m ≤ n - j
    · have hjm : j + m ≤ n := by omega
      rw [ite_eq_left hm, ite_eq_left hjm, _root_.Nat.sub_sub]
    · have hjm : ¬ j + m ≤ n := by omega
      rw [ite_eq_right hm, ite_eq_right hjm]
  · have hlt : n + 1 < j + 1 := by omega
    rw [coeff_mahonianDiagSeries_of_lt hlt]
    symm
    exact Finset.sum_eq_zero fun m _ ↦ coeff_mahonianDiagSeries_of_lt (by omega)

end DiagonalSeries

section GeneratingIdentity

/-- Over any commutative semiring `R`, the shifted Catalan series
`U = X * catalanSeries.map (_root_.Nat.castRingHom R)` satisfies `U ^ 2 + X = U`. -/
theorem X_mul_catalanSeries_sq_add (R : Type*) [CommSemiring R] :
    (X * catalanSeries.map (_root_.Nat.castRingHom R)) ^ 2 + X =
      X * catalanSeries.map (_root_.Nat.castRingHom R) := by
  have hcat :=
    congrArg (_root_.PowerSeries.map (_root_.Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X] at hcat
  calc
    (X * catalanSeries.map (_root_.Nat.castRingHom R)) ^ 2 + X
        = X * (catalanSeries.map (_root_.Nat.castRingHom R) ^ 2 * X + 1) := by ring
    _ = X * catalanSeries.map (_root_.Nat.castRingHom R) := by rw [hcat]

/-- Over any commutative ring `R`, the shifted Catalan series
`U = X * catalanSeries.map (_root_.Nat.castRingHom R)` satisfies `U * (1 - U) = X`. -/
theorem X_mul_catalanSeries_sq_sub (R : Type*) [CommRing R] :
    (X * catalanSeries.map (_root_.Nat.castRingHom R)) *
        (1 - X * catalanSeries.map (_root_.Nat.castRingHom R)) = X := by
  have h := X_mul_catalanSeries_sq_add R
  linear_combination -h

private lemma catalanShift_pow_sub_succ (j : ℕ) :
    (X * catalanSeries.map (_root_.Nat.castRingHom ℤ)) ^ (j + 1) * mahonianDiagSeries 0 -
        (X * catalanSeries.map (_root_.Nat.castRingHom ℤ)) ^ (j + 2) * mahonianDiagSeries 0 =
      X * ((X * catalanSeries.map (_root_.Nat.castRingHom ℤ)) ^ j * mahonianDiagSeries 0) := by
  set U : ℤ⟦X⟧ := X * catalanSeries.map (_root_.Nat.castRingHom ℤ)
  calc
    U ^ (j + 1) * mahonianDiagSeries 0 - U ^ (j + 2) * mahonianDiagSeries 0
        = U ^ j * (U * (1 - U)) * mahonianDiagSeries 0 := by ring
    _ = U ^ j * X * mahonianDiagSeries 0 := by rw [X_mul_catalanSeries_sq_sub]
    _ = X * (U ^ j * mahonianDiagSeries 0) := by ring

private lemma coeff_succ_catalanShift_pow_mul (j n : ℕ) :
    coeff (n + 1)
        ((X * catalanSeries.map (_root_.Nat.castRingHom ℤ)) ^ (j + 1) *
          mahonianDiagSeries 0) =
      ∑ m ∈ Finset.range (n + 1),
        coeff n
          ((X * catalanSeries.map (_root_.Nat.castRingHom ℤ)) ^ (j + m) *
            mahonianDiagSeries 0) := by
  set U : ℤ⟦X⟧ := X * catalanSeries.map (_root_.Nat.castRingHom ℤ)
  set P : ℕ → ℤ⟦X⟧ := fun k ↦ U ^ k * mahonianDiagSeries 0
  have hsum : X * ∑ m ∈ Finset.range (n + 1), P (j + m) = P (j + 1) - P (j + n + 2) := by
    rw [Finset.mul_sum]
    calc
      ∑ m ∈ Finset.range (n + 1), X * P (j + m)
          = ∑ m ∈ Finset.range (n + 1), (P (j + 1 + m) - P (j + 1 + (m + 1))) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [show j + 1 + m = j + m + 1 by omega, show j + 1 + (m + 1) = j + m + 2 by omega]
            exact (catalanShift_pow_sub_succ (j + m)).symm
      _ = P (j + 1) - P (j + n + 2) := by
            rw [show j + n + 2 = j + 1 + (n + 1) by omega]
            exact Finset.sum_range_sub' (fun m ↦ P (j + 1 + m)) (n + 1)
  have hvanish : coeff (n + 1) (P (j + n + 2)) = 0 := by
    have hmul : P (j + n + 2) =
        X ^ (j + n + 2) *
          (catalanSeries.map (_root_.Nat.castRingHom ℤ) ^ (j + n + 2) * mahonianDiagSeries 0) := by
      dsimp [P, U]
      rw [mul_pow, mul_assoc]
    rw [hmul, coeff_X_pow_mul', ite_eq_right (by omega)]
  have hcoeff := congrArg (coeff (n + 1)) hsum
  rw [coeff_succ_X_mul, map_sum, map_sub, hvanish, sub_zero] at hcoeff
  exact hcoeff.symm

/-- **Claesson–Franklín–Steingrímsson identity**: for every `j : ℕ`, the diagonal Mahonian
generating series `mahonianDiagSeries j` satisfies
$S_j(x) = (x C(x))^j S_0(x)$ in $\mathbb{Z}\llbracket X \rrbracket$, where $C(x)$ is the
Catalan generating series `PowerSeries.catalanSeries`. -/
theorem mahonianDiagSeries_eq (j : ℕ) :
    mahonianDiagSeries j =
      (X * catalanSeries.map (_root_.Nat.castRingHom ℤ)) ^ j * mahonianDiagSeries 0 := by
  have hcoeff : ∀ n j : ℕ,
      coeff n (mahonianDiagSeries j) =
        coeff n
          ((X * catalanSeries.map (_root_.Nat.castRingHom ℤ)) ^ j * mahonianDiagSeries 0) := by
    intro n
    induction n with
    | zero =>
      intro j
      cases j with
      | zero => simp
      | succ j =>
        rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_mahonianDiagSeries_succ,
          coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_mul, constantCoeff_X,
          zero_mul, zero_pow (_root_.Nat.succ_ne_zero j), zero_mul]
    | succ n ih =>
      intro j
      cases j with
      | zero => simp
      | succ j =>
        rw [coeff_succ_mahonianDiagSeries_succ, coeff_succ_catalanShift_pow_mul]
        exact Finset.sum_congr rfl fun m _ ↦ ih (j + m)
  ext n
  exact hcoeff n j

/-- Algebraic difference recurrence for diagonal Mahonian generating series:
`mahonianDiagSeries (j + 1) - mahonianDiagSeries (j + 2) = X * mahonianDiagSeries j`. -/
theorem mahonianDiagSeries_succ_sub (j : ℕ) :
    mahonianDiagSeries (j + 1) - mahonianDiagSeries (j + 2) = X * mahonianDiagSeries j := by
  rw [mahonianDiagSeries_eq (j + 1), mahonianDiagSeries_eq (j + 2), mahonianDiagSeries_eq j]
  exact catalanShift_pow_sub_succ j

/-- Base-changed Claesson–Franklín–Steingrímsson identity over any commutative ring `R`:
`(mahonianDiagSeries j).map (Int.castRingHom R) =`
`(X * catalanSeries.map (Nat.castRingHom R)) ^ j *`
`(mahonianDiagSeries 0).map (Int.castRingHom R)`. -/
theorem mahonianDiagSeries_map_eq (R : Type*) [CommRing R] (j : ℕ) :
    (mahonianDiagSeries j).map (Int.castRingHom R) =
      (X * catalanSeries.map (_root_.Nat.castRingHom R)) ^ j *
        (mahonianDiagSeries 0).map (Int.castRingHom R) := by
  have hcomp : ((Int.castRingHom R).comp (_root_.Nat.castRingHom ℤ) : ℕ →+* R) =
      _root_.Nat.castRingHom R :=
    RingHom.ext fun _ ↦ by simp
  have hcat : (catalanSeries.map (_root_.Nat.castRingHom ℤ)).map (Int.castRingHom R) =
      catalanSeries.map (_root_.Nat.castRingHom R) := by
    rw [← RingHom.comp_apply, ← map_comp, hcomp]
  have h := congrArg (_root_.PowerSeries.map (Int.castRingHom R)) (mahonianDiagSeries_eq j)
  simpa only [map_mul, map_pow, map_X, hcat] using h

end GeneratingIdentity

section SquareRootForm

/-- Over any commutative ring `R` in which `2` is invertible,
`(2 : R⟦X⟧) * X * catalanSeries.map (Nat.castRingHom R) = 1 - posSqrt (1 - 4 * X)`. -/
theorem two_mul_X_mul_catalanSeries_eq (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (2 : R⟦X⟧) * X * catalanSeries.map (_root_.Nat.castRingHom R) =
      1 - posSqrt (1 - 4 * X) := by
  rw [posSqrt_one_sub_four_mul_X]
  ring

/-- Square-root form of Claesson–Franklín–Steingrímsson's identity over any commutative ring `R`
in which `2` is invertible:
`(2 : R⟦X⟧) ^ j * (mahonianDiagSeries j).map (Int.castRingHom R) =`
`(1 - posSqrt (1 - 4 * X)) ^ j * (mahonianDiagSeries 0).map (Int.castRingHom R)`. -/
theorem two_pow_mul_mahonianDiagSeries_map (R : Type*) [CommRing R] [Invertible (2 : R)]
    (j : ℕ) :
    (2 : R⟦X⟧) ^ j * (mahonianDiagSeries j).map (Int.castRingHom R) =
      (1 - posSqrt (1 - 4 * X)) ^ j * (mahonianDiagSeries 0).map (Int.castRingHom R) := by
  rw [mahonianDiagSeries_map_eq R j, ← mul_assoc, ← mul_pow, ← mul_assoc,
    two_mul_X_mul_catalanSeries_eq R]

end SquareRootForm

section Witnesses

private lemma mahonian_three_two : PaperLib.Nat.mahonian 3 2 = 2 := by
  have hm2_0 : PaperLib.Nat.mahonian 2 0 = 1 := PaperLib.Nat.mahonian_zero_right 2
  have hm2_1 : PaperLib.Nat.mahonian 2 1 = 1 := PaperLib.Nat.mahonian_choose_two 2
  have hm2_2 : PaperLib.Nat.mahonian 2 2 = 0 :=
    PaperLib.Nat.mahonian_eq_zero_of_lt (by decide : _root_.Nat.choose 2 2 < 2)
  rw [PaperLib.Nat.mahonian_succ_rec]
  have hset : (Finset.range 3).filter (· ≤ 2) = {0, 1, 2} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hm2_2, hm2_1, hm2_0]
  decide

private lemma mahonian_three_one : PaperLib.Nat.mahonian 3 1 = 2 := by
  have h := PaperLib.Nat.mahonian_sub (n := 3) (k := 1) (by decide)
  rw [show _root_.Nat.choose 3 2 - 1 = 2 by decide, mahonian_three_two] at h
  exact h.symm

private lemma mahonian_four_one : PaperLib.Nat.mahonian 4 1 = 3 := by
  rw [PaperLib.Nat.mahonian_succ_rec]
  have hset : (Finset.range 4).filter (· ≤ 1) = {0, 1} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_singleton, _root_.Nat.sub_zero,
    _root_.Nat.sub_self, PaperLib.Nat.mahonian_zero_right, mahonian_three_one]

private lemma mahonian_four_two : PaperLib.Nat.mahonian 4 2 = 5 := by
  rw [PaperLib.Nat.mahonian_succ_rec]
  have hset : (Finset.range 4).filter (· ≤ 2) = {0, 1, 2} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    _root_.Nat.sub_zero, _root_.Nat.sub_self, show 2 - 1 = 1 by decide, mahonian_three_two,
    mahonian_three_one, PaperLib.Nat.mahonian_zero_right]
  decide

private lemma mahonian_four_three : PaperLib.Nat.mahonian 4 3 = 6 := by
  have hm3_0 : PaperLib.Nat.mahonian 3 0 = 1 := PaperLib.Nat.mahonian_zero_right 3
  have hm3_3 : PaperLib.Nat.mahonian 3 3 = 1 := PaperLib.Nat.mahonian_choose_two 3
  rw [PaperLib.Nat.mahonian_succ_rec]
  have hset : (Finset.range 4).filter (· ≤ 3) = {0, 1, 2, 3} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    hm3_0, mahonian_three_one, mahonian_three_two, hm3_3]
  decide

private lemma mahonian_four_four : PaperLib.Nat.mahonian 4 4 = 5 := by
  have h := PaperLib.Nat.mahonian_sub (n := 4) (k := 2) (by decide)
  rw [show _root_.Nat.choose 4 2 - 2 = 4 by decide, mahonian_four_two] at h
  exact h

private lemma mahonian_four_five : PaperLib.Nat.mahonian 4 5 = 3 := by
  have h := PaperLib.Nat.mahonian_sub (n := 4) (k := 1) (by decide)
  rw [show _root_.Nat.choose 4 2 - 1 = 5 by decide, mahonian_four_one] at h
  exact h

private lemma mahonian_five_five : PaperLib.Nat.mahonian 5 5 = 22 := by
  rw [PaperLib.Nat.mahonian_succ_rec]
  have hset : (Finset.range 5).filter (· ≤ 5) = {0, 1, 2, 3, 4} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    _root_.Nat.sub_zero, mahonian_four_five, show 5 - 1 = 4 by decide, mahonian_four_four,
    show 5 - 2 = 3 by decide, mahonian_four_three, show 5 - 3 = 2 by decide,
    mahonian_four_two, show 5 - 4 = 1 by decide, mahonian_four_one]
  decide

private lemma coeff_mahonianDiagSeries_zero_zero :
    coeff 0 (mahonianDiagSeries 0) = 1 := by simp

private lemma coeff_mahonianDiagSeries_zero_one :
    coeff 1 (mahonianDiagSeries 0) = 0 := by
  rw [coeff_mahonianDiagSeries_add 0 1, add_zero,
    PaperLib.Nat.mahonian_eq_zero_of_lt (by decide : _root_.Nat.choose 1 2 < 1),
    _root_.Nat.cast_zero]

private lemma coeff_mahonianDiagSeries_zero_two :
    coeff 2 (mahonianDiagSeries 0) = 0 := by
  rw [coeff_mahonianDiagSeries_add 0 2, add_zero,
    PaperLib.Nat.mahonian_eq_zero_of_lt (by decide : _root_.Nat.choose 2 2 < 2),
    _root_.Nat.cast_zero]

private lemma coeff_mahonianDiagSeries_zero_three :
    coeff 3 (mahonianDiagSeries 0) = 1 := by
  have h33 : PaperLib.Nat.mahonian 3 3 = 1 := by
    simpa [show _root_.Nat.choose 3 2 = 3 by decide] using PaperLib.Nat.mahonian_choose_two 3
  rw [coeff_mahonianDiagSeries_add 0 3, add_zero, h33, _root_.Nat.cast_one]

-- Concrete low-degree coefficients of `mahonianDiagSeries 0`: `1, 0, 0, 1, 5, 22`
-- for `n = 0, 1, 2, 3, 4, 5`.
example :
    coeff 0 (mahonianDiagSeries 0) = 1 ∧
      coeff 1 (mahonianDiagSeries 0) = 0 ∧
      coeff 2 (mahonianDiagSeries 0) = 0 ∧
      coeff 3 (mahonianDiagSeries 0) = 1 ∧
      coeff 4 (mahonianDiagSeries 0) = 5 ∧
      coeff 5 (mahonianDiagSeries 0) = 22 := by
  refine ⟨coeff_mahonianDiagSeries_zero_zero, coeff_mahonianDiagSeries_zero_one,
    coeff_mahonianDiagSeries_zero_two, coeff_mahonianDiagSeries_zero_three, ?_, ?_⟩
  · rw [coeff_mahonianDiagSeries_add 0 4, add_zero, mahonian_four_four]
    rfl
  · rw [coeff_mahonianDiagSeries_add 0 5, add_zero, mahonian_five_five]
    rfl

-- Concrete low-degree coefficients of `mahonianDiagSeries 1`: `0, 1, 1, 2, 6`
-- for `n = 0, 1, 2, 3, 4`.
example :
    coeff 0 (mahonianDiagSeries 1) = 0 ∧
      coeff 1 (mahonianDiagSeries 1) = 1 ∧
      coeff 2 (mahonianDiagSeries 1) = 1 ∧
      coeff 3 (mahonianDiagSeries 1) = 2 ∧
      coeff 4 (mahonianDiagSeries 1) = 6 := by
  refine ⟨coeff_mahonianDiagSeries_of_lt (by decide), ?_, ?_, ?_, ?_⟩
  · rw [coeff_mahonianDiagSeries_add 1 0, zero_add, PaperLib.Nat.mahonian_zero_right 1,
      _root_.Nat.cast_one]
  · have h21 : PaperLib.Nat.mahonian 2 1 = 1 := by
      simpa [show _root_.Nat.choose 2 2 = 1 by decide] using PaperLib.Nat.mahonian_choose_two 2
    rw [coeff_mahonianDiagSeries_add 1 1, show 1 + 1 = 2 by decide, h21, _root_.Nat.cast_one]
  · rw [coeff_mahonianDiagSeries_add 1 2, mahonian_three_two]
    rfl
  · rw [coeff_mahonianDiagSeries_add 1 3, mahonian_four_three]
    rfl

-- Independent cross-check witness in `ℚ⟦X⟧`: computing the degree-`4` coefficient of
-- `(1 - posSqrt (1 - 4 * X)) * (mahonianDiagSeries 0).map (Int.castRingHom ℚ)` from the
-- Catalan coefficients of `posSqrt (1 - 4 * X)` agrees with `2 * i(4, 3) = 12`.
example :
    coeff 4 ((1 - posSqrt (1 - 4 * X : ℚ⟦X⟧)) *
      (mahonianDiagSeries 0).map (Int.castRingHom ℚ)) = 12 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hrange : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
  have hS0 : coeff 0 (mahonianDiagSeries 0) = 1 := coeff_mahonianDiagSeries_zero_zero
  have hS1 : coeff 1 (mahonianDiagSeries 0) = 0 := coeff_mahonianDiagSeries_zero_one
  have hS2 : coeff 2 (mahonianDiagSeries 0) = 0 := coeff_mahonianDiagSeries_zero_two
  have hS3 : coeff 3 (mahonianDiagSeries 0) = 1 := coeff_mahonianDiagSeries_zero_three
  rw [hrange, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [map_sub, coeff_one, coeff_map, coeff_zero_posSqrt,
    coeff_succ_posSqrt_one_sub_four_mul_X, hS0, hS1, hS2, hS3, catalan_zero, catalan_three]
  norm_num

end Witnesses

end PaperLib.PowerSeries
