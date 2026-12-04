module

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.Ring.GeomSum

/-!
# Hessenberg–Toeplitz Matrices, Power-Series Inversion, and Trudi's Formula

This module develops lower Hessenberg–Toeplitz matrices, their determinantal recurrences,
formal power-series inversion identities, Trudi's determinantal formulas (in both integer
composition and multinomial partition forms), and Komatsu–Ramírez Hessenberg–Toeplitz
inversion over arbitrary commutative rings `R`:

1. **Hessenberg–Toeplitz matrix constructors and basic API**:
   `Matrix.hessenbergToeplitz a₀ a n` has lower-triangular entries `a (i - j + 1)` (`j ≤ i`),
   superdiagonal entries `a₀` (`j = i + 1`), and `0` above the superdiagonal, with unit- and
   negative-unit-superdiagonal specializations `Matrix.unitHessenbergToeplitz` (`a₀ = 1`) and
   `Matrix.negUnitHessenbergToeplitz` (`a₀ = -1`), leading principal submatrix stability
   (`submatrix_castLE_*`), ring-homomorphism naturality (`map_*`), and transposition bridge
   `Matrix.transpose_hessenbergToeplitz_eq_hessenbergColMatrix` to
   `PaperLib.LinearAlgebra.Determinant.UpperHessenberg`.
2. **Determinantal recurrences and sequence recovery**:
   `Matrix.det_hessenbergToeplitz_zero`, `Matrix.det_hessenbergToeplitz_one`,
   `Matrix.det_hessenbergToeplitz_succ`, and `Matrix.det_hessenbergToeplitz_eq_of_rec` (plus unit
   and negative-unit specializations).
3. **Formal power-series identities**:
   `PowerSeries.mk_det_hessenbergToeplitz_mul_eq_one` and
   `PowerSeries.det_hessenbergToeplitz_sub_one_mul_eq` expressing the generating series of
   Hessenberg–Toeplitz determinants as the formal power series reciprocal of
   `1 - ∑_{m ≥ 1} (-a₀)^{m - 1} a_m X^m`.
4. **Trudi's formula (composition and multinomial partition forms)**:
   Composition form `Matrix.det_hessenbergToeplitz_eq_sum_posCompositions` and length-stratified
   form `Matrix.det_hessenbergToeplitz_eq_sum_posCompositionsOfLength` bridging to
   `PaperLib.Combinatorics.Enumerative.WeakComposition`, together with partition multiplicity
   vectors `Combinatorics.trudiPartVectors` (`Combinatorics.mem_trudiPartVectors_iff`) and the
   multinomial expansions `Matrix.det_hessenbergToeplitz_eq_sum_multinomial`,
   `Matrix.det_unitHessenbergToeplitz_eq_sum_multinomial`,
   `Matrix.det_negUnitHessenbergToeplitz_eq_sum_multinomial`, and
   `Matrix.det_negUnitHessenbergToeplitz_nat_eq_sum_multinomial`.
5. **Komatsu–Ramírez Hessenberg–Toeplitz inversion and witnesses**:
   `Matrix.det_unitHessenbergToeplitz_inversion` showing that the unit-superdiagonal
   Hessenberg–Toeplitz transform is an involution on sequences indexed by `n ≥ 1`, followed by
   concrete `3 × 3` determinant, inversion, and `n = 0` sharpness witnesses over `ℤ`.

## Main declarations

* `Matrix.hessenbergToeplitz`, `Matrix.hessenbergToeplitz_def`, `Matrix.hessenbergToeplitz_apply`,
  `Matrix.unitHessenbergToeplitz`, `Matrix.unitHessenbergToeplitz_def`,
  `Matrix.unitHessenbergToeplitz_apply`, `Matrix.negUnitHessenbergToeplitz`,
  `Matrix.negUnitHessenbergToeplitz_def`, `Matrix.negUnitHessenbergToeplitz_apply`
* `Matrix.submatrix_castLE_hessenbergToeplitz`, `Matrix.map_hessenbergToeplitz`,
  `Matrix.transpose_hessenbergToeplitz_eq_hessenbergColMatrix`
* `Matrix.det_hessenbergToeplitz_zero`, `Matrix.det_hessenbergToeplitz_one`,
  `Matrix.det_hessenbergToeplitz_succ`, `Matrix.det_hessenbergToeplitz_eq_of_rec`
* `PowerSeries.mk_det_hessenbergToeplitz_mul_eq_one`,
  `PowerSeries.det_hessenbergToeplitz_sub_one_mul_eq`
* `Matrix.det_hessenbergToeplitz_eq_sum_posCompositions`,
  `Matrix.det_hessenbergToeplitz_eq_sum_posCompositionsOfLength`
* `Combinatorics.trudiPartVectors`, `Combinatorics.trudiPartVectors_def`,
  `Combinatorics.mem_trudiPartVectors_iff`, `Matrix.det_hessenbergToeplitz_eq_sum_multinomial`,
  `Matrix.det_unitHessenbergToeplitz_eq_sum_multinomial`,
  `Matrix.det_negUnitHessenbergToeplitz_eq_sum_multinomial`,
  `Matrix.det_negUnitHessenbergToeplitz_nat_eq_sum_multinomial`
* `Matrix.det_unitHessenbergToeplitz_inversion`
* `Matrix.hessenbergToeplitz_trudi_fin_three_witness`,
  `Matrix.unitHessenbergToeplitz_inversion_int_witness`,
  `Matrix.det_hessenbergToeplitz_trudi_zero_ne`
-/

@[expose] public section

/-! ### 1. Hessenberg–Toeplitz matrix constructors and basic API -/

namespace Matrix

section HessenbergToeplitz

variable {R : Type*} [Zero R]

/-- The `n × n` lower Hessenberg–Toeplitz matrix with superdiagonal parameter `a₀` and
lower-triangular Toeplitz entries `a (i - j + 1)` for `j ≤ i`. -/
def hessenbergToeplitz (a₀ : R) (a : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  of fun i j : Fin n ↦
    if (j : ℕ) ≤ i then a ((i : ℕ) - j + 1)
    else if (j : ℕ) = (i : ℕ) + 1 then a₀ else 0

/-- Definitional unfolding of `Matrix.hessenbergToeplitz`. -/
theorem hessenbergToeplitz_def (a₀ : R) (a : ℕ → R) (n : ℕ) :
    hessenbergToeplitz a₀ a n =
      of fun i j : Fin n ↦
        if (j : ℕ) ≤ i then a ((i : ℕ) - j + 1)
        else if (j : ℕ) = (i : ℕ) + 1 then a₀ else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.hessenbergToeplitz`. -/
@[simp, grind =]
theorem hessenbergToeplitz_apply (a₀ : R) (a : ℕ → R) {n : ℕ} (i j : Fin n) :
    hessenbergToeplitz a₀ a n i j =
      if (j : ℕ) ≤ i then a ((i : ℕ) - j + 1)
      else if (j : ℕ) = (i : ℕ) + 1 then a₀ else 0 :=
  rfl

/-- Leading `k × k` principal submatrix stability for `Matrix.hessenbergToeplitz`. -/
@[simp, grind =]
theorem submatrix_castLE_hessenbergToeplitz (a₀ : R) (a : ℕ → R) {k n : ℕ} (h : k ≤ n) :
    (hessenbergToeplitz a₀ a n).submatrix (Fin.castLE h) (Fin.castLE h) =
      hessenbergToeplitz a₀ a k := by
  ext i j
  simp

end HessenbergToeplitz

section UnitHessenbergToeplitz

variable {R : Type*} [Zero R] [One R]

/-- The unit-superdiagonal specialization of `hessenbergToeplitz` with `a₀ = 1`. -/
def unitHessenbergToeplitz (a : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  hessenbergToeplitz 1 a n

/-- Definitional unfolding of `Matrix.unitHessenbergToeplitz`. -/
theorem unitHessenbergToeplitz_def (a : ℕ → R) (n : ℕ) :
    unitHessenbergToeplitz a n = hessenbergToeplitz 1 a n :=
  rfl

/-- Entrywise evaluation of `Matrix.unitHessenbergToeplitz`. -/
@[simp, grind =]
theorem unitHessenbergToeplitz_apply (a : ℕ → R) {n : ℕ} (i j : Fin n) :
    unitHessenbergToeplitz a n i j =
      if (j : ℕ) ≤ i then a ((i : ℕ) - j + 1)
      else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 :=
  rfl

/-- Leading `k × k` principal submatrix stability for `Matrix.unitHessenbergToeplitz`. -/
@[simp, grind =]
theorem submatrix_castLE_unitHessenbergToeplitz (a : ℕ → R) {k n : ℕ} (h : k ≤ n) :
    (unitHessenbergToeplitz a n).submatrix (Fin.castLE h) (Fin.castLE h) =
      unitHessenbergToeplitz a k :=
  submatrix_castLE_hessenbergToeplitz 1 a h

end UnitHessenbergToeplitz

section NegUnitHessenbergToeplitz

variable {R : Type*} [Zero R] [One R] [Neg R]

/-- The negative-unit-superdiagonal specialization of `hessenbergToeplitz` with `a₀ = -1`. -/
def negUnitHessenbergToeplitz (a : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  hessenbergToeplitz (-1) a n

/-- Definitional unfolding of `Matrix.negUnitHessenbergToeplitz`. -/
theorem negUnitHessenbergToeplitz_def (a : ℕ → R) (n : ℕ) :
    negUnitHessenbergToeplitz a n = hessenbergToeplitz (-1) a n :=
  rfl

/-- Entrywise evaluation of `Matrix.negUnitHessenbergToeplitz`. -/
@[simp, grind =]
theorem negUnitHessenbergToeplitz_apply (a : ℕ → R) {n : ℕ} (i j : Fin n) :
    negUnitHessenbergToeplitz a n i j =
      if (j : ℕ) ≤ i then a ((i : ℕ) - j + 1)
      else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0 :=
  rfl

/-- Leading `k × k` principal submatrix stability for `Matrix.negUnitHessenbergToeplitz`. -/
@[simp, grind =]
theorem submatrix_castLE_negUnitHessenbergToeplitz (a : ℕ → R) {k n : ℕ} (h : k ≤ n) :
    (negUnitHessenbergToeplitz a n).submatrix (Fin.castLE h) (Fin.castLE h) =
      negUnitHessenbergToeplitz a k :=
  submatrix_castLE_hessenbergToeplitz (-1) a h

end NegUnitHessenbergToeplitz

section MapAndTranspose

variable {R S : Type*}

/-- Semiring-homomorphism naturality of `Matrix.hessenbergToeplitz` under `Matrix.map`. -/
@[simp, grind =]
theorem map_hessenbergToeplitz [Semiring R] [Semiring S] (f : R →+* S) (a₀ : R) (a : ℕ → R)
    (n : ℕ) :
    (hessenbergToeplitz a₀ a n).map f = hessenbergToeplitz (f a₀) (fun k ↦ f (a k)) n := by
  ext i j
  rw [map_apply, hessenbergToeplitz_apply, hessenbergToeplitz_apply]
  split_ifs <;> simp

/-- `RingHom.mapMatrix` form of `Matrix.map_hessenbergToeplitz`. -/
theorem mapMatrix_hessenbergToeplitz [Semiring R] [Semiring S] (f : R →+* S) (a₀ : R)
    (a : ℕ → R) (n : ℕ) :
    f.mapMatrix (hessenbergToeplitz a₀ a n) = hessenbergToeplitz (f a₀) (fun k ↦ f (a k)) n :=
  map_hessenbergToeplitz f a₀ a n

/-- Semiring-homomorphism naturality of `Matrix.unitHessenbergToeplitz` under `Matrix.map`. -/
@[simp, grind =]
theorem map_unitHessenbergToeplitz [Semiring R] [Semiring S] (f : R →+* S) (a : ℕ → R) (n : ℕ) :
    (unitHessenbergToeplitz a n).map f = unitHessenbergToeplitz (fun k ↦ f (a k)) n := by
  rw [unitHessenbergToeplitz_def, map_hessenbergToeplitz, map_one, unitHessenbergToeplitz_def]

/-- `RingHom.mapMatrix` form of `Matrix.map_unitHessenbergToeplitz`. -/
theorem mapMatrix_unitHessenbergToeplitz [Semiring R] [Semiring S] (f : R →+* S) (a : ℕ → R)
    (n : ℕ) :
    f.mapMatrix (unitHessenbergToeplitz a n) = unitHessenbergToeplitz (fun k ↦ f (a k)) n :=
  map_unitHessenbergToeplitz f a n

/-- Ring-homomorphism naturality of `Matrix.negUnitHessenbergToeplitz` under `Matrix.map`. -/
@[simp, grind =]
theorem map_negUnitHessenbergToeplitz [Ring R] [Ring S] (f : R →+* S) (a : ℕ → R) (n : ℕ) :
    (negUnitHessenbergToeplitz a n).map f = negUnitHessenbergToeplitz (fun k ↦ f (a k)) n := by
  rw [negUnitHessenbergToeplitz_def, map_hessenbergToeplitz, map_neg, map_one,
    negUnitHessenbergToeplitz_def]

/-- `RingHom.mapMatrix` form of `Matrix.map_negUnitHessenbergToeplitz`. -/
theorem mapMatrix_negUnitHessenbergToeplitz [Ring R] [Ring S] (f : R →+* S) (a : ℕ → R)
    (n : ℕ) :
    f.mapMatrix (negUnitHessenbergToeplitz a n) =
      negUnitHessenbergToeplitz (fun k ↦ f (a k)) n :=
  map_negUnitHessenbergToeplitz f a n

/-- Transposing `Matrix.hessenbergToeplitz a₀ a n` yields the upper-Hessenberg column matrix
`Matrix.hessenbergColMatrix (fun j i ↦ a (j - i + 1)) (fun _ ↦ -a₀) n`. -/
theorem transpose_hessenbergToeplitz_eq_hessenbergColMatrix [AddGroup R] (a₀ : R) (a : ℕ → R)
    (n : ℕ) :
    (hessenbergToeplitz a₀ a n)ᵀ =
      hessenbergColMatrix (fun j i ↦ a (j - i + 1)) (fun _ ↦ -a₀) n := by
  ext i j
  rw [transpose_apply, hessenbergToeplitz_apply, hessenbergColMatrix_apply]
  simp only [neg_neg]

/-- Transposing `Matrix.negUnitHessenbergToeplitz a n` yields
`Matrix.unitHessenbergColMatrix (fun j i ↦ a (j - i + 1)) n`. -/
theorem transpose_negUnitHessenbergToeplitz_eq_unitHessenbergColMatrix
    [Zero R] [One R] [Neg R] (a : ℕ → R) (n : ℕ) :
    (negUnitHessenbergToeplitz a n)ᵀ =
      unitHessenbergColMatrix (fun j i ↦ a (j - i + 1)) n :=
  rfl

/-- The transpose of `Matrix.hessenbergToeplitz a₀ a n` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_transpose_hessenbergToeplitz [AddGroup R] (a₀ : R) (a : ℕ → R)
    (n : ℕ) :
    (hessenbergToeplitz a₀ a n)ᵀ.IsUpperHessenberg := by
  rw [transpose_hessenbergToeplitz_eq_hessenbergColMatrix]
  exact isUpperHessenberg_hessenbergColMatrix _ _ n

/-- The transpose of `Matrix.unitHessenbergToeplitz a n` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_transpose_unitHessenbergToeplitz [AddGroup R] [One R] (a : ℕ → R)
    (n : ℕ) :
    (unitHessenbergToeplitz a n)ᵀ.IsUpperHessenberg :=
  isUpperHessenberg_transpose_hessenbergToeplitz 1 a n

/-- The transpose of `Matrix.negUnitHessenbergToeplitz a n` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_transpose_negUnitHessenbergToeplitz [Zero R] [One R] [Neg R]
    (a : ℕ → R) (n : ℕ) :
    (negUnitHessenbergToeplitz a n)ᵀ.IsUpperHessenberg := by
  rw [transpose_negUnitHessenbergToeplitz_eq_unitHessenbergColMatrix]
  exact isUpperHessenberg_unitHessenbergColMatrix _ n

end MapAndTranspose

/-! ### 2. Determinantal recurrences and sequence recovery -/

section HessenbergToeplitzDet

variable {R : Type*} [CommRing R]

/-- Determinant of the `0 × 0` Hessenberg–Toeplitz matrix. -/
theorem det_hessenbergToeplitz_zero (a₀ : R) (a : ℕ → R) :
    (hessenbergToeplitz a₀ a 0).det = 1 :=
  det_isEmpty

/-- Determinant of the `1 × 1` Hessenberg–Toeplitz matrix. -/
theorem det_hessenbergToeplitz_one (a₀ : R) (a : ℕ → R) :
    (hessenbergToeplitz a₀ a 1).det = a 1 := by
  rw [det_fin_one, hessenbergToeplitz_apply]
  simp

/-- Last-row / last-column recursive expansion of `(hessenbergToeplitz a₀ a (k + 1)).det`. -/
theorem det_hessenbergToeplitz_succ (a₀ : R) (a : ℕ → R) (k : ℕ) :
    (hessenbergToeplitz a₀ a (k + 1)).det =
      ∑ i ∈ Finset.range (k + 1),
        (-a₀) ^ (k - i) * a (k - i + 1) * (hessenbergToeplitz a₀ a i).det := by
  rw [← det_transpose, transpose_hessenbergToeplitz_eq_hessenbergColMatrix,
    det_hessenbergColMatrix_succ]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.prod_const, Nat.card_Ico, ← transpose_hessenbergToeplitz_eq_hessenbergColMatrix,
    det_transpose]

/-- Sequence recovery for `Matrix.hessenbergToeplitz`: if `u 0 = 1` and
`u (k + 1) = ∑ i ∈ Finset.range (k + 1), (-a₀) ^ (k - i) * a (k - i + 1) * u i` for all `k < n`,
then `(hessenbergToeplitz a₀ a n).det = u n`. -/
theorem det_hessenbergToeplitz_eq_of_rec {a₀ : R} {a u : ℕ → R} {n : ℕ}
    (h0 : u 0 = 1)
    (hrec : ∀ k < n,
      u (k + 1) = ∑ i ∈ Finset.range (k + 1), (-a₀) ^ (k - i) * a (k - i + 1) * u i) :
    (hessenbergToeplitz a₀ a n).det = u n := by
  rw [← det_transpose, transpose_hessenbergToeplitz_eq_hessenbergColMatrix]
  refine det_hessenbergColMatrix_eq_of_rec_one h0 fun k hk ↦ ?_
  rw [hrec k hk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.prod_const, Nat.card_Ico]

/-- Determinant of the `0 × 0` unit-superdiagonal Hessenberg–Toeplitz matrix. -/
theorem det_unitHessenbergToeplitz_zero (a : ℕ → R) :
    (unitHessenbergToeplitz a 0).det = 1 :=
  det_hessenbergToeplitz_zero 1 a

/-- Determinant of the `1 × 1` unit-superdiagonal Hessenberg–Toeplitz matrix. -/
theorem det_unitHessenbergToeplitz_one (a : ℕ → R) :
    (unitHessenbergToeplitz a 1).det = a 1 :=
  det_hessenbergToeplitz_one 1 a

/-- Recursive expansion of `(unitHessenbergToeplitz a (k + 1)).det`. -/
theorem det_unitHessenbergToeplitz_succ (a : ℕ → R) (k : ℕ) :
    (unitHessenbergToeplitz a (k + 1)).det =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - i) * a (k - i + 1) * (unitHessenbergToeplitz a i).det :=
  det_hessenbergToeplitz_succ 1 a k

/-- Sequence recovery for `Matrix.unitHessenbergToeplitz`. -/
theorem det_unitHessenbergToeplitz_eq_of_rec {a u : ℕ → R} {n : ℕ}
    (h0 : u 0 = 1)
    (hrec : ∀ k < n,
      u (k + 1) = ∑ i ∈ Finset.range (k + 1), (-1 : R) ^ (k - i) * a (k - i + 1) * u i) :
    (unitHessenbergToeplitz a n).det = u n :=
  det_hessenbergToeplitz_eq_of_rec h0 hrec

/-- Determinant of the `0 × 0` negative-unit-superdiagonal Hessenberg–Toeplitz matrix. -/
theorem det_negUnitHessenbergToeplitz_zero (a : ℕ → R) :
    (negUnitHessenbergToeplitz a 0).det = 1 :=
  det_hessenbergToeplitz_zero (-1) a

/-- Determinant of the `1 × 1` negative-unit-superdiagonal Hessenberg–Toeplitz matrix. -/
theorem det_negUnitHessenbergToeplitz_one (a : ℕ → R) :
    (negUnitHessenbergToeplitz a 1).det = a 1 :=
  det_hessenbergToeplitz_one (-1) a

/-- Recursive expansion of `(negUnitHessenbergToeplitz a (k + 1)).det`. -/
theorem det_negUnitHessenbergToeplitz_succ (a : ℕ → R) (k : ℕ) :
    (negUnitHessenbergToeplitz a (k + 1)).det =
      ∑ i ∈ Finset.range (k + 1), a (k - i + 1) * (negUnitHessenbergToeplitz a i).det := by
  rw [negUnitHessenbergToeplitz_def, det_hessenbergToeplitz_succ]
  simp [negUnitHessenbergToeplitz_def]

/-- Sequence recovery for `Matrix.negUnitHessenbergToeplitz`. -/
theorem det_negUnitHessenbergToeplitz_eq_of_rec {a u : ℕ → R} {n : ℕ}
    (h0 : u 0 = 1)
    (hrec : ∀ k < n, u (k + 1) = ∑ i ∈ Finset.range (k + 1), a (k - i + 1) * u i) :
    (negUnitHessenbergToeplitz a n).det = u n := by
  refine det_hessenbergToeplitz_eq_of_rec h0 fun k hk ↦ ?_
  rw [hrec k hk]
  simp

end HessenbergToeplitzDet

end Matrix

/-! ### 3. Formal power-series identities -/

namespace PowerSeries

section HessenbergToeplitzPowerSeries

variable {R : Type*} [CommRing R]

/-- The formal power series of Hessenberg–Toeplitz determinants `∑_{n ≥ 0} det(H_n) X^n` is the
reciprocal of `1 - ∑_{m ≥ 1} (-a₀)^{m - 1} a_m X^m` in `R⟦X⟧`. -/
theorem mk_det_hessenbergToeplitz_mul_eq_one (a₀ : R) (a : ℕ → R) :
    PowerSeries.mk (fun n ↦ (Matrix.hessenbergToeplitz a₀ a n).det) *
        (1 - PowerSeries.mk fun m ↦ if m = 0 then (0 : R) else (-a₀) ^ (m - 1) * a m) =
      1 := by
  let g : PowerSeries R := PowerSeries.mk fun m ↦ if m = 0 then 0 else (-a₀) ^ (m - 1) * a m
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk fun m ↦ (Matrix.hessenbergToeplitz a₀ a m).det) *
      PowerSeries.coeff j (1 - g))]
  cases n with
  | zero =>
    simp [g]
  | succ k =>
    rw [Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_mk, map_sub,
      PowerSeries.coeff_one, PowerSeries.coeff_mk]
    simp only [↓reduceIte, sub_zero, mul_one, PowerSeries.coeff_one, Nat.succ_ne_zero]
    have hsum :
        (∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff i (PowerSeries.mk fun m ↦ (Matrix.hessenbergToeplitz a₀ a m).det) *
            PowerSeries.coeff (k + 1 - i) (1 - g)) =
          -(Matrix.hessenbergToeplitz a₀ a (k + 1)).det := by
      rw [Matrix.det_hessenbergToeplitz_succ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne : k + 1 - i ≠ 0 := by omega
      have hsub : k + 1 - i - 1 = k - i := by omega
      have hadd : k + 1 - i = k - i + 1 := by omega
      rw [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one, ite_eq_right hne,
        PowerSeries.coeff_mk, ite_eq_right hne, hsub, hadd]
      ring
    rw [hsum, neg_add_cancel]

/-- Positive-degree generating series identity for Hessenberg–Toeplitz determinants:
letting `g := ∑_{m ≥ 1} (-a₀)^{m - 1} a_m X^m`, we have
`(∑_{n ≥ 1} det(H_n) X^n) * (1 - g) = g` in `R⟦X⟧`. -/
theorem det_hessenbergToeplitz_sub_one_mul_eq (a₀ : R) (a : ℕ → R) :
    let g : PowerSeries R :=
      PowerSeries.mk fun m ↦ if m = 0 then (0 : R) else (-a₀) ^ (m - 1) * a m
    PowerSeries.mk (fun n ↦ if n = 0 then (0 : R) else (Matrix.hessenbergToeplitz a₀ a n).det) *
      (1 - g) = g := by
  intro g
  have hsub :
      PowerSeries.mk (fun n ↦ if n = 0 then (0 : R) else (Matrix.hessenbergToeplitz a₀ a n).det) =
        PowerSeries.mk (fun n ↦ (Matrix.hessenbergToeplitz a₀ a n).det) - 1 := by
    ext n
    cases n with
    | zero => simp
    | succ k => simp
  calc
    PowerSeries.mk (fun n ↦ if n = 0 then (0 : R) else (Matrix.hessenbergToeplitz a₀ a n).det) *
        (1 - g)
      = (PowerSeries.mk (fun n ↦ (Matrix.hessenbergToeplitz a₀ a n).det) - 1) * (1 - g) := by
          rw [hsub]
    _ = PowerSeries.mk (fun n ↦ (Matrix.hessenbergToeplitz a₀ a n).det) * (1 - g) - (1 - g) := by
          rw [sub_mul, one_mul]
    _ = 1 - (1 - g) := by rw [mk_det_hessenbergToeplitz_mul_eq_one]
    _ = g := sub_sub_cancel 1 g

end HessenbergToeplitzPowerSeries

end PowerSeries

/-! ### 4. Trudi's formula — Composition form -/

namespace Matrix

section TrudiComposition

variable {R : Type*} [CommRing R]

private theorem neg_one_pow_length_mul_prod_neg_pow (a₀ : R) (a : ℕ → R) (L : List ℕ)
    (hL : ∀ m ∈ L, 1 ≤ m) :
    (-1 : R) ^ L.length * (L.map fun m ↦ -((-a₀) ^ (m - 1) * a m)).prod =
      (-a₀) ^ (L.sum - L.length) * (L.map a).prod := by
  induction L with
  | nil => simp
  | cons m L ih =>
    have hm : 1 ≤ m := hL m (by simp)
    have hL' : ∀ x ∈ L, 1 ≤ x := fun x hx ↦ hL x (by simp [hx])
    have hlen : L.length ≤ L.sum := Combinatorics.length_le_sum_of_forall_pos hL'
    rw [List.length_cons, List.map_cons, List.prod_cons, List.sum_cons,
      List.map_cons, List.prod_cons]
    have hexp : (m - 1) + (L.sum - L.length) = (m + L.sum) - (L.length + 1) := by omega
    calc
      (-1 : R) ^ (L.length + 1) *
          (-((-a₀) ^ (m - 1) * a m) * (L.map fun k ↦ -((-a₀) ^ (k - 1) * a k)).prod)
        = ((-1 : R) * (-1)) * ((-a₀) ^ (m - 1) * a m) *
            ((-1 : R) ^ L.length * (L.map fun k ↦ -((-a₀) ^ (k - 1) * a k)).prod) := by
            rw [pow_succ]; ring
      _ = ((-1 : R) * (-1)) * ((-a₀) ^ (m - 1) * a m) *
            ((-a₀) ^ (L.sum - L.length) * (L.map a).prod) := by
            rw [ih hL']
      _ = (-a₀) ^ ((m - 1) + (L.sum - L.length)) * (a m * (L.map a).prod) := by
            rw [pow_add]; ring
      _ = (-a₀) ^ ((m + L.sum) - (L.length + 1)) * (a m * (L.map a).prod) := by
            rw [hexp]

private theorem det_hessenbergToeplitz_eq_sum_posCompositions_aux (a₀ : R) (a : ℕ → R) (n : ℕ) :
    (hessenbergToeplitz a₀ a n).det =
      ∑ L ∈ Combinatorics.posCompositions n, (-a₀) ^ (n - L.length) * (L.map a).prod := by
  let y : ℕ → R := fun m ↦ -((-a₀) ^ (m - 1) * a m)
  have hdet : (hessenbergToeplitz a₀ a n).det = Combinatorics.posCompositionSignedSum y n := by
    refine det_hessenbergToeplitz_eq_of_rec (Combinatorics.posCompositionSignedSum_zero y)
      fun k _ ↦ ?_
    rw [Combinatorics.posCompositionSignedSum_eq_neg_sum_range y (Nat.succ_pos k),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub1 : (k + 1 - i) - 1 = k - i := by omega
    have hsub2 : k + 1 - i = k - i + 1 := by omega
    dsimp only [y]
    rw [hsub1, hsub2]
    ring
  rw [hdet, Combinatorics.posCompositionSignedSum_def]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  rcases Combinatorics.mem_posCompositions_iff.mp hL with ⟨hpos, hsum⟩
  rw [neg_one_pow_length_mul_prod_neg_pow a₀ a L hpos, hsum]

/-- **Trudi's formula (integer-composition form).** Over any commutative ring `R`, for `1 ≤ n`,
`(hessenbergToeplitz a₀ a n).det =
  ∑ L ∈ Combinatorics.posCompositions n, (-a₀) ^ (n - L.length) * (L.map a).prod`. -/
theorem det_hessenbergToeplitz_eq_sum_posCompositions (a₀ : R) (a : ℕ → R) {n : ℕ}
    (_hn : 1 ≤ n) :
    (hessenbergToeplitz a₀ a n).det =
      ∑ L ∈ Combinatorics.posCompositions n, (-a₀) ^ (n - L.length) * (L.map a).prod :=
  det_hessenbergToeplitz_eq_sum_posCompositions_aux a₀ a n

/-- **Trudi's formula (length-stratified composition form).** Over any commutative ring `R`, for
`1 ≤ n`, `(hessenbergToeplitz a₀ a n).det =
  ∑ ℓ ∈ Finset.Icc 1 n, (-a₀) ^ (n - ℓ) *
    ∑ L ∈ Combinatorics.posCompositionsOfLength ℓ n, (L.map a).prod`. -/
theorem det_hessenbergToeplitz_eq_sum_posCompositionsOfLength (a₀ : R) (a : ℕ → R) {n : ℕ}
    (hn : 1 ≤ n) :
    (hessenbergToeplitz a₀ a n).det =
      ∑ ℓ ∈ Finset.Icc 1 n, (-a₀) ^ (n - ℓ) *
        ∑ L ∈ Combinatorics.posCompositionsOfLength ℓ n, (L.map a).prod := by
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [det_hessenbergToeplitz_eq_sum_posCompositions a₀ a hn,
    Combinatorics.sum_posCompositions_eq_sum_posCompositionsOfLength n,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n),
    Combinatorics.posCompositionsOfLength_zero_left, ite_eq_right (by omega),
    Finset.sum_empty, zero_add, hIco]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  rw [(Combinatorics.mem_posCompositionsOfLength_iff.mp hL).1]

/-- Composition-form Trudi formula for `Matrix.unitHessenbergToeplitz` (`a₀ = 1`). -/
theorem det_unitHessenbergToeplitz_eq_sum_posCompositions (a : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    (unitHessenbergToeplitz a n).det =
      ∑ L ∈ Combinatorics.posCompositions n, (-1 : R) ^ (n - L.length) * (L.map a).prod :=
  det_hessenbergToeplitz_eq_sum_posCompositions 1 a hn

/-- Composition-form Trudi formula for `Matrix.negUnitHessenbergToeplitz` (`a₀ = -1`). -/
theorem det_negUnitHessenbergToeplitz_eq_sum_posCompositions (a : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    (negUnitHessenbergToeplitz a n).det =
      ∑ L ∈ Combinatorics.posCompositions n, (L.map a).prod := by
  rw [negUnitHessenbergToeplitz_def, det_hessenbergToeplitz_eq_sum_posCompositions (-1) a hn]
  simp

end TrudiComposition

end Matrix

/-! ### 5. Trudi's formula — Multinomial partition form -/

namespace Combinatorics

/-- The finite set of partition multiplicity vectors `v : Fin n → ℕ` satisfying
`∑ i : Fin n, (i.1 + 1) * v i = n`. -/
def trudiPartVectors (n : ℕ) : Finset (Fin n → ℕ) :=
  ((Finset.range (n + 1)).biUnion (Finset.finAntidiagonal n)).filter
    fun v ↦ (∑ i : Fin n, (i.1 + 1) * v i) = n

/-- Definitional unfolding of `Combinatorics.trudiPartVectors`. -/
theorem trudiPartVectors_def (n : ℕ) :
    trudiPartVectors n =
      ((Finset.range (n + 1)).biUnion (Finset.finAntidiagonal n)).filter
        fun v ↦ (∑ i : Fin n, (i.1 + 1) * v i) = n :=
  rfl

/-- Membership characterization for `Combinatorics.trudiPartVectors`:
`v ∈ trudiPartVectors n ↔ (∑ i : Fin n, (i.1 + 1) * v i) = n`. -/
@[simp, grind =]
theorem mem_trudiPartVectors_iff {n : ℕ} {v : Fin n → ℕ} :
    v ∈ trudiPartVectors n ↔ (∑ i : Fin n, (i.1 + 1) * v i) = n := by
  simp only [trudiPartVectors, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_finAntidiagonal, and_iff_right_iff_imp]
  intro hsum
  refine ⟨∑ i : Fin n, v i, Nat.lt_succ_of_le ?_, rfl⟩
  calc
    ∑ i : Fin n, v i = ∑ i : Fin n, 1 * v i := by simp
    _ ≤ ∑ i : Fin n, (i.1 + 1) * v i :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (v i) (Nat.succ_pos i.1)
    _ = n := hsum

end Combinatorics

namespace Matrix

section TrudiMultinomial

variable {R : Type*} [CommRing R]

private theorem coeff_trunc_poly_eq {n : ℕ} (a₀ : R) (a : ℕ → R) {m : ℕ} (hm : m ≤ n) :
    PowerSeries.coeff m
        (PowerSeries.mk fun r ↦ if r = 0 then (0 : R) else (-a₀) ^ (r - 1) * a r) =
      PowerSeries.coeff m
        (∑ i : Fin n, PowerSeries.C ((-a₀) ^ i.1 * a (i.1 + 1)) * PowerSeries.X ^ (i.1 + 1)) := by
  rw [PowerSeries.coeff_mk, map_sum]
  simp_rw [PowerSeries.coeff_C_mul_X_pow]
  cases m with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    let j : Fin n := ⟨r, by omega⟩
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro i _ hij
      have hne : r ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
      simp [hne]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

private theorem coeff_pow_eq_coeff_trunc_poly {n : ℕ} (a₀ : R) (a : ℕ → R) (k m : ℕ)
    (hm : m ≤ n) :
    PowerSeries.coeff m
        ((PowerSeries.mk fun r ↦ if r = 0 then (0 : R) else (-a₀) ^ (r - 1) * a r) ^ k) =
      PowerSeries.coeff m
        ((∑ i : Fin n, PowerSeries.C ((-a₀) ^ i.1 * a (i.1 + 1)) * PowerSeries.X ^ (i.1 + 1)) ^
          k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    have hp1 : p.1 ≤ n := by omega
    have hp2 : p.2 ≤ n := by omega
    rw [ih p.1 hp1, coeff_trunc_poly_eq a₀ a hp2]

private theorem coeff_n_pow_trunc_poly (a₀ : R) (a : ℕ → R) (n k : ℕ) :
    PowerSeries.coeff n
        ((∑ i : Fin n, PowerSeries.C ((-a₀) ^ i.1 * a (i.1 + 1)) * PowerSeries.X ^ (i.1 + 1)) ^
          k) =
      ∑ v ∈ Finset.finAntidiagonal n k,
        if (∑ i : Fin n, (i.1 + 1) * v i) = n then
          (-a₀) ^ (n - ∑ i : Fin n, v i) * (Nat.multinomial Finset.univ v : R) *
            ∏ i : Fin n, a (i.1 + 1) ^ v i
        else 0 := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum]
  have hpi : Finset.piAntidiag (Finset.univ : Finset (Fin n)) k = Finset.finAntidiagonal n k := by
    ext v
    simp
  rw [hpi]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hprod :
      (Nat.multinomial Finset.univ v : PowerSeries R) *
          ∏ i : Fin n, (PowerSeries.C ((-a₀) ^ i.1 * a (i.1 + 1)) * PowerSeries.X ^ (i.1 + 1)) ^
            v i =
        PowerSeries.C ((Nat.multinomial Finset.univ v : R) *
          ((-a₀) ^ (∑ i : Fin n, i.1 * v i) * ∏ i : Fin n, a (i.1 + 1) ^ v i)) *
          PowerSeries.X ^ (∑ i : Fin n, (i.1 + 1) * v i) := by
    simp_rw [map_mul PowerSeries.C, mul_pow, Finset.prod_mul_distrib, ← map_pow PowerSeries.C,
      ← map_prod PowerSeries.C, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    rw [← map_natCast PowerSeries.C, ← mul_assoc, ← map_mul PowerSeries.C]
  rw [hprod, PowerSeries.coeff_C_mul_X_pow]
  by_cases hsum : (∑ i : Fin n, (i.1 + 1) * v i) = n
  · rw [ite_eq_left hsum, ite_eq_left hsum.symm]
    have hsplit :
        ∑ i : Fin n, (i.1 + 1) * v i = (∑ i : Fin n, i.1 * v i) + ∑ i : Fin n, v i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hexp : ∑ i : Fin n, i.1 * v i = n - ∑ i : Fin n, v i := by omega
    rw [hexp]
    ring
  · rw [ite_eq_right hsum, ite_eq_right (fun h ↦ hsum h.symm)]

/-- **Trudi's formula (multinomial partition form).** Over any commutative ring `R`, for `1 ≤ n`,
`(hessenbergToeplitz a₀ a n).det =
  ∑ v ∈ Combinatorics.trudiPartVectors n,
    (-a₀) ^ (n - ∑ i : Fin n, v i) * (Nat.multinomial Finset.univ v : R) *
      ∏ i : Fin n, a (i.1 + 1) ^ v i`. -/
theorem det_hessenbergToeplitz_eq_sum_multinomial (a₀ : R) (a : ℕ → R) {n : ℕ} (_hn : 1 ≤ n) :
    (hessenbergToeplitz a₀ a n).det =
      ∑ v ∈ Combinatorics.trudiPartVectors n,
        (-a₀) ^ (n - ∑ i : Fin n, v i) * (Nat.multinomial Finset.univ v : R) *
          ∏ i : Fin n, a (i.1 + 1) ^ v i := by
  let g : PowerSeries R := PowerSeries.mk fun m ↦ if m = 0 then 0 else (-a₀) ^ (m - 1) * a m
  let D : PowerSeries R := PowerSeries.mk fun m ↦ (hessenbergToeplitz a₀ a m).det
  have hmul : D * (1 - g) = 1 := PowerSeries.mk_det_hessenbergToeplitz_mul_eq_one a₀ a
  have hgeom : (∑ k ∈ Finset.range (n + 1), g ^ k) = D - D * g ^ (n + 1) := by
    calc
      ∑ k ∈ Finset.range (n + 1), g ^ k
        = (D * (1 - g)) * ∑ k ∈ Finset.range (n + 1), g ^ k := by rw [hmul, one_mul]
      _ = D * ((1 - g) * ∑ k ∈ Finset.range (n + 1), g ^ k) := mul_assoc _ _ _
      _ = D * (1 - g ^ (n + 1)) := by rw [mul_neg_geom_sum]
      _ = D - D * g ^ (n + 1) := by rw [mul_sub, mul_one]
  have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
  have htail : PowerSeries.coeff n (D * g ^ (n + 1)) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    have hp2 : p.2 < n + 1 := by omega
    rw [Combinatorics.coeff_pow_powerSeries_eq_sum_posCompositionsOfLength hg0 (n + 1) p.2,
      Combinatorics.posCompositionsOfLength_eq_empty_of_lt hp2, Finset.sum_empty, mul_zero]
  have hdet_sum : (hessenbergToeplitz a₀ a n).det =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (g ^ k) := by
    have hcoeff := congrArg (PowerSeries.coeff n) hgeom
    rw [map_sum, map_sub, htail, sub_zero, PowerSeries.coeff_mk] at hcoeff
    exact hcoeff.symm
  rw [hdet_sum]
  have hpoly_sum :
      (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (g ^ k)) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ v ∈ Finset.finAntidiagonal n k,
            if (∑ i : Fin n, (i.1 + 1) * v i) = n then
              (-a₀) ^ (n - ∑ i : Fin n, v i) * (Nat.multinomial Finset.univ v : R) *
                ∏ i : Fin n, a (i.1 + 1) ^ v i
            else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_pow_eq_coeff_trunc_poly a₀ a k n le_rfl, coeff_n_pow_trunc_poly]
  rw [hpoly_sum, ← Finset.sum_biUnion]
  · rw [← Finset.sum_filter]
    rfl
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
    rw [Finset.mem_finAntidiagonal] at hv₁ hv₂
    exact hv₁.symm.trans hv₂

/-- Multinomial Trudi formula for `Matrix.unitHessenbergToeplitz` (`a₀ = 1`). -/
theorem det_unitHessenbergToeplitz_eq_sum_multinomial (a : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    (unitHessenbergToeplitz a n).det =
      ∑ v ∈ Combinatorics.trudiPartVectors n,
        (-1 : R) ^ (n - ∑ i : Fin n, v i) * (Nat.multinomial Finset.univ v : R) *
          ∏ i : Fin n, a (i.1 + 1) ^ v i :=
  det_hessenbergToeplitz_eq_sum_multinomial 1 a hn

/-- Multinomial Trudi formula for `Matrix.negUnitHessenbergToeplitz` (`a₀ = -1`). -/
theorem det_negUnitHessenbergToeplitz_eq_sum_multinomial (a : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    (negUnitHessenbergToeplitz a n).det =
      ∑ v ∈ Combinatorics.trudiPartVectors n,
        (Nat.multinomial Finset.univ v : R) * ∏ i : Fin n, a (i.1 + 1) ^ v i := by
  rw [negUnitHessenbergToeplitz_def, det_hessenbergToeplitz_eq_sum_multinomial (-1) a hn]
  simp

/-- Natural-number sequence form of `det_negUnitHessenbergToeplitz_eq_sum_multinomial`:
for `a : ℕ → ℕ` and `1 ≤ n`, `(negUnitHessenbergToeplitz (fun k ↦ (a k : R)) n).det` equals the
cast of the unsigned `ℕ` multinomial partition sum. -/
theorem det_negUnitHessenbergToeplitz_nat_eq_sum_multinomial (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (negUnitHessenbergToeplitz (fun k ↦ (a k : R)) n).det =
      ((∑ v ∈ Combinatorics.trudiPartVectors n,
        Nat.multinomial Finset.univ v * ∏ i : Fin n, a (i.1 + 1) ^ v i : ℕ) : R) := by
  rw [det_negUnitHessenbergToeplitz_eq_sum_multinomial (fun k ↦ (a k : R)) hn]
  push_cast
  rfl

end TrudiMultinomial

/-! ### 6. Komatsu–Ramírez Hessenberg–Toeplitz inversion -/

section Inversion

variable {R : Type*} [CommRing R]

/-- **Komatsu–Ramírez Hessenberg–Toeplitz inversion.** Over any commutative ring `R`, for any
sequences `a b : ℕ → R`, if `b n = (unitHessenbergToeplitz a n).det` for all `1 ≤ n`, then
`(unitHessenbergToeplitz b n).det = a n` for all `1 ≤ n`. -/
theorem det_unitHessenbergToeplitz_inversion {a b : ℕ → R}
    (hb : ∀ {n : ℕ}, 1 ≤ n → b n = (unitHessenbergToeplitz a n).det)
    {n : ℕ} (hn : 1 ≤ n) :
    (unitHessenbergToeplitz b n).det = a n := by
  let A : PowerSeries R := PowerSeries.mk fun m ↦ if m = 0 then 0 else a m
  let B : PowerSeries R := PowerSeries.mk fun m ↦ if m = 0 then 0 else b m
  let ga : PowerSeries R :=
    PowerSeries.mk fun m ↦ if m = 0 then 0 else (-1 : R) ^ (m - 1) * a m
  let gb : PowerSeries R :=
    PowerSeries.mk fun m ↦ if m = 0 then 0 else (-1 : R) ^ (m - 1) * b m
  let E : PowerSeries R := PowerSeries.mk fun m ↦ (unitHessenbergToeplitz b m).det
  let Eplus : PowerSeries R :=
    PowerSeries.mk fun m ↦ if m = 0 then 0 else (unitHessenbergToeplitz b m).det
  have hga : ga = -PowerSeries.rescale (-1 : R) A := by
    ext m
    rw [map_neg, PowerSeries.coeff_mk, PowerSeries.rescale_mk, PowerSeries.coeff_mk]
    cases m with
    | zero => simp
    | succ k => simp [pow_succ']
  have hgb : PowerSeries.rescale (-1 : R) B = -gb := by
    ext m
    rw [map_neg, PowerSeries.coeff_mk, PowerSeries.rescale_mk, PowerSeries.coeff_mk]
    cases m with
    | zero => simp
    | succ k => simp [pow_succ']
  have hBa : B * (1 - ga) = ga := by
    have hsub := PowerSeries.det_hessenbergToeplitz_sub_one_mul_eq (1 : R) a
    have hBeq :
        PowerSeries.mk
            (fun m ↦ if m = 0 then (0 : R) else (hessenbergToeplitz (1 : R) a m).det) =
          B := by
      ext m
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact (hb (Nat.succ_pos k)).symm
    simpa only [hBeq] using hsub
  have hgbA : gb * (1 + A) = A := by
    have hres := congrArg (PowerSeries.rescale (-1 : R)) hBa
    rw [map_mul, map_sub, map_one, hga, map_neg, sub_neg_eq_add, PowerSeries.rescale_rescale,
      neg_one_mul, neg_neg, PowerSeries.rescale_one, RingHom.id_apply, hgb, neg_mul] at hres
    exact neg_inj.mp hres
  have hAgb : A * (1 - gb) = gb := by
    calc
      A * (1 - gb) = A - A * gb := by rw [mul_sub, mul_one]
      _ = gb * (1 + A) - gb * A := by rw [hgbA, mul_comm A gb]
      _ = gb := by ring
  have hEgb : Eplus * (1 - gb) = gb := by
    simpa [unitHessenbergToeplitz_def, Eplus, gb] using
      PowerSeries.det_hessenbergToeplitz_sub_one_mul_eq (1 : R) b
  have hEone : (1 - gb) * E = 1 := by
    rw [mul_comm]
    simpa [unitHessenbergToeplitz_def, E, gb] using
      PowerSeries.mk_det_hessenbergToeplitz_mul_eq_one (1 : R) b
  have hEA : Eplus = A := by
    calc
      Eplus = Eplus * ((1 - gb) * E) := by rw [hEone, mul_one]
      _ = (Eplus * (1 - gb)) * E := (mul_assoc _ _ _).symm
      _ = (A * (1 - gb)) * E := by rw [hEgb, hAgb]
      _ = A * ((1 - gb) * E) := mul_assoc _ _ _
      _ = A := by rw [hEone, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff n) hEA
  have hn0 : n ≠ 0 := by omega
  simpa [Eplus, A, hn0] using hcoeff

end Inversion

/-! ### 7. Concrete non-vacuity and sharpness witnesses over `ℤ` -/

section Witnesses

private theorem det_hessenbergToeplitz_two {R : Type*} [CommRing R] (a₀ : R) (a : ℕ → R) :
    (hessenbergToeplitz a₀ a 2).det = a 1 ^ 2 - a₀ * a 2 := by
  rw [det_hessenbergToeplitz_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, det_hessenbergToeplitz_one, det_hessenbergToeplitz_zero]
  ring

/-- Active `3 × 3` determinant witness over `ℤ` with `a₀ = 2` and `a k = k ^ 2`:
both `(hessenbergToeplitz 2 a 3).det` and Trudi's multinomial sum over
`Combinatorics.trudiPartVectors 3` evaluate to `21`, while the negative-unit specialization with
`a_nat k = k + 1` evaluates to `24`. -/
theorem hessenbergToeplitz_trudi_fin_three_witness :
    let a : ℕ → ℤ := fun k ↦ (k : ℤ) ^ 2
    let aNat : ℕ → ℕ := fun k ↦ k + 1
    (hessenbergToeplitz (2 : ℤ) a 3).det = 21 ∧
      (∑ v ∈ Combinatorics.trudiPartVectors 3,
        (-2 : ℤ) ^ (3 - ∑ i : Fin 3, v i) * (Nat.multinomial Finset.univ v : ℤ) *
          ∏ i : Fin 3, a (i.1 + 1) ^ v i) = 21 ∧
      ((∑ v ∈ Combinatorics.trudiPartVectors 3,
        Nat.multinomial Finset.univ v * ∏ i : Fin 3, aNat (i.1 + 1) ^ v i : ℕ) : ℤ) = 24 := by
  intro a aNat
  have hdet : (hessenbergToeplitz (2 : ℤ) a 3).det = 21 := by
    rw [det_hessenbergToeplitz_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, det_hessenbergToeplitz_two,
      det_hessenbergToeplitz_one, det_hessenbergToeplitz_zero]
    norm_num [a]
  have htrudi :
      (∑ v ∈ Combinatorics.trudiPartVectors 3,
        (-2 : ℤ) ^ (3 - ∑ i : Fin 3, v i) * (Nat.multinomial Finset.univ v : ℤ) *
          ∏ i : Fin 3, a (i.1 + 1) ^ v i) = 21 := by
    rw [← det_hessenbergToeplitz_eq_sum_multinomial (2 : ℤ) a (by decide)]
    exact hdet
  have hnat :
      ((∑ v ∈ Combinatorics.trudiPartVectors 3,
        Nat.multinomial Finset.univ v * ∏ i : Fin 3, aNat (i.1 + 1) ^ v i : ℕ) : ℤ) = 24 := by
    rw [← det_negUnitHessenbergToeplitz_nat_eq_sum_multinomial (R := ℤ) aNat (by decide),
      negUnitHessenbergToeplitz_def, det_hessenbergToeplitz_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      det_hessenbergToeplitz_two, det_hessenbergToeplitz_one, det_hessenbergToeplitz_zero]
    norm_num [aNat]
  exact ⟨hdet, htrudi, hnat⟩

/-- Active integer witness for Komatsu–Ramírez inversion `det_unitHessenbergToeplitz_inversion`
at `n = 3` (`a k = 2 * k`, `b 1 = 2`, `b 2 = 0`, `b 3 = -2`, recovering
`(unitHessenbergToeplitz b 3).det = 6 = a 3`), together with sharpness of `1 ≤ n` at `n = 0`
(`(unitHessenbergToeplitz b 0).det = 1 ≠ 0 = a 0`). -/
theorem unitHessenbergToeplitz_inversion_int_witness :
    let a : ℕ → ℤ := fun k ↦ 2 * (k : ℤ)
    let b : ℕ → ℤ := fun n ↦ (unitHessenbergToeplitz a n).det
    (b 1 = 2 ∧ b 2 = 0 ∧ b 3 = -2) ∧
      (unitHessenbergToeplitz b 3).det = a 3 ∧
      (unitHessenbergToeplitz b 0).det ≠ a 0 := by
  intro a b
  have hb1 : b 1 = 2 := by
    rw [show b 1 = (unitHessenbergToeplitz a 1).det from rfl, det_unitHessenbergToeplitz_one]
    norm_num [a]
  have hb2 : b 2 = 0 := by
    rw [show b 2 = (unitHessenbergToeplitz a 2).det from rfl, det_unitHessenbergToeplitz_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      det_unitHessenbergToeplitz_one, det_unitHessenbergToeplitz_zero]
    norm_num [a]
  have hb3 : b 3 = -2 := by
    rw [show b 3 = (unitHessenbergToeplitz a 3).det from rfl, det_unitHessenbergToeplitz_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    change (-1 : ℤ) ^ (2 - 0) * a (2 - 0 + 1) * b 0 +
        (-1 : ℤ) ^ (2 - 1) * a (2 - 1 + 1) * b 1 +
        (-1 : ℤ) ^ (2 - 2) * a (2 - 2 + 1) * b 2 + 0 = -2
    have hb0 : b 0 = 1 := det_unitHessenbergToeplitz_zero a
    rw [hb0, hb1, hb2]
    norm_num [a]
  have hinv : (unitHessenbergToeplitz b 3).det = a 3 :=
    det_unitHessenbergToeplitz_inversion (fun _ ↦ rfl) (by decide)
  have hzero : (unitHessenbergToeplitz b 0).det ≠ a 0 := by
    rw [det_unitHessenbergToeplitz_zero]
    norm_num [a]
  exact ⟨⟨hb1, hb2, hb3⟩, hinv, hzero⟩

/-- Sharpness of `1 ≤ n` in Trudi's length-stratified formula at `n = 0` over `ℤ`:
`(hessenbergToeplitz 2 a 0).det = 1`, whereas the `Finset.Icc 1 0` length-stratified sum
evaluates to `0`. -/
theorem det_hessenbergToeplitz_trudi_zero_ne :
    let a : ℕ → ℤ := fun k ↦ (k : ℤ) + 1
    (hessenbergToeplitz (2 : ℤ) a 0).det ≠
      ∑ ℓ ∈ Finset.Icc 1 0, (-2 : ℤ) ^ (0 - ℓ) *
        ∑ L ∈ Combinatorics.posCompositionsOfLength ℓ 0, (L.map a).prod := by
  intro a
  rw [det_hessenbergToeplitz_zero]
  simp

end Witnesses

end Matrix
