module

public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.NumberWall.Diagonal
public import Mathlib.RingTheory.PowerSeries.Catalan

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Catalan Hankel Determinants via Riordan Factorizations

Develops Catalan Hankel determinants over any commutative ring `R` via Aigner's `L * Lᵀ`
factorizations using proper Riordan ballot triangles, the Fundamental Theorem of Riordan Arrays
(FTRA), and a bordered diagonal determinant identity, bridged to `PaperLib.NumberWall.hankelDet`.
-/

public section

namespace Combinatorics

open scoped Matrix PowerSeries

/-! ### 1. Catalan Generating Series and Ballot Riordan Arrays -/

/-- The ordinary generating series `C_R(X) = ∑ n, (catalan n : R) * X ^ n` in `R⟦X⟧`. -/
noncomputable def catalanSeriesRing (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.catalanSeries.map (Nat.castRingHom R)

/-- Unfolding formula for `Combinatorics.catalanSeriesRing`. -/
theorem catalanSeriesRing_def (R : Type*) [CommRing R] :
    catalanSeriesRing R = PowerSeries.catalanSeries.map (Nat.castRingHom R) := by rfl

/-- The `n`-th coefficient of `Combinatorics.catalanSeriesRing R` is `(catalan n : R)`. -/
@[simp, grind =] theorem coeff_catalanSeriesRing (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (catalanSeriesRing R) = (catalan n : R) := by
  rw [catalanSeriesRing_def, PowerSeries.coeff_map, PowerSeries.catalanSeries_coeff,
    Nat.coe_castRingHom]

/-- The constant coefficient of `Combinatorics.catalanSeriesRing R` is `1`. -/
@[simp, grind =] theorem constantCoeff_catalanSeriesRing (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (catalanSeriesRing R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_catalanSeriesRing, catalan_zero,
    Nat.cast_one]

/-- Fundamental quadratic equation `C_R(X) = 1 + X * C_R(X) ^ 2` in `R⟦X⟧`. -/
theorem catalanSeriesRing_eq (R : Type*) [CommRing R] :
    catalanSeriesRing R = 1 + PowerSeries.X * catalanSeriesRing R ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom R))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  rw [map_add, map_mul, map_pow, PowerSeries.map_X, map_one, ← catalanSeriesRing_def] at h
  calc catalanSeriesRing R = catalanSeriesRing R ^ 2 * PowerSeries.X + 1 := h.symm
    _ = 1 + PowerSeries.X * catalanSeriesRing R ^ 2 := by ring

/-- The `n`-th coefficient of `catalanSeriesRing R ^ 2` is `(catalan (n + 1) : R)`. -/
@[simp] theorem coeff_catalanSeriesRing_sq (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (catalanSeriesRing R ^ 2) = (catalan (n + 1) : R) := by
  simpa [Nat.succ_ne_zero] using
    (congrArg (PowerSeries.coeff (n + 1)) (catalanSeriesRing_eq R)).symm

private lemma coeff_one_X_mul_catalanSeriesRing_sq (R : Type*) [CommRing R] :
    PowerSeries.coeff 1 (PowerSeries.X * catalanSeriesRing R ^ 2) = 1 := by
  rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_pow, constantCoeff_catalanSeriesRing, one_pow]

private noncomputable def mkCatalanRiordan {R : Type*} [CommRing R] (g : R⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 1) : RiordanArray R where
  g := g
  f := PowerSeries.X * catalanSeriesRing R ^ 2
  isUnit_constantCoeff_g := by rw [hg]; exact isUnit_one
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by rw [coeff_one_X_mul_catalanSeriesRing_sq]; exact isUnit_one

private lemma entry_diag_mkCatalanRiordan {R : Type*} [CommRing R] (g : R⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 1) (p : ℕ) :
    (mkCatalanRiordan g hg).entry p p = 1 := by
  rw [RiordanArray.entry_diag]
  exact show PowerSeries.constantCoeff g * (PowerSeries.coeff 1
    (PowerSeries.X * catalanSeriesRing R ^ 2)) ^ p = 1 by
    rw [hg, coeff_one_X_mul_catalanSeriesRing_sq, one_pow, mul_one]

private lemma coeff_catalanPow_succ {R : Type*} [CommRing R] (g : R⟦X⟧) (p k : ℕ) :
    let f : R⟦X⟧ := PowerSeries.X * catalanSeriesRing R ^ 2
    PowerSeries.coeff (p + 1) (g * f ^ (k + 1)) = PowerSeries.coeff p (g * f ^ k) +
      2 * PowerSeries.coeff p (g * f ^ (k + 1)) + PowerSeries.coeff p (g * f ^ (k + 2)) := by
  intro f
  have hmul : g * f ^ (k + 1) =
      PowerSeries.X * (g * f ^ k + 2 • (g * f ^ (k + 1)) + g * f ^ (k + 2)) := by
    calc g * f ^ (k + 1) = PowerSeries.X * (g * catalanSeriesRing R ^ 2 * f ^ k) := by
          dsimp [f]; ring
      _ = PowerSeries.X * (g * (1 + f) ^ 2 * f ^ k) := by rw [← catalanSeriesRing_eq R]
      _ = _ := by rw [two_nsmul]; ring
  simpa [two_nsmul, ← two_mul] using congrArg (PowerSeries.coeff (p + 1)) hmul

/-- The Aigner Catalan ballot Riordan array `(C_R(X), X * C_R(X) ^ 2)` over `R`. -/
noncomputable def catalanBallotArray (R : Type*) [CommRing R] : RiordanArray R :=
  mkCatalanRiordan (catalanSeriesRing R) (constantCoeff_catalanSeriesRing R)

/-- First generating series of `Combinatorics.catalanBallotArray R`. -/
@[simp] theorem catalanBallotArray_g (R : Type*) [CommRing R] :
    (catalanBallotArray R).g = catalanSeriesRing R := by rfl

/-- Second generating series of `Combinatorics.catalanBallotArray R`. -/
@[simp] theorem catalanBallotArray_f (R : Type*) [CommRing R] :
    (catalanBallotArray R).f = PowerSeries.X * catalanSeriesRing R ^ 2 := by rfl

/-- Column `0` of `Combinatorics.catalanBallotArray R` consists of the Catalan numbers. -/
@[simp] theorem catalanBallotArray_entry_zero (R : Type*) [CommRing R] (p : ℕ) :
    (catalanBallotArray R).entry p 0 = (catalan p : R) := by
  rw [RiordanArray.entry_def, catalanBallotArray_g, pow_zero, mul_one, coeff_catalanSeriesRing]

/-- Diagonal entries of `Combinatorics.catalanBallotArray R` equal `1`. -/
theorem catalanBallotArray_entry_diag (R : Type*) [CommRing R] (p : ℕ) :
    (catalanBallotArray R).entry p p = 1 := entry_diag_mkCatalanRiordan _ _ p

/-- Column-`0` Stieltjes recurrence: `c₀ (p + 1) 0 = c₀ p 0 + c₀ p 1`. -/
theorem catalanBallotArray_entry_succ_zero (R : Type*) [CommRing R] (p : ℕ) :
    (catalanBallotArray R).entry (p + 1) 0 =
      (catalanBallotArray R).entry p 0 + (catalanBallotArray R).entry p 1 := by
  have hser : catalanSeriesRing R = 1 + PowerSeries.X * (catalanSeriesRing R +
      catalanSeriesRing R * (PowerSeries.X * catalanSeriesRing R ^ 2)) := by
    conv_lhs =>
      rw [catalanSeriesRing_eq R]; arg 2; arg 2; rw [sq]; arg 2; rw [catalanSeriesRing_eq R]
    ring
  simpa [RiordanArray.entry_def, Nat.succ_ne_zero] using congrArg (PowerSeries.coeff (p + 1)) hser

/-- Interior Stieltjes recurrence for `catalanBallotArray R`. -/
theorem catalanBallotArray_entry_succ_succ (R : Type*) [CommRing R] (p k : ℕ) :
    (catalanBallotArray R).entry (p + 1) (k + 1) = (catalanBallotArray R).entry p k +
      2 * (catalanBallotArray R).entry p (k + 1) + (catalanBallotArray R).entry p (k + 2) := by
  simpa [RiordanArray.entry_def] using coeff_catalanPow_succ (catalanSeriesRing R) p k

/-- The shifted-Catalan ballot Riordan array `(C_R(X) ^ 2, X * C_R(X) ^ 2)` over `R`. -/
noncomputable def catalanSuccBallotArray (R : Type*) [CommRing R] : RiordanArray R :=
  mkCatalanRiordan (catalanSeriesRing R ^ 2) (by simp)

/-- First generating series of `Combinatorics.catalanSuccBallotArray R`. -/
@[simp] theorem catalanSuccBallotArray_g (R : Type*) [CommRing R] :
    (catalanSuccBallotArray R).g = catalanSeriesRing R ^ 2 := by rfl

/-- Second generating series of `Combinatorics.catalanSuccBallotArray R`. -/
@[simp] theorem catalanSuccBallotArray_f (R : Type*) [CommRing R] :
    (catalanSuccBallotArray R).f = PowerSeries.X * catalanSeriesRing R ^ 2 := by rfl

/-- Column `0` of `Combinatorics.catalanSuccBallotArray R` is `(catalan (p + 1) : R)`. -/
@[simp] theorem catalanSuccBallotArray_entry_zero (R : Type*) [CommRing R] (p : ℕ) :
    (catalanSuccBallotArray R).entry p 0 = (catalan (p + 1) : R) := by
  simp [RiordanArray.entry_def]

/-- Diagonal entries of `Combinatorics.catalanSuccBallotArray R` equal `1`. -/
theorem catalanSuccBallotArray_entry_diag (R : Type*) [CommRing R] (p : ℕ) :
    (catalanSuccBallotArray R).entry p p = 1 := entry_diag_mkCatalanRiordan _ _ p

/-- Column-`0` Stieltjes recurrence: `c₁ (p + 1) 0 = 2 * c₁ p 0 + c₁ p 1`. -/
theorem catalanSuccBallotArray_entry_succ_zero (R : Type*) [CommRing R] (p : ℕ) :
    (catalanSuccBallotArray R).entry (p + 1) 0 =
      2 * (catalanSuccBallotArray R).entry p 0 + (catalanSuccBallotArray R).entry p 1 := by
  have hser : catalanSeriesRing R ^ 2 = 1 + PowerSeries.X * (2 • catalanSeriesRing R ^ 2 +
      catalanSeriesRing R ^ 2 * (PowerSeries.X * catalanSeriesRing R ^ 2)) := by
    nth_rw 1 [catalanSeriesRing_eq R]; rw [two_nsmul]; ring
  simpa [RiordanArray.entry_def, Nat.succ_ne_zero, two_nsmul, ← two_mul] using
    congrArg (PowerSeries.coeff (p + 1)) hser

/-- Interior Stieltjes recurrence for `catalanSuccBallotArray R`. -/
theorem catalanSuccBallotArray_entry_succ_succ (R : Type*) [CommRing R] (p k : ℕ) :
    (catalanSuccBallotArray R).entry (p + 1) (k + 1) = (catalanSuccBallotArray R).entry p k +
      2 * (catalanSuccBallotArray R).entry p (k + 1) +
        (catalanSuccBallotArray R).entry p (k + 2) := by
  simpa [RiordanArray.entry_def] using coeff_catalanPow_succ (catalanSeriesRing R ^ 2) p k

/-- The `(1, 1)`-shifted Catalan ballot array `(C_R(X) ^ 3, X * C_R(X) ^ 2)` over `R`. -/
noncomputable def catalanShiftBallotArray (R : Type*) [CommRing R] : RiordanArray R :=
  mkCatalanRiordan (catalanSeriesRing R ^ 3) (by simp)

/-- First generating series of `Combinatorics.catalanShiftBallotArray R`. -/
@[simp] theorem catalanShiftBallotArray_g (R : Type*) [CommRing R] :
    (catalanShiftBallotArray R).g = catalanSeriesRing R ^ 3 := by rfl

/-- Second generating series of `Combinatorics.catalanShiftBallotArray R`. -/
@[simp] theorem catalanShiftBallotArray_f (R : Type*) [CommRing R] :
    (catalanShiftBallotArray R).f = PowerSeries.X * catalanSeriesRing R ^ 2 := by rfl

/-- Exact `(p, k)` entry shift: `(catalanShiftBallotArray R).entry p k = c₀ (p + 1) (k + 1)`. -/
theorem catalanShiftBallotArray_entry (R : Type*) [CommRing R] (p k : ℕ) :
    (catalanShiftBallotArray R).entry p k = (catalanBallotArray R).entry (p + 1) (k + 1) := by
  rw [RiordanArray.entry_def, RiordanArray.entry_def, catalanShiftBallotArray_g,
    catalanShiftBallotArray_f, catalanBallotArray_g, catalanBallotArray_f,
    show catalanSeriesRing R * (PowerSeries.X * catalanSeriesRing R ^ 2) ^ (k + 1) =
      PowerSeries.X * (catalanSeriesRing R ^ 3 * (PowerSeries.X * catalanSeriesRing R ^ 2) ^ k)
      by ring, PowerSeries.coeff_succ_X_mul]

/-- Diagonal entries of `Combinatorics.catalanShiftBallotArray R` equal `1`. -/
theorem catalanShiftBallotArray_entry_diag (R : Type*) [CommRing R] (p : ℕ) :
    (catalanShiftBallotArray R).entry p p = 1 := entry_diag_mkCatalanRiordan _ _ p

/-! ### 2. Catalan Hankel Matrices and `L * Lᵀ` Factorizations -/

/-- The `n × n` unshifted Catalan Hankel matrix `(catalan (i + j) : R)_{0 ≤ i, j < n}`. -/
def catalanHankelMatrix (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (catalan (i.1 + j.1) : R)

/-- Unfolding formula for `Combinatorics.catalanHankelMatrix`. -/
theorem catalanHankelMatrix_def (R : Type*) [CommRing R] (n : ℕ) :
    catalanHankelMatrix R n = Matrix.of fun i j ↦ (catalan (i.1 + j.1) : R) := by rfl

/-- Entry evaluation for `Combinatorics.catalanHankelMatrix`. -/
@[simp, grind =] theorem catalanHankelMatrix_apply (R : Type*) [CommRing R] (n : ℕ)
    (i j : Fin n) : catalanHankelMatrix R n i j = (catalan (i.1 + j.1) : R) := by rfl

/-- The `n × n` once-shifted Catalan Hankel matrix `(catalan (i + j + 1) : R)`. -/
def catalanSuccHankelMatrix (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (catalan (i.1 + j.1 + 1) : R)

/-- Unfolding formula for `Combinatorics.catalanSuccHankelMatrix`. -/
theorem catalanSuccHankelMatrix_def (R : Type*) [CommRing R] (n : ℕ) :
    catalanSuccHankelMatrix R n = Matrix.of fun i j ↦ (catalan (i.1 + j.1 + 1) : R) := by rfl

/-- Entry evaluation for `Combinatorics.catalanSuccHankelMatrix`. -/
@[simp, grind =] theorem catalanSuccHankelMatrix_apply (R : Type*) [CommRing R] (n : ℕ)
    (i j : Fin n) : catalanSuccHankelMatrix R n i j = (catalan (i.1 + j.1 + 1) : R) := by rfl

/-- The `n × n` doubly shifted Catalan Hankel matrix `(catalan (i + j + 2) : R)`. -/
def catalanAddTwoHankelMatrix (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (catalan (i.1 + j.1 + 2) : R)

/-- Unfolding formula for `Combinatorics.catalanAddTwoHankelMatrix`. -/
theorem catalanAddTwoHankelMatrix_def (R : Type*) [CommRing R] (n : ℕ) :
    catalanAddTwoHankelMatrix R n = Matrix.of fun i j ↦ (catalan (i.1 + j.1 + 2) : R) := by rfl

/-- Entry evaluation for `Combinatorics.catalanAddTwoHankelMatrix`. -/
@[simp, grind =] theorem catalanAddTwoHankelMatrix_apply (R : Type*) [CommRing R] (n : ℕ)
    (i j : Fin n) : catalanAddTwoHankelMatrix R n i j = (catalan (i.1 + j.1 + 2) : R) := by rfl

/-- The `(s + 1) × (s + 1)` bordered shifted-Catalan matrix `B_s(a, d)`. -/
def catalanShiftBorderMatrix (R : Type*) [CommRing R] (s : ℕ) (a d : R) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) R :=
  Matrix.of fun p q ↦ if p = 0 ∧ q = 0 then a else d * (catalan (p.1 + q.1 - 1) : R)

/-- Unfolding formula for `Combinatorics.catalanShiftBorderMatrix`. -/
theorem catalanShiftBorderMatrix_def (R : Type*) [CommRing R] (s : ℕ) (a d : R) :
    catalanShiftBorderMatrix R s a d = Matrix.of fun p q ↦
      if p = 0 ∧ q = 0 then a else d * (catalan (p.1 + q.1 - 1) : R) := by rfl

/-- Entry evaluation for `Combinatorics.catalanShiftBorderMatrix` at `(0, 0)`. -/
@[simp] theorem catalanShiftBorderMatrix_apply_zero_zero (R : Type*) [CommRing R] (s : ℕ)
    (a d : R) : catalanShiftBorderMatrix R s a d 0 0 = a := by simp [catalanShiftBorderMatrix_def]

/-- Entry evaluation for `Combinatorics.catalanShiftBorderMatrix` at `(0, j.succ)`. -/
@[simp] theorem catalanShiftBorderMatrix_apply_zero_succ (R : Type*) [CommRing R] {s : ℕ}
    (a d : R) (j : Fin s) :
    catalanShiftBorderMatrix R s a d 0 j.succ = d * (catalan j.1 : R) := by
  simp [catalanShiftBorderMatrix_def, Fin.succ_ne_zero]

/-- Entry evaluation for `Combinatorics.catalanShiftBorderMatrix` at `(i.succ, 0)`. -/
@[simp] theorem catalanShiftBorderMatrix_apply_succ_zero (R : Type*) [CommRing R] {s : ℕ}
    (a d : R) (i : Fin s) :
    catalanShiftBorderMatrix R s a d i.succ 0 = d * (catalan i.1 : R) := by
  simp [catalanShiftBorderMatrix_def, Fin.succ_ne_zero]

/-- Entry evaluation for `Combinatorics.catalanShiftBorderMatrix` at `(i.succ, j.succ)`. -/
@[simp] theorem catalanShiftBorderMatrix_apply_succ_succ (R : Type*) [CommRing R] {s : ℕ}
    (a d : R) (i j : Fin s) :
    catalanShiftBorderMatrix R s a d i.succ j.succ = d * (catalan (i.1 + j.1 + 1) : R) := by
  rw [catalanShiftBorderMatrix_def, Matrix.of_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (Fin.succ_ne_zero i)),
    show (i.succ : ℕ) + (j.succ : ℕ) - 1 = i.1 + j.1 + 1 by simp; omega]

/-- The `n × n` leading principal truncation of a Riordan array `D : RiordanArray R`. -/
noncomputable def riordanTrunc {R : Type*} [CommRing R] (D : RiordanArray R) (n : ℕ) :
    Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ D.entry i.1 j.1

/-- Unfolding formula for `Combinatorics.riordanTrunc`. -/
theorem riordanTrunc_def {R : Type*} [CommRing R] (D : RiordanArray R) (n : ℕ) :
    riordanTrunc D n = Matrix.of fun i j ↦ D.entry i.1 j.1 := by rfl

/-- Entry evaluation for `Combinatorics.riordanTrunc`. -/
@[simp, grind =] theorem riordanTrunc_apply {R : Type*} [CommRing R] (D : RiordanArray R)
    (n : ℕ) (i j : Fin n) : riordanTrunc D n i j = D.entry i.1 j.1 := by rfl

private lemma isLowerTriangular_riordanTrunc {R : Type*} [CommRing R] (D : RiordanArray R)
    (n : ℕ) : (riordanTrunc D n).IsLowerTriangular := fun _ _ hij ↦ by
  rw [riordanTrunc_apply]; exact D.entry_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hij)

/-- Determinant of `Combinatorics.riordanTrunc D n` when `D` has unit diagonal entries. -/
theorem det_riordanTrunc_eq_one {R : Type*} [CommRing R] (D : RiordanArray R)
    (hdiag : ∀ p : ℕ, D.entry p p = 1) (n : ℕ) : (riordanTrunc D n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_riordanTrunc D n)]
  simp only [riordanTrunc_apply, hdiag, Finset.prod_const_one]

private lemma riordanTrunc_mul_transpose_apply {R : Type*} [CommRing R] (D : RiordanArray R)
    (n : ℕ) (i j : Fin n) : (riordanTrunc D n * (riordanTrunc D n)ᵀ) i j =
      ∑ k ∈ Finset.range n, D.entry i.1 k * D.entry j.1 k := by
  rw [Matrix.mul_apply, Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]

private lemma stieltjes_sum_shift {R : Type*} [CommRing R] {a : ℕ → ℕ → R} (c : R)
    (hlt : ∀ p k, p < k → a p k = 0)
    (hrec : ∀ p k, a (p + 1) (k + 1) = a p k + 2 * a p (k + 1) + a p (k + 2))
    (hzero : ∀ p, a (p + 1) 0 = c * a p 0 + a p 1) (p q : ℕ) :
    ∑ k ∈ Finset.range (p + 2), a (p + 1) k * a q k =
      ∑ k ∈ Finset.range (p + 1), a p k * a (q + 1) k := by
  have hpad (f : ℕ → R) (hf : f p = 0) :
      ∑ k ∈ Finset.range p, f k = ∑ k ∈ Finset.range (p + 1), f k := by
    rw [Finset.sum_range_succ, hf, add_zero]
  have h1 : ∑ k ∈ Finset.range (p + 1), a p k * a q (k + 1) =
      a p 0 * a q 1 + ∑ k ∈ Finset.range (p + 1), a p (k + 1) * a q (k + 2) := by
    rw [Finset.sum_range_succ', hpad _ (by rw [hlt p (p + 1) (by omega), zero_mul]), add_comm]
  have h2 : ∑ k ∈ Finset.range (p + 1), a p (k + 1) * a q k =
      a p 1 * a q 0 + ∑ k ∈ Finset.range (p + 1), a p (k + 2) * a q (k + 1) := by
    rw [Finset.sum_range_succ', hpad _ (by rw [hlt p (p + 2) (by omega), zero_mul]), add_comm]
  rw [Finset.sum_range_succ']; simp only [hrec, add_mul, Finset.sum_add_distrib]
  symm; rw [Finset.sum_range_succ', hpad _ (by rw [hlt p (p + 1) (by omega), zero_mul])]
  simp only [hrec, mul_add, Finset.sum_add_distrib]
  rw [h1, h2, show ∑ k ∈ Finset.range (p + 1), (2 * a p (k + 1)) * a q (k + 1) =
      ∑ k ∈ Finset.range (p + 1), a p (k + 1) * (2 * a q (k + 1)) from
    Finset.sum_congr rfl fun _ _ ↦ by ring, hzero p, hzero q]; ring

private lemma stieltjes_sum_eq_diag {R : Type*} [CommRing R] {a : ℕ → ℕ → R} (c : R)
    (hlt : ∀ p k, p < k → a p k = 0)
    (hrec : ∀ p k, a (p + 1) (k + 1) = a p k + 2 * a p (k + 1) + a p (k + 2))
    (hzero : ∀ p, a (p + 1) 0 = c * a p 0 + a p 1) {n p : ℕ} (hp : p ≤ n) (q : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a p k * a q k = a 0 0 * a (p + q) 0 := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) fun k _ hk ↦ by
    rw [hlt p k (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hk))), zero_mul]]
  clear hp n; induction p generalizing q with
  | zero => simp
  | succ p ih =>
      rw [stieltjes_sum_shift c hlt hrec hzero p q, ih (q + 1), Nat.add_right_comm, add_assoc]

/-- Row inner product of `Combinatorics.catalanBallotArray R` (`p ≤ n`). -/
theorem sum_catalanBallotArray_entry_mul (R : Type*) [CommRing R] {n p q : ℕ} (hp : p ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      (catalanBallotArray R).entry p k * (catalanBallotArray R).entry q k =
      (catalan (p + q) : R) := by
  rw [stieltjes_sum_eq_diag 1 (fun _ _ hk ↦ (catalanBallotArray R).entry_eq_zero_of_lt hk)
    (catalanBallotArray_entry_succ_succ R)
    (fun r ↦ by rw [catalanBallotArray_entry_succ_zero, one_mul]) hp]; simp

/-- Row inner product of `Combinatorics.catalanSuccBallotArray R` (`p ≤ n`). -/
theorem sum_catalanSuccBallotArray_entry_mul (R : Type*) [CommRing R] {n p q : ℕ} (hp : p ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (catalanSuccBallotArray R).entry p k *
      (catalanSuccBallotArray R).entry q k = (catalan (p + q + 1) : R) := by
  rw [stieltjes_sum_eq_diag 2 (fun _ _ hk ↦ (catalanSuccBallotArray R).entry_eq_zero_of_lt hk)
    (catalanSuccBallotArray_entry_succ_succ R) (catalanSuccBallotArray_entry_succ_zero R) hp]
  simp

private lemma eq_riordanTrunc_mul_transpose {R : Type*} [CommRing R] {D : RiordanArray R}
    (H : ∀ n, Matrix (Fin n) (Fin n) R) (h : ∀ m (i j : Fin (m + 1)), H (m + 1) i j =
      ∑ k ∈ Finset.range (m + 1), D.entry i.1 k * D.entry j.1 k) (n : ℕ) :
    H n = riordanTrunc D n * (riordanTrunc D n)ᵀ := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m => ext i j; rw [riordanTrunc_mul_transpose_apply]; exact h m i j

/-- `L₀ * L₀ᵀ` factorization of the `n × n` Catalan Hankel matrix. -/
theorem catalanHankelMatrix_eq_mul_transpose (R : Type*) [CommRing R] (n : ℕ) :
    catalanHankelMatrix R n =
      riordanTrunc (catalanBallotArray R) n * (riordanTrunc (catalanBallotArray R) n)ᵀ :=
  eq_riordanTrunc_mul_transpose (catalanHankelMatrix R) (fun _ i _ ↦
    (sum_catalanBallotArray_entry_mul R (Nat.lt_succ_iff.mp i.isLt)).symm) n

/-- `L₁ * L₁ᵀ` factorization of the `n × n` once-shifted Catalan Hankel matrix. -/
theorem catalanSuccHankelMatrix_eq_mul_transpose (R : Type*) [CommRing R] (n : ℕ) :
    catalanSuccHankelMatrix R n = riordanTrunc (catalanSuccBallotArray R) n *
      (riordanTrunc (catalanSuccBallotArray R) n)ᵀ :=
  eq_riordanTrunc_mul_transpose (catalanSuccHankelMatrix R) (fun _ i _ ↦
    (sum_catalanSuccBallotArray_entry_mul R (Nat.lt_succ_iff.mp i.isLt)).symm) n

/-- Every `n × n` unshifted Catalan Hankel matrix has determinant `1`. -/
theorem det_catalanHankelMatrix (R : Type*) [CommRing R] (n : ℕ) :
    (catalanHankelMatrix R n).det = 1 := by
  rw [catalanHankelMatrix_eq_mul_transpose, Matrix.det_mul, Matrix.det_transpose,
    det_riordanTrunc_eq_one _ (catalanBallotArray_entry_diag R), one_mul]

/-- Every `n × n` once-shifted Catalan Hankel matrix has determinant `1`. -/
theorem det_catalanSuccHankelMatrix (R : Type*) [CommRing R] (n : ℕ) :
    (catalanSuccHankelMatrix R n).det = 1 := by
  rw [catalanSuccHankelMatrix_eq_mul_transpose, Matrix.det_mul, Matrix.det_transpose,
    det_riordanTrunc_eq_one _ (catalanSuccBallotArray_entry_diag R), one_mul]

/-! ### 3. Alternating Sums via the Fundamental Theorem of Riordan Arrays -/

private lemma catalanSeriesRing_mul_subst_neg_one_pow (R : Type*) [CommRing R] :
    catalanSeriesRing R *
      (PowerSeries.mk fun k ↦ (-1 : R) ^ k).subst (PowerSeries.X * catalanSeriesRing R ^ 2) =
      1 := by
  let f : R⟦X⟧ := PowerSeries.X * catalanSeriesRing R ^ 2
  have hf : PowerSeries.HasSubst f := .of_constantCoeff_zero' (by simp [f])
  have hmul := congrArg (PowerSeries.subst f) (PowerSeries.mk_neg_one_pow_mul_one_add_eq_one R)
  rwa [PowerSeries.subst_mul hf, PowerSeries.subst_one, PowerSeries.subst_add hf,
    PowerSeries.subst_one, PowerSeries.subst_X hf, ← catalanSeriesRing_eq R, mul_comm] at hmul

private lemma sum_catalanPow_entry_mul_neg_one_pow {R : Type*} [CommRing R] (D : RiordanArray R)
    (m : ℕ) (hg : D.g = catalanSeriesRing R ^ (m + 1))
    (hf : D.f = PowerSeries.X * catalanSeriesRing R ^ 2) (p : ℕ) :
    ∑ k ∈ Finset.range (p + 1), D.entry p k * (-1 : R) ^ k =
      PowerSeries.coeff p (catalanSeriesRing R ^ m) := by
  have hftra := D.ltMulVec_toMatrix_apply (PowerSeries.mk fun k ↦ (-1 : R) ^ k) p
  simp only [PowerSeries.coeff_mk, hg, hf] at hftra
  rw [hftra, pow_succ, mul_assoc, catalanSeriesRing_mul_subst_neg_one_pow, mul_one]

/-- Alternating row sum of `Combinatorics.catalanSuccBallotArray R` via FTRA. -/
theorem sum_catalanSuccBallotArray_entry_mul_neg_one_pow (R : Type*) [CommRing R] (p : ℕ) :
    ∑ k ∈ Finset.range (p + 1), (catalanSuccBallotArray R).entry p k * (-1 : R) ^ k =
      (catalan p : R) := by
  rw [sum_catalanPow_entry_mul_neg_one_pow _ 1 (catalanSuccBallotArray_g R)
    (catalanSuccBallotArray_f R) p, pow_one, coeff_catalanSeriesRing]

/-- Alternating row sum of `Combinatorics.catalanShiftBallotArray R` via FTRA. -/
theorem sum_catalanShiftBallotArray_entry_mul_neg_one_pow (R : Type*) [CommRing R] (p : ℕ) :
    ∑ k ∈ Finset.range (p + 1), (catalanShiftBallotArray R).entry p k * (-1 : R) ^ k =
      (catalan (p + 1) : R) := by
  rw [sum_catalanPow_entry_mul_neg_one_pow _ 2 (catalanShiftBallotArray_g R)
    (catalanShiftBallotArray_f R) p, coeff_catalanSeriesRing_sq]

/-! ### 4. Bordered Matrix Determinant Lemma and Shifted Catalan Hankel Identities -/

/-- The `(m + 1) × (m + 1)` bordered diagonal matrix with `(0, 0)` entry `a`, first row
`d * u j`, first column `w i`, and bottom-right `m × m` block `d • I_m`. -/
def borderedDiagMatrix {R : Type*} [CommRing R] {m : ℕ} (a d : R) (u w : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of <| Fin.cases (Fin.cases a (fun j ↦ d * u j))
    (fun i ↦ Fin.cases (w i) (fun j ↦ if i = j then d else 0))

/-- Unfolding formula for `Combinatorics.borderedDiagMatrix`. -/
theorem borderedDiagMatrix_def {R : Type*} [CommRing R] {m : ℕ} (a d : R) (u w : Fin m → R) :
    borderedDiagMatrix a d u w = Matrix.of (Fin.cases (Fin.cases a (fun j ↦ d * u j))
      (fun i ↦ Fin.cases (w i) (fun j ↦ if i = j then d else 0))) := by rfl

/-- Top-left entry of `Combinatorics.borderedDiagMatrix`. -/
@[simp] theorem borderedDiagMatrix_apply_zero_zero {R : Type*} [CommRing R] {m : ℕ} (a d : R)
    (u w : Fin m → R) : borderedDiagMatrix a d u w 0 0 = a := by simp [borderedDiagMatrix_def]

/-- First-row off-diagonal entry of `Combinatorics.borderedDiagMatrix`. -/
@[simp] theorem borderedDiagMatrix_apply_zero_succ {R : Type*} [CommRing R] {m : ℕ} (a d : R)
    (u w : Fin m → R) (j : Fin m) : borderedDiagMatrix a d u w 0 j.succ = d * u j := by
  simp [borderedDiagMatrix_def]

/-- First-column off-diagonal entry of `Combinatorics.borderedDiagMatrix`. -/
@[simp] theorem borderedDiagMatrix_apply_succ_zero {R : Type*} [CommRing R] {m : ℕ} (a d : R)
    (u w : Fin m → R) (i : Fin m) : borderedDiagMatrix a d u w i.succ 0 = w i := by
  simp [borderedDiagMatrix_def]

/-- Bottom-right block entry of `Combinatorics.borderedDiagMatrix`. -/
@[simp] theorem borderedDiagMatrix_apply_succ_succ {R : Type*} [CommRing R] {m : ℕ} (a d : R)
    (u w : Fin m → R) (i j : Fin m) :
    borderedDiagMatrix a d u w i.succ j.succ = if i = j then d else 0 := by
  simp [borderedDiagMatrix_def]

/-- Determinant of a bordered diagonal matrix over any commutative ring `R`:
`det (borderedDiagMatrix a d u w) = d ^ m * (a - ∑ j, u j * w j)`. -/
theorem det_borderedDiagMatrix {R : Type*} [CommRing R] {m : ℕ} (a d : R) (u w : Fin m → R) :
    (borderedDiagMatrix a d u w).det = d ^ m * (a - ∑ j : Fin m, u j * w j) := by
  let M := borderedDiagMatrix a d u w
  let s : Finset (Fin (m + 1)) := Finset.univ.image Fin.succ
  let c : Fin (m + 1) → R := Fin.cases 0 (fun j ↦ -u j)
  let M' := M.updateRow 0 (1 • M 0 + ∑ k ∈ s, c k • M k)
  have hrow (q : Fin (m + 1)) : M' 0 q = M 0 q - ∑ j : Fin m, u j * M j.succ q := by
    simp only [M', Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, one_smul, Finset.sum_apply]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
    simp [c, sub_eq_add_neg, Finset.sum_neg_distrib]
  have hsub : M'.submatrix Fin.succ Fin.succ = Matrix.diagonal (fun _ : Fin m ↦ d) := by
    ext i j; simp [M', M, Matrix.diagonal_apply]
  rw [← (by simpa [M'] using Matrix.det_updateRow_sum_aux M s (by simp [s]) c 1 : M'.det = M.det),
    Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero (fun j _ ↦ by rw [hrow j.succ]; simp [M, mul_comm d (u j)]),
    add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hsub, Matrix.det_diagonal,
    Finset.prod_const, Finset.card_fin, hrow 0]
  simp [M, mul_comm]

private def liftOne {R : Type*} [CommRing R] {n : ℕ} (L : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of <| Fin.cases (Fin.cases 1 (fun _ ↦ 0)) (fun i ↦ Fin.cases 0 (fun j ↦ L i j))

private lemma det_liftOne {R : Type*} [CommRing R] {n : ℕ} {L : Matrix (Fin n) (Fin n) R}
    (hL : L.IsLowerTriangular) (hdiag : ∀ i : Fin n, L i i = 1) : (liftOne L).det = 1 := by
  have hlt : (liftOne L).IsLowerTriangular := fun p q hpq ↦ by
    have hlt' : p < q := OrderDual.toDual_lt_toDual.mp hpq
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩
    exacts [False.elim (lt_irrefl _ hlt'), by simp [liftOne], False.elim (Nat.not_lt_zero _ hlt'),
      hL (OrderDual.toDual_lt_toDual.mpr (Fin.succ_lt_succ_iff.mp hlt'))]
  rw [Matrix.det_of_isLowerTriangular _ hlt, Fin.prod_univ_succ]; simp [liftOne, hdiag]

private lemma liftOne_mul_borderedDiag {R : Type*} [CommRing R] {m : ℕ}
    (L : Matrix (Fin m) (Fin m) R) (a d : R) (u w : Fin m → R) :
    liftOne L * borderedDiagMatrix a d u w = Matrix.of (Fin.cases
      (Fin.cases a (fun j ↦ d * u j))
      (fun i ↦ Fin.cases (∑ k, L i k * w k) (fun j ↦ L i j * d))) := by
  ext p q; rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, liftOne]

private lemma riordanTrunc_mul_alt_eq {R : Type*} [CommRing R] (D : RiordanArray R) {n : ℕ}
    {f : ℕ → R} (hsum : ∀ p : ℕ, ∑ k ∈ Finset.range (p + 1), D.entry p k * (-1 : R) ^ k = f p)
    (p : Fin n) : ∑ k : Fin n, riordanTrunc D n p k * (-1 : R) ^ k.1 = f p.1 := by
  rw [Finset.sum_fin_eq_sum_range, show ∑ k ∈ Finset.range n,
        (if h : k < n then riordanTrunc D n p ⟨k, h⟩ * (-1 : R) ^ k else 0) =
      ∑ k ∈ Finset.range n, D.entry p.1 k * (-1 : R) ^ k from
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk],
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt p.isLt)) fun k _ hk ↦ by
      rw [D.entry_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hk))),
        zero_mul], hsum p.1]

private lemma neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← mul_pow]; simp

/-- Determinant of the `(s + 1) × (s + 1)` bordered shifted-Catalan matrix `B_s(a, d)`:
`(catalanShiftBorderMatrix R s a d).det = d ^ s * (a - (s : R) * d)`. -/
theorem det_catalanShiftBorderMatrix (R : Type*) [CommRing R] (s : ℕ) (a d : R) :
    (catalanShiftBorderMatrix R s a d).det = d ^ s * (a - (s : R) * d) := by
  let L₁ := riordanTrunc (catalanSuccBallotArray R) s
  let u : Fin s → R := fun k ↦ (-1 : R) ^ k.1
  let w : Fin s → R := fun k ↦ d * (-1 : R) ^ k.1
  have hsum := riordanTrunc_mul_alt_eq (catalanSuccBallotArray R)
    (sum_catalanSuccBallotArray_entry_mul_neg_one_pow R) (n := s)
  have heq : catalanShiftBorderMatrix R s a d =
      liftOne L₁ * borderedDiagMatrix a d u w * (liftOne L₁)ᵀ := by
    rw [liftOne_mul_borderedDiag]; ext p q
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩ <;>
      simp only [catalanShiftBorderMatrix_apply_zero_zero,
        catalanShiftBorderMatrix_apply_zero_succ, catalanShiftBorderMatrix_apply_succ_zero,
        catalanShiftBorderMatrix_apply_succ_succ, Matrix.mul_apply, Fin.sum_univ_succ, liftOne,
        Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_one,
        mul_zero, zero_add, add_zero, Finset.sum_const_zero]
    · dsimp [L₁, u]; rw [← hsum j, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · dsimp [L₁, w]; rw [← hsum i, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [← catalanSuccHankelMatrix_apply R s i j, catalanSuccHankelMatrix_eq_mul_transpose,
        Matrix.mul_apply, Finset.mul_sum]
      dsimp [L₁]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_liftOne (isLowerTriangular_riordanTrunc _ s) (fun i ↦ by
      rw [riordanTrunc_apply, catalanSuccBallotArray_entry_diag]),
    one_mul, mul_one, det_borderedDiagMatrix,
    show ∑ j : Fin s, u j * w j = (s : R) * d by simp [u, w, mul_left_comm, neg_one_pow_sq]]

private lemma det_one_add_vecMulVec {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) :
    (1 + Matrix.of fun i j ↦ x i * y j).det = 1 + ∑ j : Fin n, x j * y j := by
  let E := borderedDiagMatrix (1 : R) (1 : R) 0 (-x)
  let M := borderedDiagMatrix (1 : R) (1 : R) (-y) x
  have hdet_EM : (E * M).det = (1 + Matrix.of fun i j ↦ x i * y j).det := by
    rw [← Matrix.det_transpose, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun j _ ↦ by simp [Matrix.mul_apply, Fin.sum_univ_succ, E, M]),
      add_zero, Fin.val_zero, pow_zero, one_mul, Matrix.transpose_apply,
      show (E * M) 0 0 = 1 by simp [Matrix.mul_apply, Fin.sum_univ_succ, E, M], one_mul,
      Fin.succAbove_zero,
      show (E * M)ᵀ.submatrix Fin.succ Fin.succ = ((E * M).submatrix Fin.succ Fin.succ)ᵀ by rfl,
      Matrix.det_transpose]
    congr 1; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_succ, E, M, Matrix.one_apply, add_comm]
  rw [← hdet_EM, Matrix.det_mul, show E.det = 1 by rw [det_borderedDiagMatrix]; simp, one_mul,
    det_borderedDiagMatrix, one_pow, one_mul]; simp [sub_eq_add_neg, mul_comm]

/-- Every `n × n` doubly shifted Catalan Hankel matrix has determinant `n + 1`. -/
theorem det_catalanAddTwoHankelMatrix (R : Type*) [CommRing R] (n : ℕ) :
    (catalanAddTwoHankelMatrix R n).det = (n + 1 : R) := by
  let B := riordanTrunc (catalanShiftBallotArray R) n
  let u : Fin n → R := fun k ↦ (-1 : R) ^ k.1
  let v : Fin n → R := fun i ↦ (catalan (i.1 + 1) : R)
  have hsumB := riordanTrunc_mul_alt_eq (catalanShiftBallotArray R)
    (sum_catalanShiftBallotArray_entry_mul_neg_one_pow R) (n := n)
  have hBBt (p q : Fin n) : (B * Bᵀ) p q = (catalan (p.1 + q.1 + 2) : R) - v p * v q := by
    have hL0 := sum_catalanBallotArray_entry_mul R (Nat.succ_le_of_lt p.isLt) (q := q.1 + 1)
    rw [Finset.sum_range_succ', catalanBallotArray_entry_zero, catalanBallotArray_entry_zero,
      show p.1 + 1 + (q.1 + 1) = p.1 + q.1 + 2 by omega] at hL0
    rw [riordanTrunc_mul_transpose_apply]; simp only [catalanShiftBallotArray_entry]
    dsimp [v]; linear_combination hL0
  have heq : catalanAddTwoHankelMatrix R n = B * (1 + Matrix.of fun i j ↦ u i * u j) * Bᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]; ext p q
    have h1 : (B * (Matrix.of fun i j ↦ u i * u j) * Bᵀ) p q =
        (∑ k : Fin n, B p k * u k) * (∑ k : Fin n, B q k * u k) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Matrix.add_apply, hBBt p q, h1, show ∑ k : Fin n, B p k * u k = v p from hsumB p,
      show ∑ k : Fin n, B q k * u k = v q from hsumB q, catalanAddTwoHankelMatrix_apply,
      sub_add_cancel]
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_riordanTrunc_eq_one _ (catalanShiftBallotArray_entry_diag R) n, one_mul, mul_one,
    det_one_add_vecMulVec]; simp [u, neg_one_pow_sq, add_comm]

/-! ### 5. Number-Wall Hankel Bridge and Concrete Witnesses -/

private lemma numberWall_hankelDet_eq {R : Type*} [CommRing R] {b : ℕ → R} {n s : ℕ}
    (M : Matrix (Fin n) (Fin n) R) {d : R}
    (h : ∀ i j : Fin n, b (s + i.1 + j.1) = M i j) (hd : M.det = d) :
    PaperLib.NumberWall.hankelDet b n s = d := by
  rw [PaperLib.NumberWall.hankelDet_def, show PaperLib.NumberWall.hankelMatrix b n s = M from by
    ext i j; rw [PaperLib.NumberWall.hankelMatrix_apply, h i j], hd]

/-- Number-wall Hankel determinant of `(catalan k)` at offset `0`: `hankelDet C n 0 = 1`. -/
theorem numberWall_hankelDet_catalan (R : Type*) [CommRing R] (n : ℕ) :
    PaperLib.NumberWall.hankelDet (fun k ↦ (catalan k : R)) n 0 = 1 :=
  numberWall_hankelDet_eq (catalanHankelMatrix R n) (fun _ _ ↦ by simp)
    (det_catalanHankelMatrix R n)

/-- Number-wall Hankel determinant of `(catalan (k + 1))` at offset `0` equals `1`. -/
theorem numberWall_hankelDet_catalan_succ (R : Type*) [CommRing R] (n : ℕ) :
    PaperLib.NumberWall.hankelDet (fun k ↦ (catalan (k + 1) : R)) n 0 = 1 :=
  numberWall_hankelDet_eq (catalanSuccHankelMatrix R n) (fun _ _ ↦ by simp)
    (det_catalanSuccHankelMatrix R n)

/-- Number-wall Hankel determinant of `(catalan k)` at offset `1` equals `1`. -/
theorem numberWall_hankelDet_catalan_offset_one (R : Type*) [CommRing R] (n : ℕ) :
    PaperLib.NumberWall.hankelDet (fun k ↦ (catalan k : R)) n 1 = 1 :=
  numberWall_hankelDet_eq (catalanSuccHankelMatrix R n)
    (fun _ _ ↦ by simp; congr 2; omega) (det_catalanSuccHankelMatrix R n)

/-- Number-wall Hankel determinant of `(catalan (k + 2))` at offset `0` equals `n + 1`. -/
theorem numberWall_hankelDet_catalan_add_two (R : Type*) [CommRing R] (n : ℕ) :
    PaperLib.NumberWall.hankelDet (fun k ↦ (catalan (k + 2) : R)) n 0 = (n + 1 : R) :=
  numberWall_hankelDet_eq (catalanAddTwoHankelMatrix R n) (fun _ _ ↦ by simp)
    (det_catalanAddTwoHankelMatrix R n)

/-- Number-wall Hankel determinant of `(catalan k)` at offset `2` equals `n + 1`. -/
theorem numberWall_hankelDet_catalan_offset_two (R : Type*) [CommRing R] (n : ℕ) :
    PaperLib.NumberWall.hankelDet (fun k ↦ (catalan k : R)) n 2 = (n + 1 : R) :=
  numberWall_hankelDet_eq (catalanAddTwoHankelMatrix R n)
    (fun _ _ ↦ by simp; congr 2; omega) (det_catalanAddTwoHankelMatrix R n)

/-- Concrete witness over `ℤ`: the `3 × 3` unshifted Catalan Hankel determinant equals `1`. -/
theorem catalanHankelMatrix_int_three_det : (catalanHankelMatrix ℤ 3).det = 1 :=
  det_catalanHankelMatrix ℤ 3

/-- Concrete witness over `ℤ`: the `3 × 3` once-shifted Catalan Hankel determinant equals `1`. -/
theorem catalanSuccHankelMatrix_int_three_det : (catalanSuccHankelMatrix ℤ 3).det = 1 :=
  det_catalanSuccHankelMatrix ℤ 3

/-- Concrete witness over `ℤ`: the `3 × 3` doubly shifted Catalan Hankel determinant is `4`. -/
theorem catalanAddTwoHankelMatrix_int_three_det : (catalanAddTwoHankelMatrix ℤ 3).det = 4 := by
  rw [det_catalanAddTwoHankelMatrix]; norm_num

/-- Direct `3 × 3` matrix computation confirming `det (C_{i + j + 2})_{0 ≤ i, j < 3} = 4`. -/
theorem catalanAddTwoHankelMatrix_int_three_direct :
    (catalanAddTwoHankelMatrix ℤ 3).det = 4 := by
  rw [Matrix.det_fin_three]; simp only [catalanAddTwoHankelMatrix_apply,
    catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]; decide

/-- Concrete `4 × 4` witness over `ℤ` for `det B_3(1, -2) = (-2) ^ 3 * (1 - 3 * (-2)) = -56`. -/
theorem catalanShiftBorderMatrix_int_witness :
    (catalanShiftBorderMatrix ℤ 3 1 (-2)).det = -56 := by
  rw [det_catalanShiftBorderMatrix]; norm_num

end Combinatorics
