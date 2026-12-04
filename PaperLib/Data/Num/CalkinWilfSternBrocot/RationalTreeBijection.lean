/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Basic
public import Mathlib.Data.Num.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Num.Lemmas

/-!
# Calkin–Wilf and Stern–Brocot Bijections with Positive Rationals

This module develops the unified `SL₂(ℕ)` matrix theory of the Stern–Brocot and Calkin–Wilf
binary trees over canonical `PosNum` and `{q : ℚ // 0 < q}` carriers, proving all results
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Data.Num.CalkinWilfSternBrocot.LRStep`: binary tree step alphabet (`L` and `R`),
  with equivalence `lrStepEquivBool : LRStep ≃ Bool` and path bijection
  `posNumEquivPath : PosNum ≃ List LRStep`.
* `PaperLib.Data.Num.CalkinWilfSternBrocot.sl2MatL`, `sl2MatR`, and `sl2PathMatrix`: the monoid
  homomorphism from `List LRStep` into unimodular `2 × 2` matrices over `ℕ`.
* `PaperLib.Data.Num.CalkinWilfSternBrocot.sternBrocotPair` and `sternBrocotEval`: the mediant
  numerator-denominator pair and positive rational value of a Stern–Brocot path, together with
  the in-order path order `lrPathLt`.
* `PaperLib.Data.Num.CalkinWilfSternBrocot.calkinWilfPair` and `calkinWilfEval`: the
  breadth-first Calkin–Wilf enumeration indexed by `PosNum`.
* `PaperLib.Data.Num.CalkinWilfSternBrocot.euclidDescentPosNum`: explicit Euclidean subtraction
  descent inverse on coprime positive pairs.

## Main results

* `PaperLib.Data.Num.CalkinWilfSternBrocot.sternBrocotMediant_coprime_detOne`: every path matrix
  has integer determinant `1` and yields a strictly positive coprime mediant pair.
* `PaperLib.Data.Num.CalkinWilfSternBrocot.sternBrocotEval_strictMono`: strict in-order
  monotonicity of the Stern–Brocot tree.
* `PaperLib.Data.Num.CalkinWilfSternBrocot.calkinWilfEval_pathToPosNum`: exact path-reversal
  duality between Calkin–Wilf and Stern–Brocot at every tree level.
* `PaperLib.Data.Num.CalkinWilfSternBrocot.calkinWilfPosNumPosRatEquiv` and
  `sternBrocotPathPosRatEquiv`: explicit bijections with `{q : ℚ // 0 < q}`.
* `PaperLib.Data.Num.CalkinWilfSternBrocot.calkinWilfPair_eq_fusc` and
  `calkinWilfEval_eq_fusc_div`: Stern's diatomic (`PaperLib.Nat.fusc`) ratio representation
  `PaperLib.Nat.fusc n / PaperLib.Nat.fusc (n + 1)` of the Calkin–Wilf enumeration.
* `PaperLib.Data.Num.CalkinWilfSternBrocot.newmanRecurrence_calkinWilf_nextRat`: Moshe Newman's
  loopless successor formula `x_{n+1} = (2 ⌊x_n⌋ + 1 - x_n)⁻¹`.

## References

* M. A. Stern, *Ueber eine zahlentheoretische Funktion* (1858), Journal für die reine und angewandte
  Mathematik 55, 193--220, doi:10.1515/crll.1858.55.193.
* N. Calkin and H. S. Wilf, *Recounting the Rationals* (2000), The American Mathematical Monthly
  107(4), 360--363, doi:10.2307/2589182.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science* (1994), Addison-Wesley, Section 4.5 (Relative Primality: The Stern--Brocot Tree), ISBN
  978-0-201-55802-9.

## Tags

Calkin-Wilf tree, Stern-Brocot tree, Stern diatomic sequence, fusc, PosNum, positive rationals
-/

public section

namespace PaperLib.Data.Num.CalkinWilfSternBrocot

/-! ### Section 1: Binary Path Alphabet, `PosNum` Encoding, and `SL₂(ℕ)` Matrices -/

/-- A single left (`L`) or right (`R`) branch step in a binary rational tree. -/
inductive LRStep : Type
  /-- Left branch step. -/
  | L : LRStep
  /-- Right branch step. -/
  | R : LRStep
  deriving DecidableEq, Repr

/-- Equivalence between `LRStep` and `Bool`, mapping `L ↦ false` and `R ↦ true`. -/
def lrStepEquivBool : LRStep ≃ Bool where
  toFun
    | .L => false
    | .R => true
  invFun
    | false => .L
    | true => .R
  left_inv s := by cases s <;> rfl
  right_inv b := by cases b <;> rfl

@[simp]
theorem lrStepEquivBool_L : lrStepEquivBool .L = false := by
  rw [lrStepEquivBool]; rfl

@[simp]
theorem lrStepEquivBool_R : lrStepEquivBool .R = true := by
  rw [lrStepEquivBool]; rfl

@[simp]
theorem lrStepEquivBool_symm_false : lrStepEquivBool.symm false = .L := by
  rw [lrStepEquivBool]; rfl

@[simp]
theorem lrStepEquivBool_symm_true : lrStepEquivBool.symm true = .R := by
  rw [lrStepEquivBool]; rfl

/-- Decode a positive binary integer `PosNum` into its root-to-node `LRStep` path by reading
bits below the leading `1` from most significant to least significant. -/
def posNumToPath : PosNum → List LRStep
  | .one => []
  | .bit0 n => posNumToPath n ++ [.L]
  | .bit1 n => posNumToPath n ++ [.R]

@[simp]
theorem posNumToPath_one : posNumToPath PosNum.one = [] := by
  rw [posNumToPath]

@[simp]
theorem posNumToPath_bit0 (n : PosNum) : posNumToPath (PosNum.bit0 n) = posNumToPath n ++ [.L] := by
  rw [posNumToPath]

@[simp]
theorem posNumToPath_bit1 (n : PosNum) : posNumToPath (PosNum.bit1 n) = posNumToPath n ++ [.R] := by
  rw [posNumToPath]

/-- Encode a root-to-node `LRStep` path as a `PosNum` by folding `bit0` for `L` and
`bit1` for `R` starting from `PosNum.one`. -/
def pathToPosNum (w : List LRStep) : PosNum :=
  w.foldl (fun acc s ↦ match s with | .L => PosNum.bit0 acc | .R => PosNum.bit1 acc) PosNum.one

@[simp]
theorem pathToPosNum_nil : pathToPosNum [] = PosNum.one := by
  rw [pathToPosNum]; rfl

@[simp]
theorem pathToPosNum_append_L (w : List LRStep) :
    pathToPosNum (w ++ [.L]) = PosNum.bit0 (pathToPosNum w) := by
  simp [pathToPosNum]

@[simp]
theorem pathToPosNum_append_R (w : List LRStep) :
    pathToPosNum (w ++ [.R]) = PosNum.bit1 (pathToPosNum w) := by
  simp [pathToPosNum]

/-- Left inverse: encoding `posNumToPath n` recovers `n`. -/
@[simp]
theorem pathToPosNum_posNumToPath (n : PosNum) : pathToPosNum (posNumToPath n) = n := by
  induction n with
  | one => simp
  | bit0 n ih => simp [ih]
  | bit1 n ih => simp [ih]

/-- Right inverse: decoding `pathToPosNum w` recovers `w`. -/
@[simp]
theorem posNumToPath_pathToPosNum (w : List LRStep) : posNumToPath (pathToPosNum w) = w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w s ih =>
    cases s <;> simp [ih]

/-- Canonical bijection between `PosNum` and finite `LRStep` paths. -/
def posNumEquivPath : PosNum ≃ List LRStep where
  toFun := posNumToPath
  invFun := pathToPosNum
  left_inv := pathToPosNum_posNumToPath
  right_inv := posNumToPath_pathToPosNum

@[simp]
theorem posNumEquivPath_apply (n : PosNum) : posNumEquivPath n = posNumToPath n := by
  rw [posNumEquivPath]; rfl

@[simp]
theorem posNumEquivPath_symm_apply (w : List LRStep) : posNumEquivPath.symm w = pathToPosNum w := by
  rw [posNumEquivPath]; rfl

/-- Lower-triangular unimodular generator `L = [[1, 0], [1, 1]]` of `SL₂(ℕ)`. -/
def sl2MatL : Matrix (Fin 2) (Fin 2) ℕ := ![![1, 0], ![1, 1]]

/-- Upper-triangular unimodular generator `R = [[1, 1], [0, 1]]` of `SL₂(ℕ)`. -/
def sl2MatR : Matrix (Fin 2) (Fin 2) ℕ := ![![1, 1], ![0, 1]]

@[simp]
theorem sl2MatL_00 : sl2MatL 0 0 = 1 := by rw [sl2MatL]; rfl

@[simp]
theorem sl2MatL_01 : sl2MatL 0 1 = 0 := by rw [sl2MatL]; rfl

@[simp]
theorem sl2MatL_10 : sl2MatL 1 0 = 1 := by rw [sl2MatL]; rfl

@[simp]
theorem sl2MatL_11 : sl2MatL 1 1 = 1 := by rw [sl2MatL]; rfl

@[simp]
theorem sl2MatR_00 : sl2MatR 0 0 = 1 := by rw [sl2MatR]; rfl

@[simp]
theorem sl2MatR_01 : sl2MatR 0 1 = 1 := by rw [sl2MatR]; rfl

@[simp]
theorem sl2MatR_10 : sl2MatR 1 0 = 0 := by rw [sl2MatR]; rfl

@[simp]
theorem sl2MatR_11 : sl2MatR 1 1 = 1 := by rw [sl2MatR]; rfl

/-- Map a single binary step to its `SL₂(ℕ)` matrix generator. -/
def sl2StepMat : LRStep → Matrix (Fin 2) (Fin 2) ℕ
  | .L => sl2MatL
  | .R => sl2MatR

@[simp]
theorem sl2StepMat_L : sl2StepMat .L = sl2MatL := by rw [sl2StepMat]

@[simp]
theorem sl2StepMat_R : sl2StepMat .R = sl2MatR := by rw [sl2StepMat]

/-- Product of `SL₂(ℕ)` generators along a path `w : List LRStep`. -/
def sl2PathMatrix : List LRStep → Matrix (Fin 2) (Fin 2) ℕ
  | [] => 1
  | s :: w => sl2StepMat s * sl2PathMatrix w

@[simp]
theorem sl2PathMatrix_nil : sl2PathMatrix [] = 1 := by rw [sl2PathMatrix]

@[simp]
theorem sl2PathMatrix_cons (s : LRStep) (w : List LRStep) :
    sl2PathMatrix (s :: w) = sl2StepMat s * sl2PathMatrix w := by
  rw [sl2PathMatrix]

/-- `sl2PathMatrix` is a monoid homomorphism from `(List LRStep, ++)` to
`Matrix (Fin 2) (Fin 2) ℕ`. -/
@[simp]
theorem sl2PathMatrix_append (w₁ w₂ : List LRStep) :
    sl2PathMatrix (w₁ ++ w₂) = sl2PathMatrix w₁ * sl2PathMatrix w₂ := by
  induction w₁ with
  | nil => simp
  | cons s u ih => simp [ih, Matrix.mul_assoc]

/-! ### Section 2: Stern-Brocot Mediant, Unimodularity, Bracket Recurrence, and Monotonicity -/

private theorem mat_cast_mul (A B : Matrix (Fin 2) (Fin 2) ℕ) :
    (A * B).map (Nat.cast : ℕ → ℤ) =
      A.map (Nat.cast : ℕ → ℤ) * B.map (Nat.cast : ℕ → ℤ) := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat_cast_one :
    (1 : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℤ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem det_sl2MatL : (sl2MatL.map (Nat.cast : ℕ → ℤ)).det = 1 := by
  rw [Matrix.det_fin_two]
  simp

private theorem det_sl2MatR : (sl2MatR.map (Nat.cast : ℕ → ℤ)).det = 1 := by
  rw [Matrix.det_fin_two]
  simp

/-- Every path matrix in `SL₂(ℕ)` has integer determinant `1`. -/
theorem sl2PathMatrix_det_eq_one (w : List LRStep) :
    ((sl2PathMatrix w).map (Nat.cast : ℕ → ℤ)).det = 1 := by
  induction w with
  | nil =>
    rw [sl2PathMatrix_nil, mat_cast_one, Matrix.det_one]
  | cons s u ih =>
    rw [sl2PathMatrix_cons, mat_cast_mul, Matrix.det_mul, ih, mul_one]
    cases s
    · exact det_sl2MatL
    · exact det_sl2MatR

/-- The Stern-Brocot mediant numerator-denominator pair of a path `w`, given by the column
sums `(M 0 0 + M 0 1, M 1 0 + M 1 1)` of `M = sl2PathMatrix w`. -/
def sternBrocotPair (w : List LRStep) : ℕ × ℕ :=
  let M := sl2PathMatrix w
  (M 0 0 + M 0 1, M 1 0 + M 1 1)

@[simp]
theorem sternBrocotPair_nil : sternBrocotPair [] = (1, 1) := by
  simp [sternBrocotPair]

/-- Prepending `L` to a Stern-Brocot path acts on the mediant pair by `(a, b) ↦ (a, a + b)`. -/
@[simp]
theorem sternBrocotPair_cons_L (w : List LRStep) :
    sternBrocotPair (.L :: w) =
      ((sternBrocotPair w).1, (sternBrocotPair w).1 + (sternBrocotPair w).2) := by
  simp only [sternBrocotPair, sl2PathMatrix_cons, sl2StepMat_L, Matrix.mul_apply,
    Fin.sum_univ_two, sl2MatL_00, sl2MatL_01, sl2MatL_10, sl2MatL_11, one_mul, zero_mul,
    add_zero]
  ext <;> ring

/-- Prepending `R` to a Stern-Brocot path acts on the mediant pair by `(a, b) ↦ (a + b, b)`. -/
@[simp]
theorem sternBrocotPair_cons_R (w : List LRStep) :
    sternBrocotPair (.R :: w) =
      ((sternBrocotPair w).1 + (sternBrocotPair w).2, (sternBrocotPair w).2) := by
  simp only [sternBrocotPair, sl2PathMatrix_cons, sl2StepMat_R, Matrix.mul_apply,
    Fin.sum_univ_two, sl2MatR_00, sl2MatR_01, sl2MatR_10, sl2MatR_11, one_mul, zero_mul,
    zero_add]
  ext <;> ring

private theorem sl2PathMatrix_det_nat (w : List LRStep) :
    sl2PathMatrix w 0 0 * sl2PathMatrix w 1 1 =
      sl2PathMatrix w 0 1 * sl2PathMatrix w 1 0 + 1 := by
  have hdet := sl2PathMatrix_det_eq_one w
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.map_apply] at hdet
  have h : (sl2PathMatrix w 0 0 : ℤ) * sl2PathMatrix w 1 1 =
      (sl2PathMatrix w 0 1 : ℤ) * sl2PathMatrix w 1 0 + 1 := by linarith
  exact_mod_cast h

/-- Unimodularity, strict positivity, and coprimality of every Stern-Brocot mediant pair. -/
theorem sternBrocotMediant_coprime_detOne (w : List LRStep) :
    ((sl2PathMatrix w).map (Nat.cast : ℕ → ℤ)).det = 1 ∧
      0 < (sternBrocotPair w).1 ∧
      0 < (sternBrocotPair w).2 ∧
      Nat.Coprime (sternBrocotPair w).1 (sternBrocotPair w).2 := by
  have hdet := sl2PathMatrix_det_eq_one w
  have hnat := sl2PathMatrix_det_nat w
  have h00 : 0 < sl2PathMatrix w 0 0 := by
    by_contra h
    have h0 : sl2PathMatrix w 0 0 = 0 := Nat.eq_zero_of_not_pos h
    rw [h0, zero_mul] at hnat
    omega
  have h11 : 0 < sl2PathMatrix w 1 1 := by
    by_contra h
    have h0 : sl2PathMatrix w 1 1 = 0 := Nat.eq_zero_of_not_pos h
    rw [h0, mul_zero] at hnat
    omega
  have hpos1 : 0 < (sternBrocotPair w).1 := by
    simp only [sternBrocotPair]
    omega
  have hpos2 : 0 < (sternBrocotPair w).2 := by
    simp only [sternBrocotPair]
    omega
  have hcop : Nat.Coprime (sternBrocotPair w).1 (sternBrocotPair w).2 := by
    simp only [sternBrocotPair]
    rw [Nat.coprime_iff_gcd_eq_one]
    set a := sl2PathMatrix w 0 0
    set c := sl2PathMatrix w 0 1
    set b := sl2PathMatrix w 1 0
    set d := sl2PathMatrix w 1 1
    set g := Nat.gcd (a + c) (b + d)
    have hg1 : g ∣ (a + c) * d := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have hg2 : g ∣ (b + d) * c := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    have hid : (a + c) * d = (b + d) * c + 1 := by
      calc (a + c) * d
          = a * d + c * d := by ring
        _ = (c * b + 1) + c * d := by rw [hnat]
        _ = (b + d) * c + 1 := by ring
    rw [hid] at hg1
    have hg_one : g ∣ 1 := (Nat.dvd_add_right hg2).mp hg1
    exact Nat.eq_one_of_dvd_one hg_one
  exact ⟨hdet, hpos1, hpos2, hcop⟩

/-- Exact bracket update when stepping left (`w ++ [.L]`): the right bracket column `(M 0 0, M 1 0)`
becomes the mediant `(M 0 0 + M 0 1, M 1 0 + M 1 1)` while the left bracket column `(M 0 1, M 1 1)`
is preserved. -/
theorem sl2PathMatrix_append_L (w : List LRStep) :
    let M := sl2PathMatrix w
    let M' := sl2PathMatrix (w ++ [.L])
    M' 0 0 = M 0 0 + M 0 1 ∧ M' 1 0 = M 1 0 + M 1 1 ∧
      M' 0 1 = M 0 1 ∧ M' 1 1 = M 1 1 := by
  simp only [sl2PathMatrix_append, sl2PathMatrix_cons, sl2PathMatrix_nil, sl2StepMat_L, mul_one,
    Matrix.mul_apply, Fin.sum_univ_two, sl2MatL_00, sl2MatL_01, sl2MatL_10, sl2MatL_11,
    mul_zero, zero_add, and_self]

/-- Exact bracket update when stepping right (`w ++ [.R]`): the right bracket column
`(M 0 0, M 1 0)` is preserved while the left bracket column `(M 0 1, M 1 1)` becomes the mediant
`(M 0 0 + M 0 1, M 1 0 + M 1 1)`. -/
theorem sl2PathMatrix_append_R (w : List LRStep) :
    let M := sl2PathMatrix w
    let M' := sl2PathMatrix (w ++ [.R])
    M' 0 0 = M 0 0 ∧ M' 1 0 = M 1 0 ∧
      M' 0 1 = M 0 0 + M 0 1 ∧ M' 1 1 = M 1 0 + M 1 1 := by
  simp only [sl2PathMatrix_append, sl2PathMatrix_cons, sl2PathMatrix_nil, sl2StepMat_R, mul_one,
    Matrix.mul_apply, Fin.sum_univ_two, sl2MatR_00, sl2MatR_01, sl2MatR_10, sl2MatR_11,
    mul_zero, add_zero, and_self]

/-- Every descendant `w ++ u` of a Stern-Brocot node `w` lies strictly between the left bracket
`(M 0 1 / M 1 1)` and right bracket `(M 0 0 / M 1 0)` of `M = sl2PathMatrix w`. -/
theorem sternBrocotPair_append_bracket_bounds (w u : List LRStep) :
    let M := sl2PathMatrix w
    let p := sternBrocotPair (w ++ u)
    M 0 1 * p.2 < M 1 1 * p.1 ∧ M 1 0 * p.1 < M 0 0 * p.2 := by
  intro M p
  have hdet := sl2PathMatrix_det_nat w
  have hu := sternBrocotMediant_coprime_detOne u
  set x := (sternBrocotPair u).1
  set y := (sternBrocotPair u).2
  have hp1 : p.1 = M 0 0 * x + M 0 1 * y := by
    simp only [p, M, x, y, sternBrocotPair, sl2PathMatrix_append, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring
  have hp2 : p.2 = M 1 0 * x + M 1 1 * y := by
    simp only [p, M, x, y, sternBrocotPair, sl2PathMatrix_append, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring
  constructor
  · rw [hp1, hp2]
    have h1 : M 0 1 * (M 1 0 * x + M 1 1 * y) + x = M 1 1 * (M 0 0 * x + M 0 1 * y) := by
      calc M 0 1 * (M 1 0 * x + M 1 1 * y) + x
          = (M 0 1 * M 1 0 + 1) * x + M 0 1 * M 1 1 * y := by ring
        _ = (M 0 0 * M 1 1) * x + M 0 1 * M 1 1 * y := by rw [← hdet]
        _ = M 1 1 * (M 0 0 * x + M 0 1 * y) := by ring
    rw [← h1]
    exact Nat.lt_add_of_pos_right hu.2.1
  · rw [hp1, hp2]
    have h2 : M 1 0 * (M 0 0 * x + M 0 1 * y) + y = M 0 0 * (M 1 0 * x + M 1 1 * y) := by
      calc M 1 0 * (M 0 0 * x + M 0 1 * y) + y
          = M 1 0 * M 0 0 * x + (M 0 1 * M 1 0 + 1) * y := by ring
        _ = M 1 0 * M 0 0 * x + (M 0 0 * M 1 1) * y := by rw [← hdet]
        _ = M 0 0 * (M 1 0 * x + M 1 1 * y) := by ring
    rw [← h2]
    exact Nat.lt_add_of_pos_right hu.2.2.1

/-- Evaluate a Stern-Brocot path as a positive rational number. -/
def sternBrocotEval (w : List LRStep) : {q : ℚ // 0 < q} :=
  ⟨((sternBrocotPair w).1 : ℚ) / ((sternBrocotPair w).2 : ℚ), by
    have h := sternBrocotMediant_coprime_detOne w
    exact div_pos (Nat.cast_pos.mpr h.2.1) (Nat.cast_pos.mpr h.2.2.1)⟩

/-- Rational value expansion of `sternBrocotEval w`. -/
theorem sternBrocotEval_val (w : List LRStep) :
    (sternBrocotEval w : ℚ) = ((sternBrocotPair w).1 : ℚ) / ((sternBrocotPair w).2 : ℚ) := by
  rw [sternBrocotEval]

@[simp]
theorem sternBrocotEval_nil : (sternBrocotEval [] : ℚ) = 1 := by
  simp [sternBrocotEval_val]

@[simp]
theorem sternBrocotEval_cons_L (w : List LRStep) :
    (sternBrocotEval (.L :: w) : ℚ) =
      (sternBrocotEval w : ℚ) / ((sternBrocotEval w : ℚ) + 1) := by
  have h := sternBrocotMediant_coprime_detOne w
  have hb : ((sternBrocotPair w).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.2.2.1)
  have hab : ((sternBrocotPair w).1 : ℚ) + ((sternBrocotPair w).2 : ℚ) ≠ 0 := by positivity
  simp only [sternBrocotEval_val, sternBrocotPair_cons_L, Nat.cast_add]
  field_simp

@[simp]
theorem sternBrocotEval_cons_R (w : List LRStep) :
    (sternBrocotEval (.R :: w) : ℚ) = (sternBrocotEval w : ℚ) + 1 := by
  have h := sternBrocotMediant_coprime_detOne w
  have hb : ((sternBrocotPair w).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.2.2.1)
  simp only [sternBrocotEval_val, sternBrocotPair_cons_R, Nat.cast_add]
  field_simp

/-- The strict in-order binary tree ordering on `List LRStep`:
every left subtree precedes the root, which precedes every right subtree. -/
def lrPathLt : List LRStep → List LRStep → Prop
  | [], .R :: _ => True
  | .L :: _, [] => True
  | .L :: _, .R :: _ => True
  | .L :: u, .L :: v => lrPathLt u v
  | .R :: u, .R :: v => lrPathLt u v
  | _, _ => False

@[simp]
theorem lrPathLt_nil_cons_R (v : List LRStep) : lrPathLt [] (.R :: v) :=
  trivial

@[simp]
theorem lrPathLt_cons_L_nil (u : List LRStep) : lrPathLt (.L :: u) [] :=
  trivial

@[simp]
theorem lrPathLt_cons_L_cons_R (u v : List LRStep) : lrPathLt (.L :: u) (.R :: v) :=
  trivial

@[simp]
theorem lrPathLt_cons_L_cons_L (u v : List LRStep) :
    lrPathLt (.L :: u) (.L :: v) ↔ lrPathLt u v :=
  Iff.rfl

@[simp]
theorem lrPathLt_cons_R_cons_R (u v : List LRStep) :
    lrPathLt (.R :: u) (.R :: v) ↔ lrPathLt u v :=
  Iff.rfl

@[simp]
theorem not_lrPathLt_nil_nil : ¬ lrPathLt [] [] :=
  id

@[simp]
theorem not_lrPathLt_nil_cons_L (v : List LRStep) : ¬ lrPathLt [] (.L :: v) :=
  id

@[simp]
theorem not_lrPathLt_cons_R_nil (u : List LRStep) : ¬ lrPathLt (.R :: u) [] :=
  id

@[simp]
theorem not_lrPathLt_cons_R_cons_L (u v : List LRStep) : ¬ lrPathLt (.R :: u) (.L :: v) :=
  id

instance instDecidableRelLrPathLt : DecidableRel lrPathLt
  | [], [] => isFalse not_lrPathLt_nil_nil
  | [], .L :: v => isFalse (not_lrPathLt_nil_cons_L v)
  | [], .R :: v => isTrue (lrPathLt_nil_cons_R v)
  | .L :: u, [] => isTrue (lrPathLt_cons_L_nil u)
  | .R :: u, [] => isFalse (not_lrPathLt_cons_R_nil u)
  | .L :: u, .R :: v => isTrue (lrPathLt_cons_L_cons_R u v)
  | .R :: u, .L :: v => isFalse (not_lrPathLt_cons_R_cons_L u v)
  | .L :: u, .L :: v =>
    @decidable_of_iff _ _ (lrPathLt_cons_L_cons_L u v).symm (instDecidableRelLrPathLt u v)
  | .R :: u, .R :: v =>
    @decidable_of_iff _ _ (lrPathLt_cons_R_cons_R u v).symm (instDecidableRelLrPathLt u v)

/-- Trichotomy of the in-order path relation `lrPathLt`. -/
theorem lrPathLt_trichotomous (w₁ w₂ : List LRStep) :
    lrPathLt w₁ w₂ ∨ w₁ = w₂ ∨ lrPathLt w₂ w₁ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => exact Or.inr (Or.inl rfl)
    | cons s v =>
      cases s
      · exact Or.inr (Or.inr trivial)
      · exact Or.inl trivial
  | cons s₁ u ih =>
    cases w₂ with
    | nil =>
      cases s₁
      · exact Or.inl trivial
      · exact Or.inr (Or.inr trivial)
    | cons s₂ v =>
      cases s₁ <;> cases s₂
      · rcases ih v with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · exact Or.inl trivial
      · exact Or.inr (Or.inr trivial)
      · rcases ih v with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)

/-- Strict monotonicity of the Stern–Brocot map with respect to the in-order tree ordering
`lrPathLt`. -/
theorem sternBrocotEval_strictMono {w₁ w₂ : List LRStep} (h : lrPathLt w₁ w₂) :
    (sternBrocotEval w₁ : ℚ) < (sternBrocotEval w₂ : ℚ) := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => exact False.elim h
    | cons s v =>
      cases s with
      | L => exact False.elim h
      | R =>
        rw [sternBrocotEval_nil, sternBrocotEval_cons_R]
        have hv : 0 < (sternBrocotEval v : ℚ) := (sternBrocotEval v).property
        linarith
  | cons s₁ u ih =>
    cases w₂ with
    | nil =>
      cases s₁ with
      | L =>
        rw [sternBrocotEval_cons_L, sternBrocotEval_nil]
        have hu : 0 < (sternBrocotEval u : ℚ) := (sternBrocotEval u).property
        rw [div_lt_one (by linarith)]
        linarith
      | R => exact False.elim h
    | cons s₂ v =>
      cases s₁ <;> cases s₂
      · rw [sternBrocotEval_cons_L, sternBrocotEval_cons_L]
        have huv : (sternBrocotEval u : ℚ) < (sternBrocotEval v : ℚ) := ih h
        rw [div_lt_div_iff₀ (add_pos (sternBrocotEval u).property one_pos)
          (add_pos (sternBrocotEval v).property one_pos)]
        nlinarith
      · rw [sternBrocotEval_cons_L, sternBrocotEval_cons_R]
        have hu : 0 < (sternBrocotEval u : ℚ) := (sternBrocotEval u).property
        have hv : 0 < (sternBrocotEval v : ℚ) := (sternBrocotEval v).property
        have hlt1 : (sternBrocotEval u : ℚ) / ((sternBrocotEval u : ℚ) + 1) < 1 := by
          rw [div_lt_one (by linarith)]
          linarith
        linarith
      · exact False.elim h
      · rw [sternBrocotEval_cons_R, sternBrocotEval_cons_R]
        have huv : (sternBrocotEval u : ℚ) < (sternBrocotEval v : ℚ) := ih h
        linarith

/-- Order-embedding characterization of Stern-Brocot evaluation. -/
theorem sternBrocotEval_lt_iff (w₁ w₂ : List LRStep) :
    (sternBrocotEval w₁ : ℚ) < (sternBrocotEval w₂ : ℚ) ↔ lrPathLt w₁ w₂ := by
  constructor
  · intro hlt
    rcases lrPathLt_trichotomous w₁ w₂ with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (sternBrocotEval_strictMono h) (not_lt.mpr (le_of_lt hlt))
  · exact sternBrocotEval_strictMono

/-- `lrPathLt` is irreflexive. -/
theorem lrPathLt_irrefl (w : List LRStep) : ¬ lrPathLt w w := fun h ↦
  lt_irrefl (sternBrocotEval w : ℚ) (sternBrocotEval_strictMono h)

/-- `lrPathLt` is transitive. -/
theorem lrPathLt_trans {w₁ w₂ w₃ : List LRStep} (h₁ : lrPathLt w₁ w₂) (h₂ : lrPathLt w₂ w₃) :
    lrPathLt w₁ w₃ :=
  (sternBrocotEval_lt_iff w₁ w₃).mp
    (lt_trans (sternBrocotEval_strictMono h₁) (sternBrocotEval_strictMono h₂))

/-- `lrPathLt` is asymmetric. -/
theorem lrPathLt_asymm {w₁ w₂ : List LRStep} (h : lrPathLt w₁ w₂) : ¬ lrPathLt w₂ w₁ :=
  fun h' ↦ lrPathLt_irrefl w₁ (lrPathLt_trans h h')

/-! ### Section 3: Calkin-Wilf Tree, Path-Reversal Duality, Euclidean Descent, and Bijections -/

/-- The numerator-denominator pair `(a, b)` of node `n` in the Calkin-Wilf binary tree:
`1 ↦ (1, 1)`, left child `2n ↦ (a, a + b)`, right child `2n + 1 ↦ (a + b, b)`. -/
def calkinWilfPair : PosNum → ℕ × ℕ
  | .one => (1, 1)
  | .bit0 n =>
    let p := calkinWilfPair n
    (p.1, p.1 + p.2)
  | .bit1 n =>
    let p := calkinWilfPair n
    (p.1 + p.2, p.2)

@[simp]
theorem calkinWilfPair_one : calkinWilfPair PosNum.one = (1, 1) := by
  rw [calkinWilfPair]

@[simp]
theorem calkinWilfPair_bit0 (n : PosNum) :
    calkinWilfPair (PosNum.bit0 n) =
      ((calkinWilfPair n).1, (calkinWilfPair n).1 + (calkinWilfPair n).2) := by
  rw [calkinWilfPair]

@[simp]
theorem calkinWilfPair_bit1 (n : PosNum) :
    calkinWilfPair (PosNum.bit1 n) =
      ((calkinWilfPair n).1 + (calkinWilfPair n).2, (calkinWilfPair n).2) := by
  rw [calkinWilfPair]

/-- Exact level-wise path-reversal duality between Calkin-Wilf and Stern-Brocot pairs. -/
theorem calkinWilfPair_pathToPosNum (w : List LRStep) :
    calkinWilfPair (pathToPosNum w) = sternBrocotPair w.reverse := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w s ih =>
    cases s with
    | L =>
      rw [pathToPosNum_append_L, calkinWilfPair_bit0, ih, List.reverse_append,
        List.reverse_singleton, List.singleton_append, sternBrocotPair_cons_L]
    | R =>
      rw [pathToPosNum_append_R, calkinWilfPair_bit1, ih, List.reverse_append,
        List.reverse_singleton, List.singleton_append, sternBrocotPair_cons_R]

/-- Both components of every Calkin-Wilf pair are strictly positive. -/
theorem calkinWilfPair_pos (n : PosNum) :
    0 < (calkinWilfPair n).1 ∧ 0 < (calkinWilfPair n).2 := by
  have h := sternBrocotMediant_coprime_detOne (posNumToPath n).reverse
  rw [← calkinWilfPair_pathToPosNum, pathToPosNum_posNumToPath] at h
  exact ⟨h.2.1, h.2.2.1⟩

/-- Every Calkin-Wilf pair `(a, b)` is coprime. -/
theorem calkinWilfPair_coprime (n : PosNum) :
    Nat.Coprime (calkinWilfPair n).1 (calkinWilfPair n).2 := by
  have h := sternBrocotMediant_coprime_detOne (posNumToPath n).reverse
  rw [← calkinWilfPair_pathToPosNum, pathToPosNum_posNumToPath] at h
  exact h.2.2.2

/-- Evaluate the `n`-th node of the Calkin-Wilf tree as a positive rational number. -/
def calkinWilfEval (n : PosNum) : {q : ℚ // 0 < q} :=
  ⟨((calkinWilfPair n).1 : ℚ) / ((calkinWilfPair n).2 : ℚ), by
    have h := calkinWilfPair_pos n
    exact div_pos (Nat.cast_pos.mpr h.1) (Nat.cast_pos.mpr h.2)⟩

/-- Rational value expansion of `calkinWilfEval n`. -/
theorem calkinWilfEval_val (n : PosNum) :
    (calkinWilfEval n : ℚ) = ((calkinWilfPair n).1 : ℚ) / ((calkinWilfPair n).2 : ℚ) := by
  rw [calkinWilfEval]

@[simp]
theorem calkinWilfEval_one : (calkinWilfEval PosNum.one : ℚ) = 1 := by
  simp [calkinWilfEval_val]

@[simp]
theorem calkinWilfEval_bit0 (n : PosNum) :
    (calkinWilfEval (PosNum.bit0 n) : ℚ) =
      (calkinWilfEval n : ℚ) / ((calkinWilfEval n : ℚ) + 1) := by
  have h := calkinWilfPair_pos n
  have hb : ((calkinWilfPair n).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.2)
  have hab : ((calkinWilfPair n).1 : ℚ) + ((calkinWilfPair n).2 : ℚ) ≠ 0 := by positivity
  simp only [calkinWilfEval_val, calkinWilfPair_bit0, Nat.cast_add]
  field_simp

@[simp]
theorem calkinWilfEval_bit1 (n : PosNum) :
    (calkinWilfEval (PosNum.bit1 n) : ℚ) = (calkinWilfEval n : ℚ) + 1 := by
  have h := calkinWilfPair_pos n
  have hb : ((calkinWilfPair n).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.2)
  simp only [calkinWilfEval_val, calkinWilfPair_bit1, Nat.cast_add]
  field_simp

/-- Path-reversal duality for positive rational values: `calkinWilfEval (pathToPosNum w) =
sternBrocotEval w.reverse`. -/
theorem calkinWilfEval_pathToPosNum (w : List LRStep) :
    calkinWilfEval (pathToPosNum w) = sternBrocotEval w.reverse := by
  apply Subtype.ext
  simp [calkinWilfEval_val, sternBrocotEval_val, calkinWilfPair_pathToPosNum]

/-- Reverse-path duality expressed from Stern-Brocot to Calkin-Wilf. -/
theorem sternBrocotEval_eq_calkinWilfEval_reverse (w : List LRStep) :
    sternBrocotEval w = calkinWilfEval (pathToPosNum w.reverse) := by
  simpa using (calkinWilfEval_pathToPosNum w.reverse).symm

private theorem rat_div_nat_num_den {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).num.natAbs = a ∧ ((a : ℚ) / (b : ℚ)).den = b := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
  have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  have hnum_cast : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nonneg]
  have hmul_q : (q.num.natAbs : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
    rw [hnum_cast]
    field_simp at hq_eq
    linarith
  have hmul : q.num.natAbs * b = a * q.den := by exact_mod_cast hmul_q
  have hdvd1 : q.den ∣ b := by
    have h : q.den ∣ q.num.natAbs * b := ⟨a, by rw [hmul, mul_comm]⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left h
  have hdvd2 : b ∣ q.den := by
    have h : b ∣ a * q.den := ⟨q.num.natAbs, by rw [← hmul, mul_comm]⟩
    exact hcop.symm.dvd_of_dvd_mul_left h
  have hden : q.den = b := Nat.dvd_antisymm hdvd1 hdvd2
  have hnum : q.num.natAbs = a := by
    rw [hden] at hmul
    exact Nat.eq_of_mul_eq_mul_right hb hmul
  exact ⟨hnum, hden⟩

/-- The reduced numerator of `calkinWilfEval n` recovers `(calkinWilfPair n).1`. -/
@[simp]
theorem calkinWilfEval_num_natAbs (n : PosNum) :
    (calkinWilfEval n : ℚ).num.natAbs = (calkinWilfPair n).1 := by
  have hpos := calkinWilfPair_pos n
  have hcop := calkinWilfPair_coprime n
  rw [calkinWilfEval_val]
  exact (rat_div_nat_num_den hpos.2 hcop).1

/-- The reduced denominator of `calkinWilfEval n` recovers `(calkinWilfPair n).2`. -/
@[simp]
theorem calkinWilfEval_den (n : PosNum) :
    (calkinWilfEval n : ℚ).den = (calkinWilfPair n).2 := by
  have hpos := calkinWilfPair_pos n
  have hcop := calkinWilfPair_coprime n
  rw [calkinWilfEval_val]
  exact (rat_div_nat_num_den hpos.2 hcop).2

/-- The reduced numerator of `sternBrocotEval w` recovers `(sternBrocotPair w).1`. -/
@[simp]
theorem sternBrocotEval_num_natAbs (w : List LRStep) :
    (sternBrocotEval w : ℚ).num.natAbs = (sternBrocotPair w).1 := by
  have h := sternBrocotMediant_coprime_detOne w
  rw [sternBrocotEval_val]
  exact (rat_div_nat_num_den h.2.2.1 h.2.2.2).1

/-- The reduced denominator of `sternBrocotEval w` recovers `(sternBrocotPair w).2`. -/
@[simp]
theorem sternBrocotEval_den (w : List LRStep) :
    (sternBrocotEval w : ℚ).den = (sternBrocotPair w).2 := by
  have h := sternBrocotMediant_coprime_detOne w
  rw [sternBrocotEval_val]
  exact (rat_div_nat_num_den h.2.2.1 h.2.2.2).2

/-- Explicit Euclidean subtraction descent mapping a positive coprime pair `(a, b)` back to
its unique Calkin-Wilf `PosNum` index. -/
def euclidDescentPosNum (a b : ℕ) : PosNum :=
  if 0 < a then
    if 0 < b then
      if a < b then
        PosNum.bit0 (euclidDescentPosNum a (b - a))
      else if b < a then
        PosNum.bit1 (euclidDescentPosNum (a - b) b)
      else
        PosNum.one
    else
      PosNum.one
  else
    PosNum.one
termination_by a + b

/-- Euclidean descent on equal inputs returns `PosNum.one`. -/
@[simp]
theorem euclidDescentPosNum_self (a : ℕ) : euclidDescentPosNum a a = PosNum.one := by
  conv_lhs => rw [euclidDescentPosNum]
  simp only [lt_irrefl, ↓reduceIte]
  split_ifs <;> rfl

/-- Euclidean descent step when `0 < a < b`. -/
theorem euclidDescentPosNum_of_lt {a b : ℕ} (ha : 0 < a) (hlt : a < b) :
    euclidDescentPosNum a b = PosNum.bit0 (euclidDescentPosNum a (b - a)) := by
  have hb : 0 < b := lt_trans ha hlt
  conv_lhs => rw [euclidDescentPosNum]
  simp only [ha, hb, hlt, ↓reduceIte]

/-- Euclidean descent step when `0 < b < a`. -/
theorem euclidDescentPosNum_of_gt {a b : ℕ} (hb : 0 < b) (hgt : b < a) :
    euclidDescentPosNum a b = PosNum.bit1 (euclidDescentPosNum (a - b) b) := by
  have ha : 0 < a := lt_trans hb hgt
  have hnlt : ¬ a < b := not_lt.mpr (le_of_lt hgt)
  conv_lhs => rw [euclidDescentPosNum]
  simp only [ha, hb, hnlt, hgt, ↓reduceIte]

/-- Euclidean descent on `calkinWilfPair n` recovers `n`. -/
@[simp]
theorem euclidDescentPosNum_calkinWilfPair (n : PosNum) :
    euclidDescentPosNum (calkinWilfPair n).1 (calkinWilfPair n).2 = n := by
  induction n with
  | one =>
    rw [calkinWilfPair_one]
    unfold euclidDescentPosNum
    simp
  | bit0 n ih =>
    have hpos := calkinWilfPair_pos n
    rw [calkinWilfPair_bit0]
    set a := (calkinWilfPair n).1
    set b := (calkinWilfPair n).2
    have ha : 0 < a := hpos.1
    have hab : 0 < a + b := by omega
    have hlt : a < a + b := by omega
    conv_lhs => rw [euclidDescentPosNum]
    simp only [ha, hab, hlt, ↓reduceIte]
    have hsub : a + b - a = b := by omega
    rw [hsub, ih]
  | bit1 n ih =>
    have hpos := calkinWilfPair_pos n
    rw [calkinWilfPair_bit1]
    set a := (calkinWilfPair n).1
    set b := (calkinWilfPair n).2
    have hab : 0 < a + b := by omega
    have hb : 0 < b := hpos.2
    have hnlt : ¬ (a + b < b) := by omega
    have hgt : b < a + b := by omega
    conv_lhs => rw [euclidDescentPosNum]
    simp only [hab, hb, hnlt, hgt, ↓reduceIte]
    have hsub : a + b - b = a := by omega
    rw [hsub, ih]

private theorem coprime_sub_right {a b : ℕ} (hlt : a < b) (hcop : Nat.Coprime a b) :
    Nat.Coprime a (b - a) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd a (b - a)
  have hg1 : g ∣ a := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ b - a := Nat.gcd_dvd_right _ _
  have hgb : g ∣ b := by
    have heq : a + (b - a) = b := by omega
    rw [← heq]
    exact dvd_add hg1 hg2
  exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg1 hgb)

private theorem coprime_sub_left {a b : ℕ} (hgt : b < a) (hcop : Nat.Coprime a b) :
    Nat.Coprime (a - b) b :=
  (coprime_sub_right hgt hcop.symm).symm

/-- For every strictly positive coprime pair `(a, b)`, `calkinWilfPair (euclidDescentPosNum a b) =
(a, b)`. -/
theorem calkinWilfPair_euclidDescentPosNum {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    calkinWilfPair (euclidDescentPosNum a b) = (a, b) := by
  suffices ∀ s a b, a + b = s → 0 < a → 0 < b → Nat.Coprime a b →
      calkinWilfPair (euclidDescentPosNum a b) = (a, b) from
    this (a + b) a b rfl ha hb hcop
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b hs ha hb hcop
    conv_lhs => rw [euclidDescentPosNum]
    simp only [ha, hb, ↓reduceIte]
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte, calkinWilfPair_bit0]
      have hrec := ih (a + (b - a)) (by omega) a (b - a) rfl ha (by omega)
        (coprime_sub_right hlt hcop)
      rw [hrec]
      apply Prod.ext
      · rfl
      · dsimp; omega
    · by_cases hgt : b < a
      · simp only [hlt, hgt, ↓reduceIte, calkinWilfPair_bit1]
        have hrec := ih ((a - b) + b) (by omega) (a - b) b rfl (by omega) hb
          (coprime_sub_left hgt hcop)
        rw [hrec]
        apply Prod.ext
        · dsimp; omega
        · rfl
      · simp only [hlt, hgt, ↓reduceIte, calkinWilfPair_one]
        have hab : a = b := by omega
        subst hab
        have ha1 : a = 1 := by
          simpa [Nat.coprime_self] using hcop
        subst ha1
        rfl

private theorem posRat_num_natAbs_pos (q : {q : ℚ // 0 < q}) : 0 < q.val.num.natAbs := by
  have hnum : 0 < q.val.num := Rat.num_pos.mpr q.property
  omega

private theorem posRat_eq_natAbs_div_den (q : {q : ℚ // 0 < q}) :
    ((q.val.num.natAbs : ℚ) / (q.val.den : ℚ)) = q.val := by
  have hnum : 0 ≤ q.val.num := le_of_lt (Rat.num_pos.mpr q.property)
  have hcast : (q.val.num.natAbs : ℤ) = q.val.num := Int.natAbs_of_nonneg hnum
  calc ((q.val.num.natAbs : ℚ) / (q.val.den : ℚ))
      = (q.val.num : ℚ) / (q.val.den : ℚ) := by rw [← Int.cast_natCast, hcast]
    _ = q.val := Rat.num_div_den q.val

/-- Explicit bijection between `PosNum` and `{q : ℚ // 0 < q}` given by the Calkin-Wilf tree
and Euclidean subtraction descent. -/
def calkinWilfPosNumPosRatEquiv : PosNum ≃ {q : ℚ // 0 < q} where
  toFun := calkinWilfEval
  invFun q := euclidDescentPosNum q.val.num.natAbs q.val.den
  left_inv n := by
    simp only [calkinWilfEval_num_natAbs, calkinWilfEval_den]
    exact euclidDescentPosNum_calkinWilfPair n
  right_inv q := by
    apply Subtype.ext
    have hpair := calkinWilfPair_euclidDescentPosNum
      (posRat_num_natAbs_pos q) q.val.den_pos q.val.reduced
    simp only [calkinWilfEval_val, hpair]
    exact posRat_eq_natAbs_div_den q

@[simp]
theorem calkinWilfPosNumPosRatEquiv_apply (n : PosNum) :
    calkinWilfPosNumPosRatEquiv n = calkinWilfEval n := by
  rw [calkinWilfPosNumPosRatEquiv]; rfl

@[simp]
theorem calkinWilfPosNumPosRatEquiv_symm_apply (q : {q : ℚ // 0 < q}) :
    calkinWilfPosNumPosRatEquiv.symm q = euclidDescentPosNum q.val.num.natAbs q.val.den := by
  rw [calkinWilfPosNumPosRatEquiv]; rfl

/-- Explicit bijection between `List LRStep` and `{q : ℚ // 0 < q}` given by the Stern-Brocot
tree, obtained via path reversal from `calkinWilfPosNumPosRatEquiv`. -/
def sternBrocotPathPosRatEquiv : List LRStep ≃ {q : ℚ // 0 < q} where
  toFun := sternBrocotEval
  invFun q := (posNumToPath (calkinWilfPosNumPosRatEquiv.symm q)).reverse
  left_inv w := by
    dsimp only
    have h := Equiv.symm_apply_apply calkinWilfPosNumPosRatEquiv (pathToPosNum w.reverse)
    rw [calkinWilfPosNumPosRatEquiv_apply, ← sternBrocotEval_eq_calkinWilfEval_reverse] at h
    rw [h, posNumToPath_pathToPosNum, List.reverse_reverse]
  right_inv q := by
    dsimp only
    rw [sternBrocotEval_eq_calkinWilfEval_reverse, List.reverse_reverse,
      pathToPosNum_posNumToPath]
    exact Equiv.apply_symm_apply calkinWilfPosNumPosRatEquiv q

@[simp]
theorem sternBrocotPathPosRatEquiv_apply (w : List LRStep) :
    sternBrocotPathPosRatEquiv w = sternBrocotEval w := by
  rw [sternBrocotPathPosRatEquiv]; rfl

@[simp]
theorem sternBrocotPathPosRatEquiv_symm_apply (q : {q : ℚ // 0 < q}) :
    sternBrocotPathPosRatEquiv.symm q =
      (posNumToPath (calkinWilfPosNumPosRatEquiv.symm q)).reverse := by
  rw [sternBrocotPathPosRatEquiv]; rfl

/-! ### Section 4: Stern's Diatomic (`PaperLib.Nat.fusc`) Ratio and Newman's Recurrence -/

private theorem posNum_cast_bit0 (n : PosNum) : ((PosNum.bit0 n : PosNum) : ℕ) = 2 * (n : ℕ) := by
  have h := PosNum.bit_to_nat false n
  simpa [PosNum.bit, Nat.bit] using h

private theorem posNum_cast_bit1 (n : PosNum) :
    ((PosNum.bit1 n : PosNum) : ℕ) = 2 * (n : ℕ) + 1 := by
  have h := PosNum.bit_to_nat true n
  simpa [PosNum.bit, Nat.bit] using h

/-- The `n`-th Calkin-Wilf pair equals `(PaperLib.Nat.fusc n, PaperLib.Nat.fusc (n + 1))` in
Stern's diatomic sequence from `PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Basic`. -/
theorem calkinWilfPair_eq_fusc (n : PosNum) :
    calkinWilfPair n = (PaperLib.Nat.fusc (n : ℕ), PaperLib.Nat.fusc ((n : ℕ) + 1)) := by
  induction n with
  | one =>
    have h1 : ((PosNum.one : PosNum) : ℕ) = 1 := rfl
    rw [h1, calkinWilfPair_one, PaperLib.Nat.fusc_one, PaperLib.Nat.fusc_two]
  | bit0 n ih =>
    rw [calkinWilfPair_bit0, ih, posNum_cast_bit0, PaperLib.Nat.fusc_two_mul,
      PaperLib.Nat.fusc_two_mul_add_one]
  | bit1 n ih =>
    rw [calkinWilfPair_bit1, ih, posNum_cast_bit1, PaperLib.Nat.fusc_two_mul_add_one]
    have h2 : 2 * (n : ℕ) + 1 + 1 = 2 * ((n : ℕ) + 1) := by omega
    rw [h2, PaperLib.Nat.fusc_two_mul]

/-- The `n`-th Calkin-Wilf rational equals `PaperLib.Nat.fusc n / PaperLib.Nat.fusc (n + 1)`
in Stern's diatomic sequence. -/
theorem calkinWilfEval_eq_fusc_div (n : PosNum) :
    (calkinWilfEval n : ℚ) =
      (PaperLib.Nat.fusc (n : ℕ) : ℚ) / (PaperLib.Nat.fusc ((n : ℕ) + 1) : ℚ) := by
  rw [calkinWilfEval_val, calkinWilfPair_eq_fusc]

/-- Moshe Newman's loopless successor formula for the Calkin-Wilf enumeration:
if `x = calkinWilfEval n`, then `calkinWilfEval n.succ = (2 ⌊x⌋ + 1 - x)⁻¹`. -/
theorem newmanRecurrence_calkinWilf_nextRat (n : PosNum) :
    (calkinWilfEval n.succ : ℚ) =
      (2 * (⌊(calkinWilfEval n : ℚ)⌋ : ℚ) + 1 - (calkinWilfEval n : ℚ))⁻¹ := by
  induction n with
  | one =>
    change (calkinWilfEval (PosNum.bit0 PosNum.one) : ℚ) = _
    rw [calkinWilfEval_bit0, calkinWilfEval_one]
    norm_num
  | bit0 m _ =>
    change (calkinWilfEval (PosNum.bit1 m) : ℚ) = _
    rw [calkinWilfEval_bit1, calkinWilfEval_bit0]
    set y : ℚ := (calkinWilfEval m : ℚ)
    have hy : 0 < y := (calkinWilfEval m).property
    have hlt1 : y / (y + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hnonneg : (0 : ℚ) ≤ y / (y + 1) := by positivity
    have hfl : ⌊y / (y + 1)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hnonneg, hlt1⟩
    rw [hfl]
    have hy1 : y + 1 ≠ 0 := by linarith
    have h1 : (2 * ((0 : ℤ) : ℚ) + 1 - y / (y + 1)) = 1 / (y + 1) := by
      field_simp
      ring
    rw [h1]
    simp
  | bit1 m ih =>
    change (calkinWilfEval (PosNum.bit0 m.succ) : ℚ) = _
    rw [calkinWilfEval_bit0, calkinWilfEval_bit1]
    set y : ℚ := (calkinWilfEval m : ℚ)
    set y' : ℚ := (calkinWilfEval m.succ : ℚ)
    have hy' : 0 < y' := (calkinWilfEval m.succ).property
    have hfl : ⌊y + 1⌋ = ⌊y⌋ + 1 := Int.floor_add_one y
    have hdenom : 2 * (⌊y⌋ : ℚ) + 1 - y = y'⁻¹ := by
      have hinv := congrArg Inv.inv ih
      simpa [y, y', inv_inv] using hinv.symm
    rw [hfl]
    push_cast
    have hlin : 2 * ((⌊y⌋ : ℚ) + 1) + 1 - (y + 1) = (2 * (⌊y⌋ : ℚ) + 1 - y) + 1 := by ring
    rw [hlin, hdenom]
    have hy'0 : y' ≠ 0 := ne_of_gt hy'
    have hcomb : y'⁻¹ + 1 = (y' + 1) / y' := by
      field_simp
      ring
    rw [hcomb, inv_div]

/-! ### Section 5: Concrete Non-Degenerate Examples on Indices `1` through `7` -/

-- Explicit Calkin–Wilf values on `PosNum` indices `1` through `7`:
-- `1, 1/2, 2, 1/3, 3/2, 2/3, 3`.
example :
    (calkinWilfEval PosNum.one : ℚ) = 1 ∧
      (calkinWilfEval (PosNum.bit0 PosNum.one) : ℚ) = 1 / 2 ∧
      (calkinWilfEval (PosNum.bit1 PosNum.one) : ℚ) = 2 ∧
      (calkinWilfEval (PosNum.bit0 (PosNum.bit0 PosNum.one)) : ℚ) = 1 / 3 ∧
      (calkinWilfEval (PosNum.bit1 (PosNum.bit0 PosNum.one)) : ℚ) = 3 / 2 ∧
      (calkinWilfEval (PosNum.bit0 (PosNum.bit1 PosNum.one)) : ℚ) = 2 / 3 ∧
      (calkinWilfEval (PosNum.bit1 (PosNum.bit1 PosNum.one)) : ℚ) = 3 := by
  simp only [calkinWilfEval_val, calkinWilfPair_bit0, calkinWilfPair_bit1, calkinWilfPair_one]
  norm_num

-- Explicit Stern–Brocot values on paths of length at most `2`:
-- `[] ↦ 1`, `[L] ↦ 1/2`, `[R] ↦ 2`, `[L, L] ↦ 1/3`, `[L, R] ↦ 2/3`, `[R, L] ↦ 3/2`, `[R, R] ↦ 3`.
example :
    (sternBrocotEval [] : ℚ) = 1 ∧
      (sternBrocotEval [.L] : ℚ) = 1 / 2 ∧
      (sternBrocotEval [.R] : ℚ) = 2 ∧
      (sternBrocotEval [.L, .L] : ℚ) = 1 / 3 ∧
      (sternBrocotEval [.L, .R] : ℚ) = 2 / 3 ∧
      (sternBrocotEval [.R, .L] : ℚ) = 3 / 2 ∧
      (sternBrocotEval [.R, .R] : ℚ) = 3 := by
  simp only [sternBrocotEval_val, sternBrocotPair_cons_L, sternBrocotPair_cons_R,
    sternBrocotPair_nil]
  norm_num

-- Minimal non-palindromic witness of path-reversal duality: `[L, R]` evaluates to `3/2` in
-- Calkin–Wilf and `2/3` in Stern–Brocot, while `[R, L]` swaps the two values.
example :
    lrPathLt [.L, .R] [.R, .L] ∧
      (calkinWilfEval (pathToPosNum [.L, .R]) : ℚ) = 3 / 2 ∧
      (sternBrocotEval [.L, .R] : ℚ) = 2 / 3 ∧
      (calkinWilfEval (pathToPosNum [.R, .L]) : ℚ) = 2 / 3 ∧
      (sternBrocotEval [.R, .L] : ℚ) = 3 / 2 ∧
      calkinWilfEval (pathToPosNum [.L, .R]) = sternBrocotEval [.R, .L] ∧
      calkinWilfEval (pathToPosNum [.R, .L]) = sternBrocotEval [.L, .R] := by
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pathToPosNum, List.foldl_cons, List.foldl_nil, calkinWilfEval_val,
      calkinWilfPair_bit0, calkinWilfPair_bit1, calkinWilfPair_one]
    norm_num
  · simp only [sternBrocotEval_val, sternBrocotPair_cons_L, sternBrocotPair_cons_R,
      sternBrocotPair_nil]
    norm_num
  · simp only [pathToPosNum, List.foldl_cons, List.foldl_nil, calkinWilfEval_val,
      calkinWilfPair_bit0, calkinWilfPair_bit1, calkinWilfPair_one]
    norm_num
  · simp only [sternBrocotEval_val, sternBrocotPair_cons_L, sternBrocotPair_cons_R,
      sternBrocotPair_nil]
    norm_num
  · exact calkinWilfEval_pathToPosNum [.L, .R]
  · exact calkinWilfEval_pathToPosNum [.R, .L]

-- Concrete verification of Moshe Newman's successor recurrence across `n = 5` (`3/2 ↦ 2/3`)
-- and `n = 6` (`2/3 ↦ 3`).
example :
    (2 * (⌊(3 / 2 : ℚ)⌋ : ℚ) + 1 - (3 / 2 : ℚ))⁻¹ = 2 / 3 ∧
      (2 * (⌊(2 / 3 : ℚ)⌋ : ℚ) + 1 - (2 / 3 : ℚ))⁻¹ = 3 := by
  have h1 : (⌊(3 / 2 : ℚ)⌋ : ℤ) = 1 := by
    rw [Int.floor_eq_iff]
    norm_num
  have h2 : (⌊(2 / 3 : ℚ)⌋ : ℤ) = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [h1, h2]
  norm_num

end PaperLib.Data.Num.CalkinWilfSternBrocot

end
