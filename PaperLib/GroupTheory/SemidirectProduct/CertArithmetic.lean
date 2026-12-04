/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Computability.RE
public import PaperLib.Algebra.Polynomial.CoeffNorm
public import PaperLib.GroupTheory.SemidirectProduct.CompanionOrderBounds
public import PaperLib.LinearAlgebra.Matrix.KrylovCyclic

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding

/-!
# Computable Rational-Pair and Polynomial-List Arithmetic for Companion Certificates

This module defines `Primcodable` encodings of rational numbers (`QPair := ℤ × ℕ`), complex
rationals (`CQPair := QPair × QPair`), and integer polynomials (`PolyList := List ℤ`), together
with primitive-recursive arithmetic, evaluation, norm, Lipschitz, Lagrange, and nilpotent-reduction
bound operations and their exact semantic interpretations into `ℝ`, `ℂ`, and `Polynomial ℤ`.

## References

- G. Levitt and V. Metaftsis, *Rank of mapping tori and companion matrices*,
  Enseign. Math. (2) **58** (2012), no. 1–2, 189–203. DOI: `10.4171/LEM/58-1-9`.
-/

public section

namespace PaperLib.FreeByCyclic

open scoped _root_.Polynomial

section RationalPairArithmetic

/-- Rational number encoded as `(num, den)` with value `num / den` (valid when `1 ≤ den`). -/
abbrev QPair := ℤ × ℕ

/-- Complex rational number encoded as `(re, im)`. -/
abbrev CQPair := QPair × QPair

/-- Integer polynomial encoded as `[c₀, c₁, ..., c_d]` representing `∑ c_k X^k`. -/
abbrev PolyList := List ℤ

/-- Real value represented by a `QPair`. -/
@[expose] noncomputable def qVal (x : QPair) : ℝ := (x.1 : ℝ) / (x.2 : ℝ)

/-- Validity predicate for a `QPair`: denominator is positive. -/
@[expose] def qValid (x : QPair) : Prop := 1 ≤ x.2

/-- Complex value represented by a `CQPair`. -/
@[expose] noncomputable def cqVal (z : CQPair) : ℂ := ⟨qVal z.1, qVal z.2⟩

/-- Validity predicate for a `CQPair`. -/
@[expose] def cqValid (z : CQPair) : Prop := qValid z.1 ∧ qValid z.2

/-- Integer constant as a `QPair`. -/
@[expose] def qInt (a : ℤ) : QPair := (a, 1)

/-- Natural constant as a `QPair`. -/
@[expose] def qNat (n : ℕ) : QPair := (Int.ofNat n, 1)

/-- Negation on `QPair`. -/
@[expose] def qNeg (x : QPair) : QPair := (-x.1, x.2)

/-- Absolute value on `QPair`. -/
@[expose] def qAbs (x : QPair) : QPair := (Int.ofNat x.1.natAbs, x.2)

/-- Addition on `QPair`. -/
@[expose] def qAdd (x y : QPair) : QPair :=
  (x.1 * Int.ofNat y.2 + y.1 * Int.ofNat x.2, x.2 * y.2)

/-- Subtraction on `QPair`. -/
@[expose] def qSub (x y : QPair) : QPair := qAdd x (qNeg y)

/-- Multiplication on `QPair`. -/
@[expose] def qMul (x y : QPair) : QPair := (x.1 * y.1, x.2 * y.2)

/-- Division by a natural number `N` on `QPair`. -/
@[expose] def qDivN (x : QPair) (N : ℕ) : QPair := (x.1, x.2 * N)

/-- Natural power `b ^ k` defined by recursion. -/
def natPow (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => natPow b k * b

/-- Integer power `a ^ k` defined by recursion. -/
def intPow (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => intPow a k * a

/-- Power on `QPair`. -/
@[expose] def qPow (x : QPair) (k : ℕ) : QPair := (intPow x.1 k, natPow x.2 k)

/-- Exact rational equality on `QPair`. -/
@[expose] def qEq (x y : QPair) : Prop := x.1 * Int.ofNat y.2 = y.1 * Int.ofNat x.2

/-- Exact rational `≤` on `QPair`. -/
@[expose] def qLe (x y : QPair) : Prop := x.1 * Int.ofNat y.2 ≤ y.1 * Int.ofNat x.2

/-- Exact rational `<` on `QPair`. -/
@[expose] def qLt (x y : QPair) : Prop := x.1 * Int.ofNat y.2 < y.1 * Int.ofNat x.2

/-- Real `QPair` embedded into `CQPair`. -/
@[expose] def cqOfReal (x : QPair) : CQPair := (x, (0, 1))

/-- Integer constant embedded into `CQPair`. -/
@[expose] def cqOfInt (a : ℤ) : CQPair := (qInt a, (0, 1))

/-- Complex conjugation on `CQPair`. -/
@[expose] def cqConj (z : CQPair) : CQPair := (z.1, qNeg z.2)

/-- Addition on `CQPair`. -/
@[expose] def cqAdd (z w : CQPair) : CQPair := (qAdd z.1 w.1, qAdd z.2 w.2)

/-- Subtraction on `CQPair`. -/
@[expose] def cqSub (z w : CQPair) : CQPair := (qSub z.1 w.1, qSub z.2 w.2)

/-- Multiplication on `CQPair`. -/
@[expose] def cqMul (z w : CQPair) : CQPair :=
  (qSub (qMul z.1 w.1) (qMul z.2 w.2), qAdd (qMul z.1 w.2) (qMul z.2 w.1))

/-- Squared Euclidean norm on `CQPair`. -/
@[expose] def cqNormSq (z : CQPair) : QPair := qAdd (qMul z.1 z.1) (qMul z.2 z.2)

theorem natPow_eq (b k : ℕ) : natPow b k = b ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [natPow, ih, pow_succ]

theorem intPow_eq (a : ℤ) (k : ℕ) : intPow a k = a ^ k := by
  induction k with
  | zero => simp [intPow]
  | succ k ih => simp [intPow, ih, pow_succ]

theorem qValid_qInt (a : ℤ) : qValid (qInt a) := le_rfl

theorem qValid_qNat (n : ℕ) : qValid (qNat n) := le_rfl

theorem qValid_qNeg {x : QPair} (hx : qValid x) : qValid (qNeg x) := hx

theorem qValid_qAbs {x : QPair} (hx : qValid x) : qValid (qAbs x) := hx

theorem qValid_qAdd {x y : QPair} (hx : qValid x) (hy : qValid y) : qValid (qAdd x y) :=
  Nat.mul_pos hx hy

theorem qValid_qSub {x y : QPair} (hx : qValid x) (hy : qValid y) : qValid (qSub x y) :=
  Nat.mul_pos hx hy

theorem qValid_qMul {x y : QPair} (hx : qValid x) (hy : qValid y) : qValid (qMul x y) :=
  Nat.mul_pos hx hy

theorem qValid_qDivN {x : QPair} {N : ℕ} (hx : qValid x) (hN : 1 ≤ N) : qValid (qDivN x N) :=
  Nat.mul_pos hx hN

theorem qValid_qPow {x : QPair} (hx : qValid x) (k : ℕ) : qValid (qPow x k) := by
  simp only [qValid, qPow, natPow_eq]
  exact Nat.one_le_pow k x.2 hx

theorem cqValid_cqOfReal {x : QPair} (hx : qValid x) : cqValid (cqOfReal x) := ⟨hx, le_rfl⟩

theorem cqValid_cqOfInt (a : ℤ) : cqValid (cqOfInt a) := ⟨le_rfl, le_rfl⟩

theorem cqValid_cqConj {z : CQPair} (hz : cqValid z) : cqValid (cqConj z) := ⟨hz.1, hz.2⟩

theorem cqValid_cqAdd {z w : CQPair} (hz : cqValid z) (hw : cqValid w) : cqValid (cqAdd z w) :=
  ⟨qValid_qAdd hz.1 hw.1, qValid_qAdd hz.2 hw.2⟩

theorem cqValid_cqSub {z w : CQPair} (hz : cqValid z) (hw : cqValid w) : cqValid (cqSub z w) :=
  ⟨qValid_qSub hz.1 hw.1, qValid_qSub hz.2 hw.2⟩

theorem cqValid_cqMul {z w : CQPair} (hz : cqValid z) (hw : cqValid w) : cqValid (cqMul z w) :=
  ⟨qValid_qSub (qValid_qMul hz.1 hw.1) (qValid_qMul hz.2 hw.2),
    qValid_qAdd (qValid_qMul hz.1 hw.2) (qValid_qMul hz.2 hw.1)⟩

theorem qValid_cqNormSq {z : CQPair} (hz : cqValid z) : qValid (cqNormSq z) :=
  qValid_qAdd (qValid_qMul hz.1 hz.1) (qValid_qMul hz.2 hz.2)

theorem qVal_qInt (a : ℤ) : qVal (qInt a) = (a : ℝ) := by simp [qVal, qInt]

theorem qVal_qNat (n : ℕ) : qVal (qNat n) = (n : ℝ) := by simp [qVal, qNat]

theorem qVal_qNeg (x : QPair) : qVal (qNeg x) = -qVal x := by
  simp [qVal, qNeg, neg_div]

theorem qVal_qAbs (x : QPair) : qVal (qAbs x) = |qVal x| := by
  simp only [qVal, qAbs, Int.ofNat_eq_natCast, Int.cast_natCast, abs_div, Nat.abs_cast]
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

theorem qVal_qAdd {x y : QPair} (hx : qValid x) (hy : qValid y) :
    qVal (qAdd x y) = qVal x + qVal y := by
  have hx0 : (x.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hx)
  have hy0 : (y.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hy)
  simp only [qVal, qAdd, Int.ofNat_eq_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul]
  field_simp [hx0, hy0]

theorem qVal_qSub {x y : QPair} (hx : qValid x) (hy : qValid y) :
    qVal (qSub x y) = qVal x - qVal y := by
  rw [qSub, qVal_qAdd hx (qValid_qNeg hy), qVal_qNeg, sub_eq_add_neg]

theorem qVal_qMul (x y : QPair) : qVal (qMul x y) = qVal x * qVal y := by
  simp only [qVal, qMul, Int.cast_mul, Nat.cast_mul]
  ring

theorem qVal_qDivN (x : QPair) (N : ℕ) : qVal (qDivN x N) = qVal x / (N : ℝ) := by
  simp only [qVal, qDivN, Nat.cast_mul]
  rw [div_div]

theorem qVal_qPow (x : QPair) (k : ℕ) : qVal (qPow x k) = (qVal x) ^ k := by
  simp only [qVal, qPow, intPow_eq, natPow_eq, Int.cast_pow, Nat.cast_pow, div_pow]

theorem qEq_iff {x y : QPair} (hx : qValid x) (hy : qValid y) :
    qEq x y ↔ qVal x = qVal y := by
  have hx0 : (0 : ℝ) < (x.2 : ℝ) := Nat.cast_pos.mpr hx
  have hy0 : (0 : ℝ) < (y.2 : ℝ) := Nat.cast_pos.mpr hy
  simp only [qEq, qVal, Int.ofNat_eq_natCast, div_eq_div_iff hx0.ne' hy0.ne']
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem qLe_iff {x y : QPair} (hx : qValid x) (hy : qValid y) :
    qLe x y ↔ qVal x ≤ qVal y := by
  have hx0 : (0 : ℝ) < (x.2 : ℝ) := Nat.cast_pos.mpr hx
  have hy0 : (0 : ℝ) < (y.2 : ℝ) := Nat.cast_pos.mpr hy
  simp only [qLe, qVal, Int.ofNat_eq_natCast, div_le_div_iff₀ hx0 hy0]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem qLt_iff {x y : QPair} (hx : qValid x) (hy : qValid y) :
    qLt x y ↔ qVal x < qVal y := by
  have hx0 : (0 : ℝ) < (x.2 : ℝ) := Nat.cast_pos.mpr hx
  have hy0 : (0 : ℝ) < (y.2 : ℝ) := Nat.cast_pos.mpr hy
  simp only [qLt, qVal, Int.ofNat_eq_natCast, div_lt_div_iff₀ hx0 hy0]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem cqVal_cqOfReal (x : QPair) : cqVal (cqOfReal x) = (qVal x : ℂ) := by
  apply Complex.ext <;> simp [cqVal, cqOfReal, qVal]

theorem cqVal_cqOfInt (a : ℤ) : cqVal (cqOfInt a) = (a : ℂ) := by
  apply Complex.ext <;> simp [cqVal, cqOfInt, qVal, qInt]

theorem cqVal_cqConj (z : CQPair) : cqVal (cqConj z) = star (cqVal z) := by
  apply Complex.ext <;> simp [cqVal, cqConj, qVal_qNeg]

theorem cqVal_cqAdd {z w : CQPair} (hz : cqValid z) (hw : cqValid w) :
    cqVal (cqAdd z w) = cqVal z + cqVal w := by
  apply Complex.ext <;> simp [cqVal, cqAdd, qVal_qAdd hz.1 hw.1, qVal_qAdd hz.2 hw.2]

theorem cqVal_cqSub {z w : CQPair} (hz : cqValid z) (hw : cqValid w) :
    cqVal (cqSub z w) = cqVal z - cqVal w := by
  apply Complex.ext <;> simp [cqVal, cqSub, qVal_qSub hz.1 hw.1, qVal_qSub hz.2 hw.2]

theorem cqVal_cqMul {z w : CQPair} (hz : cqValid z) (hw : cqValid w) :
    cqVal (cqMul z w) = cqVal z * cqVal w := by
  apply Complex.ext
  · simp [cqVal, cqMul, qVal_qSub (qValid_qMul hz.1 hw.1) (qValid_qMul hz.2 hw.2), qVal_qMul]
  · simp [cqVal, cqMul, qVal_qAdd (qValid_qMul hz.1 hw.2) (qValid_qMul hz.2 hw.1), qVal_qMul]

theorem qVal_cqNormSq {z : CQPair} (hz : cqValid z) :
    qVal (cqNormSq z) = ‖cqVal z‖ ^ 2 := by
  rw [cqNormSq, qVal_qAdd (qValid_qMul hz.1 hz.1) (qValid_qMul hz.2 hz.2),
    qVal_qMul, qVal_qMul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rfl

-- Primrec lemmas for rational pair arithmetic

/-- Primrec / computability lemma `primrec_natMax`. -/
theorem primrec_natMax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  Primrec₂.mk <| (Primrec.ite Primrec.nat_le Primrec.snd Primrec.fst).of_eq fun p ↦ by
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]

private lemma primrecPred_int_nonneg : PrimrecPred fun z : ℤ ↦ 0 ≤ z :=
  (Primrec.eq.comp
    (Computability.primrec_int_ofNat.comp Computability.primrec_int_natAbs) Primrec.id).of_eq
    fun z ↦ by
      simp only [Int.ofNat_eq_natCast, id_eq]
      constructor
      · intro h; rw [← h]; exact Nat.cast_nonneg _
      · intro h; exact Int.natAbs_of_nonneg h

private lemma primrecRel_int_le : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) :=
  (primrecPred_int_nonneg.comp
    (Computability.primrec_int_sub.comp Primrec.snd Primrec.fst)).primrecRel.of_eq
    fun _ _ ↦ sub_nonneg

private lemma primrecRel_int_lt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) :=
  (primrecRel_int_le.comp Primrec.snd Primrec.fst).not.primrecRel.of_eq
    fun _ _ ↦ not_le

/-- Primrec / computability lemma `primrec_natPow`. -/
theorem primrec_natPow : Primrec₂ natPow := by
  have hstep : Primrec₂ fun (b : ℕ) (q : ℕ × ℕ) ↦ q.2 * b :=
    Primrec₂.mk <| Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  have hrec := Primrec.nat_rec (Primrec.const (α := ℕ) 1) hstep
  exact hrec.of_eq fun b k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => simp only [natPow]; rw [← ih]

/-- Primrec / computability lemma `primrec_intPow`. -/
theorem primrec_intPow : Primrec₂ intPow := by
  have hstep : Primrec₂ fun (a : ℤ) (q : ℕ × ℤ) ↦ q.2 * a :=
    Primrec₂.mk <| Computability.primrec_int_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  have hrec := Primrec.nat_rec (Primrec.const (α := ℤ) (1 : ℤ)) hstep
  exact hrec.of_eq fun a k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => simp only [intPow]; rw [← ih]

/-- Primrec / computability lemma `primrec_qInt`. -/
theorem primrec_qInt : Primrec qInt :=
  Primrec.pair Primrec.id (Primrec.const 1)

/-- Primrec / computability lemma `primrec_qNat`. -/
theorem primrec_qNat : Primrec qNat :=
  Primrec.pair Computability.primrec_int_ofNat (Primrec.const 1)

/-- Primrec / computability lemma `primrec_qNeg`. -/
theorem primrec_qNeg : Primrec qNeg :=
  Primrec.pair (Computability.primrec_int_neg.comp Primrec.fst) Primrec.snd

/-- Primrec / computability lemma `primrec_qAbs`. -/
theorem primrec_qAbs : Primrec qAbs :=
  Primrec.pair
    (Computability.primrec_int_ofNat.comp (Computability.primrec_int_natAbs.comp Primrec.fst))
    Primrec.snd

/-- Primrec / computability lemma `primrec_qAdd`. -/
theorem primrec_qAdd : Primrec₂ qAdd :=
  Primrec₂.mk <| Primrec.pair
    (Computability.primrec_int_add.comp
      (Computability.primrec_int_mul.comp
        (Primrec.fst.comp Primrec.fst)
        (Computability.primrec_int_ofNat.comp (Primrec.snd.comp Primrec.snd)))
      (Computability.primrec_int_mul.comp
        (Primrec.fst.comp Primrec.snd)
        (Computability.primrec_int_ofNat.comp (Primrec.snd.comp Primrec.fst))))
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

/-- Primrec / computability lemma `primrec_qSub`. -/
theorem primrec_qSub : Primrec₂ qSub :=
  Primrec₂.mk <| primrec_qAdd.comp Primrec.fst (primrec_qNeg.comp Primrec.snd)

/-- Primrec / computability lemma `primrec_qMul`. -/
theorem primrec_qMul : Primrec₂ qMul :=
  Primrec₂.mk <| Primrec.pair
    (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

/-- Primrec / computability lemma `primrec_qDivN`. -/
theorem primrec_qDivN : Primrec₂ qDivN :=
  Primrec₂.mk <| Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

/-- Primrec / computability lemma `primrec_qPow`. -/
theorem primrec_qPow : Primrec₂ qPow :=
  Primrec₂.mk <| Primrec.pair
    (primrec_intPow.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (primrec_natPow.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

/-- Primrec / computability lemma `primrecPred_qValid`. -/
theorem primrecPred_qValid : PrimrecPred qValid :=
  Primrec.nat_le.comp (Primrec.const 1) Primrec.snd

/-- Primrec / computability lemma `primrecRel_qEq`. -/
theorem primrecRel_qEq : PrimrecRel qEq :=
  (Primrec.eq.comp
    (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
      (Computability.primrec_int_ofNat.comp (Primrec.snd.comp Primrec.snd)))
    (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (Computability.primrec_int_ofNat.comp (Primrec.snd.comp Primrec.fst)))).primrecRel

/-- Primrec / computability lemma `primrecRel_qLe`. -/
theorem primrecRel_qLe : PrimrecRel qLe :=
  (primrecRel_int_le.comp
    (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
      (Computability.primrec_int_ofNat.comp (Primrec.snd.comp Primrec.snd)))
    (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (Computability.primrec_int_ofNat.comp (Primrec.snd.comp Primrec.fst)))).primrecRel

/-- Primrec / computability lemma `primrecRel_qLt`. -/
theorem primrecRel_qLt : PrimrecRel qLt :=
  (primrecRel_int_lt.comp
    (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
      (Computability.primrec_int_ofNat.comp (Primrec.snd.comp Primrec.snd)))
    (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (Computability.primrec_int_ofNat.comp (Primrec.snd.comp Primrec.fst)))).primrecRel

/-- Primrec / computability lemma `primrecPred_cqValid`. -/
theorem primrecPred_cqValid : PrimrecPred cqValid :=
  (primrecPred_qValid.comp Primrec.fst).and (primrecPred_qValid.comp Primrec.snd)

/-- Primrec / computability lemma `primrec_cqOfReal`. -/
theorem primrec_cqOfReal : Primrec cqOfReal :=
  Primrec.pair Primrec.id (Primrec.const ((0 : ℤ), (1 : ℕ)))

/-- Primrec / computability lemma `primrec_cqOfInt`. -/
theorem primrec_cqOfInt : Primrec cqOfInt :=
  Primrec.pair primrec_qInt (Primrec.const ((0 : ℤ), (1 : ℕ)))

/-- Primrec / computability lemma `primrec_cqConj`. -/
theorem primrec_cqConj : Primrec cqConj :=
  Primrec.pair Primrec.fst (primrec_qNeg.comp Primrec.snd)

/-- Primrec / computability lemma `primrec_cqAdd`. -/
theorem primrec_cqAdd : Primrec₂ cqAdd :=
  Primrec₂.mk <| Primrec.pair
    (primrec_qAdd.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (primrec_qAdd.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

/-- Primrec / computability lemma `primrec_cqSub`. -/
theorem primrec_cqSub : Primrec₂ cqSub :=
  Primrec₂.mk <| Primrec.pair
    (primrec_qSub.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (primrec_qSub.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

/-- Primrec / computability lemma `primrec_cqMul`. -/
theorem primrec_cqMul : Primrec₂ cqMul :=
  Primrec₂.mk <| Primrec.pair
    (primrec_qSub.comp
      (primrec_qMul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (primrec_qMul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
    (primrec_qAdd.comp
      (primrec_qMul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (primrec_qMul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))

/-- Primrec / computability lemma `primrec_cqNormSq`. -/
theorem primrec_cqNormSq : Primrec cqNormSq :=
  primrec_qAdd.comp (primrec_qMul.comp Primrec.fst Primrec.fst)
    (primrec_qMul.comp Primrec.snd Primrec.snd)

end RationalPairArithmetic

section PolyListOps

/-- Semantic interpretation of a coefficient list `PolyList` as an element of `Polynomial ℤ`. -/
@[expose] noncomputable def toPoly : PolyList → Polynomial ℤ
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * toPoly as

/-- Coefficient list of a `Polynomial ℤ` up to its `natDegree` (or empty if `0`). -/
@[expose] noncomputable def ofPoly (p : Polynomial ℤ) : PolyList :=
  if p = 0 then [] else (List.range (p.natDegree + 1)).map p.coeff

theorem toPoly_coeff : ∀ (l : PolyList) (k : ℕ), (toPoly l).coeff k = l.getD k 0
  | [], k => by simp [toPoly]
  | a :: as, 0 => by simp [toPoly]
  | a :: as, k + 1 => by
      rw [toPoly, Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero k),
        zero_add, Polynomial.coeff_X_mul, toPoly_coeff]
      rfl

theorem toPoly_ofPoly (p : Polynomial ℤ) : toPoly (ofPoly p) = p := by
  ext k
  rw [toPoly_coeff]
  by_cases hp : p = 0
  · simp [ofPoly, hp]
  · simp only [ofPoly, hp, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hk : k < p.natDegree + 1
    · rw [List.getElem?_range hk]; rfl
    · rw [List.getElem?_eq_none (by simp; omega)]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem ofPoly_monic_length {p : Polynomial ℤ} (hp : p.Monic) :
    (ofPoly p).length = p.natDegree + 1 ∧ (ofPoly p).getD p.natDegree 0 = 1 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  simp only [ofPoly, hp0, ↓reduceIte, List.length_map, List.length_range,
    List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show p.natDegree < p.natDegree + 1 by omega), Option.map_some,
    Option.getD_some, Polynomial.coeff_natDegree, hp.leadingCoeff, and_self]

theorem toPoly_natDegree_le (l : PolyList) : (toPoly l).natDegree ≤ l.length := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [toPoly_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem toPoly_monic_of_last {l : PolyList} (hpos : 1 ≤ l.length)
    (hlast : l.getD (l.length - 1) 0 = 1) :
    (toPoly l).Monic ∧ (toPoly l).natDegree = l.length - 1 := by
  have hdeg : (toPoly l).natDegree = l.length - 1 := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [toPoly_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [toPoly_coeff, hlast]
      exact one_ne_zero
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, toPoly_coeff, hlast]

/-- List addition of polynomials. -/
def polyAddL (p q : PolyList) : PolyList :=
  (List.range (max p.length q.length)).map fun k ↦ p.getD k 0 + q.getD k 0

/-- List multiplication of polynomials. -/
def polyMulL (p q : PolyList) : PolyList :=
  (List.range (p.length + q.length)).map fun k ↦
    (List.range (k + 1)).foldl (fun acc i ↦ acc + p.getD i 0 * q.getD (k - i) 0) 0

/-- List power of a polynomial. -/
def polyPowL (p : PolyList) : ℕ → PolyList
  | 0 => [1]
  | k + 1 => polyMulL (polyPowL p k) p

/-- List derivative of a polynomial. -/
def polyDerivL (p : PolyList) : PolyList :=
  (List.range (p.length - 1)).map fun k ↦ Int.ofNat (k + 1) * p.getD (k + 1) 0

/-- List product of polynomials. -/
def polyProdL (ps : List PolyList) : PolyList := ps.foldl polyMulL [1]

/-- Semantic polynomial equality on coefficient lists (ignoring trailing zeros). -/
def polyEqL (p q : PolyList) : Prop :=
  ∀ k ∈ List.range (max p.length q.length), p.getD k 0 = q.getD k 0

/-- Horner evaluation of a `PolyList` at an integer. -/
def polyEvalZ (p : PolyList) (x : ℤ) : ℤ :=
  p.reverse.foldl (fun acc a ↦ a + x * acc) 0

/-- Horner evaluation of a `PolyList` at a `CQPair`. -/
def polyEvalCQ (p : PolyList) (z : CQPair) : CQPair :=
  p.reverse.foldl (fun acc a ↦ cqAdd (cqOfInt a) (cqMul z acc)) (cqOfInt 0)

/-- Maximum absolute coefficient of a `PolyList`. -/
def polyNormInfL (p : PolyList) : ℕ := p.foldl (fun acc a ↦ max acc a.natAbs) 0

/-- Sum of absolute coefficients of a `PolyList`. -/
def polyNormOneL (p : PolyList) : ℕ := p.foldl (fun acc a ↦ acc + a.natAbs) 0

/-- Computable Lipschitz constant for `u` on the disk `‖z‖ ≤ R`. -/
def polyLipBoundL (u : PolyList) (R : ℕ) : ℕ :=
  (List.range u.length).foldl (fun acc k ↦ acc + k * (u.getD k 0).natAbs * natPow R (k - 1)) 0

/-- Sign `(-1) ^ n` as an integer. -/
@[expose] def signPow (n : ℕ) : ℤ := intPow (-1) n

/-- Maximum absolute entry of a list-encoded integer matrix. -/
@[expose] def matNormInfL (L : List (List ℤ)) : ℕ :=
  L.foldl (fun acc row ↦ max acc (polyNormInfL row)) 0

/-- Maximum element of a list of natural numbers (with floor `1`). -/
@[expose] def listMaxNat (xs : List ℕ) : ℕ := xs.foldl max 1

/-- Computable upper bound for `lagrangeBound`. -/
def lagrangeBoundL (fRed b : PolyList) (B_root : ℕ) : ℕ :=
  let R := 1 + polyNormInfL fRed
  fRed.length * B_root * (polyNormOneL b * natPow R b.length) *
    (polyNormOneL fRed * natPow R fRed.length)

/-- Computable upper bound for `nilpotentStepBound`. -/
def nilpotentStepBoundL (fRed : PolyList) (M B₀ : ℕ) : ℕ → ℕ
  | 0 => B₀
  | k + 1 => nilpotentStepBoundL fRed M B₀ k + polyNormOneL (polyPowL fRed (k + 1)) * M

/-- Computable upper bound for `nilpotentBound`. -/
def nilpotentBoundL (f fRed : PolyList) (e M B₀ : ℕ) : ℕ :=
  nilpotentStepBoundL fRed M B₀ (e - 1) * natPow (1 + polyNormInfL f) (e * fRed.length + 1)

theorem toPoly_polyAddL (p q : PolyList) : toPoly (polyAddL p q) = toPoly p + toPoly q := by
  ext k
  rw [Polynomial.coeff_add, toPoly_coeff, toPoly_coeff, toPoly_coeff]
  simp only [polyAddL, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < max p.length q.length
  · rw [List.getElem?_range hk]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, Option.getD_none]
    have hp : p.length ≤ k := (le_max_left _ _).trans (Nat.le_of_not_lt hk)
    have hq : q.length ≤ k := (le_max_right _ _).trans (Nat.le_of_not_lt hk)
    rw [List.getElem?_eq_none hp, List.getElem?_eq_none hq]
    simp

private lemma list_map_range_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

/-- Primrec / computability lemma `foldl_add_nat_eq_sum`. -/
theorem foldl_add_nat_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

theorem toPoly_polyMulL (p q : PolyList) : toPoly (polyMulL p q) = toPoly p * toPoly q := by
  ext k
  rw [toPoly_coeff, Polynomial.coeff_mul]
  have hsum_anti :
      ∑ x ∈ Finset.antidiagonal k, (toPoly p).coeff x.1 * (toPoly q).coeff x.2 =
        ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (toPoly p).coeff i * (toPoly q).coeff j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toPoly_coeff, toPoly_coeff]
  rw [hsum_anti]
  simp only [polyMulL, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < p.length + q.length
  · rw [List.getElem?_range hk]
    simp only [Option.map_some, Option.getD_some]
    rw [foldl_add_eq_sum, zero_add]
    exact list_map_range_sum (k + 1) (fun i ↦ p.getD i 0 * q.getD (k - i) 0)
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, Option.getD_none]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hp : i < p.length
    · have hq : q.length ≤ k - i := by omega
      simp [List.getElem?_eq_none hq]
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hp)]

theorem toPoly_polyPowL (p : PolyList) (k : ℕ) : toPoly (polyPowL p k) = (toPoly p) ^ k := by
  induction k with
  | zero => simp [polyPowL, toPoly]
  | succ k ih => rw [polyPowL, toPoly_polyMulL, ih, pow_succ]

theorem toPoly_polyDerivL (p : PolyList) :
    toPoly (polyDerivL p) = Polynomial.derivative (toPoly p) := by
  ext k
  rw [toPoly_coeff, Polynomial.coeff_derivative, toPoly_coeff]
  simp only [polyDerivL, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < p.length - 1
  · rw [List.getElem?_range hk]
    simp only [Option.map_some, Option.getD_some, Int.ofNat_eq_natCast]
    push_cast; ring
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, Option.getD_none]
    have hge : p.length ≤ k + 1 := by omega
    rw [List.getElem?_eq_none hge]
    simp

theorem toPoly_polyProdL (ps : List PolyList) :
    toPoly (polyProdL ps) = (ps.map toPoly).prod := by
  have haux : ∀ (l : List PolyList) (init : PolyList),
      toPoly (l.foldl polyMulL init) = toPoly init * (l.map toPoly).prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons p ps ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, toPoly_polyMulL, mul_assoc]
  simpa [polyProdL, toPoly] using haux ps [1]

theorem polyEqL_iff (p q : PolyList) : polyEqL p q ↔ toPoly p = toPoly q := by
  constructor
  · intro h
    ext k
    rw [toPoly_coeff, toPoly_coeff]
    by_cases hk : k < max p.length q.length
    · exact h k (List.mem_range.mpr hk)
    · have hp : p.length ≤ k := (le_max_left _ _).trans (Nat.le_of_not_lt hk)
      have hq : q.length ≤ k := (le_max_right _ _).trans (Nat.le_of_not_lt hk)
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp, List.getElem?_eq_none hq]
  · intro h k _
    have hk := congrArg (fun P : Polynomial ℤ ↦ P.coeff k) h
    simpa [toPoly_coeff] using hk

theorem polyEvalZ_eq (p : PolyList) (x : ℤ) : polyEvalZ p x = Polynomial.eval x (toPoly p) := by
  induction p with
  | nil => simp [polyEvalZ, toPoly]
  | cons a as ih =>
    simp only [polyEvalZ, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toPoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    rw [← ih]
    rfl

theorem cqValid_polyEvalCQ (p : PolyList) {z : CQPair} (hz : cqValid z) :
    cqValid (polyEvalCQ p z) := by
  induction p with
  | nil => exact cqValid_cqOfInt 0
  | cons a as ih =>
    simp only [polyEvalCQ, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact cqValid_cqAdd (cqValid_cqOfInt a) (cqValid_cqMul hz ih)

theorem cqVal_polyEvalCQ (p : PolyList) {z : CQPair} (hz : cqValid z) :
    cqVal (polyEvalCQ p z) = Polynomial.eval (cqVal z) ((toPoly p).map (Int.castRingHom ℂ)) := by
  induction p with
  | nil => simp [polyEvalCQ, toPoly, cqVal_cqOfInt]
  | cons a as ih =>
    have hval_tail : cqValid (polyEvalCQ as z) := cqValid_polyEvalCQ as hz
    simp only [polyEvalCQ, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toPoly, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Int.coe_castRingHom]
    change cqVal (cqAdd (cqOfInt a) (cqMul z (polyEvalCQ as z))) = _
    rw [cqVal_cqAdd (cqValid_cqOfInt a) (cqValid_cqMul hz hval_tail),
      cqVal_cqOfInt, cqVal_cqMul hz hval_tail, ih]

private lemma foldl_max_natAbs_ge (l : List ℤ) (init : ℕ) :
    init ≤ l.foldl (fun acc a ↦ max acc a.natAbs) init ∧
      ∀ a ∈ l, a.natAbs ≤ l.foldl (fun acc a ↦ max acc a.natAbs) init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max init x.natAbs)
    refine ⟨(le_max_left _ _).trans h1, ?_⟩
    rintro a (rfl | ha)
    · exact (le_max_right _ _).trans h1
    · exact h2 a ha

private lemma foldl_max_natAbs_le (l : List ℤ) (init B : ℕ) (hi : init ≤ B)
    (hl : ∀ a ∈ l, a.natAbs ≤ B) :
    l.foldl (fun acc a ↦ max acc a.natAbs) init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max init x.natAbs) (max_le hi (hl x (by simp))) (fun a ha ↦ hl a (by simp [ha]))

theorem polyNormInfL_eq (p : PolyList) :
    polyNormInfL p = PaperLib.Polynomial.polyNormInf (toPoly p) := by
  refine le_antisymm ?_ ?_
  · refine foldl_max_natAbs_le p 0 (PaperLib.Polynomial.polyNormInf (toPoly p)) (Nat.zero_le _)
      fun a ha ↦ ?_
    rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
    have hcoeff : (toPoly p).coeff k = p[k] := by
      rw [toPoly_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    rw [← hcoeff]
    exact PaperLib.Polynomial.natAbs_coeff_le_polyNormInf (toPoly p) k
  · refine PaperLib.Polynomial.polyNormInf_le_iff.mpr fun k ↦ ?_
    rw [toPoly_coeff]
    by_cases hk : k < p.length
    · have hget : p.getD k 0 = p[k] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
      rw [hget]
      exact (foldl_max_natAbs_ge p 0).2 p[k] (List.getElem_mem _)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
      simp

theorem polyNormOneL_eq (p : PolyList) :
    polyNormOneL p = PaperLib.Polynomial.polyNormOne (toPoly p) := by
  rw [polyNormOneL, foldl_add_nat_eq_sum, zero_add]
  have h1 : (p.map Int.natAbs).sum = ∑ k ∈ Finset.range p.length, (p.getD k 0).natAbs := by
    rw [← list_map_range_sum]
    congr 1
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    have hk : k < p.length := by simpa using hk₁
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rw [h1, PaperLib.Polynomial.polyNormOne_def]
  symm
  refine (Finset.sum_subset (fun k hk ↦ ?_) (fun k _ hnot ↦ ?_)).trans
    (Finset.sum_congr rfl fun k _ ↦ by rw [toPoly_coeff])
  · refine Finset.mem_range.mpr ?_
    by_contra hge
    have h0 : (toPoly p).coeff k = 0 := by
      rw [toPoly_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    exact Polynomial.mem_support_iff.mp hk h0
  · simp [Polynomial.notMem_support_iff.mp hnot]

theorem norm_eval_sub_le_lip (u : PolyList) {R : ℕ} (hR : 1 ≤ R) {z c : ℂ}
    (hz : ‖z‖ ≤ (R : ℝ)) (hc : ‖c‖ ≤ (R : ℝ)) :
    ‖Polynomial.eval z ((toPoly u).map (Int.castRingHom ℂ)) -
      Polynomial.eval c ((toPoly u).map (Int.castRingHom ℂ))‖ ≤
      (polyLipBoundL u R : ℝ) * ‖z - c‖ := by
  have hsum_eval : ∀ w : ℂ,
      Polynomial.eval w ((toPoly u).map (Int.castRingHom ℂ)) =
        ∑ k ∈ Finset.range u.length, ((u.getD k 0 : ℤ) : ℂ) * w ^ k := fun w ↦ by
    by_cases h0 : u.length = 0
    · have hu : u = [] := List.eq_nil_of_length_eq_zero h0
      subst hu; simp [toPoly]
    · rw [Polynomial.eval_eq_sum_range' (n := u.length)]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coeff_map, toPoly_coeff]; rfl
      · have h1 : ((toPoly u).map (Int.castRingHom ℂ)).natDegree ≤ (toPoly u).natDegree :=
          Polynomial.natDegree_map_le
        refine lt_of_le_of_lt h1 ?_
        have hlt : ∀ k ≥ u.length, (toPoly u).coeff k = 0 := fun k hk ↦ by
          rw [toPoly_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]; rfl
        by_cases hp0 : toPoly u = 0
        · rw [hp0, Polynomial.natDegree_zero]; omega
        · exact lt_of_not_ge fun hge ↦ Polynomial.leadingCoeff_ne_zero.mpr hp0 (hlt _ hge)
  rw [hsum_eval z, hsum_eval c, ← Finset.sum_sub_distrib]
  have hpow_lip : ∀ k : ℕ, ‖z ^ k - c ^ k‖ ≤ (k : ℝ) * (R : ℝ) ^ (k - 1) * ‖z - c‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : z ^ (k + 1) - c ^ (k + 1) = (z - c) * z ^ k + c * (z ^ k - c ^ k) := by ring
      rw [hsplit]
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      calc ‖(z - c) * z ^ k + c * (z ^ k - c ^ k)‖
          ≤ ‖(z - c) * z ^ k‖ + ‖c * (z ^ k - c ^ k)‖ := norm_add_le _ _
        _ = ‖z - c‖ * ‖z‖ ^ k + ‖c‖ * ‖z ^ k - c ^ k‖ := by simp [norm_pow]
        _ ≤ ‖z - c‖ * (R : ℝ) ^ k + (R : ℝ) * ((k : ℝ) * (R : ℝ) ^ (k - 1) * ‖z - c‖) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg _))
              (mul_le_mul hc ih (norm_nonneg _) (by positivity))
        _ ≤ ‖z - c‖ * (R : ℝ) ^ k + (k : ℝ) * (R : ℝ) ^ k * ‖z - c‖ := by
            refine add_le_add le_rfl ?_
            cases k with
            | zero => simp
            | succ m =>
              simp only [Nat.add_sub_cancel, pow_succ]
              have : (R : ℝ) * (((m + 1 : ℕ) : ℝ) * (R : ℝ) ^ m * ‖z - c‖) =
                  ((m + 1 : ℕ) : ℝ) * ((R : ℝ) ^ m * (R : ℝ)) * ‖z - c‖ := by ring
              rw [this]
        _ = ((k + 1 : ℕ) : ℝ) * (R : ℝ) ^ k * ‖z - c‖ := by push_cast; ring
  have hlip_eq : (polyLipBoundL u R : ℝ) =
      ∑ k ∈ Finset.range u.length,
        (k : ℝ) * ((u.getD k 0).natAbs : ℝ) * (R : ℝ) ^ (k - 1) := by
    rw [polyLipBoundL, foldl_add_nat_eq_sum, zero_add, list_map_range_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [natPow_eq]; push_cast; rfl
  rw [hlip_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← mul_sub, norm_mul, Complex.norm_intCast]
  have habs : |(u.getD k 0 : ℝ)| = ((u.getD k 0).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs]
  calc ((u.getD k 0).natAbs : ℝ) * ‖z ^ k - c ^ k‖
      ≤ ((u.getD k 0).natAbs : ℝ) * ((k : ℝ) * (R : ℝ) ^ (k - 1) * ‖z - c‖) :=
        mul_le_mul_of_nonneg_left (hpow_lip k) (Nat.cast_nonneg _)
    _ = (k : ℝ) * ((u.getD k 0).natAbs : ℝ) * (R : ℝ) ^ (k - 1) * ‖z - c‖ := by ring

theorem lagrangeBound_le_lagrangeBoundL (fRed b : PolyList) (B_root : ℕ) :
    PaperLib.Polynomial.lagrangeBound (toPoly fRed) (toPoly b) B_root ≤
      lagrangeBoundL fRed b B_root := by
  simp only [PaperLib.Polynomial.lagrangeBound_def, lagrangeBoundL, polyNormInfL_eq,
    polyNormOneL_eq, natPow_eq]
  have hR1 : 1 ≤ 1 + PaperLib.Polynomial.polyNormInf (toPoly fRed) := by omega
  have h1 : (toPoly fRed).natDegree ≤ fRed.length := toPoly_natDegree_le fRed
  have h2 : (toPoly b).natDegree ≤ b.length := toPoly_natDegree_le b
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_right B_root h1)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR1 h2)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR1 h1))

theorem nilpotentStepBoundL_eq (fRed : PolyList) (M B₀ : ℕ) :
    ∀ k : ℕ, nilpotentStepBoundL fRed M B₀ k =
      PaperLib.GroupTheory.SemidirectProduct.nilpotentStepBound (toPoly fRed) M B₀ k
  | 0 => rfl
  | k + 1 => by
    simp only [nilpotentStepBoundL, PaperLib.GroupTheory.SemidirectProduct.nilpotentStepBound,
      nilpotentStepBoundL_eq fRed M B₀ k, polyNormOneL_eq, toPoly_polyPowL]

theorem nilpotentBound_le_nilpotentBoundL (f fRed : PolyList) (e M B₀ : ℕ) :
    PaperLib.GroupTheory.SemidirectProduct.nilpotentBound (toPoly f) (toPoly fRed) e M B₀ ≤
      nilpotentBoundL f fRed e M B₀ := by
  simp only [PaperLib.GroupTheory.SemidirectProduct.nilpotentBound_def, nilpotentBoundL,
    nilpotentStepBoundL_eq, polyNormInfL_eq, natPow_eq]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left e (toPoly_natDegree_le fRed)) 1

-- Primrec lemmas for PolyList operations

/-- Primrec / computability lemma `primrec_polyAddL`. -/
theorem primrec_polyAddL : Primrec₂ polyAddL := by
  have hlen : Primrec fun p : PolyList × PolyList ↦ max p.1.length p.2.length :=
    primrec_natMax.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)
  have hcoeff : Primrec fun q : (PolyList × PolyList) × ℕ ↦
      q.1.1.getD q.2 0 + q.1.2.getD q.2 0 :=
    Computability.primrec_int_add.comp
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec₂.mk <| Primrec.list_map (Primrec.list_range.comp hlen) hcoeff.to₂

/-- Primrec / computability lemma `primrec_polyMulL`. -/
theorem primrec_polyMulL : Primrec₂ polyMulL := by
  let Q := (PolyList × PolyList) × ℕ
  have hstep : Primrec fun r : Q × (ℤ × ℕ) ↦
      r.2.1 + r.1.1.1.getD r.2.2 0 * r.1.1.2.getD (r.1.2 - r.2.2) 0 :=
    Computability.primrec_int_add.comp (Primrec.fst.comp Primrec.snd)
      (Computability.primrec_int_mul.comp
        ((Primrec.list_getD (0 : ℤ)).comp
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))
        ((Primrec.list_getD (0 : ℤ)).comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))
  have hinner : Primrec fun q : Q ↦
      (List.range (q.2 + 1)).foldl
        (fun acc i ↦ acc + q.1.1.getD i 0 * q.1.2.getD (q.2 - i) 0) 0 :=
    Primrec.list_foldl (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
      (Primrec.const (0 : ℤ)) hstep.to₂
  have hlen : Primrec fun p : PolyList × PolyList ↦ p.1.length + p.2.length :=
    Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)
  exact Primrec₂.mk <| Primrec.list_map (Primrec.list_range.comp hlen) hinner.to₂

/-- Primrec / computability lemma `primrec_polyPowL`. -/
theorem primrec_polyPowL : Primrec₂ polyPowL := by
  have hstep : Primrec₂ fun (p : PolyList) (q : ℕ × PolyList) ↦ polyMulL q.2 p :=
    Primrec₂.mk <| primrec_polyMulL.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  have hrec := Primrec.nat_rec (Primrec.const (α := PolyList) ([1] : PolyList)) hstep
  exact hrec.of_eq fun pl k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => simp only [polyPowL]; rw [← ih]

/-- Primrec / computability lemma `primrec_polyDerivL`. -/
theorem primrec_polyDerivL : Primrec polyDerivL := by
  have hcoeff : Primrec fun q : PolyList × ℕ ↦ Int.ofNat (q.2 + 1) * q.1.getD (q.2 + 1) 0 :=
    Computability.primrec_int_mul.comp
      (Computability.primrec_int_ofNat.comp (Primrec.succ.comp Primrec.snd))
      ((Primrec.list_getD (0 : ℤ)).comp Primrec.fst (Primrec.succ.comp Primrec.snd))
  exact Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)))
    hcoeff.to₂

/-- Primrec / computability lemma `primrec_polyProdL`. -/
theorem primrec_polyProdL : Primrec polyProdL :=
  Primrec.list_foldl Primrec.id (Primrec.const ([1] : PolyList))
    (primrec_polyMulL.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- Primrec / computability lemma `primrec_polyEvalZ`. -/
theorem primrec_polyEvalZ : Primrec₂ polyEvalZ := by
  have hstep : Primrec fun q : (PolyList × ℤ) × (ℤ × ℤ) ↦ q.2.2 + q.1.2 * q.2.1 :=
    Computability.primrec_int_add.comp (Primrec.snd.comp Primrec.snd)
      (Computability.primrec_int_mul.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd))
  exact Primrec₂.mk <| Primrec.list_foldl (Primrec.list_reverse.comp Primrec.fst)
    (Primrec.const (0 : ℤ)) hstep.to₂

/-- Primrec / computability lemma `primrec_polyEvalCQ`. -/
theorem primrec_polyEvalCQ : Primrec₂ polyEvalCQ := by
  have hstep : Primrec fun q : (PolyList × CQPair) × (CQPair × ℤ) ↦
      cqAdd (cqOfInt q.2.2) (cqMul q.1.2 q.2.1) :=
    primrec_cqAdd.comp (primrec_cqOfInt.comp (Primrec.snd.comp Primrec.snd))
      (primrec_cqMul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  exact Primrec₂.mk <| Primrec.list_foldl (Primrec.list_reverse.comp Primrec.fst)
    (Primrec.const (cqOfInt 0)) hstep.to₂

/-- Primrec / computability lemma `primrec_polyNormInfL`. -/
theorem primrec_polyNormInfL : Primrec polyNormInfL :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (primrec_natMax.comp (Primrec.fst.comp Primrec.snd)
      (Computability.primrec_int_natAbs.comp (Primrec.snd.comp Primrec.snd))).to₂

/-- Primrec / computability lemma `primrec_polyNormOneL`. -/
theorem primrec_polyNormOneL : Primrec polyNormOneL :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Computability.primrec_int_natAbs.comp (Primrec.snd.comp Primrec.snd))).to₂

/-- Primrec / computability lemma `primrec_polyLipBoundL`. -/
theorem primrec_polyLipBoundL : Primrec₂ polyLipBoundL := by
  have hstep : Primrec fun q : (PolyList × ℕ) × (ℕ × ℕ) ↦
      q.2.1 + q.2.2 * (q.1.1.getD q.2.2 0).natAbs * natPow q.1.2 (q.2.2 - 1) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
          (Computability.primrec_int_natAbs.comp
            ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst)
              (Primrec.snd.comp Primrec.snd))))
        (primrec_natPow.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))))
  exact Primrec₂.mk <| Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.const 0) hstep.to₂

/-- Primrec / computability lemma `primrec_signPow`. -/
theorem primrec_signPow : Primrec signPow :=
  primrec_intPow.comp (Primrec.const (-1 : ℤ)) Primrec.id

/-- Primrec / computability lemma `primrec_matNormInfL`. -/
theorem primrec_matNormInfL : Primrec matNormInfL :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (primrec_natMax.comp (Primrec.fst.comp Primrec.snd)
      (primrec_polyNormInfL.comp (Primrec.snd.comp Primrec.snd))).to₂

/-- Primrec / computability lemma `primrec_listMaxNat`. -/
theorem primrec_listMaxNat : Primrec listMaxNat :=
  Primrec.list_foldl Primrec.id (Primrec.const 1)
    (primrec_natMax.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- Primrec / computability lemma `primrec_lagrangeBoundL`. -/
theorem primrec_lagrangeBoundL :
    Primrec fun p : (PolyList × PolyList) × ℕ ↦ lagrangeBoundL p.1.1 p.1.2 p.2 := by
  have hf : Primrec fun p : (PolyList × PolyList) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun p : (PolyList × PolyList) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hB : Primrec fun p : (PolyList × PolyList) × ℕ ↦ p.2 := Primrec.snd
  have hR : Primrec fun p : (PolyList × PolyList) × ℕ ↦ 1 + polyNormInfL p.1.1 :=
    Primrec.nat_add.comp (Primrec.const 1) (primrec_polyNormInfL.comp hf)
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.list_length.comp hf) hB)
      (Primrec.nat_mul.comp (primrec_polyNormOneL.comp hb)
        (primrec_natPow.comp hR (Primrec.list_length.comp hb))))
    (Primrec.nat_mul.comp (primrec_polyNormOneL.comp hf)
      (primrec_natPow.comp hR (Primrec.list_length.comp hf)))

/-- Primrec / computability lemma `primrec_nilpotentStepBoundL`. -/
theorem primrec_nilpotentStepBoundL :
    Primrec fun p : (PolyList × ℕ × ℕ) × ℕ ↦ nilpotentStepBoundL p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have hstep : Primrec₂ fun (a : PolyList × ℕ × ℕ) (q : ℕ × ℕ) ↦
      q.2 + polyNormOneL (polyPowL a.1 (q.1 + 1)) * a.2.1 :=
    Primrec₂.mk <| Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_mul.comp
        (primrec_polyNormOneL.comp
          (primrec_polyPowL.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
  have hrec := Primrec.nat_rec (Primrec.snd.comp (Primrec.snd (α := PolyList) (β := ℕ × ℕ))) hstep
  exact Primrec₂.of_eq hrec (g := fun (a : PolyList × ℕ × ℕ) (k : ℕ) ↦
      nilpotentStepBoundL a.1 a.2.1 a.2.2 k) fun a k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (· + _) ih

/-- Primrec / computability lemma `primrec_nilpotentBoundL`. -/
theorem primrec_nilpotentBoundL :
    Primrec fun p : (PolyList × PolyList) × (ℕ × ℕ × ℕ) ↦
      nilpotentBoundL p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 := by
  have hf : Primrec fun p : (PolyList × PolyList) × (ℕ × ℕ × ℕ) ↦ p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hfr : Primrec fun p : (PolyList × PolyList) × (ℕ × ℕ × ℕ) ↦ p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have he : Primrec fun p : (PolyList × PolyList) × (ℕ × ℕ × ℕ) ↦ p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hM : Primrec fun p : (PolyList × PolyList) × (ℕ × ℕ × ℕ) ↦ p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hB : Primrec fun p : (PolyList × PolyList) × (ℕ × ℕ × ℕ) ↦ p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_mul.comp
    (primrec_nilpotentStepBoundL.comp
      (Primrec.pair (Primrec.pair hfr (Primrec.pair hM hB))
        (Primrec.nat_sub.comp he (Primrec.const 1))))
    (primrec_natPow.comp
      (Primrec.nat_add.comp (Primrec.const 1) (primrec_polyNormInfL.comp hf))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp he (Primrec.list_length.comp hfr))
        (Primrec.const 1)))

/-- Primrec / computability lemma `computablePred_polyEqL`. -/
theorem computablePred_polyEqL :
    ComputablePred fun p : PolyList × PolyList ↦ polyEqL p.1 p.2 := by
  have hr : Computable fun p : PolyList × PolyList ↦ List.range (max p.1.length p.2.length) :=
    (Primrec.list_range.comp
      (primrec_natMax.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd))).to_comp
  have hchk : ComputablePred fun q : (PolyList × PolyList) × ℕ ↦
      q.1.1.getD q.2 0 = q.1.2.getD q.2 0 :=
    (Primrec.eq.comp
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).computablePred
  exact PaperLib.Matrix.computablePred_forall_mem_list hr hchk

/-- The empty coefficient list represents the zero polynomial. -/
@[simp] theorem toPoly_nil : toPoly [] = 0 := rfl

/-- Consing a constant term `a` onto `p` represents `C a + X * toPoly p`. -/
theorem toPoly_cons (a : ℤ) (p : PolyList) :
    toPoly (a :: p) = Polynomial.C a + Polynomial.X * toPoly p := rfl

/-- Definitional expansion of `qVal`. -/
theorem qVal_def (x : QPair) : qVal x = (x.1 : ℝ) / (x.2 : ℝ) := rfl

/-- Definitional expansion of `cqVal`. -/
theorem cqVal_def (z : CQPair) : cqVal z = ⟨qVal z.1, qVal z.2⟩ := rfl

/-- Definitional expansion of `signPow`. -/
theorem signPow_def (n : ℕ) : signPow n = intPow (-1) n := rfl

end PolyListOps


end PaperLib.FreeByCyclic
