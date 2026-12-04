/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Nat.CantorPairing
public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Tree
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Denumerable

import PaperLib.Logic.Denumerable.CantorFueterPolya.DenumerableBijections
import PaperLib.Logic.Denumerable.FueterPolyaSternBrocot.QuadraticLatticeArea
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Stern–Brocot Bijection, Free-Monoid Coding, and the Rational Fueter–Pólya Theorem

This module develops three related results on effective denumerability and quadratic pairing
functions under standard Lean axioms:

1. **Unimodular `SL₂(ℕ)` Stern–Brocot Tree Bijection and Run-Length Continued Fractions**:
   Connects binary words `w : List Bool` to `PaperLib.sternWordMatrix ℕ w`, establishes the
   bracket-and-mediant correspondence with `PaperLib.Rat.sternDiatomicEquiv`
   (`PaperLib.Rat.sternBrocotEval`), defines canonical run-length continued fractions
   `PaperLib.Rat.sternBrocotCF` with evaluator `PaperLib.Rat.evalFiniteCF`, and constructs
   `PaperLib.Rat.sternBrocotPosRatEquiv`, `PaperLib.Rat.posRatDenumerable`, and
   `PaperLib.Rat.sternBrocot_posRat_denumerableBijection`.
2. **Polymorphic Free-Monoid Denumerable Coding**:
   Constructs canonical iterated Cantor-pairing bijections `PaperLib.FreeMonoid.listCantorEquivNat`
   and `PaperLib.FreeMonoid.equivNat`, together with the explicit `Denumerable` structure
   `PaperLib.FreeMonoid.denumerableNat`, for every `{α : Type*} [Denumerable α]`.
3. **Rational-Coefficient Fueter–Pólya Theorem**:
   Proves `PaperLib.MvPolynomial.cantorPairingPoly` and
   `PaperLib.MvPolynomial.cantorPairingPolyTranspose` in `MvPolynomial (Fin 2) ℚ` are the unique
   rational polynomials of total degree `≤ 2` inducing a bijection `ℕ × ℕ → ℕ`.

## Main definitions

* `PaperLib.Rat.sternMatrixBracket`: Stern–Brocot Farey bracket `((p_L, q_L), (p_R, q_R))` read
  from `PaperLib.sternWordMatrix ℕ w`.
* `PaperLib.Rat.evalFiniteCF`, `PaperLib.Rat.sternTopDownCF`, `PaperLib.Rat.sternBrocotCF`,
  `PaperLib.Rat.IsCanonicalCF`: finite simple continued fraction evaluator, run-length Stern–Brocot
  continued fraction map, and canonical continued-fraction predicate.
* `PaperLib.Rat.listBoolEncode`, `PaperLib.Rat.listBoolDecode`, `PaperLib.Rat.listBoolEquivNat`,
  `PaperLib.Rat.sternBrocotPosRatEquiv`, `PaperLib.Rat.posRatDenumerable`: bijective binary word
  coding and explicit Stern–Brocot `Denumerable` equivalence `{q : ℚ // 0 < q} ≃ ℕ`.
* `PaperLib.FreeMonoid.listCantorEncode`, `PaperLib.FreeMonoid.listCantorDecode`,
  `PaperLib.FreeMonoid.listCantorEquivNat`, `PaperLib.FreeMonoid.equivNat`,
  `PaperLib.FreeMonoid.denumerableNat`: polymorphic Cantor-pairing coding for `List α` and
  `FreeMonoid α`.
* `PaperLib.MvPolynomial.cantorPairingPoly`, `PaperLib.MvPolynomial.cantorPairingPolyTranspose`:
  Cantor's quadratic pairing polynomial and its coordinate transpose in `MvPolynomial (Fin 2) ℚ`.

## Main results

* `PaperLib.Rat.sternMatrixBracket_unimodular`,
  `PaperLib.Rat.sternMatrixBracket_mediant_eq_num_den`,
  `PaperLib.Rat.sternBrocotEval_eq_bracket_mediant`: unimodularity and mediant correspondence.
* `PaperLib.Rat.isCanonicalCF_sternTopDownCF`, `PaperLib.Rat.isCanonicalCF_sternBrocotCF`,
  `PaperLib.Rat.evalFiniteCF_sternBrocotCF`: canonicity and evaluation of run-length continued
  fractions.
* `PaperLib.Rat.sternBrocot_posRat_denumerableBijection`: explicit bijection `{q : ℚ // 0 < q} ≃ ℕ`
  with continued-fraction compatibility and initial evaluations.
* `PaperLib.FreeMonoid.listCantorDecode_listCantorEncode`,
  `PaperLib.FreeMonoid.listCantorEncode_listCantorDecode`, `PaperLib.FreeMonoid.equivNat_one`:
  mutual inverse identities and identity-word value for `FreeMonoid` coding.
* `PaperLib.MvPolynomial.fueterPolya_rationalQuadratic_cantorUniqueness`,
  `PaperLib.MvPolynomial.fueterPolya_rationalQuadratic_iff`: complete classification of rational
  quadratic pairing polynomials on `ℕ × ℕ`.

## References

* R. Fueter and G. Pólya, *Rationale Abzählung der Gitterpunkte* (1923), Vierteljahrsschr.
  Naturforsch. Ges. Zürich 68, 380–386.
* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press,
  ISBN 978-0-12-238440-0.
* [R. I. Soare, *Recursively enumerable sets and degrees*][soare1987] (1987), Perspectives in
  Mathematical Logic, Springer-Verlag, Berlin, doi:10.1007/978-3-662-02460-7, ISBN 3-540-15299-7,
  MR882921.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science* (1994), 2nd ed., Addison-Wesley, §4.5.
* [D. E. Knuth, *The art of computer programming. Vol. 1: Fundamental algorithms*][knuth1997]
  (1997), 3rd ed., Addison-Wesley, Reading, MA, ISBN 0-201-89683-4, Zbl 0895.68055.
* [H. S. Wall, *Analytic Theory of Continued Fractions*][wall2018analytic] (2018), Dover
  Publications, Chapter I, ISBN 9780486830445.

## Tags

Stern-Brocot tree, continued fractions, free monoid, Cantor pairing, Fueter-Polya theorem,
denumerable
-/

public section

/-! ## Section 1: Stern–Brocot Matrices, Continued Fractions, and `ℚ_{>0} ≃ ℕ` -/

section SternBrocot

namespace PaperLib.Rat

/-- The Stern–Brocot Farey bracket `((p_L, q_L), (p_R, q_R))` read from
`PaperLib.sternWordMatrix ℕ w`. -/
@[expose] def sternMatrixBracket (w : List Bool) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((sternWordMatrix ℕ w 1 0, sternWordMatrix ℕ w 1 1),
   (sternWordMatrix ℕ w 0 0, sternWordMatrix ℕ w 0 1))

/-- Definitional expansion of `sternMatrixBracket`. -/
theorem sternMatrixBracket_def (w : List Bool) :
    sternMatrixBracket w =
      ((sternWordMatrix ℕ w 1 0, sternWordMatrix ℕ w 1 1),
       (sternWordMatrix ℕ w 0 0, sternWordMatrix ℕ w 0 1)) := rfl

/-- The Stern–Brocot bracket at the empty word is `((0, 1), (1, 0))`. -/
@[simp] theorem sternMatrixBracket_nil : sternMatrixBracket [] = ((0, 1), (1, 0)) := by
  simp [sternMatrixBracket, sternWordMatrix_nil]

/-- Prepending `false` replaces the right endpoint of the Stern–Brocot bracket by the mediant. -/
theorem sternMatrixBracket_false_cons (w : List Bool) :
    sternMatrixBracket (false :: w) =
      ((sternMatrixBracket w).1,
       ((sternMatrixBracket w).1.1 + (sternMatrixBracket w).2.1,
        (sternMatrixBracket w).1.2 + (sternMatrixBracket w).2.2)) := by
  simp only [sternMatrixBracket, sternWordMatrix_cons, sternLetterMatrix_false, sternMatrixL_def,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, zero_mul, zero_add]
  simp only [add_comm]

/-- Prepending `true` replaces the left endpoint of the Stern–Brocot bracket by the mediant. -/
theorem sternMatrixBracket_true_cons (w : List Bool) :
    sternMatrixBracket (true :: w) =
      (((sternMatrixBracket w).1.1 + (sternMatrixBracket w).2.1,
        (sternMatrixBracket w).1.2 + (sternMatrixBracket w).2.2),
       (sternMatrixBracket w).2) := by
  simp only [sternMatrixBracket, sternWordMatrix_cons, sternLetterMatrix_true, sternMatrixR_def,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, zero_mul, add_zero]
  simp only [add_comm]

/-- Unimodularity of the Stern–Brocot bracket: `p_R * q_L - p_L * q_R = 1` in `ℤ`. -/
theorem sternMatrixBracket_unimodular (w : List Bool) :
    ((sternMatrixBracket w).2.1 : ℤ) * ((sternMatrixBracket w).1.2 : ℤ) -
      ((sternMatrixBracket w).1.1 : ℤ) * ((sternMatrixBracket w).2.2 : ℤ) = 1 := by
  have hdet : (sternWordMatrix ℤ w).det = 1 := det_sternWordMatrix ℤ w
  rw [← map_sternWordMatrix (R := ℕ) (Nat.castRingHom ℤ) w, Matrix.det_fin_two] at hdet
  simpa [sternMatrixBracket, mul_comm] using hdet

/-- The mediant of the Stern–Brocot bracket equals the reduced numerator and denominator of
`PaperLib.Rat.sternDiatomicEquiv w`. -/
theorem sternMatrixBracket_mediant_eq_num_den (w : List Bool) :
    ((sternMatrixBracket w).1.1 + (sternMatrixBracket w).2.1,
     (sternMatrixBracket w).1.2 + (sternMatrixBracket w).2.2) =
      ((sternDiatomicEquiv w).1.num.natAbs, (sternDiatomicEquiv w).1.den) := by
  have hvec := vecMul_one_one_sternWordMatrix_nat w
  have h0 := congrFun hvec 0
  have h1 := congrFun hvec 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul] at h0 h1
  ext <;> (simp only [sternMatrixBracket]; omega)

/-- `PaperLib.Rat.sternBrocotEval w` equals the mediant ratio of the bracket rows of
`PaperLib.sternWordMatrix`. -/
theorem sternBrocotEval_eq_bracket_mediant (w : List Bool) :
    (sternBrocotEval w : ℚ) =
      (((sternMatrixBracket w).1.1 + (sternMatrixBracket w).2.1 : ℕ) : ℚ) /
      (((sternMatrixBracket w).1.2 + (sternMatrixBracket w).2.2 : ℕ) : ℚ) := by
  rw [← sternDiatomicEquiv_apply, coe_sternDiatomicEquiv_eq_vecMul_div]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, sternMatrixBracket]
  rw [add_comm (sternWordMatrix ℕ w 0 0), add_comm (sternWordMatrix ℕ w 0 1)]

/-- Evaluates a finite simple continued fraction `[a₀; a₁, ..., aₖ]` in `ℚ`. -/
@[expose] def evalFiniteCF : List ℕ → ℚ
  | [] => 0
  | [a] => (a : ℚ)
  | a :: b :: rest => (a : ℚ) + (evalFiniteCF (b :: rest))⁻¹

/-- Evaluation of the empty continued fraction is `0`. -/
@[simp] theorem evalFiniteCF_nil : evalFiniteCF [] = 0 := rfl

/-- Evaluation of a singleton continued fraction `[a]` is `a`. -/
@[simp] theorem evalFiniteCF_singleton (a : ℕ) : evalFiniteCF [a] = (a : ℚ) := rfl

/-- Recursive step for evaluating a finite continued fraction of length at least `2`. -/
@[simp] theorem evalFiniteCF_cons_cons (a b : ℕ) (rest : List ℕ) :
    evalFiniteCF (a :: b :: rest) = (a : ℚ) + (evalFiniteCF (b :: rest))⁻¹ := rfl

/-- Maps a reversed Stern–Brocot path to its canonical finite continued fraction. -/
@[expose] def sternTopDownCF : List Bool → List ℕ
  | [] => [1]
  | true :: u =>
    match sternTopDownCF u with
    | a :: rest => (a + 1) :: rest
    | [] => [1]
  | false :: u =>
    match sternTopDownCF u with
    | [1] => [0, 2]
    | 0 :: b :: rest => 0 :: (b + 1) :: rest
    | a :: rest => 0 :: 1 :: a :: rest
    | [] => [0, 2]

/-- Base equation of `sternTopDownCF` on the empty path. -/
@[simp] theorem sternTopDownCF_nil : sternTopDownCF [] = [1] := rfl

/-- Equation of `sternTopDownCF` on `true :: u`. -/
theorem sternTopDownCF_true_cons (u : List Bool) :
    sternTopDownCF (true :: u) =
      match sternTopDownCF u with
      | a :: rest => (a + 1) :: rest
      | [] => [1] := rfl

/-- Equation of `sternTopDownCF` on `false :: u`. -/
theorem sternTopDownCF_false_cons (u : List Bool) :
    sternTopDownCF (false :: u) =
      match sternTopDownCF u with
      | [1] => [0, 2]
      | 0 :: b :: rest => 0 :: (b + 1) :: rest
      | a :: rest => 0 :: 1 :: a :: rest
      | [] => [0, 2] := rfl

/-- The canonical run-length continued fraction of a Stern–Brocot word `w : List Bool`. -/
@[expose] def sternBrocotCF (w : List Bool) : List ℕ := sternTopDownCF w.reverse

/-- Definitional expansion of `sternBrocotCF`. -/
theorem sternBrocotCF_def (w : List Bool) : sternBrocotCF w = sternTopDownCF w.reverse := rfl

/-- Predicate characterizing canonical finite continued fractions of positive rationals. -/
@[expose] def IsCanonicalCF : List ℕ → Prop
  | [] => False
  | [a] => 1 ≤ a
  | _ :: b :: rest =>
    (∀ x ∈ b :: rest, 1 ≤ x) ∧ 2 ≤ (b :: rest).getLast (List.cons_ne_nil b rest)

/-- The empty list is not a canonical continued fraction. -/
@[simp] theorem isCanonicalCF_nil : IsCanonicalCF [] ↔ False := Iff.rfl

/-- A singleton continued fraction `[a]` is canonical iff `1 ≤ a`. -/
@[simp] theorem isCanonicalCF_singleton (a : ℕ) : IsCanonicalCF [a] ↔ 1 ≤ a := Iff.rfl

/-- A continued fraction `a :: b :: rest` is canonical iff all tail entries are at least `1` and
the final entry is at least `2`. -/
theorem isCanonicalCF_cons_cons (a b : ℕ) (rest : List ℕ) :
    IsCanonicalCF (a :: b :: rest) ↔
      (∀ x ∈ b :: rest, 1 ≤ x) ∧ 2 ≤ (b :: rest).getLast (List.cons_ne_nil b rest) := Iff.rfl

private lemma isCanonicalCF_zero_one_cons_cons {a b : ℕ} {r : List ℕ}
    (ha : 1 ≤ a) (h : IsCanonicalCF (a :: b :: r)) :
    IsCanonicalCF (0 :: 1 :: a :: b :: r) := by
  rw [isCanonicalCF_cons_cons] at h ⊢
  refine ⟨fun x hx ↦ ?_, by simpa using h.2⟩
  rcases List.mem_cons.mp hx with rfl | hx1
  · omega
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · exact ha
    · exact h.1 x hx2

/-- Every top-down continued fraction `sternTopDownCF u` is canonical. -/
theorem isCanonicalCF_sternTopDownCF (u : List Bool) : IsCanonicalCF (sternTopDownCF u) := by
  induction u with
  | nil => simp [sternTopDownCF_nil]
  | cons c u ih =>
    rcases h : sternTopDownCF u with _ | ⟨a, rest⟩
    · rw [h] at ih
      exact False.elim ih
    · rw [h] at ih
      cases c
      · rcases a with _ | _ | a'' <;> rcases rest with _ | ⟨b, r⟩
        · simp only [isCanonicalCF_singleton] at ih
          omega
        · simp only [sternTopDownCF_false_cons, h, isCanonicalCF_cons_cons] at ih ⊢
          refine ⟨fun x hx ↦ ?_, by cases r <;> simp at ih ⊢ <;> omega⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact ih.1 x (List.mem_cons_of_mem b hx')
        · simp only [sternTopDownCF_false_cons, h, isCanonicalCF_cons_cons]
          simp
        · simpa only [sternTopDownCF_false_cons, h] using
            isCanonicalCF_zero_one_cons_cons (by omega) ih
        · simp only [sternTopDownCF_false_cons, h, isCanonicalCF_cons_cons]
          refine ⟨fun x hx ↦ ?_, by simp⟩
          rcases List.mem_cons.mp hx with rfl | hx1
          · omega
          · rcases List.mem_singleton.mp hx1 with rfl
            omega
        · simpa only [sternTopDownCF_false_cons, h] using
            isCanonicalCF_zero_one_cons_cons (by omega) ih
      · rcases rest with _ | ⟨b, r⟩ <;>
          simp only [sternTopDownCF_true_cons, h, isCanonicalCF_cons_cons,
            isCanonicalCF_singleton] at ih ⊢
        · omega
        · exact ih

/-- Every Stern–Brocot word produces a canonical finite continued fraction. -/
theorem isCanonicalCF_sternBrocotCF (w : List Bool) : IsCanonicalCF (sternBrocotCF w) :=
  isCanonicalCF_sternTopDownCF w.reverse

/-- Prepending `true` to a top-down path adds `1` to the evaluated continued fraction. -/
theorem evalFiniteCF_sternTopDownCF_true (u : List Bool) :
    evalFiniteCF (sternTopDownCF (true :: u)) = evalFiniteCF (sternTopDownCF u) + 1 := by
  have hcan := isCanonicalCF_sternTopDownCF u
  rcases h : sternTopDownCF u with _ | ⟨a, _ | ⟨b, r⟩⟩
  · rw [h] at hcan
    exact False.elim hcan
  · simp [sternTopDownCF_true_cons, h]
  · simp only [sternTopDownCF_true_cons, h, evalFiniteCF_cons_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- Prepending `false` to a top-down path applies `x ↦ (1 + x⁻¹)⁻¹` to the evaluated continued
fraction. -/
theorem evalFiniteCF_sternTopDownCF_false (u : List Bool) :
    evalFiniteCF (sternTopDownCF (false :: u)) = (1 + (evalFiniteCF (sternTopDownCF u))⁻¹)⁻¹ := by
  have hcan := isCanonicalCF_sternTopDownCF u
  rcases h : sternTopDownCF u with _ | ⟨a, rest⟩
  · rw [h] at hcan
    exact False.elim hcan
  · rcases a with _ | _ | a'' <;> rcases rest with _ | ⟨b, r⟩
    · rw [h] at hcan
      simp only [isCanonicalCF_singleton] at hcan
      omega
    · cases r
      · simp only [sternTopDownCF_false_cons, h, evalFiniteCF_cons_cons,
          evalFiniteCF_singleton, Nat.cast_zero, zero_add, inv_inv, Nat.cast_add, Nat.cast_one]
        ring
      · simp only [sternTopDownCF_false_cons, h, evalFiniteCF_cons_cons,
          Nat.cast_zero, zero_add, inv_inv, Nat.cast_add, Nat.cast_one]
        ring
    · simp only [sternTopDownCF_false_cons, h, evalFiniteCF_cons_cons, evalFiniteCF_singleton,
        Nat.cast_zero, zero_add, Nat.cast_ofNat, Nat.cast_one, inv_one]
      norm_num
    · simp [sternTopDownCF_false_cons, h]
    · simp [sternTopDownCF_false_cons, h]
    · simp [sternTopDownCF_false_cons, h]

/-- Evaluating the canonical run-length continued fraction reproduces
`PaperLib.Rat.sternBrocotEval w`. -/
theorem evalFiniteCF_sternBrocotCF (w : List Bool) :
    evalFiniteCF (sternBrocotCF w) = (sternBrocotEval w : ℚ) := by
  rw [sternBrocotCF_def]
  induction w using List.reverseRecOn with
  | nil => simp [sternTopDownCF_nil, sternBrocotEval_nil]
  | append_singleton w b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    cases b with
    | true =>
      rw [evalFiniteCF_sternTopDownCF_true, ih, sternBrocotEval_append_true,
        coe_sternBrocotRight]
    | false =>
      rw [evalFiniteCF_sternTopDownCF_false, ih, sternBrocotEval_append_false,
        coe_sternBrocotLeft]
      have hpos : (0 : ℚ) < (sternBrocotEval w : ℚ) := (sternBrocotEval w).2
      have hne : (sternBrocotEval w : ℚ) ≠ 0 := ne_of_gt hpos
      have hne1 : (sternBrocotEval w : ℚ) + 1 ≠ 0 := by positivity
      field_simp

/-- Canonical binary encoding of `List Bool` into `ℕ`. -/
@[expose] def listBoolEncode : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * listBoolEncode w + 1
  | true :: w => 2 * listBoolEncode w + 2

/-- Inverse decoding of `ℕ` into `List Bool` matching `listBoolEncode`. -/
def listBoolDecode : ℕ → List Bool
  | 0 => []
  | n + 1 => decide (n % 2 = 1) :: listBoolDecode (n / 2)

/-- `listBoolEncode` maps the empty list to `0`. -/
@[simp] theorem listBoolEncode_nil : listBoolEncode [] = 0 := rfl

/-- Recursive step of `listBoolEncode` for prepended `false`. -/
@[simp] theorem listBoolEncode_false_cons (w : List Bool) :
    listBoolEncode (false :: w) = 2 * listBoolEncode w + 1 := rfl

/-- Recursive step of `listBoolEncode` for prepended `true`. -/
@[simp] theorem listBoolEncode_true_cons (w : List Bool) :
    listBoolEncode (true :: w) = 2 * listBoolEncode w + 2 := rfl

/-- `listBoolDecode` maps `0` to the empty list. -/
@[simp] theorem listBoolDecode_zero : listBoolDecode 0 = [] := by rw [listBoolDecode]

/-- Recursive step of `listBoolDecode` at `n + 1`. -/
theorem listBoolDecode_succ (n : ℕ) :
    listBoolDecode (n + 1) = decide (n % 2 = 1) :: listBoolDecode (n / 2) := by
  rw [listBoolDecode]

/-- Decoding after encoding recovers any `List Bool`. -/
@[simp] theorem listBoolDecode_listBoolEncode (w : List Bool) :
    listBoolDecode (listBoolEncode w) = w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b
    · rw [listBoolEncode_false_cons, listBoolDecode_succ]
      simp [show (2 * listBoolEncode w) % 2 = 0 by omega,
        show (2 * listBoolEncode w) / 2 = listBoolEncode w by omega, ih]
    · change listBoolDecode ((2 * listBoolEncode w + 1) + 1) = true :: w
      rw [listBoolDecode_succ]
      simp [show (2 * listBoolEncode w + 1) % 2 = 1 by omega,
        show (2 * listBoolEncode w + 1) / 2 = listBoolEncode w by omega, ih]

/-- Encoding after decoding recovers any natural number `n`. -/
@[simp] theorem listBoolEncode_listBoolDecode (n : ℕ) :
    listBoolEncode (listBoolDecode n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [listBoolDecode_succ]
      have ihm := ih (m / 2) (by omega)
      by_cases hm : m % 2 = 1 <;> (simp [hm, ihm]; omega)

/-- Canonical binary bijection `List Bool ≃ ℕ`. -/
def listBoolEquivNat : List Bool ≃ ℕ where
  toFun := listBoolEncode
  invFun := listBoolDecode
  left_inv := listBoolDecode_listBoolEncode
  right_inv := listBoolEncode_listBoolDecode

/-- Definitional expansion of `listBoolEquivNat`. -/
theorem listBoolEquivNat_def :
    listBoolEquivNat = ⟨listBoolEncode, listBoolDecode, listBoolDecode_listBoolEncode,
      listBoolEncode_listBoolDecode⟩ := by rfl

/-- Forward application of `listBoolEquivNat`. -/
@[simp] theorem listBoolEquivNat_apply (w : List Bool) :
    listBoolEquivNat w = listBoolEncode w := by simp [listBoolEquivNat]

/-- Inverse application of `listBoolEquivNat`. -/
@[simp] theorem listBoolEquivNat_symm_apply (n : ℕ) :
    listBoolEquivNat.symm n = listBoolDecode n := by simp [listBoolEquivNat]

/-- Canonical bijection `{q : ℚ // 0 < q} ≃ ℕ` via the Stern–Brocot tree and binary coding. -/
def sternBrocotPosRatEquiv : {q : ℚ // 0 < q} ≃ ℕ :=
  sternDiatomicEquiv.symm.trans listBoolEquivNat

/-- Definitional expansion of `sternBrocotPosRatEquiv`. -/
theorem sternBrocotPosRatEquiv_def :
    sternBrocotPosRatEquiv = sternDiatomicEquiv.symm.trans listBoolEquivNat := by rfl

/-- Forward application of `sternBrocotPosRatEquiv`. -/
@[simp] theorem sternBrocotPosRatEquiv_apply (q : {q : ℚ // 0 < q}) :
    sternBrocotPosRatEquiv q = listBoolEncode (sternBrocotCode q) := by
  simp [sternBrocotPosRatEquiv]

/-- Inverse application of `sternBrocotPosRatEquiv`. -/
@[simp] theorem sternBrocotPosRatEquiv_symm_apply (n : ℕ) :
    sternBrocotPosRatEquiv.symm n = sternBrocotEval (listBoolDecode n) := by
  simp [sternBrocotPosRatEquiv]

/-- Explicit `Denumerable` structure on `{q : ℚ // 0 < q}` via the Stern–Brocot tree. -/
@[instance_reducible] def posRatDenumerable : Denumerable {q : ℚ // 0 < q} :=
  Denumerable.mk' sternBrocotPosRatEquiv

/-- Definitional expansion of `posRatDenumerable`. -/
theorem posRatDenumerable_def : posRatDenumerable = Denumerable.mk' sternBrocotPosRatEquiv := by
  rfl

/-- Decoding a natural number through `posRatDenumerable` agrees with
`PaperLib.Rat.sternBrocotEval`. -/
theorem posRatDenumerable_ofNat (n : ℕ) :
    @Denumerable.ofNat {q : ℚ // 0 < q} posRatDenumerable n =
      sternBrocotEval (listBoolDecode n) := by
  refine @Denumerable.ofNat_of_decode _ posRatDenumerable n _ ?_
  simp [Encodable.decode]

/-- Encoding a positive rational through `posRatDenumerable` agrees with `listBoolEncode`. -/
theorem posRatDenumerable_encode (q : {q : ℚ // 0 < q}) :
    @Encodable.encode {q : ℚ // 0 < q} posRatDenumerable.toEncodable q =
      listBoolEncode (sternBrocotCode q) := by
  dsimp [posRatDenumerable, Denumerable.mk', Encodable.encode]
  simp

private theorem sternBrocot_bij_of_word (w : List Bool) (q : {q : ℚ // 0 < q})
    (hq : evalFiniteCF (sternBrocotCF w) = (q : ℚ)) :
    sternBrocotPosRatEquiv q = listBoolEncode w := by
  have hw : sternBrocotEval w = q := Subtype.ext (by rw [← evalFiniteCF_sternBrocotCF, hq])
  rw [sternBrocotPosRatEquiv_apply, ← hw, sternBrocotCode_eval]

/-- **Stern–Brocot Positive-Rational Denumerable Bijection**: `sternBrocotPosRatEquiv` is an
explicit bijection `{q : ℚ // 0 < q} ≃ ℕ` compatible with Stern–Brocot word coding, continued
fraction evaluation, and the five base values `1 ↦ 0`, `1/2 ↦ 1`, `2 ↦ 2`, `2/3 ↦ 4`, `3/2 ↦ 5`. -/
theorem sternBrocot_posRat_denumerableBijection :
    Function.Bijective sternBrocotPosRatEquiv ∧
      (∀ w : List Bool,
        evalFiniteCF (sternBrocotCF w) = (sternBrocotPosRatEquiv.symm (listBoolEncode w) : ℚ)) ∧
      sternBrocotPosRatEquiv ⟨1, one_pos⟩ = 0 ∧
      sternBrocotPosRatEquiv ⟨1 / 2, by norm_num⟩ = 1 ∧
      sternBrocotPosRatEquiv ⟨2, by norm_num⟩ = 2 ∧
      sternBrocotPosRatEquiv ⟨2 / 3, by norm_num⟩ = 4 ∧
      sternBrocotPosRatEquiv ⟨3 / 2, by norm_num⟩ = 5 := by
  refine ⟨sternBrocotPosRatEquiv.bijective, fun w ↦ ?_,
    sternBrocot_bij_of_word [] _ (by simp [sternBrocotCF, sternTopDownCF_nil]),
    sternBrocot_bij_of_word [false] _
      (by simp [sternBrocotCF, sternTopDownCF_false_cons, sternTopDownCF_nil]),
    sternBrocot_bij_of_word [true] _
      (by simp [sternBrocotCF, sternTopDownCF_true_cons, sternTopDownCF_nil]),
    sternBrocot_bij_of_word [true, false] _
      (by simp [sternBrocotCF, sternTopDownCF_false_cons, sternTopDownCF_true_cons,
        sternTopDownCF_nil]; norm_num),
    sternBrocot_bij_of_word [false, true] _
      (by simp [sternBrocotCF, sternTopDownCF_false_cons, sternTopDownCF_true_cons,
        sternTopDownCF_nil]; norm_num)⟩
  rw [sternBrocotPosRatEquiv_symm_apply, listBoolDecode_listBoolEncode, evalFiniteCF_sternBrocotCF]

end PaperLib.Rat

end SternBrocot

/-! ## Section 2: Polymorphic Effective Denumerable Coding for `FreeMonoid` -/

section FreeMonoidCoding

open _root_.FreeMonoid (ofList toList toListEquiv)

namespace PaperLib.FreeMonoid

/-- Recursive encoding of `List α` into `ℕ` via Cantor's pairing function for `[Denumerable α]`. -/
@[expose] def listCantorEncode {α : Type*} [Denumerable α] : List α → ℕ
  | [] => 0
  | a :: l => Nat.cantorPair (Encodable.encode a) (listCantorEncode l) + 1

/-- Inverse decoding of `ℕ` into `List α` via Cantor's unpairing function for `[Denumerable α]`. -/
def listCantorDecode (α : Type*) [Denumerable α] : ℕ → List α
  | 0 => []
  | n + 1 =>
    Denumerable.ofNat α (Nat.cantorUnpair n).1 :: listCantorDecode α (Nat.cantorUnpair n).2
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.cantorUnpair_right_le n)

/-- `listCantorEncode` maps the empty list to `0`. -/
@[simp] theorem listCantorEncode_nil {α : Type*} [Denumerable α] :
    listCantorEncode ([] : List α) = 0 := rfl

/-- Recursive step of `listCantorEncode` on `a :: l`. -/
@[simp] theorem listCantorEncode_cons {α : Type*} [Denumerable α] (a : α) (l : List α) :
    listCantorEncode (a :: l) = Nat.cantorPair (Encodable.encode a) (listCantorEncode l) + 1 := rfl

/-- `listCantorDecode` maps `0` to the empty list. -/
@[simp] theorem listCantorDecode_zero (α : Type*) [Denumerable α] :
    listCantorDecode α 0 = [] := by rw [listCantorDecode]

/-- Recursive step of `listCantorDecode` at `n + 1`. -/
theorem listCantorDecode_succ (α : Type*) [Denumerable α] (n : ℕ) :
    listCantorDecode α (n + 1) =
      Denumerable.ofNat α (Nat.cantorUnpair n).1 :: listCantorDecode α (Nat.cantorUnpair n).2 := by
  rw [listCantorDecode]

/-- Decoding after encoding recovers any `l : List α`. -/
@[simp] theorem listCantorDecode_listCantorEncode {α : Type*} [Denumerable α] (l : List α) :
    listCantorDecode α (listCantorEncode l) = l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [listCantorEncode_cons, listCantorDecode_succ, Nat.cantorUnpair_cantorPair,
      Denumerable.ofNat_encode, ih]

/-- Encoding after decoding recovers any natural number `n`. -/
@[simp] theorem listCantorEncode_listCantorDecode (α : Type*) [Denumerable α] (n : ℕ) :
    listCantorEncode (listCantorDecode α n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [listCantorDecode_succ, listCantorEncode_cons,
        ih _ (Nat.lt_succ_of_le (Nat.cantorUnpair_right_le m)), Denumerable.encode_ofNat,
        Nat.cantorPair_cantorUnpair]

/-- Canonical bijection `List α ≃ ℕ` via iterated Cantor pairing for `[Denumerable α]`. -/
def listCantorEquivNat {α : Type*} [Denumerable α] : List α ≃ ℕ where
  toFun := listCantorEncode
  invFun := listCantorDecode α
  left_inv := listCantorDecode_listCantorEncode
  right_inv := listCantorEncode_listCantorDecode α

/-- Definitional expansion of `listCantorEquivNat`. -/
theorem listCantorEquivNat_def {α : Type*} [Denumerable α] :
    (listCantorEquivNat (α := α)) =
      ⟨listCantorEncode, listCantorDecode α, listCantorDecode_listCantorEncode,
        listCantorEncode_listCantorDecode α⟩ := by rfl

/-- Forward application of `listCantorEquivNat`. -/
@[simp] theorem listCantorEquivNat_apply {α : Type*} [Denumerable α] (l : List α) :
    listCantorEquivNat l = listCantorEncode l := by simp [listCantorEquivNat]

/-- Inverse application of `listCantorEquivNat`. -/
@[simp] theorem listCantorEquivNat_symm_apply {α : Type*} [Denumerable α] (n : ℕ) :
    (listCantorEquivNat (α := α)).symm n = listCantorDecode α n := by simp [listCantorEquivNat]

/-- Canonical bijection `FreeMonoid α ≃ ℕ` via `FreeMonoid.toListEquiv` and
`listCantorEquivNat`. -/
def equivNat {α : Type*} [Denumerable α] : FreeMonoid α ≃ ℕ :=
  toListEquiv.trans listCantorEquivNat

/-- Definitional expansion of `PaperLib.FreeMonoid.equivNat`. -/
theorem equivNat_def {α : Type*} [Denumerable α] :
    (equivNat (α := α)) = toListEquiv.trans listCantorEquivNat := by rfl

/-- Forward application of `PaperLib.FreeMonoid.equivNat`. -/
@[simp] theorem equivNat_apply {α : Type*} [Denumerable α] (w : FreeMonoid α) :
    equivNat w = listCantorEncode (toList w) := by
  simp [equivNat, toListEquiv]

/-- Inverse application of `PaperLib.FreeMonoid.equivNat`. -/
@[simp] theorem equivNat_symm_apply {α : Type*} [Denumerable α] (n : ℕ) :
    (equivNat (α := α)).symm n = ofList (listCantorDecode α n) := by
  simp [equivNat, toListEquiv]

/-- `PaperLib.FreeMonoid.equivNat` maps the identity word `1` to `0`. -/
theorem equivNat_one {α : Type*} [Denumerable α] : equivNat (1 : FreeMonoid α) = 0 := by
  simp [equivNat_apply]

/-- Explicit `Denumerable` structure on `FreeMonoid α` for any `[Denumerable α]`. -/
@[instance_reducible] def denumerableNat {α : Type*} [Denumerable α] :
    Denumerable (FreeMonoid α) :=
  Denumerable.mk' equivNat

/-- Definitional expansion of `PaperLib.FreeMonoid.denumerableNat`. -/
theorem denumerableNat_def {α : Type*} [Denumerable α] :
    (denumerableNat (α := α)) = Denumerable.mk' equivNat := by rfl

/-- Decoding a natural number through `PaperLib.FreeMonoid.denumerableNat`. -/
theorem denumerableNat_ofNat {α : Type*} [Denumerable α] (n : ℕ) :
    @Denumerable.ofNat (FreeMonoid α) denumerableNat n =
      ofList (listCantorDecode α n) := by
  refine @Denumerable.ofNat_of_decode _ denumerableNat n _ ?_
  simp [Encodable.decode]

/-- Encoding a word through `PaperLib.FreeMonoid.denumerableNat`. -/
theorem denumerableNat_encode {α : Type*} [Denumerable α] (w : FreeMonoid α) :
    @Encodable.encode (FreeMonoid α) denumerableNat.toEncodable w =
      listCantorEncode (toList w) := by
  dsimp [denumerableNat, Denumerable.mk', Encodable.encode]
  simp

private theorem denumerableNat_witness :
    let wN : FreeMonoid ℕ := ofList [1, 2]
    let wZ : FreeMonoid ℤ := ofList [-1, 2]
    equivNat wN = 20 ∧ equivNat.symm 20 = wN ∧
      @Denumerable.ofNat (FreeMonoid ℕ) denumerableNat 20 = wN ∧
      @Encodable.encode (FreeMonoid ℕ) denumerableNat.toEncodable wN = 20 ∧
      equivNat wZ ≠ 0 ∧ equivNat.symm (equivNat wZ) = wZ := by
  intro wN wZ
  have hwN : equivNat wN = 20 := by
    simp [wN, equivNat_apply, listCantorEncode_cons, listCantorEncode_nil,
      Nat.cantorPair_eq_mul_div_two]
  refine ⟨hwN, by rw [← hwN, equivNat.symm_apply_apply], ?_, ?_, ?_,
    equivNat.symm_apply_apply wZ⟩
  · rw [denumerableNat_ofNat, ← equivNat_symm_apply, ← hwN, equivNat.symm_apply_apply]
  · rw [denumerableNat_encode, ← equivNat_apply, hwN]
  · simp [wZ, equivNat_apply, listCantorEncode_cons]

end PaperLib.FreeMonoid

end FreeMonoidCoding

/-! ## Section 3: Rational-Coefficient Fueter–Pólya Theorem -/

section FueterPolya

namespace PaperLib.MvPolynomial

/-- The standard Cantor quadratic pairing polynomial `((x + y)(x + y + 1))/2 + y`. -/
noncomputable def cantorPairingPoly : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
  MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 1 ^ 2 +
  MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 0 + MvPolynomial.C (3 / 2 : ℚ) * MvPolynomial.X 1

/-- Definitional expansion of `cantorPairingPoly`. -/
theorem cantorPairingPoly_def :
    cantorPairingPoly =
      MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 0 +
      MvPolynomial.C (3 / 2 : ℚ) * MvPolynomial.X 1 := by rfl

/-- The transposed Cantor quadratic pairing polynomial `((x + y)(x + y + 1))/2 + x`. -/
noncomputable def cantorPairingPolyTranspose : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
  MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 1 ^ 2 +
  MvPolynomial.C (3 / 2 : ℚ) * MvPolynomial.X 0 + MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 1

/-- Definitional expansion of `cantorPairingPolyTranspose`. -/
theorem cantorPairingPolyTranspose_def :
    cantorPairingPolyTranspose =
      MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (3 / 2 : ℚ) * MvPolynomial.X 0 +
      MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.X 1 := by rfl

/-- Evaluating `cantorPairingPoly` at `(x, y)` yields `Nat.cantorPair x y`. -/
@[simp] theorem eval_cantorPairingPoly (x y : ℕ) :
    MvPolynomial.eval ![(x : ℚ), (y : ℚ)] cantorPairingPoly = (Nat.cantorPair x y : ℚ) := by
  have h : (2 : ℚ) * (Nat.cantorPair x y : ℚ) =
      ((x : ℚ) + y) * ((x : ℚ) + y + 1) + 2 * y := by exact_mod_cast Nat.two_mul_cantorPair x y
  simp only [cantorPairingPoly_def, map_add, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- Evaluating `cantorPairingPolyTranspose` at `(x, y)` yields `Nat.cantorPair y x`. -/
@[simp] theorem eval_cantorPairingPolyTranspose (x y : ℕ) :
    MvPolynomial.eval ![(x : ℚ), (y : ℚ)] cantorPairingPolyTranspose =
      (Nat.cantorPair y x : ℚ) := by
  have h : (2 : ℚ) * (Nat.cantorPair y x : ℚ) =
      ((y : ℚ) + x) * ((y : ℚ) + x + 1) + 2 * x := by exact_mod_cast Nat.two_mul_cantorPair y x
  simp only [cantorPairingPolyTranspose_def, map_add, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- The two Cantor pairing polynomials are distinct. -/
theorem cantorPairingPoly_ne_transpose : cantorPairingPoly ≠ cantorPairingPolyTranspose := by
  intro h
  have h1 := congrArg (MvPolynomial.eval ![((1 : ℕ) : ℚ), ((0 : ℕ) : ℚ)]) h
  rw [eval_cantorPairingPoly, eval_cantorPairingPolyTranspose] at h1
  norm_num [Nat.cantorPair_def] at h1

/-- `cantorPairingPoly` induces a bijection `ℕ × ℕ → ℕ`. -/
theorem exists_bijection_cantorPairingPoly :
    ∃ f : ℕ × ℕ → ℕ, Function.Bijective f ∧
      ∀ x y : ℕ, MvPolynomial.eval ![(x : ℚ), (y : ℚ)] cantorPairingPoly = (f (x, y) : ℚ) :=
  ⟨Function.uncurry Nat.cantorPair, Nat.bijective_uncurry_cantorPair, eval_cantorPairingPoly⟩

/-- `cantorPairingPolyTranspose` induces a bijection `ℕ × ℕ → ℕ`. -/
theorem exists_bijection_cantorPairingPolyTranspose :
    ∃ f : ℕ × ℕ → ℕ, Function.Bijective f ∧
      ∀ x y : ℕ, MvPolynomial.eval ![(x : ℚ), (y : ℚ)] cantorPairingPolyTranspose =
        (f (x, y) : ℚ) :=
  ⟨fun p ↦ Nat.cantorPair p.2 p.1,
    Nat.bijective_uncurry_cantorPair.comp (Equiv.prodComm ℕ ℕ).bijective,
    eval_cantorPairingPolyTranspose⟩

private noncomputable def quadPolyForm (a b c d e f : ℚ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.C a * MvPolynomial.X 0 ^ 2 + MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1 +
  MvPolynomial.C c * MvPolynomial.X 1 ^ 2 + MvPolynomial.C d * MvPolynomial.X 0 +
  MvPolynomial.C e * MvPolynomial.X 1 + MvPolynomial.C f

private theorem eval_quadPolyForm (a b c d e f x y : ℚ) :
    MvPolynomial.eval ![x, y] (quadPolyForm a b c d e f) =
      a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f := by
  simp only [quadPolyForm, map_add, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem quadPolyForm_eq_monomials (a b c d e f : ℚ) :
    quadPolyForm a b c d e f =
      MvPolynomial.monomial (Finsupp.single 0 2) a +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) b +
      MvPolynomial.monomial (Finsupp.single 1 2) c + MvPolynomial.monomial (Finsupp.single 0 1) d +
      MvPolynomial.monomial (Finsupp.single 1 1) e + MvPolynomial.monomial 0 f := by
  unfold quadPolyForm
  rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.C_mul_X_pow_eq_monomial,
    MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.C_mul_X_eq_monomial,
    MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    mul_one, ← MvPolynomial.monomial_zero']

private theorem finsupp_fin2_sum (m : Fin 2 →₀ ℕ) : m.sum (fun _ k ↦ k) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]

private theorem totalDegree_quadPolyForm_le (a b c d e f : ℚ) :
    (quadPolyForm a b c d e f).totalDegree ≤ 2 := by
  rw [quadPolyForm_eq_monomials]
  have hm11 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).sum (fun _ ↦ id) = 2 := by
    change (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).sum (fun _ k ↦ k) = 2
    rw [finsupp_fin2_sum]
    simp
  repeat refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  all_goals exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp [hm11])

private theorem totalDegree_quadPolyForm_eq_two {a b c d e f : ℚ} (ha : a ≠ 0) :
    (quadPolyForm a b c d e f).totalDegree = 2 := by
  apply le_antisymm (totalDegree_quadPolyForm_le _ _ _ _ _ _)
  have hc : (quadPolyForm a b c d e f).coeff (Finsupp.single 0 2) = a := by
    rw [quadPolyForm_eq_monomials]
    simp [MvPolynomial.coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]
  simpa [finsupp_fin2_sum] using MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact ha) : Finsupp.single (0 : Fin 2) 2 ∈ _)

/-- `cantorPairingPoly` has total degree `2`. -/
theorem totalDegree_cantorPairingPoly : cantorPairingPoly.totalDegree = 2 := by
  rw [show cantorPairingPoly = quadPolyForm (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) 0 by
    simp [cantorPairingPoly_def, quadPolyForm]]
  exact totalDegree_quadPolyForm_eq_two (by norm_num)

/-- `cantorPairingPolyTranspose` has total degree `2`. -/
theorem totalDegree_cantorPairingPolyTranspose : cantorPairingPolyTranspose.totalDegree = 2 := by
  rw [show cantorPairingPolyTranspose = quadPolyForm (1 / 2) 1 (1 / 2) (3 / 2) (1 / 2) 0 by
    simp [cantorPairingPolyTranspose_def, quadPolyForm]]
  exact totalDegree_quadPolyForm_eq_two (by norm_num)

private theorem eq_quadPolyForm_of_totalDegree_le_two (P : MvPolynomial (Fin 2) ℚ)
    (hdeg : P.totalDegree ≤ 2) : ∃ a b c d e f : ℚ, P = quadPolyForm a b c d e f := by
  refine ⟨P.coeff (Finsupp.single 0 2), P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1),
    P.coeff (Finsupp.single 1 2), P.coeff (Finsupp.single 0 1),
    P.coeff (Finsupp.single 1 1), P.coeff 0, ?_⟩
  ext m
  by_cases hm : m 0 + m 1 ≤ 2
  · have hm0 : m 0 ≤ 2 := by omega
    have hm1 : m 1 ≤ 2 := by omega
    have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
      ext k
      fin_cases k <;> simp
    rw [quadPolyForm_eq_monomials]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial]
    interval_cases h0 : m 0 <;> interval_cases h1 : m 1
    all_goals try omega
    all_goals
      subst hm_eq
      simp [Finsupp.ext_iff, Fin.forall_fin_two]
  · have hzero : ∀ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ 2 → Q.coeff m = 0 := fun Q hQ ↦ by
      by_contra hne
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      rw [finsupp_fin2_sum] at hle
      omega
    rw [hzero P hdeg, hzero _ (totalDegree_quadPolyForm_le _ _ _ _ _ _)]

private theorem extract_int_coeffs {a b c d e f : ℚ} {g : ℕ × ℕ → ℕ}
    (heval : ∀ x y : ℕ, MvPolynomial.eval ![(x : ℚ), (y : ℚ)] (quadPolyForm a b c d e f) =
      (g (x, y) : ℚ)) :
    ∃ (A B C D E : ℤ) (f₀ : ℕ),
      (2 * a = A ∧ b = B ∧ 2 * c = C ∧ 2 * d = D ∧ 2 * e = E ∧ f = f₀) ∧
      (2 ∣ A + D) ∧ (2 ∣ C + E) ∧
      (∀ x y : ℕ,
        BinaryQuadraticLattice.binaryQuadVal A B C D E f₀ x y = 2 * (g (x, y) : ℤ)) := by
  have h00 := heval 0 0
  have h10 := heval 1 0
  have h20 := heval 2 0
  have h01 := heval 0 1
  have h02 := heval 0 2
  have h11 := heval 1 1
  simp only [eval_quadPolyForm, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at h00 h10 h20 h01 h02 h11
  set f₀ := g (0, 0)
  set A : ℤ := (g (2, 0) : ℤ) - 2 * g (1, 0) + g (0, 0)
  set C : ℤ := (g (0, 2) : ℤ) - 2 * g (0, 1) + g (0, 0)
  set B : ℤ := (g (1, 1) : ℤ) - g (1, 0) - g (0, 1) + g (0, 0)
  set D : ℤ := 2 * ((g (1, 0) : ℤ) - g (0, 0)) - A
  set E : ℤ := 2 * ((g (0, 1) : ℤ) - g (0, 0)) - C
  have hf : f = f₀ := by linarith
  have hA : 2 * a = A := by simp only [A]; push_cast; linarith
  have hC : 2 * c = C := by simp only [C]; push_cast; linarith
  have hB : b = B := by simp only [B]; push_cast; linarith
  have hD : 2 * d = D := by simp only [D]; push_cast; linarith
  have hE : 2 * e = E := by simp only [E]; push_cast; linarith
  refine ⟨A, B, C, D, E, f₀, ⟨hA, hB, hC, hD, hE, hf⟩,
    ⟨(g (1, 0) : ℤ) - g (0, 0), by omega⟩, ⟨(g (0, 1) : ℤ) - g (0, 0), by omega⟩, fun x y ↦ ?_⟩
  have hxy := heval x y
  rw [eval_quadPolyForm] at hxy
  exact_mod_cast (show ((BinaryQuadraticLattice.binaryQuadVal A B C D E f₀ x y : ℤ) : ℚ) =
    ((2 * (g (x, y) : ℤ) : ℤ) : ℚ) by
    simp only [BinaryQuadraticLattice.binaryQuadVal_def]
    push_cast
    rw [← hA, ← hB, ← hC, ← hD, ← hE, ← hf]
    linarith)

private lemma binaryQuadVal_swap (A B C D E : ℤ) (f₀ x y : ℕ) :
    BinaryQuadraticLattice.binaryQuadVal C B A E D f₀ x y =
      BinaryQuadraticLattice.binaryQuadVal A B C D E f₀ y x := by
  simp only [BinaryQuadraticLattice.binaryQuadVal_def]
  ring

private lemma quadVal_unit_linear_ge_one {D E : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ}
    (hinj : Function.Injective g)
    (hg : ∀ x y : ℕ, BinaryQuadraticLattice.binaryQuadVal 1 1 1 D E f₀ x y = 2 * (g (x, y) : ℤ))
    (hpar : 2 ∣ 1 + D) : 1 ≤ D := by
  by_contra hle
  rcases hpar with ⟨m, hm⟩
  set x₀ := (-D).toNat
  have h1 := hg x₀ 0
  have h0 := hg 0 0
  have heq : BinaryQuadraticLattice.binaryQuadVal 1 1 1 D E f₀ x₀ 0 =
      BinaryQuadraticLattice.binaryQuadVal 1 1 1 D E f₀ 0 0 := by
    simp only [BinaryQuadraticLattice.binaryQuadVal_def, Nat.cast_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, one_mul]
    rw [show (x₀ : ℤ) = -D by omega]
    ring
  rw [heq] at h1
  have hfst := congrArg Prod.fst (hinj (by omega : g (x₀, 0) = g (0, 0)))
  omega

/-- **Rational-Coefficient Fueter–Pólya Theorem**: The only polynomials `P ∈ ℚ[x, y]` of total
degree at most `2` that restrict to a bijection `ℕ × ℕ → ℕ` are the two Cantor quadratic pairing
polynomials `cantorPairingPoly` and `cantorPairingPolyTranspose`. -/
theorem fueterPolya_rationalQuadratic_cantorUniqueness (P : MvPolynomial (Fin 2) ℚ)
    (hdeg : P.totalDegree ≤ 2) (f : ℕ × ℕ → ℕ) (hbij : Function.Bijective f)
    (heval : ∀ x y : ℕ, MvPolynomial.eval ![(x : ℚ), (y : ℚ)] P = (f (x, y) : ℚ)) :
    P = cantorPairingPoly ∨ P = cantorPairingPolyTranspose := by
  -- Step 1: Write `P` in quadratic coordinates and extract scaled integer form `Q = 2 * f`.
  obtain ⟨a, b, c, d, e, k, rfl⟩ := eq_quadPolyForm_of_totalDegree_le_two P hdeg
  obtain ⟨A, B, C, D, E, f₀, ⟨hA, hB, hC, hD, hE, hk⟩, hAD, hCE, hg⟩ := extract_int_coeffs heval
  have hbij_swap : Function.Bijective (f ∘ Equiv.prodComm ℕ ℕ) :=
    hbij.comp (Equiv.prodComm ℕ ℕ).bijective
  have hg_swap : ∀ x y : ℕ,
      BinaryQuadraticLattice.binaryQuadVal C B A E D f₀ x y =
        2 * ((f ∘ Equiv.prodComm ℕ ℕ) (x, y) : ℤ) := fun x y ↦ by
    simpa only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      binaryQuadVal_swap] using hg y x
  -- Step 2: Establish `A > 0`, `C > 0`, and exclude the negative parabolic regime.
  have hA_pos : 0 < A :=
    lt_of_le_of_ne (by simpa using BinaryQuadraticLattice.binaryQuadForm_nonneg hg 1 0) fun h0 ↦
      BinaryQuadraticLattice.binaryQuadVal_ne_zero_left hbij.1 (h0 ▸ hg)
  have hC_pos : 0 < C :=
    lt_of_le_of_ne (by simpa using BinaryQuadraticLattice.binaryQuadForm_nonneg hg 0 1) fun h0 ↦
      BinaryQuadraticLattice.binaryQuadVal_ne_zero_left hbij_swap.1 (h0 ▸ hg_swap)
  have hB_ge : 0 ≤ B ∨ B ^ 2 < A * C := by
    by_cases hB0 : 0 ≤ B
    · exact Or.inl hB0
    · push Not at hB0
      have hle : B ^ 2 ≤ A * C := by
        have hq := BinaryQuadraticLattice.binaryQuadForm_nonneg hg (-B).toNat A.toNat
        rw [show ((-B).toNat : ℤ) = -B by omega, show (A.toNat : ℤ) = A by omega] at hq
        nlinarith only [hA_pos, hq]
      exact Or.inr
        (lt_of_le_of_ne hle fun heq ↦
          BinaryQuadraticLattice.binaryQuadVal_not_parabolic_neg hbij.1 hg hA_pos hB0 heq)
  -- Step 3: Apply the discriminant trichotomy to force `A = B = C = 1`.
  have hunit : A = 1 ∧ B = 1 ∧ C = 1 := by
    rcases lt_trichotomy (B ^ 2) (A * C) with hlt | heq | hgt
    · exact False.elim (BinaryQuadraticLattice.binaryQuadVal_not_elliptic hbij hg hA_pos hC_pos hlt)
    · exact BinaryQuadraticLattice.binaryQuadVal_parabolic_unit hbij hg hA_pos hC_pos
        (by rcases hB_ge with h | h <;> nlinarith) heq
    · exact False.elim (BinaryQuadraticLattice.binaryQuadVal_not_hyperbolic hbij hg hA_pos hC_pos
        (by rcases hB_ge with h | h <;> nlinarith) hgt)
  rcases hunit with ⟨rfl, rfl, rfl⟩
  -- Step 4: Force `1 ≤ D, E` and conclude via nonnegative Fueter–Pólya uniqueness.
  have hD1 : 1 ≤ D := quadVal_unit_linear_ge_one hbij.1 hg hAD
  have hE1 : 1 ≤ E := quadVal_unit_linear_ge_one hbij_swap.1 hg_swap hCE
  have hreal : ∀ x y : ℕ, ((Equiv.ofBijective f hbij (x, y) : ℕ) : ℝ) =
      (a : ℝ) * (x : ℝ) ^ 2 + (b : ℝ) * (x : ℝ) * (y : ℝ) + (c : ℝ) * (y : ℝ) ^ 2 +
        (d : ℝ) * (x : ℝ) + (e : ℝ) * (y : ℝ) + (k : ℝ) := fun x y ↦ by
    have hxy := heval x y
    rw [eval_quadPolyForm, sq, sq] at hxy
    have hR := (congrArg (Rat.cast (K := ℝ)) hxy).symm
    simpa [Equiv.ofBijective_apply, sq] using hR
  have hnn : (0 : ℝ) ≤ a ∧ (0 : ℝ) ≤ b ∧ (0 : ℝ) ≤ c ∧ (0 : ℝ) ≤ d ∧ (0 : ℝ) ≤ e ∧ (0 : ℝ) ≤ k := by
    have ha : a = 1 / 2 := by norm_num at hA; linarith
    have hc : c = 1 / 2 := by norm_num at hC; linarith
    have hd : (0 : ℚ) ≤ d := by
      have hDQ : (1 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD1
      linarith
    have he : (0 : ℚ) ≤ e := by
      have hEQ : (1 : ℚ) ≤ (E : ℚ) := by exact_mod_cast hE1
      linarith
    exact ⟨by rw [ha]; norm_num, by rw [show b = 1 by simpa using hB]; norm_num,
      by rw [hc]; norm_num, by exact_mod_cast hd, by exact_mod_cast he, by rw [hk]; positivity⟩
  rcases Logic.ArithmeticCodingDenumerable.fueterPolya_uniqueness_nonneg
      hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2.1 hnn.2.2.2.2.1 hnn.2.2.2.2.2
      (Equiv.ofBijective f hbij) hreal with
    ⟨ha, hb, hc, hd, he, hf, _⟩ | ⟨ha, hb, hc, hd, he, hf, _⟩
  · left
    rw [show a = 1 / 2 from Rat.cast_injective (α := ℝ) (by push_cast; exact ha),
      show b = 1 from Rat.cast_injective (α := ℝ) (by push_cast; exact hb),
      show c = 1 / 2 from Rat.cast_injective (α := ℝ) (by push_cast; exact hc),
      show d = 1 / 2 from Rat.cast_injective (α := ℝ) (by push_cast; exact hd),
      show e = 3 / 2 from Rat.cast_injective (α := ℝ) (by push_cast; exact he),
      show k = 0 from Rat.cast_injective (α := ℝ) (by push_cast; exact hf)]
    simp only [quadPolyForm, cantorPairingPoly_def, map_zero, map_one, one_mul, add_zero]
  · right
    rw [show a = 1 / 2 from Rat.cast_injective (α := ℝ) (by push_cast; exact ha),
      show b = 1 from Rat.cast_injective (α := ℝ) (by push_cast; exact hb),
      show c = 1 / 2 from Rat.cast_injective (α := ℝ) (by push_cast; exact hc),
      show d = 3 / 2 from Rat.cast_injective (α := ℝ) (by push_cast; exact hd),
      show e = 1 / 2 from Rat.cast_injective (α := ℝ) (by push_cast; exact he),
      show k = 0 from Rat.cast_injective (α := ℝ) (by push_cast; exact hf)]
    simp only [quadPolyForm, cantorPairingPolyTranspose_def, map_zero, map_one, one_mul, add_zero]

/-- Complete `↔` classification of rational quadratic pairing polynomials on `ℕ × ℕ`. -/
theorem fueterPolya_rationalQuadratic_iff (P : MvPolynomial (Fin 2) ℚ)
    (hdeg : P.totalDegree ≤ 2) :
    (∃ f : ℕ × ℕ → ℕ, Function.Bijective f ∧
      ∀ x y : ℕ, MvPolynomial.eval ![(x : ℚ), (y : ℚ)] P = (f (x, y) : ℚ)) ↔
    P = cantorPairingPoly ∨ P = cantorPairingPolyTranspose := by
  constructor
  · rintro ⟨f, hbij, heval⟩
    exact fueterPolya_rationalQuadratic_cantorUniqueness P hdeg f hbij heval
  · rintro (rfl | rfl)
    · exact exists_bijection_cantorPairingPoly
    · exact exists_bijection_cantorPairingPolyTranspose

end PaperLib.MvPolynomial

end FueterPolya
