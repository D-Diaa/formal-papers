module

public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Matrix
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.List.Shortlex
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Calkin–Wilf Enumeration, Length-Lex Indexing, and $SL_2$-Monoid Realization

This module develops the Calkin–Wilf enumeration of the positive rationals `ℚ_{>0}`, its
equivalence with Dijkstra's `PaperLib.Nat.fusc` sequence, the length-lex bijection between finite
binary words `List Bool` (`false < true`) and `ℕ`, the free-monoid realization in `SL(2, R)` via
the shear generators $L = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ and
$R = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, and Fibonacci depth bounds.

## Main definitions

- **Length-lex indexing (`PaperLib.Nat`)**: `PaperLib.Nat.lengthLexRank`,
  `PaperLib.Nat.ofLengthLexRank`, `PaperLib.Nat.lengthLexEquiv`.
- **Calkin–Wilf enumeration (`PaperLib.Rat`)**: `PaperLib.Rat.calkinWilfEnum`,
  `PaperLib.Rat.calkinWilfEquiv`, `PaperLib.Rat.calkinWilfVal`, `PaperLib.Rat.calkinWilfWordEquiv`.
- **$SL_2$ free-monoid realization (`PaperLib.Matrix.SpecialLinearGroup`)**:
  `PaperLib.Matrix.SpecialLinearGroup.cwGenL`, `PaperLib.Matrix.SpecialLinearGroup.cwGenR`,
  `PaperLib.Matrix.SpecialLinearGroup.cwWordHom`.

## Main results

- **Length-lex indexing (`PaperLib.Nat`)**: `PaperLib.Nat.lengthLexRank_lt_iff_shortlex`,
  `PaperLib.Nat.lengthLexRank_eq_two_pow_sub_one_add`, `PaperLib.Nat.lengthLexRank_false_cons_le`,
  `PaperLib.Nat.ofLengthLexRank_lengthLexRank`, `PaperLib.Nat.lengthLexRank_ofLengthLexRank`.
- **Fibonacci & `fusc` bounds (`PaperLib.Nat`)**: `PaperLib.Nat.fusc_two_pow_add_one`,
  `PaperLib.Nat.fusc_le_fib_of_lt_two_pow`, `PaperLib.Nat.exists_fusc_eq_fib_of_left_half`,
  `PaperLib.Nat.existsUnique_fusc_succ_pair`.
- **Calkin–Wilf bijection & bounds (`PaperLib.Rat`)**:
  `PaperLib.Rat.calkinWilfVal_eq_calkinWilfEnum`, `PaperLib.Rat.calkinWilfEnum_bijective`,
  `PaperLib.Rat.calkinWilfVal_bijective`, `PaperLib.Rat.calkinWilfEnum_two_pow_sub_one`,
  `PaperLib.Rat.exists_calkinWilfEnum_den_eq`, `PaperLib.Rat.den_calkinWilfEnum_le_fib`,
  `PaperLib.Rat.exists_calkinWilfEnum_den_eq_fib_lt`.
- **$SL_2$ free-monoid realization (`PaperLib.Matrix.SpecialLinearGroup`)**:
  `PaperLib.Matrix.SpecialLinearGroup.mulVec_one_one_cwWordHom_reverse`,
  `PaperLib.Matrix.SpecialLinearGroup.cwWordHom_injective`.

## References

- N. Calkin and H. S. Wilf, *Recounting the Rationals*, Amer. Math. Monthly **107** (2000),
  360–363, DOI `10.1080/00029890.2000.12005205`.
- B. Bates, M. Bunder, and K. Tognetti, *Linking the Calkin–Wilf and Stern–Brocot trees*,
  European J. Combin. **31** (2010), 1637–1661, DOI `10.1016/j.ejc.2010.04.002`.
- S. Northshield, *Stern's Diatomic Sequence 0, 1, 1, 2, 1, 3, 2, 3, 1, 4, ...*,
  Amer. Math. Monthly **117** (2010), DOI `10.4169/000298910x496714`.
- J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  DOI `10.1017/cbo9780511546563`.
- M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  DOI `10.1017/cbo9781107326019`.
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Length-Lex Rank on Binary Words -/

private def bigEndianVal : List Bool → ℕ :=
  List.foldl (fun k b ↦ 2 * k + cond b 1 0) 0

private lemma bigEndianVal_nil : bigEndianVal [] = 0 := rfl

private lemma bigEndianVal_append (w : List Bool) (b : Bool) :
    bigEndianVal (w ++ [b]) = 2 * bigEndianVal w + cond b 1 0 := by
  simp [bigEndianVal, List.foldl_append]

private lemma bigEndianVal_cons (b : Bool) (w : List Bool) :
    bigEndianVal (b :: w) = cond b 1 0 * 2 ^ w.length + bigEndianVal w := by
  induction w using List.reverseRecOn with
  | nil => cases b <;> rfl
  | append_singleton w' c ih =>
    rw [← List.cons_append, bigEndianVal_append, ih, bigEndianVal_append, List.length_append,
      List.length_singleton, pow_succ]
    ring

private lemma bigEndianVal_lt_two_pow (w : List Bool) : bigEndianVal w < 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [bigEndianVal_nil]
  | append_singleton w b ih =>
    rw [bigEndianVal_append, List.length_append, List.length_singleton, pow_succ]
    cases b <;> simp only [cond] <;> omega

private lemma sternBinaryWord_length_bigEndianVal (w : List Bool) :
    PaperLib.sternBinaryWord w.length (bigEndianVal w) = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [List.length_append, List.length_singleton, bigEndianVal_append,
      PaperLib.sternBinaryWord_succ]
    cases b
    · have hd : (2 * bigEndianVal w + 0) / 2 = bigEndianVal w := by omega
      have hm : (2 * bigEndianVal w + 0) % 2 = 0 := by omega
      simpa [cond, hd, hm]
    · have hd : (2 * bigEndianVal w + 1) / 2 = bigEndianVal w := by omega
      have hm : (2 * bigEndianVal w + 1) % 2 = 1 := by omega
      simpa [cond, hd, hm]

private lemma lex_iff_bigEndianVal_lt {u v : List Bool} (hlen : u.length = v.length) :
    List.Lex (· < ·) u v ↔ bigEndianVal u < bigEndianVal v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [bigEndianVal_nil]
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [bigEndianVal_cons, bigEndianVal_cons, hlen]
      have hu := bigEndianVal_lt_two_pow u
      have hv := bigEndianVal_lt_two_pow v
      rw [hlen] at hu
      cases a <;> cases b <;> simp only [cond]
      · rw [List.lex_cons_iff, ih hlen]; omega
      · constructor
        · intro _; omega
        · intro _; exact List.Lex.rel (by decide)
      · constructor
        · intro h
          cases h with
          | rel hab => cases (by decide : ¬ ((true : Bool) < false)) hab
        · intro h; omega
      · rw [List.lex_cons_iff, ih hlen]; omega

/-- Breadth-first (length-lex, `false < true`) 0-based rank of a finite binary word
`w : List Bool`, satisfying `lengthLexRank [] = 0`,
`lengthLexRank (w ++ [false]) = 2 * lengthLexRank w + 1`, and
`lengthLexRank (w ++ [true]) = 2 * lengthLexRank w + 2`. -/
@[expose] def lengthLexRank : List Bool → ℕ :=
  List.foldl (fun k b ↦ 2 * k + cond b 2 1) 0

/-- Definitional unfolding of `Nat.lengthLexRank`. -/
theorem lengthLexRank_def (w : List Bool) :
    lengthLexRank w = w.foldl (fun k b ↦ 2 * k + cond b 2 1) 0 := by rfl

@[simp, grind =]
theorem lengthLexRank_nil : lengthLexRank [] = 0 := by rfl

@[simp, grind =]
theorem lengthLexRank_append_false (w : List Bool) :
    lengthLexRank (w ++ [false]) = 2 * lengthLexRank w + 1 := by
  simp [lengthLexRank, List.foldl_append]

@[simp, grind =]
theorem lengthLexRank_append_true (w : List Bool) :
    lengthLexRank (w ++ [true]) = 2 * lengthLexRank w + 2 := by
  simp [lengthLexRank, List.foldl_append]

/-- Explicit decomposition `lengthLexRank (PaperLib.sternBinaryWord n k) = 2 ^ n - 1 + k`. -/
theorem lengthLexRank_eq_two_pow_sub_one_add (n k : ℕ) (hk : k < 2 ^ n) :
    lengthLexRank (PaperLib.sternBinaryWord n k) = 2 ^ n - 1 + k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by simp at hk; omega
    subst this; simp
  | succ n ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm : m < 2 ^ n := by rw [pow_succ'] at hk; omega
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [PaperLib.sternBinaryWord_succ_two_mul, lengthLexRank_append_false, ih m hm, pow_succ']
      omega
    · have hm : m < 2 ^ n := by rw [pow_succ'] at hk; omega
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [PaperLib.sternBinaryWord_succ_two_mul_add_one, lengthLexRank_append_true, ih m hm,
        pow_succ']
      omega

private theorem lengthLexRank_eq_formula (w : List Bool) :
    lengthLexRank w = 2 ^ w.length - 1 + bigEndianVal w := by
  conv_lhs => rw [← sternBinaryWord_length_bigEndianVal w]
  exact lengthLexRank_eq_two_pow_sub_one_add w.length (bigEndianVal w) (bigEndianVal_lt_two_pow w)

/-- Lower dyadic level bound: `2 ^ w.length - 1 ≤ lengthLexRank w`. -/
theorem lengthLexRank_ge_two_pow_sub_one (w : List Bool) :
    2 ^ w.length - 1 ≤ lengthLexRank w := by
  rw [lengthLexRank_eq_formula]; omega

/-- Upper dyadic level bound: `lengthLexRank w < 2 ^ (w.length + 1) - 1`. -/
theorem lengthLexRank_lt_two_pow_succ_sub_one (w : List Bool) :
    lengthLexRank w < 2 ^ (w.length + 1) - 1 := by
  rw [lengthLexRank_eq_formula, pow_succ']
  have h1 := bigEndianVal_lt_two_pow w
  have h2 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  omega

/-- Order-isomorphism property: `List.Shortlex (· < ·) u v ↔ lengthLexRank u < lengthLexRank v`. -/
theorem lengthLexRank_lt_iff_shortlex (u v : List Bool) :
    lengthLexRank u < lengthLexRank v ↔ List.Shortlex (· < ·) u v := by
  rw [List.shortlex_def]
  rcases Nat.lt_trichotomy u.length v.length with hlt | heq | hgt
  · constructor
    · intro _; exact Or.inl hlt
    · intro _
      have h1 := lengthLexRank_lt_two_pow_succ_sub_one u
      have h2 := lengthLexRank_ge_two_pow_sub_one v
      have hp : 2 ^ (u.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by omega) hlt
      omega
  · rw [lex_iff_bigEndianVal_lt heq, lengthLexRank_eq_formula u, lengthLexRank_eq_formula v, heq]
    omega
  · constructor
    · intro h
      have h1 := lengthLexRank_lt_two_pow_succ_sub_one v
      have h2 := lengthLexRank_ge_two_pow_sub_one u
      have hp : 2 ^ (v.length + 1) ≤ 2 ^ u.length := Nat.pow_le_pow_right (by omega) hgt
      omega
    · rintro (h | ⟨h, _⟩) <;> omega

/-- Inverse of `Nat.lengthLexRank`, reconstructing a binary word `List Bool` from its 0-based
length-lex rank. -/
def ofLengthLexRank : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    if (n + 1) % 2 = 1 then
      ofLengthLexRank (n / 2) ++ [false]
    else
      ofLengthLexRank ((n - 1) / 2) ++ [true]
termination_by n => n

@[simp, grind =]
theorem ofLengthLexRank_zero : ofLengthLexRank 0 = [] := by simp [ofLengthLexRank]

@[simp, grind =]
theorem ofLengthLexRank_two_mul_add_one (k : ℕ) :
    ofLengthLexRank (2 * k + 1) = ofLengthLexRank k ++ [false] := by
  rw [ofLengthLexRank]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  simp [hmod]

@[simp, grind =]
theorem ofLengthLexRank_two_mul_add_two (k : ℕ) :
    ofLengthLexRank (2 * k + 2) = ofLengthLexRank k ++ [true] := by
  have heq : 2 * k + 2 = (2 * k + 1) + 1 := by omega
  rw [heq, ofLengthLexRank]
  have hmod : (2 * k + 2) % 2 ≠ 1 := by omega
  simp [hmod]

/-- Left-inverse identity `ofLengthLexRank (lengthLexRank w) = w`. -/
@[simp, grind =]
theorem ofLengthLexRank_lengthLexRank (w : List Bool) :
    ofLengthLexRank (lengthLexRank w) = w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    cases b
    · rw [lengthLexRank_append_false, ofLengthLexRank_two_mul_add_one, ih]
    · rw [lengthLexRank_append_true, ofLengthLexRank_two_mul_add_two, ih]

/-- Right-inverse identity `lengthLexRank (ofLengthLexRank n) = n`. -/
@[simp, grind =]
theorem lengthLexRank_ofLengthLexRank (n : ℕ) :
    lengthLexRank (ofLengthLexRank n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp
    · rcases Nat.even_or_odd' (m + 1) with ⟨k, hk | hk⟩
      · rcases k with _ | k'
        · omega
        · have h2 : m + 1 = 2 * k' + 2 := by omega
          rw [h2, ofLengthLexRank_two_mul_add_two, lengthLexRank_append_true, ih k' (by omega)]
      · have h2 : m + 1 = 2 * k + 1 := by omega
        rw [h2, ofLengthLexRank_two_mul_add_one, lengthLexRank_append_false, ih k (by omega)]

/-- Injectivity of `Nat.lengthLexRank`. -/
theorem lengthLexRank_injective : Function.Injective lengthLexRank := by
  intro u v h
  simpa using congrArg ofLengthLexRank h

/-- Surjectivity of `Nat.lengthLexRank`. -/
theorem lengthLexRank_surjective : Function.Surjective lengthLexRank :=
  fun n ↦ ⟨ofLengthLexRank n, lengthLexRank_ofLengthLexRank n⟩

/-- Canonical equivalence `List Bool ≃ ℕ` matching breadth-first length-lex order
(`false < true`). -/
@[expose] def lengthLexEquiv : List Bool ≃ ℕ where
  toFun := lengthLexRank
  invFun := ofLengthLexRank
  left_inv := ofLengthLexRank_lengthLexRank
  right_inv := lengthLexRank_ofLengthLexRank

@[simp, grind =]
theorem lengthLexEquiv_apply (w : List Bool) : lengthLexEquiv w = lengthLexRank w := by rfl

@[simp, grind =]
theorem lengthLexEquiv_symm_apply (n : ℕ) : lengthLexEquiv.symm n = ofLengthLexRank n := by rfl

/-- Upper bound for `lengthLexRank` when `w` begins with `false`:
`lengthLexRank (false :: w) ≤ 3 * 2 ^ w.length - 2`. -/
theorem lengthLexRank_false_cons_le (w : List Bool) :
    lengthLexRank (false :: w) ≤ 3 * 2 ^ w.length - 2 := by
  rw [lengthLexRank_eq_formula, List.length_cons, bigEndianVal_cons]
  have h1 := bigEndianVal_lt_two_pow w
  have h2 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  rw [pow_succ']
  simp only [cond]
  omega

/-! ### Fibonacci Depth Bounds and Unique Consecutive `fusc` Pairs -/

/-- Evaluation of `PaperLib.Nat.fusc` at `2 ^ k + 1`: `PaperLib.Nat.fusc (2 ^ k + 1) = k + 1`. -/
@[simp, grind =]
theorem fusc_two_pow_add_one (k : ℕ) : PaperLib.Nat.fusc (2 ^ k + 1) = k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', PaperLib.Nat.fusc_two_mul_add_one, PaperLib.Nat.fusc_two_pow, ih]
    omega

private lemma vecMul_one_one_sternWordMatrix_eq_fusc (w : List Bool) :
    Matrix.vecMul ![(1 : ℕ), 1] (PaperLib.sternWordMatrix ℕ w) =
      ![PaperLib.Nat.fusc (lengthLexRank w + 1), PaperLib.Nat.fusc (lengthLexRank w + 2)] := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [PaperLib.sternWordMatrix_append, ← Matrix.vecMul_vecMul, ih]
    cases b
    · simp only [PaperLib.sternWordMatrix_singleton, PaperLib.sternLetterMatrix_false,
        PaperLib.vecMul_sternMatrixL, lengthLexRank_append_false]
      ext j; fin_cases j
      · change PaperLib.Nat.fusc (lengthLexRank w + 1) =
          PaperLib.Nat.fusc (2 * (lengthLexRank w + 1))
        rw [PaperLib.Nat.fusc_two_mul]
      · change PaperLib.Nat.fusc (lengthLexRank w + 1) + PaperLib.Nat.fusc (lengthLexRank w + 2) =
          PaperLib.Nat.fusc (2 * (lengthLexRank w + 1) + 1)
        rw [PaperLib.Nat.fusc_two_mul_add_one]
    · simp only [PaperLib.sternWordMatrix_singleton, PaperLib.sternLetterMatrix_true,
        PaperLib.vecMul_sternMatrixR, lengthLexRank_append_true]
      ext j; fin_cases j
      · change PaperLib.Nat.fusc (lengthLexRank w + 1) + PaperLib.Nat.fusc (lengthLexRank w + 2) =
          PaperLib.Nat.fusc (2 * (lengthLexRank w + 1) + 1)
        rw [PaperLib.Nat.fusc_two_mul_add_one]
      · change PaperLib.Nat.fusc (lengthLexRank w + 2) =
          PaperLib.Nat.fusc (2 * (lengthLexRank w + 2))
        rw [PaperLib.Nat.fusc_two_mul]

private lemma vecMul_one_one_le_fib (w : List Bool) :
    let v := Matrix.vecMul ![(1 : ℕ), 1] (PaperLib.sternWordMatrix ℕ w)
    v 0 ≤ fib (w.length + 2) ∧ v 1 ≤ fib (w.length + 2) ∧
      v 0 + v 1 ≤ fib (w.length + 3) := by
  induction w using List.reverseRecOn with
  | nil => simp [fib_add_two]
  | append_singleton w b ih =>
    dsimp only at ih ⊢
    rw [PaperLib.sternWordMatrix_append, ← Matrix.vecMul_vecMul, List.length_append,
      List.length_singleton, show w.length + 1 + 2 = w.length + 3 by omega,
      show w.length + 1 + 3 = w.length + 4 by omega]
    have hfib : fib (w.length + 2) + fib (w.length + 3) = fib (w.length + 4) :=
      (fib_add_two (n := w.length + 2)).symm
    have hmono : fib (w.length + 2) ≤ fib (w.length + 3) := fib_le_fib_succ
    cases b
    · simp only [PaperLib.sternWordMatrix_singleton, PaperLib.sternLetterMatrix_false]
      have hv : Matrix.vecMul (Matrix.vecMul ![1, 1] (PaperLib.sternWordMatrix ℕ w))
          (PaperLib.sternMatrixL ℕ) =
          ![(Matrix.vecMul ![1, 1] (PaperLib.sternWordMatrix ℕ w)) 0,
            (Matrix.vecMul ![1, 1] (PaperLib.sternWordMatrix ℕ w)) 0 +
              (Matrix.vecMul ![1, 1] (PaperLib.sternWordMatrix ℕ w)) 1] := by
        ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rw [hv]
      exact ⟨ih.1.trans hmono, ih.2.2, by dsimp; omega⟩
    · simp only [PaperLib.sternWordMatrix_singleton, PaperLib.sternLetterMatrix_true]
      have hv : Matrix.vecMul (Matrix.vecMul ![1, 1] (PaperLib.sternWordMatrix ℕ w))
          (PaperLib.sternMatrixR ℕ) =
          ![(Matrix.vecMul ![1, 1] (PaperLib.sternWordMatrix ℕ w)) 0 +
              (Matrix.vecMul ![1, 1] (PaperLib.sternWordMatrix ℕ w)) 1,
            (Matrix.vecMul ![1, 1] (PaperLib.sternWordMatrix ℕ w)) 1] := by
        ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rw [hv]
      exact ⟨ih.2.2, ih.2.1.trans hmono, by dsimp; omega⟩

/-- Fibonacci depth bound on `PaperLib.Nat.fusc`: for every `k` and `m < 2 ^ (k + 1)`,
`PaperLib.Nat.fusc (m + 1) ≤ Nat.fib (k + 2)`. -/
theorem fusc_le_fib_of_lt_two_pow {k m : ℕ} (hm : m < 2 ^ (k + 1)) :
    PaperLib.Nat.fusc (m + 1) ≤ fib (k + 2) := by
  rcases m with _ | m'
  · have : 1 ≤ fib (k + 2) := fib_pos.mpr (by omega)
    simpa using this
  · set w := ofLengthLexRank m'
    have hw_rank : lengthLexRank w = m' := lengthLexRank_ofLengthLexRank m'
    have hw_len : w.length ≤ k := by
      by_contra hgt
      have hge : k + 1 ≤ w.length := by omega
      have hpow : 2 ^ (k + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) hge
      have hrank := lengthLexRank_ge_two_pow_sub_one w
      rw [hw_rank] at hrank
      omega
    have hv := vecMul_one_one_le_fib w
    have hvec := vecMul_one_one_sternWordMatrix_eq_fusc w
    have h1 : (Matrix.vecMul ![1, 1] (PaperLib.sternWordMatrix ℕ w)) 1 =
        PaperLib.Nat.fusc (m' + 2) := by
      rw [hvec, hw_rank]; rfl
    have hf1 : PaperLib.Nat.fusc (m' + 2) ≤ fib (w.length + 2) := h1 ▸ hv.2.1
    exact hf1.trans (fib_mono (by omega))

private def fibAltAux : ℕ → List Bool
  | 0 => []
  | 1 => [false]
  | k + 2 => fibAltAux k ++ [true, false]

private lemma fibAltAux_length (k : ℕ) : (fibAltAux k).length = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k'
    · rfl
    · rfl
    · simp [fibAltAux, ih k' (by omega)]

private lemma fibAltAux_vecMul (k : ℕ) :
    Matrix.vecMul ![(1 : ℕ), 1] (PaperLib.sternWordMatrix ℕ (fibAltAux k)) =
      ![fib (k + 1), fib (k + 2)] := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k'
    · simp [fibAltAux]
    · simp [fibAltAux, fib_add_two]
    · rw [fibAltAux, PaperLib.sternWordMatrix_append, ← Matrix.vecMul_vecMul, ih k' (by omega)]
      have htf : PaperLib.sternWordMatrix ℕ [true, false] =
          PaperLib.sternMatrixR ℕ * PaperLib.sternMatrixL ℕ := by
        simp [PaperLib.sternWordMatrix_cons]
      rw [htf, ← Matrix.vecMul_vecMul, PaperLib.vecMul_sternMatrixR,
        PaperLib.vecMul_sternMatrixL]
      have h3 : fib (k' + 1) + fib (k' + 2) = fib (k' + 3) :=
        (fib_add_two (n := k' + 1)).symm
      have h4 : fib (k' + 3) + fib (k' + 2) = fib (k' + 4) := by
        rw [add_comm]; exact (fib_add_two (n := k' + 2)).symm
      ext j; fin_cases j
      · dsimp; rw [show k' + 2 + 1 = k' + 3 by omega, h3]
      · dsimp; rw [show k' + 2 + 2 = k' + 4 by omega, ← h4, ← h3]

/-- Witness realizing `PaperLib.Nat.fusc (m + 2) = Nat.fib (k + 2)` in the left half of level `k`
(`m ≤ 3 * 2 ^ (k - 1) - 2`) for every `k ≥ 2`. -/
theorem exists_fusc_eq_fib_of_left_half {k : ℕ} (hk : 2 ≤ k) :
    ∃ m : ℕ, m ≤ 3 * 2 ^ (k - 1) - 2 ∧ PaperLib.Nat.fusc (m + 2) = fib (k + 2) := by
  have hex : ∀ m, ∃ u, fibAltAux (2 * m + 1) = false :: u := by
    intro m
    induction m with
    | zero => exact ⟨[], rfl⟩
    | succ m ih' =>
      obtain ⟨u, hu⟩ := ih'
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, fibAltAux, hu]
      exact ⟨u ++ [true, false], rfl⟩
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have _hj1 : 1 ≤ j := by omega
    set t := 2 * (j - 1) + 1
    have htk : k = t + 1 := by omega
    set w := fibAltAux t ++ [false]
    have hw_len : w.length = k := by simp [w, fibAltAux_length, htk]
    obtain ⟨u, hu⟩ := hex (j - 1)
    have hw_eq : w = false :: (u ++ [false]) := by
      change fibAltAux (2 * (j - 1) + 1) ++ [false] = false :: (u ++ [false])
      rw [hu]; rfl
    have hu_len : (u ++ [false]).length = k - 1 := by
      have hl := hw_len
      rw [hw_eq, List.length_cons] at hl
      omega
    refine ⟨lengthLexRank w, ?_, ?_⟩
    · rw [hw_eq, ← hu_len]; exact lengthLexRank_false_cons_le (u ++ [false])
    · have hv := vecMul_one_one_sternWordMatrix_eq_fusc w
      have hcalc : Matrix.vecMul ![(1 : ℕ), 1] (PaperLib.sternWordMatrix ℕ w) =
          ![fib (t + 1), fib (t + 1) + fib (t + 2)] := by
        simp only [w, PaperLib.sternWordMatrix_append, ← Matrix.vecMul_vecMul, fibAltAux_vecMul,
          PaperLib.sternWordMatrix_singleton, PaperLib.sternLetterMatrix_false,
          PaperLib.vecMul_sternMatrixL]
      have h1 : PaperLib.Nat.fusc (lengthLexRank w + 2) = fib (t + 1) + fib (t + 2) := by
        have := congrFun (hcalc.symm.trans hv) 1
        exact this.symm
      have hfib : fib (t + 1) + fib (t + 2) = fib (t + 3) := (fib_add_two (n := t + 1)).symm
      rw [h1, hfib, show k + 2 = t + 3 by omega]
  · set w := fibAltAux (2 * j + 1)
    have hw_len : w.length = k := by simp [w, fibAltAux_length, hj]
    obtain ⟨u, hu⟩ := hex j
    have hw_eq : w = false :: u := hu
    have hu_len : u.length = k - 1 := by
      have hl := hw_len
      rw [hw_eq, List.length_cons] at hl
      omega
    refine ⟨lengthLexRank w, ?_, ?_⟩
    · rw [hw_eq, ← hu_len]; exact lengthLexRank_false_cons_le u
    · have hv := vecMul_one_one_sternWordMatrix_eq_fusc w
      have hcalc : Matrix.vecMul ![(1 : ℕ), 1] (PaperLib.sternWordMatrix ℕ w) =
          ![fib (2 * j + 2), fib (2 * j + 3)] := fibAltAux_vecMul (2 * j + 1)
      have := congrFun (hcalc.symm.trans hv) 1
      dsimp at this
      rw [hj, show 2 * j + 1 + 2 = 2 * j + 3 by omega]
      exact this.symm

private lemma fusc_succ_pair_trichotomy (m : ℕ) :
    (m = 0 ∧ PaperLib.Nat.fusc (m + 1) = 1 ∧ PaperLib.Nat.fusc (m + 2) = 1) ∨
      (∃ j : ℕ, m = 2 * j + 1 ∧ PaperLib.Nat.fusc (m + 1) < PaperLib.Nat.fusc (m + 2) ∧
        PaperLib.Nat.fusc (j + 1) = PaperLib.Nat.fusc (m + 1) ∧
        PaperLib.Nat.fusc (j + 2) = PaperLib.Nat.fusc (m + 2) - PaperLib.Nat.fusc (m + 1)) ∨
      (∃ j : ℕ, m = 2 * j + 2 ∧ PaperLib.Nat.fusc (m + 2) < PaperLib.Nat.fusc (m + 1) ∧
        PaperLib.Nat.fusc (j + 1) = PaperLib.Nat.fusc (m + 1) - PaperLib.Nat.fusc (m + 2) ∧
        PaperLib.Nat.fusc (j + 2) = PaperLib.Nat.fusc (m + 2)) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rcases k with _ | j
    · exact Or.inl ⟨rfl, by simp, by simp⟩
    · refine Or.inr (Or.inr ⟨j, by omega, ?_, ?_, ?_⟩)
      · have h2 : 2 * (j + 1) + 2 = 2 * (j + 2) := by omega
        rw [h2, PaperLib.Nat.fusc_two_mul_add_one, PaperLib.Nat.fusc_two_mul,
          show j + 1 + 1 = j + 2 by omega]
        have hp : 0 < PaperLib.Nat.fusc (j + 1) := PaperLib.Nat.fusc_pos (by omega)
        omega
      · have h2 : 2 * (j + 1) + 2 = 2 * (j + 2) := by omega
        rw [h2, PaperLib.Nat.fusc_two_mul_add_one, PaperLib.Nat.fusc_two_mul,
          show j + 1 + 1 = j + 2 by omega]
        omega
      · have h2 : 2 * (j + 1) + 2 = 2 * (j + 2) := by omega
        rw [h2, PaperLib.Nat.fusc_two_mul]
  · refine Or.inr (Or.inl ⟨k, rfl, ?_, ?_, ?_⟩)
    · have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have h2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      rw [h1, h2, PaperLib.Nat.fusc_two_mul, PaperLib.Nat.fusc_two_mul_add_one,
        show k + 1 + 1 = k + 2 by omega]
      have hp : 0 < PaperLib.Nat.fusc (k + 2) := PaperLib.Nat.fusc_pos (by omega)
      omega
    · have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h1, PaperLib.Nat.fusc_two_mul]
    · have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have h2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      rw [h1, h2, PaperLib.Nat.fusc_two_mul, PaperLib.Nat.fusc_two_mul_add_one,
        show k + 1 + 1 = k + 2 by omega]
      omega

/-- Unique Calkin–Wilf representation of every positive coprime pair `(a, b)` as
`(PaperLib.Nat.fusc (m + 1), PaperLib.Nat.fusc (m + 2))`. -/
theorem existsUnique_fusc_succ_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ∃! m : ℕ, PaperLib.Nat.fusc (m + 1) = a ∧ PaperLib.Nat.fusc (m + 2) = b := by
  have hmain : ∀ s a b : ℕ, a + b = s → 0 < a → 0 < b → Nat.Coprime a b →
      ∃! m : ℕ, PaperLib.Nat.fusc (m + 1) = a ∧ PaperLib.Nat.fusc (m + 2) = b := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro a b hsum ha hb hcop
      rcases Nat.lt_trichotomy a b with hab | rfl | hba
      · have hcop' : Nat.Coprime a (b - a) := by
          have hadd : a + (b - a) = b := Nat.add_sub_of_le hab.le
          rw [← hadd, Nat.Coprime, Nat.gcd_self_add_right] at hcop
          exact hcop
        obtain ⟨j, ⟨hj1, hj2⟩, huniq⟩ :=
          ih b (by omega) a (b - a) (by omega) ha (by omega) hcop'
        refine ⟨2 * j + 1, ⟨?_, ?_⟩, ?_⟩
        · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, PaperLib.Nat.fusc_two_mul, hj1]
        · rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, PaperLib.Nat.fusc_two_mul_add_one,
            hj1, hj2]
          omega
        · intro m ⟨hm1, hm2⟩
          rcases fusc_succ_pair_trichotomy m with ⟨rfl, e1, e2⟩ | ⟨j', rfl, _, e1, e2⟩ |
              ⟨j', rfl, hlt, _, _⟩
          · omega
          · rw [hm1] at e1
            rw [hm1, hm2] at e2
            rw [huniq j' ⟨e1, e2⟩]
          · omega
      · have ha1 : a = 1 := by simpa using hcop
        subst ha1
        refine ⟨0, ⟨by simp, by simp⟩, ?_⟩
        intro m ⟨hm1, hm2⟩
        rcases fusc_succ_pair_trichotomy m with ⟨rfl, _⟩ | ⟨_, _, hlt, _⟩ | ⟨_, _, hlt, _⟩
        · rfl
        · omega
        · omega
      · have hcop' : Nat.Coprime (a - b) b := by
          have hadd : (a - b) + b = a := Nat.sub_add_cancel hba.le
          rw [← hadd, Nat.Coprime, Nat.gcd_add_self_left] at hcop
          exact hcop
        obtain ⟨j, ⟨hj1, hj2⟩, huniq⟩ :=
          ih a (by omega) (a - b) b (by omega) (by omega) hb hcop'
        refine ⟨2 * j + 2, ⟨?_, ?_⟩, ?_⟩
        · rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega, PaperLib.Nat.fusc_two_mul_add_one,
            hj1, hj2]
          omega
        · rw [show 2 * j + 2 + 2 = 2 * (j + 2) by omega, PaperLib.Nat.fusc_two_mul, hj2]
        · intro m ⟨hm1, hm2⟩
          rcases fusc_succ_pair_trichotomy m with ⟨rfl, e1, _e2⟩ | ⟨j', rfl, hlt, _⟩ |
              ⟨j', rfl, _, e1, e2⟩
          · omega
          · omega
          · rw [hm1, hm2] at e1
            rw [hm2] at e2
            rw [huniq j' ⟨e1, e2⟩]
  exact hmain (a + b) a b rfl ha hb hcop

end PaperLib.Nat

namespace PaperLib.Rat

open _root_.Rat

/-! ### Breadth-First Calkin–Wilf Enumeration and Bijection -/

/-- The `m`-th positive rational in the 0-based breadth-first Calkin–Wilf enumeration,
given by `PaperLib.Nat.fusc (m + 1) / PaperLib.Nat.fusc (m + 2)`. -/
@[expose] def calkinWilfEnum (m : ℕ) : {q : ℚ // 0 < q} :=
  ⟨(PaperLib.Nat.fusc (m + 1) : ℚ) / (PaperLib.Nat.fusc (m + 2) : ℚ),
    div_pos (Nat.cast_pos.mpr (PaperLib.Nat.fusc_pos (Nat.succ_pos m)))
      (Nat.cast_pos.mpr (PaperLib.Nat.fusc_pos (Nat.succ_pos (m + 1))))⟩

/-- Definitional unfolding of `Rat.calkinWilfEnum`. -/
theorem calkinWilfEnum_def (m : ℕ) :
    (calkinWilfEnum m : ℚ) =
      (PaperLib.Nat.fusc (m + 1) : ℚ) / (PaperLib.Nat.fusc (m + 2) : ℚ) := by rfl

/-- Coercion of `Rat.calkinWilfEnum m` to `ℚ`. -/
theorem coe_calkinWilfEnum (m : ℕ) :
    (calkinWilfEnum m : ℚ) =
      (PaperLib.Nat.fusc (m + 1) : ℚ) / (PaperLib.Nat.fusc (m + 2) : ℚ) := by rfl

/-- Reduced numerator of `Rat.calkinWilfEnum m`. -/
@[simp, grind =]
theorem num_calkinWilfEnum (m : ℕ) :
    (calkinWilfEnum m).1.num = (PaperLib.Nat.fusc (m + 1) : ℤ) := by
  have hq : (calkinWilfEnum m : ℚ) =
      ((PaperLib.Nat.fusc (m + 1) : ℤ) : ℚ) / ((PaperLib.Nat.fusc (m + 2) : ℤ) : ℚ) := by
    simp [coe_calkinWilfEnum]
  rw [hq]
  exact Rat.num_div_eq_of_coprime
    (Int.natCast_pos.mpr (PaperLib.Nat.fusc_pos (Nat.succ_pos (m + 1))))
    (by simpa using PaperLib.Nat.fusc_coprime_succ (m + 1))

/-- Reduced denominator of `Rat.calkinWilfEnum m`. -/
@[simp, grind =]
theorem den_calkinWilfEnum (m : ℕ) :
    (calkinWilfEnum m).1.den = PaperLib.Nat.fusc (m + 2) := by
  have hq : (calkinWilfEnum m : ℚ) =
      ((PaperLib.Nat.fusc (m + 1) : ℤ) : ℚ) / ((PaperLib.Nat.fusc (m + 2) : ℤ) : ℚ) := by
    simp [coe_calkinWilfEnum]
  have hden := Rat.den_div_eq_of_coprime
    (a := (PaperLib.Nat.fusc (m + 1) : ℤ)) (b := (PaperLib.Nat.fusc (m + 2) : ℤ))
    (Int.natCast_pos.mpr (PaperLib.Nat.fusc_pos (Nat.succ_pos (m + 1))))
    (by simpa using PaperLib.Nat.fusc_coprime_succ (m + 1))
  rw [hq]
  simpa using hden

@[simp, grind =]
theorem calkinWilfEnum_zero : calkinWilfEnum 0 = ⟨1, one_pos⟩ := by
  ext; simp [coe_calkinWilfEnum]

/-- Left-child recurrence in the Calkin–Wilf enumeration: if `calkinWilfEnum m = a / b` in
lowest terms, then `calkinWilfEnum (2 * m + 1) = a / (a + b)`. -/
theorem calkinWilfEnum_two_mul_add_one (m : ℕ) :
    (calkinWilfEnum (2 * m + 1) : ℚ) =
      (calkinWilfEnum m).1.num / ((calkinWilfEnum m).1.num + (calkinWilfEnum m).1.den) := by
  rw [coe_calkinWilfEnum, num_calkinWilfEnum, den_calkinWilfEnum,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
    show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega,
    PaperLib.Nat.fusc_two_mul, PaperLib.Nat.fusc_two_mul_add_one]
  push_cast; rfl

/-- Right-child recurrence in the Calkin–Wilf enumeration: if `calkinWilfEnum m = a / b` in
lowest terms, then `calkinWilfEnum (2 * m + 2) = (a + b) / b`. -/
theorem calkinWilfEnum_two_mul_add_two (m : ℕ) :
    (calkinWilfEnum (2 * m + 2) : ℚ) =
      ((calkinWilfEnum m).1.num + (calkinWilfEnum m).1.den) / (calkinWilfEnum m).1.den := by
  rw [coe_calkinWilfEnum, num_calkinWilfEnum, den_calkinWilfEnum,
    show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega,
    show 2 * m + 2 + 2 = 2 * (m + 2) by omega,
    PaperLib.Nat.fusc_two_mul_add_one, PaperLib.Nat.fusc_two_mul]
  push_cast; rfl

/-- Evaluation at the leftmost leaf of depth `d - 1`: for every `d ≥ 1`,
`calkinWilfEnum (2 ^ (d - 1) - 1) = 1 / d`. -/
theorem calkinWilfEnum_two_pow_sub_one {d : ℕ} (hd : 1 ≤ d) :
    (calkinWilfEnum (2 ^ (d - 1) - 1) : ℚ) = 1 / (d : ℚ) := by
  have hp : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  have h2 : 2 ^ (d - 1) - 1 + 2 = 2 ^ (d - 1) + 1 := by omega
  rw [coe_calkinWilfEnum, Nat.sub_add_cancel hp, PaperLib.Nat.fusc_two_pow, h2,
    Nat.fusc_two_pow_add_one, Nat.sub_add_cancel hd]
  simp

/-- Every positive denominator `d ≥ 1` occurs in `Rat.calkinWilfEnum`, in fact at index
`2 ^ (d - 1) - 1`. -/
theorem exists_calkinWilfEnum_den_eq {d : ℕ} (hd : 1 ≤ d) :
    ∃ m : ℕ, (calkinWilfEnum m).1.den = d := by
  refine ⟨2 ^ (d - 1) - 1, ?_⟩
  have hp : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  have h2 : 2 ^ (d - 1) - 1 + 2 = 2 ^ (d - 1) + 1 := by omega
  rw [den_calkinWilfEnum, h2, Nat.fusc_two_pow_add_one, Nat.sub_add_cancel hd]

/-- Bijectivity of `Rat.calkinWilfEnum : ℕ → {q : ℚ // 0 < q}`. -/
theorem calkinWilfEnum_bijective : Function.Bijective calkinWilfEnum := by
  rw [Function.bijective_iff_existsUnique]
  intro q
  have hnum_pos : 0 < q.1.num := Rat.num_pos.mpr q.2
  have hden_pos : 0 < q.1.den := q.1.den_pos
  have hcop : Nat.Coprime q.1.num.natAbs q.1.den := q.1.reduced
  obtain ⟨m, ⟨hm1, hm2⟩, huniq⟩ :=
    Nat.existsUnique_fusc_succ_pair (Int.natAbs_pos.mpr hnum_pos.ne') hden_pos hcop
  refine ⟨m, ?_, ?_⟩
  · apply Subtype.ext
    rw [coe_calkinWilfEnum, hm1, hm2, Nat.cast_natAbs, abs_of_nonneg hnum_pos.le, Rat.num_div_den]
  · intro m' hm'
    apply huniq m'
    have hnum_eq := congrArg (fun x : {r : ℚ // 0 < r} ↦ x.1.num) hm'
    have hden_eq := congrArg (fun x : {r : ℚ // 0 < r} ↦ x.1.den) hm'
    rw [num_calkinWilfEnum] at hnum_eq
    rw [den_calkinWilfEnum] at hden_eq
    refine ⟨?_, hden_eq⟩
    have := congrArg Int.natAbs hnum_eq
    simpa using this

/-- Canonical Calkin–Wilf bijection `ℕ ≃ {q : ℚ // 0 < q}`. -/
@[expose] noncomputable def calkinWilfEquiv : ℕ ≃ {q : ℚ // 0 < q} :=
  Equiv.ofBijective calkinWilfEnum calkinWilfEnum_bijective

@[simp, grind =]
theorem calkinWilfEquiv_apply (m : ℕ) : calkinWilfEquiv m = calkinWilfEnum m := by rfl

@[simp, grind =]
theorem calkinWilfEquiv_symm_apply_eq (q : {q : ℚ // 0 < q}) :
    calkinWilfEnum (calkinWilfEquiv.symm q) = q :=
  calkinWilfEquiv.apply_symm_apply q

@[simp, grind =]
theorem calkinWilfEquiv_symm_calkinWilfEnum (m : ℕ) :
    calkinWilfEquiv.symm (calkinWilfEnum m) = m :=
  calkinWilfEquiv.symm_apply_apply m

/-- Path-indexed Calkin–Wilf evaluation on finite binary words `w : List Bool`, defined via the
row-vector action of `PaperLib.sternWordMatrix ℕ w` on `[1, 1]`. -/
@[expose] def calkinWilfVal (w : List Bool) : {q : ℚ // 0 < q} :=
  let v := Matrix.vecMul ![(1 : ℕ), 1] (PaperLib.sternWordMatrix ℕ w)
  ⟨(v 0 : ℚ) / (v 1 : ℚ), by
    have hvec := Nat.vecMul_one_one_sternWordMatrix_eq_fusc w
    change 0 < (v 0 : ℚ) / (v 1 : ℚ)
    rw [show v = ![PaperLib.Nat.fusc (Nat.lengthLexRank w + 1),
      PaperLib.Nat.fusc (Nat.lengthLexRank w + 2)] from hvec]
    exact div_pos (Nat.cast_pos.mpr (PaperLib.Nat.fusc_pos (by omega)))
      (Nat.cast_pos.mpr (PaperLib.Nat.fusc_pos (by omega)))⟩

/-- Definitional unfolding of `Rat.calkinWilfVal`. -/
theorem calkinWilfVal_def (w : List Bool) :
    (calkinWilfVal w : ℚ) =
      ((Matrix.vecMul ![(1 : ℕ), 1] (PaperLib.sternWordMatrix ℕ w) 0 : ℕ) : ℚ) /
        ((Matrix.vecMul ![(1 : ℕ), 1] (PaperLib.sternWordMatrix ℕ w) 1 : ℕ) : ℚ) := by rfl

/-- Identification of the tree-path evaluation `Rat.calkinWilfVal w` with the breadth-first
enumeration `Rat.calkinWilfEnum (Nat.lengthLexRank w)`. -/
theorem calkinWilfVal_eq_calkinWilfEnum (w : List Bool) :
    calkinWilfVal w = calkinWilfEnum (Nat.lengthLexRank w) := by
  apply Subtype.ext
  rw [calkinWilfVal_def, coe_calkinWilfEnum, Nat.vecMul_one_one_sternWordMatrix_eq_fusc w]
  rfl

@[simp, grind =]
theorem calkinWilfVal_nil : calkinWilfVal [] = ⟨1, one_pos⟩ := by
  simp [calkinWilfVal_eq_calkinWilfEnum]

/-- Left-child recurrence for `Rat.calkinWilfVal`. -/
theorem calkinWilfVal_append_false (w : List Bool) :
    (calkinWilfVal (w ++ [false]) : ℚ) =
      (calkinWilfVal w).1.num / ((calkinWilfVal w).1.num + (calkinWilfVal w).1.den) := by
  simp only [calkinWilfVal_eq_calkinWilfEnum, Nat.lengthLexRank_append_false,
    calkinWilfEnum_two_mul_add_one]

/-- Right-child recurrence for `Rat.calkinWilfVal`. -/
theorem calkinWilfVal_append_true (w : List Bool) :
    (calkinWilfVal (w ++ [true]) : ℚ) =
      ((calkinWilfVal w).1.num + (calkinWilfVal w).1.den) / (calkinWilfVal w).1.den := by
  simp only [calkinWilfVal_eq_calkinWilfEnum, Nat.lengthLexRank_append_true,
    calkinWilfEnum_two_mul_add_two]

/-- Bijectivity of `Rat.calkinWilfVal : List Bool → {q : ℚ // 0 < q}`. -/
theorem calkinWilfVal_bijective : Function.Bijective calkinWilfVal := by
  have heq : calkinWilfVal = calkinWilfEnum ∘ Nat.lengthLexRank := by
    funext w; exact calkinWilfVal_eq_calkinWilfEnum w
  rw [heq]
  exact calkinWilfEnum_bijective.comp
    ⟨Nat.lengthLexRank_injective, Nat.lengthLexRank_surjective⟩

/-- Canonical word-indexed Calkin–Wilf bijection `List Bool ≃ {q : ℚ // 0 < q}`. -/
@[expose] noncomputable def calkinWilfWordEquiv : List Bool ≃ {q : ℚ // 0 < q} :=
  Nat.lengthLexEquiv.trans calkinWilfEquiv

@[simp, grind =]
theorem calkinWilfWordEquiv_apply (w : List Bool) : calkinWilfWordEquiv w = calkinWilfVal w := by
  simp [calkinWilfWordEquiv, calkinWilfVal_eq_calkinWilfEnum]

@[simp, grind =]
theorem calkinWilfWordEquiv_symm_apply_eq (q : {q : ℚ // 0 < q}) :
    calkinWilfVal (calkinWilfWordEquiv.symm q) = q := by
  have h := calkinWilfWordEquiv.apply_symm_apply q
  simpa only [calkinWilfWordEquiv_apply] using h

@[simp, grind =]
theorem calkinWilfWordEquiv_symm_calkinWilfVal (w : List Bool) :
    calkinWilfWordEquiv.symm (calkinWilfVal w) = w := by
  simp [calkinWilfWordEquiv, calkinWilfVal_eq_calkinWilfEnum]

/-- Fibonacci depth upper bound on Calkin–Wilf denominators: for every `k` and every
0-based index `m < 2 ^ (k + 1) - 1`, `(calkinWilfEnum m).1.den ≤ Nat.fib (k + 2)`. -/
theorem den_calkinWilfEnum_le_fib {k m : ℕ} (hm : m < 2 ^ (k + 1) - 1) :
    (calkinWilfEnum m).1.den ≤ Nat.fib (k + 2) := by
  rw [den_calkinWilfEnum]
  exact Nat.fusc_le_fib_of_lt_two_pow (by omega)

/-- Existence of a Calkin–Wilf entry with denominator `Nat.fib (k + 2)` in the left half
of depth `k` (`m ≤ 3 * 2 ^ (k - 1) - 2`) for every `k ≥ 2`. -/
theorem exists_calkinWilfEnum_den_eq_fib_lt {k : ℕ} (hk : 2 ≤ k) :
    ∃ m : ℕ, m ≤ 3 * 2 ^ (k - 1) - 2 ∧ (calkinWilfEnum m).1.den = Nat.fib (k + 2) := by
  obtain ⟨m, hm, hfib⟩ := Nat.exists_fusc_eq_fib_of_left_half hk
  refine ⟨m, hm, ?_⟩
  rw [den_calkinWilfEnum, hfib]

end PaperLib.Rat

namespace PaperLib.Matrix.SpecialLinearGroup

open _root_.Matrix _root_.Matrix.SpecialLinearGroup

/-! ### $SL_2$ Free-Monoid Realization of the Calkin–Wilf Tree -/

/-- The left Calkin–Wilf shear generator $L = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ in
`SL(2, R)` over any commutative ring `R`. -/
@[expose] def cwGenL (R : Type*) [CommRing R] : SpecialLinearGroup (Fin 2) R :=
  ⟨PaperLib.sternMatrixR R, PaperLib.det_sternMatrixR R⟩

/-- The right Calkin–Wilf shear generator $R = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ in
`SL(2, R)` over any commutative ring `R`. -/
@[expose] def cwGenR (R : Type*) [CommRing R] : SpecialLinearGroup (Fin 2) R :=
  ⟨PaperLib.sternMatrixL R, PaperLib.det_sternMatrixL R⟩

/-- Definitional unfolding of `cwGenL`. -/
theorem cwGenL_def (R : Type*) [CommRing R] :
    (cwGenL R : Matrix (Fin 2) (Fin 2) R) = PaperLib.sternMatrixR R := by rfl

/-- Definitional unfolding of `cwGenR`. -/
theorem cwGenR_def (R : Type*) [CommRing R] :
    (cwGenR R : Matrix (Fin 2) (Fin 2) R) = PaperLib.sternMatrixL R := by rfl

/-- Monoid homomorphism `FreeMonoid Bool →* SL(2, R)` mapping `false ↦ cwGenL R` and
`true ↦ cwGenR R`. -/
@[expose] def cwWordHom (R : Type*) [CommRing R] :
    FreeMonoid Bool →* SpecialLinearGroup (Fin 2) R :=
  FreeMonoid.lift (fun b ↦ if b then cwGenR R else cwGenL R)

/-- Definitional unfolding of `cwWordHom`. -/
theorem cwWordHom_def (R : Type*) [CommRing R] :
    cwWordHom R = FreeMonoid.lift (fun b ↦ if b then cwGenR R else cwGenL R) := by rfl

@[simp, grind =]
theorem cwWordHom_of_false (R : Type*) [CommRing R] :
    cwWordHom R (FreeMonoid.of false) = cwGenL R := by
  simp [cwWordHom]

@[simp, grind =]
theorem cwWordHom_of_true (R : Type*) [CommRing R] :
    cwWordHom R (FreeMonoid.of true) = cwGenR R := by
  simp [cwWordHom]

private lemma coe_cwWordHom_ofList_reverse (R : Type*) [CommRing R] (w : List Bool) :
    (cwWordHom R (FreeMonoid.ofList w.reverse) : Matrix (Fin 2) (Fin 2) R) =
      (PaperLib.sternWordMatrix R w).transpose := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [cwWordHom]
  | append_singleton w b ih =>
    have hrev : (w ++ [b]).reverse = b :: w.reverse := by simp
    have hof : FreeMonoid.ofList (b :: w.reverse) =
        FreeMonoid.of b * FreeMonoid.ofList w.reverse := rfl
    rw [hrev, hof, map_mul, SpecialLinearGroup.coe_mul, ih, PaperLib.sternWordMatrix_append,
      Matrix.transpose_mul, PaperLib.sternWordMatrix_singleton]
    cases b
    · rw [cwWordHom_of_false, cwGenL_def, PaperLib.sternLetterMatrix_false]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, PaperLib.sternMatrixL_def,
          PaperLib.sternMatrixR_def]
    · rw [cwWordHom_of_true, cwGenR_def, PaperLib.sternLetterMatrix_true]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, PaperLib.sternMatrixL_def,
          PaperLib.sternMatrixR_def]

/-- Column-vector action of `cwWordHom R (FreeMonoid.ofList w.reverse)` on `![1, 1]` agrees with
the row-vector action `Matrix.vecMul ![1, 1] (PaperLib.sternWordMatrix R w)` and thus with
`![PaperLib.Nat.fusc (rank w + 1), PaperLib.Nat.fusc (rank w + 2)]`. -/
theorem mulVec_one_one_cwWordHom_reverse (R : Type*) [CommRing R] (w : List Bool) :
    Matrix.mulVec (cwWordHom R (FreeMonoid.ofList w.reverse) : Matrix (Fin 2) (Fin 2) R)
        ![(1 : R), 1] =
      ![(PaperLib.Nat.fusc (Nat.lengthLexRank w + 1) : R),
        (PaperLib.Nat.fusc (Nat.lengthLexRank w + 2) : R)] := by
  rw [coe_cwWordHom_ofList_reverse, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  have hcast : (PaperLib.sternWordMatrix R w) =
      (PaperLib.sternWordMatrix ℕ w).map (Nat.castRingHom R) :=
    (PaperLib.map_sternWordMatrix ℕ (Nat.castRingHom R) w).symm
  have hv := Nat.vecMul_one_one_sternWordMatrix_eq_fusc w
  have hmap : Matrix.vecMul ![(1 : R), 1] (PaperLib.sternWordMatrix R w) =
      fun j ↦ (Nat.castRingHom R)
        (Matrix.vecMul ![(1 : ℕ), 1] (PaperLib.sternWordMatrix ℕ w) j) := by
    ext j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hcast]
  rw [hmap, hv]
  ext j; fin_cases j <;> simp

/-- Free-monoid injectivity: over any commutative ring `R` of characteristic `0`, the monoid
homomorphism `cwWordHom R : FreeMonoid Bool →* SL(2, R)` is injective, realizing
`⟨L, R⟩ ⊂ SL(2, R)` as a free monoid on two generators. -/
theorem cwWordHom_injective (R : Type*) [CommRing R] [CharZero R] :
    Function.Injective (cwWordHom R) := by
  intro u v huv
  set wu := u.toList.reverse
  set wv := v.toList.reverse
  have hu : u = FreeMonoid.ofList wu.reverse := by simp [wu]
  have hv : v = FreeMonoid.ofList wv.reverse := by simp [wv]
  rw [hu, hv] at huv
  have hvec := congrArg (fun M : SpecialLinearGroup (Fin 2) R ↦
    Matrix.mulVec (M : Matrix (Fin 2) (Fin 2) R) ![(1 : R), 1]) huv
  rw [mulVec_one_one_cwWordHom_reverse R wu, mulVec_one_one_cwWordHom_reverse R wv] at hvec
  have h0 : PaperLib.Nat.fusc (Nat.lengthLexRank wu + 1) =
      PaperLib.Nat.fusc (Nat.lengthLexRank wv + 1) := by
    exact Nat.cast_injective (congrFun hvec 0)
  have h1 : PaperLib.Nat.fusc (Nat.lengthLexRank wu + 2) =
      PaperLib.Nat.fusc (Nat.lengthLexRank wv + 2) := by
    exact Nat.cast_injective (congrFun hvec 1)
  have hval : Rat.calkinWilfEnum (Nat.lengthLexRank wu) =
      Rat.calkinWilfEnum (Nat.lengthLexRank wv) := by
    apply Subtype.ext
    rw [Rat.coe_calkinWilfEnum, Rat.coe_calkinWilfEnum, h0, h1]
  have hrank : Nat.lengthLexRank wu = Nat.lengthLexRank wv :=
    Rat.calkinWilfEnum_bijective.injective hval
  have hw : wu = wv := Nat.lengthLexRank_injective hrank
  have hlist : u.toList = v.toList := by
    simpa [wu, wv] using congrArg List.reverse hw
  simpa using congrArg FreeMonoid.ofList hlist

end PaperLib.Matrix.SpecialLinearGroup
