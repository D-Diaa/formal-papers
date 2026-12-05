module

public import PaperLib.Algebra.ContinuedFractions.Cylinders

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.RingTheory.Int.Basic

/-!
# Admissible Words, Continuants, and Inverse Gauss Branches

This module develops the finite-word, continuant, and Möbius inverse-branch calculus underlying
regular continued fractions with bounded partial quotients:
1. **Admissible and canonical finite words**: `IsAdmissibleWord A w` (`1 ≤ a ≤ A` for every
   digit `a ∈ w`), `IsCanonicalWord w` (`w = u ++ [a]` with `2 ≤ a`), and
   `IsCanonicalAdmissible A w`.
2. **Word continuants and inverse Möbius branches**: `wordDen`, `wordDenPrev`, `wordNum`,
   `wordNumPrev` built directly on `GenContFract.continuant`, together with right-end recurrences,
   Khintchine concatenation bounds, Cassini's determinant law and coprimality, and the inverse
   branch `cfBranch w x = (p_s + p_{s-1} x) / (q_s + q_{s-1} x)` with its composition law,
   derivative, injectivity on `Ioi (-1/2)`, bi-Lipschitz estimates on `[0, 1]`, exact cylinder
   diameter, and bridge to `infEvalInt`.

## Main declarations

- **Words**: `PaperLib.GenContFract.IsAdmissibleWord`, `PaperLib.GenContFract.IsCanonicalWord`,
  `PaperLib.GenContFract.IsCanonicalAdmissible`.
- **Word continuants & inverse branches**: `PaperLib.GenContFract.wordDen`,
  `PaperLib.GenContFract.wordDenPrev`, `PaperLib.GenContFract.wordNum`,
  `PaperLib.GenContFract.wordNumPrev`, `PaperLib.GenContFract.wordNumPrev_mul_wordDen_sub`,
  `PaperLib.GenContFract.coprime_wordNum_wordDen`, `PaperLib.GenContFract.cfBranch`,
  `PaperLib.GenContFract.cfBranch_append`, `PaperLib.GenContFract.hasDerivAt_cfBranch`,
  `PaperLib.GenContFract.cfBranch_injOn`, `PaperLib.GenContFract.abs_cfBranch_sub_le`,
  `PaperLib.GenContFract.abs_cfBranch_sub_ge`, `PaperLib.GenContFract.diam_cfBranch_Icc_eq`,
  `PaperLib.GenContFract.infEvalInt_prepend_eq_cfBranch`.
-/

public section

open Filter Set Topology

namespace PaperLib.GenContFract

open _root_.GenContFract

/-! ### Admissible and Canonical Finite Words -/

section Words

/-- A finite list `w : List ℕ` is **`A`-admissible** if `1 ≤ a ≤ A` for every `a ∈ w`. -/
@[expose] def IsAdmissibleWord (A : ℕ) (w : List ℕ) : Prop := ∀ a ∈ w, 1 ≤ a ∧ a ≤ A

theorem isAdmissibleWord_def (A : ℕ) (w : List ℕ) :
    IsAdmissibleWord A w = ∀ a ∈ w, 1 ≤ a ∧ a ≤ A := by rfl

@[grind =] theorem isAdmissibleWord_iff {A : ℕ} {w : List ℕ} :
    IsAdmissibleWord A w ↔ ∀ a ∈ w, 1 ≤ a ∧ a ≤ A := by rfl

/-- A finite word `w` is **canonical** if it is nonempty and its last digit is at least `2`. -/
@[expose] def IsCanonicalWord (w : List ℕ) : Prop := ∃ u a, w = u ++ [a] ∧ 2 ≤ a

theorem isCanonicalWord_def (w : List ℕ) :
    IsCanonicalWord w = ∃ u a, w = u ++ [a] ∧ 2 ≤ a := by rfl

@[grind =] theorem isCanonicalWord_iff {w : List ℕ} :
    IsCanonicalWord w ↔ ∃ u a, w = u ++ [a] ∧ 2 ≤ a := by rfl

/-- A finite word `w` is **canonical and `A`-admissible**. -/
@[expose] def IsCanonicalAdmissible (A : ℕ) (w : List ℕ) : Prop :=
  IsAdmissibleWord A w ∧ IsCanonicalWord w

theorem isCanonicalAdmissible_def (A : ℕ) (w : List ℕ) :
    IsCanonicalAdmissible A w = (IsAdmissibleWord A w ∧ IsCanonicalWord w) := by rfl

@[simp, grind =] theorem isCanonicalAdmissible_iff {A : ℕ} {w : List ℕ} :
    IsCanonicalAdmissible A w ↔ IsAdmissibleWord A w ∧ IsCanonicalWord w := by rfl

theorem isAdmissibleWord_nil (A : ℕ) : IsAdmissibleWord A [] := by simp [isAdmissibleWord_iff]

theorem isAdmissibleWord_cons {A a : ℕ} {w : List ℕ} :
    IsAdmissibleWord A (a :: w) ↔ (1 ≤ a ∧ a ≤ A) ∧ IsAdmissibleWord A w := by
  simp only [isAdmissibleWord_iff, List.mem_cons, forall_eq_or_imp]

theorem isAdmissibleWord_append {A : ℕ} {u v : List ℕ} :
    IsAdmissibleWord A (u ++ v) ↔ IsAdmissibleWord A u ∧ IsAdmissibleWord A v := by
  simp only [isAdmissibleWord_iff, List.mem_append]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩,
    fun ⟨hu, hv⟩ a ha ↦ ha.elim (hu a) (hv a)⟩

theorem isAdmissibleWord_singleton {A a : ℕ} : IsAdmissibleWord A [a] ↔ 1 ≤ a ∧ a ≤ A := by
  simp [isAdmissibleWord_iff]

theorem IsAdmissibleWord.one_le {A : ℕ} {w : List ℕ} (hw : IsAdmissibleWord A w) :
    ∀ a ∈ w, 1 ≤ a := fun a ha ↦ (hw a ha).1

theorem IsAdmissibleWord.le {A : ℕ} {w : List ℕ} (hw : IsAdmissibleWord A w) :
    ∀ a ∈ w, a ≤ A := fun a ha ↦ (hw a ha).2

theorem IsAdmissibleWord.take {A : ℕ} {w : List ℕ} (hw : IsAdmissibleWord A w) (k : ℕ) :
    IsAdmissibleWord A (w.take k) := fun a ha ↦ hw a (List.mem_of_mem_take ha)

theorem IsAdmissibleWord.dropLast {A : ℕ} {w : List ℕ} (hw : IsAdmissibleWord A w) :
    IsAdmissibleWord A w.dropLast := fun a ha ↦ hw a (List.dropLast_subset w ha)

theorem IsAdmissibleWord.mono {A B : ℕ} {w : List ℕ} (hAB : A ≤ B) (hw : IsAdmissibleWord A w) :
    IsAdmissibleWord B w := fun a ha ↦ ⟨(hw a ha).1, (hw a ha).2.trans hAB⟩

theorem not_isCanonicalWord_nil : ¬IsCanonicalWord [] := by
  rintro ⟨u, a, h, _⟩
  exact List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil a []) h.symm

theorem IsCanonicalWord.ne_nil {w : List ℕ} (hw : IsCanonicalWord w) : w ≠ [] :=
  fun h ↦ not_isCanonicalWord_nil (h ▸ hw)

theorem isCanonicalWord_singleton {a : ℕ} : IsCanonicalWord [a] ↔ 2 ≤ a := by
  constructor
  · rintro ⟨u, b, h, hb⟩
    cases u with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, and_true] at h
      omega
    | cons _ _ =>
      have := congrArg List.length h
      simp at this
  · intro ha
    exact ⟨[], a, rfl, ha⟩

theorem isCanonicalWord_cons {a : ℕ} {w : List ℕ} (hw : IsCanonicalWord w) :
    IsCanonicalWord (a :: w) := by
      obtain ⟨u, b, rfl, hb⟩ := hw
      exact ⟨a :: u, b, rfl, hb⟩

theorem isCanonicalWord_append_right (u : List ℕ) {v : List ℕ} (hv : IsCanonicalWord v) :
    IsCanonicalWord (u ++ v) := by
  obtain ⟨r, b, rfl, hb⟩ := hv
  exact ⟨u ++ r, b, (List.append_assoc u r [b]).symm, hb⟩

theorem isCanonicalAdmissible_append_right {A : ℕ} {u v : List ℕ}
    (hu : IsAdmissibleWord A u) (hv : IsCanonicalAdmissible A v) :
    IsCanonicalAdmissible A (u ++ v) :=
  ⟨isAdmissibleWord_append.mpr ⟨hu, hv.1⟩, isCanonicalWord_append_right u hv.2⟩

theorem IsCanonicalAdmissible.mono {A B : ℕ} {w : List ℕ} (hAB : A ≤ B)
    (hw : IsCanonicalAdmissible A w) : IsCanonicalAdmissible B w := ⟨hw.1.mono hAB, hw.2⟩

/-- Appending `2` to any `A`-admissible word (`2 ≤ A`) yields a canonical `A`-admissible word. -/
theorem IsAdmissibleWord.concat_two {A : ℕ} {w : List ℕ} (hw : IsAdmissibleWord A w)
    (hA : 2 ≤ A) : IsCanonicalAdmissible A (w ++ [2]) :=
  ⟨isAdmissibleWord_append.mpr ⟨hw, isAdmissibleWord_singleton.mpr ⟨by omega, hA⟩⟩,
    ⟨w, 2, rfl, le_rfl⟩⟩

end Words

/-! ### Word Continuants and Inverse Möbius Branches -/

section WordContinuants

/-- Denominator continuant `q(w) = continuant w` of a finite digit word `w`. -/
def wordDen (w : List ℕ) : ℕ := continuant w

theorem wordDen_def (w : List ℕ) : wordDen w = continuant w := by rfl

/-- Previous denominator continuant `q(w⁻)` of a finite word `w`, with `wordDenPrev [] = 0`. -/
def wordDenPrev (w : List ℕ) : ℕ := match w with | [] => 0 | _ => continuant w.dropLast

theorem wordDenPrev_def (w : List ℕ) :
    wordDenPrev w = match w with | [] => 0 | _ => continuant w.dropLast := by rfl

/-- Numerator continuant `p(w)` of `[0; w]`. -/
def wordNum (w : List ℕ) : ℕ := match w with | [] => 0 | _ :: t => continuant t

theorem wordNum_def (w : List ℕ) :
    wordNum w = match w with | [] => 0 | _ :: t => continuant t := by rfl

/-- Previous numerator continuant `p(w⁻)` of `[0; w]`. -/
def wordNumPrev (w : List ℕ) : ℕ :=
  match w with | [] => 1 | [_] => 0 | _ :: t => continuant t.dropLast

theorem wordNumPrev_def (w : List ℕ) :
    wordNumPrev w = match w with | [] => 1 | [_] => 0 | _ :: t => continuant t.dropLast := by rfl

@[simp, grind =] theorem wordDen_nil : wordDen [] = 1 := by simp [wordDen_def]

@[simp, grind =] theorem wordDen_singleton (a : ℕ) : wordDen [a] = a := by simp [wordDen_def]

@[grind =] theorem wordDen_pair (a b : ℕ) : wordDen [a, b] = a * b + 1 := continuant_pair a b

@[simp, grind =] theorem wordDenPrev_nil : wordDenPrev [] = 0 := by rfl

@[simp, grind =] theorem wordDenPrev_singleton (a : ℕ) : wordDenPrev [a] = 1 := by
  simp [wordDenPrev_def]

@[simp, grind =] theorem wordDenPrev_pair (a b : ℕ) : wordDenPrev [a, b] = a := by
  simp [wordDenPrev_def]

@[simp, grind =] theorem wordNum_nil : wordNum [] = 0 := by rfl

@[simp, grind =] theorem wordNum_singleton (a : ℕ) : wordNum [a] = 1 := by simp [wordNum_def]

@[simp, grind =] theorem wordNum_pair (a b : ℕ) : wordNum [a, b] = b := by simp [wordNum_def]

@[simp, grind =] theorem wordNumPrev_nil : wordNumPrev [] = 1 := by rfl

@[simp, grind =] theorem wordNumPrev_singleton (a : ℕ) : wordNumPrev [a] = 0 := by rfl

@[simp, grind =] theorem wordNumPrev_pair (a b : ℕ) : wordNumPrev [a, b] = 1 := by
  simp [wordNumPrev_def]

/-- Matrix-entry identification for `continuantMatrix w`. -/
theorem continuantMatrix_entries_eq_word (w : List ℕ) :
    continuantMatrix w 0 0 = wordDen w ∧ continuantMatrix w 0 1 = wordDenPrev w ∧
      continuantMatrix w 1 0 = wordNum w ∧ continuantMatrix w 1 1 = wordNumPrev w := by
  refine ⟨continuantMatrix_zero_zero w, ?_, ?_, ?_⟩
  · cases w with
    | nil => simp [wordDenPrev_def]
    | cons a t => exact continuantMatrix_zero_one_eq_dropLast (List.cons_ne_nil a t)
  · cases w with | nil => simp [wordNum_def] | cons a t => exact continuantMatrix_one_zero a t
  · rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp [wordNumPrev_def]
    · simp [wordNumPrev_def]
    · rcases (b :: t).eq_nil_or_concat with hnil | ⟨r, z, hrz⟩
      · exact absurd hnil (List.cons_ne_nil b t)
      · rw [List.concat_eq_append] at hrz
        have hnp : wordNumPrev (a :: (r ++ [z])) = continuant r := by
          simp [wordNumPrev_def, List.dropLast_append_of_ne_nil (List.cons_ne_nil z [])]
        rw [hrz, hnp, ← List.cons_append, continuantMatrix_one_one]

@[simp, grind =]
theorem wordDen_append_singleton (u : List ℕ) (a : ℕ) :
    wordDen (u ++ [a]) = a * wordDen u + wordDenPrev u := by
  obtain ⟨h00, h01, -, -⟩ := continuantMatrix_entries_eq_word u
  rw [wordDen_def, ← continuantMatrix_zero_zero, continuantMatrix_append,
    continuantMatrix_singleton, Matrix.mul_apply, Fin.sum_univ_two, h00, h01]
  simp [mul_comm]

@[simp, grind =]
theorem wordDenPrev_append_singleton (u : List ℕ) (a : ℕ) :
    wordDenPrev (u ++ [a]) = wordDen u := by
  rw [← (continuantMatrix_entries_eq_word (u ++ [a])).2.1, continuantMatrix_zero_one, wordDen_def]

@[simp, grind =]
theorem wordNum_append_singleton (u : List ℕ) (a : ℕ) :
    wordNum (u ++ [a]) = a * wordNum u + wordNumPrev u := by
  obtain ⟨-, -, h10, h11⟩ := continuantMatrix_entries_eq_word u
  rw [← (continuantMatrix_entries_eq_word (u ++ [a])).2.2.1, continuantMatrix_append,
    continuantMatrix_singleton, Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
  simp [mul_comm]

@[simp, grind =]
theorem wordNumPrev_append_singleton (u : List ℕ) (a : ℕ) :
    wordNumPrev (u ++ [a]) = wordNum u := by
  obtain ⟨-, -, h10, -⟩ := continuantMatrix_entries_eq_word u
  rw [← (continuantMatrix_entries_eq_word (u ++ [a])).2.2.2, continuantMatrix_append,
    continuantMatrix_singleton, Matrix.mul_apply, Fin.sum_univ_two, h10]
  simp

theorem one_le_wordDen {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) : 1 ≤ wordDen w := one_le_continuant hw

theorem wordDen_pos {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) : 0 < wordDen w := one_le_wordDen hw

theorem wordDenPrev_le_wordDen {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) : wordDenPrev w ≤ wordDen w := by
  cases w with | nil => simp | cons a t => exact continuant_dropLast_le_continuant hw

theorem wordNum_le_wordDen {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) : wordNum w ≤ wordDen w := by
  cases w with | nil => simp | cons a t => exact continuant_tail_le_continuant hw

theorem wordDen_wordNum_bounds_of_isCanonicalWord {w : List ℕ}
    (hw1 : ∀ a ∈ w, 1 ≤ a) (hcan : IsCanonicalWord w) :
    2 ≤ wordDen w ∧ 1 ≤ wordNum w ∧ wordNum w < wordDen w := by
  obtain ⟨u, a, rfl, ha2⟩ := hcan
  have hqu : 1 ≤ wordDen u := one_le_wordDen fun b hb ↦ hw1 b (List.mem_append_left [a] hb)
  have hq : 2 ≤ wordDen (u ++ [a]) := by
    rw [wordDen_append_singleton]
    have := Nat.mul_le_mul ha2 hqu
    omega
  have hp1 : 1 ≤ wordNum (u ++ [a]) := by
    cases u with | nil => simp | cons b t =>
      simpa [wordNum_def] using one_le_continuant fun c hc ↦ hw1 c (List.mem_cons_of_mem b hc)
  have hlt : wordNum (u ++ [a]) < wordDen (u ++ [a]) := by
    cases u with
    | nil =>
      simp
      omega
    | cons b t =>
      exact continuant_lt_cons (hw1 b List.mem_cons_self)
        (List.append_ne_nil_of_right_ne_nil t (List.cons_ne_nil a []))
        fun c hc ↦ hw1 c (List.mem_cons_of_mem b hc)
  exact ⟨hq, hp1, hlt⟩

theorem wordDen_mul_wordDen_le_append (u v : List ℕ) :
    wordDen u * wordDen v ≤ wordDen (u ++ v) :=
  continuant_mul_continuant_le_append (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ Nat.zero_le _)

theorem wordDen_append_le_two_mul {u v : List ℕ}
    (hu : ∀ a ∈ u, 1 ≤ a) (hv : ∀ a ∈ v, 1 ≤ a) :
    wordDen (u ++ v) ≤ 2 * (wordDen u * wordDen v) := continuant_append_le_two_mul hu hv

theorem wordDen_append_singleton_le {A a : ℕ} {w : List ℕ}
    (hw : IsAdmissibleWord A w) (ha : a ≤ A) : wordDen (w ++ [a]) ≤ (A + 1) * wordDen w :=
  (continuant_concat_le_mul_add_one hw.one_le a).trans
    (Nat.mul_le_mul_right (wordDen w) (Nat.add_le_add_right ha 1))

/-- **Cassini determinant identity**: `p(w⁻) q(w) - p(w) q(w⁻) = (-1) ^ w.length`. -/
theorem wordNumPrev_mul_wordDen_sub (w : List ℕ) :
    (wordNumPrev w : ℤ) * wordDen w - (wordNum w : ℤ) * wordDenPrev w = (-1 : ℤ) ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    rw [wordNumPrev_append_singleton, wordDen_append_singleton, wordNum_append_singleton,
      wordDenPrev_append_singleton, List.length_append, List.length_singleton, pow_succ]
    push_cast
    linear_combination -ih

/-- Universal coprimality of `wordNum w` and `wordDen w`. -/
theorem coprime_wordNum_wordDen (w : List ℕ) : Nat.Coprime (wordNum w) (wordDen w) := by
  have hcas := wordNumPrev_mul_wordDen_sub w
  have hisc : IsCoprime (wordNum w : ℤ) (wordDen w : ℤ) := by
    refine ⟨-((-1 : ℤ) ^ w.length * (wordDenPrev w : ℤ)),
      (-1 : ℤ) ^ w.length * (wordNumPrev w : ℤ), ?_⟩
    have hunit : ((-1 : ℤ) ^ w.length) * ((-1 : ℤ) ^ w.length) = 1 := by
      rw [← mul_pow]
      simp
    linear_combination (-1 : ℤ) ^ w.length * hcas + hunit
  exact Int.isCoprime_iff_nat_coprime.mp hisc

/-- Inverse Möbius branch `φ_w(x) = (p(w) + p(w⁻) x) / (q(w) + q(w⁻) x)` associated to `w`. -/
noncomputable def cfBranch (w : List ℕ) (x : ℝ) : ℝ :=
  ((wordNum w : ℝ) + (wordNumPrev w : ℝ) * x) / ((wordDen w : ℝ) + (wordDenPrev w : ℝ) * x)

theorem cfBranch_def (w : List ℕ) (x : ℝ) :
    cfBranch w x = ((wordNum w : ℝ) + (wordNumPrev w : ℝ) * x) /
      ((wordDen w : ℝ) + (wordDenPrev w : ℝ) * x) := by rfl

@[simp, grind =] theorem cfBranch_nil (x : ℝ) : cfBranch [] x = x := by simp [cfBranch_def]

@[simp, grind =] theorem cfBranch_singleton (a : ℕ) (x : ℝ) :
    cfBranch [a] x = 1 / ((a : ℝ) + x) := by simp [cfBranch_def]

@[simp, grind =] theorem cfBranch_zero (w : List ℕ) :
    cfBranch w 0 = (wordNum w : ℝ) / (wordDen w : ℝ) := by simp [cfBranch_def]

theorem cfBranch_den_pos {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) {x : ℝ} (hx : -1 / 2 < x) :
    0 < (wordDen w : ℝ) + (wordDenPrev w : ℝ) * x := by
  have hq : (0 : ℝ) < wordDen w := Nat.cast_pos.mpr (wordDen_pos hw)
  have hqp0 : (0 : ℝ) ≤ wordDenPrev w := Nat.cast_nonneg _
  have hqple : (wordDenPrev w : ℝ) ≤ wordDen w := Nat.cast_le.mpr (wordDenPrev_le_wordDen hw)
  nlinarith [hqp0]

theorem neg_half_lt_cfBranch {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) {x : ℝ} (hx : -1 / 2 < x) :
    -1 / 2 < cfBranch w x := by
  cases w with | nil => simpa using hx | cons a t =>
    have hden := cfBranch_den_pos hw hx
    rw [cfBranch_def, lt_div_iff₀ hden]
    have hp : (1 : ℝ) ≤ wordNum (a :: t) :=
      Nat.one_le_cast.mpr (one_le_continuant fun b hb ↦ hw b (List.mem_cons_of_mem a hb))
    have hpp_le : (wordNumPrev (a :: t) : ℝ) ≤ wordNum (a :: t) := by
      cases t with | nil => simp | cons b r =>
        exact Nat.cast_le.mpr (continuant_dropLast_le_continuant
          fun c hc ↦ hw c (List.mem_cons_of_mem a hc))
    have hpp0 : (0 : ℝ) ≤ wordNumPrev (a :: t) := Nat.cast_nonneg _
    have hnum_pos : 0 < (wordNum (a :: t) : ℝ) + (wordNumPrev (a :: t) : ℝ) * x := by
      nlinarith [hpp0]
    nlinarith

private lemma continuantMatrix_append_vec_real (u v : List ℕ) (x : ℝ) :
    ((wordDen (u ++ v) : ℝ) + (wordDenPrev (u ++ v) : ℝ) * x =
      (wordDen u : ℝ) * ((wordDen v : ℝ) + (wordDenPrev v : ℝ) * x) +
        (wordDenPrev u : ℝ) * ((wordNum v : ℝ) + (wordNumPrev v : ℝ) * x)) ∧
    ((wordNum (u ++ v) : ℝ) + (wordNumPrev (u ++ v) : ℝ) * x =
      (wordNum u : ℝ) * ((wordDen v : ℝ) + (wordDenPrev v : ℝ) * x) +
        (wordNumPrev u : ℝ) * ((wordNum v : ℝ) + (wordNumPrev v : ℝ) * x)) := by
  obtain ⟨hu00, hu01, hu10, hu11⟩ := continuantMatrix_entries_eq_word u
  obtain ⟨hv00, hv01, hv10, hv11⟩ := continuantMatrix_entries_eq_word v
  obtain ⟨huv00, huv01, huv10, huv11⟩ := continuantMatrix_entries_eq_word (u ++ v)
  have hm := continuantMatrix_append u v
  have h00 : wordDen (u ++ v) = wordDen u * wordDen v + wordDenPrev u * wordNum v := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℕ ↦ M 0 0) hm
    rwa [huv00, Matrix.mul_apply, Fin.sum_univ_two, hu00, hu01, hv00, hv10] at this
  have h01 : wordDenPrev (u ++ v) = wordDen u * wordDenPrev v + wordDenPrev u * wordNumPrev v := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℕ ↦ M 0 1) hm
    rwa [huv01, Matrix.mul_apply, Fin.sum_univ_two, hu00, hu01, hv01, hv11] at this
  have h10 : wordNum (u ++ v) = wordNum u * wordDen v + wordNumPrev u * wordNum v := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℕ ↦ M 1 0) hm
    rwa [huv10, Matrix.mul_apply, Fin.sum_univ_two, hu10, hu11, hv00, hv10] at this
  have h11 : wordNumPrev (u ++ v) = wordNum u * wordDenPrev v + wordNumPrev u * wordNumPrev v := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℕ ↦ M 1 1) hm
    rwa [huv11, Matrix.mul_apply, Fin.sum_univ_two, hu10, hu11, hv01, hv11] at this
  refine ⟨?_, ?_⟩
  · rw [h00, h01]
    push_cast
    ring
  · rw [h10, h11]
    push_cast
    ring

/-- Composition law `cfBranch (u ++ v) x = cfBranch u (cfBranch v x)`. -/
theorem cfBranch_append {u v : List ℕ} (hv : ∀ a ∈ v, 1 ≤ a) {x : ℝ} (hx : -1 / 2 < x) :
    cfBranch (u ++ v) x = cfBranch u (cfBranch v x) := by
  obtain ⟨hden_eq, hnum_eq⟩ := continuantMatrix_append_vec_real u v x
  have hDv : (wordDen v : ℝ) + (wordDenPrev v : ℝ) * x ≠ 0 := (cfBranch_den_pos hv hx).ne'
  rw [cfBranch_def, cfBranch_def, cfBranch_def, hnum_eq, hden_eq]
  field_simp [hDv]

/-- Exact difference identity for `cfBranch`. -/
theorem cfBranch_sub {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) {x y : ℝ}
    (hx : -1 / 2 < x) (hy : -1 / 2 < y) :
    cfBranch w x - cfBranch w y =
      (-1 : ℝ) ^ w.length * (x - y) /
        (((wordDen w : ℝ) + (wordDenPrev w : ℝ) * x) *
          ((wordDen w : ℝ) + (wordDenPrev w : ℝ) * y)) := by
  have hcas : (wordNumPrev w : ℝ) * (wordDen w : ℝ) -
      (wordNum w : ℝ) * (wordDenPrev w : ℝ) = (-1 : ℝ) ^ w.length := by
    exact_mod_cast wordNumPrev_mul_wordDen_sub w
  rw [cfBranch_def, cfBranch_def,
    div_sub_div _ _ (cfBranch_den_pos hw hx).ne' (cfBranch_den_pos hw hy).ne']
  congr 1
  linear_combination (x - y) * hcas

/-- Exact real derivative of `cfBranch w` at `x > -1/2`. -/
theorem hasDerivAt_cfBranch {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) {x : ℝ} (hx : -1 / 2 < x) :
    HasDerivAt (cfBranch w)
      ((-1 : ℝ) ^ w.length / ((wordDen w : ℝ) + (wordDenPrev w : ℝ) * x) ^ 2) x := by
  have hcas : (wordNumPrev w : ℝ) * (wordDen w : ℝ) -
      (wordNum w : ℝ) * (wordDenPrev w : ℝ) = (-1 : ℝ) ^ w.length := by
    exact_mod_cast wordNumPrev_mul_wordDen_sub w
  have hnum : HasDerivAt (fun t : ℝ ↦ (wordNum w : ℝ) + (wordNumPrev w : ℝ) * t)
      (wordNumPrev w : ℝ) x := by
    simpa using ((hasDerivAt_id x).const_mul (wordNumPrev w : ℝ)).const_add (wordNum w : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ (wordDen w : ℝ) + (wordDenPrev w : ℝ) * t)
      (wordDenPrev w : ℝ) x := by
    simpa using ((hasDerivAt_id x).const_mul (wordDenPrev w : ℝ)).const_add (wordDen w : ℝ)
  have hdiv := hnum.div hden (cfBranch_den_pos hw hx).ne'
  have hfn : ((fun t : ℝ ↦ (wordNum w : ℝ) + (wordNumPrev w : ℝ) * t) /
      fun t : ℝ ↦ (wordDen w : ℝ) + (wordDenPrev w : ℝ) * t) = cfBranch w :=
    funext fun t ↦ (cfBranch_def w t).symm
  rw [hfn] at hdiv
  convert hdiv using 1
  congr 1
  linear_combination -hcas

theorem continuousOn_cfBranch {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) :
    ContinuousOn (cfBranch w) (Ioi (-1 / 2 : ℝ)) := fun _ hx ↦
  (hasDerivAt_cfBranch hw hx).continuousAt.continuousWithinAt

theorem cfBranch_mapsTo_Icc_zero_one {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) :
    MapsTo (cfBranch w) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  intro x ⟨hx0, hx1⟩
  have hden : 0 < (wordDen w : ℝ) + (wordDenPrev w : ℝ) * x := cfBranch_den_pos hw (by linarith)
  have hp_le : (wordNum w : ℝ) ≤ wordDen w := Nat.cast_le.mpr (wordNum_le_wordDen hw)
  rw [mem_Icc, cfBranch_def]
  refine ⟨div_nonneg (by positivity) hden.le, (div_le_one hden).mpr ?_⟩
  rcases w with _ | ⟨a, t⟩
  · simp
    linarith
  · have hpp_le : (wordNumPrev (a :: t) : ℝ) ≤ wordDenPrev (a :: t) := by
      cases t with | nil => simp | cons b r =>
        exact Nat.cast_le.mpr (continuant_tail_le_continuant
          fun c hc ↦ hw c (List.dropLast_subset (a :: b :: r) hc))
    nlinarith

theorem cfBranch_injOn {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) :
    InjOn (cfBranch w) (Ioi (-1 / 2 : ℝ)) := by
  intro x hx y hy hxy
  have hsub := cfBranch_sub hw hx hy
  rw [hxy, sub_self] at hsub
  have hden : ((wordDen w : ℝ) + (wordDenPrev w : ℝ) * x) *
      ((wordDen w : ℝ) + (wordDenPrev w : ℝ) * y) ≠ 0 :=
    mul_ne_zero (cfBranch_den_pos hw hx).ne' (cfBranch_den_pos hw hy).ne'
  have hnum : (-1 : ℝ) ^ w.length * (x - y) = 0 := (div_eq_zero_iff.mp hsub.symm).resolve_right hden
  exact sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left (pow_ne_zero w.length (by norm_num)))

theorem abs_cfBranch_sub_le {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |cfBranch w x - cfBranch w y| ≤ |x - y| / (wordDen w : ℝ) ^ 2 := by
  rw [cfBranch_sub hw (by linarith [hx.1]) (by linarith [hy.1])]
  have hq : (0 : ℝ) < wordDen w := Nat.cast_pos.mpr (wordDen_pos hw)
  have hqp : (0 : ℝ) ≤ wordDenPrev w := Nat.cast_nonneg _
  have hdx : (wordDen w : ℝ) ≤ (wordDen w : ℝ) + (wordDenPrev w : ℝ) * x := by
    nlinarith [hx.1, hqp]
  have hdy : (wordDen w : ℝ) ≤ (wordDen w : ℝ) + (wordDenPrev w : ℝ) * y := by
    nlinarith [hy.1, hqp]
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (mul_pos (lt_of_lt_of_le hq hdx) (lt_of_lt_of_le hq hdy))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)

theorem abs_cfBranch_sub_ge {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |x - y| / (4 * (wordDen w : ℝ) ^ 2) ≤ |cfBranch w x - cfBranch w y| := by
  rw [cfBranch_sub hw (by linarith [hx.1]) (by linarith [hy.1])]
  have hq : (0 : ℝ) < wordDen w := Nat.cast_pos.mpr (wordDen_pos hw)
  have hqp0 : (0 : ℝ) ≤ wordDenPrev w := Nat.cast_nonneg _
  have hqple : (wordDenPrev w : ℝ) ≤ wordDen w := Nat.cast_le.mpr (wordDenPrev_le_wordDen hw)
  have hdx_pos : 0 < (wordDen w : ℝ) + (wordDenPrev w : ℝ) * x := by nlinarith [hx.1, hqp0]
  have hdy_pos : 0 < (wordDen w : ℝ) + (wordDenPrev w : ℝ) * y := by nlinarith [hy.1, hqp0]
  have hdx_le : (wordDen w : ℝ) + (wordDenPrev w : ℝ) * x ≤ 2 * (wordDen w : ℝ) := by
    nlinarith [hx.2]
  have hdy_le : (wordDen w : ℝ) + (wordDenPrev w : ℝ) * y ≤ 2 * (wordDen w : ℝ) := by
    nlinarith [hy.2]
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (mul_pos hdx_pos hdy_pos)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hdx_pos hdy_pos) (by nlinarith)

private def wordToSeq (w : List ℕ) (c : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else if h : j - 1 < w.length then w[j - 1] else c (j - w.length)

private lemma wordToSeq_lt {w : List ℕ} (c : ℕ → ℕ) {i : ℕ} (hi : i < w.length) :
    wordToSeq w c (i + 1) = w[i] := by simp [wordToSeq, hi]

private lemma wordToSeq_ge {w : List ℕ} (c : ℕ → ℕ) {i : ℕ} (hi : w.length ≤ i) :
    wordToSeq w c (i + 1) = c (i + 1 - w.length) := by
  simp [wordToSeq, show ¬(i < w.length) by omega]

private lemma cfDenSeq_wordToSeq (w : List ℕ) (c : ℕ → ℕ) :
    cfDenSeq (wordToSeq w c) w.length = wordDen w := by
  rw [cfDenSeq_eq_continuant, wordDen_def]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  exact wordToSeq_lt c (by simpa using h1)

private lemma cfDenPrev_wordToSeq (w : List ℕ) (c : ℕ → ℕ) :
    cfDenPrev (wordToSeq w c) w.length = wordDenPrev w := by
  rcases w.eq_nil_or_concat with rfl | ⟨u, a, rfl⟩
  · simp
  · rw [List.concat_eq_append, List.length_append, List.length_singleton, cfDenPrev_succ,
      wordDenPrev_append_singleton, cfDenSeq_eq_continuant, wordDen_def]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    have hi : i < u.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [wordToSeq_lt c (by
      simp
      omega), List.getElem_append_left hi]

private lemma cfNumSeqInt_zero_wordToSeq (w : List ℕ) (c : ℕ → ℕ) :
    cfNumSeqInt 0 (wordToSeq w c) w.length = (wordNum w : ℤ) := by
  cases w with | nil => simp | cons a t =>
    rw [List.length_cons, cfNumSeqInt_def, zero_mul, zero_add,
      cfNum_succ_eq_continuant, wordNum_def]
    congr 1
    congr 1
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    have hi : i < t.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [wordToSeq_lt c (by
      simp
      omega), List.getElem_cons_succ]

private lemma cfNumZeroPrev_wordToSeq (w : List ℕ) (c : ℕ → ℕ) :
    cfNumZeroPrev (wordToSeq w c) w.length = (wordNumPrev w : ℤ) := by
  rcases w.eq_nil_or_concat with rfl | ⟨u, a, rfl⟩
  · simp
  · rw [List.concat_eq_append, List.length_append, List.length_singleton, cfNumZeroPrev_succ,
      wordNumPrev_append_singleton, ← cfNumSeqInt_zero_wordToSeq u c]
    exact cfNumSeqInt_zero_congr fun j hj1 hj2 ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      have hi : i < u.length := by omega
      rw [wordToSeq_lt c (by
        simp
        omega), wordToSeq_lt c hi, List.getElem_append_left hi]

private lemma cfBranch_eq_cylinderParamEval (w : List ℕ) (c : ℕ → ℕ) (x : ℝ) :
    cfBranch w x = cylinderParamEval (wordToSeq w c) w.length x := by
  rw [cfBranch_def, cylinderParamEval_def, cfNumSeqInt_zero_wordToSeq, cfNumZeroPrev_wordToSeq,
    cfDenSeq_wordToSeq, cfDenPrev_wordToSeq]
  push_cast
  ring

/-- Exact diameter of `cfBranch w '' Icc 0 1`. -/
theorem diam_cfBranch_Icc_eq {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) :
    Metric.diam (cfBranch w '' Icc (0 : ℝ) 1) =
      1 / ((wordDen w : ℝ) * ((wordDen w : ℝ) + (wordDenPrev w : ℝ))) := by
  have ha : ∀ j, 1 ≤ j → j ≤ w.length → 1 ≤ wordToSeq w (fun _ ↦ 1) j := fun j hj1 hj2 ↦ by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [wordToSeq_lt _ (by omega)]
    exact hw w[i] (List.getElem_mem (by omega))
  have himg : cfBranch w '' Icc (0 : ℝ) 1 = closedCylinder (wordToSeq w (fun _ ↦ 1)) w.length := by
    rw [closedCylinder_eq_image ha]
    exact image_congr fun x _ ↦ cfBranch_eq_cylinderParamEval w (fun _ ↦ 1) x
  rw [himg, diam_closedCylinder ha, cfDenSeq_wordToSeq, cfDenPrev_wordToSeq]

/-- Bridge between prepending `w` to an infinite continued fraction `c` and `cfBranch w`. -/
theorem infEvalInt_prepend_eq_cfBranch {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a)
    {c : ℕ → ℕ} (hc : ∀ j, 1 ≤ c (j + 1)) :
    infEvalInt 0 (fun j ↦ if j = 0 then 0 else if h : j - 1 < w.length then w[j - 1] else
      c (j - w.length)) = cfBranch w (infEvalInt 0 c) := by
  change infEvalInt 0 (wordToSeq w c) = cfBranch w (infEvalInt 0 c)
  have hseq : ∀ i, 1 ≤ i → 1 ≤ wordToSeq w c i := fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    by_cases hlt : m < w.length
    · rw [wordToSeq_lt c hlt]
      exact hw w[m] (List.getElem_mem hlt)
    · rw [wordToSeq_ge c (not_lt.mp hlt)]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m + 1 - w.length by omega)
      rw [hk]
      exact hc k
  have hinf_tail : infEvalInt 0 (fun i ↦ wordToSeq w c (w.length + i)) = infEvalInt 0 c := by
    rw [infEvalInt_def, infEvalInt_def]
    congr 1
    ext n
    simp only [finEvalInt_def]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    rw [show w.length + (i + 1) = (w.length + i) + 1 by omega, wordToSeq_ge c (by omega)]
    congr 1
    omega
  rw [cfBranch_eq_cylinderParamEval w c,
    cylinderParamEval_eq_foldr (fun j hj _ ↦ hseq j hj)
      (infEvalInt_zero_pos fun i hi ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
        exact hc k).le,
    ← hinf_tail]
  exact infEvalInt_zero_eq_foldr hseq w.length

end WordContinuants

end PaperLib.GenContFract
