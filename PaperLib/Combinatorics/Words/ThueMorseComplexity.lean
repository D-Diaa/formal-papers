module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Data.Nat.Log

import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap
import PaperLib.Combinatorics.Words.OverlapFree
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.PowModTotient
import TauCeti.Data.Nat.Digits

/-!
# Subword Complexity of the Thue–Morse Sequence and Odd-Stride Factor Reachability

This module establishes the exact subword complexity $p_{\mathbf{t}}(n)$ of the binary Thue–Morse
sequence `TauCeti.thueMorse`, Avgustinovich's linear upper bound $p_{\mathbf{t}}(n) \le (10 / 3) n$,
and Blanchet-Sadri et al.'s odd-stride factor reachability theorem for multiples of an odd length:

1. **Base-$2$ block digit-sum additivity**: `InfiniteWord.sum_digits_two_mul_pow_add` proves
   `(Nat.digits 2 (m * 2 ^ E + r)).sum = (Nat.digits 2 m).sum + (Nat.digits 2 r).sum` for
   $r < 2^E$ (complementing `PaperLib.ThueMorse.thueMorse_mul_two_pow_add`).
2. **Parity separation for length $n \ge 5$**:
   `InfiniteWord.infSlice_thueMorse_two_mul_ne_two_mul_add_one` shows that no length-$n$ factor
   starting at an even index equals a length-$n$ factor starting at an odd index when $n \ge 5$, as
   equality forces an alternating length-$5$ overlap `[a, !a, a, !a, a]`, contradicting
   `List.isOverlapFreeInf_thueMorse`.
3. **Exact complexity recurrences and base values**: explicit injective word maps and left-inverses
   biject even-start and odd-start length-$n$ factors with lower-length factor sets, proving
   `InfiniteWord.oneSidedComplexity_thueMorse_two_mul` ($p(2m) = p(m) + p(m+1)$ for $m \ge 3$) and
   `InfiniteWord.oneSidedComplexity_thueMorse_two_mul_add_one` ($p(2m+1) = 2 p(m+1)$ for $m \ge 2$),
   together with exact base values $p(1) = 2$, $p(2) = 4$, $p(3) = 6$, and $p(4) = 10$.
4. **Brlek's closed form and Avgustinovich's $10 / 3$ bound**: `InfiniteWord.brlekComplexity` and
   `InfiniteWord.oneSidedComplexity_thueMorse_eq_brlek` establish Brlek's exact dyadic formula for
   all $n \in \mathbb{N}$ (and its parametric form
   `InfiniteWord.oneSidedComplexity_thueMorse_of_pow_add_add_one`), yielding
   `InfiniteWord.three_mul_oneSidedComplexity_thueMorse_le` ($3 p(n) \le 10 n$ for $n \ge 1$)
   and `InfiniteWord.oneSidedComplexity_thueMorse_le_div`, together with the $n = 0$ non-vacuity
   check `InfiniteWord.not_three_mul_oneSidedComplexity_thueMorse_zero_le`.
5. **Odd-stride factor reachability**: `InfiniteWord.exists_infSlice_thueMorse_mul_eq` and
   `InfiniteWord.exists_infSlice_thueMorse_mul_eq_of_mem` show that for every odd $n$, every
   length-$n$ factor of `TauCeti.thueMorse` occurs at an index divisible by $n$.

## Main declarations

* `InfiniteWord.sum_digits_two_mul_pow_add`.
* `InfiniteWord.infSlice_thueMorse_two_mul_ne_two_mul_add_one`.
* `InfiniteWord.oneSidedComplexity_thueMorse_two_mul`,
  `InfiniteWord.oneSidedComplexity_thueMorse_two_mul_add_one`.
* `InfiniteWord.oneSidedComplexity_thueMorse_one`, `InfiniteWord.oneSidedComplexity_thueMorse_two`,
  `InfiniteWord.oneSidedComplexity_thueMorse_three`,
  `InfiniteWord.oneSidedComplexity_thueMorse_four`.
* `InfiniteWord.brlekComplexity`, `InfiniteWord.brlekComplexity_def`,
  `InfiniteWord.brlekComplexity_zero`, `InfiniteWord.brlekComplexity_one`,
  `InfiniteWord.brlekComplexity_two`, `InfiniteWord.brlekComplexity_of_pow_add_add_one`,
  `InfiniteWord.oneSidedComplexity_thueMorse_eq_brlek`,
  `InfiniteWord.oneSidedComplexity_thueMorse_of_pow_add_add_one`.
* `InfiniteWord.three_mul_oneSidedComplexity_thueMorse_le`,
  `InfiniteWord.oneSidedComplexity_thueMorse_le_div`,
  `InfiniteWord.not_three_mul_oneSidedComplexity_thueMorse_zero_le`.
* `InfiniteWord.exists_infSlice_thueMorse_mul_eq`,
  `InfiniteWord.exists_infSlice_thueMorse_mul_eq_of_mem`.
-/

namespace InfiniteWord

open TauCeti

/-! ### 1. Base-2 Block Digit-Sum Additivity and XOR Law -/

section BlockXor

/-- For $r < 2^E$, the binary digit sum of $m \cdot 2^E + r$ splits additively as the sum of the
binary digit sums of $m$ and $r$. -/
public theorem sum_digits_two_mul_pow_add {m E r : ℕ} (hr : r < 2 ^ E) :
    (Nat.digits 2 (m * 2 ^ E + r)).sum = (Nat.digits 2 m).sum + (Nat.digits 2 r).sum := by
  induction E generalizing r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr
    simp
  | succ E ih =>
    have hr2 : r / 2 < 2 ^ E := by rw [pow_succ'] at hr; omega
    have hsplit : m * 2 ^ (E + 1) + r = r % 2 + 2 * (m * 2 ^ E + r / 2) := by
      calc m * 2 ^ (E + 1) + r = 2 * (m * 2 ^ E) + (r % 2 + 2 * (r / 2)) := by
            rw [pow_succ', Nat.mod_add_div]; ring
        _ = r % 2 + 2 * (m * 2 ^ E + r / 2) := by ring
    have hrsplit : r = r % 2 + 2 * (r / 2) := (Nat.mod_add_div r 2).symm
    have h1 := Nat.sum_digits_add_mul (b := 2) (Nat.mod_lt r two_pos) (m * 2 ^ E + r / 2)
    have h2 := Nat.sum_digits_add_mul (b := 2) (Nat.mod_lt r two_pos) (r / 2)
    rw [← hsplit] at h1
    rw [← hrsplit] at h2
    rw [h1, h2, ih hr2]
    omega

end BlockXor

/-! ### 2. Parity Separation and Complexity Recurrences -/

section ParityAndRecurrences

private lemma infSlice_infiniteWord_eq_list {α : Type*} (w : ℕ → α) (i n : ℕ) :
    InfiniteWord.infSlice w i n = List.infSlice w i n := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [InfiniteWord.getElem_infSlice, List.getElem_infSlice]

private lemma thueMorse_two_mul_add_one_eq_not_two_mul (k : ℕ) :
    thueMorse (2 * k + 1) = !thueMorse (2 * k) := by
  rw [thueMorse_two_mul, thueMorse_two_mul_add_one]

/-- For every length $n \ge 5$, no length-$n$ factor of `thueMorse` occurring at an even position
coincides with a length-$n$ factor occurring at an odd position. -/
public theorem infSlice_thueMorse_two_mul_ne_two_mul_add_one {n i₁ i₂ : ℕ} (hn : 5 ≤ n) :
    InfiniteWord.infSlice thueMorse (2 * i₁) n ≠
      InfiniteWord.infSlice thueMorse (2 * i₂ + 1) n := by
  intro heq
  have hget : ∀ k < 5, thueMorse (2 * i₁ + k) = thueMorse (2 * i₂ + 1 + k) := fun k hk ↦ by
    have hk₁ : k < (InfiniteWord.infSlice thueMorse (2 * i₁) n).length := by
      rw [InfiniteWord.length_infSlice]; omega
    have hk₂ : k < (InfiniteWord.infSlice thueMorse (2 * i₂ + 1) n).length := by
      rw [InfiniteWord.length_infSlice]; omega
    have hidx := congrArg (fun l : List Bool ↦ l[k]?) heq
    rw [List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂,
      InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice] at hidx
    exact Option.some.inj hidx
  let a : Bool := thueMorse (2 * i₁)
  have h0 : thueMorse (2 * i₁ + 0) = a := rfl
  have h1 : thueMorse (2 * i₁ + 1) = !a := thueMorse_two_mul_add_one_eq_not_two_mul i₁
  have h2 : thueMorse (2 * i₁ + 2) = a := by
    have he1 := hget 1 (by omega)
    have he2 := hget 2 (by omega)
    have hodd : thueMorse (2 * (i₂ + 1) + 1) = !thueMorse (2 * (i₂ + 1)) :=
      thueMorse_two_mul_add_one_eq_not_two_mul (i₂ + 1)
    rw [show 2 * i₂ + 1 + 1 = 2 * (i₂ + 1) by omega] at he1
    rw [show 2 * i₂ + 1 + 2 = 2 * (i₂ + 1) + 1 by omega] at he2
    rw [he2, hodd, ← he1, h1, Bool.not_not]
  have h3 : thueMorse (2 * i₁ + 3) = !a := by
    rw [show 2 * i₁ + 3 = 2 * (i₁ + 1) + 1 by omega, thueMorse_two_mul_add_one_eq_not_two_mul,
      show 2 * (i₁ + 1) = 2 * i₁ + 2 by omega, h2]
  have h4 : thueMorse (2 * i₁ + 4) = a := by
    have he3 := hget 3 (by omega)
    have he4 := hget 4 (by omega)
    have hodd : thueMorse (2 * (i₂ + 2) + 1) = !thueMorse (2 * (i₂ + 2)) :=
      thueMorse_two_mul_add_one_eq_not_two_mul (i₂ + 2)
    rw [show 2 * i₂ + 1 + 3 = 2 * (i₂ + 2) by omega] at he3
    rw [show 2 * i₂ + 1 + 4 = 2 * (i₂ + 2) + 1 by omega] at he4
    rw [he4, hodd, ← he3, h3, Bool.not_not]
  have hsl : List.infSlice thueMorse (2 * i₁) 5 = [a, !a, a, !a, a] := by
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    rw [List.getElem_infSlice]
    rw [List.length_infSlice] at hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hfac : List.IsFactorOfInf [a, !a, a, !a, a] thueMorse := by
    rw [List.isFactorOfInf_iff]
    exact ⟨2 * i₁, by simpa using hsl⟩
  exact List.isOverlapFreeInf_thueMorse [a, !a, a, !a, a] hfac ⟨a, [!a], rfl⟩

private def evenFactors (n : ℕ) : Set (List Bool) :=
  {u | ∃ i : ℕ, InfiniteWord.infSlice thueMorse (2 * i) n = u}

private def oddFactors (n : ℕ) : Set (List Bool) :=
  {u | ∃ i : ℕ, InfiniteWord.infSlice thueMorse (2 * i + 1) n = u}

private lemma oneSidedLanguageOfLength_thueMorse_eq_union (n : ℕ) :
    InfiniteWord.oneSidedLanguageOfLength thueMorse n = evenFactors n ∪ oddFactors n := by
  ext u
  rw [InfiniteWord.mem_oneSidedLanguageOfLength_iff]
  constructor
  · rintro ⟨j, hj⟩
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · left; exact ⟨j / 2, by simpa [show 2 * (j / 2) = j by omega] using hj⟩
    · right; exact ⟨j / 2, by simpa [show 2 * (j / 2) + 1 = j by omega] using hj⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨2 * i, hi⟩
    · exact ⟨2 * i + 1, hi⟩

private lemma evenFactors_finite (n : ℕ) : (evenFactors n).Finite :=
  (InfiniteWord.oneSidedLanguageOfLength_finite thueMorse n).subset fun _ ⟨i, hi⟩ ↦ ⟨2 * i, hi⟩

private lemma oddFactors_finite (n : ℕ) : (oddFactors n).Finite :=
  (InfiniteWord.oneSidedLanguageOfLength_finite thueMorse n).subset fun _ ⟨i, hi⟩ ↦ ⟨2 * i + 1, hi⟩

private lemma oneSidedComplexity_thueMorse_eq_add {n : ℕ} (hn : 5 ≤ n) :
    InfiniteWord.oneSidedComplexity thueMorse n = (evenFactors n).ncard + (oddFactors n).ncard := by
  rw [InfiniteWord.oneSidedComplexity_def, oneSidedLanguageOfLength_thueMorse_eq_union]
  refine Set.ncard_union_eq ?_ (evenFactors_finite n) (oddFactors_finite n)
  rw [Set.disjoint_left]
  rintro u ⟨i₁, rfl⟩ ⟨i₂, hi₂⟩
  exact infSlice_thueMorse_two_mul_ne_two_mul_add_one hn hi₂.symm

private def extractEven : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | a :: _ :: xs => a :: extractEven xs

@[simp]
private lemma extractEven_nil : extractEven [] = [] := rfl

@[simp]
private lemma extractEven_cons_cons (a b : Bool) (xs : List Bool) :
    extractEven (a :: b :: xs) = a :: extractEven xs := rfl

private def oddFlipTailExtract : List Bool → List Bool
  | [] => []
  | a :: xs => (!a) :: extractEven xs

private def expandEvenOdd : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | a :: b :: xs => a :: (!a) :: expandEvenOdd (b :: xs)

@[simp]
private lemma expandEvenOdd_cons_cons (a b : Bool) (xs : List Bool) :
    expandEvenOdd (a :: b :: xs) = a :: (!a) :: expandEvenOdd (b :: xs) := rfl

private def expandOddHead : List Bool → List Bool
  | [] => []
  | a :: xs => (!a) :: thueMorseMorphism.expandWord xs

private def expandOddEven : List Bool → List Bool
  | [] => []
  | [a] => [!a]
  | a :: b :: xs => (!a) :: expandEvenOdd (b :: xs)

private lemma extractEven_expandWord_thueMorse (u : List Bool) :
    extractEven (thueMorseMorphism.expandWord u) = u := by
  induction u with
  | nil => rw [UniformMorphism.expandWord_nil]; rfl
  | cons a u ih =>
    rw [UniformMorphism.expandWord_cons]
    have hwb : thueMorseMorphism.wordBlock a = [a, !a] := by
      rw [UniformMorphism.wordBlock_def]
      have hfr : List.finRange 2 = [0, 1] := rfl
      rw [hfr, List.map_cons, List.map_cons, List.map_nil, thueMorseMorphism_block_zero,
        thueMorseMorphism_block_one]
    rw [hwb, List.cons_append, List.singleton_append, extractEven_cons_cons, ih]

private lemma expandWord_thueMorse_injective :
    Function.Injective thueMorseMorphism.expandWord :=
  Function.HasLeftInverse.injective ⟨extractEven, extractEven_expandWord_thueMorse⟩

private lemma extractEven_expandEvenOdd (u : List Bool) : extractEven (expandEvenOdd u) = u := by
  match u with
  | [] => rfl
  | [a] => rfl
  | a :: b :: xs =>
    rw [expandEvenOdd_cons_cons, extractEven_cons_cons, extractEven_expandEvenOdd (b :: xs)]

private lemma expandEvenOdd_injective : Function.Injective expandEvenOdd :=
  Function.HasLeftInverse.injective ⟨extractEven, extractEven_expandEvenOdd⟩

private lemma oddFlipTailExtract_expandOddHead (u : List Bool) :
    oddFlipTailExtract (expandOddHead u) = u := by
  cases u with
  | nil => rfl
  | cons a xs =>
    rw [expandOddHead, oddFlipTailExtract, Bool.not_not, extractEven_expandWord_thueMorse]

private lemma expandOddHead_injective : Function.Injective expandOddHead :=
  Function.HasLeftInverse.injective ⟨oddFlipTailExtract, oddFlipTailExtract_expandOddHead⟩

private lemma oddFlipTailExtract_expandOddEven (u : List Bool) :
    oddFlipTailExtract (expandOddEven u) = u := by
  cases u with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => simp [expandOddEven, oddFlipTailExtract]
    | cons b ys =>
      rw [expandOddEven, oddFlipTailExtract, Bool.not_not, extractEven_expandEvenOdd]

private lemma expandOddEven_injective : Function.Injective expandOddEven :=
  Function.HasLeftInverse.injective ⟨oddFlipTailExtract, oddFlipTailExtract_expandOddEven⟩

private lemma expandWord_thueMorse_infSlice (i k : ℕ) :
    thueMorseMorphism.expandWord (InfiniteWord.infSlice thueMorse i k) =
      InfiniteWord.infSlice thueMorse (2 * i) (2 * k) := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  rw [thueMorseMorphism.getElem_expandWord _ j hj₁, thueMorseMorphism_block,
    InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
  rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
  · simp only [hj0, ↓reduceIte]
    rw [show 2 * i + j = 2 * (i + j / 2) by omega, thueMorse_two_mul]
  · simp only [hj1, Nat.one_ne_zero, ↓reduceIte]
    rw [show 2 * i + j = 2 * (i + j / 2) + 1 by omega, thueMorse_two_mul_add_one]

private lemma infSlice_succ_left (i k : ℕ) :
    InfiniteWord.infSlice thueMorse i (k + 1) =
      thueMorse i :: InfiniteWord.infSlice thueMorse (i + 1) k := by
  rw [show k + 1 = 1 + k by omega, InfiniteWord.infSlice_add, InfiniteWord.infSlice_one,
    List.singleton_append]

private lemma expandEvenOdd_infSlice (i m : ℕ) :
    expandEvenOdd (InfiniteWord.infSlice thueMorse i (m + 1)) =
      InfiniteWord.infSlice thueMorse (2 * i) (2 * m + 1) := by
  induction m generalizing i with
  | zero =>
    simp [expandEvenOdd, InfiniteWord.infSlice_one, thueMorse_two_mul]
  | succ m ih =>
    rw [infSlice_succ_left, infSlice_succ_left (i + 1), expandEvenOdd_cons_cons,
      ← infSlice_succ_left (i + 1), ih (i + 1), ← thueMorse_two_mul_add_one i,
      ← thueMorse_two_mul i]
    conv_rhs =>
      rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, InfiniteWord.infSlice_add,
        show (2 : ℕ) = 1 + 1 by rfl, InfiniteWord.infSlice_add, InfiniteWord.infSlice_one,
        InfiniteWord.infSlice_one, show 2 * i + (1 + 1) = 2 * (i + 1) by omega]
    rfl

private lemma expandOddHead_infSlice (i m : ℕ) :
    expandOddHead (InfiniteWord.infSlice thueMorse i (m + 1)) =
      InfiniteWord.infSlice thueMorse (2 * i + 1) (2 * m + 1) := by
  rw [infSlice_succ_left, expandOddHead, expandWord_thueMorse_infSlice,
    ← thueMorse_two_mul_add_one i, show 2 * m + 1 = 1 + 2 * m by omega, InfiniteWord.infSlice_add,
    InfiniteWord.infSlice_one, List.singleton_append, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]

private lemma expandOddEven_infSlice (i : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    expandOddEven (InfiniteWord.infSlice thueMorse i (m + 1)) =
      InfiniteWord.infSlice thueMorse (2 * i + 1) (2 * m) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [infSlice_succ_left, infSlice_succ_left (i + 1), expandOddEven, ← infSlice_succ_left,
    expandEvenOdd_infSlice, ← thueMorse_two_mul_add_one i]
  conv_rhs =>
    rw [show 2 * (m' + 1) = 1 + (2 * m' + 1) by omega, InfiniteWord.infSlice_add,
      InfiniteWord.infSlice_one, List.singleton_append, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]

private lemma evenFactors_two_mul (m : ℕ) :
    evenFactors (2 * m) =
      thueMorseMorphism.expandWord '' InfiniteWord.oneSidedLanguageOfLength thueMorse m := by
  ext u
  simp only [evenFactors, Set.mem_ofPred_eq, Set.mem_image,
    InfiniteWord.mem_oneSidedLanguageOfLength_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨InfiniteWord.infSlice thueMorse i m, ⟨i, rfl⟩,
      by rw [expandWord_thueMorse_infSlice, hi]⟩,
    fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, by rw [← expandWord_thueMorse_infSlice, hi]⟩⟩

private lemma oddFactors_two_mul {m : ℕ} (hm : 1 ≤ m) :
    oddFactors (2 * m) =
      expandOddEven '' InfiniteWord.oneSidedLanguageOfLength thueMorse (m + 1) := by
  ext u
  simp only [oddFactors, Set.mem_ofPred_eq, Set.mem_image,
    InfiniteWord.mem_oneSidedLanguageOfLength_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨InfiniteWord.infSlice thueMorse i (m + 1), ⟨i, rfl⟩,
      by rw [expandOddEven_infSlice i hm, hi]⟩,
    fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, by rw [← expandOddEven_infSlice i hm, hi]⟩⟩

private lemma evenFactors_two_mul_add_one (m : ℕ) :
    evenFactors (2 * m + 1) =
      expandEvenOdd '' InfiniteWord.oneSidedLanguageOfLength thueMorse (m + 1) := by
  ext u
  simp only [evenFactors, Set.mem_ofPred_eq, Set.mem_image,
    InfiniteWord.mem_oneSidedLanguageOfLength_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨InfiniteWord.infSlice thueMorse i (m + 1), ⟨i, rfl⟩,
      by rw [expandEvenOdd_infSlice, hi]⟩,
    fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, by rw [← expandEvenOdd_infSlice, hi]⟩⟩

private lemma oddFactors_two_mul_add_one (m : ℕ) :
    oddFactors (2 * m + 1) =
      expandOddHead '' InfiniteWord.oneSidedLanguageOfLength thueMorse (m + 1) := by
  ext u
  simp only [oddFactors, Set.mem_ofPred_eq, Set.mem_image,
    InfiniteWord.mem_oneSidedLanguageOfLength_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨InfiniteWord.infSlice thueMorse i (m + 1), ⟨i, rfl⟩,
      by rw [expandOddHead_infSlice, hi]⟩,
    fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, by rw [← expandOddHead_infSlice, hi]⟩⟩

/-- **Even-length subword complexity recurrence for `thueMorse`**: for every $m \ge 3$,
$p_{\mathbf{t}}(2m) = p_{\mathbf{t}}(m) + p_{\mathbf{t}}(m + 1)$. -/
public theorem oneSidedComplexity_thueMorse_two_mul {m : ℕ} (hm : 3 ≤ m) :
    InfiniteWord.oneSidedComplexity thueMorse (2 * m) =
      InfiniteWord.oneSidedComplexity thueMorse m +
        InfiniteWord.oneSidedComplexity thueMorse (m + 1) := by
  rw [oneSidedComplexity_thueMorse_eq_add (by omega), evenFactors_two_mul,
    oddFactors_two_mul (by omega),
    expandWord_thueMorse_injective.injOn.ncard_image,
    expandOddEven_injective.injOn.ncard_image,
    InfiniteWord.oneSidedComplexity_def, InfiniteWord.oneSidedComplexity_def]

/-- **Odd-length subword complexity recurrence for `thueMorse`**: for every $m \ge 2$,
$p_{\mathbf{t}}(2m + 1) = 2 p_{\mathbf{t}}(m + 1)$. -/
public theorem oneSidedComplexity_thueMorse_two_mul_add_one {m : ℕ} (hm : 2 ≤ m) :
    InfiniteWord.oneSidedComplexity thueMorse (2 * m + 1) =
      2 * InfiniteWord.oneSidedComplexity thueMorse (m + 1) := by
  rw [oneSidedComplexity_thueMorse_eq_add (by omega), evenFactors_two_mul_add_one,
    oddFactors_two_mul_add_one,
    expandEvenOdd_injective.injOn.ncard_image,
    expandOddHead_injective.injOn.ncard_image,
    ← InfiniteWord.oneSidedComplexity_def, two_mul]

end ParityAndRecurrences

/-! ### 3. Base Complexities for Lengths 1 through 4 -/

section BaseComplexities

private def boolWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (boolWords n).image (false :: ·) ∪ (boolWords n).image (true :: ·)

private lemma mem_boolWords_iff {n : ℕ} {u : List Bool} : u ∈ boolWords n ↔ u.length = n := by
  induction n generalizing u with
  | zero => simp [boolWords]
  | succ n ih =>
    simp only [boolWords, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [hv]
    · intro hlen
      cases u with
      | nil => simp at hlen
      | cons b v =>
        cases b
        · left; exact ⟨v, by simpa using hlen, rfl⟩
        · right; exact ⟨v, by simpa using hlen, rfl⟩

private def tmPrefix15 : List Bool :=
  [false, true, true, false, true, false, false, true, true, false, false, true, false, true, true]

private lemma infPrefix_thueMorse_15 : List.infPrefix thueMorse 15 = tmPrefix15 := by
  rw [List.infPrefix_def]
  have h15 : List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
  have h0 : thueMorse 0 = false := thueMorse_zero
  have h1 : thueMorse 1 = true := thueMorse_one
  have h2 : thueMorse 2 = true := by simpa using thueMorse_two_mul 1
  have h3 : thueMorse 3 = false := by simpa using thueMorse_two_mul_add_one 1
  have h4 : thueMorse 4 = true := by simpa [h2] using thueMorse_two_mul 2
  have h5 : thueMorse 5 = false := by simpa [h2] using thueMorse_two_mul_add_one 2
  have h6 : thueMorse 6 = false := by simpa [h3] using thueMorse_two_mul 3
  have h7 : thueMorse 7 = true := by simpa [h3] using thueMorse_two_mul_add_one 3
  have h8 : thueMorse 8 = true := by simpa [h4] using thueMorse_two_mul 4
  have h9 : thueMorse 9 = false := by simpa [h4] using thueMorse_two_mul_add_one 4
  have h10 : thueMorse 10 = false := by simpa [h5] using thueMorse_two_mul 5
  have h11 : thueMorse 11 = true := by simpa [h5] using thueMorse_two_mul_add_one 5
  have h12 : thueMorse 12 = false := by simpa [h6] using thueMorse_two_mul 6
  have h13 : thueMorse 13 = true := by simpa [h6] using thueMorse_two_mul_add_one 6
  have h14 : thueMorse 14 = true := by simpa [h7] using thueMorse_two_mul 7
  simp [h15, tmPrefix15, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private lemma oneSidedComplexity_thueMorse_eq_card_filter {n : ℕ} (hn : n ≤ 4)
    (hlower : ∀ u ∈ (boolWords n).filter List.IsOverlapFreeWord,
      ∃ i ∈ Finset.range 12, (tmPrefix15.drop i).take n = u) :
    InfiniteWord.oneSidedComplexity thueMorse n =
      ((boolWords n).filter List.IsOverlapFreeWord).card := by
  have hset : InfiniteWord.oneSidedLanguageOfLength thueMorse n =
      ↑((boolWords n).filter List.IsOverlapFreeWord) := by
    ext u
    rw [Finset.mem_coe, Finset.mem_filter, mem_boolWords_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨InfiniteWord.length_infSlice _ _ _, ?_⟩
      intro v hv
      have hfac : List.IsFactorOfInf v thueMorse := by
        have hv' : v <:+: List.infSlice thueMorse i n := by
          rwa [← infSlice_infiniteWord_eq_list]
        exact List.isFactorOfInf_of_infix_infSlice hv'
      exact List.isOverlapFreeInf_thueMorse v hfac
    · intro hu
      have hu' : u ∈ (boolWords n).filter List.IsOverlapFreeWord :=
        Finset.mem_filter.mpr ⟨mem_boolWords_iff.mpr hu.1, hu.2⟩
      obtain ⟨i, hi12, heq⟩ := hlower u hu'
      have hi12' : i < 12 := Finset.mem_range.mp hi12
      refine ⟨i, ?_⟩
      rw [← heq, ← infPrefix_thueMorse_15, List.infPrefix_drop, List.infSlice_take,
        Nat.min_eq_left (by omega), infSlice_infiniteWord_eq_list]
  rw [InfiniteWord.oneSidedComplexity_def, hset, Set.ncard_coe_finset]

/-- Exact subword complexity of `thueMorse` at length $1$: $p_{\mathbf{t}}(1) = 2$. -/
public theorem oneSidedComplexity_thueMorse_one :
    InfiniteWord.oneSidedComplexity thueMorse 1 = 2 := by
  rw [oneSidedComplexity_thueMorse_eq_card_filter (by decide) (by decide)]
  decide

/-- Exact subword complexity of `thueMorse` at length $2$: $p_{\mathbf{t}}(2) = 4$. -/
public theorem oneSidedComplexity_thueMorse_two :
    InfiniteWord.oneSidedComplexity thueMorse 2 = 4 := by
  rw [oneSidedComplexity_thueMorse_eq_card_filter (by decide) (by decide)]
  decide

/-- Exact subword complexity of `thueMorse` at length $3$: $p_{\mathbf{t}}(3) = 6$. -/
public theorem oneSidedComplexity_thueMorse_three :
    InfiniteWord.oneSidedComplexity thueMorse 3 = 6 := by
  rw [oneSidedComplexity_thueMorse_eq_card_filter (by decide) (by decide)]
  decide

/-- Exact subword complexity of `thueMorse` at length $4$: $p_{\mathbf{t}}(4) = 10$. -/
public theorem oneSidedComplexity_thueMorse_four :
    InfiniteWord.oneSidedComplexity thueMorse 4 = 10 := by
  rw [oneSidedComplexity_thueMorse_eq_card_filter (by decide) (by decide)]
  decide

end BaseComplexities

/-! ### 4. Brlek's Closed Form and Avgustinovich's 10/3 Bound -/

section BrlekAndAvgustinovich

/-- Brlek's closed-form formula for the subword complexity $p_{\mathbf{t}}(n)$ of the Thue–Morse
sequence: $1, 2, 4$ for $n = 0, 1, 2$, and for $n \ge 3$ writing $n = 2^p + r' + 1$ with
$p = \lfloor \log_2(n - 2) \rfloor$ and $1 \le r' \le 2^p$, equal to $3 \cdot 2^p + 4 r'$ if
$2 r' \le 2^p$ and $4 \cdot 2^p + 2 r'$ otherwise. -/
@[expose] public def brlekComplexity (n : ℕ) : ℕ :=
  if n = 0 then 1
  else if n = 1 then 2
  else if n = 2 then 4
  else
    let p := Nat.log 2 (n - 2)
    let r' := n - 1 - 2 ^ p
    if 2 * r' ≤ 2 ^ p then 3 * 2 ^ p + 4 * r' else 4 * 2 ^ p + 2 * r'

/-- Definitional unfolding of `brlekComplexity`. -/
public theorem brlekComplexity_def (n : ℕ) :
    brlekComplexity n =
      if n = 0 then 1
      else if n = 1 then 2
      else if n = 2 then 4
      else
        let p := Nat.log 2 (n - 2)
        let r' := n - 1 - 2 ^ p
        if 2 * r' ≤ 2 ^ p then 3 * 2 ^ p + 4 * r' else 4 * 2 ^ p + 2 * r' :=
  rfl

/-- Evaluation of `brlekComplexity` at $0$. -/
@[simp, grind =]
public theorem brlekComplexity_zero : brlekComplexity 0 = 1 := rfl

/-- Evaluation of `brlekComplexity` at $1$. -/
@[simp, grind =]
public theorem brlekComplexity_one : brlekComplexity 1 = 2 := rfl

/-- Evaluation of `brlekComplexity` at $2$. -/
@[simp, grind =]
public theorem brlekComplexity_two : brlekComplexity 2 = 4 := rfl

/-- Parametric evaluation of `brlekComplexity n` whenever $n = 2^p + r' + 1$ with
$1 \le r' \le 2^p$. -/
public theorem brlekComplexity_of_pow_add_add_one {n p r' : ℕ} (hn : 3 ≤ n) (hr0 : 0 < r')
    (hr1 : r' ≤ 2 ^ p) (heq : n = 2 ^ p + r' + 1) :
    brlekComplexity n =
      if 2 * r' ≤ 2 ^ p then 3 * 2 ^ p + 4 * r' else 4 * 2 ^ p + 2 * r' := by
  have hlog : Nat.log 2 (n - 2) = p := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ']; omega
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  rw [brlekComplexity_def]
  simp only [hn0, hn1, hn2, ↓reduceIte, hlog]
  rw [show n - 1 - 2 ^ p = r' by omega]

private lemma brlekComplexity_decomp {n : ℕ} (hn : 3 ≤ n) :
    ∃ p r' : ℕ, 0 < r' ∧ r' ≤ 2 ^ p ∧ n = 2 ^ p + r' + 1 := by
  refine ⟨Nat.log 2 (n - 2), n - 1 - 2 ^ Nat.log 2 (n - 2), ?_, ?_, ?_⟩
  · have h1 := Nat.pow_log_le_self 2 (show n - 2 ≠ 0 by omega)
    omega
  · have h2 := Nat.lt_pow_succ_log_self one_lt_two (n - 2)
    rw [pow_succ'] at h2
    omega
  · have h1 := Nat.pow_log_le_self 2 (show n - 2 ≠ 0 by omega)
    omega

private lemma brlekComplexity_two_mul {m : ℕ} (hm : 3 ≤ m) :
    brlekComplexity (2 * m) = brlekComplexity m + brlekComplexity (m + 1) := by
  obtain ⟨p, r', hr0, hr1, hm_eq⟩ := brlekComplexity_decomp hm
  rw [brlekComplexity_of_pow_add_add_one (n := m) (p := p) (r' := r') hm hr0 hr1 hm_eq]
  rcases lt_or_eq_of_le hr1 with hr_lt | hr_eq
  · have hm1 : 3 ≤ m + 1 := by omega
    have h2m : 3 ≤ 2 * m := by omega
    have hr1' : r' + 1 ≤ 2 ^ p := by omega
    have hr2m : 2 * r' + 1 ≤ 2 ^ (p + 1) := by rw [pow_succ']; omega
    rw [brlekComplexity_of_pow_add_add_one (n := m + 1) (p := p) (r' := r' + 1)
        hm1 (by omega) hr1' (by omega),
      brlekComplexity_of_pow_add_add_one (n := 2 * m) (p := p + 1) (r' := 2 * r' + 1)
        h2m (by omega) hr2m (by rw [pow_succ']; omega)]
    have hp1 : 1 ≤ p := by
      by_contra hp0
      obtain rfl : p = 0 := by omega
      simp at hr_lt
      omega
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 ^ p = 2 * k :=
      ⟨2 ^ (p - 1), by rw [← pow_succ', Nat.sub_add_cancel hp1]⟩
    split_ifs with h1 h2 h3 <;> rw [pow_succ', hk] at * <;> omega
  · have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h2p1_ge : 2 ≤ 2 ^ (p + 1) := by rw [pow_succ']; omega
    have hm1 : 3 ≤ m + 1 := by omega
    have h2m : 3 ≤ 2 * m := by omega
    rw [brlekComplexity_of_pow_add_add_one (n := m + 1) (p := p + 1) (r' := 1)
        hm1 Nat.zero_lt_one (by omega) (by rw [pow_succ']; omega),
      brlekComplexity_of_pow_add_add_one (n := 2 * m) (p := p + 2) (r' := 1)
        h2m Nat.zero_lt_one (by rw [pow_succ']; omega)
        (by rw [pow_succ' 2 (p + 1), pow_succ' 2 p]; omega)]
    split_ifs <;> simp only [pow_succ'] at * <;> omega

private lemma brlekComplexity_two_mul_add_one {m : ℕ} (hm : 2 ≤ m) :
    brlekComplexity (2 * m + 1) = 2 * brlekComplexity (m + 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · have h3 : brlekComplexity 3 = 6 := by
      rw [brlekComplexity_of_pow_add_add_one (n := 3) (p := 0) (r' := 1)
        le_rfl one_pos le_rfl rfl]
      decide
    have h5 : brlekComplexity 5 = 12 := by
      rw [brlekComplexity_of_pow_add_add_one (n := 5) (p := 1) (r' := 2)
        (by omega) two_pos le_rfl rfl]
      decide
    rw [show 2 * 2 + 1 = 5 by rfl, show (2 + 1 : ℕ) = 3 by rfl, h5, h3]
  · obtain ⟨p, r', hr0, hr1, hm_eq⟩ := brlekComplexity_decomp (by omega : 3 ≤ m)
    rcases lt_or_eq_of_le hr1 with hr_lt | hr_eq
    · have hm1 : 3 ≤ m + 1 := by omega
      have h2m1 : 3 ≤ 2 * m + 1 := by omega
      have hr1' : r' + 1 ≤ 2 ^ p := by omega
      have hr2m1 : 2 * (r' + 1) ≤ 2 ^ (p + 1) := by rw [pow_succ']; omega
      rw [brlekComplexity_of_pow_add_add_one (n := m + 1) (p := p) (r' := r' + 1)
          hm1 (by omega) hr1' (by omega),
        brlekComplexity_of_pow_add_add_one (n := 2 * m + 1) (p := p + 1) (r' := 2 * (r' + 1))
          h2m1 (by omega) hr2m1 (by rw [pow_succ']; omega)]
      split_ifs with h1 h2 <;> rw [pow_succ'] at * <;> omega
    · have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      have hm1 : 3 ≤ m + 1 := by omega
      have h2m1 : 3 ≤ 2 * m + 1 := by omega
      rw [brlekComplexity_of_pow_add_add_one (n := m + 1) (p := p + 1) (r' := 1)
          hm1 Nat.zero_lt_one (by rw [pow_succ']; omega) (by rw [pow_succ']; omega),
        brlekComplexity_of_pow_add_add_one (n := 2 * m + 1) (p := p + 2) (r' := 2)
          h2m1 two_pos (by rw [pow_succ', pow_succ']; omega)
          (by rw [pow_succ' 2 (p + 1), pow_succ' 2 p]; omega)]
      split_ifs <;> simp only [pow_succ'] at * <;> omega

/-- **Brlek's complexity theorem**: for every $n \in \mathbb{N}$, the subword complexity of
`thueMorse` equals `brlekComplexity n`. -/
public theorem oneSidedComplexity_thueMorse_eq_brlek (n : ℕ) :
    InfiniteWord.oneSidedComplexity thueMorse n = brlekComplexity n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases lt_or_ge n 5 with hn5 | hn5
    · interval_cases n
      · simp [InfiniteWord.oneSidedComplexity_zero]
      · simp [oneSidedComplexity_thueMorse_one]
      · simp [oneSidedComplexity_thueMorse_two]
      · rw [oneSidedComplexity_thueMorse_three,
          brlekComplexity_of_pow_add_add_one (n := 3) (p := 0) (r' := 1) le_rfl one_pos le_rfl rfl]
        decide
      · rw [oneSidedComplexity_thueMorse_four,
          brlekComplexity_of_pow_add_add_one (n := 4) (p := 1) (r' := 1)
            (by omega) one_pos (by omega) rfl]
        decide
    · rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
      · set m := n / 2
        have hm3 : 3 ≤ m := by omega
        have hm_eq : n = 2 * m := by omega
        rw [hm_eq, oneSidedComplexity_thueMorse_two_mul hm3, brlekComplexity_two_mul hm3,
          ih m (by omega), ih (m + 1) (by omega)]
      · set m := n / 2
        have hm2 : 2 ≤ m := by omega
        have hm_eq : n = 2 * m + 1 := by omega
        rw [hm_eq, oneSidedComplexity_thueMorse_two_mul_add_one hm2,
          brlekComplexity_two_mul_add_one hm2, ih (m + 1) (by omega)]

/-- Parametric form of Brlek's complexity formula for `thueMorse`: if $n \ge 3$ and
$n = 2^p + r' + 1$ with $0 < r' \le 2^p$, then $p_{\mathbf{t}}(n)$ equals $3 \cdot 2^p + 4 r'$ if
$2 r' \le 2^p$ and $4 \cdot 2^p + 2 r'$ otherwise. -/
public theorem oneSidedComplexity_thueMorse_of_pow_add_add_one {n p r' : ℕ} (hn : 3 ≤ n)
    (hr0 : 0 < r') (hr1 : r' ≤ 2 ^ p) (heq : n = 2 ^ p + r' + 1) :
    InfiniteWord.oneSidedComplexity thueMorse n =
      if 2 * r' ≤ 2 ^ p then 3 * 2 ^ p + 4 * r' else 4 * 2 ^ p + 2 * r' := by
  rw [oneSidedComplexity_thueMorse_eq_brlek, brlekComplexity_of_pow_add_add_one hn hr0 hr1 heq]

/-- **Avgustinovich's linear bound** (integer form): for every $n \ge 1$,
$3 p_{\mathbf{t}}(n) \le 10 n$. -/
public theorem three_mul_oneSidedComplexity_thueMorse_le {n : ℕ} (hn : 1 ≤ n) :
    3 * InfiniteWord.oneSidedComplexity thueMorse n ≤ 10 * n := by
  rcases lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · rw [oneSidedComplexity_thueMorse_one]; decide
    · rw [oneSidedComplexity_thueMorse_two]; decide
  · obtain ⟨p, r', hr0, hr1, heq⟩ := brlekComplexity_decomp hn3
    rw [oneSidedComplexity_thueMorse_of_pow_add_add_one hn3 hr0 hr1 heq]
    split_ifs <;> omega

/-- **Avgustinovich's linear bound** (real-valued form): for every $n \ge 1$,
$p_{\mathbf{t}}(n) \le \frac{10}{3} n$. -/
public theorem oneSidedComplexity_thueMorse_le_div {n : ℕ} (hn : 1 ≤ n) :
    (InfiniteWord.oneSidedComplexity thueMorse n : ℝ) ≤ (10 / 3 : ℝ) * n := by
  have hnat : ((3 * InfiniteWord.oneSidedComplexity thueMorse n : ℕ) : ℝ) ≤ ((10 * n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (three_mul_oneSidedComplexity_thueMorse_le hn)
  push_cast at hnat
  linarith

/-- Non-vacuity of the hypothesis $1 \le n$ in Avgustinovich's bound: at $n = 0$,
$3 p_{\mathbf{t}}(0) = 3 > 0 = 10 \cdot 0$. -/
public theorem not_three_mul_oneSidedComplexity_thueMorse_zero_le :
    ¬ (3 * InfiniteWord.oneSidedComplexity thueMorse 0 ≤ 10 * 0) := by
  rw [InfiniteWord.oneSidedComplexity_zero]
  decide

end BrlekAndAvgustinovich

/-! ### 5. Odd-Stride Factor Reachability -/

section OddStrideReachability

private lemma sum_digits_two_sum_pow_mul {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (Nat.digits 2 (∑ u ∈ Finset.range k, 2 ^ (u * d))).sum = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', zero_mul, pow_zero]
    have hmul : ∑ u ∈ Finset.range k, 2 ^ ((u + 1) * d) =
        (∑ u ∈ Finset.range k, 2 ^ (u * d)) * 2 ^ d := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [add_mul, one_mul, pow_add]
    have hpow : 1 < 2 ^ d := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    rw [hmul, sum_digits_two_mul_pow_add hpow, ih]
    simp

/-- **Odd-stride factor reachability (Blanchet-Sadri et al., Lemma 12 at $i = 0$)**: for every
odd length $n$ and every starting index $j \in \mathbb{N}$, there exists $i \in \mathbb{N}$ such
that the length-$n$ factor starting at $n \cdot i$ equals the length-$n$ factor starting at $j$. -/
public theorem exists_infSlice_thueMorse_mul_eq {n : ℕ} (hn : Odd n) (j : ℕ) :
    ∃ i : ℕ, InfiniteWord.infSlice thueMorse (n * i) n =
      InfiniteWord.infSlice thueMorse j n := by
  rcases eq_or_ne n 1 with rfl | hn1
  · exact ⟨j, by simp⟩
  · have hn3 : 3 ≤ n := by
      obtain ⟨k, rfl⟩ := hn
      omega
    let E : ℕ := j + n
    have hE_gt : j + n < 2 ^ E := Nat.lt_two_pow_self
    have hcop : Nat.Coprime n (2 ^ E) := hn.coprime_two_right.pow_right E
    let u : (ZMod (2 ^ E))ˣ := ZMod.unitOfCoprime n hcop
    let k₀ : ℕ := ((u⁻¹ * (j : ZMod (2 ^ E)) : ZMod (2 ^ E))).val
    have hk₀_mod : (n * k₀) % 2 ^ E = j := by
      have hz : ((n * k₀ : ℕ) : ZMod (2 ^ E)) = ((j : ℕ) : ZMod (2 ^ E)) := by
        rw [Nat.cast_mul, ← ZMod.coe_unitOfCoprime n hcop, ZMod.natCast_zmod_val, ← mul_assoc,
          Units.mul_inv, one_mul]
      have hmod : n * k₀ ≡ j [MOD 2 ^ E] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : j < 2 ^ E)] using hmod
    let m : ℕ := (n * k₀) / 2 ^ E
    have hnk₀ : n * k₀ = m * 2 ^ E + j := by
      have hdiv := Nat.div_add_mod (n * k₀) (2 ^ E)
      rw [hk₀_mod, mul_comm (2 ^ E) m] at hdiv
      exact hdiv.symm
    cases hm : thueMorse m
    · refine ⟨k₀, List.ext_getElem (by simp) fun r hr _ ↦ ?_⟩
      rw [InfiniteWord.length_infSlice] at hr
      rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice,
        show n * k₀ + r = m * 2 ^ E + (j + r) by omega,
        PaperLib.ThueMorse.thueMorse_mul_two_pow_add (by omega : j + r < 2 ^ E), hm]
      simp
    · let B : ℕ := Nat.log 2 m + 1
      have hmB : m < 2 ^ B := Nat.lt_pow_succ_log_self one_lt_two m
      let d : ℕ := Nat.totient n
      have hd_pos : 1 ≤ d := Nat.totient_pos.mpr (by omega)
      let x : ℕ := ∑ u ∈ Finset.range n, 2 ^ (u * d)
      have hx_dvd : n ∣ x := by
        rw [← ZMod.natCast_eq_zero_iff]
        have h2d : ((2 ^ d : ℕ) : ZMod n) = 1 := by
          simpa [d] using (ZMod.natCast_eq_natCast_iff (2 ^ d) 1 n).mpr
            (Nat.ModEq.pow_totient hn.coprime_two_left)
        calc (x : ZMod n) = ∑ u ∈ Finset.range n, ((2 ^ d : ℕ) : ZMod n) ^ u := by
              simp only [x, Nat.cast_sum, Nat.cast_pow]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [mul_comm u d, pow_mul]
          _ = ∑ _u ∈ Finset.range n, (1 : ZMod n) := by simp [h2d]
          _ = (n : ZMod n) := by simp
          _ = 0 := ZMod.natCast_self n
      have htm_x : thueMorse x = true := by
        rw [thueMorse_def, sum_digits_two_sum_pow_mul hd_pos n]
        obtain ⟨t, rfl⟩ := hn
        simp [Nat.add_mod]
      let q : ℕ := 2 ^ B * (x / n)
      have hnq : n * q = 2 ^ B * x := by
        calc n * q = 2 ^ B * (n * (x / n)) := by ring
          _ = 2 ^ B * x := by rw [Nat.mul_div_cancel' hx_dvd]
      refine ⟨q * 2 ^ E + k₀, List.ext_getElem (by simp) fun r hr _ ↦ ?_⟩
      rw [InfiniteWord.length_infSlice] at hr
      have hidx : n * (q * 2 ^ E + k₀) + r = (x * 2 ^ B + m) * 2 ^ E + (j + r) := by
        calc n * (q * 2 ^ E + k₀) + r = (n * q) * 2 ^ E + (n * k₀ + r) := by ring
          _ = (2 ^ B * x) * 2 ^ E + (m * 2 ^ E + j + r) := by rw [hnq, hnk₀]
          _ = (x * 2 ^ B + m) * 2 ^ E + (j + r) := by ring
      rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice, hidx,
        PaperLib.ThueMorse.thueMorse_mul_two_pow_add (by omega : j + r < 2 ^ E),
        PaperLib.ThueMorse.thueMorse_mul_two_pow_add hmB, htm_x, hm]
      simp

/-- Language-membership form of odd-stride factor reachability: for every odd $n$ and every
$u \in L_n(\mathbf{t})$, there exists $i \in \mathbb{N}$ such that
`InfiniteWord.infSlice thueMorse (n * i) n = u`. -/
public theorem exists_infSlice_thueMorse_mul_eq_of_mem {n : ℕ} (hn : Odd n) {u : List Bool}
    (hu : u ∈ InfiniteWord.oneSidedLanguageOfLength thueMorse n) :
    ∃ i : ℕ, InfiniteWord.infSlice thueMorse (n * i) n = u := by
  obtain ⟨j, rfl⟩ := (InfiniteWord.mem_oneSidedLanguageOfLength_iff).mp hu
  exact exists_infSlice_thueMorse_mul_eq hn j

end OddStrideReachability

end InfiniteWord
