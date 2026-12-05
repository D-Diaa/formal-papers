module

public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.Period
public import PaperLib.Combinatorics.Words.Primitivity

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Elementary Binary Morphisms and Standard Sturmian Sequences

This module develops the elementary binary morphisms `σ_d : 0 ↦ 0^d 1, 1 ↦ 0` on `List Bool` and
`ℕ → Bool`, their length, letter-count, injectivity, and primitivity-preservation properties,
primitive repetition periods (`List.minimalPeriod_wordPow_append`), standard sequences
`s_k = s_{k-1}^{d_k} s_{k-2}`, general desubstitution
`s^{(d_1, d_2, ...)} = σ_{d_1}(s^{(d_2, d_3, ...)})`, and central-word palindromicity.

## Main declarations

- `List.elemSubst`, `List.count_true_elemSubst`, `List.count_false_elemSubst`,
  `List.length_elemSubst`, `List.elemSubst_injective`, `List.IsPrimitive.elemSubst`:
  elementary binary morphism `σ_d` (`false ↦ false^d ++ [true]`, `true ↦ [false]`).
- `List.minimalPeriod_wordPow_append`, `List.minimalPeriod_wordPow_append_le`: minimal period of
  `v^j p` for primitive `v` and prefix `p` (`j ≥ 2`, plus the `j = 1` upper bound and sharpness
  witness `List.minimalPeriod_wordPow_one_strict_lt_witness`).
- `List.standardSeq`, `List.standardWord`, `List.standardSeq_prefix_succ`,
  `List.isPrimitive_standardSeq`, `List.palindrome_dropLastTwo_standardSeq`:
  finite standard words, prefix monotonicity, primitivity, and central palindromicity.
- `InfiniteWord.elemSubst`, `InfiniteWord.standardWord`,
  `InfiniteWord.elemSubst_standardWord_shift`: infinite elementary morphisms, standard infinite
  words, and the general desubstitution identity.
-/

@[expose] public section

namespace List

section WordPowPeriod

lemma wordPow_singleton {α : Type*} (a : α) (k : ℕ) :
    ([a] : List α).wordPow k = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPow_succ, ih, replicate_succ]; rfl

private lemma hasBoundedPeriod_wordPow {α : Type*} (k : ℕ) (hk : 1 ≤ k) (v : List α)
    (hv : v ≠ []) : HasBoundedPeriod (v.wordPow k) v.length := by
  have hvpos : 0 < v.length := length_pos_of_ne_nil hv
  have hle : v.length ≤ (v.wordPow k).length := by
    rw [length_wordPow]
    exact Nat.le_mul_of_pos_left v.length hk
  rw [hasBoundedPeriod_iff_getElem]
  refine ⟨hvpos, hle, fun i hi ↦ ?_⟩
  rw [getElem_wordPow hi, getElem_wordPow (by omega)]
  congr 1
  exact (Nat.add_mod_right i v.length).symm

lemma hasBoundedPeriod_wordPow_append {α : Type*} (v p : List α) (hp : p <+: v) (j : ℕ)
    (hj : 1 ≤ j) (hv : v ≠ []) :
    HasBoundedPeriod (v.wordPow j ++ p) v.length := by
  rcases hp with ⟨q, hq⟩
  have hfull : v.wordPow (j + 1) = (v.wordPow j ++ p) ++ q := by
    rw [wordPow_succ', ← hq, append_assoc]
  have htake : (v.wordPow (j + 1)).take (v.wordPow j ++ p).length =
      v.wordPow j ++ p := by
    rw [hfull, take_left]
  have hper := hasBoundedPeriod_wordPow (j + 1) (by omega) v hv
  have hle : v.length ≤ (v.wordPow j ++ p).length := by
    rw [length_append, length_wordPow]
    exact le_trans (Nat.le_mul_of_pos_left v.length hj) (Nat.le_add_right _ _)
  rw [← htake]
  exact hper.take hle

private lemma rotate_eq_of_hasBoundedPeriod_of_dvd {α : Type*} {v : List α} {g : ℕ}
    (hper : HasBoundedPeriod v g) (hdvd : g ∣ v.length) : v.rotate g = v := by
  refine ext_getElem (length_rotate v g) fun i hi₁ hi₂ ↦ ?_
  rw [length_rotate] at hi₁
  rw [getElem_rotate]
  have hmod : (i + g) % v.length < v.length :=
    Nat.mod_lt _ (lt_of_lt_of_le hper.pos hper.le_length)
  refine (hper.getElem_eq_of_mod_eq hi₁ hmod ?_).symm
  rcases hdvd with ⟨k, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | _
  · have hle := hper.le_length
    rw [hk, mul_zero] at hle
    exact absurd hper.pos (by omega)
  · rw [hk, Nat.mod_mul_right_mod, Nat.add_mod_right]

/-- For a primitive finite word `v`, a prefix `p` of `v`, and `j ≥ 2`, the minimal period of
`v^j p` equals `v.length`. -/
theorem minimalPeriod_wordPow_append {α : Type*} {v p : List α} (hv : IsPrimitive v)
    (hp : p <+: v) {j : ℕ} (hj : 2 ≤ j) :
    (v.wordPow j ++ p).minimalPeriod = v.length := by
  have hper_v : HasBoundedPeriod (v.wordPow j ++ p) v.length :=
    hasBoundedPeriod_wordPow_append v p hp j (by omega) hv.1
  set q := (v.wordPow j ++ p).minimalPeriod
  have hper_q : HasBoundedPeriod (v.wordPow j ++ p) q :=
    hasBoundedPeriod_minimalPeriod ⟨v.length, hper_v⟩
  have hq_le : q ≤ v.length := minimalPeriod_le hper_v
  have h2_pref : v.wordPow 2 <+: v.wordPow j ++ p := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [Nat.add_comm m 2, wordPow_add v 2 m, append_assoc]
    exact prefix_append _ _
  rcases h2_pref with ⟨rest, hrest⟩
  have h2_per_v : HasBoundedPeriod (v.wordPow 2) v.length :=
    hasBoundedPeriod_wordPow 2 (by omega) v hv.1
  have h2_per_q : HasBoundedPeriod (v.wordPow 2) q := by
    have htake : (v.wordPow j ++ p).take (v.wordPow 2).length = v.wordPow 2 := by
      rw [← hrest, take_left]
    rw [← htake]
    exact hper_q.take (by rw [length_wordPow]; omega)
  set g := Nat.gcd q v.length
  have h2_per_g : HasBoundedPeriod (v.wordPow 2) g := by
    refine h2_per_q.gcd h2_per_v ?_
    simp only [length_wordPow]
    omega
  have hv_pref_2 : v.wordPow 2 = v ++ v := by simp [wordPow_succ]
  have hv_per_g : HasBoundedPeriod v g := by
    have htake : (v.wordPow 2).take v.length = v := by rw [hv_pref_2, take_left]
    rw [← htake]
    exact h2_per_g.take (Nat.gcd_le_right q hper_v.pos)
  have hrot : v.rotate g = v :=
    rotate_eq_of_hasBoundedPeriod_of_dvd hv_per_g (Nat.gcd_dvd_right q v.length)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v.length hper_q.pos
  have hg_le : g ≤ v.length := Nat.gcd_le_right q hper_v.pos
  have hg_eq : g = v.length := by
    by_contra hne
    exact hv.2 g hg_pos (lt_of_le_of_ne hg_le hne) hrot
  have hg_le_q : g ≤ q := Nat.gcd_le_left v.length hper_q.pos
  omega

/-- For a nonempty word `v`, a prefix `p` of `v`, and `j ≥ 1`, the minimal period of `v^j p`
is at most `v.length`. -/
theorem minimalPeriod_wordPow_append_le {α : Type*} {v p : List α} (hv : v ≠ [])
    (hp : p <+: v) {j : ℕ} (hj : 1 ≤ j) :
    (v.wordPow j ++ p).minimalPeriod ≤ v.length :=
  minimalPeriod_le (hasBoundedPeriod_wordPow_append v p hp j hj hv)

/-- Sharpness witness for `j = 1`: `v = [false, true, false]` is primitive of length `3`, yet
for `j = 1` and `p = []`, `(v.wordPow 1 ++ p).minimalPeriod = 2 < 3`. -/
theorem minimalPeriod_wordPow_one_strict_lt_witness :
    let v := [false, true, false]
    IsPrimitive v ∧ (v.wordPow 1 ++ []).minimalPeriod = 2 ∧
      (v.wordPow 1 ++ []).minimalPeriod < v.length := by
  intro v
  have hv_prim : IsPrimitive v := by
    refine ⟨by decide, fun d hd0 hdl hrot ↦ ?_⟩
    have hlen : v.length = 3 := rfl
    rw [hlen] at hdl
    interval_cases d <;> simp_all [v]
  have hper2 : HasBoundedPeriod v 2 := by
    rw [hasBoundedPeriod_iff_take_eq_drop]; decide
  have hle : v.minimalPeriod ≤ 2 := minimalPeriod_le hper2
  have hpos : 0 < v.minimalPeriod := (hasBoundedPeriod_minimalPeriod ⟨2, hper2⟩).pos
  have hne1 : v.minimalPeriod ≠ 1 := fun h1 ↦ by
    have hp1 : HasBoundedPeriod v 1 := h1 ▸ hasBoundedPeriod_minimalPeriod ⟨2, hper2⟩
    rw [hasBoundedPeriod_iff_take_eq_drop] at hp1
    revert hp1; decide
  have hmin : v.minimalPeriod = 2 := by omega
  have hmin' : (v.wordPow 1 ++ []).minimalPeriod = 2 := by simpa [v] using hmin
  exact ⟨hv_prim, hmin', by rw [hmin']; decide⟩

end WordPowPeriod

/-! ### Elementary Binary Morphisms -/

section ElemSubst

/-- Elementary binary morphism `σ_d : 0 ↦ 0^d 1, 1 ↦ 0` (`false ↦ false^d ++ [true]`,
`true ↦ [false]`). -/
def elemSubst (d : ℕ) (w : List Bool) : List Bool :=
  w.flatMap fun b ↦ if b then [false] else List.replicate d false ++ [true]

lemma elemSubst_def (d : ℕ) (w : List Bool) :
    elemSubst d w = w.flatMap fun b ↦ if b then [false] else List.replicate d false ++ [true] :=
  rfl

@[simp, grind =] lemma elemSubst_nil (d : ℕ) : elemSubst d [] = [] := rfl

@[simp, grind =] lemma elemSubst_cons (d : ℕ) (b : Bool) (w : List Bool) :
    elemSubst d (b :: w) =
      (if b then [false] else List.replicate d false ++ [true]) ++ elemSubst d w := rfl

@[simp, grind =] lemma elemSubst_append (d : ℕ) (u v : List Bool) :
    elemSubst d (u ++ v) = elemSubst d u ++ elemSubst d v := by
  simp [elemSubst_def, flatMap_append]

@[simp, grind =] lemma elemSubst_wordPow (d k : ℕ) (u : List Bool) :
    elemSubst d (u.wordPow k) = (elemSubst d u).wordPow k := by
  induction k with
  | zero => simp
  | succ k ih => rw [wordPow_succ, elemSubst_append, ih, wordPow_succ]

lemma elemSubst_one_eq_fibonacciSubst : elemSubst 1 = fibonacciSubst := by
  ext1 w; simp [elemSubst_def, fibonacciSubst_def]

/-- Number of `true` (`1`) letters in `elemSubst d w`: `|σ_d(w)|_1 = |w|_0`. -/
@[simp, grind =] theorem count_true_elemSubst (d : ℕ) (w : List Bool) :
    (elemSubst d w).count true = w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih, count_replicate]

/-- Number of `false` (`0`) letters in `elemSubst d w`: `|σ_d(w)|_0 = d * |w|_0 + |w|_1`. -/
@[simp, grind =] theorem count_false_elemSubst (d : ℕ) (w : List Bool) :
    (elemSubst d w).count false = d * w.count false + w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih] <;> ring

/-- Length of `elemSubst d w`: `|σ_d(w)| = d * |w|_0 + |w|`. -/
@[simp, grind =] theorem length_elemSubst (d : ℕ) (w : List Bool) :
    (elemSubst d w).length = d * w.count false + w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih] <;> ring

/-- Length of `elemSubst d w` in terms of letter counts: `|σ_d(w)| = (d + 1) * |w|_0 + |w|_1`. -/
theorem length_elemSubst_eq_mul_add (d : ℕ) (w : List Bool) :
    (elemSubst d w).length = (d + 1) * w.count false + w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih] <;> ring

lemma length_le_length_elemSubst (d : ℕ) (w : List Bool) :
    w.length ≤ (elemSubst d w).length := by
  rw [length_elemSubst]; omega

@[simp] lemma elemSubst_eq_nil_iff (d : ℕ) (w : List Bool) :
    elemSubst d w = [] ↔ w = [] := by
  cases w with
  | nil => simp
  | cons b w => cases b <;> simp

lemma elemSubst_prefix_of_prefix (d : ℕ) {u v : List Bool} (huv : u <+: v) :
    elemSubst d u <+: elemSubst d v := by
  rcases huv with ⟨q, rfl⟩
  rw [elemSubst_append]
  exact prefix_append _ _

private lemma elemSubst_true_getElem_lt (d : ℕ) (u : List Bool) {i : ℕ}
    (hi : i < (elemSubst d (true :: u)).length) (hid : i ≤ d) :
    (elemSubst d (true :: u))[i] = false := by
  induction u generalizing i with
  | nil =>
    simp only [elemSubst_cons, elemSubst_nil, ↓reduceIte, append_nil, length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | cons b u ih =>
    rcases i with _ | j
    · rfl
    · cases b
      · simp only [elemSubst_cons, Bool.false_eq_true, ↓reduceIte, cons_append, nil_append,
          getElem_cons_succ]
        have hj₁ : j < (List.replicate d false ++ [true]).length := by
          simp only [length_append, length_replicate, length_singleton]
          exact Nat.lt_succ_of_le (Nat.le_of_succ_le hid)
        have hj₂ : j < (List.replicate d false).length := by
          rw [length_replicate]
          exact Nat.lt_of_succ_le hid
        rw [getElem_append_left hj₁, getElem_append_left hj₂, getElem_replicate]
      · simp only [elemSubst_cons, ↓reduceIte, cons_append, getElem_cons_succ]
        exact ih (by simpa [elemSubst_cons] using hi) (by omega)

/-- Every elementary morphism `σ_d` (`d : ℕ`) is injective on finite binary words. -/
theorem elemSubst_injective (d : ℕ) : Function.Injective (elemSubst d) := by
  intro u v huv
  induction u generalizing v with
  | nil => simpa [eq_comm] using huv
  | cons a u ih =>
    cases v with
    | nil => cases a <;> simp at huv
    | cons b v =>
      cases a <;> cases b
      · simp only [elemSubst_cons, Bool.false_eq_true, ↓reduceIte] at huv
        exact congrArg (false :: ·) (ih (append_cancel_left huv))
      · exfalso
        have hlen : d < (elemSubst d (true :: v)).length := by
          rw [← huv]; simp [elemSubst_cons]
        have hlen0 : d < (elemSubst d (false :: u)).length := by
          simp [elemSubst_cons]
        have hget := congrArg (·[d]?) huv
        have hfalse : (elemSubst d (false :: u))[d] = true := by
          simp [elemSubst_cons, getElem_append_right]
        have htrue : (elemSubst d (true :: v))[d] = false :=
          elemSubst_true_getElem_lt d v hlen le_rfl
        rw [getElem?_eq_getElem hlen0, getElem?_eq_getElem hlen, hfalse, htrue] at hget
        contradiction
      · exfalso
        have hlen : d < (elemSubst d (true :: u)).length := by
          rw [huv]; simp [elemSubst_cons]
        have hlen0 : d < (elemSubst d (false :: v)).length := by
          simp [elemSubst_cons]
        have hget := congrArg (·[d]?) huv
        have htrue : (elemSubst d (true :: u))[d] = false :=
          elemSubst_true_getElem_lt d u hlen le_rfl
        have hfalse : (elemSubst d (false :: v))[d] = true := by
          simp [elemSubst_cons, getElem_append_right]
        rw [getElem?_eq_getElem hlen, getElem?_eq_getElem hlen0, htrue, hfalse] at hget
        contradiction
      · simp only [elemSubst_cons, ↓reduceIte, singleton_append, cons.injEq, true_and] at huv
        exact congrArg (true :: ·) (ih huv)

private lemma elemSubst_split_of_getLast_true (d : ℕ) :
    ∀ x P Q : List Bool, elemSubst d x = P ++ Q → (hP : P ≠ []) →
      P.getLast hP = true →
      ∃ x₁ x₂ : List Bool, x = x₁ ++ x₂ ∧ P = elemSubst d x₁ ∧ Q = elemSubst d x₂
  | [], _, _, h, hP, _ => False.elim (hP (append_eq_nil_iff.mp h.symm).1)
  | true :: x', P, Q, h, hP, hlast => by
    cases P with
    | nil => exact False.elim (hP rfl)
    | cons c P' =>
      simp only [elemSubst_cons, ↓reduceIte, cons_append, cons.injEq] at h
      rcases h with ⟨rfl, hPQ⟩
      have hP' : P' ≠ [] := by
        rintro rfl
        simp at hlast
      have hlast' : P'.getLast hP' = true := by simpa [getLast_cons hP'] using hlast
      obtain ⟨x₁, x₂, rfl, rfl, rfl⟩ := elemSubst_split_of_getLast_true d x' P' Q hPQ hP' hlast'
      exact ⟨true :: x₁, x₂, rfl, by simp, rfl⟩
  | false :: x', P, Q, h, hP, hlast => by
    set B := List.replicate d false ++ [true]
    have h' : B ++ elemSubst d x' = P ++ Q := by
      simpa [elemSubst_cons, B] using h
    rcases append_eq_append_iff.mp h' with ⟨m, rfl, hQ⟩ | ⟨m, hB, rfl⟩
    · rcases eq_or_ne m [] with rfl | hm
      · simp only [append_nil] at hQ ⊢
        exact ⟨[false], x', rfl, by simp [B], hQ.symm⟩
      · have hm_eq : m.dropLast ++ [m.getLast hm] = m := dropLast_append_getLast hm
        have hlast_eq : B ++ m = (B ++ m.dropLast) ++ [m.getLast hm] := by
          conv_lhs => rw [← hm_eq]
          simp only [B, append_assoc]
        have hgl := congrArg List.getLast? hlast_eq
        rw [getLast?_eq_some_getLast hP, getLast?_concat, Option.some.injEq] at hgl
        obtain ⟨x₁, x₂, rfl, rfl, rfl⟩ :=
          elemSubst_split_of_getLast_true d x' m Q hQ hm (hgl.symm.trans hlast)
        exact ⟨false :: x₁, x₂, rfl, by simp [B], rfl⟩
    · rcases eq_or_ne m [] with rfl | hm
      · rw [append_nil] at hB
        exact ⟨[false], x', rfl, by simp [← hB, B], rfl⟩
      · exfalso
        have hm_eq : m.dropLast ++ [m.getLast hm] = m := dropLast_append_getLast hm
        have hB' : (P ++ m.dropLast) ++ [m.getLast hm] = List.replicate d false ++ [true] := by
          rw [append_assoc, hm_eq, ← hB]
        have hrep : P ++ m.dropLast = List.replicate d false := by
          simpa using congrArg List.dropLast hB'
        have hmem : P.getLast hP ∈ List.replicate d false :=
          hrep ▸ mem_append_left m.dropLast (getLast_mem hP)
        rw [mem_replicate, hlast] at hmem
        exact Bool.noConfusion hmem.2

private lemma rotate_append_left {α : Type*} (l₁ l₂ : List α) :
    (l₁ ++ l₂).rotate l₁.length = l₂ ++ l₁ := by
  rw [rotate_eq_drop_append_take (by simp)]
  simp

private lemma elemSubst_rotate_one (d : ℕ) (b : Bool) (u : List Bool) :
    elemSubst d (u ++ [b]) =
      (elemSubst d (b :: u)).rotate
        (if b then [false] else List.replicate d false ++ [true]).length := by
  rw [elemSubst_append, elemSubst_cons, elemSubst_nil, append_nil, elemSubst_cons]
  exact (rotate_append_left _ _).symm

private lemma exists_elemSubst_rotate (d : ℕ) (u : List Bool) (k : ℕ) :
    ∃ s : ℕ, elemSubst d (u.rotate k) = (elemSubst d u).rotate s := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    cases hrot : u.rotate k with
    | nil =>
      have : u = [] := rotate_eq_nil_iff.mp hrot
      subst this; exact ⟨0, by simp⟩
    | cons b u' =>
      refine ⟨s + (if b then [false] else List.replicate d false ++ [true]).length, ?_⟩
      rw [← rotate_rotate, hrot, rotate_cons_succ, rotate_zero, elemSubst_rotate_one,
        ← hrot, hs, rotate_rotate]

private lemma exists_rotate_concat_false {w : List Bool} (hfalse : false ∈ w) :
    ∃ k : ℕ, ∃ u₀ : List Bool, w.rotate k = u₀ ++ [false] := by
  obtain ⟨i, hi, hget⟩ := mem_iff_getElem.mp hfalse
  refine ⟨i + 1, w.drop (i + 1) ++ w.take i, ?_⟩
  have h1 : w = (w.take i ++ [false]) ++ w.drop (i + 1) := by
    have := take_append_drop i w
    have hdrop : w.drop i = w[i] :: w.drop (i + 1) := drop_eq_getElem_cons hi
    rw [hdrop, hget] at this
    simpa [append_assoc] using this.symm
  have hlen : (w.take i ++ [false]).length = i + 1 := by
    simp [Nat.min_eq_left hi.le]
  conv_lhs => rw [h1, ← hlen, rotate_append_left]
  rw [hlen]
  simp only [append_assoc]

private lemma isPrimitive_elemSubst {d : ℕ} {u : List Bool} (hu : IsPrimitive u) :
    IsPrimitive (elemSubst d u) := by
  by_cases hfalse : false ∈ u
  · obtain ⟨k, u₀, hrot_u⟩ := exists_rotate_concat_false hfalse
    obtain ⟨s, hs⟩ := exists_elemSubst_rotate d u k
    have hu' : IsPrimitive (u₀ ++ [false]) := hrot_u ▸ hu.rotate k
    have hprim_rot : IsPrimitive ((elemSubst d u).rotate s) := by
      rw [← hs, hrot_u]
      refine ⟨by simp, fun r hr0 hrl hrot ↦ ?_⟩
      let W := elemSubst d (u₀ ++ [false])
      have hW_last : ∃ P₀, W = P₀ ++ [true] :=
        ⟨elemSubst d u₀ ++ List.replicate d false, by simp [W, append_assoc]⟩
      rcases hW_last with ⟨P₀, hP₀⟩
      set P := W.take r
      set Q := W.drop r
      have hP_ne : P ≠ [] := by simp [P, W, hr0.ne']
      have hQ_ne : Q ≠ [] := by
        intro hQ
        have hlen := congrArg List.length hQ
        simp only [Q, W, length_drop, length_nil] at hlen
        omega
      have hPQ : W = P ++ Q := (take_append_drop r W).symm
      have hQP : W = Q ++ P := by
        dsimp [W, P, Q] at *
        rw [← rotate_eq_drop_append_take hrl.le]
        exact hrot.symm
      have hP_last : P.getLast hP_ne = true := by
        have h1 : P₀ ++ [true] = (Q ++ P.dropLast) ++ [P.getLast hP_ne] := by
          have hP_eq : P.dropLast ++ [P.getLast hP_ne] = P := dropLast_append_getLast hP_ne
          rw [← hP₀, hQP]
          conv_rhs => rw [append_assoc, hP_eq]
        have hgl := congrArg List.getLast? h1
        simpa using hgl.symm
      obtain ⟨x₁, x₂, hx, hPx₁, hQx₂⟩ :=
        elemSubst_split_of_getLast_true d (u₀ ++ [false]) P Q hPQ hP_ne hP_last
      have hx₁_ne : x₁ ≠ [] := by rintro rfl; simp only [elemSubst_nil] at hPx₁; exact hP_ne hPx₁
      have hx₂_ne : x₂ ≠ [] := by rintro rfl; simp only [elemSubst_nil] at hQx₂; exact hQ_ne hQx₂
      have hinj : elemSubst d (x₁ ++ x₂) = elemSubst d (x₂ ++ x₁) := by
        rw [elemSubst_append, elemSubst_append, ← hPx₁, ← hQx₂, ← hPQ, hQP]
      have hcomm : x₁ ++ x₂ = x₂ ++ x₁ := elemSubst_injective d hinj
      have hx₁_lt : x₁.length < (u₀ ++ [false]).length := by
        rw [hx, length_append]; exact Nat.lt_add_of_pos_right (length_pos_of_ne_nil hx₂_ne)
      exact hu'.2 x₁.length (length_pos_of_ne_nil hx₁_ne) hx₁_lt
        (by rw [hx, rotate_append_left, hcomm])
    have hpos : 0 < (elemSubst d u).length := by
      have := length_pos_of_ne_nil hu.1
      have := length_le_length_elemSubst d u
      omega
    have hmod : s % (elemSubst d u).length < (elemSubst d u).length := Nat.mod_lt s hpos
    by_cases h0 : s % (elemSubst d u).length = 0
    · rw [← rotate_mod, h0, rotate_zero] at hprim_rot
      exact hprim_rot
    · have hsub_lt : (elemSubst d u).length - s % (elemSubst d u).length <
          (elemSubst d u).length := by omega
      have hrot_id : ((elemSubst d u).rotate s).rotate
          ((elemSubst d u).length - s % (elemSubst d u).length) = elemSubst d u := by
        rw [rotate_rotate, ← rotate_mod, Nat.add_mod, Nat.mod_eq_of_lt hsub_lt,
          Nat.add_sub_cancel' hmod.le, Nat.mod_self, rotate_zero]
      exact hrot_id ▸ hprim_rot.rotate _
  · have hu_all_true : ∀ b ∈ u, b = true := fun b hb ↦ by
      cases b
      · exact False.elim (hfalse hb)
      · rfl
    have hulen : u.length = 1 := by
      by_contra hne
      have hu2 : 1 < u.length := by
        have := length_pos_of_ne_nil hu.1
        omega
      refine hu.2 1 zero_lt_one hu2 (ext_getElem (length_rotate u 1) fun i hi₁ hi₂ ↦ ?_)
      have h1 : (u.rotate 1)[i] = true := hu_all_true _ (mem_rotate.mp (getElem_mem hi₁))
      have h2 : u[i] = true := hu_all_true _ (getElem_mem hi₂)
      exact h1.trans h2.symm
    obtain ⟨b, rfl⟩ := length_eq_one_iff.mp hulen
    have hb : b = true := hu_all_true b (by simp)
    subst hb
    refine ⟨by simp, fun r hr0 hrl _ ↦ ?_⟩
    simp at hrl; omega

/-- Every elementary morphism `σ_d` (`d : ℕ`) preserves word primitivity. -/
theorem IsPrimitive.elemSubst {d : ℕ} {u : List Bool} (hu : IsPrimitive u) :
    IsPrimitive (elemSubst d u) :=
  isPrimitive_elemSubst hu

end ElemSubst

/-! ### Standard Sequences and Central Palindromes -/

section StandardSeq

/-- Standard finite word sequence indexed on `ℕ`:
`standardSeq d 0 = [true]` (`s_{-1} = 1`), `standardSeq d 1 = [false]` (`s_0 = 0`), and
`standardSeq d (k + 2) = (standardSeq d (k + 1)).wordPow (d (k + 1)) ++ standardSeq d k`
(`s_{k+1} = s_k^{d_{k+1}} s_{k-1}`). -/
def standardSeq (d : ℕ → ℕ) : ℕ → List Bool
  | 0 => [true]
  | 1 => [false]
  | k + 2 => (standardSeq d (k + 1)).wordPow (d (k + 1)) ++ standardSeq d k

@[simp, grind =] lemma standardSeq_zero (d : ℕ → ℕ) : standardSeq d 0 = [true] := rfl

@[simp, grind =] lemma standardSeq_one (d : ℕ → ℕ) : standardSeq d 1 = [false] := rfl

@[simp, grind =] lemma standardSeq_add_two (d : ℕ → ℕ) (k : ℕ) :
    standardSeq d (k + 2) =
      (standardSeq d (k + 1)).wordPow (d (k + 1)) ++ standardSeq d k := rfl

lemma standardSeq_two (d : ℕ → ℕ) :
    standardSeq d 2 = List.replicate (d 1) false ++ [true] := by
  simp [wordPow_singleton]

/-- Standard word sequence indexed on `ℤ` matching `s_{-1} = 1`, `s_0 = 0`,
`s_k = s_{k-1}^{d_k} s_{k-2}` (`k ≥ 1`). -/
def standardWord (d : ℕ → ℕ) (k : ℤ) : List Bool :=
  if k < -1 then [] else standardSeq d (k + 1).toNat

@[simp, grind =] lemma standardWord_neg_one (d : ℕ → ℕ) : standardWord d (-1) = [true] := rfl

@[simp, grind =] lemma standardWord_zero (d : ℕ → ℕ) : standardWord d 0 = [false] := rfl

lemma standardWord_natCast_succ (d : ℕ → ℕ) (n : ℕ) :
    standardWord d ((n : ℤ) - 1) = standardSeq d n := by
  have h1 : ¬ ((n : ℤ) - 1 < -1) := by omega
  simp [standardWord, h1]

lemma standardWord_succ (d : ℕ → ℕ) {k : ℤ} (hk : 0 ≤ k) :
    standardWord d (k + 1) =
      (standardWord d k).wordPow (d (k + 1).toNat) ++ standardWord d (k - 1) := by
  lift k to ℕ using hk
  rw [show ((k : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) - 1 by omega,
    show (((k + 2 : ℕ) : ℤ) - 1).toNat = k + 1 by omega,
    show (((k : ℕ) : ℤ) - 1) = ((k : ℕ) : ℤ) - 1 from rfl]
  simp only [standardWord_natCast_succ, show ((k : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) - 1 by omega,
    show ((k + 1 : ℕ) : ℤ) - 1 - 1 = ((k : ℕ) : ℤ) - 1 by omega, standardWord_natCast_succ]
  exact standardSeq_add_two d k

lemma standardSeq_ne_nil (d : ℕ → ℕ) (n : ℕ) : standardSeq d n ≠ [] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [standardSeq_add_two, ne_eq, append_eq_nil_iff, not_and]
      intro _; exact ih k (by omega)

lemma le_length_standardSeq (d : ℕ → ℕ) (hd : ∀ k, 1 ≤ k → 1 ≤ d k) (n : ℕ) :
    n ≤ (standardSeq d n).length := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [standardSeq_add_two, length_append, length_wordPow]
      have hd1 : 1 ≤ d (k + 1) := hd (k + 1) (by omega)
      have ih1 : k + 1 ≤ (standardSeq d (k + 1)).length := ih (k + 1) (by omega)
      have ih0 : 1 ≤ (standardSeq d k).length :=
        length_pos_of_ne_nil (standardSeq_ne_nil d k)
      have hmul : 1 * (k + 1) ≤ d (k + 1) * (standardSeq d (k + 1)).length :=
        Nat.mul_le_mul hd1 ih1
      omega

/-- Prefix monotonicity `s_{n-1} <+: s_n` for all `n ≥ 1`
(`standardSeq d n <+: standardSeq d (n + 1)` for all `n ≥ 1`). -/
theorem standardSeq_prefix_succ (d : ℕ → ℕ) (hd : ∀ k, 1 ≤ k → 1 ≤ d k) {n : ℕ} (hn : 1 ≤ n) :
    standardSeq d n <+: standardSeq d (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [standardSeq_add_two]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (hd (k + 1) (by omega))
  rw [hm, Nat.add_comm m 1, wordPow_add, wordPow_one, append_assoc]
  exact prefix_append _ _

theorem standardSeq_prefix_of_le (d : ℕ → ℕ) (hd : ∀ k, 1 ≤ k → 1 ≤ d k) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    standardSeq d m <+: standardSeq d n := by
  induction n, hmn using Nat.le_induction with
  | base => exact prefix_refl _
  | succ n hle ih => exact ih.trans (standardSeq_prefix_succ d hd (hm.trans hle))

/-- Elementary substitution relation on finite standard words:
`elemSubst (d 1) (standardSeq (fun k ↦ d (k + 1)) n) = standardSeq d (n + 1)` for all `n : ℕ`. -/
theorem elemSubst_standardSeq_shift (d : ℕ → ℕ) (n : ℕ) :
    elemSubst (d 1) (standardSeq (fun k ↦ d (k + 1)) n) = standardSeq d (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rfl
    · simp [wordPow_singleton]
    · rw [standardSeq_add_two, elemSubst_append, elemSubst_wordPow,
        ih (k + 1) (by omega), ih k (by omega)]
      rfl

/-- Primitivity of finite standard words `standardSeq d n` (`n ≥ 1`, i.e., `s_k` for `k ≥ 0`). -/
theorem isPrimitive_standardSeq (d : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    IsPrimitive (standardSeq d n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k generalizing d with
  | zero =>
    change IsPrimitive [false]
    refine ⟨by simp, fun r hr0 hrl _ ↦ ?_⟩
    simp at hrl; omega
  | succ k ih =>
    rw [← elemSubst_standardSeq_shift d (k + 1)]
    exact (ih (fun j ↦ d (j + 1))).elemSubst

private lemma standardSeq_last_two (d : ℕ → ℕ) (hd : ∀ k, 1 ≤ k → 1 ≤ d k) :
    ∀ k ≥ 1, ∃ p : List Bool,
      standardSeq d (k + 1) = p ++ (if k % 2 = 1 then [false, true] else [true, false])
  | 1, _ => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (hd 1 le_rfl)
    refine ⟨List.replicate m false, ?_⟩
    rw [standardSeq_two, hm, replicate_add, replicate_one, append_assoc]
    rfl
  | 2, _ => by
    obtain ⟨m₂, hm₂⟩ := Nat.exists_eq_add_of_le' (hd 2 (by omega))
    obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_add_of_le' (hd 1 le_rfl)
    have hs₂ : standardSeq d 2 = List.replicate m₁ false ++ [false, true] := by
      rw [standardSeq_two, hm₁, replicate_add, replicate_one, append_assoc]; rfl
    refine ⟨(standardSeq d 2).wordPow m₂ ++ List.replicate m₁ false ++ [false], ?_⟩
    rw [show 2 + 1 = 1 + 2 from rfl, standardSeq_add_two, hm₂, wordPow_add, wordPow_one,
      hs₂, standardSeq_one]
    simp [append_assoc]
  | k + 3, _ => by
    obtain ⟨p, hp⟩ := standardSeq_last_two d hd (k + 1) (by omega)
    rw [show k + 3 + 1 = (k + 2) + 2 from rfl, standardSeq_add_two, hp]
    refine ⟨(standardSeq d (k + 3)).wordPow (d (k + 3)) ++ p, ?_⟩
    have hmod : (k + 3) % 2 = (k + 1) % 2 := by omega
    simp [hmod, append_assoc]

private lemma standardSeq_comm_swap_last_two (d : ℕ → ℕ) :
    ∀ k ≥ 1, ∃ R : List Bool, ∃ x y : Bool,
      standardSeq d k ++ standardSeq d (k - 1) = R ++ [x, y] ∧
      standardSeq d (k - 1) ++ standardSeq d k = R ++ [y, x]
  | 1, _ => ⟨[], false, true, rfl, rfl⟩
  | k + 2, _ => by
    obtain ⟨R, x, y, h1, h2⟩ := standardSeq_comm_swap_last_two d (k + 1) (by omega)
    have hk : k + 2 - 1 = k + 1 := by omega
    rw [hk, standardSeq_add_two]
    cases hd0 : d (k + 1) with
    | zero =>
      simp only [wordPow_zero, nil_append]
      exact ⟨R, y, x, by simpa using h2, by simpa using h1⟩
    | succ m =>
      have h1' : standardSeq d (k + 1) ++ standardSeq d k = R ++ [x, y] := by simpa using h1
      have h2' : standardSeq d k ++ standardSeq d (k + 1) = R ++ [y, x] := by simpa using h2
      set S := standardSeq d (k + 1)
      set T := standardSeq d k
      have hA : (S.wordPow (m + 1) ++ T) ++ S =
          S.wordPow m ++ (S ++ (T ++ S)) := by
        rw [wordPow_add S m 1, wordPow_one]
        simp only [append_assoc]
      have hB : S ++ (S.wordPow (m + 1) ++ T) =
          S.wordPow m ++ (S ++ (S ++ T)) := by
        rw [wordPow_add S m 1, wordPow_one, ← append_assoc S (S.wordPow m ++ S) T,
          ← append_assoc S (S.wordPow m) S, ← wordPow_succ S m, wordPow_add S m 1, wordPow_one]
        simp only [append_assoc]
      refine ⟨S.wordPow m ++ S ++ R, y, x, ?_, ?_⟩
      · rw [hA, h2']; simp only [append_assoc]
      · rw [hB, h1']; simp only [append_assoc]

/-- Deleting the last two letters of a list `w` (`w.take (w.length - 2)`). -/
def dropLastTwo {α : Type*} (w : List α) : List α :=
  w.take (w.length - 2)

@[simp, grind =] lemma length_dropLastTwo {α : Type*} (w : List α) :
    (dropLastTwo w).length = w.length - 2 := by
  simp [dropLastTwo]

private lemma reverse_wordPow {α : Type*} (q : ℕ) (w : List α) :
    (w.wordPow q).reverse = w.reverse.wordPow q := by
  induction q with
  | zero => simp
  | succ q ih => rw [wordPow_succ, reverse_append, ih, wordPow_succ']

private lemma append_wordPow_swap {α : Type*} (A B R : List α) (h : R ++ B = A ++ R) :
    ∀ q : ℕ, R ++ B.wordPow q = A.wordPow q ++ R
  | 0 => by simp
  | q + 1 => by
    rw [wordPow_succ, ← append_assoc, h, append_assoc, append_wordPow_swap A B R h q,
      ← append_assoc, ← wordPow_succ]

@[simp] private lemma dropLastTwo_append_two {α : Type*} (w : List α) (x y : α) :
    dropLastTwo (w ++ [x, y]) = w := by
  simp [dropLastTwo]

private lemma eq_of_append_pair_eq {α : Type*} {A B : List α} {x y u v : α}
    (h : A ++ [x, y] = B ++ [u, v]) : A = B ∧ x = u ∧ y = v := by
  have h1 : (A ++ [x]) ++ [y] = (B ++ [u]) ++ [v] := by simpa [append_assoc] using h
  have hAx := congrArg List.dropLast h1
  have hy := congrArg List.getLast? h1
  simp only [dropLast_concat, getLast?_concat, Option.some.injEq] at hAx hy
  have hA := congrArg List.dropLast hAx
  have hx := congrArg List.getLast? hAx
  simp only [dropLast_concat, getLast?_concat, Option.some.injEq] at hA hx
  exact ⟨hA, hx, hy⟩

/-- Central-word palindromicity: for every directive sequence `d` and
every `k ≥ 1` (`standardSeq d (k + 1)` = `s_k` has length `≥ 2`), deleting the last two letters of
`standardSeq d (k + 1)` yields a palindrome. -/
theorem palindrome_dropLastTwo_standardSeq (d : ℕ → ℕ) (hd : ∀ k, 1 ≤ k → 1 ≤ d k) :
    ∀ k ≥ 1, (dropLastTwo (standardSeq d (k + 1))).Palindrome
  | 1, _ => by
    have hlen : (standardSeq d 2).length = d 1 + 1 := by simp
    have hle_take : d 1 - 1 ≤ (List.replicate (d 1) false).length := by
      rw [length_replicate]
      exact Nat.sub_le (d 1) 1
    rw [dropLastTwo, hlen, standardSeq_two, show d 1 + 1 - 2 = d 1 - 1 by omega,
      take_append_of_le_length hle_take, take_replicate, Palindrome.iff_reverse_eq]
    exact reverse_replicate
  | 2, _ => by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (hd 1 le_rfl)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' (hd 2 (by omega))
    set R := List.replicate (r + 1) false
    have hs₂ : standardSeq d 2 = R ++ [true] := by rw [standardSeq_two, hr]
    have hs₃ : standardSeq d 3 = ((R ++ [true]).wordPow q ++ R) ++ [true, false] := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, standardSeq_add_two, hq, wordPow_add, wordPow_one,
        hs₂, standardSeq_one]
      dsimp [R]
      simp only [append_assoc]
      rfl
    rw [hs₃, dropLastTwo_append_two, Palindrome.iff_reverse_eq, reverse_append, reverse_wordPow,
      reverse_append, reverse_replicate, reverse_singleton, singleton_append]
    exact append_wordPow_swap (R ++ [true]) ([true] ++ R) R (by simp [append_assoc]) q
  | k + 3, _ => by
    have ih₁ := palindrome_dropLastTwo_standardSeq d hd (k + 2) (by omega)
    have ih₂ := palindrome_dropLastTwo_standardSeq d hd (k + 1) (by omega)
    obtain ⟨p₁, hp₁⟩ := standardSeq_last_two d hd (k + 2) (by omega)
    obtain ⟨p₂, hp₂⟩ := standardSeq_last_two d hd (k + 1) (by omega)
    have hU : dropLastTwo (standardSeq d (k + 3)) = p₁ := by
      rw [hp₁]; split_ifs <;> exact dropLastTwo_append_two p₁ _ _
    have hV : dropLastTwo (standardSeq d (k + 2)) = p₂ := by
      rw [hp₂]; split_ifs <;> exact dropLastTwo_append_two p₂ _ _
    have hU_rev : p₁.reverse = p₁ := hU ▸ Palindrome.iff_reverse_eq.mp ih₁
    have hV_rev : p₂.reverse = p₂ := hV ▸ Palindrome.iff_reverse_eq.mp ih₂
    obtain ⟨R, x, y, hxy, hyx⟩ := standardSeq_comm_swap_last_two d (k + 3) (by omega)
    have hk3 : k + 3 - 1 = k + 2 := rfl
    rw [hk3] at hxy hyx
    have hdata : ∃ a b : Bool, standardSeq d (k + 3) = p₁ ++ [a, b] ∧
        R = p₁ ++ [a, b] ++ p₂ ∧ R = p₂ ++ [b, a] ++ p₁ ∧
        standardSeq d (k + 3) ++ standardSeq d (k + 2) = R ++ [b, a] := by
      by_cases hpar : (k + 2) % 2 = 1
      · have hite1 : (if (k + 2) % 2 = 1 then [false, true] else [true, false]) =
            [false, true] := by split_ifs; rfl
        have hite2 : (if (k + 1) % 2 = 1 then [false, true] else [true, false]) =
            [true, false] := by
          split_ifs
          · exfalso; omega
          · rfl
        rw [hite1] at hp₁
        rw [hite2] at hp₂
        have hxy' : (p₁ ++ [false, true] ++ p₂) ++ [true, false] = R ++ [x, y] := by
          rw [hp₁, hp₂] at hxy
          simpa only [append_assoc] using hxy
        have hyx' : (p₂ ++ [true, false] ++ p₁) ++ [false, true] = R ++ [y, x] := by
          rw [hp₁, hp₂] at hyx
          simpa only [append_assoc] using hyx
        rcases eq_of_append_pair_eq hxy' with ⟨hR1, rfl, rfl⟩
        rcases eq_of_append_pair_eq hyx' with ⟨hR2, _⟩
        exact ⟨false, true, hp₁, hR1.symm, hR2.symm, hxy⟩
      · have hite1 : (if (k + 2) % 2 = 1 then [false, true] else [true, false]) =
            [true, false] := by split_ifs; rfl
        have hite2 : (if (k + 1) % 2 = 1 then [false, true] else [true, false]) =
            [false, true] := by
          split_ifs
          · rfl
          · exfalso; omega
        rw [hite1] at hp₁
        rw [hite2] at hp₂
        have hxy' : (p₁ ++ [true, false] ++ p₂) ++ [false, true] = R ++ [x, y] := by
          rw [hp₁, hp₂] at hxy
          simpa only [append_assoc] using hxy
        have hyx' : (p₂ ++ [false, true] ++ p₁) ++ [true, false] = R ++ [y, x] := by
          rw [hp₁, hp₂] at hyx
          simpa only [append_assoc] using hyx
        rcases eq_of_append_pair_eq hxy' with ⟨hR1, rfl, rfl⟩
        rcases eq_of_append_pair_eq hyx' with ⟨hR2, _⟩
        exact ⟨true, false, hp₁, hR1.symm, hR2.symm, hxy⟩
    rcases hdata with ⟨a, b, hs₂_eq, hR1, hR2, hxy_eq⟩
    have hR_rev : R.reverse = R := by
      conv_lhs => rw [hR1]
      simp [hU_rev, hV_rev, hR2, append_assoc]
    have hswap : R ++ ([b, a] ++ p₁) = (p₁ ++ [a, b]) ++ R := by
      conv_lhs => rw [hR1]
      conv_rhs => rw [hR2]
      simp [append_assoc]
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' (hd (k + 3) (by omega))
    have hs₃ : standardSeq d (k + 4) =
        ((p₁ ++ [a, b]).wordPow q ++ R) ++ [b, a] := by
      rw [show k + 4 = (k + 2) + 2 from rfl, standardSeq_add_two, hq, wordPow_add,
        wordPow_one, append_assoc, hxy_eq, hs₂_eq]
      simp only [append_assoc]
    rw [hs₃, dropLastTwo_append_two, Palindrome.iff_reverse_eq, reverse_append, reverse_wordPow,
      reverse_append, hR_rev, hU_rev]
    simpa [append_assoc] using append_wordPow_swap (p₁ ++ [a, b]) ([b, a] ++ p₁) R hswap q

end StandardSeq

end List

/-! ### Infinite Elementary Morphisms and Standard Words -/

namespace InfiniteWord

open List

/-- Extension of the elementary binary morphism `σ_d : 0 ↦ 0^d 1, 1 ↦ 0` to one-sided
infinite binary words `ℕ → Bool`. -/
def elemSubst (d : ℕ) (w : ℕ → Bool) (n : ℕ) : Bool :=
  have hlen : n < (List.elemSubst d (List.ofFn fun i : Fin (n + 1) ↦ w i)).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
      (by simpa using length_le_length_elemSubst d (List.ofFn fun i : Fin (n + 1) ↦ w i))
  (List.elemSubst d (List.ofFn fun i : Fin (n + 1) ↦ w i))[n]'hlen

/-- Prefix compatibility: for every `M : ℕ`, `List.elemSubst d (infPrefix w M)` is a prefix of
`InfiniteWord.elemSubst d w`. -/
theorem infPrefix_elemSubst (d : ℕ) (w : ℕ → Bool) (M : ℕ) :
    infPrefix (elemSubst d w) (List.elemSubst d (infPrefix w M)).length =
      List.elemSubst d (infPrefix w M) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [length_infPrefix] at hi₁
  rw [getElem_infPrefix, elemSubst]
  set N := max M (i + 1)
  have hM : infPrefix w M <+: infPrefix w N := infPrefix_prefix_of_le (le_max_left M (i + 1))
  have hiN : infPrefix w (i + 1) <+: infPrefix w N :=
    infPrefix_prefix_of_le (le_max_right M (i + 1))
  have hsub1 := elemSubst_prefix_of_prefix d hM
  have hsub2 := elemSubst_prefix_of_prefix d hiN
  have hi_len1 : i < (List.elemSubst d (infPrefix w M)).length := hi₂
  have hi_lt : i < (infPrefix w (i + 1)).length := by simp
  have hi_len2 : i < (List.elemSubst d (infPrefix w (i + 1))).length :=
    hi_lt.trans_le (length_le_length_elemSubst d _)
  have hget1 := List.IsPrefix.getElem hsub1 hi_len1
  have hget2 := List.IsPrefix.getElem hsub2 hi_len2
  have hof : List.ofFn (fun i_1 : Fin (i + 1) ↦ w i_1) = infPrefix w (i + 1) :=
    (infPrefix_eq_ofFn w (i + 1)).symm
  simp only [hof]
  exact hget2.trans hget1.symm

private lemma getElem_drop_infPrefix_eq {w : ℕ → Bool} {P Q : List Bool}
    (hPQ : infPrefix w (P ++ Q).length = P ++ Q) {j : ℕ} (hj : j < Q.length) :
    w (P.length + j) = Q[j] := by
  have hlen : P.length + j < (infPrefix w (P ++ Q).length).length := by simp; omega
  have h1 : (infPrefix w (P ++ Q).length)[P.length + j]'hlen = w (P.length + j) :=
    getElem_infPrefix w (P ++ Q).length (P.length + j) hlen
  have h2 : (P ++ Q)[P.length + j]'(by simp; omega) = Q[j] := by
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  have hget := congrArg (fun l : List Bool ↦ l[P.length + j]?) hPQ
  rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem (by simp; omega)] at hget
  have heq := Option.some.inj hget
  rwa [h1, h2] at heq

private lemma elemSubst_zero_getElem (b : Bool) (h : 0 < (List.elemSubst 0 [b]).length) :
    (List.elemSubst 0 [b])[0]'h = !b := by
  cases b <;> rfl

private lemma elemSubst_succ_false_getElem (d : ℕ) {b : Bool} (hb : b = false)
    (h : d + 1 < (List.elemSubst (d + 1) [b]).length) :
    (List.elemSubst (d + 1) [b])[d + 1]'h = true := by
  subst hb
  simp [List.elemSubst_cons, List.getElem_append_right]

private lemma elemSubst_succ_true_cons_getElem (d : ℕ) {b : Bool} (hb : b = true)
    (u : List Bool) (h : d + 1 < (List.elemSubst (d + 1) (b :: u)).length) :
    (List.elemSubst (d + 1) (b :: u))[d + 1]'h = false := by
  subst hb
  exact List.elemSubst_true_getElem_lt (d + 1) u h le_rfl

private lemma infPrefix_add_succ (w : ℕ → Bool) (n k : ℕ) :
    infPrefix w (n + (k + 1)) = infPrefix w n ++ (w n :: List.infSlice w (n + 1) k) := by
  rw [List.infPrefix_add, show k + 1 = 1 + k by omega, List.infSlice_add, List.infSlice_one,
    List.singleton_append]

/-- For every `d : ℕ`, `InfiniteWord.elemSubst d` is injective on `ℕ → Bool`. -/
theorem elemSubst_injective (d : ℕ) : Function.Injective (elemSubst d) := by
  intro w₁ w₂ h
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hpref_eq : infPrefix w₁ n = infPrefix w₂ n :=
      List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by
        simp only [length_infPrefix] at hi₁
        rw [getElem_infPrefix, getElem_infPrefix]
        exact ih i hi₁
    have h1 := infPrefix_elemSubst d w₁ (n + 1)
    have h2 := infPrefix_elemSubst d w₂ (n + 1)
    rw [h] at h1
    rw [infPrefix_succ, elemSubst_append] at h1
    rw [infPrefix_succ, elemSubst_append, ← hpref_eq] at h2
    set P := List.elemSubst d (infPrefix w₁ n)
    cases hw1 : w₁ n <;> cases hw2 : w₂ n
    · rfl
    · exfalso
      rcases d with _ | d
      · have hl1 : 0 < (List.elemSubst 0 [w₁ n]).length := by cases w₁ n <;> simp
        have hl2 : 0 < (List.elemSubst 0 [w₂ n]).length := by cases w₂ n <;> simp
        have hg1 := getElem_drop_infPrefix_eq h1 hl1
        have hg2 := getElem_drop_infPrefix_eq h2 hl2
        rw [elemSubst_zero_getElem (w₁ n) hl1, hw1] at hg1
        rw [elemSubst_zero_getElem (w₂ n) hl2, hw2] at hg2
        exact Bool.noConfusion (hg1.symm.trans hg2)
      · have h3 := infPrefix_elemSubst (d + 1) w₂ (n + (d + 2))
        rw [infPrefix_add_succ, ← hpref_eq, elemSubst_append] at h3
        have hlen1 : d + 1 < (List.elemSubst (d + 1) [w₁ n]).length := by
          rw [hw1]; simp
        have hlen3 : d + 1 <
            (List.elemSubst (d + 1) (w₂ n :: List.infSlice w₂ (n + 1) (d + 1))).length := by
          have hle :=
            length_le_length_elemSubst (d + 1) (w₂ n :: List.infSlice w₂ (n + 1) (d + 1))
          simp only [List.length_cons, List.length_infSlice] at hle
          omega
        have hg1 := getElem_drop_infPrefix_eq h1 hlen1
        have hg3 := getElem_drop_infPrefix_eq h3 hlen3
        rw [elemSubst_succ_false_getElem d hw1 hlen1] at hg1
        rw [elemSubst_succ_true_cons_getElem d hw2 _ hlen3] at hg3
        exact Bool.noConfusion (hg1.symm.trans hg3)
    · exfalso
      rcases d with _ | d
      · have hl1 : 0 < (List.elemSubst 0 [w₁ n]).length := by cases w₁ n <;> simp
        have hl2 : 0 < (List.elemSubst 0 [w₂ n]).length := by cases w₂ n <;> simp
        have hg1 := getElem_drop_infPrefix_eq h1 hl1
        have hg2 := getElem_drop_infPrefix_eq h2 hl2
        rw [elemSubst_zero_getElem (w₁ n) hl1, hw1] at hg1
        rw [elemSubst_zero_getElem (w₂ n) hl2, hw2] at hg2
        exact Bool.noConfusion (hg1.symm.trans hg2)
      · have h3 := infPrefix_elemSubst (d + 1) w₁ (n + (d + 2))
        rw [infPrefix_add_succ, elemSubst_append] at h3
        have hlen2 : d + 1 < (List.elemSubst (d + 1) [w₂ n]).length := by
          rw [hw2]; simp
        have hlen3 : d + 1 <
            (List.elemSubst (d + 1) (w₁ n :: List.infSlice w₁ (n + 1) (d + 1))).length := by
          have hle :=
            length_le_length_elemSubst (d + 1) (w₁ n :: List.infSlice w₁ (n + 1) (d + 1))
          simp only [List.length_cons, List.length_infSlice] at hle
          omega
        have hg2 := getElem_drop_infPrefix_eq h2 hlen2
        have hg3 := getElem_drop_infPrefix_eq h3 hlen3
        rw [h] at hg3
        rw [elemSubst_succ_false_getElem d hw2 hlen2] at hg2
        rw [elemSubst_succ_true_cons_getElem d hw1 _ hlen3] at hg3
        exact Bool.noConfusion (hg2.symm.trans hg3)
    · rfl

private lemma list_infSlice_eq_infSlice (w : ℕ → Bool) (i n : ℕ) :
    List.infSlice w i n = infSlice w i n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- If `u` is a finite factor of `w`, then `List.elemSubst d u` is a finite factor of
`InfiniteWord.elemSubst d w`. -/
theorem elemSubst_mem_oneSidedWordFactors (d : ℕ) {w : ℕ → Bool} {u : List Bool}
    (hu : u ∈ oneSidedWordFactors w) :
    List.elemSubst d u ∈ oneSidedWordFactors (elemSubst d w) := by
  rcases hu with ⟨i, hi⟩
  have hpref_add : infPrefix w (i + u.length) = infPrefix w i ++ List.infSlice w i u.length :=
    List.infPrefix_add w i u.length
  rw [list_infSlice_eq_infSlice, hi] at hpref_add
  have hsub := infPrefix_elemSubst d w (i + u.length)
  rw [hpref_add, elemSubst_append] at hsub
  set P := List.elemSubst d (infPrefix w i)
  set Q := List.elemSubst d u
  refine ⟨P.length, ?_⟩
  rw [← list_infSlice_eq_infSlice]
  have hdrop := congrArg (List.drop P.length) hsub
  rw [List.length_append, List.infPrefix_drop,
    show P.length + Q.length - P.length = Q.length by omega, List.drop_left] at hdrop
  exact hdrop

/-- Limit infinite standard Sturmian word `s^{(d_1, d_2, ...)}` associated with a positive
directive sequence `d : ℕ → ℕ`. -/
noncomputable def standardWord (d : ℕ → ℕ) (n : ℕ) : Bool := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ n < (standardSeq d k).length then
    (standardSeq d (Nat.find h))[n]'(Nat.find_spec h).2
  else false

/-- Every finite standard word `standardSeq d k` (`k ≥ 1`) is a prefix of
`InfiniteWord.standardWord d`. -/
theorem infPrefix_standardWord (d : ℕ → ℕ) (hd : ∀ k, 1 ≤ k → 1 ≤ d k) {k : ℕ} (hk : 1 ≤ k) :
    infPrefix (standardWord d) (standardSeq d k).length = standardSeq d k := by
  classical
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [length_infPrefix] at hi₁
  rw [getElem_infPrefix, standardWord]
  have hex : ∃ m : ℕ, 1 ≤ m ∧ i < (standardSeq d m).length := ⟨k, hk, hi₂⟩
  split_ifs
  set m := Nat.find hex
  have hm1 : 1 ≤ m := (Nat.find_spec hex).1
  have him : i < (standardSeq d m).length := (Nat.find_spec hex).2
  change (standardSeq d m)[i]'him = (standardSeq d k)[i]'hi₂
  rcases le_total m k with hmk | hkm
  · exact List.IsPrefix.getElem (standardSeq_prefix_of_le d hd hm1 hmk) him
  · exact (List.IsPrefix.getElem (standardSeq_prefix_of_le d hd hk hkm) hi₂).symm

/-- Uniqueness of the infinite word admitting `standardSeq d k` as prefixes for all `k ≥ 1`. -/
theorem eq_standardWord_of_prefix (d : ℕ → ℕ) (hd : ∀ k, 1 ≤ k → 1 ≤ d k) {w : ℕ → Bool}
    (hw : ∀ k, 1 ≤ k → infPrefix w (standardSeq d k).length = standardSeq d k) :
    w = standardWord d := by
  funext n
  have hlen : n < (standardSeq d (n + 1)).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_length_standardSeq d hd (n + 1))
  have h1 := congrArg (·[n]?) (hw (n + 1) (by omega))
  have h2 := congrArg (·[n]?) (infPrefix_standardWord d hd (k := n + 1) (by omega))
  rw [getElem?_infPrefix] at h1 h2
  split_ifs at h1 h2
  exact Option.some.inj (h1.trans h2.symm)

/-- **General desubstitution identity**: for every positive directive sequence
`d : ℕ → ℕ`, `s^{(d_1, d_2, d_3, ...)} = σ_{d_1}(s^{(d_2, d_3, ...)})`. -/
theorem elemSubst_standardWord_shift (d : ℕ → ℕ) (hd : ∀ k, 1 ≤ k → 1 ≤ d k) :
    elemSubst (d 1) (standardWord (fun k ↦ d (k + 1))) = standardWord d := by
  refine eq_standardWord_of_prefix d hd fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases m with _ | m
  · have hpref2 : standardSeq d 1 <+: standardSeq d 2 := standardSeq_prefix_succ d hd le_rfl
    have h2 : infPrefix (elemSubst (d 1) (standardWord (fun k ↦ d (k + 1))))
        (standardSeq d 2).length = standardSeq d 2 := by
      have hsub := infPrefix_elemSubst (d 1) (standardWord (fun k ↦ d (k + 1)))
        (standardSeq (fun k ↦ d (k + 1)) 1).length
      rw [infPrefix_standardWord _ (fun j hj ↦ hd (j + 1) (by omega)) le_rfl,
        elemSubst_standardSeq_shift d 1] at hsub
      exact hsub
    rcases hpref2 with ⟨rest, hrest⟩
    have htake := congrArg (List.take (standardSeq d 1).length) h2
    rw [infPrefix_take, min_eq_left (by rw [← hrest, List.length_append]; omega),
      ← hrest, List.take_left] at htake
    exact htake
  · have hsub := infPrefix_elemSubst (d 1) (standardWord (fun k ↦ d (k + 1)))
      (standardSeq (fun k ↦ d (k + 1)) (m + 1)).length
    rw [infPrefix_standardWord _ (fun j hj ↦ hd (j + 1) (by omega)) (by omega),
      elemSubst_standardSeq_shift d (m + 1)] at hsub
    simpa [Nat.add_comm 1 (m + 1)] using hsub

end InfiniteWord
