module

public import TauCeti.Data.List.SignVariations
public import Mathlib.Order.Lattice.Nat

/-!
# Alternating-Index Negation, Maximum Sign Variations, and Sign Completions

This module develops the alternating-index negation operator `List.altNeg`, the maximum
sign-variation functional `List.maxSignVariations` (`S⁺`), the unique leading and trailing
maximizing signs `List.firstMaxSign` and `List.lastMaxSign`, `{±1}`-sign completions
`List.IsSignCompletion`, Pinkus duality, and supremum/uniqueness properties of maximizing
completions.

## Main declarations

* Alternating-index negation: `List.altNeg` (`altNeg_def`, `altNeg_nil`, `altNeg_singleton`,
  `altNeg_cons_cons`, `length_altNeg`, `getElem_altNeg`, `altNeg_cons`, `altNeg_altNeg`,
  `altNeg_map_neg`, `altNeg_append`, `altNeg_reverse`, `forall_mem_altNeg_eq_zero_iff`,
  `forall_mem_altNeg_signType_eq_zero_iff`, `map_sign_altNeg`, `altNeg_map_mul_left`).
* Maximum sign variations & endpoint signs: `List.signVariations_le_pred_length`,
  `List.maxSignVariations`, `List.firstMaxSign`, `List.lastMaxSign` (`maxSignVariations_def`,
  `firstMaxSign_def`, `lastMaxSign_def`, `maxSignVariations_nil`,
  `maxSignVariations_eq_length_of_forall_eq_zero`, `maxSignVariations_replicate_zero`,
  `maxSignVariations_le_length`, `maxSignVariations_le_pred_length_of_exists_ne_zero`,
  `maxSignVariations_eq_length_iff`, `firstMaxSign_nil`, `firstMaxSign_zero_cons`,
  `firstMaxSign_cons_of_ne_zero`, `firstMaxSign_singleton`, `firstMaxSign_of_headOption_eq_some`,
  `firstMaxSign_eq_zero_iff`, `firstMaxSign_ne_zero_iff`, `firstMaxSign_reverse`,
  `lastMaxSign_reverse`, `lastMaxSign_nil`, `lastMaxSign_singleton`, `lastMaxSign_concat_zero`,
  `lastMaxSign_concat_of_ne_zero`, `lastMaxSign_of_getLastOption_eq_some`,
  `lastMaxSign_eq_zero_iff`, `lastMaxSign_ne_zero_iff`, `maxSignVariations_zero_cons`,
  `maxSignVariations_cons_of_ne_zero`, `maxSignVariations_singleton`,
  `maxSignVariations_singleton_of_ne_zero`, `maxSignVariations_reverse`,
  `maxSignVariations_concat_zero`, `maxSignVariations_concat_of_ne_zero`).
* Pinkus duality: `List.maxSignVariations_add_signVariations_altNeg`,
  `List.maxSignVariations_eq_sub_signVariations_altNeg`, `List.firstMaxSign_eq_firstSign_altNeg`,
  `List.lastMaxSign_eq_lastSign_altNeg`.
* `{±1}`-sign completions & endpoint uniqueness: `List.IsSignCompletion`
  (`isSignCompletion_def`, `IsSignCompletion.length_eq`, `IsSignCompletion.ne_zero`,
  `IsSignCompletion.sign_eq`, `isSignCompletion_nil`, `isSignCompletion_cons_nil`,
  `isSignCompletion_cons_cons`, `IsSignCompletion.reverse`, `IsSignCompletion.append`,
  `IsSignCompletion.signVariations_le_maxSignVariations`,
  `IsSignCompletion.headOption_eq_firstMaxSign`,
  `IsSignCompletion.getLastOption_eq_lastMaxSign`,
  `headOption_eq_firstMaxSign_of_signVariations_eq_maxSignVariations`,
  `getLastOption_eq_lastMaxSign_of_signVariations_eq_maxSignVariations`,
  `exists_isSignCompletion_signVariations_eq_maxSignVariations`,
  `le_maxSignVariations_iff_exists_isSignCompletion`,
  `maxSignVariations_le_iff_forall_isSignCompletion`, `sSup_signVariations_isSignCompletion`).
-/

public section

namespace List

/-! ### 1. Alternating-index negation `List.altNeg` -/

section AltNeg

variable {R : Type*} [Neg R]

/-- Negates the odd-indexed (`0`-based) entries of a list:
`[a₀, a₁, a₂, a₃, ...] ↦ [a₀, -a₁, a₂, -a₃, ...]`. -/
def altNeg (l : List R) : List R :=
  l.mapIdx fun i a ↦ if i % 2 = 0 then a else -a

/-- Definitional expansion of `List.altNeg`. -/
theorem altNeg_def (l : List R) :
    l.altNeg = l.mapIdx fun i a ↦ if i % 2 = 0 then a else -a := by
  rw [altNeg]

/-- `List.altNeg` maps the empty list to itself. -/
@[simp, grind =]
theorem altNeg_nil : ([] : List R).altNeg = [] := by
  simp [altNeg]

/-- `List.altNeg` fixes every singleton list. -/
@[simp, grind =]
theorem altNeg_singleton (a : R) : [a].altNeg = [a] := by
  simp [altNeg]

/-- `List.altNeg` preserves the length of a list. -/
@[simp, grind =]
theorem length_altNeg (l : List R) : l.altNeg.length = l.length := by
  simp [altNeg]

/-- Index-wise formula for `List.altNeg`. -/
@[simp, grind =]
theorem getElem_altNeg (l : List R) (i : ℕ) (hi : i < l.altNeg.length) :
    l.altNeg[i] =
      if i % 2 = 0 then l[i]'(by simpa using hi) else -l[i]'(by simpa using hi) := by
  simp [altNeg]

/-- Two-step recurrence for `List.altNeg` on `a :: b :: l`. -/
@[simp, grind =]
theorem altNeg_cons_cons (a b : R) (l : List R) :
    (a :: b :: l).altNeg = a :: -b :: l.altNeg := by
  refine ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rcases i with _ | _ | i
  · simp [altNeg]
  · simp [altNeg]
  · have hmod : (i + 1 + 1) % 2 = i % 2 := by omega
    simp [hmod]

end AltNeg

section AltNegInvolutive

variable {R : Type*} [InvolutiveNeg R]

/-- Prepending `a` to `l` under `altNeg` keeps `a` and negates `l.altNeg` entrywise. -/
theorem altNeg_cons (a : R) (l : List R) :
    (a :: l).altNeg = a :: l.altNeg.map (- ·) := by
  refine ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rcases i with _ | i
  · simp [altNeg]
  · simp only [getElem_altNeg, getElem_cons_succ, getElem_map]
    by_cases h : i % 2 = 0
    · have h1 : (i + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (i + 1) % 2 = 0 := by omega
      simp [h, h1]

/-- `List.altNeg` is an involution under `[InvolutiveNeg R]`. -/
@[simp, grind =]
theorem altNeg_altNeg (l : List R) : l.altNeg.altNeg = l := by
  refine ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [getElem_altNeg]
  split_ifs <;> simp

/-- Entrywise negation commutes with `List.altNeg`. -/
theorem altNeg_map_neg (l : List R) : (l.map (- ·)).altNeg = l.altNeg.map (- ·) := by
  refine ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [getElem_altNeg, getElem_map]
  split_ifs <;> simp

/-- Concatenation law for `List.altNeg` according to the parity of `l₁.length`. -/
theorem altNeg_append (l₁ l₂ : List R) :
    (l₁ ++ l₂).altNeg =
      l₁.altNeg ++ if l₁.length % 2 = 0 then l₂.altNeg else l₂.altNeg.map (- ·) := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l ih =>
    rw [cons_append, altNeg_cons, altNeg_cons, ih, map_append, length_cons]
    congr 2
    by_cases h : l.length % 2 = 0
    · have h1 : (l.length + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (l.length + 1) % 2 = 0 := by omega
      simp [h, h1, map_map]

/-- Reversing a list transforms `List.altNeg` by reversing and negating when `l.length` is even. -/
theorem altNeg_reverse (l : List R) :
    l.reverse.altNeg =
      if (l.length - 1) % 2 = 0 then l.altNeg.reverse else l.altNeg.reverse.map (- ·) := by
  refine ext_getElem (by split_ifs <;> simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i < l.length := by simpa using hi₁
  by_cases hp : (l.length - 1) % 2 = 0
  · have hmod : (l.length - 1 - i) % 2 = i % 2 := by omega
    simp [hp, getElem_reverse, hmod]
  · have hmod : ((l.length - 1 - i) % 2 = 0) ↔ (i % 2 ≠ 0) := by omega
    simp only [hp, ↓reduceIte, getElem_altNeg, getElem_reverse, getElem_map, length_altNeg]
    by_cases hi2 : i % 2 = 0
    · have hne : (l.length - 1 - i) % 2 ≠ 0 := fun h0 ↦ (hmod.mp h0) hi2
      simp [hi2, hne]
    · have heq : (l.length - 1 - i) % 2 = 0 := hmod.mpr hi2
      simp [hi2, heq]

end AltNegInvolutive

private lemma sign_neg_eq {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : R) : SignType.sign (-a) = -SignType.sign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [sign_neg ha, sign_pos (neg_pos.mpr ha)]
    rfl
  · simp
  · rw [sign_pos ha, sign_neg (neg_lt_zero.mpr ha)]

section AltNegZeroAndRing

/-- `l.altNeg` consists entirely of zeros if and only if `l` consists entirely of zeros. -/
theorem forall_mem_altNeg_eq_zero_iff {R : Type*} [AddGroup R]
    {l : List R} : (∀ x ∈ l.altNeg, x = 0) ↔ ∀ x ∈ l, x = 0 := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem hx
    have h0 := h (l.altNeg[i]'(by simpa using hi)) (getElem_mem _)
    rw [getElem_altNeg] at h0
    split_ifs at h0 <;> simp_all
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem hx
    have hi' : i < l.length := by simpa using hi
    have h0 := h l[i] (getElem_mem hi')
    rw [getElem_altNeg]
    split_ifs <;> simp [h0]

/-- `l.altNeg` on `SignType` consists entirely of zeros iff `l` consists entirely of zeros. -/
theorem forall_mem_altNeg_signType_eq_zero_iff {l : List SignType} :
    (∀ σ ∈ l.altNeg, σ = 0) ↔ ∀ σ ∈ l, σ = 0 := by
  constructor
  · intro h σ hσ
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem hσ
    have h0 := h (l.altNeg[i]'(by simpa using hi)) (getElem_mem _)
    rw [getElem_altNeg] at h0
    split_ifs at h0 <;> simpa using h0
  · intro h σ hσ
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem hσ
    have hi' : i < l.length := by simpa using hi
    have h0 := h l[i] (getElem_mem hi')
    rw [getElem_altNeg]
    split_ifs <;> simp [h0]

/-- Taking signs commutes with `List.altNeg` over any strict linearly ordered ring. -/
theorem map_sign_altNeg {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (l : List R) : l.altNeg.map SignType.sign = (l.map SignType.sign).altNeg := by
  refine ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [getElem_map, getElem_altNeg]
  split_ifs
  · rfl
  · exact sign_neg_eq _

/-- Left multiplication by a scalar commutes with `List.altNeg`. -/
theorem altNeg_map_mul_left {R : Type*} [Ring R] (c : R) (l : List R) :
    (l.map (c * ·)).altNeg = l.altNeg.map (c * ·) := by
  refine ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [getElem_altNeg, getElem_map]
  split_ifs <;> simp [mul_neg]

end AltNegZeroAndRing

/-! ### 2. `maxSignVariations`, `firstMaxSign`, `lastMaxSign`, and Pinkus duality -/

section MaxSignVariations

variable {R : Type*} [Zero R] [LinearOrder R]

private lemma signVariations_le_pred_length_aux (l : List R) :
    l.signVariations ≤ l.length - 1 := by
  have hsub1 :
      (((l.map SignType.sign).filter (· ≠ 0)).destutter (· ≠ ·)) <+
        ((l.map SignType.sign).filter (· ≠ 0)) := destutter_sublist _ _
  have hsub2 : ((l.map SignType.sign).filter (· ≠ 0)) <+ l.map SignType.sign := filter_sublist
  have hlen : (((l.map SignType.sign).filter (· ≠ 0)).destutter (· ≠ ·)).length ≤ l.length := by
    simpa using (hsub1.trans hsub2).length_le
  exact Nat.sub_le_sub_right hlen 1

/-- The number of sign variations of a list `l` is at most `l.length - 1`. -/
theorem signVariations_le_pred_length (l : List R) :
    l.signVariations ≤ l.length - 1 :=
  signVariations_le_pred_length_aux l

private lemma firstSign_map_sign (l : List R) :
    (l.map SignType.sign).firstSign = l.firstSign := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a = 0
    · simp [ha, ih]
    · have hsa : SignType.sign a ≠ 0 := by simpa [sign_eq_zero_iff] using ha
      rw [map_cons, firstSign_cons_of_ne_zero _ hsa, firstSign_cons_of_ne_zero _ ha]
      cases SignType.sign a <;> rfl

private lemma firstSign_signType_map_neg (u : List SignType) :
    (u.map (- ·)).firstSign = -u.firstSign := by
  induction u with
  | nil => simp
  | cons σ u ih =>
    cases σ
    · change (0 :: u.map (- ·)).firstSign = -(0 :: u).firstSign
      simp [ih]
    · simp [firstSign_cons_of_ne_zero]
    · simp [firstSign_cons_of_ne_zero]

/-- The maximum number of sign variations `S⁺(l)` of a list `l`: for a list with at least one
nonzero entry, `l.length - 1 - (l.map SignType.sign).altNeg.signVariations` (shown below to equal
the maximum of `List.signVariations` over all `{±1}`-sign completions of `l`); for an all-zero
list of length `n`, equal to `n`. -/
def maxSignVariations (l : List R) : ℕ :=
  if ∀ a ∈ l, a = 0 then l.length
  else l.length - 1 - (l.map SignType.sign).altNeg.signVariations

/-- Definitional expansion of `List.maxSignVariations`. -/
theorem maxSignVariations_def (l : List R) :
    l.maxSignVariations =
      if ∀ a ∈ l, a = 0 then l.length
      else l.length - 1 - (l.map SignType.sign).altNeg.signVariations := by
  rw [maxSignVariations]

/-- The unique leading sign of every maximizing `{±1}`-sign completion of `l` when `l` contains a
nonzero entry, and `0` when all entries of `l` vanish. -/
def firstMaxSign (l : List R) : SignType :=
  (l.map SignType.sign).altNeg.firstSign

/-- Definitional expansion of `List.firstMaxSign`. -/
theorem firstMaxSign_def (l : List R) :
    l.firstMaxSign = (l.map SignType.sign).altNeg.firstSign := by
  rw [firstMaxSign]

/-- The unique trailing sign of every maximizing `{±1}`-sign completion of `l` when `l` contains a
nonzero entry, and `0` when all entries of `l` vanish. -/
def lastMaxSign (l : List R) : SignType :=
  l.reverse.firstMaxSign

/-- Definitional expansion of `List.lastMaxSign`. -/
theorem lastMaxSign_def (l : List R) :
    l.lastMaxSign = l.reverse.firstMaxSign := by
  rw [lastMaxSign]

/-- The empty list has `0` maximum sign variations. -/
@[simp, grind =]
theorem maxSignVariations_nil : ([] : List R).maxSignVariations = 0 := by
  simp [maxSignVariations]

/-- When every entry of `l` vanishes, `l.maxSignVariations = l.length`. -/
theorem maxSignVariations_eq_length_of_forall_eq_zero {l : List R} (h : ∀ a ∈ l, a = 0) :
    l.maxSignVariations = l.length := by
  rw [maxSignVariations_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- A constant zero list of length `n` has `maxSignVariations` equal to `n`. -/
@[simp, grind =]
theorem maxSignVariations_replicate_zero (n : ℕ) :
    (replicate n (0 : R)).maxSignVariations = n := by
  rw [maxSignVariations_eq_length_of_forall_eq_zero]
  · simp
  · intro a ha
    exact eq_of_mem_replicate ha

/-- `l.maxSignVariations ≤ l.length` for every list `l`. -/
theorem maxSignVariations_le_length (l : List R) :
    l.maxSignVariations ≤ l.length := by
  rw [maxSignVariations_def]
  split_ifs <;> omega

/-- If `l` contains at least one nonzero entry, `l.maxSignVariations ≤ l.length - 1`. -/
theorem maxSignVariations_le_pred_length_of_exists_ne_zero {l : List R}
    (hl : ∃ a ∈ l, a ≠ 0) : l.maxSignVariations ≤ l.length - 1 := by
  have hnot : ¬ ∀ a ∈ l, a = 0 := by
    obtain ⟨a, ha, hne⟩ := hl
    exact fun hall ↦ hne (hall a ha)
  rw [maxSignVariations_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  omega

/-- `l.maxSignVariations = l.length` if and only if every entry of `l` vanishes. -/
theorem maxSignVariations_eq_length_iff {l : List R} :
    l.maxSignVariations = l.length ↔ ∀ a ∈ l, a = 0 := by
  constructor
  · intro h a ha
    by_contra hne
    have hle := maxSignVariations_le_pred_length_of_exists_ne_zero ⟨a, ha, hne⟩
    have hpos : 0 < l.length := length_pos_of_mem ha
    omega
  · exact maxSignVariations_eq_length_of_forall_eq_zero

/-- The empty list has `firstMaxSign` equal to `0`. -/
@[simp, grind =]
theorem firstMaxSign_nil : ([] : List R).firstMaxSign = 0 := by
  simp [firstMaxSign]

/-- Prepending `0` negates `List.firstMaxSign`. -/
@[simp, grind =]
theorem firstMaxSign_zero_cons (l : List R) :
    (0 :: l).firstMaxSign = -l.firstMaxSign := by
  simp [firstMaxSign, altNeg_cons, firstSign_signType_map_neg]

/-- Prepending a nonzero element `a` sets `firstMaxSign` to `SignType.sign a`. -/
@[simp, grind =]
theorem firstMaxSign_cons_of_ne_zero {a : R} (l : List R) (ha : a ≠ 0) :
    (a :: l).firstMaxSign = SignType.sign a := by
  have hsa : SignType.sign a ≠ 0 := by simpa [sign_eq_zero_iff] using ha
  rw [firstMaxSign_def, map_cons, altNeg_cons, firstSign_cons_of_ne_zero _ hsa]
  cases SignType.sign a <;> rfl

/-- The `firstMaxSign` of a singleton list `[a]` equals `SignType.sign a`. -/
theorem firstMaxSign_singleton (a : R) : [a].firstMaxSign = SignType.sign a := by
  by_cases ha : a = 0
  · simp [ha]
  · exact firstMaxSign_cons_of_ne_zero [] ha

/-- If the head of `l` is a nonzero element `a`, then `l.firstMaxSign = SignType.sign a`. -/
theorem firstMaxSign_of_headOption_eq_some {l : List R} {a : R}
    (hh : l.head? = some a) (ha : a ≠ 0) :
    l.firstMaxSign = SignType.sign a := by
  cases l with
  | nil => simp at hh
  | cons b tl =>
    simp only [head?_cons, Option.some.injEq] at hh
    subst hh
    exact firstMaxSign_cons_of_ne_zero tl ha

/-- `l.firstMaxSign = 0` if and only if every entry of `l` vanishes. -/
theorem firstMaxSign_eq_zero_iff {l : List R} :
    l.firstMaxSign = 0 ↔ ∀ a ∈ l, a = 0 := by
  rw [firstMaxSign_def, firstSign_eq_zero_iff, forall_mem_altNeg_signType_eq_zero_iff]
  simp [sign_eq_zero_iff]

/-- `l.firstMaxSign ≠ 0` if and only if `l` contains a nonzero entry. -/
theorem firstMaxSign_ne_zero_iff {l : List R} :
    l.firstMaxSign ≠ 0 ↔ ∃ a ∈ l, a ≠ 0 := by
  rw [ne_eq, firstMaxSign_eq_zero_iff]
  push Not
  rfl

/-- `firstMaxSign` of `l.reverse` equals `l.lastMaxSign`. -/
@[simp, grind =]
theorem firstMaxSign_reverse (l : List R) : l.reverse.firstMaxSign = l.lastMaxSign := by
  rw [lastMaxSign_def]

/-- `lastMaxSign` of `l.reverse` equals `l.firstMaxSign`. -/
@[simp, grind =]
theorem lastMaxSign_reverse (l : List R) : l.reverse.lastMaxSign = l.firstMaxSign := by
  rw [lastMaxSign_def, reverse_reverse]

/-- The empty list has `lastMaxSign` equal to `0`. -/
@[simp, grind =]
theorem lastMaxSign_nil : ([] : List R).lastMaxSign = 0 := by
  simp [lastMaxSign_def]

/-- The `lastMaxSign` of a singleton list `[a]` equals `SignType.sign a`. -/
theorem lastMaxSign_singleton (a : R) : [a].lastMaxSign = SignType.sign a := by
  rw [lastMaxSign_def, reverse_singleton, firstMaxSign_singleton]

/-- Appending a trailing `0` negates `List.lastMaxSign`. -/
@[simp, grind =]
theorem lastMaxSign_concat_zero (l : List R) :
    (l ++ [0]).lastMaxSign = -l.lastMaxSign := by
  rw [lastMaxSign_def, reverse_append, reverse_singleton, singleton_append,
    firstMaxSign_zero_cons, firstMaxSign_reverse]

/-- Appending a nonzero element `b` sets `lastMaxSign` to `SignType.sign b`. -/
@[simp, grind =]
theorem lastMaxSign_concat_of_ne_zero (l : List R) {b : R} (hb : b ≠ 0) :
    (l ++ [b]).lastMaxSign = SignType.sign b := by
  rw [lastMaxSign_def, reverse_append, reverse_singleton, singleton_append,
    firstMaxSign_cons_of_ne_zero _ hb]

/-- If the last entry of `l` is a nonzero element `b`, then `l.lastMaxSign = SignType.sign b`. -/
theorem lastMaxSign_of_getLastOption_eq_some {l : List R} {b : R}
    (hl : l.getLast? = some b) (hb : b ≠ 0) :
    l.lastMaxSign = SignType.sign b := by
  rw [← head?_reverse] at hl
  exact firstMaxSign_of_headOption_eq_some hl hb

/-- `l.lastMaxSign = 0` if and only if every entry of `l` vanishes. -/
theorem lastMaxSign_eq_zero_iff {l : List R} :
    l.lastMaxSign = 0 ↔ ∀ a ∈ l, a = 0 := by
  rw [lastMaxSign_def, firstMaxSign_eq_zero_iff]
  simp

/-- `l.lastMaxSign ≠ 0` if and only if `l` contains a nonzero entry. -/
theorem lastMaxSign_ne_zero_iff {l : List R} :
    l.lastMaxSign ≠ 0 ↔ ∃ a ∈ l, a ≠ 0 := by
  rw [ne_eq, lastMaxSign_eq_zero_iff]
  push Not
  rfl

/-- Prepending `0` increases `List.maxSignVariations` by `1`. -/
@[simp, grind =]
theorem maxSignVariations_zero_cons (l : List R) :
    (0 :: l).maxSignVariations = 1 + l.maxSignVariations := by
  by_cases hl : ∀ a ∈ l, a = 0
  · have h0 : ∀ a ∈ (0 : R) :: l, a = 0 := by
      intro a ha
      rcases mem_cons.mp ha with rfl | ha'
      · rfl
      · exact hl a ha'
    rw [maxSignVariations_eq_length_of_forall_eq_zero h0,
      maxSignVariations_eq_length_of_forall_eq_zero hl, length_cons]
    omega
  · have h0 : ¬ ∀ a ∈ (0 : R) :: l, a = 0 :=
      fun hall ↦ hl fun a ha ↦ hall a (mem_cons_of_mem 0 ha)
    have hlen : 1 ≤ l.length := by
      push Not at hl
      obtain ⟨a, ha, _⟩ := hl
      exact length_pos_of_mem ha
    have hsv : ((0 :: l).map SignType.sign).altNeg.signVariations =
        (l.map SignType.sign).altNeg.signVariations := by
      rw [map_cons, sign_zero, altNeg_cons, signVariations_zero_cons]
      exact signVariations_map_of_sign_eq_neg (fun σ ↦ by cases σ <;> decide) _
    have hle : (l.map SignType.sign).altNeg.signVariations ≤ l.length - 1 := by
      simpa using signVariations_le_pred_length ((l.map SignType.sign).altNeg)
    rw [maxSignVariations_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
      maxSignVariations_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hl), hsv, length_cons]
    omega

/-- Prepending a nonzero entry `a` adds one to `maxSignVariations` exactly when `SignType.sign a`
is opposite to `l.firstMaxSign`. -/
theorem maxSignVariations_cons_of_ne_zero {a : R} (l : List R) (ha : a ≠ 0) :
    (a :: l).maxSignVariations =
      (if SignType.sign a * l.firstMaxSign = -1 then 1 else 0) + l.maxSignVariations := by
  have hnot0 : ¬ ∀ x ∈ a :: l, x = 0 := fun hall ↦ ha (hall a mem_cons_self)
  have hsa : SignType.sign a ≠ 0 := by simpa [sign_eq_zero_iff] using ha
  by_cases hl : ∀ x ∈ l, x = 0
  · have hf0 : l.firstMaxSign = 0 := firstMaxSign_eq_zero_iff.mpr hl
    have hu0 : ∀ σ ∈ (l.map SignType.sign).altNeg.map (- ·), σ = 0 := by
      intro σ hσ
      rw [mem_map] at hσ
      obtain ⟨τ, hτ, rfl⟩ := hσ
      have hτ0 : τ = 0 :=
        (forall_mem_altNeg_signType_eq_zero_iff.mpr (by simpa [sign_eq_zero_iff] using hl)) τ hτ
      simp [hτ0]
    have hsv : ((a :: l).map SignType.sign).altNeg.signVariations = 0 := by
      rw [map_cons, altNeg_cons, signVariations_cons,
        firstSign_eq_zero_iff.mpr hu0, mul_zero,
        signVariations_eq_zero_of_forall_eq_zero hu0]
      rfl
    rw [maxSignVariations_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot0),
      maxSignVariations_eq_length_of_forall_eq_zero hl, hf0, mul_zero, hsv, length_cons]
    simp
  · have hlen : 1 ≤ l.length := by
      push Not at hl
      obtain ⟨x, hx, _⟩ := hl
      exact length_pos_of_mem hx
    have hfne : l.firstMaxSign ≠ 0 := fun h0 ↦ hl (firstMaxSign_eq_zero_iff.mp h0)
    have hsv : ((a :: l).map SignType.sign).altNeg.signVariations =
        (if SignType.sign a * (-l.firstMaxSign) = -1 then 1 else 0) +
          (l.map SignType.sign).altNeg.signVariations := by
      rw [map_cons, altNeg_cons, signVariations_cons, firstSign_signType_map_neg,
        ← firstMaxSign_def, signVariations_map_of_sign_eq_neg (fun σ ↦ by cases σ <;> decide)]
      have hss : SignType.sign (SignType.sign a) = SignType.sign a := by
        cases SignType.sign a <;> rfl
      rw [hss]
    have hle : (l.map SignType.sign).altNeg.signVariations ≤ l.length - 1 := by
      simpa using signVariations_le_pred_length ((l.map SignType.sign).altNeg)
    have hflip : (if SignType.sign a * (-l.firstMaxSign) = -1 then 1 else 0) +
        (if SignType.sign a * l.firstMaxSign = -1 then 1 else 0) = 1 := by
      revert hsa hfne
      cases SignType.sign a <;> cases l.firstMaxSign <;> decide
    rw [maxSignVariations_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot0),
      maxSignVariations_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hl), hsv, length_cons]
    omega

/-- A singleton list `[a]` has `maxSignVariations` equal to `1` if `a = 0` and `0`
otherwise. -/
theorem maxSignVariations_singleton (a : R) :
    [a].maxSignVariations = if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [ha, maxSignVariations_cons_of_ne_zero _ ha]

/-- Every nonzero singleton list `[a]` has `maxSignVariations` equal to `0`. -/
@[simp, grind =]
theorem maxSignVariations_singleton_of_ne_zero {a : R} (ha : a ≠ 0) :
    [a].maxSignVariations = 0 := by
  rw [maxSignVariations_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]

/-- Reversing a list preserves `List.maxSignVariations`. -/
@[simp, grind =]
theorem maxSignVariations_reverse (l : List R) :
    l.reverse.maxSignVariations = l.maxSignVariations := by
  by_cases hl : ∀ a ∈ l, a = 0
  · have hrev : ∀ a ∈ l.reverse, a = 0 := by simpa using hl
    rw [maxSignVariations_eq_length_of_forall_eq_zero hrev,
      maxSignVariations_eq_length_of_forall_eq_zero hl, length_reverse]
  · have hrev : ¬ ∀ a ∈ l.reverse, a = 0 := by simpa using hl
    have hsv : (l.reverse.map SignType.sign).altNeg.signVariations =
        (l.map SignType.sign).altNeg.signVariations := by
      rw [map_reverse, altNeg_reverse]
      split_ifs
      · simp
      · rw [signVariations_map_of_sign_eq_neg (fun σ ↦ by cases σ <;> decide),
          signVariations_reverse]
    rw [maxSignVariations_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hrev),
      maxSignVariations_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hl), hsv, length_reverse]

/-- Appending a trailing zero increases `maxSignVariations` by `1`. -/
theorem maxSignVariations_concat_zero (l : List R) :
    (l ++ [0]).maxSignVariations = l.maxSignVariations + 1 := by
  rw [← maxSignVariations_reverse, reverse_append, reverse_singleton, singleton_append,
    maxSignVariations_zero_cons, maxSignVariations_reverse, Nat.add_comm]

/-- Appending a nonzero entry `b` adds one to `maxSignVariations` exactly when `l.lastMaxSign`
is opposite to `SignType.sign b`. -/
theorem maxSignVariations_concat_of_ne_zero (l : List R) {b : R} (hb : b ≠ 0) :
    (l ++ [b]).maxSignVariations =
      l.maxSignVariations + (if l.lastMaxSign * SignType.sign b = -1 then 1 else 0) := by
  rw [← maxSignVariations_reverse, reverse_append, reverse_singleton, singleton_append,
    maxSignVariations_cons_of_ne_zero _ hb, firstMaxSign_reverse, maxSignVariations_reverse,
    mul_comm (SignType.sign b), Nat.add_comm]

end MaxSignVariations

section PinkusDuality

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Pinkus duality**: for any list `l` with at least one nonzero entry,
`l.maxSignVariations + l.altNeg.signVariations = l.length - 1`. -/
theorem maxSignVariations_add_signVariations_altNeg {l : List R} (hl : ∃ a ∈ l, a ≠ 0) :
    l.maxSignVariations + l.altNeg.signVariations = l.length - 1 := by
  have hnot : ¬ ∀ a ∈ l, a = 0 := by
    obtain ⟨a, ha, hne⟩ := hl
    exact fun hall ↦ hne (hall a ha)
  have hsv : (l.map SignType.sign).altNeg.signVariations = l.altNeg.signVariations := by
    rw [← map_sign_altNeg, signVariations_map_sign]
  have hle : l.altNeg.signVariations ≤ l.length - 1 := by
    simpa using signVariations_le_pred_length l.altNeg
  rw [maxSignVariations_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), hsv]
  omega

/-- Formula for `maxSignVariations` of a nonzero list via `altNeg.signVariations`. -/
theorem maxSignVariations_eq_sub_signVariations_altNeg {l : List R} (hl : ∃ a ∈ l, a ≠ 0) :
    l.maxSignVariations = l.length - 1 - l.altNeg.signVariations := by
  have h := maxSignVariations_add_signVariations_altNeg hl
  omega

/-- Over a strict linearly ordered ring, `l.firstMaxSign` agrees with `l.altNeg.firstSign`. -/
theorem firstMaxSign_eq_firstSign_altNeg (l : List R) :
    l.firstMaxSign = l.altNeg.firstSign := by
  rw [firstMaxSign_def, ← map_sign_altNeg, firstSign_map_sign]

/-- Over a strict linearly ordered ring, `l.lastMaxSign` equals `l.altNeg.lastSign` up to the
parity sign `(-1) ^ (l.length - 1)`. -/
theorem lastMaxSign_eq_lastSign_altNeg (l : List R) :
    l.lastMaxSign =
      if (l.length - 1) % 2 = 0 then l.altNeg.lastSign else -l.altNeg.lastSign := by
  rw [lastMaxSign_def, firstMaxSign_def, map_reverse, altNeg_reverse]
  simp only [length_map]
  split_ifs with hp
  · rw [firstSign_reverse, ← map_sign_altNeg, ← firstSign_reverse, ← map_reverse,
      firstSign_map_sign, firstSign_reverse]
  · rw [firstSign_signType_map_neg, firstSign_reverse, ← map_sign_altNeg, ← firstSign_reverse,
      ← map_reverse, firstSign_map_sign, firstSign_reverse]

end PinkusDuality

/-! ### 3. `{±1}`-sign completions and uniqueness of endpoint maximizing signs -/

section SignCompletions

variable {R : Type*} [Zero R] [LinearOrder R]

/-- `s : List SignType` is a `{±1}`-sign completion of `l : List R` if `s` has the same length as
`l`, contains only nonzero signs (`±1`), and agrees with `SignType.sign` wherever `l` is nonzero. -/
def IsSignCompletion (l : List R) (s : List SignType) : Prop :=
  s.length = l.length ∧ (∀ σ ∈ s, σ ≠ 0) ∧
    ∀ (i : ℕ) (hl : i < l.length) (hs : i < s.length),
      l[i] ≠ 0 → s[i] = SignType.sign l[i]

/-- Definitional characterization of `List.IsSignCompletion`. -/
theorem isSignCompletion_def (l : List R) (s : List SignType) :
    l.IsSignCompletion s ↔
      s.length = l.length ∧ (∀ σ ∈ s, σ ≠ 0) ∧
        ∀ (i : ℕ) (hl : i < l.length) (hs : i < s.length),
          l[i] ≠ 0 → s[i] = SignType.sign l[i] := Iff.rfl

/-- Every `{±1}`-sign completion of `l` has the same length as `l`. -/
theorem IsSignCompletion.length_eq {l : List R} {s : List SignType}
    (hs : l.IsSignCompletion s) : s.length = l.length :=
  (isSignCompletion_def l s).mp hs |>.1

/-- Every entry of a `{±1}`-sign completion is nonzero. -/
theorem IsSignCompletion.ne_zero {l : List R} {s : List SignType}
    (hs : l.IsSignCompletion s) {σ : SignType} (hσ : σ ∈ s) : σ ≠ 0 :=
  (isSignCompletion_def l s).mp hs |>.2.1 σ hσ

/-- Every `{±1}`-sign completion agrees with `SignType.sign` at nonzero entries of `l`. -/
theorem IsSignCompletion.sign_eq {l : List R} {s : List SignType}
    (hs : l.IsSignCompletion s) (i : ℕ) (hl : i < l.length) (h : l[i] ≠ 0) :
    s[i]'(hs.length_eq ▸ hl) = SignType.sign l[i] :=
  (isSignCompletion_def l s).mp hs |>.2.2 i hl (hs.length_eq ▸ hl) h

/-- The only `{±1}`-sign completion of `[]` is `[]`. -/
@[simp, grind =]
theorem isSignCompletion_nil {s : List SignType} :
    ([] : List R).IsSignCompletion s ↔ s = [] := by
  rw [isSignCompletion_def]
  simp only [length_nil, length_eq_zero_iff, not_lt_zero, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by intro σ hσ; subst h; cases hσ⟩⟩

/-- No nonempty list admits the empty `{±1}`-sign completion `[]`. -/
@[simp, grind =]
theorem isSignCompletion_cons_nil (a : R) :
    (a :: ([] : List R)).IsSignCompletion [] ↔ False := by
  simp [IsSignCompletion]

/-- Cons-step characterization of `List.IsSignCompletion`. -/
@[simp, grind =]
theorem isSignCompletion_cons_cons {a : R} {l : List R} {σ : SignType} {s : List SignType} :
    (a :: l).IsSignCompletion (σ :: s) ↔
      σ ≠ 0 ∧ (a ≠ 0 → σ = SignType.sign a) ∧ l.IsSignCompletion s := by
  constructor
  · rintro ⟨hlen, hnz, hagree⟩
    refine ⟨hnz σ mem_cons_self, fun ha ↦ hagree 0 (by simp) (by simp) ha,
      Nat.succ.inj hlen, fun τ hτ ↦ hnz τ (mem_cons_of_mem σ hτ), fun i hl hs hi ↦ ?_⟩
    exact hagree (i + 1) (Nat.succ_lt_succ hl) (Nat.succ_lt_succ hs) hi
  · rintro ⟨hσ, ha, hlen, hnz, hagree⟩
    refine ⟨by simp [hlen], fun τ hτ ↦ ?_, fun i hl hs hi ↦ ?_⟩
    · rcases mem_cons.mp hτ with rfl | hτ'
      · exact hσ
      · exact hnz τ hτ'
    · rcases i with _ | i
      · exact ha hi
      · exact hagree i (Nat.lt_of_succ_lt_succ hl) (Nat.lt_of_succ_lt_succ hs) hi

/-- Reversing both lists preserves `List.IsSignCompletion`. -/
theorem IsSignCompletion.reverse {l : List R} {s : List SignType}
    (hs : l.IsSignCompletion s) : l.reverse.IsSignCompletion s.reverse := by
  refine ⟨by simp [hs.length_eq], fun σ hσ ↦ hs.ne_zero (mem_reverse.mp hσ), fun i hl hs' hi ↦ ?_⟩
  rw [getElem_reverse] at hi ⊢
  have hi' : l.length - 1 - i < l.length := by
    rw [length_reverse] at hl
    omega
  simpa [hs.length_eq] using hs.sign_eq (l.length - 1 - i) hi' (by simpa using hi)

/-- Concatenating two `{±1}`-sign completions gives a `{±1}`-sign completion. -/
theorem IsSignCompletion.append {l₁ l₂ : List R} {s₁ s₂ : List SignType}
    (h₁ : l₁.IsSignCompletion s₁) (h₂ : l₂.IsSignCompletion s₂) :
    (l₁ ++ l₂).IsSignCompletion (s₁ ++ s₂) := by
  induction l₁ generalizing s₁ with
  | nil =>
    rcases isSignCompletion_nil.mp h₁ with rfl
    simpa using h₂
  | cons a l ih =>
    cases s₁ with
    | nil => simp [IsSignCompletion] at h₁
    | cons σ s =>
      rw [isSignCompletion_cons_cons] at h₁
      rw [cons_append, cons_append, isSignCompletion_cons_cons]
      exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩

private lemma isSignCompletion_le_and_head {l : List R} {s : List SignType}
    (hs : l.IsSignCompletion s) (hl : ∃ a ∈ l, a ≠ 0) :
    s.signVariations ≤ l.maxSignVariations ∧
      (s.signVariations = l.maxSignVariations → s.head? = some l.firstMaxSign) := by
  induction l generalizing s with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hl
    cases hmem
  | cons a l ih =>
    cases s with
    | nil => simp [IsSignCompletion] at hs
    | cons σ s =>
      rw [isSignCompletion_cons_cons] at hs
      rcases hs with ⟨hσ, haσ, hs'⟩
      by_cases hl' : ∀ x ∈ l, x = 0
      · have ha : a ≠ 0 := by
          obtain ⟨x, hx, hne⟩ := hl
          rcases mem_cons.mp hx with rfl | hx'
          · exact hne
          · exact absurd (hl' x hx') hne
        have hσa : σ = SignType.sign a := haσ ha
        have hf0 : l.firstMaxSign = 0 := firstMaxSign_eq_zero_iff.mpr hl'
        have hmax : (a :: l).maxSignVariations = l.length := by
          rw [maxSignVariations_cons_of_ne_zero _ ha, hf0, mul_zero,
            maxSignVariations_eq_length_of_forall_eq_zero hl']
          simp
        have hsv : (σ :: s).signVariations ≤ l.length := by
          have h1 := signVariations_le_pred_length (σ :: s)
          rw [length_cons, hs'.length_eq, Nat.add_sub_cancel] at h1
          exact h1
        refine ⟨hmax ▸ hsv, fun _ ↦ ?_⟩
        simp [hσa, firstMaxSign_cons_of_ne_zero _ ha]
      · push Not at hl'
        obtain ⟨ih_le, ih_head⟩ := ih hs' hl'
        cases s with
        | nil =>
          obtain ⟨x, hx, _⟩ := hl'
          have := hs'.length_eq
          have hpos := length_pos_of_mem hx
          rw [length_nil] at this
          omega
        | cons τ s'' =>
          have hτ : τ ≠ 0 := hs'.ne_zero mem_cons_self
          have hsv_s : (σ :: τ :: s'').signVariations =
              (if σ * τ = -1 then 1 else 0) + (τ :: s'').signVariations := by
            rw [signVariations_cons, firstSign_cons_of_ne_zero _ hτ]
            have hss : SignType.sign σ = σ := by cases σ <;> rfl
            have hst : SignType.sign τ = τ := by cases τ <;> rfl
            rw [hss, hst]
          by_cases ha : a = 0
          · subst ha
            rw [maxSignVariations_zero_cons, firstMaxSign_zero_cons, hsv_s]
            have hle_sum : (if σ * τ = -1 then 1 else 0) + (τ :: s'').signVariations ≤
                1 + l.maxSignVariations := by
              have hb : (if σ * τ = -1 then (1 : ℕ) else 0) ≤ 1 := by split_ifs <;> omega
              omega
            refine ⟨hle_sum, fun heq ↦ ?_⟩
            have hmul : σ * τ = -1 := by
              by_contra hne
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at heq
              omega
            have heq' : (τ :: s'').signVariations = l.maxSignVariations := by
              simp only [hmul, ↓reduceIte] at heq
              omega
            have hτeq : τ = l.firstMaxSign := by
              have hh := ih_head heq'
              simpa using hh
            have hσeq : σ = -τ := by
              revert hσ hτ hmul
              cases σ <;> cases τ <;> decide
            simp [hσeq, hτeq]
          · have hσa : σ = SignType.sign a := haσ ha
            rw [maxSignVariations_cons_of_ne_zero _ ha, firstMaxSign_cons_of_ne_zero _ ha, hsv_s]
            refine ⟨?_, fun _ ↦ by simp [hσa]⟩
            by_cases heq' : (τ :: s'').signVariations = l.maxSignVariations
            · have hτeq : τ = l.firstMaxSign := by simpa using ih_head heq'
              rw [heq', hσa, hτeq]
            · have hlt : (τ :: s'').signVariations + 1 ≤ l.maxSignVariations := by omega
              have hb : (if σ * τ = -1 then (1 : ℕ) else 0) ≤ 1 := by split_ifs <;> omega
              omega

/-- Every `{±1}`-sign completion of `l` has at most `l.maxSignVariations` sign variations. -/
theorem IsSignCompletion.signVariations_le_maxSignVariations {l : List R} {s : List SignType}
    (hs : l.IsSignCompletion s) : s.signVariations ≤ l.maxSignVariations := by
  by_cases hl : ∀ a ∈ l, a = 0
  · rw [maxSignVariations_eq_length_of_forall_eq_zero hl]
    have h1 := signVariations_le_pred_length s
    rw [hs.length_eq] at h1
    omega
  · push Not at hl
    exact (isSignCompletion_le_and_head hs hl).1

/-- **Uniqueness of the first maximizing sign**: for a list `l` with a nonzero entry, every
`{±1}`-sign completion `s` achieving `s.signVariations = l.maxSignVariations` has leading sign
`l.firstMaxSign`. -/
theorem IsSignCompletion.headOption_eq_firstMaxSign {l : List R} {s : List SignType}
    (hs : l.IsSignCompletion s) (hl : ∃ a ∈ l, a ≠ 0)
    (hmax : s.signVariations = l.maxSignVariations) :
    s.head? = some l.firstMaxSign :=
  (isSignCompletion_le_and_head hs hl).2 hmax

/-- **Uniqueness of the last maximizing sign**: for a list `l` with a nonzero entry, every
`{±1}`-sign completion `s` achieving `s.signVariations = l.maxSignVariations` has trailing sign
`l.lastMaxSign`. -/
theorem IsSignCompletion.getLastOption_eq_lastMaxSign {l : List R} {s : List SignType}
    (hs : l.IsSignCompletion s) (hl : ∃ a ∈ l, a ≠ 0)
    (hmax : s.signVariations = l.maxSignVariations) :
    s.getLast? = some l.lastMaxSign := by
  have hl_rev : ∃ a ∈ l.reverse, a ≠ 0 := by simpa using hl
  have hmax_rev : s.reverse.signVariations = l.reverse.maxSignVariations := by
    rw [signVariations_reverse, maxSignVariations_reverse, hmax]
  rw [← head?_reverse, lastMaxSign_def]
  exact hs.reverse.headOption_eq_firstMaxSign hl_rev hmax_rev

/-- Unrolled form of `IsSignCompletion.headOption_eq_firstMaxSign` for any `{±1}`-list matching
nonzero signs of `l` and attaining `l.maxSignVariations`. -/
theorem headOption_eq_firstMaxSign_of_signVariations_eq_maxSignVariations
    {l : List R} {s : List SignType} (hl : ∃ a ∈ l, a ≠ 0)
    (hlen : s.length = l.length) (hnz : ∀ x ∈ s, x ≠ 0)
    (hagree : ∀ (i : ℕ) (hi : i < l.length),
      l[i] ≠ 0 → s[i]'(hlen ▸ hi) = SignType.sign l[i])
    (hmax : s.signVariations = l.maxSignVariations) :
    s.head? = some l.firstMaxSign :=
  IsSignCompletion.headOption_eq_firstMaxSign
    ⟨hlen, hnz, fun i hi _ h ↦ hagree i hi h⟩ hl hmax

/-- Unrolled form of `IsSignCompletion.getLastOption_eq_lastMaxSign` for any `{±1}`-list matching
nonzero signs of `l` and attaining `l.maxSignVariations`. -/
theorem getLastOption_eq_lastMaxSign_of_signVariations_eq_maxSignVariations
    {l : List R} {s : List SignType} (hl : ∃ a ∈ l, a ≠ 0)
    (hlen : s.length = l.length) (hnz : ∀ x ∈ s, x ≠ 0)
    (hagree : ∀ (i : ℕ) (hi : i < l.length),
      l[i] ≠ 0 → s[i]'(hlen ▸ hi) = SignType.sign l[i])
    (hmax : s.signVariations = l.maxSignVariations) :
    s.getLast? = some l.lastMaxSign :=
  IsSignCompletion.getLastOption_eq_lastMaxSign
    ⟨hlen, hnz, fun i hi _ h ↦ hagree i hi h⟩ hl hmax

private lemma signVariations_replicate_altNeg {σ : SignType} (hσ : σ ≠ 0) (k : ℕ) :
    (replicate (k + 1) σ).altNeg.signVariations = k := by
  induction k generalizing σ with
  | zero => simp
  | succ k ih =>
    have hneg : -σ ≠ 0 := by simpa using hσ
    have hsign_neg : SignType.sign (-σ) = -σ := by
      cases σ <;> rfl
    have hsv : ((replicate (k + 1) (-σ)).altNeg).firstSign = -σ := by
      cases k with
      | zero =>
        simp [firstSign_cons_of_ne_zero _ hneg, hsign_neg]
      | succ k' =>
        change ((-σ) :: (replicate (k' + 1) (-σ))).altNeg.firstSign = -σ
        rw [altNeg_cons, firstSign_cons_of_ne_zero _ hneg, hsign_neg]
    rw [replicate_succ, altNeg_cons]
    have hmap : (replicate (k + 1) σ).altNeg.map (- ·) = (replicate (k + 1) (-σ)).altNeg := by
      rw [← altNeg_map_neg, map_replicate]
    rw [hmap, signVariations_cons, hsv, ih hneg]
    have hmul : SignType.sign σ * (-σ) = -1 := by
      revert hσ
      cases σ <;> decide
    simp [hmul]
    omega

/-- **Existence of a maximizing `{±1}`-sign completion**: for any list `l` with at least one
nonzero entry, there exists a `{±1}`-sign completion `s` with
`s.signVariations = l.maxSignVariations`. -/
theorem exists_isSignCompletion_signVariations_eq_maxSignVariations {l : List R}
    (hl : ∃ a ∈ l, a ≠ 0) :
    ∃ s : List SignType, l.IsSignCompletion s ∧ s.signVariations = l.maxSignVariations := by
  induction l with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hl
    cases hmem
  | cons a l ih =>
    by_cases hl' : ∀ x ∈ l, x = 0
    · have ha : a ≠ 0 := by
        obtain ⟨x, hx, hne⟩ := hl
        rcases mem_cons.mp hx with rfl | hx'
        · exact hne
        · exact absurd (hl' x hx') hne
      have hsa : SignType.sign a ≠ 0 := by simpa [sign_eq_zero_iff] using ha
      let s := (replicate (l.length + 1) (SignType.sign a)).altNeg
      refine ⟨s, ?_, ?_⟩
      · refine ⟨by simp [s], fun τ hτ ↦ ?_, fun i hi _ hnz ↦ ?_⟩
        · obtain ⟨j, hj, rfl⟩ := getElem_of_mem hτ
          simp only [s, getElem_altNeg, getElem_replicate]
          split_ifs <;> simpa using hsa
        · rcases i with _ | i
          · simp [s]
          · have hi' : i < l.length := Nat.lt_of_succ_lt_succ hi
            exact absurd (hl' l[i] (getElem_mem hi')) hnz
      · have hf0 : l.firstMaxSign = 0 := firstMaxSign_eq_zero_iff.mpr hl'
        rw [maxSignVariations_cons_of_ne_zero _ ha, hf0, mul_zero,
          maxSignVariations_eq_length_of_forall_eq_zero hl']
        simpa [s] using signVariations_replicate_altNeg hsa l.length
    · push Not at hl'
      obtain ⟨s', hs', heq'⟩ := ih hl'
      have hhead := hs'.headOption_eq_firstMaxSign hl' heq'
      have hfne : l.firstMaxSign ≠ 0 := firstMaxSign_ne_zero_iff.mpr hl'
      cases s' with
      | nil => simp at hhead
      | cons τ s'' =>
        simp only [head?_cons, Option.some.injEq] at hhead
        subst hhead
        by_cases ha : a = 0
        · subst ha
          refine ⟨(-l.firstMaxSign) :: l.firstMaxSign :: s'', ?_, ?_⟩
          · rw [isSignCompletion_cons_cons]
            exact ⟨by simpa using hfne, fun h ↦ absurd rfl h, hs'⟩
          · rw [maxSignVariations_zero_cons, signVariations_cons,
              firstSign_cons_of_ne_zero _ hfne, heq']
            have hmul : SignType.sign (-l.firstMaxSign) * SignType.sign l.firstMaxSign = -1 := by
              revert hfne
              cases l.firstMaxSign <;> decide
            rw [hmul]
            simp
        · have hsa : SignType.sign a ≠ 0 := by simpa [sign_eq_zero_iff] using ha
          refine ⟨SignType.sign a :: l.firstMaxSign :: s'', ?_, ?_⟩
          · rw [isSignCompletion_cons_cons]
            exact ⟨hsa, fun _ ↦ rfl, hs'⟩
          · rw [maxSignVariations_cons_of_ne_zero _ ha, signVariations_cons,
              firstSign_cons_of_ne_zero _ hfne, heq']
            have hss : SignType.sign (SignType.sign a) = SignType.sign a := by
              cases SignType.sign a <;> rfl
            have hsf : SignType.sign l.firstMaxSign = l.firstMaxSign := by
              cases l.firstMaxSign <;> rfl
            rw [hss, hsf]

/-- For a nonzero list `l`, `k ≤ l.maxSignVariations` if and only if some `{±1}`-sign completion
of `l` has at least `k` sign variations. -/
theorem le_maxSignVariations_iff_exists_isSignCompletion {l : List R} {k : ℕ}
    (hl : ∃ a ∈ l, a ≠ 0) :
    k ≤ l.maxSignVariations ↔ ∃ s : List SignType, l.IsSignCompletion s ∧ k ≤ s.signVariations := by
  constructor
  · intro hk
    obtain ⟨s, hs, heq⟩ := exists_isSignCompletion_signVariations_eq_maxSignVariations hl
    exact ⟨s, hs, heq ▸ hk⟩
  · rintro ⟨s, hs, hk⟩
    exact hk.trans hs.signVariations_le_maxSignVariations

/-- For a nonzero list `l`, `l.maxSignVariations ≤ k` if and only if every `{±1}`-sign completion
of `l` has at most `k` sign variations. -/
theorem maxSignVariations_le_iff_forall_isSignCompletion {l : List R} {k : ℕ}
    (hl : ∃ a ∈ l, a ≠ 0) :
    l.maxSignVariations ≤ k ↔ ∀ s : List SignType, l.IsSignCompletion s → s.signVariations ≤ k := by
  constructor
  · intro hk s hs
    exact hs.signVariations_le_maxSignVariations.trans hk
  · intro h
    obtain ⟨s, hs, heq⟩ := exists_isSignCompletion_signVariations_eq_maxSignVariations hl
    exact heq ▸ h s hs

/-- **Supremum characterization**: for any list `l` with a nonzero entry, `l.maxSignVariations`
equals the supremum of `s.signVariations` over all `{±1}`-sign completions `s` of `l`. -/
theorem sSup_signVariations_isSignCompletion {l : List R} (hl : ∃ a ∈ l, a ≠ 0) :
    sSup {k : ℕ | ∃ s : List SignType, l.IsSignCompletion s ∧ s.signVariations = k} =
      l.maxSignVariations := by
  obtain ⟨s₀, hs₀, heq₀⟩ := exists_isSignCompletion_signVariations_eq_maxSignVariations hl
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨l.maxSignVariations, s₀, hs₀, heq₀⟩ ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact hs.signVariations_le_maxSignVariations
  · intro w hw
    exact ⟨l.maxSignVariations, ⟨s₀, hs₀, heq₀⟩, hw⟩

end SignCompletions


end List
