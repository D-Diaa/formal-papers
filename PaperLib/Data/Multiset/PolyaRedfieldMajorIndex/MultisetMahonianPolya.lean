module

public import PaperLib.Combinatorics.Enumerative.Mahonian.Foata
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import PaperLib.Combinatorics.Enumerative.CycleIndex.Polya

import PaperLib.Combinatorics.Enumerative.CycleIndex.Basic
import PaperLib.Combinatorics.Enumerative.Mahonian.Basic
import PaperLib.Combinatorics.Enumerative.MultisetWord
import PaperLib.Combinatorics.Words.Standardization
import PaperLib.GroupTheory.GroupAction.WeightedBurnside
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multiset Arrangements, MacMahon's $q$-Multinomial Theorem, Foata's Bijection, and Pólya–Redfield

This module unifies Mahonian combinatorics on multiset arrangements with Pólya–Redfield
orbit-content enumeration under finite group actions:

1. **Multiset arrangements & multiplicities**: `MultisetArrangement M` (with `Fintype` via
   `PaperLib.Multiset.words`), sorted multiplicity list `multisetMultiplicities M`, and
   `card_multisetArrangement_eq_countPerms`.
2. **MacMahon's $q$-multinomial theorem**: `multisetPerm_qMultinomial_card` decomposes
   `MultisetArrangement M` into binary position indicators and remaining arrangements, yielding
   the iterated `QAnalogue.qBinom` product along `multisetMultiplicities M` over any
   `[CommSemiring R]`, and `multisetPerm_qMultinomial_mul_prod_qFactorial` clears denominators to
   `QAnalogue.qFactorial q M.card`.
3. **Foata's multiset bijection**: `foataMultisetStep`, `foataMultisetWord`, and
   `foataMultisetEquiv M` extend Foata's transformation to arbitrary words (without `Nodup`),
   proving `macMahon_majorIndex_inversion_equidistributed` for generating functions and fibers.
4. **Pólya–Redfield multiset colorings**: `coloringContent` and `orbitColorContent` yield
   `polyaBurnside_multisetColoring_cycleIndex`, covering weighted sums, `MvPolynomial C ℚ`, and
   exact coefficient extraction.
5. **Witnesses**: verification on `{0, 0, 1, 2}`, separation of `foataMultisetWord` from
   `PaperLib.List.foataWord`, and cyclic `ZMod 4` necklace counting for `{0, 0, 1, 1}`.

All declarations in this module are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Data.Multiset

/-! ### 1. Multiset arrangements and canonical multiplicities -/

section MultisetArrangements

open scoped _root_.Nat

/-- The type of finite words (`List α`) whose underlying multiset equals `M : Multiset α`. -/
@[expose]
def MultisetArrangement {α : Type*} (M : Multiset α) : Type _ :=
  { w : List α // (w : Multiset α) = M }

/-- Extensionality for `MultisetArrangement`: two arrangements are equal iff their lists agree. -/
@[ext]
theorem MultisetArrangement.ext {α : Type*} {M : Multiset α}
    {w₁ w₂ : MultisetArrangement M} (h : w₁.1 = w₂.1) : w₁ = w₂ := Subtype.ext h

/-- Every arrangement realizing `M` has length `M.card`. -/
theorem multisetArrangement_length {α : Type*} {M : Multiset α} (w : MultisetArrangement M) :
    w.1.length = M.card := by rw [← Multiset.coe_card, w.2]

/-- Every arrangement realizing `M` contains each letter `a` exactly `M.count a` times. -/
theorem multisetArrangement_count {α : Type*} [DecidableEq α] {M : Multiset α}
    (w : MultisetArrangement M) (a : α) : w.1.count a = M.count a := by
  rw [← Multiset.coe_count, w.2]

/-- Letter membership in `w.1` matches membership in `M`. -/
theorem mem_multisetArrangement_iff {α : Type*} {M : Multiset α}
    (w : MultisetArrangement M) {a : α} : a ∈ w.1 ↔ a ∈ M := by rw [← Multiset.mem_coe, w.2]

/-- Every finite multiset admits at least one list arrangement. -/
theorem nonempty_multisetArrangement {α : Type*} (M : Multiset α) :
    Nonempty (MultisetArrangement M) := by classical
  refine ⟨⟨(Finset.univ : Finset M).toList.map (fun x : M ↦ (x : α)), ?_⟩⟩
  rw [← Multiset.map_coe, Finset.coe_toList]; exact Multiset.map_univ_coe M

private def arrangementEquivWords {α : Type*} [DecidableEq α] (M : Multiset α) :
    MultisetArrangement M ≃ PaperLib.Multiset.words M where
  toFun w := ⟨w.1, PaperLib.Multiset.mem_words.mpr w.2⟩
  invFun w := ⟨w.1, PaperLib.Multiset.mem_words.mp w.2⟩
  left_inv _ := rfl; right_inv _ := rfl

/-- Finiteness of `MultisetArrangement M` via `PaperLib.Multiset.words`. -/
theorem finite_multisetArrangement {α : Type*} (M : Multiset α) :
    Finite (MultisetArrangement M) := by classical
  exact Finite.of_equiv (PaperLib.Multiset.words M) (arrangementEquivWords M).symm

/-- Finite-type instance on `MultisetArrangement M` induced by `PaperLib.Multiset.words`. -/
noncomputable instance instFintypeMultisetArrangement {α : Type*} (M : Multiset α) :
    Fintype (MultisetArrangement M) := @Fintype.ofFinite _ (finite_multisetArrangement M)

private lemma card_multisetArrangement_eq_countPerms_aux {α : Type*} [DecidableEq α]
    (M : Multiset α) : Fintype.card (MultisetArrangement M) = M.countPerms := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (arrangementEquivWords M),
    Nat.card_eq_fintype_card, Fintype.card_coe, PaperLib.Multiset.card_words]

/-- The number of arrangements realizing `M` equals `M.card ! / ∏ x ∈ M.toFinset, (M.count x)!`. -/
theorem card_multisetArrangement_eq_countPerms {α : Type*} [DecidableEq α] (M : Multiset α) :
    Fintype.card (MultisetArrangement M) = M.card ! / ∏ x ∈ M.toFinset, (M.count x)! := by
  rw [card_multisetArrangement_eq_countPerms_aux, PaperLib.Multiset.countPerms_eq_factorial_div]

/-- Clearing the factorial denominator in `card_multisetArrangement_eq_countPerms`. -/
theorem card_multisetArrangement_mul_prod_factorial {α : Type*} [DecidableEq α] (M : Multiset α) :
    (∏ x ∈ M.toFinset, (M.count x)!) * Fintype.card (MultisetArrangement M) = M.card ! := by
  rw [card_multisetArrangement_eq_countPerms_aux, PaperLib.Multiset.prod_factorial_mul_countPerms]

/-- The empty multiset has a unique arrangement, giving cardinality `1`. -/
theorem card_multisetArrangement_zero {α : Type*} :
    Fintype.card (MultisetArrangement (0 : Multiset α)) = 1 := by classical
  exact (card_multisetArrangement_eq_countPerms_aux 0).trans Multiset.countPerms_zero

/-- A singleton multiset has cardinality `1` of arrangements. -/
theorem card_multisetArrangement_singleton {α : Type*} (a : α) :
    Fintype.card (MultisetArrangement ({a} : Multiset α)) = 1 := by classical
  rw [card_multisetArrangement_eq_countPerms]; simp

/-- A homogeneous multiset `Multiset.replicate n a` has a unique arrangement. -/
theorem card_multisetArrangement_replicate {α : Type*} (n : ℕ) (a : α) :
    Fintype.card (MultisetArrangement (Multiset.replicate n a)) = 1 := by classical
  refine Fintype.card_eq_one_iff.mpr
    ⟨⟨List.replicate n a, Multiset.coe_replicate n a⟩, fun w ↦ ?_⟩
  refine MultisetArrangement.ext (List.eq_replicate_iff.mpr
    ⟨by simpa using multisetArrangement_length w, fun x hx ↦ ?_⟩)
  exact Multiset.eq_of_mem_replicate ((mem_multisetArrangement_iff w).mp hx)

/-- Canonical list of multiplicities of `M : Multiset α`, ordered by `M.toFinset.sort (· ≤ ·)`. -/
def multisetMultiplicities {α : Type*} [LinearOrder α] (M : Multiset α) : List ℕ :=
  (M.toFinset.sort (· ≤ ·)).map M.count

/-- Definitional unfolding of `multisetMultiplicities`. -/
theorem multisetMultiplicities_def {α : Type*} [LinearOrder α] (M : Multiset α) :
    multisetMultiplicities M = (M.toFinset.sort (· ≤ ·)).map M.count := by rfl

/-- The multiplicity list of the empty multiset is `[]`. -/
@[simp, grind =]
theorem multisetMultiplicities_zero {α : Type*} [LinearOrder α] :
    multisetMultiplicities (0 : Multiset α) = [] := by simp [multisetMultiplicities_def]

/-- The multiplicity list of a singleton multiset `{a}` is `[1]`. -/
@[simp, grind =]
theorem multisetMultiplicities_singleton {α : Type*} [LinearOrder α] (a : α) :
    multisetMultiplicities ({a} : Multiset α) = [1] := by simp [multisetMultiplicities_def]

/-- The multiplicity list of `Multiset.replicate (n + 1) a` is `[n + 1]`. -/
theorem multisetMultiplicities_replicate_succ {α : Type*} [LinearOrder α] (n : ℕ) (a : α) :
    multisetMultiplicities (Multiset.replicate (n + 1) a) = [n + 1] := by
  rw [multisetMultiplicities_def, Multiset.toFinset_replicate,
    ite_eq_right (Nat.succ_ne_zero n)]; simp

private lemma toFinset_filter_ne {α : Type*} [DecidableEq α] (M : Multiset α) (a : α) :
    (M.filter (a ≠ ·)).toFinset = M.toFinset.erase a := by
  ext x; simp only [Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨hx, hne⟩ ↦ ⟨hne.symm, hx⟩, fun ⟨hne, hx⟩ ↦ ⟨hx, hne.symm⟩⟩

/-- Splitting `multisetMultiplicities M` at the minimum element `a` of `M`. -/
theorem multisetMultiplicities_eq_count_cons_filter_ne {α : Type*} [LinearOrder α]
    {M : Multiset α} (hM : M ≠ 0) :
    let a := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM)
    multisetMultiplicities M = M.count a :: multisetMultiplicities (M.filter (a ≠ ·)) := by
  intro a
  have ha_mem : a ∈ M.toFinset := Finset.min'_mem M.toFinset (Multiset.toFinset_nonempty.mpr hM)
  have hcons : M.toFinset = Finset.cons a (M.toFinset.erase a) (Finset.notMem_erase a _) := by
    rw [Finset.cons_eq_insert, Finset.insert_erase ha_mem]
  have hsort : M.toFinset.sort (· ≤ ·) = a :: (M.toFinset.erase a).sort (· ≤ ·) := by
    conv_lhs => rw [hcons]
    exact Finset.sort_cons (r := (· ≤ ·))
      (fun b hb ↦ Finset.min'_le M.toFinset b (Finset.mem_erase.mp hb).2) (Finset.notMem_erase a _)
  rw [multisetMultiplicities_def, multisetMultiplicities_def, hsort, List.map_cons,
    toFinset_filter_ne]
  exact congrArg (M.count a :: ·) (List.map_congr_left fun x hx ↦
    (Multiset.count_filter_of_pos (Finset.mem_erase.mp ((Finset.mem_sort _).mp hx)).1.symm).symm)

/-- The sum of `multisetMultiplicities M` equals `M.card`. -/
@[simp, grind =]
theorem sum_multisetMultiplicities {α : Type*} [LinearOrder α] (M : Multiset α) :
    (multisetMultiplicities M).sum = M.card := by
  have hcoe : ((M.toFinset.sort (· ≤ ·) : List α) : Multiset α) = M.toFinset.val := by
    rw [← Finset.coe_toList M.toFinset, Multiset.coe_eq_coe,
      List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (Finset.nodup_toList M.toFinset)]
    intro x; simp [Finset.mem_sort]
  rw [multisetMultiplicities_def, ← Multiset.sum_coe, ← Multiset.map_coe, hcoe]
  exact Multiset.toFinset_sum_count_eq M

end MultisetArrangements

/-! ### 2. MacMahon's $q$-multinomial generating function -/

section MacMahonQMultinomial

open scoped _root_.Nat

private def toBits {α : Type*} [DecidableEq α] (a : α) (l : List α) : List (Fin 2) :=
  l.map fun x ↦ if x = a then 0 else 1

private def dropVal {α : Type*} [DecidableEq α] (a : α) (l : List α) : List α :=
  l.filter fun x ↦ decide (a ≠ x)

private def mergeBitWord {α : Type*} (a : α) : List (Fin 2) → List α → List α
  | [], _ => []
  | 0 :: bs, u => a :: mergeBitWord a bs u
  | _ :: bs, [] => mergeBitWord a bs []
  | _ :: bs, x :: u => x :: mergeBitWord a bs u

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma toBits_cons_eq {α : Type*} [DecidableEq α] (a : α) (xs : List α) :
    toBits a (a :: xs) = 0 :: toBits a xs := by simp [toBits]

private lemma toBits_cons_ne {α : Type*} [DecidableEq α] {a x : α} (hxa : x ≠ a) (xs : List α) :
    toBits a (x :: xs) = 1 :: toBits a xs := by simp [toBits, hxa]

private lemma dropVal_cons_eq {α : Type*} [DecidableEq α] (a : α) (xs : List α) :
    dropVal a (a :: xs) = dropVal a xs := by simp [dropVal]

private lemma dropVal_cons_ne {α : Type*} [DecidableEq α] {a x : α} (hxa : x ≠ a) (xs : List α) :
    dropVal a (x :: xs) = x :: dropVal a xs := by simp [dropVal, Ne.symm hxa]

private lemma mergeBitWord_toBits_dropVal {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    mergeBitWord a (toBits a l) (dropVal a l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = a
    · subst hx; rw [toBits_cons_eq, dropVal_cons_eq, mergeBitWord, ih]
    · rw [toBits_cons_ne hx, dropVal_cons_ne hx]; exact congrArg (x :: ·) ih

private lemma toBits_mergeBitWord {α : Type*} [DecidableEq α] (a : α) :
    ∀ (bs : List (Fin 2)) (u : List α), bs.count 1 = u.length → a ∉ u →
      toBits a (mergeBitWord a bs u) = bs
  | [], u, hlen, _ => by
    simp only [List.count_nil] at hlen; rw [List.eq_nil_of_length_eq_zero hlen.symm]; rfl
  | b :: bs, u, hlen, hnot => by
    rcases fin_two_cases b with rfl | rfl
    · rw [mergeBitWord, toBits_cons_eq]
      exact congrArg (0 :: ·) (toBits_mergeBitWord a bs u (by simpa using hlen) hnot)
    · rcases u with _ | ⟨x, u'⟩
      · simp at hlen
      · have hxa : x ≠ a := fun h ↦ hnot (h ▸ List.mem_cons_self)
        change toBits a (x :: mergeBitWord a bs u') = 1 :: bs; rw [toBits_cons_ne hxa]
        exact congrArg (1 :: ·) (toBits_mergeBitWord a bs u' (by simpa using hlen)
          fun h ↦ hnot (List.mem_cons_of_mem x h))

private lemma dropVal_mergeBitWord {α : Type*} [DecidableEq α] (a : α) :
    ∀ (bs : List (Fin 2)) (u : List α), bs.count 1 = u.length → a ∉ u →
      dropVal a (mergeBitWord a bs u) = u
  | [], u, hlen, _ => by
    simp only [List.count_nil] at hlen; exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | b :: bs, u, hlen, hnot => by
    rcases fin_two_cases b with rfl | rfl
    · rw [mergeBitWord, dropVal_cons_eq]
      exact dropVal_mergeBitWord a bs u (by simpa using hlen) hnot
    · rcases u with _ | ⟨x, u'⟩
      · simp at hlen
      · have hxa : x ≠ a := fun h ↦ hnot (h ▸ List.mem_cons_self)
        change dropVal a (x :: mergeBitWord a bs u') = x :: u'; rw [dropVal_cons_ne hxa]
        exact congrArg (x :: ·) (dropVal_mergeBitWord a bs u' (by simpa using hlen)
          fun h ↦ hnot (List.mem_cons_of_mem x h))

private lemma perm_mergeBitWord {α : Type*} (a : α) :
    ∀ (bs : List (Fin 2)) (u : List α), bs.count 1 = u.length →
      (mergeBitWord a bs u).Perm (List.replicate (bs.count 0) a ++ u)
  | [], u, hlen => by
    simp only [List.count_nil] at hlen
    rw [List.eq_nil_of_length_eq_zero hlen.symm]; simp [mergeBitWord]
  | b :: bs, u, hlen => by
    rcases fin_two_cases b with rfl | rfl
    · have ih := perm_mergeBitWord a bs u (by simpa using hlen)
      rw [mergeBitWord, List.count_cons_self, List.replicate_succ', List.append_assoc]
      exact (ih.cons a).trans List.perm_middle.symm
    · rcases u with _ | ⟨x, u'⟩
      · simp at hlen
      · have ih := perm_mergeBitWord a bs u' (by simpa using hlen)
        rw [show (1 :: bs).count (0 : Fin 2) = bs.count 0 by simp]
        exact (ih.cons x).trans List.perm_middle.symm

private lemma countP_lt_zero_eq_zero (bs : List (Fin 2)) : bs.countP (· < (0 : Fin 2)) = 0 :=
  List.countP_eq_zero.mpr fun b _ hb ↦ absurd (of_decide_eq_true hb) (Fin.not_lt_zero b)

private lemma countP_lt_one_eq_count_zero (bs : List (Fin 2)) :
    bs.countP (· < (1 : Fin 2)) = bs.count 0 := by
  induction bs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.count_cons, ih]; rcases fin_two_cases x with rfl | rfl <;> simp

private lemma count_zero_add_count_one (bs : List (Fin 2)) :
    bs.count 0 + bs.count 1 = bs.length := by
  induction bs with
  | nil => simp
  | cons x xs ih => rcases fin_two_cases x with rfl | rfl <;> simp <;> omega

private lemma count_zero_toBits {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    (toBits a l).count 0 = l.count a := by
  induction l with
  | nil => simp [toBits]
  | cons x xs ih =>
    by_cases hx : x = a
    · subst hx; rw [toBits_cons_eq, List.count_cons_self, List.count_cons_self, ih]
    · rw [toBits_cons_ne hx, List.count_cons_of_ne (by decide), List.count_cons_of_ne hx, ih]

private lemma countP_lt_eq_count_add_dropVal {α : Type*} [LinearOrder α] {a x : α}
    (hax : a < x) (l : List α) (hle : ∀ y ∈ l, a ≤ y) :
    l.countP (· < x) = l.count a + (dropVal a l).countP (· < x) := by
  induction l with
  | nil => simp [dropVal]
  | cons y ys ih =>
    have ihys := ih fun z hz ↦ hle z (List.mem_cons_of_mem y hz)
    by_cases hya : y = a
    · subst hya
      rw [List.countP_cons, dropVal_cons_eq, List.count_cons_self,
        ite_eq_left (decide_eq_true hax)]; omega
    · rw [List.countP_cons, dropVal_cons_ne hya, List.countP_cons, List.count_cons,
        beq_false_of_ne hya]; simp [ihys]; omega

private lemma wordInvCount_eq_toBits_add_dropVal {α : Type*} [LinearOrder α] (a : α)
    (l : List α) (hle : ∀ x ∈ l, a ≤ x) :
    l.wordInvCount = (toBits a l).wordInvCount + (dropVal a l).wordInvCount := by
  induction l with
  | nil => simp [toBits, dropVal]
  | cons x xs ih =>
    have hx : a ≤ x := hle x List.mem_cons_self
    have hxs : ∀ y ∈ xs, a ≤ y := fun y hy ↦ hle y (List.mem_cons_of_mem x hy)
    have ihxs := ih hxs
    by_cases hxa : x = a
    · subst hxa
      have hc0 : xs.countP (· < x) = 0 := List.countP_eq_zero.mpr fun y hy hlt ↦
        absurd (of_decide_eq_true hlt) (not_lt.mpr (hxs y hy))
      rw [List.wordInvCount_cons, hc0, zero_add, toBits_cons_eq, dropVal_cons_eq,
        List.wordInvCount_cons, countP_lt_zero_eq_zero, zero_add, ihxs]
    · have hc := countP_lt_eq_count_add_dropVal (lt_of_le_of_ne hx (Ne.symm hxa)) xs hxs
      have hcb := (countP_lt_one_eq_count_zero (toBits a xs)).trans (count_zero_toBits a xs)
      rw [List.wordInvCount_cons, toBits_cons_ne hxa, dropVal_cons_ne hxa,
        List.wordInvCount_cons, List.wordInvCount_cons]; omega

@[instance_reducible]
private noncomputable def instFintypeMultisetBitList (n k : ℕ) :
    Fintype { bs : List (Fin 2) // bs.length = n ∧ bs.count 0 = k } :=
  @Fintype.ofFinite _ <| Finite.of_injective
    (fun b : { bs : List (Fin 2) // bs.length = n ∧ bs.count 0 = k } ↦
      fun i : Fin n ↦ b.1[i.1]'(b.2.1.symm ▸ i.2)) fun b₁ b₂ h ↦
    Subtype.ext (List.ext_getElem (b₁.2.1.trans b₂.2.1.symm) fun i hi₁ _ ↦
      congrFun h ⟨i, b₁.2.1 ▸ hi₁⟩)

attribute [local instance] instFintypeMultisetBitList

private def bitListSplitEquiv (n k : ℕ) :
    { bs : List (Fin 2) // bs.length = n + 1 ∧ bs.count 0 = k + 1 } ≃
      { bs : List (Fin 2) // bs.length = n ∧ bs.count 0 = k } ⊕
        { bs : List (Fin 2) // bs.length = n ∧ bs.count 0 = k + 1 } where
  toFun b := match hb : b.1 with
    | [] => False.elim (by have h := b.2.1; rw [hb] at h; simp at h)
    | x :: tl => if hx : x = 0 then Sum.inl ⟨tl, by have h := b.2.1; rw [hb] at h; simpa using h,
        by have h := b.2.2; rw [hb, hx] at h; simpa using h⟩
      else have h1 : x = 1 := (fin_two_cases x).resolve_left hx
        Sum.inr ⟨tl, by have h := b.2.1; rw [hb] at h; simpa using h,
          by have h := b.2.2; rw [hb, h1] at h; simpa using h⟩
  invFun
    | Sum.inl tl => ⟨0 :: tl.1, by simp [tl.2.1], by simp [tl.2.2]⟩
    | Sum.inr tl => ⟨1 :: tl.1, by simp [tl.2.1], by simp [tl.2.2]⟩
  left_inv b := Subtype.ext <| by
    rcases b with ⟨_ | ⟨x, tl⟩, hlen, _⟩
    · simp at hlen
    · rcases fin_two_cases x with rfl | rfl <;> simp
  right_inv s := by rcases s with tl | tl <;> simp

private lemma sum_pow_wordInvCount_bitList_eq_qBinom {R : Type*} [CommSemiring R]
    (q : R) (n k : ℕ) :
    ∑ b : { bs : List (Fin 2) // bs.length = n ∧ bs.count 0 = k }, q ^ b.1.wordInvCount =
      QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k'
    · rw [Finset.sum_eq_single_of_mem ⟨[], rfl, rfl⟩ (Finset.mem_univ _) fun b _ hb ↦
        absurd (Subtype.ext (List.eq_nil_of_length_eq_zero b.2.1)) hb,
        List.wordInvCount_nil, pow_zero, QAnalogue.qBinom_zero_right]
    · have : IsEmpty { bs : List (Fin 2) // bs.length = 0 ∧ bs.count 0 = k' + 1 } :=
        ⟨fun b ↦ by have h := b.2.2; rw [List.eq_nil_of_length_eq_zero b.2.1] at h; simp at h⟩
      rw [Fintype.sum_empty, QAnalogue.qBinom_zero_left_succ]
  | succ n ih =>
    rcases k with _ | k'
    · let ones : { bs : List (Fin 2) // bs.length = n + 1 ∧ bs.count 0 = 0 } :=
        ⟨List.replicate (n + 1) 1, List.length_replicate, by simp [List.count_replicate]⟩
      have huniq : ∀ b : { bs : List (Fin 2) // bs.length = n + 1 ∧ bs.count 0 = 0 },
          b = ones := fun b ↦ Subtype.ext (List.eq_replicate_iff.mpr ⟨b.2.1, fun x hx ↦
        (fin_two_cases x).resolve_left fun h0 ↦ by
          have hpos : 0 < b.1.count 0 := List.count_pos_iff.mpr (h0 ▸ hx)
          rw [b.2.2] at hpos; exact absurd hpos (by decide)⟩)
      have hinv : ones.1.wordInvCount = 0 := by
        rw [List.wordInvCount_eq_zero_iff]; exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      rw [Finset.sum_eq_single_of_mem ones (Finset.mem_univ _) fun b _ hb ↦ absurd (huniq b) hb,
        hinv, pow_zero, QAnalogue.qBinom_zero_right]
    · rw [Fintype.sum_equiv (bitListSplitEquiv n k') _
        (fun s ↦ q ^ ((bitListSplitEquiv n k').symm s).1.wordInvCount)
        (fun b ↦ by rw [(bitListSplitEquiv n k').symm_apply_apply]), Fintype.sum_sum_type]
      simp_rw [
        show ∀ tl : { bs : List (Fin 2) // bs.length = n ∧ bs.count 0 = k' },
            q ^ ((bitListSplitEquiv n k').symm (Sum.inl tl)).1.wordInvCount =
              q ^ tl.1.wordInvCount from fun tl ↦ by
          change q ^ (0 :: tl.1).wordInvCount = _
          rw [List.wordInvCount_cons, countP_lt_zero_eq_zero, zero_add],
        show ∀ tl : { bs : List (Fin 2) // bs.length = n ∧ bs.count 0 = k' + 1 },
            q ^ ((bitListSplitEquiv n k').symm (Sum.inr tl)).1.wordInvCount =
              q ^ (k' + 1) * q ^ tl.1.wordInvCount from fun tl ↦ by
          change q ^ (1 :: tl.1).wordInvCount = _
          rw [List.wordInvCount_cons, countP_lt_one_eq_count_zero, tl.2.2, pow_add],
        ← Finset.mul_sum, ih]
      rw [add_comm, QAnalogue.qBinom_succ_succ]

private lemma multiset_split_filter_ne {α : Type*} [DecidableEq α] (M : Multiset α) (a : α) :
    M = Multiset.replicate (M.count a) a + M.filter (a ≠ ·) := by
  ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  by_cases hx : x = a
  · subst hx; simp
  · rw [ite_eq_right (Ne.symm hx), ite_eq_left (Ne.symm hx), zero_add]

private lemma card_filter_ne_eq_sub {α : Type*} [DecidableEq α] (M : Multiset α) (a : α) :
    (M.filter (a ≠ ·)).card = M.card - M.count a := by
  have hsum : M.count a + (M.filter (a ≠ ·)).card = M.card := by
    conv_rhs => rw [multiset_split_filter_ne M a]; simp
  omega

private lemma count_one_bitList {α : Type*} [DecidableEq α] (M : Multiset α) (a : α)
    (b : { bs : List (Fin 2) // bs.length = M.card ∧ bs.count 0 = M.count a })
    (u : MultisetArrangement (M.filter (a ≠ ·))) : b.1.count 1 = u.1.length := by
  have hsum := count_zero_add_count_one b.1
  rw [b.2.1, b.2.2] at hsum
  rw [multisetArrangement_length u, card_filter_ne_eq_sub]; exact Nat.eq_sub_of_add_eq' hsum

private def minBitWordEquiv {α : Type*} [LinearOrder α] (M : Multiset α) (hM : M ≠ 0) :
    MultisetArrangement M ≃
      { bs : List (Fin 2) // bs.length = M.card ∧
          bs.count 0 = M.count (M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM)) } ×
        MultisetArrangement
          (M.filter (M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM) ≠ ·)) :=
  let a := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM)
  { toFun := fun w ↦
      (⟨toBits a w.1, by simp [toBits, multisetArrangement_length],
        by rw [count_zero_toBits, multisetArrangement_count]⟩,
       ⟨dropVal a w.1, by
        change ((w.1.filter fun x ↦ decide (a ≠ x) : List α) : Multiset α) = M.filter (a ≠ ·)
        rw [← Multiset.filter_coe, w.2]⟩)
    invFun := fun ⟨b, u⟩ ↦
      ⟨mergeBitWord a b.1 u.1, by
        rw [Multiset.coe_eq_coe.mpr (perm_mergeBitWord a b.1 u.1 (count_one_bitList M a b u))]
        change ((List.replicate (b.1.count 0) a : List α) : Multiset α) + (u.1 : Multiset α) = M
        rw [Multiset.coe_replicate, b.2.2, u.2]; exact (multiset_split_filter_ne M a).symm⟩
    left_inv := fun w ↦ MultisetArrangement.ext (mergeBitWord_toBits_dropVal a w.1)
    right_inv := fun ⟨b, u⟩ ↦ by
      have ha_not : a ∉ u.1 := fun hmem ↦
        (Multiset.mem_filter.mp ((mem_multisetArrangement_iff u).mp hmem)).2 rfl
      have hcnt := count_one_bitList M a b u
      exact Prod.ext (Subtype.ext (toBits_mergeBitWord a b.1 u.1 hcnt ha_not))
        (MultisetArrangement.ext (dropVal_mergeBitWord a b.1 u.1 hcnt ha_not)) }

private lemma wordInvCount_minBitWordEquiv {α : Type*} [LinearOrder α] (M : Multiset α)
    (hM : M ≠ 0) (w : MultisetArrangement M) :
    w.1.wordInvCount =
      (minBitWordEquiv M hM w).1.1.wordInvCount + (minBitWordEquiv M hM w).2.1.wordInvCount :=
  wordInvCount_eq_toBits_add_dropVal (M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM)) w.1
    fun x hx ↦ Finset.min'_le M.toFinset x
      (Multiset.mem_toFinset.mpr ((mem_multisetArrangement_iff w).mp hx))

private lemma prod_qBinom_congr {R : Type*} [CommSemiring R] (q : R) {L₁ L₂ : List ℕ}
    (h : L₁ = L₂) :
    (∏ i : Fin L₁.length, QAnalogue.qBinom q (L₁.drop i.1).sum L₁[i.1]) =
      ∏ i : Fin L₂.length, QAnalogue.qBinom q (L₂.drop i.1).sum L₂[i.1] := h ▸ rfl

private lemma prod_qBinom_nil {R : Type*} [CommSemiring R] (q : R) :
    (∏ i : Fin ([] : List ℕ).length,
        QAnalogue.qBinom q (([] : List ℕ).drop i.1).sum ([] : List ℕ)[i.1]) = 1 :=
  Fin.prod_univ_zero _

private lemma prod_qBinom_cons {R : Type*} [CommSemiring R] (q : R) (k : ℕ) (L : List ℕ) :
    (∏ i : Fin (k :: L).length, QAnalogue.qBinom q ((k :: L).drop i.1).sum (k :: L)[i.1]) =
      QAnalogue.qBinom q (k + L.sum) k *
        ∏ j : Fin L.length, QAnalogue.qBinom q (L.drop j.1).sum L[j.1] := by
  change (∏ i : Fin (L.length + 1), QAnalogue.qBinom q ((k :: L).drop i.1).sum (k :: L)[i.1]) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, List.drop_zero, List.sum_cons, List.getElem_cons_zero,
    Fin.val_succ, List.drop_succ_cons, List.getElem_cons_succ]

private lemma prod_qBinom_drop_mul_prod_qFactorial {R : Type*} [CommSemiring R]
    (q : R) (L : List ℕ) :
    (∏ i : Fin L.length, QAnalogue.qBinom q (L.drop i.1).sum L[i.1]) *
        (L.map (QAnalogue.qFactorial q)).prod =
      QAnalogue.qFactorial q L.sum := by
  induction L with
  | nil => simp
  | cons k L ih =>
    rw [prod_qBinom_cons, List.map_cons, List.prod_cons, List.sum_cons, mul_mul_mul_comm, ih]
    have h := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (Nat.le_add_right k L.sum)
    rwa [Nat.add_sub_cancel_left] at h

private lemma prod_map_qFactorial_multisetMultiplicities {α : Type*} [LinearOrder α]
    {R : Type*} [CommSemiring R] (q : R) (M : Multiset α) :
    ((multisetMultiplicities M).map (QAnalogue.qFactorial q)).prod =
      ∏ x ∈ M.toFinset, QAnalogue.qFactorial q (M.count x) := by
  have hcoe : ((M.toFinset.sort (· ≤ ·) : List α) : Multiset α) = M.toFinset.val := by
    rw [← Finset.coe_toList M.toFinset, Multiset.coe_eq_coe,
      List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (Finset.nodup_toList M.toFinset)]
    intro x; simp [Finset.mem_sort]
  rw [multisetMultiplicities_def, List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe,
    hcoe, Function.comp_def, ← Finset.prod_eq_multiset_prod]

/-- **MacMahon's $q$-multinomial generating function theorem**: over any commutative semiring `R`,
$\sum_w q^{\mathrm{inv}(w)}$ equals the iterated `QAnalogue.qBinom` product along
`multisetMultiplicities M`. -/
theorem multisetPerm_qMultinomial_card {α : Type*} [LinearOrder α] {R : Type*}
    [CommSemiring R] (q : R) (M : Multiset α) :
    ∑ w : MultisetArrangement M, q ^ w.1.wordInvCount =
      ∏ i : Fin (multisetMultiplicities M).length,
        QAnalogue.qBinom q ((multisetMultiplicities M).drop i.1).sum
          (multisetMultiplicities M)[i.1] := by
  induction hn : M.card using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    rcases eq_or_ne M 0 with rfl | hM
    · have hzero (w : MultisetArrangement (0 : Multiset α)) : w.1 = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using multisetArrangement_length w)
      rw [Finset.sum_eq_single ⟨[], Multiset.coe_nil⟩
        (fun w _ hw ↦ absurd (Subtype.ext (hzero w)) hw) (fun h ↦ absurd (Finset.mem_univ _) h),
        prod_qBinom_congr q multisetMultiplicities_zero, prod_qBinom_nil]; simp
    · let a := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM)
      let M' := M.filter (a ≠ ·)
      have hpos : 0 < M.count a := Multiset.count_pos.mpr
        (Multiset.mem_toFinset.mp (Finset.min'_mem M.toFinset (Multiset.toFinset_nonempty.mpr hM)))
      have hcard_eq : M.card = M.count a + M'.card := by
        rw [card_filter_ne_eq_sub M a]
        exact (Nat.add_sub_cancel' (Multiset.count_le_card a M)).symm
      rw [← (minBitWordEquiv M hM).symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [fun b u ↦ by
        have heq := wordInvCount_minBitWordEquiv M hM ((minBitWordEquiv M hM).symm (b, u))
        rw [(minBitWordEquiv M hM).apply_symm_apply (b, u)] at heq
        exact congrArg (q ^ ·) heq |>.trans (pow_add q _ _), ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_pow_wordInvCount_bitList_eq_qBinom, ih M'.card (by omega) M' rfl,
        prod_qBinom_congr q (multisetMultiplicities_eq_count_cons_filter_ne hM), prod_qBinom_cons,
        sum_multisetMultiplicities, ← hcard_eq]

/-- Clearing the `q`-factorial denominators in `multisetPerm_qMultinomial_card`:
`(∑ w : MultisetArrangement M, q ^ w.1.wordInvCount) * ∏ x ∈ M.toFinset, qFactorial q (M.count x)`
equals `QAnalogue.qFactorial q M.card`. -/
theorem multisetPerm_qMultinomial_mul_prod_qFactorial {α : Type*} [LinearOrder α] {R : Type*}
    [CommSemiring R] (q : R) (M : Multiset α) :
    (∑ w : MultisetArrangement M, q ^ w.1.wordInvCount) *
        ∏ x ∈ M.toFinset, QAnalogue.qFactorial q (M.count x) =
      QAnalogue.qFactorial q M.card := by
  rw [multisetPerm_qMultinomial_card, ← prod_map_qFactorial_multisetMultiplicities,
    prod_qBinom_drop_mul_prod_qFactorial, sum_multisetMultiplicities]

/-- Specialization of `multisetPerm_qMultinomial_card` at `q = 1`. -/
theorem card_multisetArrangement_eq_qMultinom_one {α : Type*} [LinearOrder α] {R : Type*}
    [CommSemiring R] (M : Multiset α) :
    (Fintype.card (MultisetArrangement M) : R) =
      ∏ i : Fin (multisetMultiplicities M).length,
        QAnalogue.qBinom (1 : R) ((multisetMultiplicities M).drop i.1).sum
          (multisetMultiplicities M)[i.1] := by
  simpa using multisetPerm_qMultinomial_card (1 : R) M

/-- At `q = 1`, the `QAnalogue.qBinom` product along `multisetMultiplicities M` equals the
multinomial permutation count `M.card ! / ∏ x ∈ M.toFinset, (M.count x)!`. -/
theorem qMultinom_one_multisetMultiplicities_eq_countPerms {α : Type*} [LinearOrder α]
    (M : Multiset α) :
    (∏ i : Fin (multisetMultiplicities M).length,
        QAnalogue.qBinom (1 : ℕ) ((multisetMultiplicities M).drop i.1).sum
          (multisetMultiplicities M)[i.1]) =
      M.card ! / ∏ x ∈ M.toFinset, (M.count x)! := by
  rw [← card_multisetArrangement_eq_qMultinom_one (R := ℕ) M, Nat.cast_id,
    card_multisetArrangement_eq_countPerms]

/-- Specialization of `multisetPerm_qMultinomial_card` to permutations of `Fin n`. -/
theorem multisetPerm_qMultinomial_finRange {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    ∑ w : MultisetArrangement (List.finRange n : Multiset (Fin n)), q ^ w.1.wordInvCount =
      ∑ σ : Equiv.Perm (Fin n), q ^ PaperLib.Equiv.Perm.invCount σ := by
  have heq : multisetMultiplicities (List.finRange n : Multiset (Fin n)) = List.replicate n 1 := by
    have hfin : (List.finRange n : Multiset (Fin n)).toFinset = Finset.univ := by ext i; simp
    have hperm : ((Finset.univ : Finset (Fin n)).sort (· ≤ ·)).Perm (List.finRange n) := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_finRange n)]
      intro x; simp [Finset.mem_sort]
    have hsort := hperm.eq_of_pairwise' ((Finset.univ : Finset (Fin n)).pairwise_sort (· ≤ ·))
      ((List.pairwise_lt_finRange n).imp fun h ↦ h.le)
    rw [multisetMultiplicities_def, hfin, hsort]
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp [Multiset.coe_count, List.count_finRange]
  have hq : ∀ m : ℕ,
      (∏ i : Fin (List.replicate m 1).length,
          QAnalogue.qBinom q ((List.replicate m 1).drop i.1).sum (List.replicate m 1)[i.1]) =
        QAnalogue.qFactorial q m := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      rw [prod_qBinom_congr q (List.replicate_succ (a := (1 : ℕ)) (n := k)), prod_qBinom_cons, ih,
        List.sum_replicate, smul_eq_mul, mul_one, add_comm, QAnalogue.qBinom_one_right,
        QAnalogue.qFactorial_succ, mul_comm]
  rw [multisetPerm_qMultinomial_card, prod_qBinom_congr q heq, hq n,
    PaperLib.Equiv.Perm.sum_pow_invCount_eq_qFactorial]

end MacMahonQMultinomial

/-! ### 3. Foata's multiset bijection and MacMahon equidistribution -/

section FoataMultiset

/-- One step $u \triangleleft_{\mathrm{ms}} x$ of Foata's second fundamental transformation
for arbitrary words (without duplicate-freeness): when `u.getLast hu ≤ x`, uses the non-strict
predicate `fun y ↦ decide (y ≤ x)` so the final entry of `u` always satisfies the predicate. -/
def foataMultisetStep {α : Type*} [LinearOrder α] (u : List α) (x : α) : List α :=
  if hu : u = [] then [x]
  else if x < u.getLast hu then PaperLib.List.foataAux (fun y ↦ decide (x < y)) u ++ [x]
  else PaperLib.List.foataAux (fun y ↦ decide (y ≤ x)) u ++ [x]

/-- Definitional unfolding of `foataMultisetStep`. -/
theorem foataMultisetStep_def {α : Type*} [LinearOrder α] (u : List α) (x : α) :
    foataMultisetStep u x =
      if hu : u = [] then [x]
      else if x < u.getLast hu then PaperLib.List.foataAux (fun y ↦ decide (x < y)) u ++ [x]
      else PaperLib.List.foataAux (fun y ↦ decide (y ≤ x)) u ++ [x] := by rfl

/-- `foataMultisetStep` on the empty list returns `[x]`. -/
@[simp, grind =]
theorem foataMultisetStep_nil {α : Type*} [LinearOrder α] (x : α) :
    foataMultisetStep ([] : List α) x = [x] := by rfl

/-- `foataMultisetStep u x` is always nonempty. -/
theorem foataMultisetStep_ne_nil {α : Type*} [LinearOrder α] (u : List α) (x : α) :
    foataMultisetStep u x ≠ [] := by rw [foataMultisetStep_def]; split_ifs <;> simp

/-- `foataMultisetStep u x` is a permutation of `u ++ [x]`. -/
theorem perm_foataMultisetStep {α : Type*} [LinearOrder α] (u : List α) (x : α) :
    (foataMultisetStep u x).Perm (u ++ [x]) := by
  rw [foataMultisetStep_def]; split_ifs with hu
  · subst hu; exact List.Perm.refl [x]
  · exact (PaperLib.List.perm_foataAux _ u).append_right [x]
  · exact (PaperLib.List.perm_foataAux _ u).append_right [x]

/-- The final element of `foataMultisetStep u x` is always `x`. -/
@[simp, grind =]
theorem getLast_foataMultisetStep {α : Type*} [LinearOrder α] (u : List α) (x : α) :
    (foataMultisetStep u x).getLast (foataMultisetStep_ne_nil u x) = x := by
  apply Option.some.inj; rw [← List.getLast?_eq_some_getLast, foataMultisetStep_def]
  split_ifs <;> simp

/-- Foata's second fundamental transformation on arbitrary words (with repeated letters allowed),
folding `foataMultisetStep` from left to right. -/
def foataMultisetWord {α : Type*} [LinearOrder α] (l : List α) : List α :=
  l.foldl foataMultisetStep []

/-- Definitional unfolding of `foataMultisetWord`. -/
theorem foataMultisetWord_def {α : Type*} [LinearOrder α] (l : List α) :
    foataMultisetWord l = l.foldl foataMultisetStep [] := by rfl

/-- `foataMultisetWord [] = []`. -/
@[simp, grind =]
theorem foataMultisetWord_nil {α : Type*} [LinearOrder α] :
    foataMultisetWord ([] : List α) = [] := by rfl

/-- `foataMultisetWord [a] = [a]`. -/
@[simp, grind =]
theorem foataMultisetWord_singleton {α : Type*} [LinearOrder α] (a : α) :
    foataMultisetWord [a] = [a] := by rfl

/-- Right-append recurrence for `foataMultisetWord`. -/
@[simp, grind =]
theorem foataMultisetWord_concat {α : Type*} [LinearOrder α] (l : List α) (x : α) :
    foataMultisetWord (l ++ [x]) = foataMultisetStep (foataMultisetWord l) x := by
  rw [foataMultisetWord_def, foataMultisetWord_def, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- `foataMultisetWord l` is a permutation of `l` for every list `l`. -/
theorem perm_foataMultisetWord {α : Type*} [LinearOrder α] (l : List α) :
    (foataMultisetWord l).Perm l := by
  induction l using List.reverseRecOn with
  | nil => exact List.Perm.nil
  | append_singleton w x ih =>
    rw [foataMultisetWord_concat]
    exact (perm_foataMultisetStep (foataMultisetWord w) x).trans (ih.append_right [x])

/-- `foataMultisetWord` preserves word length. -/
@[simp, grind =]
theorem length_foataMultisetWord {α : Type*} [LinearOrder α] (l : List α) :
    (foataMultisetWord l).length = l.length := (perm_foataMultisetWord l).length_eq

/-- `foataMultisetWord` preserves letter membership. -/
@[simp, grind =]
theorem mem_foataMultisetWord {α : Type*} [LinearOrder α] {l : List α} {x : α} :
    x ∈ foataMultisetWord l ↔ x ∈ l := (perm_foataMultisetWord l).mem_iff

/-- `foataMultisetWord` preserves letter multiplicities. -/
@[simp, grind =]
theorem count_foataMultisetWord {α : Type*} [LinearOrder α] (l : List α) (x : α) :
    (foataMultisetWord l).count x = l.count x := (perm_foataMultisetWord l).count_eq x

/-- `foataMultisetWord l = []` iff `l = []`. -/
@[simp, grind =]
theorem foataMultisetWord_eq_nil_iff {α : Type*} [LinearOrder α] {l : List α} :
    foataMultisetWord l = [] ↔ l = [] := by
  rw [← List.length_eq_zero_iff, length_foataMultisetWord, List.length_eq_zero_iff]

/-- On any nonempty list `l`, `foataMultisetWord l` preserves the final entry. -/
theorem getLast_foataMultisetWord {α : Type*} [LinearOrder α] {l : List α} (hl : l ≠ []) :
    (foataMultisetWord l).getLast (mt foataMultisetWord_eq_nil_iff.mp hl) = l.getLast hl := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton _ _ _ => simp

private lemma wordInvCount_swap_head {α : Type*} [LinearOrder α] {a c : α} (w : List α) :
    (c :: a :: w).wordInvCount + (if c < a then 1 else 0) =
      (a :: c :: w).wordInvCount + (if a < c then 1 else 0) := by
  rw [List.wordInvCount_cons, List.wordInvCount_cons, List.wordInvCount_cons,
    List.wordInvCount_cons, List.countP_cons, List.countP_cons]
  by_cases hac : a < c <;> by_cases hca : c < a
  · exact absurd hac (not_lt.mpr hca.le)
  all_goals simp only [hac, hca, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private lemma wordInvCount_concat {α : Type*} [LinearOrder α] (l : List α) (x : α) :
    (l ++ [x]).wordInvCount = l.wordInvCount + l.countP (fun y ↦ decide (x < y)) := by
  rw [List.wordInvCount_append, List.wordInvCount_singleton, add_zero]
  congr 1; induction l with
  | nil => simp
  | cons a u ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons, List.countP_cons, List.countP_nil,
      zero_add]
    by_cases hxa : x < a <;>
      simp only [hxa, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma wordInvCount_foataAux_le_add {α : Type*} [LinearOrder α] (x : α) :
    ∀ {u : List α} (hu : u ≠ []), u.getLast hu ≤ x →
      (PaperLib.List.foataAux (fun y ↦ decide (y ≤ x)) u).wordInvCount +
        (u.filter (fun y ↦ decide (x < y))).length = u.wordInvCount
  | [], hu, _ => absurd rfl hu
  | [b], _, hlast => by simp [not_lt.mpr (by simpa using hlast)]
  | a :: b :: u, _, hlast => by
    let p : α → Bool := fun y ↦ decide (y ≤ x)
    have ht : b :: u ≠ [] := List.cons_ne_nil b u
    have hlast' : (b :: u).getLast ht ≤ x := by simpa [List.getLast_cons ht] using hlast
    have ih := wordInvCount_foataAux_le_add x ht hlast'
    obtain ⟨c, w, hcw, hpc⟩ :=
      PaperLib.List.exists_cons_foataAux_of_getLast (p := p) ht (decide_eq_true hlast')
    have hp : (c :: w).Perm (b :: u) := hcw ▸ PaperLib.List.perm_foataAux p (b :: u)
    have hinv_acw : (a :: c :: w).wordInvCount =
        (b :: u).countP (· < a) + (c :: w).wordInvCount := by
      rw [List.wordInvCount_cons, hp.countP_eq]
    have hinv_abu := List.wordInvCount_cons a (b :: u)
    have hcons : PaperLib.List.foataAux p (a :: b :: u) =
        if p a then a :: c :: w else c :: a :: w := by
      change (match PaperLib.List.foataAux p (b :: u) with
        | [] => [a] | c' :: w' => if p a then a :: c' :: w' else c' :: a :: w') = _; rw [hcw]
    change (PaperLib.List.foataAux p (a :: b :: u)).wordInvCount + _ = _
    rw [hcons]; rw [hcw] at ih
    by_cases hax : a ≤ x
    · rw [ite_eq_left (decide_eq_true hax), List.filter_cons,
        ite_eq_right (by simp [not_lt.mpr hax]), hinv_acw, hinv_abu]; omega
    · have hca : c < a := (of_decide_eq_true hpc).trans_lt (lt_of_not_ge hax)
      have hswap := wordInvCount_swap_head (a := a) (c := c) w
      rw [ite_eq_left hca, ite_eq_right (not_lt.mpr hca.le), add_zero] at hswap
      rw [ite_eq_right (by simp [p, hax]), List.filter_cons,
        ite_eq_left (by simp [lt_of_not_ge hax]), List.length_cons, hinv_abu]; omega

private lemma wordInvCount_foataAux_gt_multiset {α : Type*} [LinearOrder α] (x : α) :
    ∀ {u : List α} (hu : u ≠ []), x < u.getLast hu →
      (PaperLib.List.foataAux (fun y ↦ decide (x < y)) u).wordInvCount =
        u.wordInvCount + (u.filter (fun y ↦ decide (y ≤ x))).length
  | [], hu, _ => absurd rfl hu
  | [b], _, hlast => by simp [not_le.mpr (by simpa using hlast)]
  | a :: b :: u, _, hlast => by
    let p : α → Bool := fun y ↦ decide (x < y)
    have ht : b :: u ≠ [] := List.cons_ne_nil b u
    have hlast' : x < (b :: u).getLast ht := by simpa [List.getLast_cons ht] using hlast
    have ih := wordInvCount_foataAux_gt_multiset x ht hlast'
    obtain ⟨c, w, hcw, hpc⟩ :=
      PaperLib.List.exists_cons_foataAux_of_getLast (p := p) ht (decide_eq_true hlast')
    have hp : (c :: w).Perm (b :: u) := hcw ▸ PaperLib.List.perm_foataAux p (b :: u)
    have hinv_acw : (a :: c :: w).wordInvCount =
        (b :: u).countP (· < a) + (c :: w).wordInvCount := by
      rw [List.wordInvCount_cons, hp.countP_eq]
    have hinv_abu := List.wordInvCount_cons a (b :: u)
    have hcons : PaperLib.List.foataAux p (a :: b :: u) =
        if p a then a :: c :: w else c :: a :: w := by
      change (match PaperLib.List.foataAux p (b :: u) with
        | [] => [a] | c' :: w' => if p a then a :: c' :: w' else c' :: a :: w') = _; rw [hcw]
    change (PaperLib.List.foataAux p (a :: b :: u)).wordInvCount = _
    rw [hcons]; rw [hcw] at ih
    by_cases hxa : x < a
    · rw [ite_eq_left (decide_eq_true hxa), List.filter_cons,
        ite_eq_right (by simp [not_le.mpr hxa]), hinv_acw, hinv_abu]; omega
    · have hax : a ≤ x := not_lt.mp hxa
      have hac : a < c := hax.trans_lt (of_decide_eq_true hpc)
      have hswap := wordInvCount_swap_head (a := a) (c := c) w
      rw [ite_eq_right (not_lt.mpr hac.le), ite_eq_left hac, add_zero] at hswap
      rw [ite_eq_right (by simp [p, hxa]), List.filter_cons, ite_eq_left (by simp [hax]),
        List.length_cons, hswap, hinv_acw, hinv_abu]; omega

private lemma filter_le_add_filter_gt {α : Type*} [LinearOrder α] (u : List α) (x : α) :
    (u.filter (fun y ↦ decide (y ≤ x))).length +
      (u.filter (fun y ↦ decide (x < y))).length = u.length := by
  induction u with
  | nil => simp
  | cons a t ih => by_cases hax : a ≤ x <;> simp [hax, not_lt.mpr, lt_of_not_ge] <;> omega

/-- **Unconditional multiset Foata theorem**:
`(foataMultisetWord l).wordInvCount = PaperLib.List.wordMajorIndex l` for every list `l : List α`
(without duplicate-freeness). -/
theorem wordInvCount_foataMultisetWord {α : Type*} [LinearOrder α] (l : List α) :
    (foataMultisetWord l).wordInvCount = PaperLib.List.wordMajorIndex l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [foataMultisetWord_concat, PaperLib.List.wordMajorIndex_concat]
    rcases eq_or_ne w [] with rfl | hwnil
    · simp
    · have hunil : foataMultisetWord w ≠ [] := mt foataMultisetWord_eq_nil_iff.mp hwnil
      rw [dite_eq_right hwnil, foataMultisetStep_def, dite_eq_right hunil,
        ← getLast_foataMultisetWord hwnil, ← ih, ← length_foataMultisetWord w]
      by_cases hlt : x < (foataMultisetWord w).getLast hunil
      · rw [ite_eq_left hlt, ite_eq_left hlt, wordInvCount_concat,
          (PaperLib.List.perm_foataAux _ _).countP_eq, List.countP_eq_length_filter,
          wordInvCount_foataAux_gt_multiset x hunil hlt, add_assoc, filter_le_add_filter_gt]
      · rw [ite_eq_right hlt, ite_eq_right hlt, add_zero, wordInvCount_concat,
          (PaperLib.List.perm_foataAux _ _).countP_eq, List.countP_eq_length_filter,
          wordInvCount_foataAux_le_add x hunil (not_lt.mp hlt)]

private lemma foataAux_gt_ne_foataAux_le {α : Type*} [LinearOrder α] {u₁ u₂ : List α} {x : α}
    (hu₁ : u₁ ≠ []) (hu₂ : u₂ ≠ []) (hlt₁ : x < u₁.getLast hu₁) (hle₂ : u₂.getLast hu₂ ≤ x) :
    PaperLib.List.foataAux (fun y ↦ decide (x < y)) u₁ ≠
      PaperLib.List.foataAux (fun y ↦ decide (y ≤ x)) u₂ := by
  intro heq
  obtain ⟨c₁, _, hcw₁, hpc₁⟩ := PaperLib.List.exists_cons_foataAux_of_getLast
    (p := fun y ↦ decide (x < y)) hu₁ (decide_eq_true hlt₁)
  obtain ⟨c₂, _, hcw₂, hpc₂⟩ := PaperLib.List.exists_cons_foataAux_of_getLast
    (p := fun y ↦ decide (y ≤ x)) hu₂ (decide_eq_true hle₂)
  rw [hcw₁, hcw₂, List.cons.injEq] at heq
  exact not_lt_of_ge (heq.1 ▸ of_decide_eq_true hpc₂) (of_decide_eq_true hpc₁)

private lemma foataMultisetStep_injective {α : Type*} [LinearOrder α] {u₁ u₂ : List α} {x : α}
    (heq : foataMultisetStep u₁ x = foataMultisetStep u₂ x) : u₁ = u₂ := by
  have hlen (u : List α) : (foataMultisetStep u x).length = u.length + 1 := by
    rw [(perm_foataMultisetStep u x).length_eq, List.length_append, List.length_singleton]
  rcases eq_or_ne u₁ [] with rfl | hu₁
  · exact (List.length_eq_zero_iff.mp (Nat.succ.inj ((hlen []).symm.trans
      ((congrArg List.length heq).trans (hlen u₂)))).symm).symm
  · rcases eq_or_ne u₂ [] with rfl | hu₂
    · exact absurd (Nat.succ.inj ((hlen u₁).symm.trans
        ((congrArg List.length heq).trans (hlen [])))) (List.length_pos_iff.mpr hu₁).ne'
    · rw [foataMultisetStep_def, dite_eq_right hu₁, foataMultisetStep_def, dite_eq_right hu₂] at heq
      by_cases hlt₁ : x < u₁.getLast hu₁ <;> by_cases hlt₂ : x < u₂.getLast hu₂
      · rw [ite_eq_left hlt₁, ite_eq_left hlt₂, List.append_cancel_right_eq] at heq
        exact PaperLib.List.foataAux_injective_of_getLast hu₁ hu₂ (decide_eq_true hlt₁)
          (decide_eq_true hlt₂) heq
      · rw [ite_eq_left hlt₁, ite_eq_right hlt₂, List.append_cancel_right_eq] at heq
        exact absurd heq (foataAux_gt_ne_foataAux_le hu₁ hu₂ hlt₁ (not_lt.mp hlt₂))
      · rw [ite_eq_right hlt₁, ite_eq_left hlt₂, List.append_cancel_right_eq] at heq
        exact absurd heq.symm (foataAux_gt_ne_foataAux_le hu₂ hu₁ hlt₂ (not_lt.mp hlt₁))
      · rw [ite_eq_right hlt₁, ite_eq_right hlt₂, List.append_cancel_right_eq] at heq
        exact PaperLib.List.foataAux_injective_of_getLast hu₁ hu₂
          (decide_eq_true (not_lt.mp hlt₁)) (decide_eq_true (not_lt.mp hlt₂)) heq

/-- **Unconditional injectivity of `foataMultisetWord`** on arbitrary lists `l₁, l₂ : List α`. -/
theorem foataMultisetWord_injective {α : Type*} [LinearOrder α] :
    Function.Injective (foataMultisetWord (α := α)) := by
  intro l₁; induction l₁ using List.reverseRecOn with
  | nil => intro l₂ heq; exact (foataMultisetWord_eq_nil_iff.mp heq.symm).symm
  | append_singleton w₁ x₁ ih =>
    intro l₂ heq; induction l₂ using List.reverseRecOn with
    | nil =>
      exact absurd (foataMultisetWord_eq_nil_iff.mp heq)
        (List.append_ne_nil_of_right_ne_nil w₁ (List.cons_ne_nil x₁ []))
    | append_singleton w₂ x₂ _ =>
      have hx : x₁ = x₂ := by
        simpa only [foataMultisetWord_concat, List.getLast?_eq_some_getLast
          (foataMultisetStep_ne_nil _ _), getLast_foataMultisetStep, Option.some.injEq] using
          congrArg (fun l ↦ l.getLast?) heq
      subst hx; rw [foataMultisetWord_concat, foataMultisetWord_concat] at heq
      rw [ih (foataMultisetStep_injective heq)]

private def foataMultisetFun {α : Type*} [LinearOrder α] (M : Multiset α) :
    MultisetArrangement M → MultisetArrangement M :=
  fun w ↦ ⟨foataMultisetWord w.1, (Multiset.coe_eq_coe.mpr (perm_foataMultisetWord w.1)).trans w.2⟩

private lemma foataMultisetFun_bijective {α : Type*} [LinearOrder α] (M : Multiset α) :
    Function.Bijective (foataMultisetFun M) :=
  (Fintype.bijective_iff_injective_and_card (foataMultisetFun M)).mpr
    ⟨fun _ _ h ↦ MultisetArrangement.ext
      (foataMultisetWord_injective (congrArg Subtype.val h)), rfl⟩

/-- Foata's second fundamental bijection on `MultisetArrangement M`. -/
noncomputable def foataMultisetEquiv {α : Type*} [LinearOrder α] (M : Multiset α) :
    MultisetArrangement M ≃ MultisetArrangement M :=
  Equiv.ofBijective (foataMultisetFun M) (foataMultisetFun_bijective M)

/-- Evaluating `foataMultisetEquiv M` on `w` gives `foataMultisetWord w.1`. -/
@[simp, grind =]
theorem foataMultisetEquiv_apply {α : Type*} [LinearOrder α] (M : Multiset α)
    (w : MultisetArrangement M) : (foataMultisetEquiv M w).1 = foataMultisetWord w.1 := by rfl

/-- `foataMultisetEquiv M` sends `PaperLib.List.wordMajorIndex` to `wordInvCount`. -/
@[grind =]
theorem wordInvCount_foataMultisetEquiv {α : Type*} [LinearOrder α] (M : Multiset α)
    (w : MultisetArrangement M) :
    (foataMultisetEquiv M w).1.wordInvCount = PaperLib.List.wordMajorIndex w.1 := by
  rw [foataMultisetEquiv_apply, wordInvCount_foataMultisetWord]

/-- Major-index generating function equals inversion-count generating function on
`MultisetArrangement M`. -/
theorem sum_pow_wordMajorIndex_eq_sum_pow_wordInvCount {α : Type*} [LinearOrder α]
    {R : Type*} [CommSemiring R] (q : R) (M : Multiset α) :
    ∑ w : MultisetArrangement M, q ^ PaperLib.List.wordMajorIndex w.1 =
      ∑ w : MultisetArrangement M, q ^ w.1.wordInvCount := by
  symm; rw [← (foataMultisetEquiv M).sum_comp]
  exact Fintype.sum_congr _ _ fun w ↦ by rw [wordInvCount_foataMultisetEquiv]

/-- Major-index generating function on `MultisetArrangement M` evaluates to the
`QAnalogue.qBinom` product over `multisetMultiplicities M`. -/
theorem sum_pow_wordMajorIndex_eq_qMultinom {α : Type*} [LinearOrder α]
    {R : Type*} [CommSemiring R] (q : R) (M : Multiset α) :
    ∑ w : MultisetArrangement M, q ^ PaperLib.List.wordMajorIndex w.1 =
      ∏ i : Fin (multisetMultiplicities M).length,
        QAnalogue.qBinom q ((multisetMultiplicities M).drop i.1).sum
          (multisetMultiplicities M)[i.1] := by
  rw [sum_pow_wordMajorIndex_eq_sum_pow_wordInvCount, multisetPerm_qMultinomial_card]

/-- Fiberwise cardinality equality between `PaperLib.List.wordMajorIndex` and `wordInvCount`. -/
theorem card_filter_wordMajorIndex_eq_card_filter_wordInvCount {α : Type*} [LinearOrder α]
    (M : Multiset α) (k : ℕ) :
    (Finset.univ.filter fun w : MultisetArrangement M ↦
        PaperLib.List.wordMajorIndex w.1 = k).card =
      (Finset.univ.filter fun w : MultisetArrangement M ↦ w.1.wordInvCount = k).card := by
  refine Finset.card_bij (fun w _ ↦ foataMultisetEquiv M w)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [wordInvCount_foataMultisetEquiv, hw])
    (fun _ _ _ _ h ↦ (foataMultisetEquiv M).injective h) fun u hu ↦
      ⟨(foataMultisetEquiv M).symm u, ?_, (foataMultisetEquiv M).apply_symm_apply u⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rw [← wordInvCount_foataMultisetEquiv M, (foataMultisetEquiv M).apply_symm_apply, hu]

/-- **MacMahon's multiset equidistribution theorem**: both the generating polynomial over `R` and
fiberwise cardinalities coincide for `PaperLib.List.wordMajorIndex` and `wordInvCount`. -/
theorem macMahon_majorIndex_inversion_equidistributed {α : Type*} [LinearOrder α]
    {R : Type*} [CommSemiring R] (q : R) (M : Multiset α) :
    (∑ w : MultisetArrangement M, q ^ PaperLib.List.wordMajorIndex w.1 =
        ∑ w : MultisetArrangement M, q ^ w.1.wordInvCount) ∧
      ∀ k : ℕ,
        (Finset.univ.filter fun w : MultisetArrangement M ↦
            PaperLib.List.wordMajorIndex w.1 = k).card =
          (Finset.univ.filter fun w : MultisetArrangement M ↦ w.1.wordInvCount = k).card :=
  ⟨sum_pow_wordMajorIndex_eq_sum_pow_wordInvCount q M,
    card_filter_wordMajorIndex_eq_card_filter_wordInvCount M⟩

end FoataMultiset

/-! ### 4. Pólya–Redfield cycle-index theorem for multiset colorings -/

section PolyaRedfieldMultisetColorings

/-- The color-content multiset of a coloring `φ : α → C` on a finite domain `α`. -/
def coloringContent {α C : Type*} [Fintype α] (φ : α → C) : Multiset C := Finset.univ.val.map φ

/-- Definitional unfolding of `coloringContent`. -/
theorem coloringContent_def {α C : Type*} [Fintype α] (φ : α → C) :
    coloringContent φ = Finset.univ.val.map φ := by rfl

/-- The cardinality of `coloringContent φ` equals `Fintype.card α`. -/
@[simp, grind =]
theorem card_coloringContent {α C : Type*} [Fintype α] (φ : α → C) :
    (coloringContent φ).card = Fintype.card α := by simp [coloringContent_def]

private lemma count_map_finset_val {α C : Type*} [DecidableEq C]
    (s : Finset α) (φ : α → C) (c : C) :
    (s.val.map φ).count c = (s.filter fun x ↦ φ x = c).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons,
      Finset.filter_insert]
    by_cases h : φ a = c
    · rw [ite_eq_left h.symm, ite_eq_left h, Finset.card_insert_of_notMem (by simp [ha]), ih]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, ih, add_zero]

/-- Multiplicity of color `c` in `coloringContent φ` counts fibers `φ x = c`. -/
@[simp, grind =]
theorem count_coloringContent {α C : Type*} [Fintype α] [DecidableEq C] (φ : α → C) (c : C) :
    (coloringContent φ).count c = (Finset.univ.filter fun x : α ↦ φ x = c).card := by
  rw [coloringContent_def]
  exact count_map_finset_val Finset.univ φ c

/-- `coloringContent` is invariant under the domain permutation action of `Gᵈᵐᵃ` on `α → C`. -/
theorem coloringContent_smul {G α C : Type*} [Group G] [MulAction G α] [Fintype α]
    (g : Gᵈᵐᵃ) (φ : α → C) : coloringContent (g • φ) = coloringContent φ := by
  rw [coloringContent_def, coloringContent_def]
  let p : Equiv.Perm α := MulAction.toPerm (DomMulAct.mk.symm g)
  have hcomp : (g • φ) = φ ∘ p := funext fun _ ↦ rfl
  have huniv : Finset.univ.val.map (p : α → α) = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv p)
  rw [hcomp, ← Multiset.map_map, huniv]

/-- Color-content multiset lifted to `Gᵈᵐᵃ`-orbits of colorings `α → C`. -/
def orbitColorContent {G α C : Type*} [Group G] [MulAction G α] [Fintype α] :
    MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → C) → Multiset C :=
  Quotient.lift coloringContent fun _ _ h ↦ by
    rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩; exact coloringContent_smul g _

/-- Definitional unfolding of `orbitColorContent`. -/
theorem orbitColorContent_def {G α C : Type*} [Group G] [MulAction G α] [Fintype α] :
    (orbitColorContent : MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → C) → Multiset C) =
      Quotient.lift coloringContent fun _ _ h ↦ by
        rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
        exact coloringContent_smul g _ := by rfl

/-- Evaluating `orbitColorContent` on `Quotient.mk (MulAction.orbitRel Gᵈᵐᵃ (α → C)) φ`. -/
@[simp, grind =]
theorem orbitColorContent_mk {G α C : Type*} [Group G] [MulAction G α] [Fintype α] (φ : α → C) :
    orbitColorContent (Quotient.mk (MulAction.orbitRel Gᵈᵐᵃ (α → C)) φ) =
      coloringContent φ := by rfl

/-- Evaluating `orbitColorContent` on `Quotient.mk'' φ`. -/
@[grind =]
theorem orbitColorContent_mk'' {G α C : Type*} [Group G] [MulAction G α] [Fintype α]
    (φ : α → C) :
    orbitColorContent (Quotient.mk'' φ : MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → C)) =
      coloringContent φ := by rfl

/-- Every orbit has color-content cardinality equal to `Fintype.card α`. -/
@[simp, grind =]
theorem card_orbitColorContent {G α C : Type*} [Group G] [MulAction G α] [Fintype α]
    (ω : MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → C)) :
    (orbitColorContent ω).card = Fintype.card α :=
  Quotient.inductionOn' ω fun φ ↦ card_coloringContent φ

/-- Expressing `MulAction.coloringWeight w φ` as a product over `coloringContent φ`. -/
theorem coloringWeight_eq_prod_coloringContent {α C S : Type*} [Fintype α] [CommMonoid S]
    (w : C → S) (φ : α → C) :
    MulAction.coloringWeight w φ = ((coloringContent φ).map w).prod := by
  rw [MulAction.coloringWeight_apply, coloringContent_def, Multiset.map_map,
    Function.comp_def, Finset.prod_eq_multiset_prod]

/-- Expressing `MulAction.orbitWeight (MulAction.coloringWeight w)` as a product over
`orbitColorContent ω`. -/
theorem orbitWeight_coloringWeight_eq_prod_orbitColorContent {G α C S : Type*} [Group G]
    [MulAction G α] [Fintype α] [CommMonoid S] (w : C → S)
    (ω : MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → C)) :
    MulAction.orbitWeight (MulAction.coloringWeight (α := α) w) (MulAction.coloringWeight_smul w)
        ω = ((orbitColorContent ω).map w).prod :=
  Quotient.inductionOn' ω fun φ ↦ by
    rw [MulAction.orbitWeight_mk'', orbitColorContent_mk'', coloringWeight_eq_prod_coloringContent]

private lemma prod_map_X_eq_monomial_toFinsupp {C R : Type*} [DecidableEq C] [CommSemiring R]
    (M : Multiset C) :
    (M.map (MvPolynomial.X : C → MvPolynomial C R)).prod =
      MvPolynomial.monomial M.toFinsupp (1 : R) := by
  induction M using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.toFinsupp_zero, MvPolynomial.one_def]
  | cons c M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- Multivariate `MvPolynomial C ℚ` generating function over `orbitColorContent` via Pólya's
substitution into `MulAction.cycleIndex G α`. -/
theorem aeval_cycleIndex_X_eq_sum_monomial_orbitColorContent {G α C : Type*} [Group G]
    [MulAction G α] [Fintype G] [Fintype α] [Fintype C] [DecidableEq C]
    [Fintype (MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → C))] :
    MvPolynomial.aeval (fun k : ℕ+ ↦ ∑ c : C, (MvPolynomial.X c : MvPolynomial C ℚ) ^ (k : ℕ))
        (MulAction.cycleIndex G α) =
      ∑ ω : MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → C),
        MvPolynomial.monomial (orbitColorContent (G := G) (α := α) ω).toFinsupp (1 : ℚ) := by
  rw [← MulAction.sum_orbitWeight_coloringWeight_eq_aeval_cycleIndex
    (MvPolynomial.X : C → MvPolynomial C ℚ)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [orbitWeight_coloringWeight_eq_prod_orbitColorContent, prod_map_X_eq_monomial_toFinsupp]

/-- Exact coefficient extraction from the multivariate Pólya generating function: the `M.toFinsupp`
monomial coefficient equals the number of `Gᵈᵐᵃ`-orbits with color content `M`. -/
theorem coeff_aeval_cycleIndex_X_eq_card_orbitColorContent {G α C : Type*} [Group G]
    [MulAction G α] [Fintype G] [Fintype α] [Fintype C] [DecidableEq C]
    [Fintype (MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → C))] (M : Multiset C) :
    (MvPolynomial.aeval
          (fun k : ℕ+ ↦ ∑ c : C, (MvPolynomial.X c : MvPolynomial C ℚ) ^ (k : ℕ))
          (MulAction.cycleIndex G α)).coeff M.toFinsupp =
      (Fintype.card {ω : MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → C) //
        orbitColorContent ω = M} : ℚ) := by
  rw [aeval_cycleIndex_X_eq_sum_monomial_orbitColorContent, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial, Multiset.toFinsupp.injective.eq_iff]
  rw [Finset.sum_boole]; norm_cast; rw [← Fintype.card_subtype]

/-- **Pólya–Redfield cycle-index theorem for multiset colorings**: combines the general
`ℚ`-algebra weighted orbit-sum identity, the multivariate `MvPolynomial C ℚ` generating function
over `orbitColorContent`, and exact monomial coefficient extraction for any color multiset `M`. -/
theorem polyaBurnside_multisetColoring_cycleIndex {G α C R : Type*} [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [Fintype C] [DecidableEq C]
    [Fintype (MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → C))] [CommRing R] [Algebra ℚ R]
    (w : C → R) (M : Multiset C) :
    (∑ ω : MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → C),
        MulAction.orbitWeight (MulAction.coloringWeight (α := α) w)
          (MulAction.coloringWeight_smul w) ω =
      MvPolynomial.aeval (fun k : ℕ+ ↦ ∑ c : C, w c ^ (k : ℕ)) (MulAction.cycleIndex G α)) ∧
    (MvPolynomial.aeval
        (fun k : ℕ+ ↦ ∑ c : C, (MvPolynomial.X c : MvPolynomial C ℚ) ^ (k : ℕ))
        (MulAction.cycleIndex G α) =
      ∑ ω : MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → C),
        MvPolynomial.monomial (orbitColorContent (G := G) (α := α) ω).toFinsupp (1 : ℚ)) ∧
    ((MvPolynomial.aeval
          (fun k : ℕ+ ↦ ∑ c : C, (MvPolynomial.X c : MvPolynomial C ℚ) ^ (k : ℕ))
          (MulAction.cycleIndex G α)).coeff M.toFinsupp =
      (Fintype.card {ω : MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → C) //
        orbitColorContent ω = M} : ℚ)) :=
  ⟨MulAction.sum_orbitWeight_coloringWeight_eq_aeval_cycleIndex w,
    aeval_cycleIndex_X_eq_sum_monomial_orbitColorContent,
    coeff_aeval_cycleIndex_X_eq_card_orbitColorContent M⟩

end PolyaRedfieldMultisetColorings

/-! ### 5. Concrete positive and negative witnesses -/

section Witnesses

open scoped Polynomial

private lemma polyQBinom_four_two_eq_local :
    QAnalogue.polyQBinom ℤ 4 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  have h11 : QAnalogue.polyQBinom ℤ 1 1 = 1 := by
    rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_self]
  have h22 : QAnalogue.polyQBinom ℤ 2 2 = 1 := by
    rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_self]
  have h21 : QAnalogue.polyQBinom ℤ 2 1 = 1 + Polynomial.X := by
    rw [QAnalogue.polyQBinom_succ_succ ℤ 1 0, h11, QAnalogue.polyQBinom_zero_right]; ring
  have h31 : QAnalogue.polyQBinom ℤ 3 1 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [QAnalogue.polyQBinom_succ_succ ℤ 2 0, h21, QAnalogue.polyQBinom_zero_right]; ring
  have h32 : QAnalogue.polyQBinom ℤ 3 2 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [QAnalogue.polyQBinom_succ_succ ℤ 2 1, h22, h21]; ring
  rw [QAnalogue.polyQBinom_succ_succ ℤ 3 1, h32, h31]; ring

/-- Positive and negative witnesses on `M = ({0, 0, 1, 2} : Multiset (Fin 3))`. -/
private theorem multiset_zero_zero_one_two_witness :
    let M : Multiset (Fin 3) := 0 ::ₘ 0 ::ₘ 1 ::ₘ {2}
    multisetMultiplicities M = [2, 1, 1] ∧
      Fintype.card (MultisetArrangement M) = 12 ∧
      (∏ i : Fin ([2, 1, 1] : List ℕ).length,
          QAnalogue.qBinom (Polynomial.X : ℤ[X]) (([2, 1, 1] : List ℕ).drop i.1).sum
            ([2, 1, 1] : List ℕ)[i.1]) =
        1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
          2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 ∧
      ∑ w : MultisetArrangement M, (Polynomial.X : ℤ[X]) ^ w.1.wordInvCount =
        1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
          2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 ∧
      (∑ w : MultisetArrangement M, (Polynomial.X : ℤ[X]) ^ w.1.wordInvCount) *
          ∏ x ∈ M.toFinset, QAnalogue.qFactorial (Polynomial.X : ℤ[X]) (M.count x) =
        QAnalogue.qFactorial (Polynomial.X : ℤ[X]) M.card ∧
      ∑ w : MultisetArrangement M, (Polynomial.X : ℤ[X]) ^ w.1.wordInvCount ≠
        QAnalogue.qFactorial (Polynomial.X : ℤ[X]) M.card := by
  intro M
  have hmult : multisetMultiplicities M = [2, 1, 1] := by
    have htofin : M.toFinset = (Finset.univ : Finset (Fin 3)) := by ext x; fin_cases x <;> decide
    have hperm : ((Finset.univ : Finset (Fin 3)).sort (· ≤ ·)).Perm [0, 1, 2] := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)]
      intro x; fin_cases x <;> simp [Finset.mem_sort]
    rw [multisetMultiplicities_def, htofin, hperm.eq_of_pairwise'
      ((Finset.univ : Finset (Fin 3)).pairwise_sort (· ≤ ·)) (by decide)]; decide
  have hcard : Fintype.card (MultisetArrangement M) = 12 :=
    by rw [card_multisetArrangement_eq_countPerms]; decide
  have hpoly :
      (∏ i : Fin ([2, 1, 1] : List ℕ).length,
          QAnalogue.qBinom (Polynomial.X : ℤ[X]) (([2, 1, 1] : List ℕ).drop i.1).sum
            ([2, 1, 1] : List ℕ)[i.1]) =
        1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
          2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 := by
    rw [prod_qBinom_cons, prod_qBinom_cons, prod_qBinom_cons, prod_qBinom_nil]
    simp only [List.sum_cons, List.sum_nil]
    rw [show (2 + (1 + (1 + 0)) : ℕ) = 4 by decide, show (1 + (1 + 0) : ℕ) = 2 by decide,
      show (1 + 0 : ℕ) = 1 by decide, ← QAnalogue.polyQBinom_def, polyQBinom_four_two_eq_local,
      QAnalogue.qBinom_one_right, QAnalogue.qBinom_self, QAnalogue.qInt_succ, QAnalogue.qInt_succ,
      QAnalogue.qInt_zero, zero_add, pow_zero, pow_one]; ring
  have hgf : ∑ w : MultisetArrangement M, (Polynomial.X : ℤ[X]) ^ w.1.wordInvCount =
      1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
        2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 :=
    by rw [multisetPerm_qMultinomial_card, prod_qBinom_congr (Polynomial.X : ℤ[X]) hmult, hpoly]
  have hmul := multisetPerm_qMultinomial_mul_prod_qFactorial (Polynomial.X : ℤ[X]) M
  refine ⟨hmult, hcard, hpoly, hgf, hmul, fun heq ↦ ?_⟩
  have hev := congrArg (Polynomial.eval (1 : ℤ)) heq; rw [hgf] at hev
  have hfac : (QAnalogue.qFactorial (Polynomial.X : ℤ[X]) M.card).eval 1 = 24 := by
    rw [show M.card = 4 by decide, ← QAnalogue.polyQFactorial_def,
      QAnalogue.eval_polyQFactorial, QAnalogue.qFactorial_one_left]; decide
  rw [hfac] at hev; norm_num at hev

/-- Positive and negative witnesses for `foataMultisetWord` vs `PaperLib.List.foataWord`. -/
private theorem foataMultisetWord_witness :
    let u₁ : List (Fin 2) := [0, 1, 1]
    let u₂ : List (Fin 2) := [1, 0, 1]
    let M : Multiset (Fin 3) := 0 ::ₘ 0 ::ₘ 1 ::ₘ {2}
    u₁ ≠ u₂ ∧ PaperLib.List.foataWord u₁ = PaperLib.List.foataWord u₂ ∧
      (PaperLib.List.foataWord u₂).wordInvCount ≠ PaperLib.List.wordMajorIndex u₂ ∧
      foataMultisetWord u₁ = [0, 1, 1] ∧ foataMultisetWord u₂ = [1, 0, 1] ∧
      foataMultisetWord u₁ ≠ foataMultisetWord u₂ ∧
      (foataMultisetWord u₂).wordInvCount = 1 ∧ PaperLib.List.wordMajorIndex u₂ = 1 ∧
      foataMultisetWord ([0, 1, 0] : List (Fin 2)) = [1, 0, 0] ∧
      foataMultisetWord ([1, 0, 0] : List (Fin 2)) = [0, 1, 0] ∧
      ∑ w : MultisetArrangement M, (Polynomial.X : ℤ[X]) ^ PaperLib.List.wordMajorIndex w.1 =
        ∑ w : MultisetArrangement M, (Polynomial.X : ℤ[X]) ^ w.1.wordInvCount := by
  intro u₁ u₂ M
  have hm1 : foataMultisetWord u₁ = [0, 1, 1] := by rw [foataMultisetWord_def]; decide
  have hm2 : foataMultisetWord u₂ = [1, 0, 1] := by rw [foataMultisetWord_def]; decide
  have hfw : (PaperLib.List.foataWord u₂).wordInvCount ≠ PaperLib.List.wordMajorIndex u₂ := by
    rw [show PaperLib.List.foataWord u₂ = [0, 1, 1] by decide]
    simp only [List.wordInvCount_cons, List.wordInvCount_nil]; decide
  have hminv : (foataMultisetWord u₂).wordInvCount = 1 := by
    rw [hm2]; simp only [List.wordInvCount_cons, List.wordInvCount_nil]; decide
  exact ⟨by decide, by decide, hfw, hm1, hm2, by rw [hm1, hm2]; decide, hminv, by decide,
    by rw [foataMultisetWord_def]; decide, by rw [foataMultisetWord_def]; decide,
    sum_pow_wordMajorIndex_eq_sum_pow_wordInvCount Polynomial.X M⟩

private lemma finRotate_four_cycleMonomial :
    Equiv.Perm.cycleMonomial ℕ (finRotate 4) = (MvPolynomial.X 4 : MvPolynomial ℕ+ ℕ) := by
  have hsupp : (finRotate 4).support = Finset.univ := support_finRotate_of_le (by decide)
  have hcard : (finRotate 4).support.card = 4 := by
    rw [hsupp, Finset.card_univ, Fintype.card_fin]
  rw [Equiv.Perm.cycleMonomial_of_isCycle ℕ (isCycle_finRotate_of_le (by decide))]
  simp only [hcard, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]; rfl

private lemma swap_pair_four_cycleMonomial :
    Equiv.Perm.cycleMonomial ℕ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) =
      (MvPolynomial.X 2 : MvPolynomial ℕ+ ℕ) ^ 2 := by
  have hdisj : Equiv.Perm.Disjoint (Equiv.swap (0 : Fin 4) 2) (Equiv.swap 1 3) := by
    rw [Equiv.Perm.disjoint_iff_eq_or_eq]; intro x; fin_cases x <;> decide
  have hct : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).cycleType = {2, 2} := by
    rw [hdisj.cycleType_mul, (Equiv.Perm.isCycle_swap (by decide)).cycleType,
      (Equiv.Perm.isCycle_swap (by decide)).cycleType,
      Equiv.Perm.card_support_swap (by decide), Equiv.Perm.card_support_swap (by decide)]; rfl
  have hsupp : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).support = Finset.univ := by decide
  rw [Equiv.Perm.cycleMonomial_eq_prod_parts, Equiv.Perm.parts_partition, hct]
  simp [hsupp, ← pow_two]; rfl

/-- Positive and negative witnesses for cyclic `ZMod 4` necklaces with `2` colors (`Fin 2`). -/
private theorem zmod4_necklace_multiset_count_witness :
    let hom : Multiplicative (ZMod 4) →* Equiv.Perm (ZMod 4) :=
      { toFun := fun g ↦ Equiv.addLeft g.toAdd
        map_one' := by ext x; simp
        map_mul' := fun a b ↦ by ext x; simp }
    let _ : MulAction (Multiplicative (ZMod 4)) (ZMod 4) := MulAction.compHom (ZMod 4) hom
    let M : Multiset (Fin 2) := 0 ::ₘ 0 ::ₘ 1 ::ₘ {1}
    let Mbad : Multiset (Fin 2) := 0 ::ₘ 0 ::ₘ {1}
    MulAction.cycleIndex (Multiplicative (ZMod 4)) (ZMod 4) =
        (1 / 4 : ℚ) • ((MvPolynomial.X 1 : MvPolynomial ℕ+ ℚ) ^ 4 +
          MvPolynomial.X 2 ^ 2 + 2 * MvPolynomial.X 4) ∧
      (MvPolynomial.aeval
            (fun k : ℕ+ ↦ ∑ c : Fin 2, (MvPolynomial.X c : MvPolynomial (Fin 2) ℚ) ^ (k : ℕ))
            (MulAction.cycleIndex (Multiplicative (ZMod 4)) (ZMod 4))).coeff M.toFinsupp = 2 ∧
      Nat.card {ω : MulAction.orbitRel.Quotient (Multiplicative (ZMod 4))ᵈᵐᵃ (ZMod 4 → Fin 2) //
        orbitColorContent ω = M} = 2 ∧
      Nat.card (MulAction.orbitRel.Quotient (Multiplicative (ZMod 4))ᵈᵐᵃ (ZMod 4 → Fin 2)) = 6 ∧
      Nat.card {ω : MulAction.orbitRel.Quotient (Multiplicative (ZMod 4))ᵈᵐᵃ (ZMod 4 → Fin 2) //
        orbitColorContent ω = Mbad} = 0 ∧
      ∃ (g : (Multiplicative (ZMod 4))ᵈᵐᵃ) (φ : ZMod 4 → Fin 2), (g • φ) 0 ≠ φ 0 := by
  intro hom act M Mbad; let _ := act; let e : Fin 4 ≃ ZMod 4 := Equiv.refl (Fin 4)
  have hm0 : Equiv.Perm.cycleMonomial ℕ (Equiv.addLeft (0 : ZMod 4)) =
      (MvPolynomial.X 1 : MvPolynomial ℕ+ ℕ) ^ 4 := by
    rw [show (Equiv.addLeft (0 : ZMod 4) : Equiv.Perm (ZMod 4)) = 1 by ext x; simp,
      Equiv.Perm.cycleMonomial_one]; simp
  have hm1 : Equiv.Perm.cycleMonomial ℕ (Equiv.addLeft (1 : ZMod 4)) =
      (MvPolynomial.X 4 : MvPolynomial ℕ+ ℕ) := by
    rw [← show e.permCongr (finRotate 4) = Equiv.addLeft (1 : ZMod 4) by ext x; fin_cases x <;>
      decide, Equiv.Perm.cycleMonomial_permCongr, finRotate_four_cycleMonomial]
  have hm3 : Equiv.Perm.cycleMonomial ℕ (Equiv.addLeft (3 : ZMod 4)) =
      (MvPolynomial.X 4 : MvPolynomial ℕ+ ℕ) := by
    rw [show (Equiv.addLeft (3 : ZMod 4) : Equiv.Perm (ZMod 4)) = (Equiv.addLeft (1 : ZMod 4))⁻¹
      by ext x; fin_cases x <;> decide, Equiv.Perm.cycleMonomial_inv, hm1]
  have hm2 : Equiv.Perm.cycleMonomial ℕ (Equiv.addLeft (2 : ZMod 4)) =
      (MvPolynomial.X 2 : MvPolynomial ℕ+ ℕ) ^ 2 := by
    rw [← show e.permCongr (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) =
      Equiv.addLeft (2 : ZMod 4) by ext x; fin_cases x <;> decide,
      Equiv.Perm.cycleMonomial_permCongr, swap_pair_four_cycleMonomial]
  have hci : MulAction.cycleIndex (Multiplicative (ZMod 4)) (ZMod 4) =
      (1 / 4 : ℚ) • ((MvPolynomial.X 1 : MvPolynomial ℕ+ ℚ) ^ 4 +
        MvPolynomial.X 2 ^ 2 + 2 * MvPolynomial.X 4) := by
    have hunnorm : MulAction.unnormalizedCycleIndex (Multiplicative (ZMod 4)) (ZMod 4) =
        (MvPolynomial.X 1 : MvPolynomial ℕ+ ℕ) ^ 4 + MvPolynomial.X 2 ^ 2 +
          2 * MvPolynomial.X 4 := by
      rw [MulAction.unnormalizedCycleIndex_def, ← Equiv.sum_comp Multiplicative.ofAdd,
        ← e.sum_comp, Fin.sum_univ_four]
      have hsum : ∀ a b c d : MvPolynomial ℕ+ ℕ, a = (MvPolynomial.X 1) ^ 4 →
          b = MvPolynomial.X 4 → c = (MvPolynomial.X 2) ^ 2 → d = MvPolynomial.X 4 →
          a + b + c + d = (MvPolynomial.X 1) ^ 4 + (MvPolynomial.X 2) ^ 2 +
            2 * MvPolynomial.X 4 := by rintro _ _ _ _ rfl rfl rfl rfl; ring
      exact hsum _ _ _ _ (by convert hm0; ext x; rfl) (by convert hm1; ext x; rfl)
        (by convert hm2; ext x; rfl) (by convert hm3; ext x; rfl)
    rw [MulAction.cycleIndex_eq_smul, hunnorm,
      show (Fintype.card (Multiplicative (ZMod 4)) : ℚ) = 4 by decide]
    norm_num [map_add, map_mul, map_pow]
  have haeval : MvPolynomial.aeval
        (fun k : ℕ+ ↦ ∑ c : Fin 2, (MvPolynomial.X c : MvPolynomial (Fin 2) ℚ) ^ (k : ℕ))
        (MulAction.cycleIndex (Multiplicative (ZMod 4)) (ZMod 4)) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 4 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
        2 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) +
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 + MvPolynomial.X 1 ^ 4 := by
    rw [hci, map_smul, map_add, map_add, map_pow, map_pow, map_mul, map_ofNat]
    simp only [MvPolynomial.aeval_X, PNat.val_ofNat, Fin.sum_univ_two, Fin.isValue]
    have hfactor : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 1 + MvPolynomial.X 1 ^ 1) ^ 4 +
          (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ^ 2 +
          2 * (MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4) =
        MvPolynomial.C (4 : ℚ) * ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 4 +
          MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
          2 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) +
          MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 + MvPolynomial.X 1 ^ 4) := by
      rw [show MvPolynomial.C (4 : ℚ) = (4 : MvPolynomial (Fin 2) ℚ) from
        map_ofNat MvPolynomial.C 4]; ring
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, hfactor, ← mul_assoc,
      ← MvPolynomial.C_mul]; norm_num
  classical
  let _ := Fintype.ofFinite
    (MulAction.orbitRel.Quotient (Multiplicative (ZMod 4))ᵈᵐᵃ (ZMod 4 → Fin 2))
  have hcoeff :
      (MvPolynomial.aeval
            (fun k : ℕ+ ↦ ∑ c : Fin 2, (MvPolynomial.X c : MvPolynomial (Fin 2) ℚ) ^ (k : ℕ))
            (MulAction.cycleIndex (Multiplicative (ZMod 4)) (ZMod 4))).coeff M.toFinsupp = 2 := by
    rw [haeval]
    have hM : M.toFinsupp = Finsupp.single 0 2 + Finsupp.single 1 2 := by
      simp only [M, ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
      ext i; fin_cases i <;> simp
    have hc (a b : ℕ) (ha : a ≠ 2) :
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ a * MvPolynomial.X 1 ^ b).coeff
          M.toFinsupp = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial, hM]
      exact ite_eq_right fun h ↦
        ha (by have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simpa using this)
    have h22 : (2 * ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 *
        MvPolynomial.X 1 ^ 2)).coeff M.toFinsupp = 2 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, show (2 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.C 2 from rfl, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, hM, ite_eq_left rfl]
    have h40 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 4).coeff M.toFinsupp = 0 :=
      by simpa using hc 4 0 (by decide)
    have h31 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 3 * MvPolynomial.X 1).coeff
        M.toFinsupp = 0 := by simpa using hc 3 1 (by decide)
    have h13 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 1 ^ 3).coeff
        M.toFinsupp = 0 := by simpa using hc 1 3 (by decide)
    have h04 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 4).coeff M.toFinsupp = 0 :=
      by simpa using hc 0 4 (by decide)
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h40, h31, h22, h13, h04]; norm_num
  have hcount : Nat.card {ω : MulAction.orbitRel.Quotient (Multiplicative (ZMod 4))ᵈᵐᵃ
      (ZMod 4 → Fin 2) // orbitColorContent ω = M} = 2 := by
    have hpolya := coeff_aeval_cycleIndex_X_eq_card_orbitColorContent
      (G := Multiplicative (ZMod 4)) (α := ZMod 4) (C := Fin 2) M
    rw [hcoeff] at hpolya; rw [Nat.card_eq_fintype_card]; exact_mod_cast hpolya.symm
  have htot :
      Nat.card (MulAction.orbitRel.Quotient (Multiplicative (ZMod 4))ᵈᵐᵃ (ZMod 4 → Fin 2)) = 6 := by
    have heval := MulAction.card_quotient_domMulAct_fun_eq_eval_cycleIndex
      (Multiplicative (ZMod 4)) (ZMod 4) (Fin 2)
    rw [hci, MvPolynomial.smul_eval, MvPolynomial.eval_add, MvPolynomial.eval_add,
      MvPolynomial.eval_pow, MvPolynomial.eval_pow, MvPolynomial.eval_mul, MvPolynomial.eval_ofNat,
      MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X, Fintype.card_fin] at heval
    have hrat : (Fintype.card (MulAction.orbitRel.Quotient (Multiplicative (ZMod 4))ᵈᵐᵃ
        (ZMod 4 → Fin 2)) : ℚ) = 6 := by linarith
    rw [Nat.card_eq_fintype_card]; exact_mod_cast hrat
  have hbad : Nat.card {ω : MulAction.orbitRel.Quotient (Multiplicative (ZMod 4))ᵈᵐᵃ
      (ZMod 4 → Fin 2) // orbitColorContent ω = Mbad} = 0 :=
    @Nat.card_of_isEmpty _ ⟨fun ⟨ω, hω⟩ ↦ by
      have hc := congrArg Multiset.card hω
      rw [card_orbitColorContent, ZMod.card, show Mbad.card = 3 by decide] at hc; omega⟩
  refine ⟨hci, hcoeff, hcount, htot, hbad,
    ⟨DomMulAct.mk (Multiplicative.ofAdd 1), fun i ↦ if i = 0 then 0 else 1, fun h ↦ ?_⟩⟩
  change (if ((-1 : ZMod 4) + 0) = 0 then (0 : Fin 2) else 1) = (0 : Fin 2) at h
  exact absurd h (by decide)

end Witnesses

end PaperLib.Data.Multiset
