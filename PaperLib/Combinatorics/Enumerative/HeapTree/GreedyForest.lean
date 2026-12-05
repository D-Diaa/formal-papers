module

public import PaperLib.Combinatorics.Enumerative.HeapTree.Forest
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Greedy $k$-Ary Heap Forests, Slot Multisets, and Optimality

This module constructs deterministic greedy $k$-ary heap forests and signed $k$-ary heap forests
and proves their tree-count optimality under standard Lean axioms:

1. **Non-strict and unified multiset domination (`PaperLib.Multiset.eraseMaxLe`,
   `PaperLib.Multiset.eraseMax`)**: preservation of `PaperLib.Multiset.DomLe` under `≤`-deletions
   (`PaperLib.Multiset.DomLe.erase_max_le_of_erase_le`,
   `PaperLib.Multiset.DomLe.greedyHammersleyStep_le`) and unified `<`/`≤` Hammersley steps
   (`PaperLib.Multiset.DomLe.erase_max_of_erase`,
   `PaperLib.Multiset.DomLe.greedyHammersleyStep_of_strict`).
2. **Deterministic greedy parent-pointer maps (`PaperLib.HeapForest.greedyHeapParentMap`,
   `PaperLib.HeapForest.greedySignedHeapParentMap`)**: sequential attachment maximizing `X p`
   (tie-breaking by largest parent index `p` and smallest child slot `c`) and validity proofs
   (`PaperLib.HeapForest.isHeapForestParentMap_greedyHeapParentMap`,
   `PaperLib.HeapForest.isSignedHeapForestParentMap_greedySignedHeapParentMap`).
3. **Free-slot multisets and greedy optimality**: `PaperLib.HeapForest.signedFreeSlots`,
   `PaperLib.HeapForest.signedSlotMultiset`, `PaperLib.HeapForest.freeSlots`,
   `PaperLib.HeapForest.slotMultiset`, exact slot-counting identities
   (`PaperLib.HeapForest.card_freeSlots_add_sub_treeCount`,
   `PaperLib.HeapForest.card_signedSlotMultiset_add_sub_treeCount`), `PaperLib.Multiset.DomLe`
   invariants (`PaperLib.HeapForest.domLe_signedSlotMultiset_greedySignedHeapParentMap`,
   `PaperLib.HeapForest.domLe_slotMultiset_greedyHeapParentMap`), and exact greedy heap-number
   formulas (`PaperLib.HeapForest.signedHeapNumber_eq_treeCount_greedy`,
   `PaperLib.HeapForest.heapNumber_eq_treeCount_greedy`,
   `PaperLib.HeapForest.isKHeapable_iff_treeCount_greedy_le`).

## Main declarations

- `PaperLib.Multiset.eraseMaxLe`, `PaperLib.Multiset.eraseMax`,
  `PaperLib.Multiset.DomLe.erase_max_le_of_erase_le`,
  `PaperLib.Multiset.DomLe.greedyHammersleyStep_le`,
  `PaperLib.Multiset.DomLe.erase_max_of_erase`,
  `PaperLib.Multiset.DomLe.greedyHammersleyStep_of_strict`.
- `PaperLib.HeapForest.orderRel`, `PaperLib.HeapForest.greedyHeapParentMap`,
  `PaperLib.HeapForest.greedySignedHeapParentMap`,
  `PaperLib.HeapForest.isHeapForestParentMap_greedyHeapParentMap`,
  `PaperLib.HeapForest.isSignedHeapForestParentMap_greedySignedHeapParentMap`.
- `PaperLib.HeapForest.signedFreeSlots`, `PaperLib.HeapForest.signedSlotMultiset`,
  `PaperLib.HeapForest.freeSlots`, `PaperLib.HeapForest.slotMultiset`,
  `PaperLib.HeapForest.card_freeSlots_add_sub_treeCount`,
  `PaperLib.HeapForest.domLe_signedSlotMultiset_greedySignedHeapParentMap`,
  `PaperLib.HeapForest.treeCount_greedySignedHeapParentMap_le`,
  `PaperLib.HeapForest.signedHeapNumber_eq_treeCount_greedy`,
  `PaperLib.HeapForest.domLe_slotMultiset_greedyHeapParentMap`,
  `PaperLib.HeapForest.treeCount_greedyHeapParentMap_le`,
  `PaperLib.HeapForest.heapNumber_eq_treeCount_greedy`,
  `PaperLib.HeapForest.isKHeapable_iff_treeCount_greedy_le`.
-/

public section

namespace PaperLib.Multiset

open _root_.Multiset

section EraseMaxLe
variable {α : Type*} [LinearOrder α]

/-- Erase one copy of `x` from `A` if `x ∈ A`, or otherwise erase the maximum element of `A`
strictly less than `x` (leaving `A` unchanged if no element of `A` is `≤ x`). -/
@[expose] def eraseMaxLe (A : Multiset α) (x : α) : Multiset α :=
  if x ∈ A then A.erase x else eraseMaxLt A x

theorem eraseMaxLe_def (A : Multiset α) (x : α) :
    eraseMaxLe A x = if x ∈ A then A.erase x else eraseMaxLt A x := rfl

@[simp, grind =] theorem eraseMaxLe_zero (x : α) :
    eraseMaxLe (0 : Multiset α) x = 0 := by simp [eraseMaxLe]

@[simp, grind =] theorem eraseMaxLe_of_mem {A : Multiset α} {x : α} (hx : x ∈ A) :
    eraseMaxLe A x = A.erase x := by simp [eraseMaxLe, hx]

theorem eraseMaxLe_of_not_mem {A : Multiset α} {x : α} (hx : x ∉ A) :
    eraseMaxLe A x = eraseMaxLt A x := by simp [eraseMaxLe, hx]

/-- `eraseMaxLe` acts as the identity when no element of `A` is `≤ x`. -/
theorem eraseMaxLe_of_not_exists {A : Multiset α} {x : α} (h : ¬ ∃ y ∈ A, y ≤ x) :
    eraseMaxLe A x = A := by
  have hx : x ∉ A := fun hxA ↦ h ⟨x, hxA, le_rfl⟩
  rw [eraseMaxLe_of_not_mem hx]
  exact eraseMaxLt_of_not_exists fun ⟨y, hyA, hyx⟩ ↦ h ⟨y, hyA, hyx.le⟩

/-- `eraseMaxLe` erases `y₁` whenever `y₁ ∈ A` is the maximum element `≤ x`. -/
theorem eraseMaxLe_eq_erase {A : Multiset α} {x y₁ : α}
    (hy₁ : y₁ ∈ A) (hy₁x : y₁ ≤ x) (hmax : ∀ z ∈ A, z ≤ x → z ≤ y₁) :
    eraseMaxLe A x = A.erase y₁ := by
  rcases eq_or_lt_of_le hy₁x with rfl | hlt
  · exact eraseMaxLe_of_mem hy₁
  · have hx : x ∉ A := fun hxA ↦ absurd (hmax x hxA le_rfl) (not_le_of_gt hlt)
    rw [eraseMaxLe_of_not_mem hx]
    exact eraseMaxLt_eq_erase hy₁ hlt fun z hz hzx ↦ hmax z hz hzx.le

/-- Case dichotomy for `PaperLib.Multiset.eraseMaxLe`. -/
theorem exists_eraseMaxLe (A : Multiset α) (x : α) :
    (eraseMaxLe A x = A ∧ ∀ z ∈ A, ¬ z ≤ x) ∨
      (∃ y₁ ∈ A, y₁ ≤ x ∧ (∀ z ∈ A, z ≤ x → z ≤ y₁) ∧ eraseMaxLe A x = A.erase y₁) := by
  by_cases hx : x ∈ A
  · exact Or.inr ⟨x, hx, le_rfl, fun z _ hzx ↦ hzx, eraseMaxLe_of_mem hx⟩
  · rw [eraseMaxLe_of_not_mem hx]
    rcases exists_eraseMaxLt A x with ⟨heq, hno⟩ | ⟨y₁, hy₁, hy₁x, hmax, heq⟩
    · refine Or.inl ⟨heq, fun z hz hzx ↦ ?_⟩
      rcases eq_or_lt_of_le hzx with rfl | hlt <;> [exact hx hz; exact hno z hz hlt]
    · refine Or.inr ⟨y₁, hy₁, hy₁x.le, fun z hz hzx ↦ ?_, heq⟩
      rcases eq_or_lt_of_le hzx with rfl | hlt <;> [exact absurd hz hx; exact hmax z hz hlt]

/-- `eraseMaxLe A x` is always a submultiset of `A`. -/
theorem eraseMaxLe_le (A : Multiset α) (x : α) : eraseMaxLe A x ≤ A := by
  rcases exists_eraseMaxLe A x with ⟨heq, _⟩ | ⟨y₁, _, _, _, heq⟩
  · rw [heq]
  · rw [heq]; exact erase_le y₁ A

private lemma gtCount_erase_of_not_lt' {A : Multiset α} {y t : α} (hy : y ∈ A) (hty : ¬ t < y) :
    gtCount (A.erase y) t = gtCount A t := by rw [gtCount_erase hy t]; simp [hty]

private lemma gtCount_erase_of_lt' {A : Multiset α} {y t : α} (hy : y ∈ A) (hty : t < y) :
    gtCount (A.erase y) t = gtCount A t - 1 := by rw [gtCount_erase hy t]; simp [hty]

private lemma gtCount_erase_self' {A : Multiset α} {y : α} (hy : y ∈ A) :
    gtCount A y = gtCount (A.erase y) y := (gtCount_erase_of_not_lt' hy (lt_irrefl y)).symm

private lemma gtCount_eq_of_le_of_no_le {A : Multiset α} {x y₁ t y₂ : α}
    (hmax : ∀ z ∈ A, z ≤ x → z ≤ y₁) (hy₁t : y₁ ≤ t) (hty₂ : t ≤ y₂) (hy₂x : y₂ ≤ x) :
    gtCount A t = gtCount A y₂ := by
  refine congrArg _root_.Multiset.card
    (_root_.Multiset.filter_congr fun z hz ↦ ⟨fun htz ↦ ?_, fun hy₂z ↦ lt_of_le_of_lt hty₂ hy₂z⟩)
  by_contra hzy₂
  exact absurd (le_trans (hmax z hz (le_trans (not_lt.mp hzy₂) hy₂x)) hy₁t) (not_le_of_gt htz)

/-- Erasing the maximum element `≤ x` (if any) from `A₁` and erasing either nothing or any
element `y₂ ≤ x` from `A₂` preserves `PaperLib.Multiset.DomLe`. -/
theorem DomLe.erase_max_le_of_erase_le {A₁ A₂ A₂' : Multiset α} (h : DomLe A₁ A₂) (x : α)
    (hA₂ : A₂' = A₂ ∨ ∃ y₂ ∈ A₂, y₂ ≤ x ∧ A₂' = A₂.erase y₂) : DomLe (eraseMaxLe A₁ x) A₂' := by
  rcases hA₂ with rfl | ⟨y₂, hy₂, hy₂x, rfl⟩
  · exact domLe_trans (domLe_of_le (eraseMaxLe_le A₁ x)) h
  · rcases exists_eraseMaxLe A₁ x with ⟨heq₁, hno₁⟩ | ⟨y₁, hy₁, _, hmax₁, heq₁⟩ <;> rw [heq₁]
    · have hA₁_card : A₁.card = gtCount A₁ y₂ := by
        symm; rw [gtCount_def, filter_eq_self.mpr]
        exact fun z hz ↦ lt_of_le_of_lt hy₂x (not_le.mp (hno₁ z hz))
      refine ⟨le_trans (le_of_eq hA₁_card) (le_trans (h.2 y₂)
        (le_trans (le_of_eq (gtCount_erase_self' hy₂)) (gtCount_le_card _ y₂))), fun t ↦ ?_⟩
      by_cases hty₂ : t < y₂
      · have hA₁_eq : gtCount A₁ t = gtCount A₁ y₂ := congrArg _root_.Multiset.card
          (_root_.Multiset.filter_congr fun z hz ↦
            ⟨fun _ ↦ lt_of_le_of_lt hy₂x (not_le.mp (hno₁ z hz)), fun hy₂z ↦ lt_trans hty₂ hy₂z⟩)
        exact le_trans (le_of_eq hA₁_eq) (le_trans (h.2 y₂)
          (le_trans (le_of_eq (gtCount_erase_self' hy₂)) (gtCount_antitone _ hty₂.le)))
      · rw [gtCount_erase_of_not_lt' hy₂ hty₂]; exact h.2 t
    · refine ⟨?_, fun t ↦ ?_⟩
      · rw [card_erase_of_mem hy₁, card_erase_of_mem hy₂]; exact Nat.sub_le_sub_right h.1 1
      · by_cases hty₁ : t < y₁
        · rw [gtCount_erase_of_lt' hy₁ hty₁]
          by_cases hty₂ : t < y₂
          · rw [gtCount_erase_of_lt' hy₂ hty₂]; exact Nat.sub_le_sub_right (h.2 t) 1
          · rw [gtCount_erase_of_not_lt' hy₂ hty₂]; exact Nat.le_trans (Nat.sub_le _ 1) (h.2 t)
        · rw [gtCount_erase_of_not_lt' hy₁ hty₁]
          by_cases hty₂ : t < y₂
          · have hA₁_eq := gtCount_eq_of_le_of_no_le hmax₁ (not_lt.mp hty₁) hty₂.le hy₂x
            exact le_trans (le_of_eq hA₁_eq) (le_trans (h.2 y₂)
              (le_trans (le_of_eq (gtCount_erase_self' hy₂)) (gtCount_antitone _ hty₂.le)))
          · rw [gtCount_erase_of_not_lt' hy₂ hty₂]; exact h.2 t

/-- Applying `eraseMaxLe` with `x` to both sides preserves `PaperLib.Multiset.DomLe`. -/
theorem DomLe.eraseMaxLe_mono {A₁ A₂ : Multiset α} (h : DomLe A₁ A₂) (x : α) :
    DomLe (eraseMaxLe A₁ x) (eraseMaxLe A₂ x) := by
  rcases exists_eraseMaxLe A₂ x with ⟨heq, _⟩ | ⟨y₂, hy₂, hy₂x, _, heq⟩ <;> rw [heq]
  · exact h.erase_max_le_of_erase_le x (Or.inl rfl)
  · exact h.erase_max_le_of_erase_le x (Or.inr ⟨y₂, hy₂, hy₂x, rfl⟩)

/-- Non-strict greedy Hammersley step preservation under `≤`. -/
theorem DomLe.greedyHammersleyStep_le {A₁ A₂ A₂' : Multiset α} (h : DomLe A₁ A₂) (x : α) (k : ℕ)
    (hA₂ : A₂' = A₂ + k • {x} ∨ ∃ y₂ ∈ A₂, y₂ ≤ x ∧ A₂' = A₂.erase y₂ + k • {x}) :
    DomLe (eraseMaxLe A₁ x + k • {x}) A₂' := by
  rcases hA₂ with rfl | ⟨y₂, hy₂, hy₂x, rfl⟩
  · exact (h.erase_max_le_of_erase_le x (Or.inl rfl)).add_nsmul x k
  · exact (h.erase_max_le_of_erase_le x (Or.inr ⟨y₂, hy₂, hy₂x, rfl⟩)).add_nsmul x k

/-- Applying the non-strict Hammersley update `A ↦ eraseMaxLe A x + k • {x}` to both sides
preserves `PaperLib.Multiset.DomLe`. -/
theorem DomLe.greedyHammersleyStep_le_mono {A₁ A₂ : Multiset α} (h : DomLe A₁ A₂) (x : α) (k : ℕ) :
    DomLe (eraseMaxLe A₁ x + k • {x}) (eraseMaxLe A₂ x + k • {x}) :=
  (h.eraseMaxLe_mono x).add_nsmul x k

/-- Unified maximum-element deletion: `eraseMaxLt` if `strict = true`, else `eraseMaxLe`. -/
@[expose] def eraseMax (strict : Bool) (A : Multiset α) (x : α) : Multiset α :=
  if strict then eraseMaxLt A x else eraseMaxLe A x

theorem eraseMax_def (strict : Bool) (A : Multiset α) (x : α) :
    eraseMax strict A x = if strict then eraseMaxLt A x else eraseMaxLe A x := rfl

@[simp, grind =] theorem eraseMax_true (A : Multiset α) (x : α) :
    eraseMax true A x = eraseMaxLt A x := rfl

@[simp, grind =] theorem eraseMax_false (A : Multiset α) (x : α) :
    eraseMax false A x = eraseMaxLe A x := rfl

/-- `eraseMax` acts as the identity when no element satisfies the comparison with `x`. -/
theorem eraseMax_of_not_exists (strict : Bool) {A : Multiset α} {x : α}
    (h : ¬ ∃ y ∈ A, (if strict then y < x else y ≤ x)) : eraseMax strict A x = A := by
  cases strict <;> [exact eraseMaxLe_of_not_exists h; exact eraseMaxLt_of_not_exists h]

/-- `eraseMax` erases `y₁` when `y₁ ∈ A` is the maximum compatible element below `x`. -/
theorem eraseMax_eq_erase (strict : Bool) {A : Multiset α} {x y₁ : α}
    (hy₁ : y₁ ∈ A) (hy₁x : if strict then y₁ < x else y₁ ≤ x)
    (hmax : ∀ z ∈ A, (if strict then z < x else z ≤ x) → z ≤ y₁) :
    eraseMax strict A x = A.erase y₁ := by
  cases strict
  · exact eraseMaxLe_eq_erase hy₁ hy₁x hmax
  · exact eraseMaxLt_eq_erase hy₁ hy₁x hmax

/-- Unified `PaperLib.Multiset.DomLe` preservation under maximum-element deletion. -/
theorem DomLe.erase_max_of_erase (strict : Bool) {A₁ A₂ A₂' : Multiset α} (h : DomLe A₁ A₂)
    (x : α) (hA₂ : A₂' = A₂ ∨ ∃ y₂ ∈ A₂, (if strict then y₂ < x else y₂ ≤ x) ∧ A₂' = A₂.erase y₂) :
    DomLe (eraseMax strict A₁ x) A₂' := by
  cases strict <;> [exact h.erase_max_le_of_erase_le x hA₂; exact h.erase_max_lt_of_erase_lt x hA₂]

/-- Unified `PaperLib.Multiset.DomLe` preservation under greedy Hammersley deletion-insertion
steps. -/
theorem DomLe.greedyHammersleyStep_of_strict (strict : Bool) {A₁ A₂ A₂' : Multiset α}
    (h : DomLe A₁ A₂) (x : α) (k : ℕ)
    (hA₂ : A₂' = A₂ + k • {x} ∨
      ∃ y₂ ∈ A₂, (if strict then y₂ < x else y₂ ≤ x) ∧ A₂' = A₂.erase y₂ + k • {x}) :
    DomLe (eraseMax strict A₁ x + k • {x}) A₂' := by
  cases strict
  · exact h.greedyHammersleyStep_le x k hA₂
  · exact h.greedyHammersleyStep x k hA₂

end EraseMaxLe

end PaperLib.Multiset

namespace PaperLib.HeapForest

section GreedyParentMaps

/-- Edge comparison relation parameterized by `strict : Bool`: `<` if `true`, `≤` if `false`. -/
@[expose] def orderRel {α : Type*} [LinearOrder α] (strict : Bool) : α → α → Prop :=
  if strict then (· < ·) else (· ≤ ·)

theorem orderRel_def {α : Type*} [LinearOrder α] (strict : Bool) :
    (orderRel strict : α → α → Prop) = if strict then (· < ·) else (· ≤ ·) := rfl

theorem orderRel_apply {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) :
    orderRel strict a b ↔ if strict then a < b else a ≤ b := by cases strict <;> rfl

@[simp, grind =] theorem orderRel_true {α : Type*} [LinearOrder α] :
    (orderRel true : α → α → Prop) = (· < ·) := rfl

@[simp, grind =] theorem orderRel_false {α : Type*} [LinearOrder α] :
    (orderRel false : α → α → Prop) = (· ≤ ·) := rfl

namespace HeapForestParentMap

/-- Boolean edge comparison helper matching `orderRel strict`. -/
@[expose] def relBool {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) : Bool :=
  if strict then decide (a < b) else decide (a ≤ b)

private lemma relBool_eq_true {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) :
    relBool strict a b = true ↔ orderRel strict a b := by cases strict <;> simp [relBool]

/-- Boolean check that slot `(p, c)` is unused among vertices `j.val < m` in `prev`. -/
@[expose] def isSlotFreeBool {k n : ℕ} (prev : Fin n → Option (Fin n × Fin k))
    (m : ℕ) (p : Fin n) (c : Fin k) : Bool :=
  (List.finRange n).all fun j ↦ decide (m ≤ j.val) || (prev j != some (p, c))

private lemma isSlotFreeBool_eq_true {k n : ℕ} (prev : Fin n → Option (Fin n × Fin k))
    (m : ℕ) (p : Fin n) (c : Fin k) :
    isSlotFreeBool prev m p c = true ↔ ∀ j : Fin n, j.val < m → prev j ≠ some (p, c) := by
  simp only [isSlotFreeBool, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact ⟨fun h j hj ↦ (h j).resolve_left (by omega),
    fun h j ↦ if hmj : m ≤ j.val then Or.inl hmj else Or.inr (h j (by omega))⟩

/-- Total preorder comparing candidate parent slots `(p, c)` by key `X p`, then `p.val`, then
reverse child index `c.val`. -/
@[expose] def slotLeBool {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α)
    (a b : Fin n × Fin k) : Bool :=
  decide (X a.1 < X b.1) || (decide (X a.1 = X b.1) &&
    (decide (a.1.val < b.1.val) || (decide (a.1 = b.1) && decide (b.2.val ≤ a.2.val))))

private lemma slotLeBool_refl {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α)
    (a : Fin n × Fin k) : slotLeBool X a a = true := by simp [slotLeBool]

private lemma slotLeBool_key_le {α : Type*} [LinearOrder α] {k n : ℕ} {X : Fin n → α}
    {a b : Fin n × Fin k} (h : slotLeBool X a b = true) : X a.1 ≤ X b.1 := by
  simp only [slotLeBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]

private lemma slotLeBool_total {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α)
    (a b : Fin n × Fin k) : slotLeBool X a b = true ∨ slotLeBool X b a = true := by
  simp only [slotLeBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases lt_trichotomy (X a.1) (X b.1) with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy a.1.val b.1.val with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
    · have hab : a.1 = b.1 := Fin.ext h2
      rcases le_total b.2.val a.2.val with h3 | h3
      · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨hab, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨hab.symm, h3⟩⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, Or.inl h2⟩)
  · exact Or.inr (Or.inl h1)

private lemma slotLeBool_trans {α : Type*} [LinearOrder α] {k n : ℕ} {X : Fin n → α}
    {a b c : Fin n × Fin k} (hab : slotLeBool X a b = true)
    (hbc : slotLeBool X b c = true) : slotLeBool X a c = true := by
  simp only [slotLeBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨h1, hab⟩ <;> rcases hbc with h2 | ⟨h2, hbc⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · refine Or.inr ⟨h1.trans h2, ?_⟩
    rcases hab with h3 | ⟨h3, h4⟩ <;> rcases hbc with h5 | ⟨h5, h6⟩ <;>
      first | exact Or.inl (lt_trans h3 h5) | exact Or.inl (h5 ▸ h3) | exact Or.inl (h3 ▸ h5) |
        exact Or.inr ⟨h3.trans h5, le_trans h6 h4⟩

/-- Fold step selecting the best candidate slot `(p, c)` according to `slotLeBool X`. -/
@[expose] def stepBestSlot {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α)
    (cand : Fin n → Fin k → Bool) (acc : Option (Fin n × Fin k))
    (pc : Fin n × Fin k) : Option (Fin n × Fin k) :=
  if cand pc.1 pc.2 then match acc with
    | none => some pc
    | some best => if slotLeBool X pc best then some best else some pc
  else acc

/-- Deterministic choice of candidate slot `(p, c)` maximizing `X p` (tie-breaking by largest
`p` and smallest `c`). -/
@[expose] def chooseMaxSlot {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α)
    (cand : Fin n → Fin k → Bool) : Option (Fin n × Fin k) :=
  ((List.finRange n).flatMap fun p ↦ (List.finRange k).map fun c ↦ (p, c)).foldl
    (stepBestSlot X cand) none

private def FoldSlotInv {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α)
    (cand : Fin n → Fin k → Bool) (seen : List (Fin n × Fin k)) : Option (Fin n × Fin k) → Prop
  | none => ∀ q ∈ seen, cand q.1 q.2 = false
  | some best =>
    cand best.1 best.2 = true ∧ ∀ q ∈ seen, cand q.1 q.2 = true → slotLeBool X q best = true

private lemma foldl_stepBestSlot_inv {α : Type*} [LinearOrder α] {k n : ℕ} (X : Fin n → α)
    (cand : Fin n → Fin k → Bool) (L seen : List (Fin n × Fin k))
    (acc : Option (Fin n × Fin k)) (hacc : FoldSlotInv X cand seen acc) :
    FoldSlotInv X cand (L.reverse ++ seen) (L.foldl (stepBestSlot X cand) acc) := by
  induction L generalizing seen acc with
  | nil => simpa using hacc
  | cons pc rest ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    refine ih (pc :: seen) (stepBestSlot X cand acc pc) ?_
    by_cases hc : cand pc.1 pc.2 = true
    · cases acc with
      | none =>
        simp only [stepBestSlot, hc, ↓reduceIte, FoldSlotInv, true_and]
        exact fun q hq hqc ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ slotLeBool_refl X q)
          (fun h ↦ absurd hqc (Bool.eq_false_iff.mp (hacc q h)))
      | some best =>
        rcases hacc with ⟨hbest, hmax⟩
        by_cases hb : slotLeBool X pc best = true
        · simp only [stepBestSlot, hc, ↓reduceIte, hb, FoldSlotInv]
          exact ⟨hbest, fun q hq hqc ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ hb)
            (fun h ↦ hmax q h hqc)⟩
        · have hbf : slotLeBool X pc best = false := Bool.eq_false_iff.mpr hb
          have hbp : slotLeBool X best pc = true := (slotLeBool_total X pc best).resolve_left hb
          simp only [stepBestSlot, hc, ↓reduceIte, hbf, FoldSlotInv]
          exact ⟨hc, fun q hq hqc ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ slotLeBool_refl X q)
            (fun h ↦ slotLeBool_trans (hmax q h hqc) hbp)⟩
    · have hcf : cand pc.1 pc.2 = false := Bool.eq_false_iff.mpr hc
      simp only [stepBestSlot, hcf, Bool.false_eq_true, ↓reduceIte]
      cases acc with
      | none =>
        exact fun q hq ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ hcf) (hacc q)
      | some best =>
        exact ⟨hacc.1, fun q hq hqc ↦ (List.mem_cons.mp hq).elim (fun h ↦ absurd (h ▸ hqc) hc)
          (fun h ↦ hacc.2 q h hqc)⟩

private lemma chooseMaxSlot_eq_none {α : Type*} [LinearOrder α] {k n : ℕ} {X : Fin n → α}
    {cand : Fin n → Fin k → Bool} (h : chooseMaxSlot X cand = none) (p : Fin n) (c : Fin k) :
    cand p c = false := by
  have hinv := foldl_stepBestSlot_inv X cand
    ((List.finRange n).flatMap fun p' ↦ (List.finRange k).map fun c' ↦ (p', c')) [] none
    (by simp [FoldSlotInv])
  rw [chooseMaxSlot] at h; rw [h, FoldSlotInv] at hinv; exact hinv (p, c) (by simp)

private lemma chooseMaxSlot_eq_some {α : Type*} [LinearOrder α] {k n : ℕ} {X : Fin n → α}
    {cand : Fin n → Fin k → Bool} {p₁ : Fin n} {c₁ : Fin k}
    (h : chooseMaxSlot X cand = some (p₁, c₁)) :
    cand p₁ c₁ = true ∧ ∀ p : Fin n, ∀ c : Fin k, cand p c = true → X p ≤ X p₁ := by
  have hinv := foldl_stepBestSlot_inv X cand
    ((List.finRange n).flatMap fun p' ↦ (List.finRange k).map fun c' ↦ (p', c')) [] none
    (by simp [FoldSlotInv])
  rw [chooseMaxSlot] at h; rw [h, FoldSlotInv] at hinv
  exact ⟨hinv.1, fun p c hpc ↦ slotLeBool_key_le (hinv.2 (p, c) (by simp) hpc)⟩

/-- Single greedy step assigning the parent slot of vertex `m` (if `m < n`) given `prev`. -/
@[expose] def greedyStepParentOf {α : Type*} [LinearOrder α] (k n : ℕ) (strict : Bool)
    (X : Fin n → α) (signOk : Fin n → Fin n → Bool) (m : ℕ)
    (prev : Fin n → Option (Fin n × Fin k)) : Fin n → Option (Fin n × Fin k) :=
  if hm : m < n then
    let i : Fin n := ⟨m, hm⟩
    let choice := chooseMaxSlot X fun p c ↦
      decide (p.val < m) && signOk p i && relBool strict (X p) (X i) && isSlotFreeBool prev m p c
    fun j ↦ if j = i then choice else prev j
  else prev

/-- Prefix recursion constructing the greedy parent map over the first `m` vertices. -/
@[expose] def greedyPrefixParentOf {α : Type*} [LinearOrder α] (k n : ℕ) (strict : Bool)
    (X : Fin n → α) (signOk : Fin n → Fin n → Bool) : ℕ → Fin n → Option (Fin n × Fin k)
  | 0 => fun _ ↦ none
  | m + 1 => greedyStepParentOf k n strict X signOk m (greedyPrefixParentOf k n strict X signOk m)

private lemma greedyPrefixParentOf_eq_of_lt {α : Type*} [LinearOrder α] (k n : ℕ)
    (strict : Bool) (X : Fin n → α) (signOk : Fin n → Fin n → Bool)
    (m : ℕ) {j : Fin n} (hj : j.val < m) :
    greedyPrefixParentOf k n strict X signOk (m + 1) j =
      greedyPrefixParentOf k n strict X signOk m j := by
  rw [greedyPrefixParentOf, greedyStepParentOf]; by_cases hm : m < n
  · have hne : j ≠ ⟨m, hm⟩ := fun h ↦ by have hval : j.val = m := congrArg Fin.val h; omega
    simp [hm, hne]
  · simp [hm]

private lemma greedyPrefixParentOf_eq_self_of_lt {α : Type*} [LinearOrder α] (k n : ℕ)
    (strict : Bool) (X : Fin n → α) (signOk : Fin n → Fin n → Bool)
    {m m' : ℕ} (hmm' : m ≤ m') {j : Fin n} (hj : j.val < m) :
    greedyPrefixParentOf k n strict X signOk m' j =
      greedyPrefixParentOf k n strict X signOk m j := by
  induction m' with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ m' ih =>
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · rfl
    · have hm' : m ≤ m' := by omega
      rw [greedyPrefixParentOf_eq_of_lt k n strict X signOk m' (lt_of_lt_of_le hj hm'), ih hm']

private lemma greedyPrefixParentOf_at_step {α : Type*} [LinearOrder α] (k n : ℕ)
    (strict : Bool) (X : Fin n → α) (signOk : Fin n → Fin n → Bool) (i : Fin n) :
    greedyPrefixParentOf k n strict X signOk n i =
      chooseMaxSlot X fun p c ↦
        decide (p.val < i.val) && signOk p i && relBool strict (X p) (X i) &&
          isSlotFreeBool (greedyPrefixParentOf k n strict X signOk n) i.val p c := by
  rw [greedyPrefixParentOf_eq_self_of_lt k n strict X signOk i.isLt (Nat.lt_succ_self i.val),
    greedyPrefixParentOf, greedyStepParentOf]
  simp only [i.isLt, ↓reduceDIte, Fin.eta, ↓reduceIte]; congr 1; ext p c; congr 1
  rw [Bool.eq_iff_iff, isSlotFreeBool_eq_true, isSlotFreeBool_eq_true]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [greedyPrefixParentOf_eq_self_of_lt k n strict X signOk i.isLt.le hj]; exact h j hj
  · rw [← greedyPrefixParentOf_eq_self_of_lt k n strict X signOk i.isLt.le hj]; exact h j hj

private lemma greedyPrefixParentOf_eq_none_spec {α : Type*} [LinearOrder α] (k n : ℕ)
    (strict : Bool) (X : Fin n → α) (signOk : Fin n → Fin n → Bool) {i : Fin n}
    (h : greedyPrefixParentOf k n strict X signOk n i = none) :
    ¬ ∃ (p : Fin n) (c : Fin k), p.val < i.val ∧ signOk p i = true ∧
      orderRel strict (X p) (X i) ∧ ∀ j : Fin n, j.val < i.val →
        greedyPrefixParentOf k n strict X signOk n j ≠ some (p, c) := by
  rw [greedyPrefixParentOf_at_step] at h; rintro ⟨p, c, hpi, hsign, hrel, hfree⟩
  have hfalse := chooseMaxSlot_eq_none h p c
  simp only [Bool.and_eq_false_eq_eq_false_or_eq_false, decide_eq_false_iff_not, not_lt] at hfalse
  rcases hfalse with ((h1 | h2) | h3) | h4
  · omega
  · exact absurd hsign (by simp [h2])
  · exact absurd ((relBool_eq_true strict (X p) (X i)).mpr hrel) (by simp [h3])
  · exact absurd ((isSlotFreeBool_eq_true _ i.val p c).mpr hfree) (by simp [h4])

private lemma greedyPrefixParentOf_eq_some_spec {α : Type*} [LinearOrder α] (k n : ℕ)
    (strict : Bool) (X : Fin n → α) (signOk : Fin n → Fin n → Bool)
    {i p₁ : Fin n} {c₁ : Fin k}
    (h : greedyPrefixParentOf k n strict X signOk n i = some (p₁, c₁)) :
    p₁.val < i.val ∧ signOk p₁ i = true ∧ orderRel strict (X p₁) (X i) ∧
      (∀ j : Fin n, j.val < i.val →
        greedyPrefixParentOf k n strict X signOk n j ≠ some (p₁, c₁)) ∧
      (∀ (p : Fin n) (c : Fin k), p.val < i.val → signOk p i = true →
        orderRel strict (X p) (X i) →
        (∀ j : Fin n, j.val < i.val →
          greedyPrefixParentOf k n strict X signOk n j ≠ some (p, c)) → X p ≤ X p₁) := by
  rw [greedyPrefixParentOf_at_step] at h; obtain ⟨hcand, hmax⟩ := chooseMaxSlot_eq_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, relBool_eq_true, isSlotFreeBool_eq_true] at hcand
  rcases hcand with ⟨⟨⟨hp₁i, hsign₁⟩, hrel₁⟩, hfree₁⟩
  refine ⟨hp₁i, hsign₁, hrel₁, hfree₁, fun p c hpi hsign hrel hfree ↦ hmax p c ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, relBool_eq_true, isSlotFreeBool_eq_true]
  exact ⟨⟨⟨hpi, hsign⟩, hrel⟩, hfree⟩

private lemma isHeapForestParentMap_greedyPrefixParentOf {α : Type*} [LinearOrder α] (k n : ℕ)
    (strict : Bool) (X : Fin n → α) (signOk : Fin n → Fin n → Bool) :
    IsHeapForestParentMap k (orderRel strict) X
      { parentOf := greedyPrefixParentOf k n strict X signOk n } := by
  refine ⟨fun i p c hpc ↦ ?_, fun i j pc hi hj ↦ ?_⟩
  · obtain ⟨hpi, _, hrel, _⟩ := greedyPrefixParentOf_eq_some_spec k n strict X signOk hpc
    exact ⟨hpi, hrel⟩
  · rcases lt_trichotomy i.val j.val with hij | hij | hji
    · exact absurd hi ((greedyPrefixParentOf_eq_some_spec k n strict X signOk hj).2.2.2.1 i hij)
    · exact Fin.ext hij
    · exact absurd hj ((greedyPrefixParentOf_eq_some_spec k n strict X signOk hi).2.2.2.1 j hji)

/-- Computable `List.countP` formula for `HeapForestParentMap.treeCount`. -/
theorem treeCount_eq_countP {k n : ℕ} (w : HeapForestParentMap k n) :
    w.treeCount = (List.finRange n).countP fun i ↦ w.parentOf i == none := by
  rw [treeCount_eq_card_roots, roots_def]
  change (Multiset.filter (fun i ↦ w.parentOf i = none) ↑(List.finRange n)).card = _
  rw [← Multiset.countP_eq_card_filter, Multiset.coe_countP]
  congr 1; ext i; cases w.parentOf i <;> rfl

end HeapForestParentMap

open HeapForestParentMap

/-- Deterministic greedy $k$-ary heap-forest parent-pointer map for `X : Fin n → α`. -/
@[expose] def greedyHeapParentMap {α : Type*} [LinearOrder α] (k : ℕ) (strict : Bool := false)
    {n : ℕ} (X : Fin n → α) : HeapForestParentMap k n where
  parentOf := greedyPrefixParentOf k n strict X (fun _ _ ↦ true) n

/-- Definitional unfolding of `PaperLib.HeapForest.greedyHeapParentMap`. -/
theorem greedyHeapParentMap_def {α : Type*} [LinearOrder α] (k : ℕ) (strict : Bool) {n : ℕ}
    (X : Fin n → α) : greedyHeapParentMap k strict X =
      { parentOf := greedyPrefixParentOf k n strict X (fun _ _ ↦ true) n } := rfl

/-- Deterministic greedy signed $k$-ary heap-forest parent-pointer map for `(X, τ)`. -/
@[expose] def greedySignedHeapParentMap {α : Type*} [LinearOrder α] (k : ℕ) (strict : Bool := false)
    {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool) : HeapForestParentMap k n where
  parentOf := greedyPrefixParentOf k n strict X (fun p i ↦ τ p == !(τ i)) n

/-- Definitional unfolding of `PaperLib.HeapForest.greedySignedHeapParentMap`. -/
theorem greedySignedHeapParentMap_def {α : Type*} [LinearOrder α] (k : ℕ) (strict : Bool)
    {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool) : greedySignedHeapParentMap k strict X τ =
      { parentOf := greedyPrefixParentOf k n strict X (fun p i ↦ τ p == !(τ i)) n } := rfl

/-- The greedy unsigned construction produces a valid $k$-ary heap forest. -/
theorem isHeapForestParentMap_greedyHeapParentMap {α : Type*} [LinearOrder α] (k : ℕ)
    (strict : Bool) {n : ℕ} (X : Fin n → α) :
    IsHeapForestParentMap k (orderRel strict) X (greedyHeapParentMap k strict X) :=
  isHeapForestParentMap_greedyPrefixParentOf k n strict X (fun _ _ ↦ true)

/-- The greedy signed construction produces a valid signed $k$-ary heap forest. -/
theorem isSignedHeapForestParentMap_greedySignedHeapParentMap {α : Type*} [LinearOrder α]
    (k : ℕ) (strict : Bool) {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool) :
    IsSignedHeapForestParentMap k (orderRel strict) X τ
      (greedySignedHeapParentMap k strict X τ) := by
  refine ⟨isHeapForestParentMap_greedyPrefixParentOf k n strict X _, fun i p c hpc ↦ ?_⟩
  obtain ⟨_, hsign, _⟩ := greedyPrefixParentOf_eq_some_spec k n strict X _ hpc
  rw [beq_iff_eq] at hsign; cases h1 : τ p <;> cases h2 : τ i <;> simp_all

end GreedyParentMaps

section SlotMultisetsAndOptimality

open HeapForestParentMap

/-- Free child slots `(p, c)` available after the first `m` vertices in `w` with `τ p = b`. -/
@[expose] def signedFreeSlots {k n : ℕ} (τ : Fin n → Bool) (w : HeapForestParentMap k n)
    (m : ℕ) (b : Bool) : Finset (Fin n × Fin k) := Finset.univ.filter fun pc ↦
  pc.1.val < m ∧ τ pc.1 = b ∧ ∀ i : Fin n, i.val < m → w.parentOf i ≠ some pc

theorem signedFreeSlots_def {k n : ℕ} (τ : Fin n → Bool) (w : HeapForestParentMap k n)
    (m : ℕ) (b : Bool) : signedFreeSlots τ w m b = Finset.univ.filter fun pc ↦
      pc.1.val < m ∧ τ pc.1 = b ∧ ∀ i : Fin n, i.val < m → w.parentOf i ≠ some pc := rfl

@[simp, grind =] theorem mem_signedFreeSlots {k n : ℕ} {τ : Fin n → Bool}
    {w : HeapForestParentMap k n} {m : ℕ} {b : Bool} {pc : Fin n × Fin k} :
    pc ∈ signedFreeSlots τ w m b ↔ pc.1.val < m ∧ τ pc.1 = b ∧
      ∀ i : Fin n, i.val < m → w.parentOf i ≠ some pc := by simp [signedFreeSlots]

@[simp, grind =] theorem signedFreeSlots_zero {k n : ℕ} (τ : Fin n → Bool)
    (w : HeapForestParentMap k n) (b : Bool) : signedFreeSlots τ w 0 b = ∅ := by ext pc; simp

/-- Multiset of key values `X p` over all free child slots `(p, c)` in `signedFreeSlots τ w m b`. -/
@[expose] def signedSlotMultiset {α : Type*} {k n : ℕ} (X : Fin n → α) (τ : Fin n → Bool)
    (w : HeapForestParentMap k n) (m : ℕ) (b : Bool) : Multiset α :=
  (signedFreeSlots τ w m b).val.map (fun pc ↦ X pc.1)

theorem signedSlotMultiset_def {α : Type*} {k n : ℕ} (X : Fin n → α) (τ : Fin n → Bool)
    (w : HeapForestParentMap k n) (m : ℕ) (b : Bool) :
    signedSlotMultiset X τ w m b = (signedFreeSlots τ w m b).val.map (fun pc ↦ X pc.1) := rfl

@[simp, grind =] theorem signedSlotMultiset_zero {α : Type*} {k n : ℕ} (X : Fin n → α)
    (τ : Fin n → Bool) (w : HeapForestParentMap k n) (b : Bool) :
    signedSlotMultiset X τ w 0 b = 0 := by simp [signedSlotMultiset]

@[simp, grind =] theorem card_signedSlotMultiset {α : Type*} {k n : ℕ} (X : Fin n → α)
    (τ : Fin n → Bool) (w : HeapForestParentMap k n) (m : ℕ) (b : Bool) :
    (signedSlotMultiset X τ w m b).card = (signedFreeSlots τ w m b).card := by
  simp [signedSlotMultiset]

/-- Finset of all free child slots `(p, c)` available after processing the first `m` vertices. -/
@[expose] def freeSlots {k n : ℕ} (w : HeapForestParentMap k n) (m : ℕ) : Finset (Fin n × Fin k) :=
  Finset.univ.filter fun pc ↦ pc.1.val < m ∧ ∀ i : Fin n, i.val < m → w.parentOf i ≠ some pc

theorem freeSlots_def {k n : ℕ} (w : HeapForestParentMap k n) (m : ℕ) : freeSlots w m =
    Finset.univ.filter fun pc ↦ pc.1.val < m ∧ ∀ i : Fin n, i.val < m → w.parentOf i ≠ some pc :=
  rfl

@[simp, grind =] theorem mem_freeSlots {k n : ℕ} {w : HeapForestParentMap k n} {m : ℕ}
    {pc : Fin n × Fin k} : pc ∈ freeSlots w m ↔
      pc.1.val < m ∧ ∀ i : Fin n, i.val < m → w.parentOf i ≠ some pc := by simp [freeSlots]

@[simp, grind =] theorem freeSlots_zero {k n : ℕ} (w : HeapForestParentMap k n) :
    freeSlots w 0 = ∅ := by ext pc; simp

/-- Multiset of key values `X p` over all free child slots `(p, c)` in `freeSlots w m`. -/
@[expose] def slotMultiset {α : Type*} {k n : ℕ} (X : Fin n → α) (w : HeapForestParentMap k n)
    (m : ℕ) : Multiset α := (freeSlots w m).val.map (fun pc ↦ X pc.1)

theorem slotMultiset_def {α : Type*} {k n : ℕ} (X : Fin n → α) (w : HeapForestParentMap k n)
    (m : ℕ) : slotMultiset X w m = (freeSlots w m).val.map (fun pc ↦ X pc.1) := rfl

@[simp, grind =] theorem slotMultiset_zero {α : Type*} {k n : ℕ} (X : Fin n → α)
    (w : HeapForestParentMap k n) : slotMultiset X w 0 = 0 := by simp [slotMultiset]

@[simp, grind =] theorem card_slotMultiset {α : Type*} {k n : ℕ} (X : Fin n → α)
    (w : HeapForestParentMap k n) (m : ℕ) :
    (slotMultiset X w m).card = (freeSlots w m).card := by simp [slotMultiset]

/-- Partition of `freeSlots` into `false`- and `true`-polarized `signedFreeSlots`. -/
theorem card_freeSlots_eq_add_signedFreeSlots {k n : ℕ} (τ : Fin n → Bool)
    (w : HeapForestParentMap k n) (m : ℕ) : (freeSlots w m).card =
      (signedFreeSlots τ w m false).card + (signedFreeSlots τ w m true).card := by
  have hunion : freeSlots w m = signedFreeSlots τ w m false ∪ signedFreeSlots τ w m true := by
    ext pc; simp only [mem_freeSlots, Finset.mem_union, mem_signedFreeSlots]; cases τ pc.1 <;> simp
  have hdisj : Disjoint (signedFreeSlots τ w m false) (signedFreeSlots τ w m true) := by
    rw [Finset.disjoint_left]; intro pc h1 h2; simp only [mem_signedFreeSlots] at h1 h2
    exact Bool.false_ne_true (h1.2.1.symm.trans h2.2.1)
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Partition of `(slotMultiset X w m).card` into the two polarities of `signedSlotMultiset`. -/
theorem card_slotMultiset_eq_add_signedSlotMultiset {α : Type*} {k n : ℕ} (X : Fin n → α)
    (τ : Fin n → Bool) (w : HeapForestParentMap k n) (m : ℕ) : (slotMultiset X w m).card =
      (signedSlotMultiset X τ w m false).card + (signedSlotMultiset X τ w m true).card := by
  simpa using card_freeSlots_eq_add_signedFreeSlots τ w m

/-- Exact slot-counting identity for any valid $k$-ary heap forest: the number of free child
slots plus the number of non-root vertices `n - w.treeCount` equals `n * k`. -/
theorem card_freeSlots_add_sub_treeCount {α : Type*} {k : ℕ} {r : α → α → Prop} {n : ℕ}
    {X : Fin n → α} {w : HeapForestParentMap k n} (hw : IsHeapForestParentMap k r X w) :
    (freeSlots w n).card + (n - w.treeCount) = n * k := by
  let occ : Finset (Fin n × Fin k) := Finset.univ.biUnion fun i : Fin n ↦ (w.parentOf i).toFinset
  have hocc_card : occ.card = n - w.treeCount := by
    rw [Finset.card_biUnion]
    · have hsum : (∑ i : Fin n, (w.parentOf i).toFinset.card) = (Finset.univ \ w.roots).card := by
        rw [← Finset.sum_add_sum_compl w.roots (fun i : Fin n ↦ (w.parentOf i).toFinset.card),
          Finset.compl_eq_univ_sdiff]
        have hroots : (∑ i ∈ w.roots, (w.parentOf i).toFinset.card) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [HeapForestParentMap.mem_roots.mp hi]; rfl
        have hnonroots : (∑ i ∈ Finset.univ \ w.roots, (w.parentOf i).toFinset.card) =
            (Finset.univ \ w.roots).card := by
          rw [Finset.sum_congr (g := fun _ ↦ 1) rfl (fun i hi ↦ by
            rw [Finset.mem_sdiff, HeapForestParentMap.mem_roots] at hi
            cases hpi : w.parentOf i with
            | none => exact absurd hpi hi.2
            | some pc => simp),
            Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
        rw [hroots, zero_add, hnonroots]
      rw [hsum, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
        HeapForestParentMap.treeCount_eq_card_roots]
    · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro pc hpi hpj
      simp only [Option.mem_toFinset] at hpi hpj; exact hij (hw.inj_of_some hpi hpj)
  have hunion : freeSlots w n ∪ occ = Finset.univ := by
    ext pc; simp only [occ, Finset.mem_union, mem_freeSlots, Finset.mem_biUnion, Finset.mem_univ,
      Option.mem_toFinset, true_and, iff_true]
    exact by_cases (fun (h : ∃ i : Fin n, w.parentOf i = some pc) ↦ Or.inr h)
      (fun h ↦ by push Not at h; exact Or.inl ⟨pc.1.isLt, fun i _ ↦ h i⟩)
  have hdisj : Disjoint (freeSlots w n) occ := by
    rw [Finset.disjoint_left]; intro pc hfree hocc; simp only [mem_freeSlots] at hfree
    simp only [occ, Finset.mem_biUnion, Finset.mem_univ, Option.mem_toFinset, true_and] at hocc
    rcases hocc with ⟨i, hi⟩; exact hfree.2 i i.isLt hi
  have huniv := Finset.card_union_of_disjoint hdisj
  rw [hunion, hocc_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at huniv
  omega

/-- Exact slot-counting identity for `slotMultiset`. -/
theorem card_slotMultiset_add_sub_treeCount {α : Type*} {k : ℕ} {r : α → α → Prop} {n : ℕ}
    (X : Fin n → α) {w : HeapForestParentMap k n} (hw : IsHeapForestParentMap k r X w) :
    (slotMultiset X w n).card + (n - w.treeCount) = n * k := by
  simpa using card_freeSlots_add_sub_treeCount hw

/-- Exact signed slot-counting identity. -/
theorem card_signedSlotMultiset_add_sub_treeCount {α : Type*} {k : ℕ} {r : α → α → Prop} {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) {w : HeapForestParentMap k n}
    (hw : IsHeapForestParentMap k r X w) :
    (signedSlotMultiset X τ w n false).card + (signedSlotMultiset X τ w n true).card +
      (n - w.treeCount) = n * k := by
  rw [← card_slotMultiset_eq_add_signedSlotMultiset X τ w n]
  exact card_slotMultiset_add_sub_treeCount X hw

/-- Rearranged signed slot-counting identity for positive arity `1 ≤ k`. -/
theorem treeCount_add_pred_mul_eq_card_signedSlotMultiset {α : Type*} {k : ℕ} {r : α → α → Prop}
    {n : ℕ} (hk : 1 ≤ k) (X : Fin n → α) (τ : Fin n → Bool) {w : HeapForestParentMap k n}
    (hw : IsHeapForestParentMap k r X w) :
    w.treeCount + (k - 1) * n =
      (signedSlotMultiset X τ w n false).card + (signedSlotMultiset X τ w n true).card := by
  have hslot := card_signedSlotMultiset_add_sub_treeCount X τ hw; have htc := w.treeCount_le
  have hnk : n * k = n + (k - 1) * n := by
    cases k with | zero => omega | succ k' => simp [Nat.mul_succ, Nat.add_comm, Nat.mul_comm]
  omega

private def newSlotsOf {k n : ℕ} (i : Fin n) : Finset (Fin n × Fin k) :=
  Finset.univ.image fun c : Fin k ↦ (i, c)

private lemma map_newSlotsOf {α : Type*} {k n : ℕ} (X : Fin n → α) (i : Fin n) :
    ((newSlotsOf (k := k) i).val.map fun pc ↦ X pc.1) = k • {X i} := by
  have hinj : Function.Injective (fun c : Fin k ↦ (i, c)) := fun c₁ c₂ h ↦ (Prod.ext_iff.mp h).2
  rw [newSlotsOf, Finset.image_val, Multiset.dedup_eq_self.mpr
    ((Finset.univ : Finset (Fin k)).nodup.map hinj), Multiset.map_map]
  simp [Multiset.map_const', Multiset.nsmul_singleton]

private lemma filter_newSlotsOf_same {k n : ℕ} (τ : Fin n → Bool) (i : Fin n) :
    ((newSlotsOf (k := k) i).filter fun pc ↦ τ pc.1 = τ i) = newSlotsOf i := by
  ext pc; simp only [Finset.mem_filter, newSlotsOf, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_left_iff_imp]; rintro ⟨c, rfl⟩; rfl

private lemma filter_newSlotsOf_opp {k n : ℕ} (τ : Fin n → Bool) (i : Fin n) :
    ((newSlotsOf (k := k) i).filter fun pc ↦ τ pc.1 = !(τ i)) = ∅ := by
  ext pc; simp only [Finset.mem_filter, newSlotsOf, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and]; rintro ⟨c, rfl⟩; simp

private lemma map_finset_union_disjoint {α β : Type*} [DecidableEq α] {s t : Finset α}
    (hdisj : Disjoint s t) (f : α → β) : (s ∪ t).val.map f = s.val.map f + t.val.map f := by
  have hval : (s ∪ t).val = s.val + t.val := by
    rw [Multiset.ext]; intro a
    rw [Multiset.count_add, Multiset.count_eq_of_nodup (s ∪ t).nodup,
      Multiset.count_eq_of_nodup s.nodup, Multiset.count_eq_of_nodup t.nodup]
    simp only [Finset.mem_val, Finset.mem_union]
    by_cases has : a ∈ s <;> by_cases hat : a ∈ t
    · exact absurd hat (Finset.disjoint_left.mp hdisj has)
    · simp [has, hat]
    · simp [has, hat]
    · simp [has, hat]
  rw [hval, Multiset.map_add]

private lemma map_finset_erase_of_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {a : α} (ha : a ∈ s) (f : α → β) :
    (s.erase a).val.map f = (s.val.map f).erase (f a) := by
  rw [Finset.erase_val]
  conv_rhs => rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.erase_cons_head]

private lemma mem_signedSlotMultiset_iff {α : Type*} {k n : ℕ} (X : Fin n → α)
    (τ : Fin n → Bool) (w : HeapForestParentMap k n) (m : ℕ) (b : Bool) (z : α) :
    z ∈ signedSlotMultiset X τ w m b ↔ ∃ (p : Fin n) (c : Fin k), p.val < m ∧ τ p = b ∧
      (∀ j : Fin n, j.val < m → w.parentOf j ≠ some (p, c)) ∧ X p = z := by
  simp only [signedSlotMultiset, Multiset.mem_map, Finset.mem_val, mem_signedFreeSlots, Prod.exists]
  tauto

private lemma mem_slotMultiset_iff {α : Type*} {k n : ℕ} (X : Fin n → α)
    (w : HeapForestParentMap k n) (m : ℕ) (z : α) : z ∈ slotMultiset X w m ↔
      ∃ (p : Fin n) (c : Fin k), p.val < m ∧
        (∀ j : Fin n, j.val < m → w.parentOf j ≠ some (p, c)) ∧ X p = z := by
  simp only [slotMultiset, Multiset.mem_map, Finset.mem_val, mem_freeSlots, Prod.exists]; tauto

private lemma signedFreeSlots_eq_filter {k n : ℕ} (τ : Fin n → Bool)
    (w : HeapForestParentMap k n) (m : ℕ) (b : Bool) :
    signedFreeSlots τ w m b = (freeSlots w m).filter fun pc ↦ τ pc.1 = b := by
  ext pc; simp only [mem_signedFreeSlots, Finset.mem_filter, mem_freeSlots]; tauto

private lemma freeSlots_succ_none {α : Type*} {k : ℕ} {r : α → α → Prop} {n : ℕ}
    {X : Fin n → α} {w : HeapForestParentMap k n} (hw : IsHeapForestParentMap k r X w)
    (m : ℕ) (hm : m < n) (hnone : w.parentOf ⟨m, hm⟩ = none) :
    let i : Fin n := ⟨m, hm⟩
    freeSlots w (m + 1) = freeSlots w m ∪ newSlotsOf i ∧
      Disjoint (freeSlots w m) (newSlotsOf i) := by
  intro i; refine ⟨?_, ?_⟩
  · ext pc; simp only [mem_freeSlots, Finset.mem_union, newSlotsOf, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hfree⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
      · exact Or.inl ⟨hlt, fun j hj ↦ hfree j (Nat.lt_succ_of_lt hj)⟩
      · exact Or.inr ⟨pc.2, Prod.ext (Fin.ext heq.symm) rfl⟩
    · rintro (⟨hp, hfree⟩ | ⟨c, rfl⟩)
      · refine ⟨Nat.lt_succ_of_lt hp, fun j hj hpar ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hfree j hlt hpar
        · obtain rfl : j = i := Fin.ext heq; exact absurd (hnone.symm.trans hpar) (by simp)
      · exact ⟨Nat.lt_succ_self m, fun j hj hpar ↦ by
          have hlt := hw.parent_lt hpar; dsimp [i] at hlt; omega⟩
  · rw [Finset.disjoint_left]; intro pc h1 h2; simp only [mem_freeSlots, newSlotsOf,
      Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨c, rfl⟩; exact Nat.lt_irrefl m h1.1

private lemma freeSlots_succ_some {α : Type*} {k : ℕ} {r : α → α → Prop} {n : ℕ}
    {X : Fin n → α} {w : HeapForestParentMap k n} (hw : IsHeapForestParentMap k r X w)
    (m : ℕ) (hm : m < n) {p₀ : Fin n} {c₀ : Fin k}
    (hsome : w.parentOf ⟨m, hm⟩ = some (p₀, c₀)) :
    let i : Fin n := ⟨m, hm⟩
    (p₀, c₀) ∈ freeSlots w m ∧ r (X p₀) (X i) ∧
      freeSlots w (m + 1) = (freeSlots w m).erase (p₀, c₀) ∪ newSlotsOf i ∧
      Disjoint ((freeSlots w m).erase (p₀, c₀)) (newSlotsOf i) := by
  intro i
  refine ⟨mem_freeSlots.mpr ⟨hw.parent_lt hsome, fun j hj hpar ↦ by
    have hjeq := hw.inj_of_some hpar hsome
    subst hjeq
    exact Nat.lt_irrefl m hj⟩, hw.parent_rel hsome, ?_, ?_⟩
  · ext pc; simp only [Finset.mem_union, Finset.mem_erase, mem_freeSlots, newSlotsOf,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hfree⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
      · refine Or.inl ⟨fun hpc ↦ ?_, hlt, fun j hj ↦ hfree j (Nat.lt_succ_of_lt hj)⟩
        subst hpc; exact hfree i (Nat.lt_succ_self m) hsome
      · exact Or.inr ⟨pc.2, Prod.ext (Fin.ext heq.symm) rfl⟩
    · rintro (⟨hne, hp, hfree⟩ | ⟨c, rfl⟩)
      · refine ⟨Nat.lt_succ_of_lt hp, fun j hj hpar ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hfree j hlt hpar
        · obtain rfl : j = i := Fin.ext heq; exact hne (Option.some.inj (hpar.symm.trans hsome))
      · exact ⟨Nat.lt_succ_self m, fun j hj hpar ↦ by
          have hlt := hw.parent_lt hpar; dsimp [i] at hlt; omega⟩
  · rw [Finset.disjoint_left]; intro pc h1 h2; simp only [Finset.mem_erase, mem_freeSlots,
      newSlotsOf, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨c, rfl⟩; exact Nat.lt_irrefl m h1.2.1

private lemma signedSlotMultiset_succ_same {α : Type*} {k : ℕ} {r : α → α → Prop} {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) {w : HeapForestParentMap k n}
    (hw : IsSignedHeapForestParentMap k r X τ w) (m : ℕ) (hm : m < n) :
    let i : Fin n := ⟨m, hm⟩
    signedSlotMultiset X τ w (m + 1) (τ i) = signedSlotMultiset X τ w m (τ i) + k • {X i} := by
  intro i
  have hdisj : Disjoint (signedFreeSlots τ w m (τ i)) (newSlotsOf i) := by
    rw [Finset.disjoint_left]; intro pc h1 h2; simp only [mem_signedFreeSlots, newSlotsOf,
      Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨c, rfl⟩; exact Nat.lt_irrefl m h1.1
  have hunion :
      signedFreeSlots τ w (m + 1) (τ i) = signedFreeSlots τ w m (τ i) ∪ newSlotsOf i := by
    rw [signedFreeSlots_eq_filter, signedFreeSlots_eq_filter]
    cases hpar : w.parentOf i with
    | none =>
      rw [(freeSlots_succ_none hw.toHeapForest m hm hpar).1, Finset.filter_union,
        filter_newSlotsOf_same]
    | some pc₀ =>
      rcases pc₀ with ⟨p₀, c₀⟩
      rw [(freeSlots_succ_some hw.toHeapForest m hm hpar).2.2.1, Finset.filter_union,
        filter_newSlotsOf_same]
      congr 1; ext pc; simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨fun hpc ↦ ?_, h1⟩, h2⟩⟩
      subst hpc; exact absurd (hw.sign_eq_not hpar) (by simp [h2])
  rw [signedSlotMultiset, hunion, map_finset_union_disjoint hdisj, ← signedSlotMultiset_def,
    map_newSlotsOf]

private lemma signedSlotMultiset_succ_opp_none {α : Type*} {k : ℕ} {r : α → α → Prop} {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) {w : HeapForestParentMap k n}
    (hw : IsSignedHeapForestParentMap k r X τ w) (m : ℕ) (hm : m < n)
    (hnone : w.parentOf ⟨m, hm⟩ = none) :
    let i : Fin n := ⟨m, hm⟩
    signedSlotMultiset X τ w (m + 1) (!(τ i)) = signedSlotMultiset X τ w m (!(τ i)) := by
  intro i
  rw [signedSlotMultiset, signedFreeSlots_eq_filter,
    (freeSlots_succ_none hw.toHeapForest m hm hnone).1, Finset.filter_union,
    filter_newSlotsOf_opp, Finset.union_empty, ← signedFreeSlots_eq_filter,
    ← signedSlotMultiset_def]

private lemma signedSlotMultiset_succ_opp_some {α : Type*} [DecidableEq α]
    {k : ℕ} {r : α → α → Prop} {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool)
    {w : HeapForestParentMap k n} (hw : IsSignedHeapForestParentMap k r X τ w)
    (m : ℕ) (hm : m < n) {p₀ : Fin n} {c₀ : Fin k}
    (hsome : w.parentOf ⟨m, hm⟩ = some (p₀, c₀)) :
    let i : Fin n := ⟨m, hm⟩
    X p₀ ∈ signedSlotMultiset X τ w m (!(τ i)) ∧ r (X p₀) (X i) ∧
      signedSlotMultiset X τ w (m + 1) (!(τ i)) =
        (signedSlotMultiset X τ w m (!(τ i))).erase (X p₀) := by
  intro i
  obtain ⟨hmem_free, hrel, hunion, _⟩ := freeSlots_succ_some hw.toHeapForest m hm hsome
  have hp₀_sign : τ p₀ = !(τ i) := by
    have hs : τ i = !(τ p₀) := hw.sign_eq_not hsome; cases h1 : τ p₀ <;> simp [hs, h1]
  have hmem_slot : (p₀, c₀) ∈ signedFreeSlots τ w m (!(τ i)) := by
    rw [signedFreeSlots_eq_filter, Finset.mem_filter]; exact ⟨hmem_free, hp₀_sign⟩
  refine ⟨Multiset.mem_map.mpr ⟨(p₀, c₀), hmem_slot, rfl⟩, hrel, ?_⟩
  have herase :
      signedFreeSlots τ w (m + 1) (!(τ i)) = (signedFreeSlots τ w m (!(τ i))).erase (p₀, c₀) := by
    rw [signedFreeSlots_eq_filter, hunion, Finset.filter_union, filter_newSlotsOf_opp,
      Finset.union_empty, Finset.filter_erase, ← signedFreeSlots_eq_filter]
  rw [signedSlotMultiset, herase, map_finset_erase_of_mem hmem_slot, ← signedSlotMultiset_def]

private lemma greedySignedSlotMultiset_succ_opp {α : Type*} [LinearOrder α] (k : ℕ)
    (strict : Bool) {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool) (m : ℕ) (hm : m < n) :
    let G := greedySignedHeapParentMap k strict X τ
    let i : Fin n := ⟨m, hm⟩
    signedSlotMultiset X τ G (m + 1) (!(τ i)) =
      PaperLib.Multiset.eraseMax strict (signedSlotMultiset X τ G m (!(τ i))) (X i) := by
  intro G i
  have hG := isSignedHeapForestParentMap_greedySignedHeapParentMap k strict X τ
  cases hpar : G.parentOf i with
  | none =>
    rw [signedSlotMultiset_succ_opp_none X τ hG m hm hpar]; symm
    refine PaperLib.Multiset.eraseMax_of_not_exists strict ?_; rintro ⟨z, hz, hzx⟩
    rcases (mem_signedSlotMultiset_iff X τ G m (!(τ i)) z).mp hz with
      ⟨p, c, hpm, hsign, hfree, rfl⟩
    exact greedyPrefixParentOf_eq_none_spec k n strict X _ hpar
      ⟨p, c, hpm, by simp [hsign], (orderRel_apply strict _ _).mpr hzx, hfree⟩
  | some pc₁ =>
    rcases pc₁ with ⟨p₁, c₁⟩
    obtain ⟨hmem₁, hrel₁, heq₁⟩ := signedSlotMultiset_succ_opp_some X τ hG m hm hpar
    rw [heq₁]; symm
    refine PaperLib.Multiset.eraseMax_eq_erase strict hmem₁ ((orderRel_apply strict _ _).mp hrel₁)
      ?_
    intro z hz hzx
    rcases (mem_signedSlotMultiset_iff X τ G m (!(τ i)) z).mp hz with
      ⟨p, c, hpm, hsign, hfree, rfl⟩
    exact (greedyPrefixParentOf_eq_some_spec k n strict X _ hpar).2.2.2.2 p c hpm
      (by simp [hsign]) ((orderRel_apply strict _ _).mpr hzx) hfree

/-- Step-by-step `PaperLib.Multiset.DomLe` invariant for signed free-slot multisets. -/
theorem domLe_signedSlotMultiset_greedySignedHeapParentMap {α : Type*} [LinearOrder α]
    (k : ℕ) (strict : Bool) {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool)
    {w : HeapForestParentMap k n} (hw : IsSignedHeapForestParentMap k (orderRel strict) X τ w)
    (m : ℕ) (hm : m ≤ n) (b : Bool) :
    PaperLib.Multiset.DomLe
      (signedSlotMultiset X τ (greedySignedHeapParentMap k strict X τ) m b)
      (signedSlotMultiset X τ w m b) := by
  induction m generalizing b with
  | zero => simp [PaperLib.Multiset.domLe_refl]
  | succ m ih =>
    let i : Fin n := ⟨m, hm⟩
    have hG := isSignedHeapForestParentMap_greedySignedHeapParentMap k strict X τ
    rcases Bool.eq_or_eq_not b (τ i) with rfl | rfl
    · rw [signedSlotMultiset_succ_same X τ hG m hm, signedSlotMultiset_succ_same X τ hw m hm]
      exact (ih (Nat.le_of_lt hm) (τ i)).add_nsmul (X i) k
    · rw [greedySignedSlotMultiset_succ_opp k strict X τ m hm]
      refine (ih (Nat.le_of_lt hm) (!(τ i))).erase_max_of_erase strict (X i) ?_
      cases hpar : w.parentOf i with
      | none => exact Or.inl (signedSlotMultiset_succ_opp_none X τ hw m hm hpar)
      | some pc₀ =>
        rcases pc₀ with ⟨p₀, c₀⟩
        obtain ⟨hmem₀, hrel₀, heq₀⟩ := signedSlotMultiset_succ_opp_some X τ hw m hm hpar
        exact Or.inr ⟨X p₀, hmem₀, (orderRel_apply strict _ _).mp hrel₀, heq₀⟩

/-- Greedy optimality for signed $k$-ary heap forests. -/
theorem treeCount_greedySignedHeapParentMap_le {α : Type*} [LinearOrder α]
    (k : ℕ) (strict : Bool) {n : ℕ} {X : Fin n → α} {τ : Fin n → Bool}
    {w : HeapForestParentMap k n} (hw : IsSignedHeapForestParentMap k (orderRel strict) X τ w) :
    (greedySignedHeapParentMap k strict X τ).treeCount ≤ w.treeCount := by
  have hG := isSignedHeapForestParentMap_greedySignedHeapParentMap k strict X τ
  have hF := (domLe_signedSlotMultiset_greedySignedHeapParentMap k strict X τ hw n le_rfl false).1
  have hT := (domLe_signedSlotMultiset_greedySignedHeapParentMap k strict X τ hw n le_rfl true).1
  have hslotG := card_signedSlotMultiset_add_sub_treeCount X τ hG.toHeapForest
  have hslotw := card_signedSlotMultiset_add_sub_treeCount X τ hw.toHeapForest
  have htcG := (greedySignedHeapParentMap k strict X τ).treeCount_le
  have htcw := w.treeCount_le; omega

/-- Exact characterization of signed `(k, m)`-heapability via the greedy signed tree count. -/
theorem isSignedLeKHeapable_iff_treeCount_greedy_le {α : Type*} [LinearOrder α]
    (k : ℕ) (strict : Bool) (m : ℕ) {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool) :
    IsSignedLeKHeapable k (orderRel strict) m X τ ↔
      (greedySignedHeapParentMap k strict X τ).treeCount ≤ m :=
  ⟨fun ⟨_, hw, htc⟩ ↦ (treeCount_greedySignedHeapParentMap_le k strict hw).trans htc,
    fun htc ↦ ⟨greedySignedHeapParentMap k strict X τ,
      isSignedHeapForestParentMap_greedySignedHeapParentMap k strict X τ, htc⟩⟩

/-- Exact formula for `signedHeapNumber` via `greedySignedHeapParentMap.treeCount`. -/
theorem signedHeapNumber_eq_treeCount_greedy {α : Type*} [LinearOrder α]
    (k : ℕ) (strict : Bool) {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool) :
    signedHeapNumber k (orderRel strict) X τ =
      (greedySignedHeapParentMap k strict X τ).treeCount := by
  apply le_antisymm
  · rw [signedHeapNumber_le_iff, isSignedLeKHeapable_iff_treeCount_greedy_le]
  · obtain ⟨w, hw, htc⟩ := signedHeapNumber_spec k (orderRel strict) X τ
    exact (treeCount_greedySignedHeapParentMap_le k strict hw).trans htc

/-- Strict-order specialization of `signedHeapNumber_eq_treeCount_greedy`. -/
theorem signedHeapNumber_lt_eq_treeCount_greedy {α : Type*} [LinearOrder α]
    (k : ℕ) {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool) :
    signedHeapNumber k (· < ·) X τ = (greedySignedHeapParentMap k true X τ).treeCount :=
  signedHeapNumber_eq_treeCount_greedy k true X τ

/-- Non-strict-order specialization of `signedHeapNumber_eq_treeCount_greedy`. -/
theorem signedHeapNumber_le_eq_treeCount_greedy {α : Type*} [LinearOrder α]
    (k : ℕ) {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool) :
    signedHeapNumber k (· ≤ ·) X τ = (greedySignedHeapParentMap k false X τ).treeCount :=
  signedHeapNumber_eq_treeCount_greedy k false X τ

private lemma slotMultiset_succ_none {α : Type*} {k : ℕ} {r : α → α → Prop} {n : ℕ}
    (X : Fin n → α) {w : HeapForestParentMap k n} (hw : IsHeapForestParentMap k r X w)
    (m : ℕ) (hm : m < n) (hnone : w.parentOf ⟨m, hm⟩ = none) :
    let i : Fin n := ⟨m, hm⟩
    slotMultiset X w (m + 1) = slotMultiset X w m + k • {X i} := by
  intro i; obtain ⟨hunion, hdisj⟩ := freeSlots_succ_none hw m hm hnone
  rw [slotMultiset, hunion, map_finset_union_disjoint hdisj, ← slotMultiset_def, map_newSlotsOf]

private lemma slotMultiset_succ_some {α : Type*} [DecidableEq α]
    {k : ℕ} {r : α → α → Prop} {n : ℕ} (X : Fin n → α) {w : HeapForestParentMap k n}
    (hw : IsHeapForestParentMap k r X w) (m : ℕ) (hm : m < n) {p₀ : Fin n} {c₀ : Fin k}
    (hsome : w.parentOf ⟨m, hm⟩ = some (p₀, c₀)) :
    let i : Fin n := ⟨m, hm⟩
    X p₀ ∈ slotMultiset X w m ∧ r (X p₀) (X i) ∧
      slotMultiset X w (m + 1) = (slotMultiset X w m).erase (X p₀) + k • {X i} := by
  intro i; obtain ⟨hmem_slot, hrel, hunion, hdisj⟩ := freeSlots_succ_some hw m hm hsome
  refine ⟨Multiset.mem_map.mpr ⟨(p₀, c₀), hmem_slot, rfl⟩, hrel, ?_⟩
  rw [slotMultiset, hunion, map_finset_union_disjoint hdisj,
    map_finset_erase_of_mem hmem_slot, ← slotMultiset_def, map_newSlotsOf]

private lemma greedySlotMultiset_succ {α : Type*} [LinearOrder α] (k : ℕ) (strict : Bool)
    {n : ℕ} (X : Fin n → α) (m : ℕ) (hm : m < n) :
    let G := greedyHeapParentMap k strict X
    let i : Fin n := ⟨m, hm⟩
    slotMultiset X G (m + 1) =
      PaperLib.Multiset.eraseMax strict (slotMultiset X G m) (X i) + k • {X i} := by
  intro G i
  have hG := isHeapForestParentMap_greedyHeapParentMap k strict X
  cases hpar : G.parentOf i with
  | none =>
    rw [slotMultiset_succ_none X hG m hm hpar]; congr 1; symm
    refine PaperLib.Multiset.eraseMax_of_not_exists strict ?_; rintro ⟨z, hz, hzx⟩
    rcases (mem_slotMultiset_iff X G m z).mp hz with ⟨p, c, hpm, hfree, rfl⟩
    exact greedyPrefixParentOf_eq_none_spec k n strict X _ hpar
      ⟨p, c, hpm, rfl, (orderRel_apply strict _ _).mpr hzx, hfree⟩
  | some pc₁ =>
    rcases pc₁ with ⟨p₁, c₁⟩
    obtain ⟨hmem₁, hrel₁, heq₁⟩ := slotMultiset_succ_some X hG m hm hpar
    rw [heq₁]; congr 1; symm
    refine PaperLib.Multiset.eraseMax_eq_erase strict hmem₁ ((orderRel_apply strict _ _).mp hrel₁)
      ?_
    intro z hz hzx
    rcases (mem_slotMultiset_iff X G m z).mp hz with ⟨p, c, hpm, hfree, rfl⟩
    exact (greedyPrefixParentOf_eq_some_spec k n strict X _ hpar).2.2.2.2 p c hpm rfl
      ((orderRel_apply strict _ _).mpr hzx) hfree

/-- Step-by-step `PaperLib.Multiset.DomLe` invariant for unsigned free-slot multisets. -/
theorem domLe_slotMultiset_greedyHeapParentMap {α : Type*} [LinearOrder α]
    (k : ℕ) (strict : Bool) {n : ℕ} (X : Fin n → α) {w : HeapForestParentMap k n}
    (hw : IsHeapForestParentMap k (orderRel strict) X w) (m : ℕ) (hm : m ≤ n) :
    PaperLib.Multiset.DomLe (slotMultiset X (greedyHeapParentMap k strict X) m)
      (slotMultiset X w m) := by
  induction m with
  | zero => simp [PaperLib.Multiset.domLe_refl]
  | succ m ih =>
    let i : Fin n := ⟨m, hm⟩
    rw [greedySlotMultiset_succ k strict X m hm]
    refine (ih (Nat.le_of_lt hm)).greedyHammersleyStep_of_strict strict (X i) k ?_
    cases hpar : w.parentOf i with
    | none => exact Or.inl (slotMultiset_succ_none X hw m hm hpar)
    | some pc₀ =>
      rcases pc₀ with ⟨p₀, c₀⟩
      obtain ⟨hmem₀, hrel₀, heq₀⟩ := slotMultiset_succ_some X hw m hm hpar
      exact Or.inr ⟨X p₀, hmem₀, (orderRel_apply strict _ _).mp hrel₀, heq₀⟩

/-- Greedy optimality for unsigned $k$-ary heap forests. -/
theorem treeCount_greedyHeapParentMap_le {α : Type*} [LinearOrder α]
    (k : ℕ) (strict : Bool) {n : ℕ} {X : Fin n → α} {w : HeapForestParentMap k n}
    (hw : IsHeapForestParentMap k (orderRel strict) X w) :
    (greedyHeapParentMap k strict X).treeCount ≤ w.treeCount := by
  have hG := isHeapForestParentMap_greedyHeapParentMap k strict X
  have hcard := (domLe_slotMultiset_greedyHeapParentMap k strict X hw n le_rfl).1
  have hslotG := card_slotMultiset_add_sub_treeCount X hG
  have hslotw := card_slotMultiset_add_sub_treeCount X hw
  have htcG := (greedyHeapParentMap k strict X).treeCount_le
  have htcw := w.treeCount_le; omega

/-- Exact characterization of unsigned `(k, m)`-heapability via `greedyHeapParentMap.treeCount`. -/
theorem isLeKHeapable_iff_treeCount_greedy_le {α : Type*} [LinearOrder α]
    (k : ℕ) (strict : Bool) (m : ℕ) {n : ℕ} (X : Fin n → α) :
    IsLeKHeapable k (orderRel strict) m X ↔ (greedyHeapParentMap k strict X).treeCount ≤ m :=
  ⟨fun ⟨_, hw, htc⟩ ↦ (treeCount_greedyHeapParentMap_le k strict hw).trans htc,
    fun htc ↦ ⟨greedyHeapParentMap k strict X, isHeapForestParentMap_greedyHeapParentMap k strict X,
      htc⟩⟩

/-- Exact formula for `heapNumber` via `greedyHeapParentMap.treeCount`. -/
theorem heapNumber_eq_treeCount_greedy {α : Type*} [LinearOrder α]
    (k : ℕ) (strict : Bool) {n : ℕ} (X : Fin n → α) :
    heapNumber k (orderRel strict) X = (greedyHeapParentMap k strict X).treeCount := by
  apply le_antisymm
  · rw [heapNumber_le_iff, isLeKHeapable_iff_treeCount_greedy_le]
  · obtain ⟨w, hw, htc⟩ := heapNumber_spec k (orderRel strict) X
    exact (treeCount_greedyHeapParentMap_le k strict hw).trans htc

/-- Strict-order specialization of `heapNumber_eq_treeCount_greedy`. -/
theorem heapNumber_lt_eq_treeCount_greedy {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ}
    (X : Fin n → α) : heapNumber k (· < ·) X = (greedyHeapParentMap k true X).treeCount :=
  heapNumber_eq_treeCount_greedy k true X

/-- Non-strict-order specialization of `heapNumber_eq_treeCount_greedy`. -/
theorem heapNumber_le_eq_treeCount_greedy {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ}
    (X : Fin n → α) : heapNumber k (· ≤ ·) X = (greedyHeapParentMap k false X).treeCount :=
  heapNumber_eq_treeCount_greedy k false X

/-- Single-tree `PaperLib.List.IsKHeapable` characterization via
`greedyHeapParentMap.treeCount ≤ 1`. -/
theorem isKHeapable_iff_treeCount_greedy_le {α : Type*} [LinearOrder α] (k : ℕ) (X : List α) :
    PaperLib.List.IsKHeapable k X ↔
      (greedyHeapParentMap k false (fun i : Fin X.length ↦ X[i])).treeCount ≤ 1 := by
  rw [← isLeKHeapable_one_iff_isKHeapable k X]
  exact isLeKHeapable_iff_treeCount_greedy_le k false 1 (fun i : Fin X.length ↦ X[i])

end SlotMultisetsAndOptimality

end PaperLib.HeapForest

end
