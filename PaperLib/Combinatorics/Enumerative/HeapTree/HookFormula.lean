module

public import PaperLib.Combinatorics.Enumerative.HeapTree.Basic
public import PaperLib.Combinatorics.Words.Bifix
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm

/-!
# Complete $k$-Ary Trees and Knuth's Hook-Length Formula

This module develops complete $k$-ary trees `PaperLib.List.completeKAryTree`, their node counts
`PaperLib.List.completeKAryTreeSize`, subtree hook lengths `PaperLib.List.treeHookLength`,
bijective heap-ordered fillings `PaperLib.List.TreeHeapFilling` and their cardinality
`PaperLib.List.treeHeapFillingCount`, and proves Knuth's tree hook-length formula for arbitrary
finite prefix-closed trees `PaperLib.List.IsPrefixClosedTree`, together with its specialization to
complete $k$-ary trees and quotient forms over `ℚ` and `ℝ`.

## Main declarations

- `PaperLib.List.completeKAryTreeSize`, `PaperLib.List.completeKAryTreeSize_zero`,
  `PaperLib.List.completeKAryTreeSize_one`, `PaperLib.List.completeKAryTreeSize_succ`,
  `PaperLib.List.completeKAryTreeSize_zero_left_succ`,
  `PaperLib.List.completeKAryTreeSize_one_left`,
  `PaperLib.List.mul_completeKAryTreeSize_eq_pow_sub_one`, `PaperLib.List.completeKAryTreeSize_pos`:
  size $S_{k,r} = \sum_{i=0}^{r-1} k^i$ of a complete $k$-ary tree of height $r$, closed form
  $(k - 1) S_{k,r} = k^r - 1$, recurrence, and positivity.
- `PaperLib.List.completeKAryTree`, `PaperLib.List.mem_completeKAryTree_iff`,
  `PaperLib.List.isPrefixClosedTree_completeKAryTree`, `PaperLib.List.isKAryTree_completeKAryTree`,
  `PaperLib.List.card_completeKAryTree`: the finite complete $k$-ary tree of height $r$ over
  `Fin k`.
- `PaperLib.List.treeSubtree`, `PaperLib.List.mem_treeSubtree_iff`, `PaperLib.List.treeHookLength`,
  `PaperLib.List.treeHookLength_pos_of_mem`, `PaperLib.List.treeHookLength_completeKAryTree`,
  `PaperLib.List.prod_treeHookLength_completeKAryTree`, `PaperLib.List.prod_treeHookLength_pos`:
  subtree sets, tree hook lengths, and exact product of hook lengths on
  `PaperLib.List.completeKAryTree k r`.
- `PaperLib.List.TreeHeapFilling`, `PaperLib.List.treeHeapFillingCount`,
  `PaperLib.List.treeHeapFillingCount_mul_prod_treeHookLength`,
  `PaperLib.List.prod_treeHookLength_dvd_factorial`,
  `PaperLib.List.treeHeapFillingCount_eq_factorial_div_prod_rat`,
  `PaperLib.List.treeHeapFillingCount_eq_factorial_div_prod_real`,
  `PaperLib.List.treeHeapFillingCount_completeKAryTree_mul_prod`,
  `PaperLib.List.treeHeapFillingCount_completeKAryTree_eq_factorial_div_prod_rat`,
  `PaperLib.List.treeHeapFillingCount_completeKAryTree_eq_factorial_div_prod_real`: Knuth's
  hook-length formula for any prefix-closed tree and its specialization to complete $k$-ary trees.
-/

public section

namespace PaperLib.List

open _root_.List

section CompleteKAryTrees

/-- The number of nodes $S_{k,r} = \sum_{i=0}^{r-1} k^i$ in a complete $k$-ary tree of height
`r`. -/
@[expose] def completeKAryTreeSize (k r : ℕ) : ℕ := ∑ i ∈ Finset.range r, k ^ i

lemma completeKAryTreeSize_def (k r : ℕ) :
    completeKAryTreeSize k r = ∑ i ∈ Finset.range r, k ^ i := rfl

@[simp, grind =]
theorem completeKAryTreeSize_zero (k : ℕ) : completeKAryTreeSize k 0 = 0 := by
  simp [completeKAryTreeSize_def]

/-- Recurrence $S_{k,r+1} = 1 + k S_{k,r}$. -/
@[simp, grind =]
theorem completeKAryTreeSize_succ (k r : ℕ) :
    completeKAryTreeSize k (r + 1) = 1 + k * completeKAryTreeSize k r := by
  simp only [completeKAryTreeSize_def, Finset.sum_range_succ', pow_zero, Finset.mul_sum, pow_succ']
  omega

/-- Additive level recurrence $S_{k,r+1} = S_{k,r} + k^r$. -/
theorem completeKAryTreeSize_succ' (k r : ℕ) :
    completeKAryTreeSize k (r + 1) = completeKAryTreeSize k r + k ^ r := by
  rw [completeKAryTreeSize_def, completeKAryTreeSize_def, Finset.sum_range_succ]

theorem completeKAryTreeSize_one (k : ℕ) : completeKAryTreeSize k 1 = 1 := by simp

theorem completeKAryTreeSize_zero_left_succ (r : ℕ) :
    completeKAryTreeSize 0 (r + 1) = 1 := by simp

theorem completeKAryTreeSize_zero_left (r : ℕ) :
    completeKAryTreeSize 0 r = if r = 0 then 0 else 1 := by cases r <;> simp

@[simp, grind =]
theorem completeKAryTreeSize_one_left (r : ℕ) : completeKAryTreeSize 1 r = r := by
  simp [completeKAryTreeSize_def]

/-- Closed-form geometric identity $(k - 1) S_{k,r} = k^r - 1$ for $k \ge 1$. -/
theorem mul_completeKAryTreeSize_eq_pow_sub_one {k r : ℕ} (hk : 1 ≤ k) :
    (k - 1) * completeKAryTreeSize k r = k ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [completeKAryTreeSize_succ', mul_add, ih]
    have hpow : 1 ≤ k ^ r := Nat.one_le_pow r k hk
    have hpow' : k ^ r ≤ k ^ (r + 1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hk
    have hk_eq : (k - 1) * k ^ r = k ^ (r + 1) - k ^ r := by rw [Nat.sub_mul, one_mul, pow_succ']
    omega

/-- A complete $k$-ary tree of height $r \ge 1$ has strictly positive size. -/
theorem completeKAryTreeSize_pos {k r : ℕ} (hr : 1 ≤ r) : 0 < completeKAryTreeSize k r := by
  rcases Nat.exists_eq_add_of_le' hr with ⟨m, rfl⟩; simp

theorem one_le_completeKAryTreeSize {k r : ℕ} (hr : 1 ≤ r) : 1 ≤ completeKAryTreeSize k r :=
  completeKAryTreeSize_pos hr

/-- The complete $k$-ary tree of height `r`, consisting of all words over `Fin k` of length
strictly less than `r`. -/
@[expose] def completeKAryTree (k r : ℕ) : Finset (List (Fin k)) :=
  (Finset.range r).biUnion (wordsOfLength (Fin k))

lemma completeKAryTree_def (k r : ℕ) :
    completeKAryTree k r = (Finset.range r).biUnion (wordsOfLength (Fin k)) := rfl

@[simp, grind =]
theorem mem_completeKAryTree_iff {k r : ℕ} {u : List (Fin k)} :
    u ∈ completeKAryTree k r ↔ u.length < r := by simp [completeKAryTree_def]

@[simp, grind =]
theorem completeKAryTree_zero (k : ℕ) : completeKAryTree k 0 = ∅ := by
  simp [completeKAryTree_def]

/-- Every complete $k$-ary tree is a prefix-closed tree. -/
theorem isPrefixClosedTree_completeKAryTree (k r : ℕ) :
    IsPrefixClosedTree (completeKAryTree k r) := fun _ _ hxy hy ↦ by
  rw [mem_completeKAryTree_iff] at hy ⊢; exact lt_of_le_of_lt hxy.length_le hy

/-- Every complete $k$-ary tree is a $k$-ary tree (closed under `List.PrefixPartialOrder`). -/
theorem isKAryTree_completeKAryTree (k r : ℕ) : IsKAryTree k (completeKAryTree k r) := by
  rw [isKAryTree_iff_isPrefixClosedTree_and_sibling]
  refine ⟨isPrefixClosedTree_completeKAryTree k r, fun z a b _ hb ↦ ?_⟩
  rw [mem_completeKAryTree_iff] at hb ⊢; simpa using hb

/-- The cardinality of `completeKAryTree k r` is `completeKAryTreeSize k r`. -/
@[simp, grind =]
theorem card_completeKAryTree (k r : ℕ) :
    (completeKAryTree k r).card = completeKAryTreeSize k r := by
  rw [completeKAryTree_def, Finset.card_biUnion]
  · simp [completeKAryTreeSize_def]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun w hwi hwj ↦
      hij ((mem_wordsOfLength.mp hwi).symm.trans (mem_wordsOfLength.mp hwj))

end CompleteKAryTrees

section TreeHooks

/-- The subtree of `T` rooted at `u`, consisting of all nodes `v ∈ T` having `u` as a prefix. -/
@[expose] noncomputable def treeSubtree {α : Type*} (T : Finset (List α)) (u : List α) :
    Finset (List α) :=
  @Finset.filter (List α) (u <+: ·) (Classical.decPred _) T

lemma treeSubtree_def {α : Type*} (T : Finset (List α)) (u : List α) :
    treeSubtree T u = @Finset.filter (List α) (u <+: ·) (Classical.decPred _) T := rfl

@[simp, grind =]
theorem mem_treeSubtree_iff {α : Type*} {T : Finset (List α)} {u v : List α} :
    v ∈ treeSubtree T u ↔ v ∈ T ∧ u <+: v :=
  @Finset.mem_filter (List α) (u <+: ·) (Classical.decPred _) T v

@[simp]
theorem treeSubtree_empty {α : Type*} (u : List α) :
    treeSubtree (∅ : Finset (List α)) u = ∅ := by ext v; simp

@[simp]
theorem treeSubtree_nil {α : Type*} (T : Finset (List α)) : treeSubtree T [] = T := by ext v; simp

/-- The tree hook length of node `u` in `T`, defined as the cardinality of its subtree
`treeSubtree T u`. -/
@[expose] noncomputable def treeHookLength {α : Type*} (T : Finset (List α)) (u : List α) : ℕ :=
  (treeSubtree T u).card

lemma treeHookLength_def {α : Type*} (T : Finset (List α)) (u : List α) :
    treeHookLength T u = (treeSubtree T u).card := rfl

/-- Every node belonging to `T` has positive tree hook length. -/
theorem treeHookLength_pos_of_mem {α : Type*} {T : Finset (List α)} {u : List α}
    (hu : u ∈ T) : 0 < treeHookLength T u :=
  Finset.card_pos.mpr ⟨u, mem_treeSubtree_iff.mpr ⟨hu, prefix_rfl⟩⟩

@[simp]
theorem treeHookLength_nil {α : Type*} (T : Finset (List α)) :
    treeHookLength T [] = T.card := by simp [treeHookLength_def]

/-- The product of tree hook lengths over any finite set of nodes is strictly positive. -/
theorem prod_treeHookLength_pos {α : Type*} (T : Finset (List α)) :
    0 < ∏ u ∈ T, treeHookLength T u :=
  Finset.prod_pos fun _ hu ↦ treeHookLength_pos_of_mem hu

/-- In `completeKAryTree k r`, the hook length of `u ∈ completeKAryTree k r` equals
`completeKAryTreeSize k (r - u.length)`. -/
theorem treeHookLength_completeKAryTree {k r : ℕ} {u : List (Fin k)}
    (hu : u ∈ completeKAryTree k r) :
    treeHookLength (completeKAryTree k r) u = completeKAryTreeSize k (r - u.length) := by
  have hu_lt : u.length < r := mem_completeKAryTree_iff.mp hu
  have himg : treeSubtree (completeKAryTree k r) u =
      (completeKAryTree k (r - u.length)).image (u ++ ·) := by
    ext v
    simp only [mem_treeSubtree_iff, mem_completeKAryTree_iff, Finset.mem_image]
    constructor
    · rintro ⟨hv, ⟨w, rfl⟩⟩; refine ⟨w, ?_, rfl⟩; rw [length_append] at hv; omega
    · rintro ⟨w, hw, rfl⟩; rw [length_append]; exact ⟨by omega, prefix_append u w⟩
  rw [treeHookLength_def, himg,
    Finset.card_image_of_injective _ (fun _ _ h ↦ append_cancel_left h), card_completeKAryTree]

/-- Product of all tree hook lengths over `completeKAryTree k r`. -/
theorem prod_treeHookLength_completeKAryTree (k r : ℕ) :
    ∏ u ∈ completeKAryTree k r, treeHookLength (completeKAryTree k r) u =
      ∏ i ∈ Finset.range r, (completeKAryTreeSize k (r - i)) ^ (k ^ i) := by
  have hdisj : (↑(Finset.range r) : Set ℕ).PairwiseDisjoint (wordsOfLength (Fin k)) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun w hwi hwj ↦
      hij ((mem_wordsOfLength.mp hwi).symm.trans (mem_wordsOfLength.mp hwj))
  conv_lhs => arg 1; rw [completeKAryTree_def]
  rw [Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hir : i < r := Finset.mem_range.mp hi
  have hcongr : ∏ u ∈ wordsOfLength (Fin k) i, treeHookLength (completeKAryTree k r) u =
      ∏ _u ∈ wordsOfLength (Fin k) i, completeKAryTreeSize k (r - i) := by
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have hlen : u.length = i := mem_wordsOfLength.mp hu
    rw [treeHookLength_completeKAryTree (mem_completeKAryTree_iff.mpr (hlen ▸ hir)), hlen]
  rw [hcongr, Finset.prod_const, card_wordsOfLength, Fintype.card_fin]

end TreeHooks

section KnuthHookFormula

/-- A bijective heap-ordered filling of a finite tree `T : Finset (List α)` by `{0, ..., |T| - 1}`,
requiring `f u ≤ f v` whenever `u <+: v`. -/
@[expose] def TreeHeapFilling {α : Type*} (T : Finset (List α)) : Type _ :=
  { f : T ≃ Fin T.card // ∀ u v : T, u.1 <+: v.1 → f u ≤ f v }

lemma treeHeapFilling_def {α : Type*} (T : Finset (List α)) :
    TreeHeapFilling T = { f : T ≃ Fin T.card // ∀ u v : T, u.1 <+: v.1 → f u ≤ f v } := rfl

/-- The number of bijective heap-ordered fillings of `T`. -/
@[expose] noncomputable def treeHeapFillingCount {α : Type*} (T : Finset (List α)) : ℕ :=
  Nat.card (TreeHeapFilling T)

lemma treeHeapFillingCount_def {α : Type*} (T : Finset (List α)) :
    treeHeapFillingCount T = Nat.card (TreeHeapFilling T) := rfl

@[simp]
theorem treeHeapFillingCount_empty {α : Type*} :
    treeHeapFillingCount (∅ : Finset (List α)) = 1 := by
  rw [treeHeapFillingCount_def]
  have huniq : Unique (TreeHeapFilling (∅ : Finset (List α))) :=
    { default := ⟨⟨fun x ↦ (Finset.notMem_empty x.1 x.2).elim,
        fun i ↦ Fin.elim0 (Fin.cast Finset.card_empty i),
        fun x ↦ (Finset.notMem_empty x.1 x.2).elim,
        fun i ↦ Fin.elim0 (Fin.cast Finset.card_empty i)⟩,
        fun u ↦ (Finset.notMem_empty u.1 u.2).elim⟩
      uniq := fun f ↦ Subtype.ext <| Equiv.ext fun u ↦ (Finset.notMem_empty u.1 u.2).elim }
  exact Nat.card_unique

section BranchDecomposition

private noncomputable def branchSubtree {α : Type*} (T : Finset (List α)) (a : α) :
    Finset (List α) :=
  T.preimage (a :: ·) (fun _ _ _ _ h ↦ (cons.inj h).2)

@[simp]
private lemma mem_branchSubtree_iff {α : Type*} {T : Finset (List α)} {a : α} {w : List α} :
    w ∈ branchSubtree T a ↔ a :: w ∈ T := Finset.mem_preimage

private lemma isPrefixClosedTree_branchSubtree {α : Type*} {T : Finset (List α)}
    (hT : IsPrefixClosedTree T) (a : α) : IsPrefixClosedTree (branchSubtree T a) := by
  intro x y hxy hy; rw [mem_branchSubtree_iff] at hy ⊢
  exact hT (cons_prefix_cons.mpr ⟨rfl, hxy⟩) hy

private noncomputable def rootChildren {α : Type*} (T : Finset (List α)) : Finset α :=
  T.preimage (fun a : α ↦ [a]) (fun _ _ _ _ h ↦ (cons.inj h).1)

@[simp]
private lemma mem_rootChildren_iff {α : Type*} {T : Finset (List α)} {a : α} :
    a ∈ rootChildren T ↔ [a] ∈ T := Finset.mem_preimage

private lemma branchSubtree_card_lt {α : Type*} {T : Finset (List α)} (hne : T.Nonempty)
    (hT : IsPrefixClosedTree T) (a : α) : (branchSubtree T a).card < T.card := by
  classical
  have hnil : [] ∈ T := hT.nil_mem_of_nonempty hne
  have hsub : (branchSubtree T a).image (a :: ·) ⊆ T.erase [] := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    exact Finset.mem_erase.mpr ⟨cons_ne_nil a w, mem_branchSubtree_iff.mp hw⟩
  have hle : (branchSubtree T a).card ≤ (T.erase []).card := by
    rw [← Finset.card_image_of_injective (branchSubtree T a) (fun _ _ h ↦ (cons.inj h).2)]
    exact Finset.card_le_card hsub
  have herase : (T.erase []).card + 1 = T.card := Finset.card_erase_add_one hnil
  omega

private lemma erase_nil_eq_biUnion_branchSubtree {α : Type*} [DecidableEq α]
    {T : Finset (List α)} (hT : IsPrefixClosedTree T) :
    T.erase [] = (rootChildren T).biUnion (fun a ↦ (branchSubtree T a).image (a :: ·)) := by
  ext u
  simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_image, mem_rootChildren_iff,
    mem_branchSubtree_iff]
  constructor
  · rintro ⟨hne, hu⟩
    rcases u with _ | ⟨a, w⟩
    · exact absurd rfl hne
    · exact ⟨a, hT (show [a] <+: a :: w from ⟨w, rfl⟩) hu, w, hu, rfl⟩
  · rintro ⟨a, _, w, hw, rfl⟩; exact ⟨cons_ne_nil a w, hw⟩

private lemma pairwiseDisjoint_branchImages {α : Type*} [DecidableEq α] (T : Finset (List α)) :
    (↑(rootChildren T) : Set α).PairwiseDisjoint
      (fun a ↦ (branchSubtree T a).image (a :: ·)) := by
  intro a _ b _ hab
  refine Finset.disjoint_left.mpr fun u ha hb ↦ ?_
  rcases Finset.mem_image.mp ha with ⟨wa, _, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨wb, _, heq⟩
  exact hab (cons.inj heq).1.symm

private lemma sum_card_branchSubtree {α : Type*} {T : Finset (List α)}
    (hT : IsPrefixClosedTree T) (hnil : [] ∈ T) :
    ∑ a ∈ rootChildren T, (branchSubtree T a).card = T.card - 1 := by
  classical
  have hcard : (T.erase []).card =
      ∑ a ∈ rootChildren T, ((branchSubtree T a).image (a :: ·)).card := by
    rw [erase_nil_eq_biUnion_branchSubtree hT,
      Finset.card_biUnion (pairwiseDisjoint_branchImages T)]
  rw [Finset.card_erase_of_mem hnil] at hcard; rw [hcard]
  exact Finset.sum_congr rfl fun a _ ↦
    (Finset.card_image_of_injective (branchSubtree T a) (fun _ _ h ↦ (cons.inj h).2)).symm

private lemma treeHookLength_cons_eq_branchSubtree {α : Type*} (T : Finset (List α))
    (a : α) (w : List α) :
    treeHookLength T (a :: w) = treeHookLength (branchSubtree T a) w := by
  classical
  have himg : treeSubtree T (a :: w) = (treeSubtree (branchSubtree T a) w).image (a :: ·) := by
    ext v
    simp only [mem_treeSubtree_iff, Finset.mem_image, mem_branchSubtree_iff]
    constructor
    · rintro ⟨hv, ⟨t, rfl⟩⟩
      exact ⟨w ++ t, ⟨by simpa [cons_append] using hv, prefix_append w t⟩, by simp⟩
    · rintro ⟨v', ⟨hv', ⟨t, rfl⟩⟩, rfl⟩; exact ⟨hv', ⟨t, by simp⟩⟩
  rw [treeHookLength_def, treeHookLength_def, himg,
    Finset.card_image_of_injective (treeSubtree (branchSubtree T a) w)
      (fun _ _ h ↦ (cons.inj h).2)]

private lemma prod_treeHookLength_branch {α : Type*} {T : Finset (List α)}
    (hT : IsPrefixClosedTree T) (hnil : [] ∈ T) :
    ∏ u ∈ T, treeHookLength T u =
      T.card * ∏ a : rootChildren T, ∏ w ∈ branchSubtree T a.1,
        treeHookLength (branchSubtree T a.1) w := by
  classical
  rw [← Finset.mul_prod_erase T _ hnil, treeHookLength_nil]; congr 1
  rw [erase_nil_eq_biUnion_branchSubtree hT, Finset.prod_biUnion (pairwiseDisjoint_branchImages T),
    ← Finset.prod_coe_sort (rootChildren T)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Finset.prod_image (fun _ _ _ _ h ↦ (cons.inj h).2)]
  exact Finset.prod_congr rfl fun w _ ↦ treeHookLength_cons_eq_branchSubtree T a.1 w

private def BranchFilling {α : Type*} (T : Finset (List α)) (N : ℕ) : Type _ :=
  { e : (Σ a : rootChildren T, branchSubtree T a.1) ≃ Fin N //
      ∀ (a : rootChildren T) (u v : branchSubtree T a.1),
        u.1 <+: v.1 → e ⟨a, u⟩ ≤ e ⟨a, v⟩ }

private lemma treeHeapFilling_root_eq_zero {α : Type*} {T : Finset (List α)}
    (hnil : [] ∈ T) (f : TreeHeapFilling T) : (f.1 ⟨[], hnil⟩).val = 0 := by
  have hzero : 0 < T.card := Finset.card_pos.mpr ⟨[], hnil⟩
  have hle : f.1 ⟨[], hnil⟩ ≤ f.1 (f.1.symm ⟨0, hzero⟩) := f.2 _ _ nil_prefix
  rw [f.1.apply_symm_apply] at hle; exact Nat.eq_zero_of_le_zero hle

private noncomputable def treeHeapFillingEquivBranchFilling {α : Type*} {T : Finset (List α)}
    (hT : IsPrefixClosedTree T) (hnil : [] ∈ T) :
    TreeHeapFilling T ≃ BranchFilling T (T.card - 1) := by
  classical
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨[], hnil⟩
  let N := T.card - 1
  have hN : N + 1 = T.card := Nat.sub_add_cancel hpos
  let eDom : Option (Σ a : rootChildren T, branchSubtree T a.1) ≃ T :=
    { toFun := fun o ↦ match o with
        | none => ⟨[], hnil⟩
        | some ⟨a, w⟩ => ⟨a.1 :: w.1, mem_branchSubtree_iff.mp w.2⟩
      invFun := fun u ↦ match h : u.1 with
        | [] => none
        | a :: w =>
          have ha : a ∈ rootChildren T :=
            mem_rootChildren_iff.mpr (hT (show [a] <+: a :: w from ⟨w, rfl⟩) (h ▸ u.2))
          some ⟨⟨a, ha⟩, ⟨w, mem_branchSubtree_iff.mpr (h ▸ u.2)⟩⟩
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun u ↦ by rcases u with ⟨_ | ⟨a, w⟩, hu⟩ <;> rfl }
  let eCod : Option (Fin N) ≃ Fin T.card :=
    { toFun := fun o ↦ match o with | none => ⟨0, hpos⟩ | some i => ⟨i.1 + 1, by omega⟩
      invFun := fun i ↦ match h : i.1 with | 0 => none | m + 1 => some ⟨m, by omega⟩
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun i ↦ by rcases i with ⟨_ | m, hi⟩ <;> rfl }
  have hsome_eq : ∀ (e0 : Option (Σ a : rootChildren T, branchSubtree T a.1) ≃ Option (Fin N)),
      e0 none = none → ∀ p, some (Equiv.removeNone e0 p) = e0 (some p) := fun e0 hnone p ↦ by
    cases h : e0 (some p) with
    | none => exact absurd (e0.injective (h.trans hnone.symm)) (Option.some_ne_none p)
    | some j => rw [← h]; exact Equiv.removeNone_some e0 ⟨j, h⟩
  let toB : TreeHeapFilling T → BranchFilling T N := fun f ↦
    let e0 : Option (Σ a : rootChildren T, branchSubtree T a.1) ≃ Option (Fin N) :=
      (eDom.trans f.1).trans eCod.symm
    have hnone : e0 none = none := by
      have h0 : f.1 ⟨[], hnil⟩ = ⟨0, hpos⟩ := Fin.ext (treeHeapFilling_root_eq_zero hnil f)
      change eCod.symm (f.1 ⟨[], hnil⟩) = none; rw [h0]; rfl
    ⟨Equiv.removeNone e0, fun a u v huv ↦ by
      have hle : f.1 (eDom (some ⟨a, u⟩)) ≤ f.1 (eDom (some ⟨a, v⟩)) :=
        f.2 _ _ (cons_prefix_cons.mpr ⟨rfl, huv⟩)
      have hu : eCod (some (Equiv.removeNone e0 ⟨a, u⟩)) = f.1 (eDom (some ⟨a, u⟩)) := by
        rw [hsome_eq e0 hnone ⟨a, u⟩]; exact eCod.apply_symm_apply _
      have hv : eCod (some (Equiv.removeNone e0 ⟨a, v⟩)) = f.1 (eDom (some ⟨a, v⟩)) := by
        rw [hsome_eq e0 hnone ⟨a, v⟩]; exact eCod.apply_symm_apply _
      rw [← hu, ← hv] at hle; exact Nat.le_of_succ_le_succ hle⟩
  let fromB : BranchFilling T N → TreeHeapFilling T := fun g ↦
    ⟨(eDom.symm.trans (Equiv.optionCongr g.1)).trans eCod, fun u v huv ↦ by
      rcases u with ⟨_ | ⟨a, w₁⟩, hu⟩
      · exact Nat.zero_le _
      · rcases v with ⟨_ | ⟨b, w₂⟩, hv⟩
        · exact absurd (prefix_nil.mp huv) (cons_ne_nil a w₁)
        · rcases cons_prefix_cons.mp huv with ⟨rfl, hw⟩
          exact Nat.add_le_add_right (g.2 ⟨a, _⟩ ⟨w₁, _⟩ ⟨w₂, _⟩ hw) 1⟩
  refine Equiv.mk toB fromB (fun f ↦ ?_) (fun g ↦ ?_)
  · apply Subtype.ext; apply Equiv.ext; intro u
    rcases u with ⟨_ | ⟨a, w⟩, hu⟩
    · exact (Fin.ext (treeHeapFilling_root_eq_zero hnil f)).symm
    · have h0 : f.1 ⟨[], hnil⟩ = ⟨0, hpos⟩ := Fin.ext (treeHeapFilling_root_eq_zero hnil f)
      let e0 := (eDom.trans f.1).trans eCod.symm
      have hnone : e0 none = none := by
        change eCod.symm (f.1 ⟨[], hnil⟩) = none; rw [h0]; rfl
      change eCod (some (Equiv.removeNone e0 ⟨⟨a, _⟩, ⟨w, _⟩⟩)) = _
      rw [hsome_eq e0 hnone]; exact eCod.apply_symm_apply _
  · apply Subtype.ext; apply Equiv.ext; intro p
    have hstep : (eDom.trans (fromB g).1).trans eCod.symm = Equiv.optionCongr g.1 := by
      ext o; cases o <;> simp [fromB, eDom, eCod]
    change Equiv.removeNone ((eDom.trans (fromB g).1).trans eCod.symm) p = g.1 p
    rw [hstep, Equiv.removeNone_optionCongr]

private noncomputable def sigmaEquivSplit {C : Type*} [DecidableEq C]
    {B : C → Type*} [∀ a, Fintype (B a)] {N : ℕ} :
    ((Σ a : C, B a) ≃ Fin N) ≃
      ({ g : Fin N → C //
          ∀ a : C, (Finset.univ.filter (fun i ↦ g i = a)).card = Fintype.card (B a) } ×
        ∀ a : C, B a ≃ Fin (Fintype.card (B a))) := by
  classical
  let fiber (g : Fin N → C) (a : C) : Finset (Fin N) := Finset.univ.filter (fun i ↦ g i = a)
  let GSet := { g : Fin N → C // ∀ a : C, (fiber g a).card = Fintype.card (B a) }
  let Pair := GSet × ∀ a : C, B a ≃ Fin (Fintype.card (B a))
  let toPair : ((Σ a : C, B a) ≃ Fin N) → Pair := fun σ ↦
    let g : Fin N → C := fun i ↦ (σ.symm i).1
    have hg : ∀ a : C, (fiber g a).card = Fintype.card (B a) := fun a ↦ by
      have himg : fiber g a = Finset.univ.image (fun u : B a ↦ σ ⟨a, u⟩) := by
        ext i
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
        constructor
        · intro hi
          cases hsi : σ.symm i with
          | mk x u =>
            simp only [hsi] at hi; subst hi; exact ⟨u, by rw [← hsi, Equiv.apply_symm_apply]⟩
        · rintro ⟨u, rfl⟩; simp
      rw [himg, Finset.card_image_of_injective _ (fun u₁ u₂ h ↦
        eq_of_heq (Sigma.mk.inj (σ.injective h)).2), Finset.card_univ]
    let f : ∀ a : C, B a ≃ Fin (Fintype.card (B a)) := fun a ↦
      (Equiv.ofBijective
        (fun u : B a ↦
          (⟨σ ⟨a, u⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g]⟩⟩ :
            fiber g a))
        ⟨fun u₁ u₂ h ↦ eq_of_heq (Sigma.mk.inj (σ.injective (congrArg Subtype.val h))).2,
        fun ⟨i, hi⟩ ↦ by
          have hgi : (σ.symm i).1 = a := (Finset.mem_filter.mp hi).2
          cases hsi : σ.symm i with
          | mk x u =>
            simp only [hsi] at hgi; subst hgi; refine ⟨u, Subtype.ext ?_⟩
            change σ ⟨x, u⟩ = i; rw [← hsi, Equiv.apply_symm_apply]⟩).trans
        ((fiber g a).orderIsoOfFin (hg a)).symm.toEquiv
    (⟨g, hg⟩, f)
  let fromPair : Pair → ((Σ a : C, B a) ≃ Fin N) := fun ⟨⟨g, hg⟩, f⟩ ↦
    Equiv.ofBijective
      (fun p : Σ a : C, B a ↦ ((fiber g p.1).orderIsoOfFin (hg p.1) (f p.1 p.2)).1)
      ⟨by
        rintro ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ heq
        have h1 : g ((fiber g a₁).orderIsoOfFin (hg a₁) (f a₁ u₁)).1 = a₁ :=
          (Finset.mem_filter.mp ((fiber g a₁).orderIsoOfFin (hg a₁) (f a₁ u₁)).2).2
        have h2 : g ((fiber g a₂).orderIsoOfFin (hg a₂) (f a₂ u₂)).1 = a₂ :=
          (Finset.mem_filter.mp ((fiber g a₂).orderIsoOfFin (hg a₂) (f a₂ u₂)).2).2
        have ha : a₁ = a₂ := h1.symm.trans ((congrArg g heq).trans h2); subst ha
        have hu := (f a₁).injective
          (((fiber g a₁).orderIsoOfFin (hg a₁)).injective (Subtype.ext heq))
        exact Sigma.ext rfl (heq_of_eq hu),
      by
        intro i
        have hi : i ∈ fiber g (g i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
        let u := (f (g i)).symm (((fiber g (g i)).orderIsoOfFin (hg (g i))).symm ⟨i, hi⟩)
        refine ⟨⟨g i, u⟩, ?_⟩
        change ((fiber g (g i)).orderIsoOfFin (hg (g i)) (f (g i) u)).1 = i; simp [u]⟩
  refine Equiv.mk toPair fromPair (fun σ ↦ ?_) (fun ⟨⟨g, hg⟩, f⟩ ↦ ?_)
  · apply Equiv.ext; rintro ⟨a, u⟩
    let iso := (fiber (toPair σ).1.1 a).orderIsoOfFin ((toPair σ).1.2 a)
    change (iso (iso.symm ⟨σ ⟨a, u⟩, _⟩)).1 = σ ⟨a, u⟩; rw [OrderIso.apply_symm_apply]
  · have hg_eq : (toPair (fromPair (⟨g, hg⟩, f))).1 = ⟨g, hg⟩ := by
      apply Subtype.ext; funext i
      have hi : i ∈ fiber g (g i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      let u := (f (g i)).symm (((fiber g (g i)).orderIsoOfFin (hg (g i))).symm ⟨i, hi⟩)
      have happ : fromPair (⟨g, hg⟩, f) ⟨g i, u⟩ = i := by
        change ((fiber g (g i)).orderIsoOfFin (hg (g i)) (f (g i) u)).1 = i; simp [u]
      exact congrArg Sigma.fst ((fromPair (⟨g, hg⟩, f)).symm_apply_eq.mpr happ.symm)
    refine Prod.ext hg_eq ?_; funext a; ext u
    have hstep : ((fiber g a).orderIsoOfFin (hg a) ((toPair (fromPair (⟨g, hg⟩, f))).2 a u)).1 =
        ((fiber g a).orderIsoOfFin (hg a) (f a u)).1 := by
      have h1 : ((fiber (toPair (fromPair (⟨g, hg⟩, f))).1.1 a).orderIsoOfFin
          ((toPair (fromPair (⟨g, hg⟩, f))).1.2 a)
          ((toPair (fromPair (⟨g, hg⟩, f))).2 a u)).1 =
          ((fiber g a).orderIsoOfFin (hg a) (f a u)).1 := by
        let iso := (fiber (toPair (fromPair (⟨g, hg⟩, f))).1.1 a).orderIsoOfFin
          ((toPair (fromPair (⟨g, hg⟩, f))).1.2 a)
        change (iso (iso.symm ⟨((fiber g a).orderIsoOfFin (hg a) (f a u)).1, _⟩)).1 = _
        rw [OrderIso.apply_symm_apply]
      have hcast : ∀ (g' : GSet), g' = ⟨g, hg⟩ → ∀ (k : Fin (Fintype.card (B a))),
          ((fiber g'.1 a).orderIsoOfFin (g'.2 a) k).1 =
            ((fiber g a).orderIsoOfFin (hg a) k).1 := fun _ h _ ↦ by subst h; rfl
      rw [← hcast _ hg_eq]; exact h1
    exact congrArg Fin.val (((fiber g a).orderIsoOfFin (hg a)).injective (Subtype.ext hstep))

private lemma branchFilling_mul_prod_factorial {α : Type*} {T : Finset (List α)}
    (hT : IsPrefixClosedTree T) (hnil : [] ∈ T) :
    Nat.card (BranchFilling T (T.card - 1)) *
        ∏ a : rootChildren T, (branchSubtree T a.1).card.factorial =
      (T.card - 1).factorial *
        ∏ a : rootChildren T, treeHeapFillingCount (branchSubtree T a.1) := by
  classical
  let C := rootChildren T
  let B : C → Type _ := fun a ↦ branchSubtree T a.1
  let N := T.card - 1
  let FiberSet :=
    { g : Fin N → C //
        ∀ a : C, (Finset.univ.filter (fun i ↦ g i = a)).card = Fintype.card (B a) }
  have hsum : Fintype.card (Σ a : C, B a) = N := by
    rw [Fintype.card_sigma]
    have h1 : ∀ a : C, Fintype.card (B a) = (branchSubtree T a.1).card :=
      fun a ↦ Fintype.card_coe _
    simp_rw [h1]
    rw [Finset.sum_coe_sort (rootChildren T) (fun a ↦ (branchSubtree T a).card)]
    exact sum_card_branchSubtree hT hnil
  have hcard_all : Nat.card ((Σ a : C, B a) ≃ Fin N) = N.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivFinOfCardEq hsum), hsum]
  have hsplit_all : N.factorial =
      Nat.card FiberSet * ∏ a : C, (branchSubtree T a.1).card.factorial := by
    rw [← hcard_all, Nat.card_congr (@sigmaEquivSplit C _ B _ N), Nat.card_prod, Nat.card_pi]
    congr 1; refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivFin (B a)), Fintype.card_coe]
  let split := @sigmaEquivSplit C _ B _ N
  have hmono_iff : ∀ σ : (Σ a : C, B a) ≃ Fin N,
      (∀ (a : C) (u v : B a), u.1 <+: v.1 → σ ⟨a, u⟩ ≤ σ ⟨a, v⟩) ↔
      (∀ (a : C) (u v : B a), u.1 <+: v.1 → (split σ).2 a u ≤ (split σ).2 a v) := by
    intro σ
    constructor <;> intro h a u v huv
    · exact (((Finset.univ.filter (fun i : Fin N ↦ (σ.symm i).1 = a)).orderIsoOfFin
        ((split σ).1.2 a)).symm.le_iff_le).mpr (h a u v huv)
    · exact (((Finset.univ.filter (fun i : Fin N ↦ (σ.symm i).1 = a)).orderIsoOfFin
        ((split σ).1.2 a)).symm.le_iff_le).mp (h a u v huv)
  let Q : (FiberSet × ∀ a : C, B a ≃ Fin (Fintype.card (B a))) → Prop :=
    fun p ↦ ∀ (a : C) (u v : B a), u.1 <+: v.1 → p.2 a u ≤ p.2 a v
  let eSub : BranchFilling T N ≃ { p // Q p } := Equiv.subtypeEquiv split hmono_iff
  let eBranch : BranchFilling T N ≃
      (FiberSet × ∀ a : C, TreeHeapFilling (branchSubtree T a.1)) :=
    eSub.trans
      { toFun := fun ⟨⟨g, f⟩, hf⟩ ↦
          (g, fun a ↦ ⟨(f a).trans (finCongr (Fintype.card_coe _)),
            fun u v huv ↦ hf a u v huv⟩)
        invFun := fun ⟨g, f⟩ ↦
          ⟨(g, fun a ↦ (f a).1.trans (finCongr (Fintype.card_coe _).symm)),
            fun a u v huv ↦ (f a).2 u v huv⟩
        left_inv := fun ⟨⟨g, f⟩, _⟩ ↦ by
          apply Subtype.ext; apply Prod.ext rfl; funext a; ext u; rfl
        right_inv := fun ⟨g, f⟩ ↦ by
          apply Prod.ext rfl; funext a; apply Subtype.ext; ext u; rfl }
  have hbranch : Nat.card (BranchFilling T N) =
      Nat.card FiberSet * ∏ a : C, treeHeapFillingCount (branchSubtree T a.1) := by
    rw [Nat.card_congr eBranch, Nat.card_prod, Nat.card_pi]; rfl
  rw [hbranch, mul_right_comm, ← hsplit_all]

end BranchDecomposition

/-- **Knuth's tree hook-length formula** (multiplicative form): for every finite prefix-closed
tree `T : Finset (List α)`, the number of bijective heap-ordered fillings multiplied by the
product of all tree hook lengths equals `|T|!`. -/
theorem treeHeapFillingCount_mul_prod_treeHookLength {α : Type*} {T : Finset (List α)}
    (hT : IsPrefixClosedTree T) :
    treeHeapFillingCount T * ∏ u ∈ T, treeHookLength T u = T.card.factorial := by
  classical
  suffices h : ∀ n (T : Finset (List α)), T.card = n → IsPrefixClosedTree T →
      treeHeapFillingCount T * ∏ u ∈ T, treeHookLength T u = T.card.factorial from
    h T.card T rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hcard hT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hnil : [] ∈ T := hT.nil_mem_of_nonempty hne
      have hpos : 0 < T.card := Finset.card_pos.mpr hne
      have hbranch_card : treeHeapFillingCount T = Nat.card (BranchFilling T (T.card - 1)) := by
        rw [treeHeapFillingCount_def]
        exact Nat.card_congr (treeHeapFillingEquivBranchFilling hT hnil)
      have hprod := prod_treeHookLength_branch hT hnil
      have hih : ∀ a : rootChildren T,
          treeHeapFillingCount (branchSubtree T a.1) *
            ∏ w ∈ branchSubtree T a.1, treeHookLength (branchSubtree T a.1) w =
            (branchSubtree T a.1).card.factorial := fun a ↦
        ih (branchSubtree T a.1).card (hcard ▸ branchSubtree_card_lt hne hT a.1)
          (branchSubtree T a.1) rfl (isPrefixClosedTree_branchSubtree hT a.1)
      have hbf := branchFilling_mul_prod_factorial hT hnil
      have hprod_fact_pos : 0 < ∏ a : rootChildren T, (branchSubtree T a.1).card.factorial :=
        Finset.prod_pos fun a _ ↦ Nat.factorial_pos _
      let P1 := ∏ a : rootChildren T, treeHeapFillingCount (branchSubtree T a.1)
      let P2 := ∏ a : rootChildren T, ∏ w ∈ branchSubtree T a.1,
        treeHookLength (branchSubtree T a.1) w
      let Pf := ∏ a : rootChildren T, (branchSubtree T a.1).card.factorial
      have hP12 : P1 * P2 = Pf := by
        dsimp only [P1, P2, Pf]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ ↦ hih a
      have hmul : (treeHeapFillingCount T * ∏ u ∈ T, treeHookLength T u) * Pf =
          T.card.factorial * Pf := by
        calc (treeHeapFillingCount T * ∏ u ∈ T, treeHookLength T u) * Pf
            = (Nat.card (BranchFilling T (T.card - 1)) * (T.card * P2)) * Pf := by
                rw [hbranch_card, hprod]
          _ = (Nat.card (BranchFilling T (T.card - 1)) * Pf) * (T.card * P2) := by ac_rfl
          _ = ((T.card - 1).factorial * P1) * (T.card * P2) := by rw [hbf]
          _ = (T.card * (T.card - 1).factorial) * (P1 * P2) := by ac_rfl
          _ = T.card.factorial * Pf := by rw [Nat.mul_factorial_pred hpos.ne', hP12]
      exact Nat.eq_of_mul_eq_mul_right hprod_fact_pos hmul

/-- The product of tree hook lengths of any prefix-closed tree divides `|T|!`. -/
theorem prod_treeHookLength_dvd_factorial {α : Type*} {T : Finset (List α)}
    (hT : IsPrefixClosedTree T) :
    (∏ u ∈ T, treeHookLength T u) ∣ T.card.factorial :=
  ⟨treeHeapFillingCount T, by rw [mul_comm, treeHeapFillingCount_mul_prod_treeHookLength hT]⟩

/-- Knuth's tree hook-length formula over `ℚ`. -/
theorem treeHeapFillingCount_eq_factorial_div_prod_rat {α : Type*} {T : Finset (List α)}
    (hT : IsPrefixClosedTree T) :
    (treeHeapFillingCount T : ℚ) =
      (T.card.factorial : ℚ) / (∏ u ∈ T, (treeHookLength T u : ℚ)) := by
  have hpos : (0 : ℚ) < ∏ u ∈ T, (treeHookLength T u : ℚ) := by
    rw [← Nat.cast_prod]; exact Nat.cast_pos.mpr (prod_treeHookLength_pos T)
  rw [eq_div_iff (ne_of_gt hpos), ← Nat.cast_prod, ← Nat.cast_mul,
    treeHeapFillingCount_mul_prod_treeHookLength hT]

/-- Knuth's tree hook-length formula over `ℝ`. -/
theorem treeHeapFillingCount_eq_factorial_div_prod_real {α : Type*} {T : Finset (List α)}
    (hT : IsPrefixClosedTree T) :
    (treeHeapFillingCount T : ℝ) =
      (T.card.factorial : ℝ) / (∏ u ∈ T, (treeHookLength T u : ℝ)) := by
  have hpos : (0 : ℝ) < ∏ u ∈ T, (treeHookLength T u : ℝ) := by
    rw [← Nat.cast_prod]; exact Nat.cast_pos.mpr (prod_treeHookLength_pos T)
  rw [eq_div_iff (ne_of_gt hpos), ← Nat.cast_prod, ← Nat.cast_mul,
    treeHeapFillingCount_mul_prod_treeHookLength hT]

/-- Knuth's hook-length formula specialized to `completeKAryTree k r` (multiplicative form). -/
theorem treeHeapFillingCount_completeKAryTree_mul_prod (k r : ℕ) :
    treeHeapFillingCount (completeKAryTree k r) *
        ∏ i ∈ Finset.range r, (completeKAryTreeSize k (r - i)) ^ (k ^ i) =
      (completeKAryTreeSize k r).factorial := by
  rw [← prod_treeHookLength_completeKAryTree k r, ← card_completeKAryTree k r]
  exact treeHeapFillingCount_mul_prod_treeHookLength (isPrefixClosedTree_completeKAryTree k r)

/-- Knuth's hook-length formula specialized to `completeKAryTree k r` over `ℚ`. -/
theorem treeHeapFillingCount_completeKAryTree_eq_factorial_div_prod_rat (k r : ℕ) :
    (treeHeapFillingCount (completeKAryTree k r) : ℚ) =
      ((completeKAryTreeSize k r).factorial : ℚ) /
        ∏ i ∈ Finset.range r, ((completeKAryTreeSize k (r - i) : ℚ) ^ (k ^ i)) := by
  have h := treeHeapFillingCount_eq_factorial_div_prod_rat (isPrefixClosedTree_completeKAryTree k r)
  rw [card_completeKAryTree] at h
  have hprod : (∏ u ∈ completeKAryTree k r, (treeHookLength (completeKAryTree k r) u : ℚ)) =
      ∏ i ∈ Finset.range r, ((completeKAryTreeSize k (r - i) : ℚ) ^ (k ^ i)) := by
    rw [← Nat.cast_prod, prod_treeHookLength_completeKAryTree]; push_cast; rfl
  rwa [hprod] at h

/-- Knuth's hook-length formula specialized to `completeKAryTree k r` over `ℝ`. -/
theorem treeHeapFillingCount_completeKAryTree_eq_factorial_div_prod_real (k r : ℕ) :
    (treeHeapFillingCount (completeKAryTree k r) : ℝ) =
      ((completeKAryTreeSize k r).factorial : ℝ) /
        ∏ i ∈ Finset.range r, ((completeKAryTreeSize k (r - i) : ℝ) ^ (k ^ i)) := by
  have h := treeHeapFillingCount_eq_factorial_div_prod_real
    (isPrefixClosedTree_completeKAryTree k r)
  rw [card_completeKAryTree] at h
  have hprod : (∏ u ∈ completeKAryTree k r, (treeHookLength (completeKAryTree k r) u : ℝ)) =
      ∏ i ∈ Finset.range r, ((completeKAryTreeSize k (r - i) : ℝ) ^ (k ^ i)) := by
    rw [← Nat.cast_prod, prod_treeHookLength_completeKAryTree]; push_cast; rfl
  rwa [hprod] at h

end KnuthHookFormula

section Witnesses

/-- Concrete positive witness: the complete binary tree of height `2` has `3` nodes and `2`
bijective heap-ordered fillings (`3! / (3 · 1^2) = 2`). -/
theorem treeHeapFillingCount_completeKAryTree_two_two :
    treeHeapFillingCount (completeKAryTree 2 2) = 2 := by
  have h := treeHeapFillingCount_completeKAryTree_mul_prod 2 2
  have hprod : ∏ i ∈ Finset.range 2, (completeKAryTreeSize 2 (2 - i)) ^ (2 ^ i) = 3 := by
    simp [Finset.prod_range_succ, completeKAryTreeSize_def, Finset.sum_range_succ]
  have hfact : (completeKAryTreeSize 2 2).factorial = 6 := by
    simp [completeKAryTreeSize_def, Nat.factorial]
  rw [hprod, hfact] at h; omega

/-- Concrete positive witness: the complete binary tree of height `3` has `7` nodes and `80`
bijective heap-ordered fillings (`7! / (7 · 3^2 · 1^4) = 80`). -/
theorem treeHeapFillingCount_completeKAryTree_two_three :
    treeHeapFillingCount (completeKAryTree 2 3) = 80 := by
  have h := treeHeapFillingCount_completeKAryTree_mul_prod 2 3
  have hprod : ∏ i ∈ Finset.range 3, (completeKAryTreeSize 2 (3 - i)) ^ (2 ^ i) = 63 := by
    simp [Finset.prod_range_succ, completeKAryTreeSize_def, Finset.sum_range_succ]
  have hfact : (completeKAryTreeSize 2 3).factorial = 5040 := by
    simp [completeKAryTreeSize_def, Nat.factorial]
  rw [hprod, hfact] at h; omega

/-- Negative witness: `{[0], [1]} ⊆ List (Fin 2)` fails `IsPrefixClosedTree` (missing `[]`). -/
theorem not_isPrefixClosedTree_pair_zero_one :
    ¬ IsPrefixClosedTree ({[(0 : Fin 2)], [(1 : Fin 2)]} : Finset (List (Fin 2))) := fun h ↦ by
  have hnil := h.nil_mem_of_nonempty ⟨[(0 : Fin 2)], by simp⟩
  simp at hnil

/-- Negative membership witness: words of length `≥ r` do not lie in `completeKAryTree k r`. -/
theorem not_mem_completeKAryTree_two_two :
    [(0 : Fin 2), (0 : Fin 2)] ∉ completeKAryTree 2 2 := by simp

end Witnesses

end PaperLib.List
