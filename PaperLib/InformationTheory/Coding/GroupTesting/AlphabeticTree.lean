module

public import PaperLib.Combinatorics.PhylogeneticTree.Shape
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.GroupTheory.Perm.Basic

/-!
# Alphabetic Binary Trees, Monotone Kraft Realization, and Rightmost-Cherry Optimality

Functorial leaf relabelling (`PaperLib.BinaryTreeShape.map`), root-to-leaf path depth
(`PaperLib.BinaryTreeShape.pathDepth`), planar alphabetic trees
(`PaperLib.BinaryTreeShape.IsAlphabetic`, `PaperLib.BinaryTreeShape.IsAlphabeticFin`,
`PaperLib.BinaryTreeShape.alphabeticMapEquiv`), Catalan enumeration
(`PaperLib.BinaryTreeShape.alphabeticTrees`,
`PaperLib.BinaryTreeShape.card_alphabeticTrees_succ`), weighted path length
(`PaperLib.BinaryTreeShape.weightedPathLength`), and
`PaperLib.BinaryTreeShape.IsOptimalAlphabeticTree`. We prove the dyadic Kraft identity and
monotone converse (with non-monotone obstruction), the Shannon–Gibbs entropy bound and equality
iff, and under `StrictAnti w` monotone depths, rightmost-cherry splits `1 ≤ k ≤ n - 2`, and
optimal cherry contractions for `mergeLastWeights`.

## Main declarations

- `PaperLib.BinaryTreeShape.map`, `PaperLib.BinaryTreeShape.map_injective`,
  `PaperLib.BinaryTreeShape.pathDepth`, `PaperLib.BinaryTreeShape.cherries_map`,
  `PaperLib.BinaryTreeShape.pathDepth_map`, `PaperLib.BinaryTreeShape.IsAlphabetic`,
  `PaperLib.BinaryTreeShape.IsAlphabeticFin`, `PaperLib.BinaryTreeShape.alphabeticMapEquiv`.
- `PaperLib.BinaryTreeShape.isAlphabeticFin_branch_map`,
  `PaperLib.BinaryTreeShape.alphabeticTrees`,
  `PaperLib.BinaryTreeShape.IsAlphabeticFin.exists_branch_eq_map`,
  `PaperLib.BinaryTreeShape.mem_alphabeticTrees`,
  `PaperLib.BinaryTreeShape.alphabeticTrees_nonempty`,
  `PaperLib.BinaryTreeShape.card_alphabeticTrees_succ`,
  `PaperLib.BinaryTreeShape.card_alphabeticTrees`,
  `PaperLib.BinaryTreeShape.card_alphabeticTrees_succ_mul`,
  `PaperLib.BinaryTreeShape.weightedPathLength`,
  `PaperLib.BinaryTreeShape.weightedPathLength_branch_map`,
  `PaperLib.BinaryTreeShape.IsOptimalAlphabeticTree`,
  `PaperLib.BinaryTreeShape.exists_isOptimalAlphabeticTree`.
- `PaperLib.BinaryTreeShape.IsAlphabeticFin.sum_half_pow_pathDepth_eq_one`,
  `PaperLib.BinaryTreeShape.exists_isAlphabeticFin_of_monotone_of_sum_eq_one`,
  `PaperLib.BinaryTreeShape.not_exists_isAlphabeticFin_three_two_one_two`,
  `PaperLib.BinaryTreeShape.sum_negMulLog_div_log_two_le_weightedPathLength`,
  `PaperLib.BinaryTreeShape.sum_negMulLog_div_log_two_eq_weightedPathLength_iff`.
- `PaperLib.BinaryTreeShape.IsOptimalAlphabeticTree.monotone_pathDepth_of_strictAnti`,
  `PaperLib.BinaryTreeShape.IsOptimalAlphabeticTree.rightmost_cherry_of_strictAnti`,
  `PaperLib.BinaryTreeShape.mergeLastWeights`,
  `IsOptimalAlphabeticTree.exists_contract_isOptimalAlphabeticTree_mergeLastWeights`,
  `PaperLib.BinaryTreeShape.exists_optimalAlphabeticTree_not_split_le_sub_two_of_not_strictAnti`,
  `PaperLib.BinaryTreeShape.exists_antitone_isOptimalAlphabeticTree_not_split_le_sub_two`.
-/

public section
open scoped BigOperators
namespace PaperLib.BinaryTreeShape
open _root_.BinaryTreeShape

/-! ### 1. Functorial Leaf Relabelling and Leaf Depth -/
section MapAndDepth
variable {α β γ : Type*}

/-- Functorial action of `f : α → β` on the leaf labels of a binary tree shape. -/
def map (f : α → β) : BinaryTreeShape α → BinaryTreeShape β
  | .leaf a => .leaf (f a)
  | .branch l r => .branch (map f l) (map f r)

/-- Definitional unfolding of `PaperLib.BinaryTreeShape.map`. -/
theorem map_def (f : α → β) (t : BinaryTreeShape α) :
    map f t = match t with | .leaf a => .leaf (f a) | .branch l r => .branch (map f l) (map f r) :=
  by cases t <;> rfl

@[simp, grind =] theorem map_leaf (f : α → β) (a : α) :
    map f (.leaf a : BinaryTreeShape α) = .leaf (f a) := by rfl

@[simp, grind =] theorem map_branch (f : α → β) (l r : BinaryTreeShape α) :
    map f (.branch l r : BinaryTreeShape α) = .branch (map f l) (map f r) := by rfl

@[simp] theorem leafLabels_map (f : α → β) (t : BinaryTreeShape α) :
    (map f t).leafLabels = t.leafLabels.map f := by
  induction t with | leaf _ => simp | branch _ _ ihl ihr => simp [ihl, ihr]

@[simp] theorem numBranches_map (f : α → β) (t : BinaryTreeShape α) :
    (map f t).numBranches = t.numBranches := by
  induction t with | leaf _ => rfl | branch _ _ ihl ihr => simp [ihl, ihr]

private lemma map_congr {f g : α → β} {t : BinaryTreeShape α}
    (h : ∀ a ∈ t.leafLabels, f a = g a) : map f t = map g t := by
  induction t with
  | leaf a => exact congrArg BinaryTreeShape.leaf (h a (by simp))
  | branch _ _ ihl ihr =>
    exact congrArg₂ BinaryTreeShape.branch
      (ihl fun a ha ↦ h a (by simp [ha])) (ihr fun a ha ↦ h a (by simp [ha]))

@[simp] theorem map_id (t : BinaryTreeShape α) : map id t = t := by
  induction t with | leaf _ => rfl | branch _ _ ihl ihr => simp [ihl, ihr]

/-- Mapping two functions in succession composes them on leaf labels. -/
theorem map_map (g : β → γ) (f : α → β) (t : BinaryTreeShape α) :
    map g (map f t) = map (g ∘ f) t := by
  induction t with | leaf _ => rfl | branch _ _ ihl ihr => simp [ihl, ihr]

/-- `PaperLib.BinaryTreeShape.map f` is injective whenever `f` is injective. -/
theorem map_injective {f : α → β} (hf : Function.Injective f) :
    Function.Injective (PaperLib.BinaryTreeShape.map f) := by
  intro t₁ t₂ h; induction t₁ generalizing t₂ with
  | leaf _ => cases t₂ with
    | leaf _ => exact congrArg BinaryTreeShape.leaf (hf (by simpa using h))
    | branch _ _ => simp at h
  | branch _ _ ihl ihr => cases t₂ with
    | leaf _ => simp at h
    | branch _ _ =>
      exact congrArg₂ BinaryTreeShape.branch (ihl (branch.inj h).1) (ihr (branch.inj h).2)

/-- Mapping leaf labels transports the cherry set via `Finset.image f`. -/
@[simp] theorem cherries_map [DecidableEq α] [DecidableEq β] (f : α → β) (t : BinaryTreeShape α) :
    (map f t).cherries = t.cherries.image (Finset.image f) := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩; simp [cherries_cherry, Finset.image_insert]
    · have hch' : ¬ ∃ x y, map f l = .leaf x ∧ map f r = .leaf y := fun ⟨_, _, hl, hr⟩ ↦ by
        obtain ⟨a, rfl⟩ := (numBranches_eq_zero_iff l).mp (by simpa using congrArg numBranches hl)
        obtain ⟨b, rfl⟩ := (numBranches_eq_zero_iff r).mp (by simpa using congrArg numBranches hr)
        exact hch ⟨a, b, rfl, rfl⟩
      rw [map_branch, cherries_branch_of_not_leaves hch', cherries_branch_of_not_leaves hch,
        ihl, ihr, Finset.image_union]

/-- Root-to-leaf path depth of the leftmost occurrence of `a` in `t`, defaulting to `0` at a
single-leaf tree or when `a ∉ t.leafLabels`. -/
def pathDepth [DecidableEq α] : BinaryTreeShape α → α → ℕ
  | .leaf _, _ => 0
  | .branch l r, a =>
    if a ∈ l.leafLabels then pathDepth l a + 1 else if a ∈ r.leafLabels then pathDepth r a + 1
    else 0

/-- Definitional unfolding of `PaperLib.BinaryTreeShape.pathDepth`. -/
theorem pathDepth_def [DecidableEq α] (t : BinaryTreeShape α) (a : α) :
    pathDepth t a = match t with
      | .leaf _ => 0
      | .branch l r => if a ∈ l.leafLabels then pathDepth l a + 1
          else if a ∈ r.leafLabels then pathDepth r a + 1 else 0 := by cases t <;> rfl

@[simp, grind =] theorem pathDepth_leaf [DecidableEq α] (b a : α) :
    pathDepth (.leaf b : BinaryTreeShape α) a = 0 := by rfl

/-- Evaluation of `pathDepth` on a branch node. -/
theorem pathDepth_branch [DecidableEq α] (l r : BinaryTreeShape α) (a : α) :
    pathDepth (.branch l r : BinaryTreeShape α) a = if a ∈ l.leafLabels then pathDepth l a + 1
      else if a ∈ r.leafLabels then pathDepth r a + 1 else 0 := by rfl

/-- Labels absent from `t.leafLabels` have `pathDepth` equal to `0`. -/
theorem pathDepth_eq_zero_of_not_mem [DecidableEq α] {t : BinaryTreeShape α} {a : α}
    (ha : a ∉ t.leafLabels) : pathDepth t a = 0 := by
  cases t with
  | leaf _ => rfl
  | branch _ _ =>
    simp only [leafLabels_branch, List.mem_append, not_or] at ha; simp [pathDepth_branch, ha]

/-- If `a` occurs in `l`, its depth in `.branch l r` is `pathDepth l a + 1`. -/
theorem pathDepth_branch_left [DecidableEq α] {l r : BinaryTreeShape α} {a : α}
    (ha : a ∈ l.leafLabels) : pathDepth (.branch l r : BinaryTreeShape α) a = pathDepth l a + 1 :=
  by simp [pathDepth_branch, ha]

/-- If `a ∉ l.leafLabels` and `a ∈ r.leafLabels`, its depth is `pathDepth r a + 1`. -/
theorem pathDepth_branch_right [DecidableEq α] {l r : BinaryTreeShape α} {a : α}
    (hal : a ∉ l.leafLabels) (har : a ∈ r.leafLabels) :
    pathDepth (.branch l r : BinaryTreeShape α) a = pathDepth r a + 1 := by
  simp [pathDepth_branch, hal, har]

/-- Injective leaf relabellings preserve `pathDepth`. -/
theorem pathDepth_map [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (t : BinaryTreeShape α) (a : α) : pathDepth (map f t) (f a) = pathDepth t a := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ihl ihr =>
    rw [map_branch, pathDepth_branch, pathDepth_branch]
    simp only [leafLabels_map, List.mem_map_of_injective hf, ihl, ihr]

/-- Every leaf occurring in `.branch l r` has depth at least `1`. -/
theorem one_le_pathDepth_of_mem_branch [DecidableEq α] {l r : BinaryTreeShape α} {a : α}
    (ha : a ∈ (.branch l r : BinaryTreeShape α).leafLabels) :
    1 ≤ pathDepth (.branch l r : BinaryTreeShape α) a := by
  rw [leafLabels_branch, List.mem_append] at ha; by_cases hal : a ∈ l.leafLabels
  · rw [pathDepth_branch_left hal]; omega
  · rw [pathDepth_branch_right hal (ha.resolve_left hal)]; omega
end MapAndDepth

/-! ### 2. Alphabetic Binary Trees, Finite Enumeration, and Weighted Path Length -/
section Alphabetic

/-- A binary tree shape over `[LT α]` is alphabetic when its left-to-right leaf labels are strictly
increasing (`List.IsChain (· < ·)`). -/
def IsAlphabetic {α : Type*} [LT α] (t : BinaryTreeShape α) : Prop := t.leafLabels.IsChain (· < ·)

/-- Definitional unfolding of `PaperLib.BinaryTreeShape.IsAlphabetic`. -/
theorem isAlphabetic_def {α : Type*} [LT α] (t : BinaryTreeShape α) :
    IsAlphabetic t = t.leafLabels.IsChain (· < ·) := by rfl

@[simp, grind =] theorem isAlphabetic_iff {α : Type*} [LT α] {t : BinaryTreeShape α} :
    IsAlphabetic t ↔ t.leafLabels.IsChain (· < ·) := by exact Iff.rfl

/-- A binary tree shape on `Fin n` is a standard alphabetic tree when its left-to-right leaf labels
are `[0, 1, ..., n - 1]`, i.e., `List.ofFn id`. -/
def IsAlphabeticFin (n : ℕ) (t : BinaryTreeShape (Fin n)) : Prop := t.leafLabels = List.ofFn id

/-- Definitional unfolding of `PaperLib.BinaryTreeShape.IsAlphabeticFin`. -/
theorem isAlphabeticFin_def (n : ℕ) (t : BinaryTreeShape (Fin n)) :
    IsAlphabeticFin n t = (t.leafLabels = List.ofFn id) := by rfl

@[simp, grind =] theorem isAlphabeticFin_iff {n : ℕ} {t : BinaryTreeShape (Fin n)} :
    IsAlphabeticFin n t ↔ t.leafLabels = List.ofFn id := by exact Iff.rfl

/-- Decidability of `IsAlphabeticFin n t`. -/
instance instDecidableIsAlphabeticFin (n : ℕ) (t : BinaryTreeShape (Fin n)) :
    Decidable (IsAlphabeticFin n t) :=
  decidable_of_iff (t.leafLabels = List.ofFn id) isAlphabeticFin_iff.symm

/-- An alphabetic tree on `Fin n` has duplicate-free leaf labels. -/
theorem IsAlphabeticFin.nodup_leafLabels {n : ℕ} {t : BinaryTreeShape (Fin n)}
    (ht : IsAlphabeticFin n t) : t.leafLabels.Nodup :=
  ht ▸ List.nodup_ofFn.mpr Function.injective_id

/-- Every index `i : Fin n` occurs as a leaf label of an alphabetic tree on `Fin n`. -/
theorem IsAlphabeticFin.mem_leafLabels {n : ℕ} {t : BinaryTreeShape (Fin n)}
    (ht : IsAlphabeticFin n t) (i : Fin n) : i ∈ t.leafLabels := by
  rw [ht, List.mem_ofFn]; exact ⟨i, rfl⟩

/-- An alphabetic tree on `Fin n` has exactly `n` leaves. -/
theorem IsAlphabeticFin.length_leafLabels {n : ℕ} {t : BinaryTreeShape (Fin n)}
    (ht : IsAlphabeticFin n t) : t.leafLabels.length = n := by rw [ht, List.length_ofFn]

private lemma IsAlphabeticFin.numBranches_eq {n : ℕ} {t : BinaryTreeShape (Fin n)}
    (ht : IsAlphabeticFin n t) : t.numBranches = n - 1 := by
  have h := ht.length_leafLabels; rw [length_leafLabels_eq_numBranches_add_one] at h; omega

/-- Every standard alphabetic tree on `Fin n` forces `1 ≤ n`. -/
theorem IsAlphabeticFin.one_le {n : ℕ} {t : BinaryTreeShape (Fin n)}
    (ht : IsAlphabeticFin n t) : 1 ≤ n := by
  have h := ht.length_leafLabels; rw [length_leafLabels_eq_numBranches_add_one] at h; omega

/-- Every standard alphabetic tree on `Fin n` satisfies `IsAlphabetic`. -/
theorem IsAlphabeticFin.isAlphabetic {n : ℕ} {t : BinaryTreeShape (Fin n)}
    (ht : IsAlphabeticFin n t) : IsAlphabetic t := by
  rw [isAlphabetic_iff, ht, List.isChain_iff_getElem]; intro i hi
  simp only [List.length_ofFn] at hi; simp only [List.getElem_ofFn, id_eq, Fin.lt_def]; omega

/-- No binary tree shape on `Fin 0` is alphabetic. -/
theorem not_isAlphabeticFin_zero (t : BinaryTreeShape (Fin 0)) : ¬ IsAlphabeticFin 0 t :=
  fun ht ↦ by have := ht.one_le; omega

/-- On `Fin 1`, `.leaf 0` is the unique alphabetic binary tree shape. -/
theorem isAlphabeticFin_one_iff {t : BinaryTreeShape (Fin 1)} :
    IsAlphabeticFin 1 t ↔ t = .leaf 0 := by
  refine ⟨fun ht ↦ ?_, fun h ↦ by subst h; simp [IsAlphabeticFin]⟩
  obtain ⟨a, rfl⟩ := (numBranches_eq_zero_iff t).mp ht.numBranches_eq
  exact congrArg BinaryTreeShape.leaf (Subsingleton.elim a 0)

/-- On `Fin 2`, `.branch (.leaf 0) (.leaf 1)` is the unique alphabetic binary tree shape. -/
theorem isAlphabeticFin_two_iff {t : BinaryTreeShape (Fin 2)} :
    IsAlphabeticFin 2 t ↔ t = .branch (.leaf 0) (.leaf 1) := by
  refine ⟨fun ht ↦ ?_, fun h ↦ by subst h; decide⟩
  cases t with
  | leaf _ => have h := ht.length_leafLabels; simp at h
  | branch l r =>
    have hlen := ht.length_leafLabels
    rw [leafLabels_branch, List.length_append, length_leafLabels_eq_numBranches_add_one,
      length_leafLabels_eq_numBranches_add_one] at hlen
    obtain ⟨a, rfl⟩ := (numBranches_eq_zero_iff l).mp (by omega)
    obtain ⟨b, rfl⟩ := (numBranches_eq_zero_iff r).mp (by omega)
    have hlist : ([a, b] : List (Fin 2)) = [0, 1] := by
      simpa [IsAlphabeticFin, List.ofFn_succ] using ht
    simp only [List.cons.injEq, and_true] at hlist; rw [hlist.1, hlist.2]

private lemma ofFn_castLE_append_shift {n k : ℕ} (hk : k ≤ n) :
    List.ofFn (Fin.castLE hk) ++
        List.ofFn (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n)) = List.ofFn id := by
  refine List.ext_getElem (by simp [hk]) fun i _ hi₂ ↦ ?_
  simp only [List.length_ofFn] at hi₂; by_cases hik : i < k
  · rw [List.getElem_append_left (by simp [hik])]; simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn, id_eq]; ext; dsimp; omega

private lemma shiftFin_injective {n k : ℕ} (hk : k ≤ n) :
    Function.Injective (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n)) := by
  intro j₁ j₂ h; simp only [Fin.mk.injEq] at h; ext; omega

/-- Gluing alphabetic trees on `Fin k` and `Fin (n - k)` produces an alphabetic tree on `Fin n`. -/
theorem isAlphabeticFin_branch_map {n k : ℕ} (hk : k ≤ n)
    {l₀ : BinaryTreeShape (Fin k)} {r₀ : BinaryTreeShape (Fin (n - k))}
    (hl₀ : IsAlphabeticFin k l₀) (hr₀ : IsAlphabeticFin (n - k) r₀) :
    IsAlphabeticFin n (.branch (map (Fin.castLE hk) l₀)
      (map (fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩) r₀)) := by
  rw [isAlphabeticFin_iff, leafLabels_branch, leafLabels_map, leafLabels_map, hl₀, hr₀,
    List.map_ofFn, List.map_ofFn]; exact ofFn_castLE_append_shift hk

/-- Depth of a left-block index `Fin.castLE hk a` in a glued alphabetic branch. -/
theorem pathDepth_branch_map_left {n k : ℕ} (hk : k ≤ n)
    {l₀ : BinaryTreeShape (Fin k)} (r₀ : BinaryTreeShape (Fin (n - k)))
    (hl₀ : IsAlphabeticFin k l₀) (a : Fin k) :
    (pathDepth (branch (map (Fin.castLE hk) l₀)
      (map (fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩) r₀))) (Fin.castLE hk a) =
        pathDepth l₀ a + 1 := by
  rw [pathDepth_branch_left
      (by rw [leafLabels_map]; exact List.mem_map_of_mem (hl₀.mem_leafLabels a)),
    pathDepth_map (Fin.castLE_injective hk)]

/-- Depth of a right-block index `⟨k + b.1, _⟩` in a glued alphabetic branch. -/
theorem pathDepth_branch_map_right {n k : ℕ} (hk : k ≤ n)
    (l₀ : BinaryTreeShape (Fin k)) {r₀ : BinaryTreeShape (Fin (n - k))}
    (hr₀ : IsAlphabeticFin (n - k) r₀) (b : Fin (n - k)) :
    (pathDepth (branch (map (Fin.castLE hk) l₀)
      (map (fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩) r₀))) ⟨k + b.1, by omega⟩ =
        pathDepth r₀ b + 1 := by
  let embR : Fin (n - k) → Fin n := fun j ↦ ⟨k + j.1, by omega⟩
  have hnotL : embR b ∉ (map (Fin.castLE hk) l₀).leafLabels := by
    rw [leafLabels_map, List.mem_map]; rintro ⟨a, _, ha⟩
    have hval := congrArg Fin.val ha; simp only [Fin.val_castLE, embR] at hval; omega
  rw [pathDepth_branch_right hnotL
    (by rw [leafLabels_map]; exact List.mem_map_of_mem (hr₀.mem_leafLabels b)),
    pathDepth_map (shiftFin_injective hk)]

private lemma pathDepth_branch_map_right_eq {n k : ℕ} (hk : k ≤ n)
    (l₀ : BinaryTreeShape (Fin k)) {r₀ : BinaryTreeShape (Fin (n - k))}
    (hr₀ : IsAlphabeticFin (n - k) r₀) {i : Fin n} {b : Fin (n - k)} (hb : k + b.1 = i.1) :
    (pathDepth (branch (map (Fin.castLE hk) l₀)
      (map (fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩) r₀))) i = pathDepth r₀ b + 1 :=
  (congrArg (pathDepth _) (Fin.ext hb.symm)).trans (pathDepth_branch_map_right hk l₀ hr₀ b)

/-- Splitting an alphabetic branch `.branch l r` on `Fin n` at `k = l.leafLabels.length` recovers
`1 ≤ k < n` and alphabetic trees `l₀` on `Fin k` and `r₀` on `Fin (n - k)`. -/
theorem IsAlphabeticFin.exists_branch_eq_map {n : ℕ} {l r : BinaryTreeShape (Fin n)}
    (ht : IsAlphabeticFin n (.branch l r)) :
    ∃ (k : ℕ) (hk : k < n) (l₀ : BinaryTreeShape (Fin k)) (r₀ : BinaryTreeShape (Fin (n - k))),
      1 ≤ k ∧ l.leafLabels.length = k ∧ IsAlphabeticFin k l₀ ∧ IsAlphabeticFin (n - k) r₀ ∧
        l = map (Fin.castLE hk.le) l₀ ∧ r = map (fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩) r₀ := by
  let k := l.leafLabels.length
  have hk₁ : 1 ≤ k := by have := length_leafLabels_eq_numBranches_add_one l; omega
  have htot : k + r.leafLabels.length = n := by
    simpa [k, leafLabels_branch, List.length_append] using ht.length_leafLabels
  have hk : k < n := by have := length_leafLabels_eq_numBranches_add_one r; omega
  have happ : l.leafLabels ++ r.leafLabels = List.ofFn (Fin.castLE hk.le) ++
      List.ofFn (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n)) := by
    rw [ofFn_castLE_append_shift hk.le, ← leafLabels_branch]; exact ht
  obtain ⟨hl_lab, hr_lab⟩ := List.append_inj happ (by simp [k])
  let projL : Fin n → Fin k := fun i ↦ if h : i.1 < k then ⟨i.1, h⟩ else ⟨0, by omega⟩
  let projR : Fin n → Fin (n - k) := fun i ↦
    if h : k ≤ i.1 then ⟨i.1 - k, by omega⟩ else ⟨0, by omega⟩
  refine ⟨k, hk, map projL l, map projR r, hk₁, rfl,
    by rw [isAlphabeticFin_iff, leafLabels_map, hl_lab, List.map_ofFn]
       exact congrArg List.ofFn (funext fun a ↦ by simp [projL, a.2]),
    by rw [isAlphabeticFin_iff, leafLabels_map, hr_lab, List.map_ofFn]
       exact congrArg List.ofFn (funext fun b ↦ by simp [projR]), ?_, ?_⟩
  · symm; refine (map_map _ _ _).trans ((map_congr fun i hi ↦ ?_).trans (map_id l))
    rw [hl_lab, List.mem_ofFn] at hi; rcases hi with ⟨a, rfl⟩; simp [projL, a.2]
  · symm; refine (map_map _ _ _).trans ((map_congr fun i hi ↦ ?_).trans (map_id r))
    rw [hr_lab, List.mem_ofFn] at hi; rcases hi with ⟨b, rfl⟩; ext; simp [projR]

/-- Complete split/glue characterization of `IsAlphabeticFin n (.branch l r)`. -/
theorem isAlphabeticFin_branch_iff {n : ℕ} {l r : BinaryTreeShape (Fin n)} :
    IsAlphabeticFin n (.branch l r) ↔
      ∃ (k : ℕ) (hk : k < n) (l₀ : BinaryTreeShape (Fin k)) (r₀ : BinaryTreeShape (Fin (n - k))),
        1 ≤ k ∧ IsAlphabeticFin k l₀ ∧ IsAlphabeticFin (n - k) r₀ ∧
          l = map (Fin.castLE hk.le) l₀ ∧
          r = map (fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩) r₀ := by
  refine ⟨fun ht ↦ ?_, fun ⟨_, hk, _, _, _, hl₀, hr₀, h1, h2⟩ ↦
    h1 ▸ h2 ▸ isAlphabeticFin_branch_map hk.le hl₀ hr₀⟩
  obtain ⟨k, hk, l₀, r₀, hk₁, _, hl₀, hr₀, hl, hr⟩ := ht.exists_branch_eq_map
  exact ⟨k, hk, l₀, r₀, hk₁, hl₀, hr₀, hl, hr⟩

private lemma isAlphabeticFin_three_iff {t : BinaryTreeShape (Fin 3)} :
    IsAlphabeticFin 3 t ↔ t = .branch (.leaf 0) (.branch (.leaf 1) (.leaf 2)) ∨
        t = .branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2) := by
  refine ⟨fun ht ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> decide⟩
  cases t with
  | leaf _ => have h := ht.length_leafLabels; simp at h
  | branch l r =>
    obtain ⟨k, hk, l₀, r₀, hk₁, _, hl₀, hr₀, rfl, rfl⟩ := ht.exists_branch_eq_map
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [isAlphabeticFin_one_iff.mp hl₀, isAlphabeticFin_two_iff.mp hr₀]; exact Or.inl rfl
    · rw [isAlphabeticFin_two_iff.mp hl₀, isAlphabeticFin_one_iff.mp hr₀]; exact Or.inr rfl

/-- Finite set of all alphabetic binary tree shapes on `Fin n`, constructed recursively by
splitting at the left subtree leaf count `k ∈ Finset.Ioo 0 n`. -/
def alphabeticTrees : (n : ℕ) → Finset (BinaryTreeShape (Fin n))
  | 0 => ∅
  | 1 => {.leaf 0}
  | n + 2 => (Finset.Ioo 0 (n + 2)).attach.biUnion fun ⟨k, hk⟩ ↦
      have hk_lt : k < n + 2 := (Finset.mem_Ioo.mp hk).2
      have _hnk_lt : n + 2 - k < n + 2 := by have := (Finset.mem_Ioo.mp hk).1; omega
      (alphabeticTrees k ×ˢ alphabeticTrees (n + 2 - k)).image fun p ↦
        .branch (map (Fin.castLE hk_lt.le) p.1)
          (map (fun j : Fin (n + 2 - k) ↦ ⟨k + j.1, by omega⟩) p.2)
termination_by n => n

@[simp] theorem alphabeticTrees_zero : alphabeticTrees 0 = ∅ := by rw [alphabeticTrees]

@[simp] theorem alphabeticTrees_one : alphabeticTrees 1 = {.leaf 0} := by rw [alphabeticTrees]

@[simp] theorem mem_alphabeticTrees {n : ℕ} {t : BinaryTreeShape (Fin n)} :
    t ∈ alphabeticTrees n ↔ IsAlphabeticFin n t := by
  induction n using Nat.strong_induction_on with
  | ind n ih => match n with
    | 0 => simp
    | 1 => rw [alphabeticTrees_one, Finset.mem_singleton, isAlphabeticFin_one_iff]
    | m + 2 =>
      rw [alphabeticTrees]; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_Ioo, Finset.mem_image, Finset.mem_product, Prod.exists]
      refine ⟨fun ⟨k, ⟨_, hk₂⟩, l₀, r₀, ⟨hl₀, hr₀⟩, h⟩ ↦ h ▸ isAlphabeticFin_branch_map hk₂.le
        ((ih k hk₂).mp hl₀) ((ih (m + 2 - k) (by omega)).mp hr₀), fun ht ↦ ?_⟩
      cases t with
      | leaf _ => have h := ht.length_leafLabels; simp at h
      | branch l r =>
        obtain ⟨k, hk, l₀, r₀, hk₁, _, hl₀, hr₀, rfl, rfl⟩ := ht.exists_branch_eq_map
        exact ⟨k, ⟨by omega, hk⟩, l₀, r₀,
          ⟨(ih k hk).mpr hl₀, (ih (m + 2 - k) (by omega)).mpr hr₀⟩, rfl⟩

/-- The number of alphabetic binary trees on `Fin (n + 1)` equals `catalan n`. -/
@[simp] theorem card_alphabeticTrees_succ (n : ℕ) :
    (alphabeticTrees (n + 1)).card = catalan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih => cases n with
    | zero => simp
    | succ m =>
      rw [alphabeticTrees, Finset.card_biUnion]
      · rw [catalan_succ]; refine Finset.sum_bij
          (fun x _ ↦ (⟨x.1 - 1, by have := Finset.mem_Ioo.mp x.2; omega⟩ : Fin (m + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun x₁ _ x₂ _ h ↦ Subtype.ext <| by
            have := Finset.mem_Ioo.mp x₁.2; have := Finset.mem_Ioo.mp x₂.2
            have hv := congrArg Fin.val h; dsimp at hv; omega)
          (fun i _ ↦ ⟨⟨i.1 + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩,
            Finset.mem_attach _ _, by ext; simp⟩) fun ⟨k, hk⟩ _ ↦ ?_
        obtain ⟨_, hk_lt⟩ := Finset.mem_Ioo.mp hk
        rw [Finset.card_image_of_injective _ fun p₁ p₂ hp ↦ Prod.ext
          (map_injective (Fin.castLE_injective hk_lt.le) (branch.inj hp).1)
          (map_injective (shiftFin_injective hk_lt.le) (branch.inj hp).2), Finset.card_product,
          show (alphabeticTrees k).card = catalan (k - 1) by
            rw [show k = (k - 1) + 1 by omega]; exact ih (k - 1) (by omega),
          show (alphabeticTrees (m + 2 - k)).card = catalan (m - (k - 1)) by
            rw [show m + 2 - k = (m - (k - 1)) + 1 by omega]; exact ih (m - (k - 1)) (by omega)]
      · rintro ⟨k₁, _⟩ _ ⟨k₂, _⟩ _ hne
        refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne (Subtype.ext ?_)
        rcases Finset.mem_image.mp ht₁ with ⟨⟨l₁, _⟩, hp₁, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨⟨l₂, _⟩, hp₂, hb⟩
        have hl₁ := (mem_alphabeticTrees.mp (Finset.mem_product.mp hp₁).1).length_leafLabels
        have hl₂ := (mem_alphabeticTrees.mp (Finset.mem_product.mp hp₂).1).length_leafLabels
        simpa [hl₁, hl₂] using (congrArg (fun x ↦ x.leafLabels.length) (branch.inj hb).1).symm

/-- For `1 ≤ n`, the number of alphabetic binary trees on `Fin n` is `catalan (n - 1)`. -/
theorem card_alphabeticTrees {n : ℕ} (hn : 1 ≤ n) :
    (alphabeticTrees n).card = catalan (n - 1) := by
  rw [← card_alphabeticTrees_succ, Nat.sub_add_cancel hn]

/-- Central-binomial identity `(alphabeticTrees (n + 1)).card * (n + 1) = (2 * n).choose n`. -/
theorem card_alphabeticTrees_succ_mul (n : ℕ) :
    (alphabeticTrees (n + 1)).card * (n + 1) = (2 * n).choose n := by
  rw [card_alphabeticTrees_succ, mul_comm, succ_mul_catalan_eq_centralBinom,
    Nat.centralBinom_eq_two_mul_choose]

/-- For every `1 ≤ n`, `alphabeticTrees n` is nonempty. -/
theorem alphabeticTrees_nonempty {n : ℕ} (hn : 1 ≤ n) : (alphabeticTrees n).Nonempty := by
  rw [← Finset.card_pos, card_alphabeticTrees hn]
  refine Nat.pos_of_ne_zero fun h0 ↦ (Nat.centralBinom_ne_zero (n - 1)) ?_
  have hc := succ_mul_catalan_eq_centralBinom (n - 1); rw [h0, mul_zero] at hc; exact hc.symm

/-- Weighted external path length `∑ i, w i * pathDepth t i` of a binary tree shape on `Fin n`. -/
def weightedPathLength {n : ℕ} (w : Fin n → ℝ) (t : BinaryTreeShape (Fin n)) : ℝ :=
  ∑ i : Fin n, w i * (pathDepth t i : ℝ)

/-- Definitional unfolding of `PaperLib.BinaryTreeShape.weightedPathLength`. -/
theorem weightedPathLength_def {n : ℕ} (w : Fin n → ℝ) (t : BinaryTreeShape (Fin n)) :
    weightedPathLength w t = ∑ i : Fin n, w i * (pathDepth t i : ℝ) := by rfl

@[simp] theorem weightedPathLength_leaf_zero (w : Fin 1 → ℝ) :
    weightedPathLength w (.leaf 0) = 0 := by simp [weightedPathLength]

private lemma sum_filter_lt_eq {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k ≤ n)
    (f : Fin n → M) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), f i) = ∑ a : Fin k, f (Fin.castLE hk a) :=
  (Finset.sum_bij (fun (a : Fin k) _ ↦ Fin.castLE hk a) (fun a _ ↦ by simp [a.2])
    (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k ≤ n) (f : Fin n → M) :
    (∑ i : Fin n, f i) =
      (∑ a : Fin k, f (Fin.castLE hk a)) + ∑ b : Fin (n - k), f ⟨k + b.1, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k),
    sum_filter_lt_eq hk]; congr 1; symm
  refine Finset.sum_bij (fun (b : Fin (n - k)) _ ↦ (⟨k + b.1, by omega⟩ : Fin n))
    (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ shiftFin_injective hk h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  have hik : k ≤ i.1 := not_lt.mp (Finset.mem_filter.mp hi).2
  exact ⟨⟨i.1 - k, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩

/-- Branch split identity for `weightedPathLength` on a glued alphabetic tree: the root adds the
total weight `∑ i, w i` to the left and right subtree path lengths. -/
theorem weightedPathLength_branch_map {n k : ℕ} (hk : k ≤ n) (w : Fin n → ℝ)
    {l₀ : BinaryTreeShape (Fin k)} {r₀ : BinaryTreeShape (Fin (n - k))}
    (hl₀ : IsAlphabeticFin k l₀) (hr₀ : IsAlphabeticFin (n - k) r₀) :
    weightedPathLength w (.branch (map (Fin.castLE hk) l₀)
        (map (fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩) r₀)) =
      (∑ i : Fin n, w i) + weightedPathLength (fun a : Fin k ↦ w (Fin.castLE hk a)) l₀ +
        weightedPathLength (fun b : Fin (n - k) ↦ w ⟨k + b.1, by omega⟩) r₀ := by
  rw [weightedPathLength_def, sum_fin_split hk, sum_fin_split hk,
    weightedPathLength_def, weightedPathLength_def]
  simp_rw [pathDepth_branch_map_left hk r₀ hl₀, pathDepth_branch_map_right hk l₀ hr₀,
    Nat.cast_add, Nat.cast_one, mul_add, mul_one, Finset.sum_add_distrib]; ring

/-- An alphabetic tree `t` on `Fin n` is optimal for weights `w : Fin n → ℝ` when it minimizes
`weightedPathLength w` over all alphabetic trees on `Fin n`. -/
def IsOptimalAlphabeticTree {n : ℕ} (w : Fin n → ℝ) (t : BinaryTreeShape (Fin n)) : Prop :=
  IsAlphabeticFin n t ∧ ∀ t' : BinaryTreeShape (Fin n), IsAlphabeticFin n t' →
    weightedPathLength w t ≤ weightedPathLength w t'

/-- Definitional unfolding of `PaperLib.BinaryTreeShape.IsOptimalAlphabeticTree`. -/
theorem isOptimalAlphabeticTree_def {n : ℕ} (w : Fin n → ℝ) (t : BinaryTreeShape (Fin n)) :
    IsOptimalAlphabeticTree w t = (IsAlphabeticFin n t ∧ ∀ t' : BinaryTreeShape (Fin n),
      IsAlphabeticFin n t' → weightedPathLength w t ≤ weightedPathLength w t') := by rfl

@[grind =] theorem isOptimalAlphabeticTree_iff {n : ℕ} {w : Fin n → ℝ}
    {t : BinaryTreeShape (Fin n)} : IsOptimalAlphabeticTree w t ↔ IsAlphabeticFin n t ∧
      ∀ t' : BinaryTreeShape (Fin n), IsAlphabeticFin n t' →
        weightedPathLength w t ≤ weightedPathLength w t' := by exact Iff.rfl

/-- For every `1 ≤ n` and weight vector `w : Fin n → ℝ`, there exists an optimal alphabetic tree. -/
theorem exists_isOptimalAlphabeticTree {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) :
    ∃ t : BinaryTreeShape (Fin n), IsOptimalAlphabeticTree w t := by
  obtain ⟨t, ht_mem, ht_min⟩ :=
    Finset.exists_min_image (alphabeticTrees n) (weightedPathLength w) (alphabeticTrees_nonempty hn)
  exact ⟨t, mem_alphabeticTrees.mp ht_mem, fun t' ht' ↦ ht_min t' (mem_alphabeticTrees.mpr ht')⟩

/-- Relabelling leaves along an injective tuple `f : Fin n → α` restricts
`PaperLib.BinaryTreeShape.map f` to an explicit equivalence between standard alphabetic binary
trees on `Fin n` and binary tree shapes on `α` with `s.leafLabels = List.ofFn f`. -/
noncomputable def alphabeticMapEquiv {α : Type*} {n : ℕ} {f : Fin n → α}
    (hf : Function.Injective f) :
    {t : BinaryTreeShape (Fin n) // IsAlphabeticFin n t} ≃
      {s : BinaryTreeShape α // s.leafLabels = List.ofFn f} where
  toFun t := ⟨map f t.1, by rw [leafLabels_map, t.2, List.map_ofFn, Function.comp_id]⟩
  invFun s :=
    have : Nonempty (Fin n) := ⟨⟨0, by
      have h := congrArg List.length s.2
      rw [length_leafLabels_eq_numBranches_add_one, List.length_ofFn] at h; omega⟩⟩
    ⟨map (Function.invFun f) s.1, by
      rw [isAlphabeticFin_iff, leafLabels_map, s.2, List.map_ofFn]
      exact congrArg List.ofFn (funext (Function.leftInverse_invFun hf))⟩
  left_inv t := Subtype.ext <| by
    have : Nonempty (Fin n) := ⟨⟨0, t.2.one_le⟩⟩; dsimp only; rw [map_map]
    exact (map_congr fun i _ ↦ Function.leftInverse_invFun hf i).trans (map_id t.1)
  right_inv s := Subtype.ext <| by
    have : Nonempty (Fin n) := ⟨⟨0, by
      have h := congrArg List.length s.2
      rw [length_leafLabels_eq_numBranches_add_one, List.length_ofFn] at h; omega⟩⟩
    dsimp only; rw [map_map]; refine (map_congr fun a ha ↦ ?_).trans (map_id s.1)
    rw [s.2, List.mem_ofFn] at ha; rcases ha with ⟨i, rfl⟩
    exact congrArg f (Function.leftInverse_invFun hf i)

@[simp, grind =] theorem alphabeticMapEquiv_apply {α : Type*} {n : ℕ} {f : Fin n → α}
    (hf : Function.Injective f) (t : {t : BinaryTreeShape (Fin n) // IsAlphabeticFin n t}) :
    (alphabeticMapEquiv hf t).1 = map f t.1 := by rfl

@[simp] theorem map_alphabeticMapEquiv_symm_apply {α : Type*} {n : ℕ} {f : Fin n → α}
    (hf : Function.Injective f) (s : {s : BinaryTreeShape α // s.leafLabels = List.ofFn f}) :
    map f ((alphabeticMapEquiv hf).symm s).1 = s.1 :=
  (alphabeticMapEquiv_apply hf _).symm.trans
    (congrArg Subtype.val ((alphabeticMapEquiv hf).apply_symm_apply s))

@[simp] theorem alphabeticMapEquiv_symm_apply {α : Type*} {n : ℕ} {f : Fin n → α}
    (hf : Function.Injective f) (t : BinaryTreeShape (Fin n))
    (hs : (map f t).leafLabels = List.ofFn f) :
    ((alphabeticMapEquiv hf).symm ⟨map f t, hs⟩).1 = t :=
  map_injective hf (map_alphabeticMapEquiv_symm_apply hf ⟨map f t, hs⟩)

/-- `alphabeticMapEquiv` preserves root-to-leaf depths along `f`. -/
theorem pathDepth_alphabeticMapEquiv {α : Type*} [DecidableEq α] {n : ℕ} {f : Fin n → α}
    (hf : Function.Injective f) (t : {t : BinaryTreeShape (Fin n) // IsAlphabeticFin n t})
    (i : Fin n) : pathDepth (alphabeticMapEquiv hf t).1 (f i) = pathDepth t.1 i :=
  pathDepth_map hf t.1 i

/-- The inverse of `alphabeticMapEquiv` preserves root-to-leaf depths along `f`. -/
@[simp] theorem pathDepth_alphabeticMapEquiv_symm {α : Type*} [DecidableEq α] {n : ℕ}
    {f : Fin n → α} (hf : Function.Injective f)
    (s : {s : BinaryTreeShape α // s.leafLabels = List.ofFn f}) (i : Fin n) :
    pathDepth ((alphabeticMapEquiv hf).symm s).1 i = pathDepth s.1 (f i) := by
  rw [← pathDepth_map hf ((alphabeticMapEquiv hf).symm s).1 i, map_alphabeticMapEquiv_symm_apply]

/-- Relabelling via `alphabeticMapEquiv` identifies the general tuple path length
`∑ i, w i * s.pathDepth (f i)` with `weightedPathLength w` on `Fin n`. -/
theorem weightedPathLength_alphabeticMapEquiv_symm {α : Type*} [DecidableEq α] {n : ℕ}
    {f : Fin n → α} (hf : Function.Injective f) (w : Fin n → ℝ)
    (s : {s : BinaryTreeShape α // s.leafLabels = List.ofFn f}) :
    weightedPathLength w ((alphabeticMapEquiv hf).symm s).1 =
      ∑ i : Fin n, w i * (pathDepth s.1 (f i) : ℝ) := by simp [weightedPathLength_def]
end Alphabetic

/-! ### 3. Dyadic Kraft Identity, Monotone Kraft Converse, and Shannon–Gibbs Bound -/
section KraftMonotone

/-- **Dyadic Kraft identity for alphabetic binary trees**: for `1 ≤ n`, every alphabetic binary
tree `t` on `Fin n` satisfies `∑ i : Fin n, (1 / 2 : ℝ) ^ pathDepth t i = 1`. -/
theorem IsAlphabeticFin.sum_half_pow_pathDepth_eq_one {n : ℕ} (hn : 1 ≤ n)
    {t : BinaryTreeShape (Fin n)} (ht : IsAlphabeticFin n t) :
    ∑ i : Fin n, (1 / 2 : ℝ) ^ pathDepth t i = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [isAlphabeticFin_one_iff.mp ht]; simp
    · cases t with
      | leaf _ =>
        have h := ht.length_leafLabels; simp only [leafLabels_leaf, List.length_singleton] at h
        omega
      | branch l r =>
        obtain ⟨k, hk, l₀, r₀, hk₁, _, hl₀, hr₀, rfl, rfl⟩ := ht.exists_branch_eq_map
        rw [sum_fin_split hk.le]
        simp_rw [pathDepth_branch_map_left hk.le r₀ hl₀, pathDepth_branch_map_right hk.le l₀ hr₀,
          pow_succ', ← Finset.mul_sum, ih k hk hk₁ hl₀, ih (n - k) (by omega) (by omega) hr₀]
        norm_num

private lemma two_pow_mul_half_pow {m a : ℕ} (ha : a ≤ m) :
    (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ a = ((2 ^ (m - a) : ℕ) : ℝ) := by
  conv_lhs => rw [← Nat.sub_add_cancel ha]
  rw [pow_add, mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]

/-- **Monotone Kraft converse for alphabetic binary trees**: any nondecreasing depth profile
`ℓ : Fin n → ℕ` (`1 ≤ n`) satisfying `∑ i : Fin n, (1 / 2 : ℝ) ^ ℓ i = 1` is realized as the exact
leaf-depth profile of an alphabetic binary tree on `Fin n`. -/
theorem exists_isAlphabeticFin_of_monotone_of_sum_eq_one {n : ℕ} (hn : 1 ≤ n)
    {ℓ : Fin n → ℕ} (hmono : Monotone ℓ) (hkraft : ∑ i : Fin n, (1 / 2 : ℝ) ^ ℓ i = 1) :
    ∃ t : BinaryTreeShape (Fin n), IsAlphabeticFin n t ∧ ∀ i : Fin n, pathDepth t i = ℓ i := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have h0 : ℓ 0 = 0 := by
        rw [Fin.sum_univ_one] at hkraft; by_contra hne
        linarith [pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
          (Nat.pos_of_ne_zero hne)]
      exact ⟨.leaf 0, isAlphabeticFin_one_iff.mpr rfl,
        fun i ↦ by rw [Subsingleton.elim i 0, pathDepth_leaf, h0]⟩
    · classical
      let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨n - 1, by omega⟩
      have hpos_all : ∀ i : Fin n, 1 ≤ ℓ i := by
        suffices h0 : 1 ≤ ℓ i₀ from
          fun i ↦ h0.trans (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.1)))
        by_contra h0; have hne01 : i₀ ≠ i₁ := fun heq ↦ by
          have hv := congrArg Fin.val heq; simp only [i₀, i₁] at hv; omega
        have htwo : (1 / 2 : ℝ) ^ ℓ i₀ + (1 / 2 : ℝ) ^ ℓ i₁ ≤ ∑ i : Fin n, (1 / 2 : ℝ) ^ ℓ i := by
          rw [← Finset.sum_pair (f := fun i : Fin n ↦ (1 / 2 : ℝ) ^ ℓ i) hne01]
          exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ pow_nonneg (by norm_num) (ℓ i)
        rw [show ℓ i₀ = 0 by omega, pow_zero, hkraft] at htwo
        linarith [pow_pos (a := (1 / 2 : ℝ)) (by norm_num) (ℓ i₁)]
      let prefSum : ℕ → ℝ := fun m ↦
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), (1 / 2 : ℝ) ^ ℓ i
      have hPn1 : (1 / 2 : ℝ) ≤ prefSum (n - 1) := by
        have hsplit := sum_fin_split (k := n - 1) (by omega) (fun i : Fin n ↦ (1 / 2 : ℝ) ^ ℓ i)
        rw [hkraft, ← sum_filter_lt_eq (by omega) (fun i : Fin n ↦ (1 / 2 : ℝ) ^ ℓ i)] at hsplit
        have h1 : (∑ b : Fin (n - (n - 1)), (1 / 2 : ℝ) ^ ℓ ⟨n - 1 + b.1, by omega⟩) =
            (1 / 2 : ℝ) ^ ℓ i₁ :=
          Finset.sum_eq_single ⟨0, by omega⟩ (fun b _ hb ↦ absurd (Fin.ext (by omega)) hb)
            (fun h ↦ absurd (Finset.mem_univ _) h)
        change 1 = prefSum (n - 1) + _ at hsplit; rw [h1] at hsplit
        linarith [pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (hpos_all i₁)]
      have hex : ∃ m : ℕ, (1 / 2 : ℝ) ≤ prefSum m := ⟨n - 1, hPn1⟩
      let k : ℕ := Nat.find hex; have hk_ge : (1 / 2 : ℝ) ≤ prefSum k := Nat.find_spec hex
      have hk_lt : k < n := Nat.lt_of_le_of_lt (Nat.find_min' hex hPn1) (by omega)
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        rw [show k = 0 by omega, show prefSum 0 = 0 by simp [prefSum]] at hk_ge; linarith
      have hk_prev_lt : prefSum (k - 1) < 1 / 2 :=
        lt_of_not_ge (Nat.find_min hex (by omega : k - 1 < k))
      let ik : Fin n := ⟨k - 1, by omega⟩; let m : ℕ := ℓ ik
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k - 1
      have hS_ins : Finset.univ.filter (fun i : Fin n ↦ i.1 < k) = insert ik S := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ik, S]; omega
      have hpref_succ : prefSum k = prefSum (k - 1) + (1 / 2 : ℝ) ^ m := by
        dsimp only [prefSum, m]; rw [hS_ins, Finset.sum_insert (by simp [S, ik]), add_comm]
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
      have hS_scale : (2 : ℝ) ^ m * prefSum (k - 1) = ((∑ i ∈ S, 2 ^ (m - ℓ i) : ℕ) : ℝ) := by
        dsimp only [prefSum]; change (2 : ℝ) ^ m * (∑ i ∈ S, (1 / 2 : ℝ) ^ ℓ i) = _
        rw [Finset.mul_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i hi ↦ two_pow_mul_half_pow ?_
        have := (Finset.mem_filter.mp hi).2
        exact hmono (Fin.le_iff_val_le_val.mpr (by dsimp [ik]; omega))
      have hRHS_scale : (2 : ℝ) ^ m * (1 / 2 : ℝ) = ((2 ^ (m - 1) : ℕ) : ℝ) := by
        simpa using two_pow_mul_half_pow (hpos_all ik)
      have hmul_lt : ((∑ i ∈ S, 2 ^ (m - ℓ i) : ℕ) : ℝ) < ((2 ^ (m - 1) : ℕ) : ℝ) := by
        rw [← hS_scale, ← hRHS_scale]; exact mul_lt_mul_of_pos_left hk_prev_lt h2m_pos
      have hk_le_half : prefSum k ≤ 1 / 2 := by
        refine le_of_mul_le_mul_left ?_ h2m_pos
        rw [hpref_succ, mul_add, hS_scale, show (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 by simp,
          hRHS_scale]
        exact_mod_cast (show (∑ i ∈ S, 2 ^ (m - ℓ i)) + 1 ≤ 2 ^ (m - 1) by
          have := Nat.cast_lt.mp hmul_lt; omega)
      have hleft_sum : (∑ a : Fin k, (1 / 2 : ℝ) ^ ℓ (Fin.castLE hk_lt.le a)) = 1 / 2 :=
        (sum_filter_lt_eq hk_lt.le _).symm.trans (le_antisymm hk_le_half hk_ge)
      have hright_sum : (∑ b : Fin (n - k), (1 / 2 : ℝ) ^ ℓ ⟨k + b.1, by omega⟩) = 1 / 2 := by
        have hsplit_all := sum_fin_split hk_lt.le (fun i : Fin n ↦ (1 / 2 : ℝ) ^ ℓ i)
        rw [hkraft, hleft_sum] at hsplit_all; linarith
      have hstep : ∀ x : Fin n, (1 / 2 : ℝ) ^ ℓ x = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (ℓ x - 1) :=
        fun x ↦ by rw [← pow_succ', Nat.sub_add_cancel (hpos_all x)]
      have hmonoL : Monotone (fun a : Fin k ↦ ℓ (Fin.castLE hk_lt.le a) - 1) := fun _ _ ha ↦
        Nat.sub_le_sub_right (hmono (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp ha))) 1
      have hmonoR : Monotone (fun b : Fin (n - k) ↦ ℓ ⟨k + b.1, by omega⟩ - 1) := fun _ _ hb ↦
        Nat.sub_le_sub_right
          (hmono (Fin.le_iff_val_le_val.mpr (by have := Fin.le_iff_val_le_val.mp hb; dsimp; omega)))
          1
      simp_rw [hstep, ← Finset.mul_sum] at hleft_sum hright_sum
      obtain ⟨l₀, hl₀, hdepthL⟩ := ih k hk_lt hk_pos hmonoL (by linarith)
      obtain ⟨r₀, hr₀, hdepthR⟩ := ih (n - k) (by omega) (by omega) hmonoR (by linarith)
      refine ⟨.branch (map (Fin.castLE hk_lt.le) l₀)
        (map (fun b : Fin (n - k) ↦ ⟨k + b.1, by omega⟩) r₀),
        isAlphabeticFin_branch_map hk_lt.le hl₀ hr₀, fun i ↦ ?_⟩
      by_cases hik : i.1 < k
      · have hi_eq : Fin.castLE hk_lt.le ⟨i.1, hik⟩ = i := rfl
        conv_lhs => rw [← hi_eq]
        rw [pathDepth_branch_map_left hk_lt.le r₀ hl₀ ⟨i.1, hik⟩, hdepthL]
        have hp := hpos_all i; dsimp; omega
      · rw [pathDepth_branch_map_right_eq hk_lt.le l₀ hr₀
          (b := ⟨i.1 - k, by omega⟩) (by dsimp; omega), hdepthR]
        have hi_eq : (⟨k + (i.1 - k), by omega⟩ : Fin n) = i := by ext; dsimp; omega
        dsimp; rw [hi_eq]; have hp := hpos_all i; omega

/-- **Necessity of monotonicity in the alphabetic Kraft converse**: the depth profile
`![2, 1, 2] : Fin 3 → ℕ` satisfies `∑ i, (1 / 2) ^ ℓ i = 1` yet fails `Monotone` and is not
realized as `pathDepth t` by any alphabetic binary tree on `Fin 3`. -/
theorem not_exists_isAlphabeticFin_three_two_one_two :
    let ℓ : Fin 3 → ℕ := ![2, 1, 2]
    (∑ i : Fin 3, (1 / 2 : ℝ) ^ ℓ i = 1) ∧ ¬ Monotone ℓ ∧
      ¬ ∃ t : BinaryTreeShape (Fin 3), IsAlphabeticFin 3 t ∧ ∀ i : Fin 3, pathDepth t i = ℓ i := by
  let ℓ : Fin 3 → ℕ := ![2, 1, 2]
  refine ⟨by rw [Fin.sum_univ_three]; norm_num [ℓ],
    fun hm ↦ absurd (hm (show (0 : Fin 3) ≤ 1 by decide)) (by decide), ?_⟩
  rintro ⟨t, ht, hdepth⟩; rcases isAlphabeticFin_three_iff.mp ht with rfl | rfl
  · exact absurd (hdepth 0) (by decide)
  · exact absurd (hdepth 1) (by decide)

private lemma sum_negMulLog_decomp {n : ℕ} (w : Fin n → ℝ) (t : BinaryTreeShape (Fin n)) :
    ∑ i : Fin n, Real.negMulLog (w i) = weightedPathLength w t * Real.log 2 +
        ∑ i : Fin n, (1 / 2 : ℝ) ^ pathDepth t i *
          Real.negMulLog (w i / (1 / 2 : ℝ) ^ pathDepth t i) := by
  rw [weightedPathLength_def, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set r : ℝ := (1 / 2 : ℝ) ^ pathDepth t i; have hr : r ≠ 0 := pow_ne_zero _ (by norm_num)
  have hlog : Real.negMulLog r = r * (pathDepth t i : ℝ) * Real.log 2 := by
    simp only [Real.negMulLog, r, Real.log_pow, one_div, Real.log_inv]; ring
  rw [show Real.negMulLog (w i) = Real.negMulLog (r * (w i / r)) by rw [mul_div_cancel₀ _ hr],
    Real.negMulLog_mul, hlog, show (w i / r) * (r * (pathDepth t i : ℝ) * Real.log 2) =
      (w i / r * r) * (pathDepth t i : ℝ) * Real.log 2 by ring, div_mul_cancel₀ _ hr]

private lemma negMulLog_ratio_term_le {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    (1 / 2 : ℝ) ^ d * Real.negMulLog (x / (1 / 2 : ℝ) ^ d) ≤ (1 / 2 : ℝ) ^ d - x := by
  have hr : 0 < (1 / 2 : ℝ) ^ d := pow_pos (by norm_num) d
  have h := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self (div_nonneg hx hr.le)) hr.le
  rwa [mul_sub, mul_one, mul_div_cancel₀ _ hr.ne'] at h

/-- **Shannon–Gibbs lower bound for alphabetic tree path length**: for `1 ≤ n`,
`IsAlphabeticFin n t`, and probability weights `w` (`0 ≤ w i`, `∑ i, w i = 1`), binary Shannon
entropy is at most `weightedPathLength w t`. -/
theorem sum_negMulLog_div_log_two_le_weightedPathLength {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℝ} {t : BinaryTreeShape (Fin n)} (ht : IsAlphabeticFin n t)
    (hw_nonneg : ∀ i : Fin n, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1) :
    (∑ i : Fin n, Real.negMulLog (w i)) / Real.log 2 ≤ weightedPathLength w t := by
  rw [div_le_iff₀ (Real.log_pos (by norm_num)), sum_negMulLog_decomp w t]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    negMulLog_ratio_term_le (hw_nonneg i) (pathDepth t i)
  rw [Finset.sum_sub_distrib, ht.sum_half_pow_pathDepth_eq_one hn, hw_sum, sub_self] at hsum
  linarith

/-- **Equality case of the Shannon–Gibbs path-length bound**: for `1 ≤ n`, `IsAlphabeticFin n t`,
and probability weights `w` (`0 ≤ w i`, `∑ i, w i = 1`), binary Shannon entropy equals
`weightedPathLength w t` if and only if `w i = (1 / 2) ^ pathDepth t i` for every `i : Fin n`. -/
theorem sum_negMulLog_div_log_two_eq_weightedPathLength_iff {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℝ} {t : BinaryTreeShape (Fin n)} (ht : IsAlphabeticFin n t)
    (hw_nonneg : ∀ i : Fin n, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1) :
    (∑ i : Fin n, Real.negMulLog (w i)) / Real.log 2 = weightedPathLength w t ↔
      ∀ i : Fin n, w i = (1 / 2 : ℝ) ^ pathDepth t i := by
  rw [div_eq_iff (Real.log_pos (by norm_num)).ne', sum_negMulLog_decomp w t]
  refine ⟨fun heq i ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    have hr : 0 < (1 / 2 : ℝ) ^ pathDepth t i := pow_pos (by norm_num) _
    have hlt_i := mul_lt_mul_of_pos_left (Real.negMulLog_lt_one_sub_self
      (div_nonneg (hw_nonneg i) hr.le) fun h1 ↦ hne ((div_eq_one_iff_eq hr.ne').mp h1)) hr
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hr.ne'] at hlt_i
    have hsum_lt := Finset.sum_lt_sum
      (fun j _ ↦ negMulLog_ratio_term_le (hw_nonneg j) (pathDepth t j))
      ⟨i, Finset.mem_univ i, hlt_i⟩
    rw [Finset.sum_sub_distrib, ht.sum_half_pow_pathDepth_eq_one hn, hw_sum, sub_self] at hsum_lt
    linarith
  · have hzero : ∑ i : Fin n,
        (1 / 2 : ℝ) ^ pathDepth t i * Real.negMulLog (w i / (1 / 2 : ℝ) ^ pathDepth t i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [h i, div_self (pow_ne_zero _ (by norm_num)), Real.negMulLog_one, mul_zero]
    linarith
end KraftMonotone

/-! ### 4. Strict Weight Antitonicity, Monotone Depths, and Rightmost-Cherry Contraction -/
section MonotoneCherry

/-- **Monotone leaf depths under strictly antitone weights**: if `w : Fin n → ℝ` satisfies
`StrictAnti w`, every optimal alphabetic tree `t` for `w` has `Monotone (pathDepth t)`. -/
theorem IsOptimalAlphabeticTree.monotone_pathDepth_of_strictAnti {n : ℕ} {w : Fin n → ℝ}
    (hw : StrictAnti w) {t : BinaryTreeShape (Fin n)} (ht : IsOptimalAlphabeticTree w t) :
    Monotone (pathDepth t) := by
  classical
  have hn : 1 ≤ n := ht.1.one_le
  let cost : Equiv.Perm (Fin n) → ℝ := fun τ ↦ ∑ k : Fin n, w k * (pathDepth t (τ k) : ℝ)
  have hmono_of_min : ∀ τ : Equiv.Perm (Fin n),
      (∀ σ : Equiv.Perm (Fin n), cost τ ≤ cost σ) → Monotone (pathDepth t ∘ τ) := by
    intro τ hmin i j hij; rcases eq_or_lt_of_le hij with rfl | hij_lt
    · exact le_rfl
    · by_contra hnot_le; have hgt : pathDepth t (τ j) < pathDepth t (τ i) := not_le.mp hnot_le
      let σ : Equiv.Perm (Fin n) := (Equiv.swap i j).trans τ
      have hdiff : cost σ - cost τ =
          (w i - w j) * ((pathDepth t (τ j) : ℝ) - (pathDepth t (τ i) : ℝ)) := by
        dsimp only [cost]; rw [← Finset.sum_sub_distrib]
        have hsub : ∑ k : Fin n, (w k * (pathDepth t (σ k) : ℝ) - w k * (pathDepth t (τ k) : ℝ)) =
            ∑ k ∈ ({i, j} : Finset (Fin n)),
              (w k * (pathDepth t (σ k) : ℝ) - w k * (pathDepth t (τ k) : ℝ)) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [show σ k = τ k by simp [σ, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2], sub_self]
        rw [hsub, Finset.sum_pair hij_lt.ne, show σ i = τ j by simp [σ],
          show σ j = τ i by simp [σ]]; ring
      linarith [hmin σ, sub_neg.mp (hdiff ▸ mul_neg_of_pos_of_neg
        (sub_pos.mpr (hw hij_lt)) (sub_neg.mpr (Nat.cast_lt.mpr hgt)))]
  obtain ⟨τ₀, _, hmin₀⟩ :=
    Finset.exists_min_image Finset.univ cost ⟨Equiv.refl (Fin n), Finset.mem_univ _⟩
  rcases eq_or_lt_of_le (hmin₀ (Equiv.refl (Fin n)) (Finset.mem_univ _)) with heq | hlt
  · exact hmono_of_min (Equiv.refl (Fin n)) fun σ ↦ heq ▸ hmin₀ σ (Finset.mem_univ _)
  · obtain ⟨t', ht'_alpha, ht'_depth⟩ := exists_isAlphabeticFin_of_monotone_of_sum_eq_one hn
      (hmono_of_min τ₀ fun σ ↦ hmin₀ σ (Finset.mem_univ _))
      ((Equiv.sum_comp τ₀ fun i ↦ (1 / 2 : ℝ) ^ pathDepth t i).trans
        (ht.1.sum_half_pow_pathDepth_eq_one hn))
    have hwpl_eq : weightedPathLength w t' = cost τ₀ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [ht'_depth i]; rfl
    have hwpl_id : cost (Equiv.refl (Fin n)) = weightedPathLength w t := by
      simp [cost, weightedPathLength_def]
    linarith [ht.2 t' ht'_alpha]

private lemma split_length_le_sub_two_of_monotone_pathDepth {n : ℕ} (hn : 3 ≤ n)
    {l r : BinaryTreeShape (Fin n)} (ht : IsAlphabeticFin n (.branch l r))
    (hmono : Monotone (pathDepth (branch l r))) : l.leafLabels.length ≤ n - 2 := by
  obtain ⟨k, hk, l₀, r₀, _hk₁, hk_len, hl₀, hr₀, rfl, rfl⟩ := ht.exists_branch_eq_map
  rw [hk_len]; by_contra hnot
  have hr_depth : (pathDepth (branch (map (Fin.castLE hk.le) l₀)
      (map (fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩) r₀))) ⟨n - 1, by omega⟩ = 1 := by
    rw [pathDepth_branch_map_right_eq hk.le l₀ hr₀ (b := ⟨0, by omega⟩) (by dsimp; omega)]
    obtain ⟨_, rfl⟩ := (numBranches_eq_zero_iff r₀).mp (by have := hr₀.numBranches_eq; omega); rfl
  have hl_depth : 2 ≤ (pathDepth (branch (map (Fin.castLE hk.le) l₀)
      (map (fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩) r₀))) ⟨n - 2, by omega⟩ := by
    let a : Fin k := ⟨n - 2, by omega⟩
    rw [show (⟨n - 2, by omega⟩ : Fin n) = Fin.castLE hk.le a from rfl,
      pathDepth_branch_map_left hk.le r₀ hl₀ a]; cases l₀ with
    | leaf _ =>
      have h := hl₀.length_leafLabels
      simp only [leafLabels_leaf, List.length_singleton] at h; omega
    | branch u v =>
      have := one_le_pathDepth_of_mem_branch (l := u) (r := v) (hl₀.mem_leafLabels a); omega
  have := hmono (show (⟨n - 2, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ from
    Fin.le_iff_val_le_val.mpr (by dsimp; omega)); omega

private lemma monotone_pathDepth_right_of_branch_map {n k : ℕ} (hk : k ≤ n)
    (l₀ : BinaryTreeShape (Fin k)) {r₀ : BinaryTreeShape (Fin (n - k))}
    (hr₀ : IsAlphabeticFin (n - k) r₀)
    (hmono : Monotone (pathDepth (branch (map (Fin.castLE hk) l₀)
      (map (fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩) r₀)))) :
    Monotone (pathDepth r₀) := fun b₁ b₂ hb ↦ by
  have hle := hmono (show (⟨k + b₁.1, by omega⟩ : Fin n) ≤ ⟨k + b₂.1, by omega⟩ from
    Fin.le_iff_val_le_val.mpr (by have := Fin.le_iff_val_le_val.mp hb; dsimp; omega))
  rw [pathDepth_branch_map_right hk l₀ hr₀ b₁, pathDepth_branch_map_right hk l₀ hr₀ b₂] at hle
  omega

private lemma rightmost_cherry_mem_map_shift {n k : ℕ} (hk : k ≤ n - 2) (hn : 3 ≤ n)
    {r₀ : BinaryTreeShape (Fin (n - k))}
    (hch : ({⟨n - k - 2, by omega⟩, ⟨n - k - 1, by omega⟩} : Finset (Fin (n - k))) ∈
      r₀.cherries) : ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ∈
      (map (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n)) r₀).cherries := by
  rw [cherries_map, Finset.mem_image]
  refine ⟨{⟨n - k - 2, by omega⟩, ⟨n - k - 1, by omega⟩}, hch, ?_⟩
  simp only [Finset.image_insert, Finset.image_singleton]
  congr 1; · ext; dsimp; omega
  · congr 1; ext; dsimp; omega

private lemma rightmost_cherry_and_contract {m : ℕ} (hm : 2 ≤ m) {u : BinaryTreeShape (Fin m)}
    (hu : IsAlphabeticFin m u) (hmono : Monotone (pathDepth u)) :
    ({⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)) ∈ u.cherries ∧
      (pathDepth u ⟨m - 2, by omega⟩ = pathDepth u ⟨m - 1, by omega⟩ ∧
        1 ≤ pathDepth u ⟨m - 1, by omega⟩) ∧
      ∃ u' : BinaryTreeShape (Fin (m - 1)), IsAlphabeticFin (m - 1) u' ∧
        (∀ j : Fin (m - 2), pathDepth u' ⟨j.1, by omega⟩ = pathDepth u ⟨j.1, by omega⟩) ∧
        pathDepth u' ⟨m - 2, by omega⟩ + 1 = pathDepth u ⟨m - 2, by omega⟩ := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hm3
    · rw [isAlphabeticFin_two_iff.mp hu]
      exact ⟨by simp, ⟨rfl, by simp [pathDepth_branch]⟩, .leaf 0, isAlphabeticFin_one_iff.mpr rfl,
        fun j ↦ Fin.elim0 j, by simp [pathDepth_branch]⟩
    · cases u with
      | leaf _ =>
        have h := hu.length_leafLabels; simp only [leafLabels_leaf, List.length_singleton] at h
        omega
      | branch l r =>
        have hk_le_len := split_length_le_sub_two_of_monotone_pathDepth hm3 hu hmono
        obtain ⟨k, hk, l₀, r₀, hk₁, hk_len, hl₀, hr₀, rfl, rfl⟩ := hu.exists_branch_eq_map
        rw [hk_len] at hk_le_len
        obtain ⟨hch_r₀, ⟨heq_r₀, hge1_r₀⟩, r₀', hr₀'_alpha, hr₀'_keep, hr₀'_contract⟩ :=
          ih (m - k) (by omega) (by omega) hr₀
            (monotone_pathDepth_right_of_branch_map hk.le l₀ hr₀ hmono)
        have hd_m2 := pathDepth_branch_map_right_eq hk.le l₀ hr₀
          (i := ⟨m - 2, by omega⟩) (b := ⟨m - k - 2, by omega⟩) (by dsimp; omega)
        have hd_m1 := pathDepth_branch_map_right_eq hk.le l₀ hr₀
          (i := ⟨m - 1, by omega⟩) (b := ⟨m - k - 1, by omega⟩) (by dsimp; omega)
        have hk_le_m1 : k ≤ m - 1 := by omega
        let castR' : Fin (m - k - 1) → Fin (m - 1 - k) := Fin.cast (by omega)
        let r₁ : BinaryTreeShape (Fin (m - 1 - k)) := map castR' r₀'
        have hr₁_alpha : IsAlphabeticFin (m - 1 - k) r₁ := by
          rw [isAlphabeticFin_iff, leafLabels_map, hr₀'_alpha, List.map_ofFn]
          exact List.ext_getElem (by simp; omega) fun _ _ _ ↦ by simp [castR']
        have hcastR'_inj : Function.Injective castR' := (Fin.castOrderIso (by omega)).injective
        refine ⟨cherries_right_subset _ _ (rightmost_cherry_mem_map_shift hk_le_len hm3 hch_r₀),
          ⟨by omega, by omega⟩, .branch (map (Fin.castLE hk_le_m1) l₀)
            (map (fun j : Fin (m - 1 - k) ↦ ⟨k + j.1, by omega⟩) r₁),
          isAlphabeticFin_branch_map hk_le_m1 hl₀ hr₁_alpha, fun j ↦ ?_, ?_⟩
        · by_cases hjk : j.1 < k
          · exact (pathDepth_branch_map_left hk_le_m1 r₁ hl₀ ⟨j.1, hjk⟩).trans
              (pathDepth_branch_map_left hk.le r₀ hl₀ ⟨j.1, hjk⟩).symm
          · rw [pathDepth_branch_map_right_eq hk_le_m1 l₀ hr₁_alpha
                (b := castR' ⟨j.1 - k, by omega⟩) (by dsimp [castR']; omega),
              pathDepth_branch_map_right_eq hk.le l₀ hr₀
                (b := ⟨j.1 - k, by omega⟩) (by dsimp; omega),
              pathDepth_map hcastR'_inj r₀' ⟨j.1 - k, by omega⟩, hr₀'_keep ⟨j.1 - k, by omega⟩]
        · rw [pathDepth_branch_map_right_eq hk_le_m1 l₀ hr₁_alpha
              (b := castR' ⟨m - k - 2, by omega⟩) (by dsimp [castR']; omega),
            pathDepth_map hcastR'_inj r₀' ⟨m - k - 2, by omega⟩, hd_m2]
          exact congrArg (· + 1) hr₀'_contract

/-- **Rightmost-cherry structure and contraction for optimal alphabetic trees under strictly
antitone weights**: for `3 ≤ n` and `StrictAnti w`, every optimal alphabetic tree `t` for `w`
splits at `1 ≤ k ≤ n - 2` with `{n - 2, n - 1} ∈ r.cherries`, equal depths `≥ 2` at `n - 2, n - 1`,
and an alphabetic contraction on `Fin (n - 1)`. -/
theorem IsOptimalAlphabeticTree.rightmost_cherry_of_strictAnti {n : ℕ} (hn : 3 ≤ n)
    {w : Fin n → ℝ} (hw : StrictAnti w) {t : BinaryTreeShape (Fin n)}
    (ht : IsOptimalAlphabeticTree w t) : (∃ l r : BinaryTreeShape (Fin n),
      t = .branch l r ∧ 1 ≤ l.leafLabels.length ∧ l.leafLabels.length ≤ n - 2 ∧
        ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ∈ r.cherries) ∧
    (pathDepth t ⟨n - 2, by omega⟩ = pathDepth t ⟨n - 1, by omega⟩ ∧
      2 ≤ pathDepth t ⟨n - 1, by omega⟩) ∧
    (∃ t' : BinaryTreeShape (Fin (n - 1)), IsAlphabeticFin (n - 1) t' ∧
      (∀ j : Fin (n - 2), pathDepth t' ⟨j.1, by omega⟩ = pathDepth t ⟨j.1, by omega⟩) ∧
      pathDepth t' ⟨n - 2, by omega⟩ + 1 = pathDepth t ⟨n - 2, by omega⟩) := by
  have hmono : Monotone (pathDepth t) := ht.monotone_pathDepth_of_strictAnti hw; cases t with
  | leaf _ =>
    have h := ht.1.length_leafLabels; simp only [leafLabels_leaf, List.length_singleton] at h; omega
  | branch l r =>
    have hk_le_len := split_length_le_sub_two_of_monotone_pathDepth hn ht.1 hmono
    obtain ⟨k, hk, l₀, r₀, hk₁, hk_len, _, hr₀, rfl, rfl⟩ := ht.1.exists_branch_eq_map
    obtain ⟨_, ⟨heq_d, _⟩, hcontract⟩ := rightmost_cherry_and_contract (by omega) ht.1 hmono
    obtain ⟨hch_r₀, ⟨_, _hge1_r₀⟩, _⟩ := rightmost_cherry_and_contract (by omega) hr₀
      (monotone_pathDepth_right_of_branch_map hk.le l₀ hr₀ hmono)
    have hd_last := pathDepth_branch_map_right_eq hk.le l₀ hr₀
      (i := ⟨n - 1, by omega⟩) (b := ⟨n - k - 1, by omega⟩) (by dsimp; omega)
    exact ⟨⟨_, _, rfl, hk_len.symm ▸ hk₁, hk_le_len,
      rightmost_cherry_mem_map_shift (hk_len ▸ hk_le_len) hn hch_r₀⟩,
      ⟨heq_d, by rw [hd_last]; omega⟩, hcontract⟩

/-- Root branch split `1 ≤ k ≤ n - 2` with `{n - 2, n - 1} ∈ r.cherries` under `StrictAnti w`. -/
theorem IsOptimalAlphabeticTree.exists_branch_rightmost_cherry_of_strictAnti {n : ℕ} (hn : 3 ≤ n)
    {w : Fin n → ℝ} (hw : StrictAnti w) {t : BinaryTreeShape (Fin n)}
    (ht : IsOptimalAlphabeticTree w t) : ∃ l r : BinaryTreeShape (Fin n),
      t = .branch l r ∧ 1 ≤ l.leafLabels.length ∧ l.leafLabels.length ≤ n - 2 ∧
        ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ∈ r.cherries :=
  (ht.rightmost_cherry_of_strictAnti hn hw).1

/-- Equal leaf depths of leaves `n - 2` and `n - 1` under `StrictAnti w` (`3 ≤ n`). -/
theorem IsOptimalAlphabeticTree.pathDepth_pred_eq_of_strictAnti {n : ℕ} (hn : 3 ≤ n)
    {w : Fin n → ℝ} (hw : StrictAnti w) {t : BinaryTreeShape (Fin n)}
    (ht : IsOptimalAlphabeticTree w t) :
    pathDepth t ⟨n - 2, by omega⟩ = pathDepth t ⟨n - 1, by omega⟩ :=
  (ht.rightmost_cherry_of_strictAnti hn hw).2.1.1

/-- Depth lower bound `2 ≤ pathDepth t (n - 1)` under `StrictAnti w` (`3 ≤ n`). -/
theorem IsOptimalAlphabeticTree.two_le_pathDepth_last_of_strictAnti {n : ℕ} (hn : 3 ≤ n)
    {w : Fin n → ℝ} (hw : StrictAnti w) {t : BinaryTreeShape (Fin n)}
    (ht : IsOptimalAlphabeticTree w t) : 2 ≤ pathDepth t ⟨n - 1, by omega⟩ :=
  (ht.rightmost_cherry_of_strictAnti hn hw).2.1.2

/-- Existence of the contracted alphabetic tree on `Fin (n - 1)` under `StrictAnti w` (`3 ≤ n`). -/
theorem IsOptimalAlphabeticTree.exists_contract_rightmost_cherry_of_strictAnti {n : ℕ} (hn : 3 ≤ n)
    {w : Fin n → ℝ} (hw : StrictAnti w) {t : BinaryTreeShape (Fin n)}
    (ht : IsOptimalAlphabeticTree w t) :
    ∃ t' : BinaryTreeShape (Fin (n - 1)), IsAlphabeticFin (n - 1) t' ∧
      (∀ j : Fin (n - 2), pathDepth t' ⟨j.1, by omega⟩ = pathDepth t ⟨j.1, by omega⟩) ∧
      pathDepth t' ⟨n - 2, by omega⟩ + 1 = pathDepth t ⟨n - 2, by omega⟩ :=
  (ht.rightmost_cherry_of_strictAnti hn hw).2.2

/-- Merge the last two weights of `w : Fin n → ℝ` (`3 ≤ n`) into index `n - 2` of `Fin (n - 1)`,
leaving the first `n - 2` coordinates unchanged. -/
def mergeLastWeights {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) : Fin (n - 1) → ℝ :=
  fun j ↦ if j.1 < n - 2 then w ⟨j.1, by omega⟩ else w ⟨n - 2, by omega⟩ + w ⟨n - 1, by omega⟩

/-- Definitional unfolding of `PaperLib.BinaryTreeShape.mergeLastWeights`. -/
theorem mergeLastWeights_def {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) (j : Fin (n - 1)) :
    mergeLastWeights hn w j =
      if j.1 < n - 2 then w ⟨j.1, by omega⟩ else w ⟨n - 2, by omega⟩ + w ⟨n - 1, by omega⟩ := by rfl

@[simp] theorem mergeLastWeights_of_lt {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) {j : Fin (n - 1)}
    (hj : j.1 < n - 2) : mergeLastWeights hn w j = w ⟨j.1, by omega⟩ := by
  simp [mergeLastWeights, hj]

@[simp] theorem mergeLastWeights_last {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ) :
    mergeLastWeights hn w ⟨n - 2, by omega⟩ = w ⟨n - 2, by omega⟩ + w ⟨n - 1, by omega⟩ := by
  simp [mergeLastWeights]

private lemma weightedPathLength_mergeLastWeights_add {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ)
    {t : BinaryTreeShape (Fin n)} {t' : BinaryTreeShape (Fin (n - 1))}
    (hkeep : ∀ j : Fin (n - 2), pathDepth t' ⟨j.1, by omega⟩ = pathDepth t ⟨j.1, by omega⟩)
    (hlast1 : pathDepth t' ⟨n - 2, by omega⟩ + 1 = pathDepth t ⟨n - 2, by omega⟩)
    (hlast2 : pathDepth t ⟨n - 2, by omega⟩ = pathDepth t ⟨n - 1, by omega⟩) :
    weightedPathLength w t = weightedPathLength (mergeLastWeights hn w) t' +
        (w ⟨n - 2, by omega⟩ + w ⟨n - 1, by omega⟩) := by
  rw [weightedPathLength_def, sum_fin_split (n := n) (k := n - 2) (by omega),
    weightedPathLength_def, sum_fin_split (n := n - 1) (k := n - 2) (by omega)]
  have hL : (∑ a : Fin (n - 2), w (Fin.castLE (by omega) a) *
        (pathDepth t (Fin.castLE (by omega) a) : ℝ)) =
      ∑ a : Fin (n - 2), mergeLastWeights hn w (Fin.castLE (by omega) a) *
        (pathDepth t' (Fin.castLE (by omega) a) : ℝ) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [mergeLastWeights_of_lt hn w a.2]
      exact congrArg (w _ * ·) (by exact_mod_cast (hkeep a).symm)
  have hR1 : (∑ b : Fin (n - (n - 2)), w ⟨n - 2 + b.1, by omega⟩ *
        (pathDepth t ⟨n - 2 + b.1, by omega⟩ : ℝ)) =
      w ⟨n - 2, by omega⟩ * ((pathDepth t' ⟨n - 2, by omega⟩ : ℝ) + 1) +
        w ⟨n - 1, by omega⟩ * ((pathDepth t' ⟨n - 2, by omega⟩ : ℝ) + 1) := by
    rw [← (Fin.castOrderIso (by omega : 2 = n - (n - 2))).toEquiv.sum_comp, Fin.sum_univ_two]
    have e0 : (⟨n - 2 + ((Fin.castOrderIso (by omega : 2 = n - (n - 2))) 0).1, by omega⟩ : Fin n) =
        ⟨n - 2, by omega⟩ := by ext; simp
    have e1 : (⟨n - 2 + ((Fin.castOrderIso (by omega : 2 = n - (n - 2))) 1).1, by omega⟩ : Fin n) =
        ⟨n - 1, by omega⟩ := by ext; simp; omega
    dsimp only [OrderIso.coe_toEquiv]; rw [e0, e1, ← hlast2, ← hlast1]; push_cast; rfl
  have hR2 : (∑ b : Fin (n - 1 - (n - 2)), mergeLastWeights hn w ⟨n - 2 + b.1, by omega⟩ *
        (pathDepth t' ⟨n - 2 + b.1, by omega⟩ : ℝ)) =
      (w ⟨n - 2, by omega⟩ + w ⟨n - 1, by omega⟩) * (pathDepth t' ⟨n - 2, by omega⟩ : ℝ) := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩
      (fun b _ hb ↦ absurd (Fin.ext (by have := b.2; dsimp at *; omega)) hb)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have e0 : (⟨n - 2 + (⟨0, by omega⟩ : Fin (n - 1 - (n - 2))).1, by omega⟩ : Fin (n - 1)) =
        ⟨n - 2, by omega⟩ := by ext; simp
    rw [e0, mergeLastWeights_last]
  rw [hL, hR1, hR2]; ring

private lemma exists_expand_rightmost_leaf {m : ℕ} (hm : 1 ≤ m) {u : BinaryTreeShape (Fin m)}
    (hu : IsAlphabeticFin m u) :
    ∃ v : BinaryTreeShape (Fin (m + 1)), IsAlphabeticFin (m + 1) v ∧
      (∀ j : Fin (m - 1), pathDepth v ⟨j.1, by omega⟩ = pathDepth u ⟨j.1, by omega⟩) ∧
      pathDepth v ⟨m - 1, by omega⟩ = pathDepth u ⟨m - 1, by omega⟩ + 1 ∧
      pathDepth v ⟨m, by omega⟩ = pathDepth u ⟨m - 1, by omega⟩ + 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [isAlphabeticFin_one_iff.mp hu]
      exact ⟨.branch (.leaf 0) (.leaf 1), isAlphabeticFin_two_iff.mpr rfl,
        fun j ↦ Fin.elim0 j, by simp [pathDepth_branch], by simp [pathDepth_branch]⟩
    · cases u with
      | leaf _ =>
        have h := hu.length_leafLabels; simp only [leafLabels_leaf, List.length_singleton] at h
        omega
      | branch l r =>
        obtain ⟨k, hk, l₀, r₀, _, _, hl₀, hr₀, rfl, rfl⟩ := hu.exists_branch_eq_map
        obtain ⟨r₀', hr₀'_alpha, hr₀'_keep, hr₀'_last1, hr₀'_last2⟩ :=
          ih (m - k) (by omega) (by omega) hr₀
        have hk_le : k ≤ m + 1 := by omega
        let castR : Fin (m - k + 1) → Fin (m + 1 - k) := Fin.cast (by omega)
        let r₁ : BinaryTreeShape (Fin (m + 1 - k)) := map castR r₀'
        have hr₁ : IsAlphabeticFin (m + 1 - k) r₁ := by
          rw [isAlphabeticFin_iff, leafLabels_map, hr₀'_alpha, List.map_ofFn]
          exact List.ext_getElem (by simp; omega) fun _ _ _ ↦ by
            simp only [List.getElem_ofFn, Function.comp_apply, id_eq, castR, Fin.cast_mk]
        have hinj : Function.Injective castR := (Fin.castOrderIso (by omega)).injective
        have hd_u := pathDepth_branch_map_right_eq hk.le l₀ hr₀
          (i := ⟨m - 1, by omega⟩) (b := ⟨m - k - 1, by omega⟩) (by dsimp; omega)
        refine ⟨.branch (map (Fin.castLE hk_le) l₀)
          (map (fun j : Fin (m + 1 - k) ↦ ⟨k + j.1, by omega⟩) r₁),
          isAlphabeticFin_branch_map hk_le hl₀ hr₁, fun j ↦ ?_, ?_, ?_⟩
        · by_cases hjk : j.1 < k
          · exact (pathDepth_branch_map_left hk_le r₁ hl₀ ⟨j.1, hjk⟩).trans
              (pathDepth_branch_map_left hk.le r₀ hl₀ ⟨j.1, hjk⟩).symm
          · rw [pathDepth_branch_map_right_eq hk_le l₀ hr₁
                (b := castR ⟨j.1 - k, by omega⟩) (by dsimp [castR]; omega),
              pathDepth_branch_map_right_eq hk.le l₀ hr₀
                (b := ⟨j.1 - k, by omega⟩) (by dsimp; omega),
              pathDepth_map hinj r₀' ⟨j.1 - k, by omega⟩, hr₀'_keep ⟨j.1 - k, by omega⟩]
        · rw [pathDepth_branch_map_right_eq hk_le l₀ hr₁
              (b := castR ⟨m - k - 1, by omega⟩) (by dsimp [castR]; omega),
            pathDepth_map hinj r₀' ⟨m - k - 1, by omega⟩, hr₀'_last1, hd_u]
        · rw [pathDepth_branch_map_right_eq hk_le l₀ hr₁
              (b := castR ⟨m - k, by omega⟩) (by dsimp [castR]; omega),
            pathDepth_map hinj r₀' ⟨m - k, by omega⟩, hr₀'_last2, hd_u]

/-- **Optimality of rightmost-cherry contraction for merged rightmost weights**: for `3 ≤ n` and
`StrictAnti w`, every optimal alphabetic tree `t` for `w` contracts along `{n - 2, n - 1}` to an
optimal alphabetic tree `t'` on `Fin (n - 1)` for `mergeLastWeights hn w` satisfying
`weightedPathLength w t = weightedPathLength (mergeLastWeights hn w) t' + (w (n - 2) + w (n - 1))`
on `Fin n`. -/
theorem IsOptimalAlphabeticTree.exists_contract_isOptimalAlphabeticTree_mergeLastWeights
    {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ} (hw : StrictAnti w)
    {t : BinaryTreeShape (Fin n)} (ht : IsOptimalAlphabeticTree w t) :
    ∃ t' : BinaryTreeShape (Fin (n - 1)),
      IsOptimalAlphabeticTree (mergeLastWeights hn w) t' ∧
        (∀ j : Fin (n - 2), pathDepth t' ⟨j.1, by omega⟩ = pathDepth t ⟨j.1, by omega⟩) ∧
        pathDepth t' ⟨n - 2, by omega⟩ + 1 = pathDepth t ⟨n - 2, by omega⟩ ∧
        weightedPathLength w t = weightedPathLength (mergeLastWeights hn w) t' +
            (w ⟨n - 2, by omega⟩ + w ⟨n - 1, by omega⟩) := by
  obtain ⟨t', ht'_alpha, hkeep, hlast⟩ :=
    ht.exists_contract_rightmost_cherry_of_strictAnti hn hw
  refine ⟨t', ⟨ht'_alpha, fun s' hs' ↦ ?_⟩, hkeep, hlast, weightedPathLength_mergeLastWeights_add
    hn w hkeep hlast (ht.pathDepth_pred_eq_of_strictAnti hn hw)⟩
  obtain ⟨v, hv_alpha, hv_keep, hv_last1, hv_last2⟩ :=
    exists_expand_rightmost_leaf (m := n - 1) (by omega) hs'
  let castN : Fin (n - 1 + 1) → Fin n := Fin.cast (by omega)
  have hcastN : Function.Injective castN := (Fin.castOrderIso (by omega)).injective
  have hs_alpha : IsAlphabeticFin n (map castN v) := by
    rw [isAlphabeticFin_iff, leafLabels_map, hv_alpha, List.map_ofFn]
    exact List.ext_getElem (by simp; omega) fun _ _ _ ↦ by
      simp only [List.getElem_ofFn, Function.comp_apply, id_eq, castN, Fin.cast_mk]
  have hd_keep : ∀ j : Fin (n - 2),
      pathDepth s' ⟨j.1, by omega⟩ = pathDepth (map castN v) ⟨j.1, by omega⟩ := fun j ↦ by
    rw [show (⟨j.1, by omega⟩ : Fin n) = castN ⟨j.1, by omega⟩ from rfl, pathDepth_map hcastN]
    exact (hv_keep ⟨j.1, by omega⟩).symm
  have hd1 : pathDepth s' ⟨n - 2, by omega⟩ + 1 = pathDepth (map castN v) ⟨n - 2, by omega⟩ := by
    rw [show (⟨n - 2, by omega⟩ : Fin n) = castN ⟨n - 1 - 1, by omega⟩ by ext; dsimp [castN]; omega,
      pathDepth_map hcastN, hv_last1,
      show (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ by ext; dsimp; omega]
  have hd2 : pathDepth (map castN v) ⟨n - 2, by omega⟩ =
      pathDepth (map castN v) ⟨n - 1, by omega⟩ := by
    rw [show (⟨n - 2, by omega⟩ : Fin n) = castN ⟨n - 1 - 1, by omega⟩ by ext; dsimp [castN]; omega,
      show (⟨n - 1, by omega⟩ : Fin n) = castN ⟨n - 1, by omega⟩ from rfl,
      pathDepth_map hcastN, pathDepth_map hcastN, hv_last1, hv_last2]
  linarith [weightedPathLength_mergeLastWeights_add hn w hd_keep hd1 hd2,
    ht.2 (map castN v) hs_alpha, weightedPathLength_mergeLastWeights_add hn w hkeep hlast
      (ht.pathDepth_pred_eq_of_strictAnti hn hw)]

private lemma weightedPathLength_fin_three_right (w : Fin 3 → ℝ) :
    weightedPathLength w (.branch (.leaf 0) (.branch (.leaf 1) (.leaf 2))) =
      w 0 + 2 * w 1 + 2 * w 2 := by
  let t : BinaryTreeShape (Fin 3) := .branch (.leaf 0) (.branch (.leaf 1) (.leaf 2))
  rw [weightedPathLength_def, Fin.sum_univ_three, show pathDepth t 0 = 1 by decide,
    show pathDepth t 1 = 2 by decide, show pathDepth t 2 = 2 by decide]; push_cast; ring

private lemma weightedPathLength_fin_three_left (w : Fin 3 → ℝ) :
    weightedPathLength w (.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)) =
      2 * w 0 + 2 * w 1 + w 2 := by
  let t : BinaryTreeShape (Fin 3) := .branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)
  rw [weightedPathLength_def, Fin.sum_univ_three, show pathDepth t 0 = 2 by decide,
    show pathDepth t 1 = 2 by decide, show pathDepth t 2 = 1 by decide]; push_cast; ring

/-- Joint non-vacuity witness on `Fin 3`: strictly antitone positive weights `![4, 2, 1]` admit
`.branch (.leaf 0) (.branch (.leaf 1) (.leaf 2))` as optimal alphabetic tree. -/
theorem exists_strictAnti_isOptimalAlphabeticTree_fin_three :
    ∃ (w : Fin 3 → ℝ) (t : BinaryTreeShape (Fin 3)),
      (∀ i, 0 < w i) ∧ StrictAnti w ∧ IsOptimalAlphabeticTree w t := by
  let w : Fin 3 → ℝ := ![4, 2, 1]
  refine ⟨w, .branch (.leaf 0) (.branch (.leaf 1) (.leaf 2)),
    fun i ↦ by fin_cases i <;> norm_num [w],
    fun i j hij ↦ by revert hij; fin_cases i <;> fin_cases j <;> norm_num [w], by decide,
    fun t' ht' ↦ ?_⟩
  rcases isAlphabeticFin_three_iff.mp ht' with rfl | rfl
  · exact le_rfl
  · rw [weightedPathLength_fin_three_right, weightedPathLength_fin_three_left]; norm_num [w]

/-- **Sharpness of `StrictAnti w`**: on `Fin 3`, positive weights `w = ![1, 1, 10]` (failing
`StrictAnti w`) make `t = .branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)` optimal, with
`l.leafLabels.length = 2 > 3 - 2` and `¬ Monotone (pathDepth t)`. -/
theorem exists_optimalAlphabeticTree_not_split_le_sub_two_of_not_strictAnti :
    ∃ (w : Fin 3 → ℝ) (l r : BinaryTreeShape (Fin 3)),
      (∀ i, 0 < w i) ∧ ¬ StrictAnti w ∧ IsOptimalAlphabeticTree w (.branch l r) ∧
        ¬ Monotone (pathDepth (branch l r)) ∧ ¬ l.leafLabels.length ≤ 3 - 2 := by
  let w : Fin 3 → ℝ := ![1, 1, 10]; let l : BinaryTreeShape (Fin 3) := .branch (.leaf 0) (.leaf 1)
  refine ⟨w, l, .leaf 2, fun i ↦ by fin_cases i <;> norm_num [w], ?_, ⟨by decide, fun t' ht' ↦ ?_⟩,
    fun hmono ↦ absurd (hmono (show (1 : Fin 3) ≤ 2 by decide)) (by decide), by simp [l]⟩
  · intro hsa; have h02 := hsa (show (0 : Fin 3) < 2 by decide); norm_num [w] at h02
  · rcases isAlphabeticFin_three_iff.mp ht' with rfl | rfl
    · rw [weightedPathLength_fin_three_left, weightedPathLength_fin_three_right]; norm_num [w]
    · exact le_rfl

/-- **Weakly antitone tie witness on `Fin 3`**: for `w = ![1, 1, 1]`, `w` is positive and `Antitone`
yet `.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)` is optimal with left subtree leaf count
`2 > 3 - 2`. -/
theorem exists_antitone_isOptimalAlphabeticTree_not_split_le_sub_two :
    ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ Antitone w ∧
      IsOptimalAlphabeticTree w (.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)) ∧
      ¬ (.branch (.leaf 0) (.leaf 1) : BinaryTreeShape (Fin 3)).leafLabels.length ≤ 3 - 2 := by
  let w : Fin 3 → ℝ := ![1, 1, 1]
  refine ⟨w, fun i ↦ by fin_cases i <;> norm_num [w],
    fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [w], ⟨by decide, fun t' ht' ↦ ?_⟩,
    by decide⟩
  rcases isAlphabeticFin_three_iff.mp ht' with rfl | rfl
  · rw [weightedPathLength_fin_three_left, weightedPathLength_fin_three_right]; norm_num [w]
  · exact le_rfl
end MonotoneCherry
end PaperLib.BinaryTreeShape
end
