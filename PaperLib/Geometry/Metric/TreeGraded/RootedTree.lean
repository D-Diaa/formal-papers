module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Function.Iterate

/-!
# Rooted Tree Indices and Lowest Common Ancestors

This module defines `Metric.RootedTreeIndex`, an explicit parent-and-depth rooted tree index on a
type `I : Type u`, together with its iterated ancestor (`anc`), ancestor relation (`IsAnc`),
depth-indexed ancestor (`ancAt`), lowest-common-ancestor depth (`lcaDepth`), and lowest common
ancestor (`lca`) API.

## Main declarations

- `Metric.RootedTreeIndex`: rooted tree index structure (`root`, `parent`, `depth` and axioms).
- `Metric.RootedTreeIndex.anc`, `Metric.RootedTreeIndex.IsAnc`, `Metric.RootedTreeIndex.ancAt`:
  ancestor maps and ancestor partial-order API.
- `Metric.RootedTreeIndex.lcaDepth`, `Metric.RootedTreeIndex.lca`,
  `Metric.RootedTreeIndex.min_lcaDepth_le`, `Metric.RootedTreeIndex.lcaDepth_eq_left_iff`,
  `Metric.RootedTreeIndex.lcaDepth_parent_eq_of_not_isAnc`: lowest-common-ancestor API and
  ultrametric inequality.
-/

@[expose] public section

namespace Metric

universe u

/-- A rooted tree structure on an index type `I : Type u`, specified by a root, parent map, and
combinatorial depth function. -/
structure RootedTreeIndex (I : Type u) where
  /-- The designated root vertex. -/
  root : I
  /-- The parent map, fixing the root and decreasing depth by `1` at every non-root vertex. -/
  parent : I → I
  /-- The combinatorial depth (distance from `root`) of each vertex. -/
  depth : I → ℕ
  /-- The root is its own parent. -/
  parent_root : parent root = root
  /-- The root has depth `0`. -/
  depth_root : depth root = 0
  /-- Every non-root vertex has depth one greater than its parent. -/
  depth_parent : ∀ i, i ≠ root → depth (parent i) + 1 = depth i
  /-- The root is the unique vertex of depth `0`. -/
  eq_root_of_depth_zero : ∀ i, depth i = 0 → i = root

namespace RootedTreeIndex

variable {I : Type u} (T : RootedTreeIndex I)

/-- The `k`-th ancestor of `i` obtained by iterating `T.parent`. -/
def anc (k : ℕ) (i : I) : I := T.parent^[k] i

theorem anc_def (k : ℕ) (i : I) : T.anc k i = T.parent^[k] i := rfl

@[simp, grind =] theorem anc_zero (i : I) : T.anc 0 i = i := rfl

theorem anc_succ (k : ℕ) (i : I) : T.anc (k + 1) i = T.parent (T.anc k i) :=
  Function.iterate_succ_apply' T.parent k i

theorem anc_succ_right (k : ℕ) (i : I) : T.anc (k + 1) i = T.anc k (T.parent i) :=
  Function.iterate_succ_apply T.parent k i

theorem anc_add (m n : ℕ) (i : I) : T.anc (m + n) i = T.anc m (T.anc n i) :=
  Function.iterate_add_apply T.parent m n i

@[simp, grind =] theorem anc_root (k : ℕ) : T.anc k T.root = T.root := by
  induction k with | zero => rfl | succ k ih => rw [anc_succ, ih, T.parent_root]

theorem depth_pos_of_ne_root {i : I} (hi : i ≠ T.root) : 0 < T.depth i :=
  Nat.pos_of_ne_zero fun h ↦ hi (T.eq_root_of_depth_zero i h)

theorem ne_root_of_depth_pos {i : I} (hi : 0 < T.depth i) : i ≠ T.root := fun h ↦ by
  rw [h, T.depth_root] at hi; omega

theorem depth_anc (k : ℕ) (i : I) : T.depth (T.anc k i) = T.depth i - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [anc_succ]
    by_cases h : T.anc k i = T.root
    · rw [h, T.parent_root, T.depth_root]; rw [h, T.depth_root] at ih; omega
    · have := T.depth_parent (T.anc k i) h; omega

@[simp, grind =] theorem anc_depth (i : I) : T.anc (T.depth i) i = T.root :=
  T.eq_root_of_depth_zero _ (by rw [T.depth_anc, Nat.sub_self])

theorem anc_of_depth_le {k : ℕ} {i : I} (hk : T.depth i ≤ k) : T.anc k i = T.root :=
  T.eq_root_of_depth_zero _ (by rw [T.depth_anc]; omega)

/-- Ancestor relation: `a` is an ancestor of `i` in `T` if `a = T.anc k i` for some `k : ℕ`. -/
def IsAnc (a i : I) : Prop := ∃ k : ℕ, T.anc k i = a

theorem isAnc_def (a i : I) : T.IsAnc a i = (∃ k : ℕ, T.anc k i = a) := rfl

@[simp, grind =] theorem isAnc_iff {a i : I} : T.IsAnc a i ↔ ∃ k : ℕ, T.anc k i = a := Iff.rfl

theorem isAnc_refl (i : I) : T.IsAnc i i := ⟨0, rfl⟩

theorem isAnc_root (i : I) : T.IsAnc T.root i := ⟨T.depth i, T.anc_depth i⟩

theorem isAnc_trans {a b c : I} (hab : T.IsAnc a b) (hbc : T.IsAnc b c) : T.IsAnc a c := by
  rcases hab with ⟨m, rfl⟩; rcases hbc with ⟨n, rfl⟩; exact ⟨m + n, T.anc_add m n c⟩

theorem IsAnc.depth_le {a i : I} (h : T.IsAnc a i) : T.depth a ≤ T.depth i := by
  rcases h with ⟨k, rfl⟩; rw [T.depth_anc]; omega

theorem IsAnc.anc_sub {a i : I} (h : T.IsAnc a i) : T.anc (T.depth i - T.depth a) i = a := by
  rcases h with ⟨k, rfl⟩
  by_cases hk : k ≤ T.depth i
  · rw [T.depth_anc, Nat.sub_sub_self hk]
  · have hr : T.anc k i = T.root := T.anc_of_depth_le (by omega)
    rw [hr, T.depth_root, Nat.sub_zero, T.anc_depth]

theorem isAnc_antisymm {a b : I} (hab : T.IsAnc a b) (hba : T.IsAnc b a) : a = b := by
  have hd : T.depth a = T.depth b := le_antisymm hab.depth_le hba.depth_le
  have h := hab.anc_sub; rw [hd, Nat.sub_self, anc_zero] at h; exact h.symm

theorem isAnc_parent_of_ne {a i : I} (ha : T.IsAnc a i) (hne : a ≠ i) :
    T.IsAnc a (T.parent i) := by
  have hlt : T.depth a < T.depth i := lt_of_le_of_ne ha.depth_le fun heq ↦ by
    have h := ha.anc_sub; rw [heq, Nat.sub_self, anc_zero] at h; exact hne h.symm
  have hdp := T.depth_parent i (T.ne_root_of_depth_pos (by omega))
  refine ⟨T.depth (T.parent i) - T.depth a, ?_⟩
  rw [← T.anc_succ_right,
    show T.depth (T.parent i) - T.depth a + 1 = T.depth i - T.depth a by omega]
  exact ha.anc_sub

/-- The ancestor of `i` at depth `d` (for `d ≤ T.depth i`, and `i` itself for `d ≥ T.depth i`). -/
def ancAt (i : I) (d : ℕ) : I := T.anc (T.depth i - d) i

theorem ancAt_def (i : I) (d : ℕ) : T.ancAt i d = T.anc (T.depth i - d) i := rfl

@[simp, grind =] theorem ancAt_zero (i : I) : T.ancAt i 0 = T.root := by
  rw [ancAt_def, Nat.sub_zero, T.anc_depth]

@[simp, grind =] theorem ancAt_depth (i : I) : T.ancAt i (T.depth i) = i := by
  rw [ancAt_def, Nat.sub_self, anc_zero]

theorem depth_ancAt {i : I} {d : ℕ} (hd : d ≤ T.depth i) : T.depth (T.ancAt i d) = d := by
  rw [ancAt_def, T.depth_anc]; omega

theorem anc_ancAt {i : I} {d₁ d₂ : ℕ} (h12 : d₁ ≤ d₂) (h2 : d₂ ≤ T.depth i) :
    T.anc (d₂ - d₁) (T.ancAt i d₂) = T.ancAt i d₁ := by
  rw [ancAt_def, ancAt_def, ← T.anc_add,
    show (d₂ - d₁) + (T.depth i - d₂) = T.depth i - d₁ by omega]

theorem isAnc_iff_ancAt {a i : I} :
    T.IsAnc a i ↔ T.depth a ≤ T.depth i ∧ T.ancAt i (T.depth a) = a :=
  ⟨fun h ↦ ⟨h.depth_le, h.anc_sub⟩, fun ⟨_, h⟩ ↦ ⟨T.depth i - T.depth a, h⟩⟩

/-- Depth of the lowest common ancestor of `i` and `j` in `T`. -/
noncomputable def lcaDepth (i j : I) : ℕ :=
  @Nat.findGreatest (fun d ↦ T.ancAt i d = T.ancAt j d) (Classical.decPred _)
    (min (T.depth i) (T.depth j))

theorem lcaDepth_def (i j : I) :
    T.lcaDepth i j = @Nat.findGreatest (fun d ↦ T.ancAt i d = T.ancAt j d) (Classical.decPred _)
      (min (T.depth i) (T.depth j)) := rfl

/-- The lowest common ancestor of `i` and `j` in `T`. -/
noncomputable def lca (i j : I) : I := T.ancAt i (T.lcaDepth i j)

theorem lca_def (i j : I) : T.lca i j = T.ancAt i (T.lcaDepth i j) := rfl

theorem lcaDepth_le_left (i j : I) : T.lcaDepth i j ≤ T.depth i :=
  (@Nat.findGreatest_le _ (Classical.decPred _) _).trans (min_le_left _ _)

theorem lcaDepth_le_right (i j : I) : T.lcaDepth i j ≤ T.depth j :=
  (@Nat.findGreatest_le _ (Classical.decPred _) _).trans (min_le_right _ _)

theorem ancAt_lcaDepth (i j : I) : T.ancAt i (T.lcaDepth i j) = T.ancAt j (T.lcaDepth i j) :=
  @Nat.findGreatest_spec 0 (fun d ↦ T.ancAt i d = T.ancAt j d) (Classical.decPred _)
    (min (T.depth i) (T.depth j)) (Nat.zero_le _) (by simp)

theorem le_lcaDepth_iff {i j : I} {d : ℕ} :
    d ≤ T.lcaDepth i j ↔ d ≤ T.depth i ∧ d ≤ T.depth j ∧ T.ancAt i d = T.ancAt j d := by
  refine ⟨fun hd ↦ ⟨hd.trans (T.lcaDepth_le_left i j), hd.trans (T.lcaDepth_le_right i j), ?_⟩,
    fun ⟨hi, hj, heq⟩ ↦ @Nat.le_findGreatest d (fun d ↦ T.ancAt i d = T.ancAt j d)
      (Classical.decPred _) (min (T.depth i) (T.depth j)) (le_min hi hj) heq⟩
  rw [← T.anc_ancAt hd (T.lcaDepth_le_left i j), ← T.anc_ancAt hd (T.lcaDepth_le_right i j),
    T.ancAt_lcaDepth]

theorem lcaDepth_comm (i j : I) : T.lcaDepth i j = T.lcaDepth j i :=
  le_antisymm
    (T.le_lcaDepth_iff.mpr ⟨T.lcaDepth_le_right i j, T.lcaDepth_le_left i j,
      (T.ancAt_lcaDepth i j).symm⟩)
    (T.le_lcaDepth_iff.mpr ⟨T.lcaDepth_le_right j i, T.lcaDepth_le_left j i,
      (T.ancAt_lcaDepth j i).symm⟩)

@[simp, grind =] theorem lcaDepth_self (i : I) : T.lcaDepth i i = T.depth i :=
  le_antisymm (T.lcaDepth_le_left i i) (T.le_lcaDepth_iff.mpr ⟨le_rfl, le_rfl, rfl⟩)

theorem depth_lca (i j : I) : T.depth (T.lca i j) = T.lcaDepth i j :=
  T.depth_ancAt (T.lcaDepth_le_left i j)

theorem lca_comm (i j : I) : T.lca i j = T.lca j i := by
  rw [lca_def, lca_def, T.lcaDepth_comm i j, T.ancAt_lcaDepth]

@[simp, grind =] theorem lca_self (i : I) : T.lca i i = i := by
  rw [lca_def, T.lcaDepth_self, T.ancAt_depth]

theorem min_lcaDepth_le (i j k : I) :
    min (T.lcaDepth i j) (T.lcaDepth j k) ≤ T.lcaDepth i k := by
  obtain ⟨hi, _, hij⟩ := T.le_lcaDepth_iff.mp (min_le_left (T.lcaDepth i j) (T.lcaDepth j k))
  obtain ⟨_, hk, hjk⟩ := T.le_lcaDepth_iff.mp (min_le_right (T.lcaDepth i j) (T.lcaDepth j k))
  exact T.le_lcaDepth_iff.mpr ⟨hi, hk, hij.trans hjk⟩

theorem lcaDepth_eq_left_iff {i j : I} : T.lcaDepth i j = T.depth i ↔ T.IsAnc i j := by
  refine ⟨fun h ↦ T.isAnc_iff_ancAt.mpr ⟨h ▸ T.lcaDepth_le_right i j, ?_⟩, fun h ↦ ?_⟩
  · have := T.ancAt_lcaDepth i j; rw [h, T.ancAt_depth] at this; exact this.symm
  · obtain ⟨hd, ha⟩ := T.isAnc_iff_ancAt.mp h
    exact le_antisymm (T.lcaDepth_le_left i j)
      (T.le_lcaDepth_iff.mpr ⟨le_rfl, hd, by rw [T.ancAt_depth, ha]⟩)

theorem lcaDepth_parent_eq_of_not_isAnc {i j : I} (hi : i ≠ T.root) (hnot : ¬ T.IsAnc i j) :
    T.lcaDepth (T.parent i) j = T.lcaDepth i j := by
  have hlt : T.lcaDepth i j < T.depth i :=
    lt_of_le_of_ne (T.lcaDepth_le_left i j) fun h ↦ hnot (T.lcaDepth_eq_left_iff.mp h)
  have hdp := T.depth_parent i hi
  have hanc : ∀ d ≤ T.depth (T.parent i), T.ancAt (T.parent i) d = T.ancAt i d := fun d hd ↦ by
    rw [ancAt_def, ancAt_def, ← T.anc_succ_right,
      show T.depth (T.parent i) - d + 1 = T.depth i - d by omega]
  refine le_antisymm ?_ ?_
  · have hle := T.lcaDepth_le_left (T.parent i) j
    refine T.le_lcaDepth_iff.mpr ⟨by omega, T.lcaDepth_le_right (T.parent i) j, ?_⟩
    rw [← hanc _ hle]; exact T.ancAt_lcaDepth (T.parent i) j
  · refine T.le_lcaDepth_iff.mpr ⟨by omega, T.lcaDepth_le_right i j, ?_⟩
    rw [hanc _ (by omega)]; exact T.ancAt_lcaDepth i j

end RootedTreeIndex

end Metric
