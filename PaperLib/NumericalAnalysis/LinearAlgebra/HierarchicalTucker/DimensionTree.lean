module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Hierarchical Tucker Dimension Trees

Dimension trees for Hierarchical Tucker (HT) tensor decompositions on a finite mode set `ι`
(Grasedyck 2010, Definition 3.1; Hackbusch 2012, Definition 11.1), together with bottom-up
post-order traversals, balanced binary dimension trees on `Fin n`, and HT parameter storage
counts.

## Main declarations

- `HierarchicalTucker.DimensionTree`: laminar finite tree of nonempty mode subsets containing the
  full mode set `Finset.univ` and every singleton `{i}`.
- `HierarchicalTucker.DimensionTree.nonRootNodes`: non-root nodes `T.nodes.erase Finset.univ`.
- `HierarchicalTucker.DimensionTree.bottomUpList`: cardinality-nondecreasing traversal of
  `T.nonRootNodes` ensuring every proper descendant precedes its ancestors.
- `HierarchicalTucker.DimensionTree.balancedBinary`: canonical balanced binary dimension tree on
  `Fin n` (`0 < n`) with at most `2 * n` nodes.
- `HierarchicalTucker.htStorageCount`, `HierarchicalTucker.htStorageCount_le_uniform`: HT
  parameter count and cubic-rank scaling bound.
-/

namespace HierarchicalTucker

public section

section DimensionTree

/-- A *dimension tree* on a finite mode index set `ι` (Grasedyck 2010, Definition 3.1): a finite
laminar collection of nonempty subsets of `ι` containing the root `Finset.univ` and every leaf
singleton `{i}`. -/
@[ext]
structure DimensionTree (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The finite set of mode clusters (nodes) in the dimension tree. -/
  nodes : Finset (Finset ι)
  /-- The root node is the full set of all modes. -/
  root_mem : Finset.univ ∈ nodes
  /-- Every single mode forms a leaf node. -/
  leaf_mem : ∀ i : ι, {i} ∈ nodes
  /-- Every node is a nonempty subset of modes. -/
  nonempty_of_mem : ∀ t ∈ nodes, t.Nonempty
  /-- Any two nodes are either nested or disjoint (laminar tree condition). -/
  laminar : ∀ s ∈ nodes, ∀ t ∈ nodes, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set `𝒯°` of non-root nodes of a dimension tree `T`. -/
@[expose]
def DimensionTree.nonRootNodes (T : DimensionTree ι) : Finset (Finset ι) :=
  T.nodes.erase Finset.univ

/-- Definitional formula for `DimensionTree.nonRootNodes`. -/
theorem DimensionTree.nonRootNodes_def (T : DimensionTree ι) :
    T.nonRootNodes = T.nodes.erase Finset.univ := rfl

@[simp]
theorem DimensionTree.mem_nonRootNodes_iff {T : DimensionTree ι} {t : Finset ι} :
    t ∈ T.nonRootNodes ↔ t ∈ T.nodes ∧ t ≠ Finset.univ :=
  Finset.mem_erase.trans and_comm

/-- Every non-root node of a dimension tree is nonempty. -/
theorem DimensionTree.nonempty_of_mem_nonRootNodes {T : DimensionTree ι} {t : Finset ι}
    (ht : t ∈ T.nonRootNodes) : t.Nonempty :=
  T.nonempty_of_mem t (T.mem_nonRootNodes_iff.mp ht).1

/-- Any two non-root nodes of a dimension tree are either nested or disjoint. -/
theorem DimensionTree.laminar_nonRootNodes {T : DimensionTree ι} {s t : Finset ι}
    (hs : s ∈ T.nonRootNodes) (ht : t ∈ T.nonRootNodes) :
    s ⊆ t ∨ t ⊆ s ∨ Disjoint s t :=
  T.laminar s (T.mem_nonRootNodes_iff.mp hs).1 t (T.mem_nonRootNodes_iff.mp ht).1

/-- Every non-root node has cardinality strictly smaller than `Fintype.card ι`. -/
theorem DimensionTree.card_lt_card_of_mem_nonRootNodes {T : DimensionTree ι} {t : Finset ι}
    (ht : t ∈ T.nonRootNodes) : t.card < Fintype.card ι := by
  rw [DimensionTree.mem_nonRootNodes_iff] at ht
  refine lt_of_le_of_ne (Finset.card_le_univ t) ?_
  intro hcard
  exact ht.2 (Finset.eq_univ_of_card t hcard)

/-- A bottom-up (cardinality-nondecreasing) traversal of the non-root nodes `T.nonRootNodes`. -/
@[expose]
noncomputable def DimensionTree.bottomUpList (T : DimensionTree ι) : List (Finset ι) :=
  T.nonRootNodes.toList.mergeSort (fun s t ↦ decide (s.card ≤ t.card))

/-- Definitional formula for `DimensionTree.bottomUpList`. -/
theorem DimensionTree.bottomUpList_def (T : DimensionTree ι) :
    T.bottomUpList = T.nonRootNodes.toList.mergeSort (fun s t ↦ decide (s.card ≤ t.card)) := rfl

/-- `T.bottomUpList` contains no duplicate nodes. -/
theorem DimensionTree.nodup_bottomUpList (T : DimensionTree ι) :
    T.bottomUpList.Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

@[simp]
theorem DimensionTree.mem_bottomUpList_iff {T : DimensionTree ι} {t : Finset ι} :
    t ∈ T.bottomUpList ↔ t ∈ T.nonRootNodes := by
  rw [DimensionTree.bottomUpList_def, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]

/-- `T.bottomUpList` is pairwise sorted in nondecreasing order of node cardinality. -/
theorem DimensionTree.pairwise_card_bottomUpList (T : DimensionTree ι) :
    T.bottomUpList.Pairwise (fun s t ↦ s.card ≤ t.card) := by
  have hp := List.pairwise_mergeSort (le := fun s t : Finset ι ↦ decide (s.card ≤ t.card))
    (fun a b c hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b ↦ by
      by_cases h : a.card ≤ b.card
      · simp [h]
      · simp [Nat.le_of_not_ge h])
    T.nonRootNodes.toList
  exact hp.imp (fun h ↦ of_decide_eq_true h)

/-- Any proper subset `s ⊂ t` of non-root nodes appears strictly earlier in `T.bottomUpList`. -/
theorem DimensionTree.idxOf_lt_of_ssubset {T : DimensionTree ι} {s t : Finset ι}
    (hs : s ∈ T.nonRootNodes) (ht : t ∈ T.nonRootNodes) (hst : s ⊂ t) :
    T.bottomUpList.idxOf s < T.bottomUpList.idxOf t := by
  have hsL : s ∈ T.bottomUpList := T.mem_bottomUpList_iff.mpr hs
  have htL : t ∈ T.bottomUpList := T.mem_bottomUpList_iff.mpr ht
  have hne : s ≠ t := ne_of_lt hst
  have hcard : s.card < t.card := Finset.card_lt_card hst
  by_contra hnot
  have hge : T.bottomUpList.idxOf t ≤ T.bottomUpList.idxOf s := Nat.le_of_not_gt hnot
  have hgt : T.bottomUpList.idxOf t < T.bottomUpList.idxOf s :=
    lt_of_le_of_ne hge (fun heq ↦ hne ((List.idxOf_inj hsL).mp heq.symm))
  have hp := List.pairwise_iff_getElem.mp T.pairwise_card_bottomUpList
    (T.bottomUpList.idxOf t) (T.bottomUpList.idxOf s)
    (List.idxOf_lt_length_iff.mpr htL) (List.idxOf_lt_length_iff.mpr hsL) hgt
  rw [List.getElem_idxOf, List.getElem_idxOf] at hp
  omega

end DimensionTree

section BalancedBinary

/-- The contiguous interval subset `{i : Fin n | a ≤ i.1 ∧ i.1 < b}` of mode indices. -/
@[expose]
def DimensionTree.intervalSet (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b)

@[simp]
theorem DimensionTree.mem_intervalSet_iff {n a b : ℕ} {i : Fin n} :
    i ∈ DimensionTree.intervalSet n a b ↔ a ≤ i.1 ∧ i.1 < b := by
  simp [DimensionTree.intervalSet]

private theorem intervalSet_nonempty {n a b : ℕ} (hab : a < b) (hbn : b ≤ n) :
    (DimensionTree.intervalSet n a b).Nonempty :=
  ⟨⟨a, lt_of_lt_of_le hab hbn⟩, DimensionTree.mem_intervalSet_iff.mpr ⟨le_rfl, hab⟩⟩

private theorem intervalSet_zero_full (n : ℕ) :
    DimensionTree.intervalSet n 0 n = Finset.univ := by
  ext i
  simp [i.2]

private theorem intervalSet_singleton {n : ℕ} (i : Fin n) :
    DimensionTree.intervalSet n i.1 (i.1 + 1) = {i} := by
  ext j
  simp only [DimensionTree.mem_intervalSet_iff, Finset.mem_singleton, Fin.ext_iff]
  omega

private def binaryNodesFuel (n : ℕ) : ℕ → ℕ → ℕ → Finset (Finset (Fin n))
  | 0, _, _ => ∅
  | fuel + 1, a, b =>
    if b ≤ a + 1 then
      if a < b then {DimensionTree.intervalSet n a b} else ∅
    else
      let m := (a + b) / 2
      insert (DimensionTree.intervalSet n a b)
        (binaryNodesFuel n fuel a m ∪ binaryNodesFuel n fuel m b)

/-- Recursive midpoint-splitting construction of nodes on `[a, b)` in `Fin n`. -/
def DimensionTree.binaryIntervalNodes (n a b : ℕ) : Finset (Finset (Fin n)) :=
  binaryNodesFuel n (b - a) a b

private theorem mem_binaryNodesFuel_imp (n : ℕ) :
    ∀ (fuel a b : ℕ) {t : Finset (Fin n)}, t ∈ binaryNodesFuel n fuel a b →
      ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ t = DimensionTree.intervalSet n a' b'
  | 0, _, _, _, ht => by simp [binaryNodesFuel] at ht
  | fuel + 1, a, b, t, ht => by
    simp only [binaryNodesFuel] at ht
    split_ifs at ht with h hab
    · rw [Finset.mem_singleton] at ht
      exact ⟨a, b, le_rfl, hab, le_rfl, ht⟩
    · simp at ht
    · rw [Finset.mem_insert, Finset.mem_union] at ht
      have hm1 : a < (a + b) / 2 := by omega
      have hm2 : (a + b) / 2 < b := by omega
      rcases ht with rfl | htL | htR
      · exact ⟨a, b, le_rfl, by omega, le_rfl, rfl⟩
      · obtain ⟨a', b', ha', hab', hb', rfl⟩ := mem_binaryNodesFuel_imp n fuel a ((a + b) / 2) htL
        exact ⟨a', b', ha', hab', le_trans hb' (le_of_lt hm2), rfl⟩
      · obtain ⟨a', b', ha', hab', hb', rfl⟩ := mem_binaryNodesFuel_imp n fuel ((a + b) / 2) b htR
        exact ⟨a', b', le_trans (le_of_lt hm1) ha', hab', hb', rfl⟩

private theorem intervalSet_mem_binaryNodesFuel_of_lt (n : ℕ) :
    ∀ (fuel a b : ℕ), b - a ≤ fuel → a < b →
      DimensionTree.intervalSet n a b ∈ binaryNodesFuel n fuel a b
  | 0, a, b, hfuel, hab => by omega
  | fuel + 1, a, b, _, hab => by
    simp only [binaryNodesFuel]
    split_ifs with h
    · exact Finset.mem_singleton_self _
    · exact Finset.mem_insert_self _ _

private theorem singleton_intervalSet_mem_binaryNodesFuel (n : ℕ) :
    ∀ (fuel a b k : ℕ), b - a ≤ fuel → a ≤ k → k < b →
      DimensionTree.intervalSet n k (k + 1) ∈ binaryNodesFuel n fuel a b
  | 0, a, b, k, hfuel, hak, hkb => by omega
  | fuel + 1, a, b, k, hfuel, hak, hkb => by
    simp only [binaryNodesFuel]
    split_ifs with h hab
    · have hkeq : k = a := by omega
      have hbeq : b = a + 1 := by omega
      subst hkeq hbeq
      exact Finset.mem_singleton_self _
    · omega
    · rw [Finset.mem_insert, Finset.mem_union]
      by_cases hkm : k < (a + b) / 2
      · exact Or.inr (Or.inl
          (singleton_intervalSet_mem_binaryNodesFuel n fuel a ((a + b) / 2) k (by omega) hak hkm))
      · exact Or.inr (Or.inr
          (singleton_intervalSet_mem_binaryNodesFuel n fuel ((a + b) / 2) b k
            (by omega) (Nat.le_of_not_gt hkm) hkb))

private theorem binaryNodesFuel_laminar (n : ℕ) :
    ∀ (fuel a b : ℕ) {s t : Finset (Fin n)},
      s ∈ binaryNodesFuel n fuel a b → t ∈ binaryNodesFuel n fuel a b →
      s ⊆ t ∨ t ⊆ s ∨ Disjoint s t
  | 0, _, _, _, _, hs, _ => by simp [binaryNodesFuel] at hs
  | fuel + 1, a, b, s, t, hs, ht => by
    simp only [binaryNodesFuel] at hs ht
    split_ifs at hs ht with h hab
    · rw [Finset.mem_singleton] at hs ht
      rw [hs, ht]
      exact Or.inl (Finset.Subset.refl _)
    · simp at hs
    · rw [Finset.mem_insert, Finset.mem_union] at hs ht
      rcases hs with rfl | hsL | hsR
      · rcases ht with rfl | htL | htR
        · exact Or.inl (Finset.Subset.refl _)
        · obtain ⟨a', b', ha', _, hb', rfl⟩ := mem_binaryNodesFuel_imp n fuel a ((a + b) / 2) htL
          refine Or.inr (Or.inl fun i hi ↦ ?_)
          rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
          omega
        · obtain ⟨a', b', ha', _, hb', rfl⟩ := mem_binaryNodesFuel_imp n fuel ((a + b) / 2) b htR
          refine Or.inr (Or.inl fun i hi ↦ ?_)
          rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
          omega
      · rcases ht with rfl | htL | htR
        · obtain ⟨a', b', ha', _, hb', rfl⟩ := mem_binaryNodesFuel_imp n fuel a ((a + b) / 2) hsL
          refine Or.inl fun i hi ↦ ?_
          rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
          omega
        · exact binaryNodesFuel_laminar n fuel a ((a + b) / 2) hsL htL
        · obtain ⟨a₁, b₁, _, _, hb₁, rfl⟩ := mem_binaryNodesFuel_imp n fuel a ((a + b) / 2) hsL
          obtain ⟨a₂, b₂, ha₂, _, _, rfl⟩ := mem_binaryNodesFuel_imp n fuel ((a + b) / 2) b htR
          refine Or.inr (Or.inr (Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_))
          rw [DimensionTree.mem_intervalSet_iff] at hi₁ hi₂
          omega
      · rcases ht with rfl | htL | htR
        · obtain ⟨a', b', ha', _, hb', rfl⟩ := mem_binaryNodesFuel_imp n fuel ((a + b) / 2) b hsR
          refine Or.inl fun i hi ↦ ?_
          rw [DimensionTree.mem_intervalSet_iff] at hi ⊢
          omega
        · obtain ⟨a₁, b₁, ha₁, _, _, rfl⟩ := mem_binaryNodesFuel_imp n fuel ((a + b) / 2) b hsR
          obtain ⟨a₂, b₂, _, _, hb₂, rfl⟩ := mem_binaryNodesFuel_imp n fuel a ((a + b) / 2) htL
          refine Or.inr (Or.inr (Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_))
          rw [DimensionTree.mem_intervalSet_iff] at hi₁ hi₂
          omega
        · exact binaryNodesFuel_laminar n fuel ((a + b) / 2) b hsR htR

private theorem card_binaryNodesFuel_le (n : ℕ) :
    ∀ (fuel a b : ℕ), b - a ≤ fuel →
      (binaryNodesFuel n fuel a b).card ≤ 2 * (b - a) - 1
  | 0, a, b, hfuel => by simp [binaryNodesFuel]
  | fuel + 1, a, b, hfuel => by
    simp only [binaryNodesFuel]
    split_ifs with h hab
    · rw [Finset.card_singleton]
      omega
    · simp
    · have h1 := card_binaryNodesFuel_le n fuel a ((a + b) / 2) (by omega)
      have h2 := card_binaryNodesFuel_le n fuel ((a + b) / 2) b (by omega)
      calc
        (insert (DimensionTree.intervalSet n a b)
            (binaryNodesFuel n fuel a ((a + b) / 2) ∪
              binaryNodesFuel n fuel ((a + b) / 2) b)).card
          ≤ (binaryNodesFuel n fuel a ((a + b) / 2) ∪
              binaryNodesFuel n fuel ((a + b) / 2) b).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (binaryNodesFuel n fuel a ((a + b) / 2)).card +
              (binaryNodesFuel n fuel ((a + b) / 2) b).card + 1 :=
            Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ ≤ (2 * ((a + b) / 2 - a) - 1) + (2 * (b - (a + b) / 2) - 1) + 1 := by omega
        _ ≤ 2 * (b - a) - 1 := by omega

/-- Canonical balanced binary dimension tree on `Fin n` (`0 < n`) constructed by recursive
midpoint partitioning of mode intervals `[0, n)`. -/
def DimensionTree.balancedBinary (n : ℕ) (hn : 0 < n) : DimensionTree (Fin n) where
  nodes := DimensionTree.binaryIntervalNodes n 0 n
  root_mem := by
    rw [← intervalSet_zero_full n]
    exact intervalSet_mem_binaryNodesFuel_of_lt n (n - 0) 0 n le_rfl hn
  leaf_mem i := by
    rw [← intervalSet_singleton i]
    exact singleton_intervalSet_mem_binaryNodesFuel n (n - 0) 0 n i.1 le_rfl (Nat.zero_le _) i.2
  nonempty_of_mem t ht := by
    obtain ⟨a', b', _, hab', hb', rfl⟩ := mem_binaryNodesFuel_imp n (n - 0) 0 n ht
    exact intervalSet_nonempty hab' hb'
  laminar _ hs _ ht := binaryNodesFuel_laminar n (n - 0) 0 n hs ht

/-- A balanced binary dimension tree on `Fin n` has at most `2 * n` nodes. -/
theorem DimensionTree.card_balancedBinary_nodes_le (n : ℕ) (hn : 0 < n) :
    (DimensionTree.balancedBinary n hn).nodes.card ≤ 2 * n := by
  have h := card_binaryNodesFuel_le n (n - 0) 0 n le_rfl
  change (binaryNodesFuel n (n - 0) 0 n).card ≤ 2 * n
  omega

/-- A balanced binary dimension tree on `Fin n` has strictly fewer than `2 * n` non-root nodes. -/
theorem DimensionTree.card_balancedBinary_nonRootNodes_lt (n : ℕ) (hn : 0 < n) :
    (DimensionTree.balancedBinary n hn).nonRootNodes.card < 2 * n := by
  have hmem := (DimensionTree.balancedBinary n hn).root_mem
  have hcard : (DimensionTree.balancedBinary n hn).nonRootNodes.card + 1 =
      (DimensionTree.balancedBinary n hn).nodes.card :=
    Finset.card_erase_add_one hmem
  have hle := DimensionTree.card_balancedBinary_nodes_le n hn
  omega

end BalancedBinary

section StorageCount

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical parameter count of a Hierarchical Tucker representation on dimension tree `T` with
mode dimensions `d : ι → ℕ` and node rank assignment `r : Finset ι → ℕ`: leaf frames contribute
`d i * r {i}` for each mode `i`, and every non-leaf node `t` contributes at most `r t ^ 3`
transfer/root parameters. -/
@[expose]
def htStorageCount (T : DimensionTree ι) (d : ι → ℕ) (r : Finset ι → ℕ) : ℕ :=
  Finset.sum Finset.univ (fun i : ι ↦ d i * r {i}) +
    Finset.sum (T.nodes.filter (fun t ↦ 1 < t.card)) (fun t ↦ r t ^ 3)

/-- Definitional formula for `htStorageCount`. -/
theorem htStorageCount_def (T : DimensionTree ι) (d : ι → ℕ) (r : Finset ι → ℕ) :
    htStorageCount T d r =
      Finset.sum Finset.univ (fun i : ι ↦ d i * r {i}) +
        Finset.sum (T.nodes.filter (fun t ↦ 1 < t.card)) (fun t ↦ r t ^ 3) := rfl

/-- Under uniform rank bound `r t ≤ R` and mode dimension bound `d i ≤ D`, `htStorageCount`
scales at most linearly in `Fintype.card ι` and cubically in `R` (`O(|ι| R^3)`). -/
theorem htStorageCount_le_uniform (T : DimensionTree ι) (d : ι → ℕ) (r : Finset ι → ℕ)
    {D R : ℕ} (hd : ∀ i, d i ≤ D) (hr : ∀ t ∈ T.nodes, r t ≤ R) :
    htStorageCount T d r ≤ Fintype.card ι * D * R + T.nodes.card * R ^ 3 := by
  rw [htStorageCount_def]
  have hleaf : Finset.sum Finset.univ (fun i : ι ↦ d i * r {i}) ≤ Fintype.card ι * D * R := by
    calc
      Finset.sum Finset.univ (fun i : ι ↦ d i * r {i})
        ≤ Finset.sum Finset.univ (fun _i : ι ↦ D * R) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Nat.mul_le_mul (hd i) (hr {i} (T.leaf_mem i))
      _ = Fintype.card ι * D * R := by
          simp [Finset.sum_const, mul_assoc]
  have htransfer :
      Finset.sum (T.nodes.filter (fun t ↦ 1 < t.card)) (fun t ↦ r t ^ 3) ≤
        T.nodes.card * R ^ 3 := by
    calc
      Finset.sum (T.nodes.filter (fun t ↦ 1 < t.card)) (fun t ↦ r t ^ 3)
        ≤ Finset.sum (T.nodes.filter (fun t ↦ 1 < t.card)) (fun _t ↦ R ^ 3) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          exact Nat.pow_le_pow_left (hr t (Finset.mem_filter.mp ht).1) 3
      _ = (T.nodes.filter (fun t ↦ 1 < t.card)).card * R ^ 3 := by
          simp [Finset.sum_const]
      _ ≤ T.nodes.card * R ^ 3 :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  exact Nat.add_le_add hleaf htransfer

end StorageCount

end

end HierarchicalTucker
