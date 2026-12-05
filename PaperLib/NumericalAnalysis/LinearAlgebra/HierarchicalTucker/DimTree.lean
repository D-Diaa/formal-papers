module

public import PaperLib.LinearAlgebra.TensorProduct.TensorTrain
public import Mathlib.Data.Nat.Log

/-!
# Hierarchical Tucker Dimension Trees, Basis Trees, and Layer Factorization

Foundational infrastructure for the Hierarchical Tucker (HT) tensor format inside
`namespace PaperLib.HierarchicalTucker`:

1. **Binary dimension trees (`DimTree`)**: leaf and node counts (`numLeaves`, `numNodes`), tree
   depths (`depth`, `minDepth`), balancedness (`IsBalanced`), leaf lists and mode-validity
   (`leaves`, `ValidModes`), depth-layer node counts (`layerNodeCount`), and the canonical
   logarithmic-depth balanced binary tree construction (`DimTree.balanced`).
2. **Tree-shaped multi-indices (`DimTree.Index`)**: recursive Cartesian product multi-indices
   indexed by `DimTree (Fin d)` with canonical equivalence `DimTree.indexEquiv` to flat
   multi-indices `(j : Fin d) → Fin (n j)`, tensor transport `DimTree.tensorEquiv`, rank-1
   `DimTree.treeOuterProd`, and Frobenius inner-product and norm preservation.
3. **HT rank trees and basis trees (`RankTree`, `HTBasisTree`)**: explicit tree-structured rank
   assignments `RankTree t` and leaf/transfer matrix hierarchies `HTBasisTree n rt`, recursive
   basis matrix `HTBasisTree.basisMat`, subtree/node orthonormality (`HTBasisTree.IsOrthonormal`),
   layerwise index types (`RankTree.LayerIndex`) and Kronecker layer transition matrices
   (`HTBasisTree.layerMat`), and the telescopic layer-product factorization
   `HTBasisTree.prod_layerMat_eq_basisMat` (together with the internal-node tail factorization
   `HTBasisTree.prod_layerMat_node_tail_eq_kronecker`).

## Main definitions

* `PaperLib.HierarchicalTucker.DimTree`, `DimTree.numLeaves`, `DimTree.numNodes`, `DimTree.depth`,
  `DimTree.minDepth`, `DimTree.IsBalanced`, `DimTree.leaves`, `DimTree.ValidModes`,
  `DimTree.layerNodeCount`, `DimTree.balanced`.
* `DimTree.Index`, `DimTree.indexEquiv`, `DimTree.tensorEquiv`, `DimTree.treeOuterProd`.
* `PaperLib.HierarchicalTucker.RankTree`, `RankTree.LayerIndex`,
  `RankTree.layerIndexEquivOfDepthLt`, `PaperLib.HierarchicalTucker.HTBasisTree`,
  `HTBasisTree.basisMat`, `HTBasisTree.IsOrthonormal`, `HTBasisTree.layerMat`,
  `HTBasisTree.layerProd`, `HTBasisTree.layerTailProd`.

## Main results

* `PaperLib.HierarchicalTucker.DimTree.numNodes_eq_two_mul_numLeaves_sub_one`,
  `DimTree.numLeaves_eq_of_validModes`, `DimTree.exists_node_of_two_le_numLeaves`,
  `DimTree.sum_layerNodeCount_eq_numNodes`, `DimTree.sum_layerNodeCount_Icc_one_eq`,
  `DimTree.validModes_balanced`, `DimTree.isBalanced_balanced`,
  `DimTree.depth_balanced_eq_clog`.
* `PaperLib.HierarchicalTucker.DimTree.frobeniusInner_tensorEquiv`,
  `DimTree.frobeniusNorm_tensorEquiv`, `DimTree.frobeniusNorm_submatrix_indexEquiv`.
* `PaperLib.HierarchicalTucker.RankTree.layerIndex_eq_index_of_depth_lt`,
  `PaperLib.HierarchicalTucker.HTBasisTree.isOrthonormalCols_basisMat`,
  `HTBasisTree.isOrthonormalCols_layerMat`, `HTBasisTree.prod_layerMat_eq_basisMat`,
  `HTBasisTree.prod_layerMat_node_tail_eq_kronecker`.

## References

* W. Hackbusch and S. Kühn, *A new scheme for the tensor representation*, J. Fourier Anal. Appl.
  15 (2009), 706–722.
* L. Grasedyck, *Hierarchical singular value decomposition of tensors*, SIAM J. Matrix Anal. Appl.
  31 (2010), 2029–2054.
-/

public section

namespace PaperLib.HierarchicalTucker

open scoped Kronecker Matrix

/-! ### 1. Binary dimension trees (`DimTree`) and balanced trees -/

/-- A binary dimension tree with leaf labels in `α`, modeling hierarchical bipartitions of tensor
modes in the Hierarchical Tucker format. -/
inductive DimTree (α : Type*)
  | leaf (a : α) : DimTree α
  | node (left right : DimTree α) : DimTree α
  deriving DecidableEq, Repr

namespace DimTree

section Combinatorics

variable {α : Type*}

/-- Number of leaves of a dimension tree `t`. -/
def numLeaves : DimTree α → ℕ
  | .leaf _ => 1
  | .node l r => l.numLeaves + r.numLeaves

@[simp, grind =] theorem numLeaves_leaf (a : α) : (DimTree.leaf a).numLeaves = 1 := by rfl

@[simp, grind =] theorem numLeaves_node (l r : DimTree α) :
    (DimTree.node l r).numLeaves = l.numLeaves + r.numLeaves := by rfl

/-- Total number of nodes (leaves plus internal nodes) of a dimension tree `t`. -/
def numNodes : DimTree α → ℕ
  | .leaf _ => 1
  | .node l r => 1 + l.numNodes + r.numNodes

@[simp, grind =] theorem numNodes_leaf (a : α) : (DimTree.leaf a).numNodes = 1 := by rfl

@[simp, grind =] theorem numNodes_node (l r : DimTree α) :
    (DimTree.node l r).numNodes = 1 + l.numNodes + r.numNodes := by rfl

/-- Maximum root-to-leaf path length (edge depth) of a dimension tree `t`. -/
def depth : DimTree α → ℕ
  | .leaf _ => 0
  | .node l r => max l.depth r.depth + 1

@[simp, grind =] theorem depth_leaf (a : α) : (DimTree.leaf a).depth = 0 := by rfl

@[simp, grind =] theorem depth_node (l r : DimTree α) :
    (DimTree.node l r).depth = max l.depth r.depth + 1 := by rfl

/-- Minimum root-to-leaf path length of a dimension tree `t`. -/
def minDepth : DimTree α → ℕ
  | .leaf _ => 0
  | .node l r => min l.minDepth r.minDepth + 1

@[simp, grind =] theorem minDepth_leaf (a : α) : (DimTree.minDepth (.leaf a)) = 0 := by rfl

@[simp, grind =] theorem minDepth_node (l r : DimTree α) :
    (DimTree.node l r).minDepth = min l.minDepth r.minDepth + 1 := by rfl

/-- A dimension tree `t` is *balanced* if `t.depth ≤ t.minDepth + 1`. -/
def IsBalanced (t : DimTree α) : Prop := t.depth ≤ t.minDepth + 1

/-- Characterization of `DimTree.IsBalanced`. -/
@[simp, grind =] theorem isBalanced_iff {t : DimTree α} :
    t.IsBalanced ↔ t.depth ≤ t.minDepth + 1 := Iff.rfl

/-- Pre-order list of leaf labels of a dimension tree `t`. -/
def leaves : DimTree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

@[simp, grind =] theorem leaves_leaf (a : α) : (DimTree.leaf a).leaves = [a] := by rfl

@[simp, grind =] theorem leaves_node (l r : DimTree α) :
    (DimTree.node l r).leaves = l.leaves ++ r.leaves := by rfl

/-- A dimension tree `t : DimTree (Fin d)` has *valid modes* if its leaves list every mode in
`Fin d` without duplicates. -/
def ValidModes {d : ℕ} (t : DimTree (Fin d)) : Prop :=
  t.leaves.Nodup ∧ ∀ i : Fin d, i ∈ t.leaves

/-- Characterization of `DimTree.ValidModes`. -/
@[grind =] theorem validModes_iff {d : ℕ} {t : DimTree (Fin d)} :
    t.ValidModes ↔ t.leaves.Nodup ∧ ∀ i : Fin d, i ∈ t.leaves := Iff.rfl

/-- Every dimension tree has at least one leaf. -/
theorem one_le_numLeaves (t : DimTree α) : 1 ≤ t.numLeaves := by
  induction t with
  | leaf _ => simp
  | node _ _ ihl _ => simp only [numLeaves_node]; omega

/-- Every dimension tree has strictly positive leaf count. -/
theorem numLeaves_pos (t : DimTree α) : 0 < t.numLeaves := t.one_le_numLeaves

/-- In any full binary dimension tree `t`, `t.numNodes = 2 * t.numLeaves - 1`. -/
theorem numNodes_eq_two_mul_numLeaves_sub_one (t : DimTree α) :
    t.numNodes = 2 * t.numLeaves - 1 := by
  induction t with
  | leaf _ => simp
  | node l r ihl ihr =>
      have hl : 1 ≤ l.numLeaves := l.one_le_numLeaves
      have hr : 1 ≤ r.numLeaves := r.one_le_numLeaves
      simp only [numNodes_node, numLeaves_node]
      omega

/-- The length of `t.leaves` equals `t.numLeaves`. -/
@[simp, grind =] theorem length_leaves_eq_numLeaves (t : DimTree α) :
    t.leaves.length = t.numLeaves := by
  induction t with
  | leaf _ => simp
  | node l r ihl ihr => simp [ihl, ihr]

/-- Any valid-modes dimension tree on `Fin d` has `d` leaves. -/
theorem numLeaves_eq_of_validModes {d : ℕ} {t : DimTree (Fin d)} (ht : t.ValidModes) :
    t.numLeaves = d := by
  classical
  rw [← length_leaves_eq_numLeaves, ← List.toFinset_card_of_nodup ht.1]
  have htop : t.leaves.toFinset = Finset.univ := by
    ext i
    simp [ht.2 i]
  rw [htop, Finset.card_univ, Fintype.card_fin]

/-- Any dimension tree with at least `2` leaves is an internal node `.node l r`. -/
theorem exists_node_of_two_le_numLeaves {t : DimTree α} (ht : 2 ≤ t.numLeaves) :
    ∃ l r : DimTree α, t = .node l r := by
  cases t with
  | leaf a => simp at ht
  | node l r => exact ⟨l, r, rfl⟩

/-- Any dimension tree with at least `2` leaves has depth at least `1`. -/
theorem one_le_depth_of_two_le_numLeaves {t : DimTree α} (ht : 2 ≤ t.numLeaves) :
    1 ≤ t.depth := by
  obtain ⟨l, r, rfl⟩ := exists_node_of_two_le_numLeaves ht
  simp

/-- Minimum depth never exceeds maximum depth. -/
theorem minDepth_le_depth (t : DimTree α) : t.minDepth ≤ t.depth := by
  induction t with
  | leaf _ => simp
  | node l r ihl ihr => simp only [minDepth_node, depth_node]; omega

/-- A dimension tree of depth `p` has at most `2 ^ p` leaves. -/
theorem numLeaves_le_two_pow_depth (t : DimTree α) : t.numLeaves ≤ 2 ^ t.depth := by
  induction t with
  | leaf _ => simp
  | node l r ihl ihr =>
      simp only [numLeaves_node, depth_node, pow_succ']
      have hl : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      have hr : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      omega

/-- Number of nodes of `t` at exact depth `ℓ` from the root. -/
@[expose] def layerNodeCount (t : DimTree α) : ℕ → ℕ
  | 0 => 1
  | ℓ + 1 => match t with
      | .leaf _ => 0
      | .node l r => l.layerNodeCount ℓ + r.layerNodeCount ℓ

@[simp, grind =] theorem layerNodeCount_zero (t : DimTree α) : t.layerNodeCount 0 = 1 := by
  cases t <;> rfl

@[simp, grind =] theorem layerNodeCount_leaf_succ (a : α) (ℓ : ℕ) :
    (DimTree.leaf a).layerNodeCount (ℓ + 1) = 0 := rfl

@[simp, grind =] theorem layerNodeCount_node_succ (l r : DimTree α) (ℓ : ℕ) :
    (DimTree.node l r).layerNodeCount (ℓ + 1) = l.layerNodeCount ℓ + r.layerNodeCount ℓ := rfl

/-- Beyond `t.depth`, every layer has zero nodes. -/
theorem layerNodeCount_eq_zero_of_depth_lt {t : DimTree α} {ℓ : ℕ} (h : t.depth < ℓ) :
    t.layerNodeCount ℓ = 0 := by
  induction t generalizing ℓ with
  | leaf a =>
      cases ℓ with
      | zero => simp at h
      | succ k => simp
  | node l r ihl ihr =>
      cases ℓ with
      | zero => simp at h
      | succ k =>
          simp only [depth_node] at h
          rw [layerNodeCount_node_succ, ihl (by omega), ihr (by omega)]

private lemma sum_layerNodeCount_of_depth_le (t : DimTree α) {m : ℕ} (hm : t.depth ≤ m) :
    ∑ ℓ ∈ Finset.range (m + 1), t.layerNodeCount ℓ =
      ∑ ℓ ∈ Finset.range (t.depth + 1), t.layerNodeCount ℓ := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun ℓ _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  exact layerNodeCount_eq_zero_of_depth_lt hnot

/-- Summing `t.layerNodeCount ℓ` over all layers `0 ≤ ℓ ≤ t.depth` yields `t.numNodes`. -/
theorem sum_layerNodeCount_eq_numNodes (t : DimTree α) :
    ∑ ℓ ∈ Finset.range (t.depth + 1), t.layerNodeCount ℓ = t.numNodes := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr =>
      rw [depth_node, Finset.sum_range_succ']
      simp only [layerNodeCount_zero, layerNodeCount_node_succ, Finset.sum_add_distrib,
        sum_layerNodeCount_of_depth_le l (le_max_left _ _),
        sum_layerNodeCount_of_depth_le r (le_max_right _ _), ihl, ihr, numNodes_node]
      omega

/-- Summing `t.layerNodeCount ℓ` over positive layers `1 ≤ ℓ ≤ t.depth` yields `2 * t.numLeaves - 2`
unconditionally. -/
theorem sum_layerNodeCount_Icc_one_eq (t : DimTree α) :
    ∑ ℓ ∈ Finset.Icc 1 t.depth, t.layerNodeCount ℓ = 2 * t.numLeaves - 2 := by
  have hsplit : Finset.range (t.depth + 1) = insert 0 (Finset.Icc 1 t.depth) := by
    ext ℓ
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 t.depth := by simp
  have hsum := t.sum_layerNodeCount_eq_numNodes
  rw [hsplit, Finset.sum_insert h0, layerNodeCount_zero, t.numNodes_eq_two_mul_numLeaves_sub_one]
    at hsum
  have hl := t.one_le_numLeaves
  omega

end Combinatorics

section Balanced

/-- Auxiliary balanced subtree on indices `[m, m + d)` inside `Fin D`. -/
def balancedOf (D m d : ℕ) (hd : 1 ≤ d) (hmd : m + d ≤ D) : DimTree (Fin D) :=
  if h1 : d = 1 then .leaf ⟨m, by omega⟩
  else
    let l := (d + 1) / 2
    .node (balancedOf D m l (by omega) (by omega))
      (balancedOf D (m + l) (d - l) (by omega) (by omega))
termination_by d

/-- Canonical balanced binary dimension tree on `d ≥ 1` modes (`Fin d`). -/
def balanced (d : ℕ) (hd : 1 ≤ d) : DimTree (Fin d) :=
  balancedOf d 0 d hd (Nat.zero_add d).le

private lemma balanced_def (d : ℕ) (hd : 1 ≤ d) :
    balanced d hd = balancedOf d 0 d hd (Nat.zero_add d).le := rfl

private lemma balancedOf_one {D m : ℕ} (hd : 1 ≤ 1) (hmd : m + 1 ≤ D) :
    balancedOf D m 1 hd hmd = .leaf ⟨m, by omega⟩ := by
  rw [balancedOf]; simp

private lemma balancedOf_of_two_le {D m d : ℕ} (hd2 : 2 ≤ d) (hd : 1 ≤ d) (hmd : m + d ≤ D) :
    balancedOf D m d hd hmd =
      .node (balancedOf D m ((d + 1) / 2) (by omega) (by omega))
        (balancedOf D (m + (d + 1) / 2) (d - (d + 1) / 2) (by omega) (by omega)) := by
  rw [balancedOf]
  split_ifs with h1
  · omega
  · rfl

private lemma clog_two_eq_succ {d : ℕ} (hd : 2 ≤ d) :
    Nat.clog 2 d = Nat.clog 2 ((d + 1) / 2) + 1 := by
  rw [Nat.clog_of_one_lt (by decide) (by omega)]
  have harg : (d + 2 - 1) / 2 = (d + 1) / 2 := by omega
  rw [harg]

private lemma log_two_eq_succ {d : ℕ} (hd : 2 ≤ d) :
    Nat.log 2 d = Nat.log 2 (d / 2) + 1 := by
  rw [Nat.log_of_one_lt_of_le (by decide) hd]

private lemma depth_balancedOf (D m d : ℕ) (hd : 1 ≤ d) (hmd : m + d ≤ D) :
    (balancedOf D m d hd hmd).depth = Nat.clog 2 d := by
  induction d using Nat.strong_induction_on generalizing m with
  | ind d ih =>
      by_cases h1 : d = 1
      · subst h1; rw [balancedOf_one]; simp
      · have hd2 : 2 ≤ d := by omega
        rw [balancedOf_of_two_le hd2, depth_node,
          ih ((d + 1) / 2) (by omega) m (by omega) (by omega),
          ih (d - (d + 1) / 2) (by omega) (m + (d + 1) / 2) (by omega) (by omega),
          max_eq_left (Nat.clog_mono_right 2 (by omega)), clog_two_eq_succ hd2]

private lemma minDepth_balancedOf (D m d : ℕ) (hd : 1 ≤ d) (hmd : m + d ≤ D) :
    (balancedOf D m d hd hmd).minDepth = Nat.log 2 d := by
  induction d using Nat.strong_induction_on generalizing m with
  | ind d ih =>
      by_cases h1 : d = 1
      · subst h1; rw [balancedOf_one]; simp
      · have hd2 : 2 ≤ d := by omega
        have hr_eq : d - (d + 1) / 2 = d / 2 := by omega
        rw [balancedOf_of_two_le hd2, minDepth_node,
          ih ((d + 1) / 2) (by omega) m (by omega) (by omega),
          ih (d - (d + 1) / 2) (by omega) (m + (d + 1) / 2) (by omega) (by omega),
          min_eq_right (Nat.log_mono_right (by omega)), hr_eq, log_two_eq_succ hd2]

private lemma mem_leaves_balancedOf_iff (D m d : ℕ) (hd : 1 ≤ d) (hmd : m + d ≤ D) (i : Fin D) :
    i ∈ (balancedOf D m d hd hmd).leaves ↔ m ≤ i.1 ∧ i.1 < m + d := by
  induction d using Nat.strong_induction_on generalizing m with
  | ind d ih =>
      by_cases h1 : d = 1
      · subst h1
        rw [balancedOf_one, leaves_leaf]
        simp only [List.mem_singleton, Fin.ext_iff]
        omega
      · have hd2 : 2 ≤ d := by omega
        rw [balancedOf_of_two_le hd2, leaves_node, List.mem_append,
          ih ((d + 1) / 2) (by omega) m (by omega) (by omega),
          ih (d - (d + 1) / 2) (by omega) (m + (d + 1) / 2) (by omega) (by omega)]
        omega

private lemma nodup_leaves_balancedOf (D m d : ℕ) (hd : 1 ≤ d) (hmd : m + d ≤ D) :
    (balancedOf D m d hd hmd).leaves.Nodup := by
  induction d using Nat.strong_induction_on generalizing m with
  | ind d ih =>
      by_cases h1 : d = 1
      · subst h1; rw [balancedOf_one]; simp
      · have hd2 : 2 ≤ d := by omega
        rw [balancedOf_of_two_le hd2, leaves_node, List.nodup_append]
        refine ⟨ih ((d + 1) / 2) (by omega) m (by omega) (by omega),
          ih (d - (d + 1) / 2) (by omega) (m + (d + 1) / 2) (by omega) (by omega), ?_⟩
        intro i hiL j hiR hij
        subst hij
        rw [mem_leaves_balancedOf_iff] at hiL hiR
        omega

/-- The depth of `DimTree.balanced d hd` equals `Nat.clog 2 d`. -/
theorem depth_balanced_eq_clog (d : ℕ) (hd : 1 ≤ d) :
    (DimTree.balanced d hd).depth = Nat.clog 2 d :=
  depth_balancedOf d 0 d hd (Nat.zero_add d).le

/-- The minimum depth of `DimTree.balanced d hd` equals `Nat.log 2 d`. -/
theorem minDepth_balanced_eq_log (d : ℕ) (hd : 1 ≤ d) :
    (DimTree.balanced d hd).minDepth = Nat.log 2 d :=
  minDepth_balancedOf d 0 d hd (Nat.zero_add d).le

/-- `DimTree.balanced d hd` is balanced (`depth ≤ minDepth + 1`). -/
theorem isBalanced_balanced (d : ℕ) (hd : 1 ≤ d) :
    (DimTree.balanced d hd).IsBalanced := by
  rw [isBalanced_iff, depth_balanced_eq_clog, minDepth_balanced_eq_log]
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le

/-- `DimTree.balanced d hd` lists every mode in `Fin d` exactly once. -/
theorem validModes_balanced (d : ℕ) (hd : 1 ≤ d) :
    (DimTree.balanced d hd).ValidModes := by
  rw [validModes_iff]
  refine ⟨nodup_leaves_balancedOf d 0 d hd (Nat.zero_add d).le, fun i ↦ ?_⟩
  rw [balanced_def, mem_leaves_balancedOf_iff]
  exact ⟨Nat.zero_le i.1, by simp⟩

end Balanced

/-! ### 2. Tree-shaped multi-indices (`DimTree.Index`) and Frobenius tensor transport -/

section MultiIndex

/-- Tree-shaped multi-index type induced by a dimension tree `t : DimTree (Fin d)` and mode
dimensions `n : Fin d → ℕ`. -/
@[expose, reducible]
def Index {d : ℕ} (t : DimTree (Fin d)) (n : Fin d → ℕ) : Type :=
  match t with
  | .leaf a => Fin (n a)
  | .node l r => l.Index n × r.Index n

instance instFintypeIndex {d : ℕ} (n : Fin d → ℕ) :
    (t : DimTree (Fin d)) → Fintype (t.Index n)
  | .leaf a => inferInstanceAs (Fintype (Fin (n a)))
  | .node l r =>
      let _ := instFintypeIndex n l
      let _ := instFintypeIndex n r
      inferInstanceAs (Fintype (l.Index n × r.Index n))

instance instDecidableEqIndex {d : ℕ} (n : Fin d → ℕ) :
    (t : DimTree (Fin d)) → DecidableEq (t.Index n)
  | .leaf a => inferInstanceAs (DecidableEq (Fin (n a)))
  | .node l r =>
      let _ := instDecidableEqIndex n l
      let _ := instDecidableEqIndex n r
      inferInstanceAs (DecidableEq (l.Index n × r.Index n))

/-- Extract the coordinate corresponding to mode `j ∈ t.leaves` from a tree multi-index
`i : t.Index n`. -/
def projIndex {d : ℕ} {n : Fin d → ℕ} :
    (t : DimTree (Fin d)) → t.Index n → (j : Fin d) → j ∈ t.leaves → Fin (n j)
  | .leaf a, idx, j, hj =>
      have ha : a = j := (List.mem_singleton.mp hj).symm
      Fin.cast (congrArg n ha) idx
  | .node l r, (il, ir), j, hj =>
      if hjl : j ∈ l.leaves then l.projIndex il j hjl
      else r.projIndex ir j ((List.mem_append.mp hj).resolve_left hjl)

/-- Pack a flat multi-index `f : (j : Fin d) → Fin (n j)` into a tree multi-index `t.Index n`. -/
def mkIndex {d : ℕ} {n : Fin d → ℕ} (f : (j : Fin d) → Fin (n j)) :
    (t : DimTree (Fin d)) → t.Index n
  | .leaf a => f a
  | .node l r => (l.mkIndex f, r.mkIndex f)

@[simp, grind =] theorem mkIndex_leaf {d : ℕ} {n : Fin d → ℕ} (f : (j : Fin d) → Fin (n j))
    (a : Fin d) : (DimTree.leaf a).mkIndex f = f a := by rfl

@[simp, grind =] theorem mkIndex_node {d : ℕ} {n : Fin d → ℕ} (f : (j : Fin d) → Fin (n j))
    (l r : DimTree (Fin d)) :
    (DimTree.node l r).mkIndex f = (l.mkIndex f, r.mkIndex f) := by rfl

@[simp, grind =] theorem projIndex_leaf {d : ℕ} {n : Fin d → ℕ} (a : Fin d)
    (idx : Fin (n a)) (ha : a ∈ (DimTree.leaf a).leaves) :
    (DimTree.leaf a).projIndex idx a ha = idx := by rfl

theorem projIndex_node_of_mem_left {d : ℕ} {n : Fin d → ℕ} (l r : DimTree (Fin d))
    (il : l.Index n) (ir : r.Index n) {j : Fin d} (hjl : j ∈ l.leaves)
    (hj : j ∈ (DimTree.node l r).leaves) :
    (DimTree.node l r).projIndex (il, ir) j hj = l.projIndex il j hjl := by
  simp [projIndex, hjl]

theorem projIndex_node_of_not_mem_left {d : ℕ} {n : Fin d → ℕ} (l r : DimTree (Fin d))
    (il : l.Index n) (ir : r.Index n) {j : Fin d} (hjl : j ∉ l.leaves)
    (hj : j ∈ (DimTree.node l r).leaves) :
    (DimTree.node l r).projIndex (il, ir) j hj =
      r.projIndex ir j ((List.mem_append.mp (leaves_node l r ▸ hj)).resolve_left hjl) := by
  simp [projIndex, hjl]

@[simp, grind =] theorem projIndex_mkIndex {d : ℕ} {n : Fin d → ℕ}
    (t : DimTree (Fin d)) (f : (j : Fin d) → Fin (n j)) (j : Fin d) (hj : j ∈ t.leaves) :
    t.projIndex (t.mkIndex f) j hj = f j := by
  induction t with
  | leaf a =>
      have ha : a = j := (List.mem_singleton.mp hj).symm
      subst ha; rfl
  | node l r ihl ihr =>
      simp only [mkIndex_node, projIndex]
      split_ifs with hjl
      · exact ihl hjl
      · exact ihr _

theorem mkIndex_projIndex_of_nodup {d : ℕ} {n : Fin d → ℕ} (t : DimTree (Fin d))
    (hn : t.leaves.Nodup) (i : t.Index n) (f : (j : Fin d) → Fin (n j))
    (hf : ∀ j (hj : j ∈ t.leaves), f j = t.projIndex i j hj) :
    t.mkIndex f = i := by
  induction t with
  | leaf a =>
      have ha : a ∈ (DimTree.leaf a).leaves := by simp
      change Fin (n a) at i
      change f a = i
      exact (hf a ha).trans (projIndex_leaf a i ha)
  | node l r ihl ihr =>
      dsimp [Index] at i
      rcases i with ⟨il, ir⟩
      rw [leaves_node, List.nodup_append] at hn
      rcases hn with ⟨hnl, hnr, hdisj⟩
      change (l.mkIndex f, r.mkIndex f) = (il, ir)
      refine Prod.ext (ihl hnl il ?_) (ihr hnr ir ?_)
      · intro j hjl
        have hmem : j ∈ (DimTree.node l r).leaves := List.mem_append_left _ hjl
        exact (hf j hmem).trans (projIndex_node_of_mem_left l r il ir hjl hmem)
      · intro j hjr
        have hmem : j ∈ (DimTree.node l r).leaves := List.mem_append_right _ hjr
        exact (hf j hmem).trans
          (projIndex_node_of_not_mem_left l r il ir (fun hjl ↦ hdisj j hjl j hjr rfl) hmem)

/-- Canonical bijection between the tree-shaped multi-index `t.Index n` and the flat multi-index
`(j : Fin d) → Fin (n j)` for any valid-modes dimension tree `t`. -/
def indexEquiv {d : ℕ} (t : DimTree (Fin d)) (ht : t.ValidModes) (n : Fin d → ℕ) :
    t.Index n ≃ ((j : Fin d) → Fin (n j)) where
  toFun i j := t.projIndex i j (ht.2 j)
  invFun f := t.mkIndex f
  left_inv i := t.mkIndex_projIndex_of_nodup ht.1 i _ fun _ _ ↦ rfl
  right_inv f := funext fun j ↦ t.projIndex_mkIndex f j (ht.2 j)

@[simp, grind =] theorem indexEquiv_apply {d : ℕ} (t : DimTree (Fin d)) (ht : t.ValidModes)
    (n : Fin d → ℕ) (i : t.Index n) (j : Fin d) :
    t.indexEquiv ht n i j = t.projIndex i j ((validModes_iff.mp ht).2 j) := by rfl

@[simp, grind =] theorem indexEquiv_symm_apply {d : ℕ} (t : DimTree (Fin d)) (ht : t.ValidModes)
    (n : Fin d → ℕ) (f : (j : Fin d) → Fin (n j)) :
    (t.indexEquiv ht n).symm f = t.mkIndex f := by rfl

/-- Cardinality of `t.Index n` equals `∏ j : Fin d, n j` when `t.ValidModes`. -/
theorem card_index_of_validModes {d : ℕ} (t : DimTree (Fin d)) (ht : t.ValidModes)
    (n : Fin d → ℕ) : Fintype.card (t.Index n) = ∏ j : Fin d, n j := by
  rw [Fintype.card_congr (t.indexEquiv ht n), Fintype.card_pi]
  simp

/-- `R`-linear equivalence transporting arrays on `t.Index n` to multiway tensors on
`((j : Fin d) → Fin (n j))` along `t.indexEquiv ht n`. -/
def tensorEquiv {d : ℕ} (t : DimTree (Fin d)) (ht : t.ValidModes) (n : Fin d → ℕ)
    (R : Type*) [Semiring R] :
    (t.Index n → R) ≃ₗ[R] (((j : Fin d) → Fin (n j)) → R) :=
  LinearEquiv.funCongrLeft R R (t.indexEquiv ht n).symm

@[simp, grind =] theorem tensorEquiv_apply {d : ℕ} (t : DimTree (Fin d)) (ht : t.ValidModes)
    (n : Fin d → ℕ) (R : Type*) [Semiring R] (X : t.Index n → R)
    (f : (j : Fin d) → Fin (n j)) :
    t.tensorEquiv ht n R X f = X (t.mkIndex f) := by rfl

@[simp, grind =] theorem tensorEquiv_symm_apply {d : ℕ} (t : DimTree (Fin d)) (ht : t.ValidModes)
    (n : Fin d → ℕ) (R : Type*) [Semiring R] (T : ((j : Fin d) → Fin (n j)) → R)
    (i : t.Index n) :
    (t.tensorEquiv ht n R).symm T i = T (t.indexEquiv ht n i) := by rfl

/-- `DimTree.tensorEquiv` preserves coordinate dot products over any semiring. -/
theorem dotProduct_tensorEquiv {d : ℕ} (t : DimTree (Fin d)) (ht : t.ValidModes)
    (n : Fin d → ℕ) (R : Type*) [Semiring R] (X Y : t.Index n → R) :
    t.tensorEquiv ht n R X ⬝ᵥ t.tensorEquiv ht n R Y = X ⬝ᵥ Y :=
  (t.indexEquiv ht n).symm.sum_comp fun i ↦ X i * Y i

/-- `DimTree.tensorEquiv` maps tree coordinate dot products to `Matrix.frobeniusInner`. -/
theorem frobeniusInner_tensorEquiv {d : ℕ} (t : DimTree (Fin d)) (ht : t.ValidModes)
    (n : Fin d → ℕ) (X Y : t.Index n → ℝ) :
    Matrix.frobeniusInner (t.tensorEquiv ht n ℝ X) (t.tensorEquiv ht n ℝ Y) = X ⬝ᵥ Y := by
  rw [Matrix.frobeniusInner_def]
  exact t.dotProduct_tensorEquiv ht n ℝ X Y

/-- `DimTree.tensorEquiv` preserves the Frobenius norm (`‖tensorEquiv X‖_F = √(X ⬝ᵥ X)`). -/
theorem frobeniusNorm_tensorEquiv {d : ℕ} (t : DimTree (Fin d)) (ht : t.ValidModes)
    (n : Fin d → ℕ) (X : t.Index n → ℝ) :
    Matrix.frobeniusNorm (t.tensorEquiv ht n ℝ X) = Real.sqrt (X ⬝ᵥ X) := by
  rw [Matrix.frobeniusNorm_def, t.frobeniusInner_tensorEquiv]

/-- Inverse `DimTree.tensorEquiv` preserves `Matrix.frobeniusInner`. -/
theorem dotProduct_tensorEquiv_symm {d : ℕ} (t : DimTree (Fin d)) (ht : t.ValidModes)
    (n : Fin d → ℕ) (T S : ((j : Fin d) → Fin (n j)) → ℝ) :
    (t.tensorEquiv ht n ℝ).symm T ⬝ᵥ (t.tensorEquiv ht n ℝ).symm S =
      Matrix.frobeniusInner T S := by
  rw [Matrix.frobeniusInner_def]
  exact (t.indexEquiv ht n).sum_comp fun f ↦ T f * S f

/-- Inverse `DimTree.tensorEquiv` preserves `Matrix.frobeniusNorm`. -/
theorem frobeniusNorm_tensorEquiv_symm {d : ℕ} (t : DimTree (Fin d)) (ht : t.ValidModes)
    (n : Fin d → ℕ) (T : ((j : Fin d) → Fin (n j)) → ℝ) :
    Real.sqrt ((t.tensorEquiv ht n ℝ).symm T ⬝ᵥ (t.tensorEquiv ht n ℝ).symm T) =
      Matrix.frobeniusNorm T := by
  rw [t.dotProduct_tensorEquiv_symm, Matrix.frobeniusNorm_def]

section MatrixFrobeniusTransport
open scoped Matrix.Norms.Frobenius

/-- Reindexing the rows of a matrix `M : Matrix (t.Index n) α ℝ` along `(t.indexEquiv ht n).symm`
preserves the matrix Frobenius norm. -/
theorem frobeniusNorm_submatrix_indexEquiv {d : ℕ} (t : DimTree (Fin d)) (ht : t.ValidModes)
    (n : Fin d → ℕ) {α : Type*} [Fintype α] (M : Matrix (t.Index n) α ℝ) :
    ‖M.submatrix (t.indexEquiv ht n).symm id‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  exact (t.indexEquiv ht n).symm.sum_comp fun i ↦ ∑ j : α, M i j * M i j

end MatrixFrobeniusTransport

/-- Tree-shaped rank-1 outer product `∏ a ∈ t, u a (i_a)` on `t.Index n`. -/
def treeOuterProd {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (u : (j : Fin d) → Fin (n j) → R) : (t : DimTree (Fin d)) → t.Index n → R
  | .leaf a => u a
  | .node l r => fun i ↦ l.treeOuterProd u i.1 * r.treeOuterProd u i.2

@[simp, grind =] theorem treeOuterProd_leaf {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (u : (j : Fin d) → Fin (n j) → R) (a : Fin d) (i : Fin (n a)) :
    (DimTree.leaf a).treeOuterProd u i = u a i := by rfl

@[simp, grind =] theorem treeOuterProd_node {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (u : (j : Fin d) → Fin (n j) → R) (l r : DimTree (Fin d))
    (il : l.Index n) (ir : r.Index n) :
    (DimTree.node l r).treeOuterProd u (il, ir) =
      l.treeOuterProd u il * r.treeOuterProd u ir := by rfl

private lemma treeOuterProd_mkIndex {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (u : (j : Fin d) → Fin (n j) → R) (f : (j : Fin d) → Fin (n j)) (t : DimTree (Fin d)) :
    t.treeOuterProd u (t.mkIndex f) = (t.leaves.map fun j ↦ u j (f j)).prod := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr => simp [ihl, ihr]

/-- Transporting `t.treeOuterProd u` along `t.tensorEquiv ht n R` recovers `Matrix.outerProd u`. -/
@[simp, grind =] theorem tensorEquiv_treeOuterProd {d : ℕ} (t : DimTree (Fin d))
    (ht : t.ValidModes) (n : Fin d → ℕ) (R : Type*) [CommSemiring R]
    (u : (j : Fin d) → Fin (n j) → R) :
    t.tensorEquiv ht n R (t.treeOuterProd u) = Matrix.outerProd u := by
  classical
  ext f
  rw [tensorEquiv_apply, treeOuterProd_mkIndex, Matrix.outerProd_apply]
  have hprod : (t.leaves.map fun j ↦ u j (f j)).prod =
      ∏ j ∈ t.leaves.toFinset, u j (f j) :=
    (List.prod_toFinset (fun j ↦ u j (f j)) ht.1).symm
  have htop : t.leaves.toFinset = Finset.univ := by ext j; simp [ht.2 j]
  rw [hprod, htop]

end MultiIndex

end DimTree

/-! ### 3. Hierarchical Tucker rank trees (`RankTree`) and basis trees (`HTBasisTree`) -/

/-- Tree of hierarchical ranks indexed structurally by a dimension tree `t : DimTree α`. -/
inductive RankTree.{u} {α : Type u} : DimTree α → Type u
  | leaf {a : α} (rank : ℕ) : RankTree (.leaf a)
  | node {l r : DimTree α} (rank : ℕ) (left : RankTree l) (right : RankTree r) :
      RankTree (.node l r)
  deriving DecidableEq, Repr

namespace RankTree

section Basic

variable {α : Type*}

/-- The rank assigned to the root of a rank tree `rt : RankTree t`. -/
@[expose, reducible]
def rootRank : {t : DimTree α} → RankTree t → ℕ
  | _, .leaf r => r
  | _, .node r _ _ => r

theorem rootRank_leaf {a : α} (r : ℕ) :
    (RankTree.leaf (a := a) r).rootRank = r := rfl

theorem rootRank_node {l r : DimTree α} (rk : ℕ)
    (rl : RankTree l) (rr : RankTree r) :
    (RankTree.node rk rl rr).rootRank = rk := rfl

/-- Left child rank subtree of an internal rank tree node. -/
def left : {l r : DimTree α} → RankTree (.node l r) → RankTree l
  | _, _, .node _ rl _ => rl

/-- Right child rank subtree of an internal rank tree node. -/
def right : {l r : DimTree α} → RankTree (.node l r) → RankTree r
  | _, _, .node _ _ rr => rr

@[simp, grind =] theorem left_node {l r : DimTree α} (rk : ℕ)
    (rl : RankTree l) (rr : RankTree r) : (RankTree.node rk rl rr).left = rl := by rfl

@[simp, grind =] theorem right_node {l r : DimTree α} (rk : ℕ)
    (rl : RankTree l) (rr : RankTree r) : (RankTree.node rk rl rr).right = rr := by rfl

end Basic

section LayerIndex

/-- Auxiliary structural recursion for `RankTree.LayerIndex` ordered by depth `k` first so every
layer reduces definitionally in the kernel. -/
@[expose, reducible]
def layerIndexAux {d : ℕ} (n : Fin d → ℕ) :
    ℕ → {t : DimTree (Fin d)} → RankTree t → Type
  | 0, _, rt => Fin rt.rootRank
  | _ + 1, _, .leaf (a := a) _ => Fin (n a)
  | k + 1, _, .node _ rl rr => layerIndexAux n k rl × layerIndexAux n k rr

/-- Layer-`k` intermediate index type for a rank tree `rt : RankTree t`: at `k = 0` it is the
root bond `Fin rt.rootRank`, and each step `k ↦ k + 1` expands internal nodes to pairs of child
layer indices while saturated leaves expand to `Fin (n a)`. -/
@[expose, reducible]
def LayerIndex {d : ℕ} {t : DimTree (Fin d)} (rt : RankTree t) (n : Fin d → ℕ) (k : ℕ) : Type :=
  layerIndexAux n k rt

instance instFintypeLayerIndex {d : ℕ} (n : Fin d → ℕ) :
    (k : ℕ) → {t : DimTree (Fin d)} → (rt : RankTree t) → Fintype (rt.LayerIndex n k)
  | 0, _, rt => inferInstanceAs (Fintype (Fin rt.rootRank))
  | _ + 1, _, .leaf (a := a) _ => inferInstanceAs (Fintype (Fin (n a)))
  | k + 1, _, .node _ rl rr =>
      let _ := instFintypeLayerIndex n k rl
      let _ := instFintypeLayerIndex n k rr
      inferInstanceAs (Fintype (rl.LayerIndex n k × rr.LayerIndex n k))

instance instDecidableEqLayerIndex {d : ℕ} (n : Fin d → ℕ) :
    (k : ℕ) → {t : DimTree (Fin d)} → (rt : RankTree t) → DecidableEq (rt.LayerIndex n k)
  | 0, _, rt => inferInstanceAs (DecidableEq (Fin rt.rootRank))
  | _ + 1, _, .leaf (a := a) _ => inferInstanceAs (DecidableEq (Fin (n a)))
  | k + 1, _, .node _ rl rr =>
      let _ := instDecidableEqLayerIndex n k rl
      let _ := instDecidableEqLayerIndex n k rr
      inferInstanceAs (DecidableEq (rl.LayerIndex n k × rr.LayerIndex n k))

/-- Beyond `t.depth`, `rt.LayerIndex n k` equals `t.Index n`. -/
theorem layerIndex_eq_index_of_depth_lt {d : ℕ} (n : Fin d → ℕ) :
    {t : DimTree (Fin d)} → {rt : RankTree t} → {k : ℕ} →
      t.depth < k → rt.LayerIndex n k = t.Index n
  | .leaf _, .leaf _, _ + 1, _ => rfl
  | .node l r, .node _ rl rr, k + 1, hk => by
      simp only [DimTree.depth_node] at hk
      have hl := layerIndex_eq_index_of_depth_lt n (rt := rl) (k := k) (by omega)
      have hr := layerIndex_eq_index_of_depth_lt n (rt := rr) (k := k) (by omega)
      change (rl.LayerIndex n k × rr.LayerIndex n k) = (l.Index n × r.Index n)
      rw [hl, hr]

/-- Canonical structural equivalence between `rt.LayerIndex n k` and `t.Index n` whenever
`t.depth < k`, built without type casts via `Equiv.prodCongr`. -/
def layerIndexEquivOfDepthLt {d : ℕ} {t : DimTree (Fin d)} (rt : RankTree t)
    (n : Fin d → ℕ) {k : ℕ} (hk : t.depth < k) : rt.LayerIndex n k ≃ t.Index n :=
  match t, rt, k with
  | .leaf _, .leaf _, _ + 1 => Equiv.refl _
  | .node _ _, .node _ rl rr, k + 1 =>
      have hl : _ < k := by simp only [DimTree.depth_node] at hk; omega
      have hr : _ < k := by simp only [DimTree.depth_node] at hk; omega
      (rl.layerIndexEquivOfDepthLt n hl).prodCongr (rr.layerIndexEquivOfDepthLt n hr)

@[simp, grind =] theorem layerIndexEquivOfDepthLt_leaf {d : ℕ} (n : Fin d → ℕ) {a : Fin d}
    {rk k : ℕ} (hk : (DimTree.leaf a).depth < k + 1) :
    (RankTree.leaf (a := a) rk).layerIndexEquivOfDepthLt n hk = Equiv.refl _ := by rfl

@[simp, grind =] theorem layerIndexEquivOfDepthLt_node {d : ℕ} (n : Fin d → ℕ)
    {l r : DimTree (Fin d)} {rk : ℕ} {rl : RankTree l} {rr : RankTree r} {k : ℕ}
    (hk : (DimTree.node l r).depth < k + 1) :
    (RankTree.node rk rl rr).layerIndexEquivOfDepthLt n hk =
      let hl : l.depth < k := by simp only [DimTree.depth_node] at hk; omega
      let hr : r.depth < k := by simp only [DimTree.depth_node] at hk; omega
      (rl.layerIndexEquivOfDepthLt n hl).prodCongr
        (rr.layerIndexEquivOfDepthLt n hr) := by rfl

end LayerIndex

end RankTree

/-- A Hierarchical Tucker (HT) basis tree on dimension tree `t : DimTree (Fin d)`, mode sizes
`n : Fin d → ℕ`, and rank tree `rt : RankTree t`, storing leaf basis matrices at leaves and
transfer matrices `(Fin rl.rootRank × Fin rr.rootRank) × Fin rk` at internal nodes. -/
inductive HTBasisTree {d : ℕ} (n : Fin d → ℕ) : {t : DimTree (Fin d)} → RankTree t → Type
  | leaf {a : Fin d} {rk : ℕ} (mat : Matrix (Fin (n a)) (Fin rk) ℝ) :
      HTBasisTree n (RankTree.leaf (a := a) rk)
  | node {l r : DimTree (Fin d)} {rk : ℕ} {rl : RankTree l} {rr : RankTree r}
      (left : HTBasisTree n rl) (right : HTBasisTree n rr)
      (mat : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ) :
      HTBasisTree n (RankTree.node rk rl rr)

namespace HTBasisTree

section BasisAndOrthonormality

variable {d : ℕ} {n : Fin d → ℕ}

/-- Full matricized basis matrix `U_t : Matrix (t.Index n) (Fin rt.rootRank) ℝ` represented by an
HT basis tree `B`, defined recursively by `U_{l ∪ r} = (U_l ⊗ₖ U_r) * B_t`. -/
@[expose] def basisMat : {t : DimTree (Fin d)} → {rt : RankTree t} → HTBasisTree n rt →
    Matrix (t.Index n) (Fin rt.rootRank) ℝ
  | .leaf _, .leaf _, .leaf mat => mat
  | .node _ _, .node _ _ _, .node left right mat =>
      (left.basisMat ⊗ₖ right.basisMat) * mat

@[simp, grind =] theorem basisMat_leaf {a : Fin d} {rk : ℕ}
    (mat : Matrix (Fin (n a)) (Fin rk) ℝ) :
    (HTBasisTree.leaf (n := n) mat).basisMat = mat := rfl

@[simp, grind =] theorem basisMat_node {l r : DimTree (Fin d)} {rk : ℕ}
    {rl : RankTree l} {rr : RankTree r} (left : HTBasisTree n rl) (right : HTBasisTree n rr)
    (mat : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ) :
    (HTBasisTree.node left right mat).basisMat = (left.basisMat ⊗ₖ right.basisMat) * mat := rfl

/-- An HT basis tree is *orthonormal* if every leaf basis matrix and every internal transfer matrix
has orthonormal columns. -/
@[expose] def IsOrthonormal : {t : DimTree (Fin d)} → {rt : RankTree t} → HTBasisTree n rt → Prop
  | .leaf _, .leaf _, .leaf mat => mat.IsOrthonormalCols
  | .node _ _, .node _ _ _, .node left right mat =>
      left.IsOrthonormal ∧ right.IsOrthonormal ∧ mat.IsOrthonormalCols

@[simp, grind =] theorem isOrthonormal_leaf {a : Fin d} {rk : ℕ}
    (mat : Matrix (Fin (n a)) (Fin rk) ℝ) :
    (HTBasisTree.leaf (n := n) mat).IsOrthonormal ↔ mat.IsOrthonormalCols := Iff.rfl

@[grind =] theorem isOrthonormal_node {l r : DimTree (Fin d)} {rk : ℕ}
    {rl : RankTree l} {rr : RankTree r} (left : HTBasisTree n rl) (right : HTBasisTree n rr)
    (mat : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ) :
    (HTBasisTree.node left right mat).IsOrthonormal ↔
      left.IsOrthonormal ∧ right.IsOrthonormal ∧ mat.IsOrthonormalCols := Iff.rfl

/-- If every leaf basis and transfer matrix in `B` has orthonormal columns, then `B.basisMat` has
orthonormal columns. -/
theorem isOrthonormalCols_basisMat {t : DimTree (Fin d)} {rt : RankTree t}
    {B : HTBasisTree n rt} (hB : B.IsOrthonormal) : B.basisMat.IsOrthonormalCols := by
  induction B with
  | leaf mat => exact hB
  | node left right mat ihl ihr =>
      rcases hB with ⟨hl, hr, hmat⟩
      rw [basisMat_node]
      exact ((ihl hl).kronecker (ihr hr)).mul hmat

/-- When `B.IsOrthonormal`, multiplying `B.basisMat` on the right preserves Euclidean dot products
and transported Frobenius norms. -/
theorem dotProduct_basisMat_mulVec_of_isOrthonormal {t : DimTree (Fin d)} {rt : RankTree t}
    {B : HTBasisTree n rt} (hB : B.IsOrthonormal) (c₁ c₂ : Fin rt.rootRank → ℝ) :
    (B.basisMat *ᵥ c₁) ⬝ᵥ (B.basisMat *ᵥ c₂) = c₁ ⬝ᵥ c₂ := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_basisMat hB), Matrix.one_mulVec]

/-- Under `t.ValidModes` and `B.IsOrthonormal`, the transported tensor `B.basisMat *ᵥ c` has
Frobenius norm equal to `√(c ⬝ᵥ c)`. -/
theorem frobeniusNorm_tensorEquiv_basisMat_mulVec {t : DimTree (Fin d)} (ht : t.ValidModes)
    {rt : RankTree t} {B : HTBasisTree n rt} (hB : B.IsOrthonormal) (c : Fin rt.rootRank → ℝ) :
    Matrix.frobeniusNorm (t.tensorEquiv ht n ℝ (B.basisMat *ᵥ c)) = Real.sqrt (c ⬝ᵥ c) := by
  rw [t.frobeniusNorm_tensorEquiv, dotProduct_basisMat_mulVec_of_isOrthonormal hB]

end BasisAndOrthonormality

section LayerFactorization

variable {d : ℕ} {n : Fin d → ℕ}

/-- Layer-`k` transition matrix `Matrix (rt.LayerIndex n (k + 1)) (rt.LayerIndex n k) ℝ`
associated with `B : HTBasisTree n rt`. -/
@[expose] def layerMat : {t : DimTree (Fin d)} → {rt : RankTree t} → HTBasisTree n rt → (k : ℕ) →
    Matrix (rt.LayerIndex n (k + 1)) (rt.LayerIndex n k) ℝ
  | _, _, .leaf mat, 0 => mat
  | _, _, .leaf _, _ + 1 => 1
  | _, _, .node _ _ mat, 0 => mat
  | _, _, .node left right _, k + 1 => left.layerMat k ⊗ₖ right.layerMat k

@[simp, grind =] theorem layerMat_leaf_zero {a : Fin d} {rk : ℕ}
    (mat : Matrix (Fin (n a)) (Fin rk) ℝ) :
    (HTBasisTree.leaf (n := n) mat).layerMat 0 = mat := rfl

@[simp, grind =] theorem layerMat_leaf_succ {a : Fin d} {rk : ℕ}
    (mat : Matrix (Fin (n a)) (Fin rk) ℝ) (k : ℕ) :
    (HTBasisTree.leaf (n := n) mat).layerMat (k + 1) = 1 := rfl

@[simp, grind =] theorem layerMat_node_zero {l r : DimTree (Fin d)} {rk : ℕ}
    {rl : RankTree l} {rr : RankTree r} (left : HTBasisTree n rl) (right : HTBasisTree n rr)
    (mat : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ) :
    (HTBasisTree.node left right mat).layerMat 0 = mat := rfl

@[simp, grind =] theorem layerMat_node_succ {l r : DimTree (Fin d)} {rk : ℕ}
    {rl : RankTree l} {rr : RankTree r} (left : HTBasisTree n rl) (right : HTBasisTree n rr)
    (mat : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ) (k : ℕ) :
    (HTBasisTree.node left right mat).layerMat (k + 1) = left.layerMat k ⊗ₖ right.layerMat k := rfl

/-- If `B` is orthonormal, every layer transition matrix `B.layerMat k` has orthonormal columns. -/
theorem isOrthonormalCols_layerMat {t : DimTree (Fin d)} {rt : RankTree t}
    {B : HTBasisTree n rt} (hB : B.IsOrthonormal) (k : ℕ) :
    (B.layerMat k).IsOrthonormalCols := by
  induction B generalizing k with
  | leaf mat =>
      cases k with
      | zero => exact hB
      | succ k => rw [layerMat_leaf_succ]; exact Matrix.isOrthonormalCols_one
  | node left right mat ihl ihr =>
      rcases hB with ⟨hl, hr, hmat⟩
      cases k with
      | zero => exact hmat
      | succ k => exact (ihl hl k).kronecker (ihr hr k)

/-- Leftward matrix product `B.layerMat (k - 1) * ⋯ * B.layerMat 0` from root to layer `k`. -/
@[expose] def layerProd {t : DimTree (Fin d)} {rt : RankTree t} (B : HTBasisTree n rt) :
    (k : ℕ) → Matrix (rt.LayerIndex n k) (Fin rt.rootRank) ℝ
  | 0 => 1
  | k + 1 => B.layerMat k * B.layerProd k

@[simp, grind =] theorem layerProd_zero {t : DimTree (Fin d)} {rt : RankTree t}
    (B : HTBasisTree n rt) : B.layerProd 0 = 1 := rfl

@[simp, grind =] theorem layerProd_succ {t : DimTree (Fin d)} {rt : RankTree t}
    (B : HTBasisTree n rt) (k : ℕ) : B.layerProd (k + 1) = B.layerMat k * B.layerProd k := rfl

/-- Leftward tail product `B.layerMat k * ⋯ * B.layerMat 1` from layer `1` to layer `k + 1`. -/
@[expose] def layerTailProd {t : DimTree (Fin d)} {rt : RankTree t} (B : HTBasisTree n rt) :
    (k : ℕ) → Matrix (rt.LayerIndex n (k + 1)) (rt.LayerIndex n 1) ℝ
  | 0 => 1
  | k + 1 => B.layerMat (k + 1) * B.layerTailProd k

@[simp, grind =] theorem layerTailProd_zero {t : DimTree (Fin d)} {rt : RankTree t}
    (B : HTBasisTree n rt) : B.layerTailProd 0 = 1 := rfl

@[simp, grind =] theorem layerTailProd_succ {t : DimTree (Fin d)} {rt : RankTree t}
    (B : HTBasisTree n rt) (k : ℕ) :
    B.layerTailProd (k + 1) = B.layerMat (k + 1) * B.layerTailProd k := rfl

/-- Every `B.layerProd (k + 1)` factors as `B.layerTailProd k * B.layerMat 0`. -/
theorem layerProd_succ_eq_layerTailProd_mul_layerMat_zero {t : DimTree (Fin d)}
    {rt : RankTree t} (B : HTBasisTree n rt) (k : ℕ) :
    B.layerProd (k + 1) = B.layerTailProd k * B.layerMat 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [layerProd_succ, ih, layerTailProd_succ, Matrix.mul_assoc]

/-- On an internal node `.node left right mat`, the tail product `layerTailProd k` factors as the
Kronecker product `left.layerProd k ⊗ₖ right.layerProd k`. -/
theorem layerTailProd_node {l r : DimTree (Fin d)} {rk : ℕ}
    {rl : RankTree l} {rr : RankTree r} (left : HTBasisTree n rl) (right : HTBasisTree n rr)
    (mat : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ) (k : ℕ) :
    (HTBasisTree.node left right mat).layerTailProd k =
      left.layerProd k ⊗ₖ right.layerProd k := by
  induction k with
  | zero =>
      rw [layerTailProd_zero, layerProd_zero, layerProd_zero, Matrix.one_kronecker_one]
  | succ k ih =>
      rw [layerTailProd_succ, ih, layerMat_node_succ, ← Matrix.mul_kronecker_mul,
        layerProd_succ, layerProd_succ]

private lemma submatrix_kronecker_prodCongr {m₁ m₁' n₁ m₂ m₂' n₂ : Type*}
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) (e₁ : m₁' ≃ m₁) (e₂ : m₂' ≃ m₂) :
    (A ⊗ₖ B).submatrix (e₁.prodCongr e₂) id =
      A.submatrix e₁ id ⊗ₖ B.submatrix e₂ id := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

private lemma submatrix_mul_left_equiv {m m' n p : Type*} [Fintype n]
    (e : m' ≃ m) (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).submatrix e id = A.submatrix e id * B := by
  ext i j
  simp [Matrix.mul_apply]

/-- For every depth `k > t.depth`, `B.layerProd k` reindexed along `layerIndexEquivOfDepthLt`
equals `B.basisMat`. -/
theorem layerProd_eq_basisMat_of_depth_lt {t : DimTree (Fin d)} {rt : RankTree t}
    (B : HTBasisTree n rt) {k : ℕ} (hk : t.depth < k) :
    (B.layerProd k).submatrix (rt.layerIndexEquivOfDepthLt n hk).symm id = B.basisMat := by
  induction B generalizing k with
  | leaf mat =>
      cases k with
      | zero => exact absurd hk (Nat.not_lt_zero _)
      | succ k =>
          have hprod : ∀ m : ℕ, (HTBasisTree.leaf (n := n) mat).layerProd (m + 1) = mat := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm => rw [layerProd_succ, layerMat_leaf_succ, ihm, Matrix.one_mul]
          rw [RankTree.layerIndexEquivOfDepthLt_leaf, Equiv.refl_symm, hprod k]
          rfl
  | node left right mat ihl ihr =>
      cases k with
      | zero => exact absurd hk (Nat.not_lt_zero _)
      | succ k =>
          rw [layerProd_succ_eq_layerTailProd_mul_layerMat_zero, layerTailProd_node,
            layerMat_node_zero, submatrix_mul_left_equiv, RankTree.layerIndexEquivOfDepthLt_node,
            Equiv.prodCongr_symm, submatrix_kronecker_prodCongr,
            ihl (by simp only [DimTree.depth_node] at hk; omega),
            ihr (by simp only [DimTree.depth_node] at hk; omega), basisMat_node]

/-- **Layerwise HT factorization**: the product `B.layerProd (t.depth + 1)` of layer matrices from
`t.depth` down to `0` equals `B.basisMat` (up to `RankTree.layerIndexEquivOfDepthLt`). -/
theorem prod_layerMat_eq_basisMat {t : DimTree (Fin d)} {rt : RankTree t}
    (B : HTBasisTree n rt) :
    (B.layerProd (t.depth + 1)).submatrix
        (rt.layerIndexEquivOfDepthLt n (Nat.lt_succ_self t.depth)).symm id =
      B.basisMat :=
  B.layerProd_eq_basisMat_of_depth_lt (Nat.lt_succ_self t.depth)

/-- **Internal-node layer tail factorization**: for an internal node `.node left right mat`, the
product `layerTailProd (.node l r).depth` of layer matrices from `(.node l r).depth` down to `1`
equals `left.basisMat ⊗ₖ right.basisMat`. -/
theorem prod_layerMat_node_tail_eq_kronecker {l r : DimTree (Fin d)} {rk : ℕ}
    {rl : RankTree l} {rr : RankTree r} (left : HTBasisTree n rl) (right : HTBasisTree n rr)
    (mat : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ) :
    ((HTBasisTree.node left right mat).layerTailProd (DimTree.node l r).depth).submatrix
        ((RankTree.node rk rl rr).layerIndexEquivOfDepthLt n
          (Nat.lt_succ_self (DimTree.node l r).depth)).symm id =
      left.basisMat ⊗ₖ right.basisMat := by
  have hl : l.depth < (DimTree.node l r).depth := by simp only [DimTree.depth_node]; omega
  have hr : r.depth < (DimTree.node l r).depth := by simp only [DimTree.depth_node]; omega
  rw [layerTailProd_node, RankTree.layerIndexEquivOfDepthLt_node, Equiv.prodCongr_symm,
    submatrix_kronecker_prodCongr, left.layerProd_eq_basisMat_of_depth_lt hl,
    right.layerProd_eq_basisMat_of_depth_lt hr]

end LayerFactorization

end HTBasisTree

/-! ### 4. Concrete dimension-tree and HT basis-tree witnesses -/

section Witnesses

/-- Balanced `3`-mode dimension tree `((0, 1), 2)`. -/
@[reducible]
private def witnessTreeThree : DimTree (Fin 3) :=
  .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)

private theorem witnessTreeThree_eq_balanced :
    witnessTreeThree = DimTree.balanced 3 (by decide) := by
  rw [DimTree.balanced_def, DimTree.balancedOf_of_two_le (by decide)]
  rw [DimTree.balancedOf_of_two_le (d := (3 + 1) / 2) (by decide)]
  rw [DimTree.balancedOf_one, DimTree.balancedOf_one, DimTree.balancedOf_one]
  rfl

private theorem validModes_witnessTreeThree : witnessTreeThree.ValidModes := by
  rw [DimTree.validModes_iff]
  refine ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩

private theorem isBalanced_witnessTreeThree : witnessTreeThree.IsBalanced := by
  rw [DimTree.isBalanced_iff]
  decide

/-- Balanced `5`-mode dimension tree `((0, 1), 2), (3, 4)`. -/
@[reducible]
private def witnessTreeFive : DimTree (Fin 5) :=
  .node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.node (.leaf 3) (.leaf 4))

private theorem witnessTreeFive_eq_balanced :
    witnessTreeFive = DimTree.balanced 5 (by decide) := by
  rw [DimTree.balanced_def, DimTree.balancedOf_of_two_le (by decide)]
  rw [DimTree.balancedOf_of_two_le (d := (5 + 1) / 2) (by decide)]
  rw [DimTree.balancedOf_of_two_le (d := (5 - (5 + 1) / 2)) (by decide)]
  rw [DimTree.balancedOf_of_two_le (d := ((5 + 1) / 2 + 1) / 2) (by decide)]
  rw [DimTree.balancedOf_one, DimTree.balancedOf_one, DimTree.balancedOf_one,
    DimTree.balancedOf_one, DimTree.balancedOf_one]
  rfl

private theorem validModes_witnessTreeFive : witnessTreeFive.ValidModes := by
  rw [DimTree.validModes_iff]
  refine ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩

private theorem isBalanced_witnessTreeFive : witnessTreeFive.IsBalanced := by
  rw [DimTree.isBalanced_iff]
  decide

private theorem numNodes_witnessTreeFive : witnessTreeFive.numNodes = 9 := by decide

private theorem depth_witnessTreeFive : witnessTreeFive.depth = 3 := by decide

/-- Uniform rank-`2` HT rank tree on `witnessTreeThree`. -/
@[reducible]
private def witnessRankTreeThree : RankTree witnessTreeThree :=
  .node 2 (.node 2 (.leaf 2) (.leaf 2)) (.leaf 2)

/-- Orthonormal `4 × 2` transfer matrix embedding `Matrix.givensFinTwo` on diagonal pairs
`(0, 0)` and `(1, 1)`. -/
private noncomputable def givensTransferMat : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun ij k ↦
    if ij = (0, 0) then Matrix.givensFinTwo 0 k
    else if ij = (1, 1) then Matrix.givensFinTwo 1 k
    else 0

private theorem isOrthonormalCols_givensTransferMat : givensTransferMat.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  have hG := congr_fun (congr_fun
    (Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo) i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, givensTransferMat, Matrix.of_apply] at hG ⊢
  simpa using hG

/-- Nontrivial orthonormal `HTBasisTree` on `witnessTreeThree` with mode dimensions `2, 2, 2`
and rank-`2` Givens rotations at all leaves and internal transfer nodes. -/
private noncomputable def witnessHTBasisThree :
    HTBasisTree (fun _ : Fin 3 ↦ 2) witnessRankTreeThree :=
  .node
    (.node (.leaf Matrix.givensFinTwo) (.leaf Matrix.givensFinTwo) givensTransferMat)
    (.leaf Matrix.givensFinTwo)
    givensTransferMat

private theorem isOrthonormal_witnessHTBasisThree : witnessHTBasisThree.IsOrthonormal :=
  ⟨⟨Matrix.isOrthonormalCols_givensFinTwo, Matrix.isOrthonormalCols_givensFinTwo,
      isOrthonormalCols_givensTransferMat⟩,
    Matrix.isOrthonormalCols_givensFinTwo, isOrthonormalCols_givensTransferMat⟩

private theorem isOrthonormalCols_basisMat_witnessHTBasisThree :
    witnessHTBasisThree.basisMat.IsOrthonormalCols :=
  HTBasisTree.isOrthonormalCols_basisMat isOrthonormal_witnessHTBasisThree

private theorem witnessHTBasisThree_offDiag_ne_zero :
    witnessHTBasisThree.basisMat ((0, 0), 0) 1 ≠ 0 := by
  rw [witnessHTBasisThree, HTBasisTree.basisMat_node, HTBasisTree.basisMat_node,
    HTBasisTree.basisMat_leaf]
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, givensTransferMat, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Matrix.givensFinTwo_def, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  norm_num

/-- Non-orthonormal `HTBasisTree` on `witnessTreeThree` obtained by scaling leaf `0` by `2`. -/
private noncomputable def witnessNonOrthoHTBasisThree :
    HTBasisTree (fun _ : Fin 3 ↦ 2) witnessRankTreeThree :=
  .node
    (.node (.leaf ((2 : ℝ) • Matrix.givensFinTwo)) (.leaf Matrix.givensFinTwo) givensTransferMat)
    (.leaf Matrix.givensFinTwo)
    givensTransferMat

private theorem not_isOrthonormal_witnessNonOrthoHTBasisThree :
    ¬ witnessNonOrthoHTBasisThree.IsOrthonormal := by
  intro h
  have h0 : ((2 : ℝ) • Matrix.givensFinTwo).IsOrthonormalCols := by
    simpa [witnessNonOrthoHTBasisThree] using h.1.1
  have hdiag := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp h0) 0) 0
  have h1 := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp
    Matrix.isOrthonormalCols_givensFinTwo) 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq] at hdiag h1
  have hsum : (∑ x : Fin 2, (2 * Matrix.givensFinTwo x 0) * (2 * Matrix.givensFinTwo x 0)) =
      4 * ∑ x : Fin 2, Matrix.givensFinTwo x 0 * Matrix.givensFinTwo x 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum, h1] at hdiag
  norm_num at hdiag

private theorem basisMat_witnessNonOrthoHTBasisThree_eq :
    witnessNonOrthoHTBasisThree.basisMat = (2 : ℝ) • witnessHTBasisThree.basisMat := by
  rw [witnessNonOrthoHTBasisThree, witnessHTBasisThree]
  simp only [HTBasisTree.basisMat_node, HTBasisTree.basisMat_leaf, Matrix.smul_kronecker,
    Matrix.smul_mul]

private theorem not_isOrthonormalCols_basisMat_witnessNonOrthoHTBasisThree :
    ¬ witnessNonOrthoHTBasisThree.basisMat.IsOrthonormalCols := by
  rw [basisMat_witnessNonOrthoHTBasisThree_eq, Matrix.isOrthonormalCols_iff]
  intro h
  have h0 := congr_fun (congr_fun h 0) 0
  have h1 := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp
    isOrthonormalCols_basisMat_witnessHTBasisThree) 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq] at h0 h1
  have hsum : (∑ x, (2 * witnessHTBasisThree.basisMat x 0) *
      (2 * witnessHTBasisThree.basisMat x 0)) =
      4 * ∑ x, witnessHTBasisThree.basisMat x 0 * witnessHTBasisThree.basisMat x 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum, h1] at h0
  norm_num at h0

/-- Combined positive and negative non-vacuity witnesses for `HTBasisTree.IsOrthonormal`. -/
private theorem exists_htBasisTree_witnesses :
    (∃ (B : HTBasisTree (fun _ : Fin 3 ↦ 2) witnessRankTreeThree),
      B.IsOrthonormal ∧ B.basisMat.IsOrthonormalCols ∧ B.basisMat ((0, 0), 0) 1 ≠ 0) ∧
    (∃ (B : HTBasisTree (fun _ : Fin 3 ↦ 2) witnessRankTreeThree),
      ¬ B.IsOrthonormal ∧ ¬ B.basisMat.IsOrthonormalCols) :=
  ⟨⟨witnessHTBasisThree, isOrthonormal_witnessHTBasisThree,
      isOrthonormalCols_basisMat_witnessHTBasisThree, witnessHTBasisThree_offDiag_ne_zero⟩,
    ⟨witnessNonOrthoHTBasisThree, not_isOrthonormal_witnessNonOrthoHTBasisThree,
      not_isOrthonormalCols_basisMat_witnessNonOrthoHTBasisThree⟩⟩

end Witnesses

end PaperLib.HierarchicalTucker
