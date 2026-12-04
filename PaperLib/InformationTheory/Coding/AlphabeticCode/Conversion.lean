module

public import PaperLib.InformationTheory.Coding.AlphabeticCode.Basic
public import PaperLib.InformationTheory.Coding.AlphabeticCode.BinarySearchTree

/-!
# Canonical Conversion from Alphabetic Leaf Trees to Binary Search Trees

Canonical structural conversion `leafTreeToBST` from full binary leaf trees over `Fin (n + 1)`
to binary search trees `BinaryTree (Fin n)`, internal key level reduction under dummy-leaf
pruning (`internalLevel_leafTreeToBST_prune_le`), constructive conversion `orderPreservingToBST` of
arbitrary binary alphabetic codes on `Fin (2 * n + 1)` into binary search trees with cost
reduction `bstCost_orderPreservingToBST_le`, and non-vacuity and sharpness witnesses for
`n = 0, 1, 3`, all inside `namespace PaperLib.InformationTheory`.

## Main declarations

- `PaperLib.InformationTheory.leafTreeToBSTAux`, `PaperLib.InformationTheory.leafTreeToBST`,
  `PaperLib.InformationTheory.leafTreeToBST_def`, `PaperLib.InformationTheory.leafTreeToBST_leaf`,
  `PaperLib.InformationTheory.inorder_leafTreeToBST`,
  `PaperLib.InformationTheory.isBinarySearchTree_leafTreeToBST`,
  `PaperLib.InformationTheory.leafDepths_leafTreeToBST`,
  `PaperLib.InformationTheory.leafDepth_leafTreeToBST`.
- `PaperLib.InformationTheory.internalLevel_leafTreeToBST_prune_le`.
- `PaperLib.InformationTheory.orderPreservingToBST`,
  `PaperLib.InformationTheory.orderPreservingToBST_def`,
  `PaperLib.InformationTheory.orderPreservingToBST_zero`,
  `PaperLib.InformationTheory.inorder_orderPreservingToBST`,
  `PaperLib.InformationTheory.isBinarySearchTree_orderPreservingToBST`,
  `PaperLib.InformationTheory.bstCost_orderPreservingToBST_le`,
  `PaperLib.InformationTheory.exists_bst_le_orderPreservingCode`.
- Non-vacuity and sharpness benchmarks:
  `PaperLib.InformationTheory.orderPreservingToBST_fin_zero_eq`,
  `PaperLib.InformationTheory.exists_fin_one_orderPreservingToBST_eq`,
  `PaperLib.InformationTheory.exists_fin_three_orderPreservingToBST_strict`.

## References

- R. De Prisco and A. De Santis, *On binary search trees*, Information Processing Letters 45
  (1993), 249–253.
- R. Bruno, R. De Prisco, A. De Santis, and U. Vaccaro, *Bounds and Algorithms for Alphabetic
  Codes and Binary Search Trees*, IEEE Transactions on Information Theory (2024), DOI
  10.1109/tit.2024.3428699.
-/

public section

open scoped BigOperators ENNReal

namespace PaperLib.InformationTheory

open _root_.InformationTheory

open PaperLib.BinaryTree

/-! ### Canonical conversion from gap-frontier leaf trees to binary search trees -/

section FullTreeToBST

/-- Recursively converts a `LeafBinaryTree (Fin (n + 1))` whose left-to-right leaf frontier
represents a contiguous gap interval `[a, b]` (`0 ≤ a ≤ b ≤ n`) into a `BinaryTree (Fin n)`
by placing key `a + l.numLeaves - 1` at each internal split `node l r`. Returns `BinaryTree.nil`
on leaves or if `a + l.numLeaves - 1 ≥ n`. -/
@[expose] def leafTreeToBSTAux (n a : ℕ) : LeafBinaryTree (Fin (n + 1)) → BinaryTree (Fin n)
  | .leaf _ => BinaryTree.nil
  | .node l r =>
    if h : a + LeafBinaryTree.numLeaves l - 1 < n then
      BinaryTree.node ⟨a + LeafBinaryTree.numLeaves l - 1, h⟩
        (leafTreeToBSTAux n a l) (leafTreeToBSTAux n (a + LeafBinaryTree.numLeaves l) r)
    else
      BinaryTree.nil

/-- Leaf evaluation of `leafTreeToBSTAux`. -/
@[simp, grind =]
lemma leafTreeToBSTAux_leaf (n a : ℕ) (j : Fin (n + 1)) :
    leafTreeToBSTAux n a (LeafBinaryTree.leaf j) = BinaryTree.nil := rfl

/-- Node evaluation of `leafTreeToBSTAux` when `a + l.numLeaves - 1 < n`. -/
lemma leafTreeToBSTAux_node_of_lt {n a : ℕ} (l r : LeafBinaryTree (Fin (n + 1)))
    (h : a + LeafBinaryTree.numLeaves l - 1 < n) :
    leafTreeToBSTAux n a (LeafBinaryTree.node l r) =
      BinaryTree.node ⟨a + LeafBinaryTree.numLeaves l - 1, h⟩
        (leafTreeToBSTAux n a l) (leafTreeToBSTAux n (a + LeafBinaryTree.numLeaves l) r) := by
  simp [leafTreeToBSTAux, h]

/-- When `n = 0`, `leafTreeToBSTAux 0 a t` is always `BinaryTree.nil`. -/
@[simp]
lemma leafTreeToBSTAux_zero (a : ℕ) (t : LeafBinaryTree (Fin 1)) :
    leafTreeToBSTAux 0 a t = BinaryTree.nil := by
  cases t with
  | leaf j => rfl
  | node l r => simp [leafTreeToBSTAux]

/-- Canonical conversion of a full binary leaf tree on `n + 1` ordered gaps into a binary search
tree on `n` keys. -/
@[expose] def leafTreeToBST {n : ℕ} (t : LeafBinaryTree (Fin (n + 1))) : BinaryTree (Fin n) :=
  leafTreeToBSTAux n 0 t

/-- Definitional unfolding of `leafTreeToBST`. -/
lemma leafTreeToBST_def {n : ℕ} (t : LeafBinaryTree (Fin (n + 1))) :
    leafTreeToBST t = leafTreeToBSTAux n 0 t := rfl

/-- On a single leaf, `leafTreeToBST` returns `BinaryTree.nil`. -/
@[simp, grind =]
lemma leafTreeToBST_leaf {n : ℕ} (j : Fin (n + 1)) :
    leafTreeToBST (LeafBinaryTree.leaf j) = BinaryTree.nil := rfl

/-- On `n = 0`, `leafTreeToBST` always returns `BinaryTree.nil`. -/
@[simp]
lemma leafTreeToBST_zero (t : LeafBinaryTree (Fin 1)) :
    leafTreeToBST t = BinaryTree.nil :=
  leafTreeToBSTAux_zero 0 t

private lemma slice_finRange_append {m a k b : ℕ} (hak : a ≤ k) (hkb : k ≤ b) :
    ((List.finRange m).take k).drop a ++ ((List.finRange m).take b).drop k =
      ((List.finRange m).take b).drop a := by
  rw [← List.take_append_drop (k - a) (((List.finRange m).take b).drop a),
    List.take_drop, List.drop_drop, List.take_take,
    show a + (k - a) = k by omega, Nat.min_eq_left hkb]

private lemma mem_finRange_slice_iff {m a b : ℕ} (hb : b ≤ m) (i : Fin m) :
    i ∈ ((List.finRange m).take b).drop a ↔ a ≤ i.1 ∧ i.1 < b := by
  have hlen : (((List.finRange m).take b).drop a).length = b - a := by
    simp [Nat.min_eq_left hb]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    have hidx' : idx < b - a := hlen ▸ hidx
    simp only [List.getElem_drop, List.getElem_take, List.getElem_finRange, Fin.val_cast]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨i.1 - a, by rw [hlen]; omega, ?_⟩
    ext
    simp only [List.getElem_drop, List.getElem_take, List.getElem_finRange, Fin.val_cast]
    omega

private lemma slice_finRange_singleton {m k : ℕ} (hk : k < m) :
    ((List.finRange m).take (k + 1)).drop k = [⟨k, hk⟩] := by
  have hlen : (((List.finRange m).take (k + 1)).drop k).length = 1 := by
    simp [Nat.min_eq_left (by omega : k + 1 ≤ m)]
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
  have h0 : (((List.finRange m).take (k + 1)).drop k)[0]'(by rw [hlen]; omega) = x := by simp [hx]
  have hval : x = ⟨k, hk⟩ := by rw [← h0]; ext; simp
  rwa [hval] at hx

private lemma slice_split_of_append {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    {l r : LeafBinaryTree (Fin (n + 1))}
    (hU : l.leaves ++ r.leaves = ((List.finRange (n + 1)).take (b + 1)).drop a) :
    let m := a + LeafBinaryTree.numLeaves l - 1
    a ≤ m ∧ m < b ∧ m + 1 = a + LeafBinaryTree.numLeaves l ∧ m < n ∧
      l.leaves = ((List.finRange (n + 1)).take (m + 1)).drop a ∧
      r.leaves = ((List.finRange (n + 1)).take (b + 1)).drop (m + 1) := by
  have hlen : LeafBinaryTree.numLeaves l + LeafBinaryTree.numLeaves r = b + 1 - a := by
    have h := congrArg List.length hU
    rw [List.length_append, LeafBinaryTree.length_leaves, LeafBinaryTree.length_leaves,
      List.length_drop, List.length_take, List.length_finRange,
      Nat.min_eq_left (by omega : b + 1 ≤ n + 1)] at h
    exact h
  have hl_pos := LeafBinaryTree.numLeaves_pos l; have hr_pos := LeafBinaryTree.numLeaves_pos r
  have hm_lt : a + LeafBinaryTree.numLeaves l - 1 < b := by omega
  have hm_eq : a + LeafBinaryTree.numLeaves l - 1 + 1 = a + LeafBinaryTree.numLeaves l := by omega
  have hl_eq :
      l.leaves = ((List.finRange (n + 1)).take (a + LeafBinaryTree.numLeaves l)).drop a := by
    have htake := congrArg (List.take l.leaves.length) hU
    rwa [List.take_left, List.take_drop, List.take_take,
      Nat.min_eq_left (by rw [LeafBinaryTree.length_leaves l]; omega),
      LeafBinaryTree.length_leaves l] at htake
  have hr_eq :
      r.leaves = ((List.finRange (n + 1)).take (b + 1)).drop (a + LeafBinaryTree.numLeaves l) := by
    have hdrop := congrArg (List.drop l.leaves.length) hU
    rwa [List.drop_left, List.drop_drop, LeafBinaryTree.length_leaves l] at hdrop
  refine ⟨by omega, hm_lt, hm_eq, by omega, by simpa [hm_eq] using hl_eq,
    by simpa [hm_eq] using hr_eq⟩

/-- For any gap slice `U` with `U.leaves = ((List.finRange (n + 1)).take (b + 1)).drop a`
(`a ≤ b ≤ n`), the converted tree `leafTreeToBSTAux n a U` has in-order traversal
`((List.finRange n).take b).drop a`. -/
theorem inorder_leafTreeToBSTAux_of_slice {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    ∀ U : LeafBinaryTree (Fin (n + 1)),
      U.leaves = ((List.finRange (n + 1)).take (b + 1)).drop a →
      (inorder (leafTreeToBSTAux n a U)) = ((List.finRange n).take b).drop a
  | .leaf j, hU => by
    have hlen : 1 = b + 1 - a := by
      have h := congrArg List.length hU
      simpa [Nat.min_eq_left (by omega : b + 1 ≤ n + 1)] using h
    have hba : b = a := by omega
    subst hba; simp
  | .node l r, hU => by
    rw [LeafBinaryTree.leaves_node] at hU
    obtain ⟨ham, hmb, hm1, hmn, hl, hr⟩ := slice_split_of_append hab hb hU
    let m := a + LeafBinaryTree.numLeaves l - 1
    have ihl := inorder_leafTreeToBSTAux_of_slice ham (hmb.le.trans hb) l hl
    have ihr := inorder_leafTreeToBSTAux_of_slice (hm1 ▸ hmb) hb r hr
    have ihr' : (inorder (leafTreeToBSTAux n (a + LeafBinaryTree.numLeaves l) r)) =
        ((List.finRange n).take b).drop (m + 1) := by rw [← hm1]; exact ihr
    rw [leafTreeToBSTAux_node_of_lt l r hmn, inorder_node, ihl, ihr',
      ← slice_finRange_singleton hmn, slice_finRange_append ham (Nat.le_succ m),
      slice_finRange_append (ham.trans (Nat.le_succ m)) hmb]

/-- For any gap slice `U` with `U.leaves = ((List.finRange (n + 1)).take (b + 1)).drop a`
(`a ≤ b ≤ n`), `internalLevel?` of `leafTreeToBSTAux n a U` is defined (`isSome`) exactly on
keys `i : Fin n` with `a ≤ i.1 < b`. -/
theorem internalLevel?_isSome_leafTreeToBSTAux_of_slice {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    {U : LeafBinaryTree (Fin (n + 1))}
    (hU : U.leaves = ((List.finRange (n + 1)).take (b + 1)).drop a) (i : Fin n) :
    (internalLevel? (leafTreeToBSTAux n a U) i).isSome ↔ a ≤ i.1 ∧ i.1 < b := by
  rw [internalLevel?_isSome_iff, inorder_leafTreeToBSTAux_of_slice hab hb U hU,
    mem_finRange_slice_iff hb]

/-- For any gap slice `U` with `U.leaves = ((List.finRange (n + 1)).take (b + 1)).drop a`
(`a ≤ b ≤ n`), the external leaf depths of `leafTreeToBSTAux n a U` match the leaf path lengths
of `U` in left-to-right order. -/
theorem leafDepths_leafTreeToBSTAux_of_slice {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    ∀ U : LeafBinaryTree (Fin (n + 1)),
      U.leaves = ((List.finRange (n + 1)).take (b + 1)).drop a →
      (leafDepths (leafTreeToBSTAux n a U)) = U.leaves.map (fun j ↦ (U.toCode j).length)
  | .leaf j, hU => by simp
  | .node l r, hU => by
    have hnd : (LeafBinaryTree.node l r).leaves.Nodup :=
      hU ▸ ((List.nodup_finRange (n + 1)).take).drop
    have hU' := hU; rw [LeafBinaryTree.leaves_node] at hU'
    obtain ⟨ham, hmb, hm1, hmn, hl, hr⟩ := slice_split_of_append hab hb hU'
    have ihl := leafDepths_leafTreeToBSTAux_of_slice ham (hmb.le.trans hb) l hl
    have ihr := leafDepths_leafTreeToBSTAux_of_slice (hm1 ▸ hmb) hb r hr
    have ihr' : (leafDepths (leafTreeToBSTAux n (a + LeafBinaryTree.numLeaves l) r)) =
        r.leaves.map (fun j ↦ (r.toCode j).length) := by rw [← hm1]; exact ihr
    rw [leafTreeToBSTAux_node_of_lt l r hmn, leafDepths_node, ihl, ihr',
      LeafBinaryTree.leaves_node, List.map_append, List.map_map, List.map_map]
    congr 1
    · refine List.map_congr_left fun x hx ↦ ?_; simp [LeafBinaryTree.toCode_node_of_mem_left hnd hx]
    · refine List.map_congr_left fun x hx ↦ ?_
      simp [LeafBinaryTree.toCode_node_of_mem_right hnd hx]

/-- When `t.leaves = List.finRange (n + 1)`, the converted tree `leafTreeToBST t` has
in-order traversal `List.finRange n`. -/
theorem inorder_leafTreeToBST {n : ℕ} {t : LeafBinaryTree (Fin (n + 1))}
    (ht : t.leaves = List.finRange (n + 1)) :
    (inorder (leafTreeToBST t)) = List.finRange n := by
  have ht' : t.leaves = ((List.finRange (n + 1)).take (n + 1)).drop 0 := by
    simpa [List.take_of_length_le, List.drop_zero] using ht
  have h := inorder_leafTreeToBSTAux_of_slice (Nat.zero_le n) le_rfl t ht'
  simpa [leafTreeToBST_def, List.take_of_length_le] using h

/-- When `t.leaves = List.finRange (n + 1)`, `leafTreeToBST t` satisfies
`BinaryTree.IsBinarySearchTree`. -/
theorem isBinarySearchTree_leafTreeToBST {n : ℕ} {t : LeafBinaryTree (Fin (n + 1))}
    (ht : t.leaves = List.finRange (n + 1)) :
    IsBinarySearchTree (leafTreeToBST t) :=
  isBinarySearchTree_of_inorder_finRange (inorder_leafTreeToBST ht)

/-- When `t.leaves = List.finRange (n + 1)`, `(leafTreeToBST t).leafDepths` equals
`(List.finRange (n + 1)).map (fun j ↦ (t.toCode j).length)`. -/
theorem leafDepths_leafTreeToBST {n : ℕ} {t : LeafBinaryTree (Fin (n + 1))}
    (ht : t.leaves = List.finRange (n + 1)) :
    (leafDepths (leafTreeToBST t)) = (List.finRange (n + 1)).map (fun j ↦ (t.toCode j).length) := by
  have ht' : t.leaves = ((List.finRange (n + 1)).take (n + 1)).drop 0 := by
    simpa [List.take_of_length_le, List.drop_zero] using ht
  rw [leafTreeToBST_def, leafDepths_leafTreeToBSTAux_of_slice (Nat.zero_le n) le_rfl t ht', ht]

/-- When `t.leaves = List.finRange (n + 1)`, every external leaf `j : Fin (n + 1)` has depth
`(leafTreeToBST t).leafDepth j = (t.toCode j).length`. -/
theorem leafDepth_leafTreeToBST {n : ℕ} {t : LeafBinaryTree (Fin (n + 1))}
    (ht : t.leaves = List.finRange (n + 1)) (j : Fin (n + 1)) :
    leafDepth (leafTreeToBST t) j = (t.toCode j).length := by
  rw [leafDepth_def, leafDepths_leafTreeToBST ht, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_map, List.getElem_finRange,
    Option.getD_some]
  rfl

end FullTreeToBST

/-! ### Internal key level reduction under dummy-leaf pruning -/

section PruningLevelReduction

private lemma getElem_altSlice {m : ℕ} (hm : 0 < m) {p q k : ℕ} (hk : p + k < q)
    (hq : q ≤ 2 * m - 1) :
    (((altFrontier m).take q).drop p)[k]'(by
      simp [length_altFrontier, Nat.min_eq_left hq]; omega) =
      (altSumEquiv m hm).symm ⟨p + k, by omega⟩ := by
  simp only [List.getElem_drop, List.getElem_take, altFrontier_pos hm, List.getElem_map,
    List.getElem_finRange, Fin.cast_mk]

private lemma mem_altSlice_iff {n p q : ℕ} (hq : q ≤ 2 * n + 1) (x : Fin (n + 1) ⊕ Fin n) :
    x ∈ ((altFrontier (n + 1)).take q).drop p ↔
      p ≤ (altSumEquiv (n + 1) (Nat.succ_pos n) x).1 ∧
        (altSumEquiv (n + 1) (Nat.succ_pos n) x).1 < q := by
  have hm := Nat.succ_pos n
  have hlen : (((altFrontier (n + 1)).take q).drop p).length = q - p := by
    rw [List.length_drop, List.length_take, length_altFrontier,
      Nat.min_eq_left (by omega : q ≤ 2 * (n + 1) - 1)]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    have hidx' : idx < q - p := hlen ▸ hidx
    rw [getElem_altSlice hm (by omega) (by omega), Equiv.apply_symm_apply]; dsimp; omega
  · rintro ⟨h1, h2⟩
    refine ⟨(altSumEquiv (n + 1) hm x).1 - p, by rw [hlen]; omega, ?_⟩
    rw [getElem_altSlice hm (by omega) (by omega),
      show (⟨p + ((altSumEquiv (n + 1) hm x).1 - p), by omega⟩ : Fin (2 * (n + 1) - 1)) =
        altSumEquiv (n + 1) hm x from Fin.ext (by dsimp; omega),
      (altSumEquiv (n + 1) hm).symm_apply_apply]

private lemma mem_altSlice_inl_iff {n p q : ℕ} (hq : q ≤ 2 * n + 1) (j : Fin (n + 1)) :
    (Sum.inl j : Fin (n + 1) ⊕ Fin n) ∈ ((altFrontier (n + 1)).take q).drop p ↔
      p ≤ 2 * j.1 ∧ 2 * j.1 < q := by
  rw [mem_altSlice_iff hq]
  have hval : (altSumEquiv (n + 1) (Nat.succ_pos n) (Sum.inl j)).1 = 2 * j.1 := by
    rw [altSumEquiv_inl]
  rw [hval]

private lemma mem_altSlice_inr_iff {n p q : ℕ} (hq : q ≤ 2 * n + 1) (i : Fin n) :
    (Sum.inr i : Fin (n + 1) ⊕ Fin n) ∈ ((altFrontier (n + 1)).take q).drop p ↔
      p ≤ 2 * i.1 + 1 ∧ 2 * i.1 + 1 < q := by
  rw [mem_altSlice_iff hq]
  have hval : (altSumEquiv (n + 1) (Nat.succ_pos n) (Sum.inr i)).1 = 2 * i.1 + 1 := by
    rw [altSumEquiv_inr]
  rw [hval]

private lemma eq_of_pairwise_lt_of_mem_iff {m : ℕ} {L₁ L₂ : List (Fin m)}
    (hnd₁ : L₁.Nodup) (hpw₁ : L₁.Pairwise (· < ·))
    (hnd₂ : L₂.Nodup) (hpw₂ : L₂.Pairwise (· < ·))
    (hmem : ∀ j : Fin m, j ∈ L₁ ↔ j ∈ L₂) : L₁ = L₂ := by
  have h1 := (List.toFinset_sort (· ≤ ·) hnd₁).mpr (hpw₁.imp fun h ↦ le_of_lt h)
  have h2 := (List.toFinset_sort (· ≤ ·) hnd₂).mpr (hpw₂.imp fun h ↦ le_of_lt h)
  have ht : L₁.toFinset = L₂.toFinset := by ext j; simpa using hmem j
  rw [← h1, ht, h2]

private lemma filterMap_inl_altSlice {n p q : ℕ} (hpq : p < q) (hq : q ≤ 2 * n + 1) :
    (((altFrontier (n + 1)).take q).drop p).filterMap (Sum.elim some fun _ ↦ none) =
      ((List.finRange (n + 1)).take ((q - 1) / 2 + 1)).drop ((p + 1) / 2) := by
  let f : Fin (n + 1) ⊕ Fin n → Option (Fin (n + 1)) := Sum.elim some fun _ ↦ none
  let L₁ := (((altFrontier (n + 1)).take q).drop p).filterMap f
  let L₂ := ((List.finRange (n + 1)).take ((q - 1) / 2 + 1)).drop ((p + 1) / 2)
  have hslice_nd : (((altFrontier (n + 1)).take q).drop p).Nodup :=
    ((nodup_altFrontier (n + 1)).take).drop
  have hslice_pw : (((altFrontier (n + 1)).take q).drop p).Pairwise altLt :=
    ((altFrontier_pairwise_altLt (n + 1)).take).drop
  have hnd₁ : L₁.Nodup := hslice_nd.filterMap fun a a' b ha hb ↦ by
    rcases a with i | j <;> rcases a' with i' | j'
    · cases ha; cases hb; rfl
    · cases hb
    · cases ha
    · cases ha
  have hpw₁ : L₁.Pairwise (· < ·) := by
    rw [List.pairwise_filterMap]
    refine hslice_pw.imp fun {a a'} haa' b hb b' hb' ↦ ?_
    rcases a with i | j <;> rcases a' with i' | j'
    · cases hb; cases hb'; simpa [altLt_def, Fin.val_fin_lt] using haa'
    · cases hb'
    · cases hb
    · cases hb
  have hnd₂ : L₂.Nodup := ((List.nodup_finRange (n + 1)).take).drop
  have hpw₂ : L₂.Pairwise (· < ·) :=
    (((List.pairwise_iff_getElem (R := (· < ·))).mpr fun i j hi hj hij ↦ by
      simp only [List.getElem_finRange, Fin.cast_mk, Fin.mk_lt_mk]; exact hij).take).drop
  refine eq_of_pairwise_lt_of_mem_iff hnd₁ hpw₁ hnd₂ hpw₂ fun j ↦ ?_
  have hL₁ : j ∈ L₁ ↔ Sum.inl j ∈ ((altFrontier (n + 1)).take q).drop p := by
    simp only [L₁, List.mem_filterMap, f]
    exact ⟨fun ⟨x, hx, hfx⟩ ↦ by rcases x with i | k <;> [cases hfx; cases hfx]; exact hx,
      fun hj ↦ ⟨Sum.inl j, hj, rfl⟩⟩
  change j ∈ L₁ ↔ j ∈ L₂
  rw [hL₁, mem_altSlice_inl_iff hq, mem_finRange_slice_iff (by omega : (q - 1) / 2 + 1 ≤ n + 1)]
  omega

private lemma leaves_prune_of_altSlice {n p q : ℕ} (hpq : p < q) (hq : q ≤ 2 * n + 1)
    {U : LeafBinaryTree (Fin (n + 1) ⊕ Fin n)} {U' : LeafBinaryTree (Fin (n + 1))}
    (hU : U.leaves = ((altFrontier (n + 1)).take q).drop p)
    (hU' : LeafBinaryTree.prune U = some U') :
    U'.leaves = ((List.finRange (n + 1)).take ((q - 1) / 2 + 1)).drop ((p + 1) / 2) := by
  simpa [LeafBinaryTree.leaves_prune hU', hU] using filterMap_inl_altSlice hpq hq

private lemma internalLevel_node_of_mem_left {n : ℕ} {a i : Fin n} {l r : BinaryTree (Fin n)}
    (hnodup : (inorder (BinaryTree.node a l r)).Nodup) (hx : i ∈ inorder l) :
    internalLevel (BinaryTree.node a l r) i = internalLevel l i + 1 := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((internalLevel?_isSome_iff l i).mpr hx)
  rw [internalLevel_def, internalLevel_def,
    internalLevel?_node_of_mem_left hnodup hx, hd]; rfl

private lemma internalLevel_node_of_mem_right {n : ℕ} {a i : Fin n} {l r : BinaryTree (Fin n)}
    (hnodup : (inorder (BinaryTree.node a l r)).Nodup) (hx : i ∈ inorder r) :
    internalLevel (BinaryTree.node a l r) i = internalLevel r i + 1 := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((internalLevel?_isSome_iff r i).mpr hx)
  rw [internalLevel_def, internalLevel_def,
    internalLevel?_node_of_mem_right hnodup hx, hd]; rfl

private lemma one_le_length_toCode_of_two_mem {α : Type*} [DecidableEq α]
    {t : LeafBinaryTree α} (ht : t.leaves.Nodup) {x y : α}
    (hx : x ∈ t.leaves) (hy : y ∈ t.leaves) (hxy : x ≠ y) : 1 ≤ (t.toCode x).length := by
  cases t with
  | leaf z =>
    simp only [LeafBinaryTree.leaves_leaf, List.mem_singleton] at hx hy
    exact False.elim (hxy (hx.trans hy.symm))
  | node l r =>
    rw [LeafBinaryTree.leaves_node, List.mem_append] at hx
    rcases hx with hxl | hxr
    · rw [LeafBinaryTree.toCode_node_of_mem_left ht hxl, List.length_cons]; omega
    · rw [LeafBinaryTree.toCode_node_of_mem_right ht hxr, List.length_cons]; omega

private lemma add_numLeaves_prune_altSlice {n p mid : ℕ} (hp : p < mid)
    (hm : mid ≤ 2 * n + 1) {L : LeafBinaryTree (Fin (n + 1) ⊕ Fin n)}
    {L' : LeafBinaryTree (Fin (n + 1))}
    (hL : L.leaves = ((altFrontier (n + 1)).take mid).drop p)
    (hL' : LeafBinaryTree.prune L = some L') :
    (p + 1) / 2 + LeafBinaryTree.numLeaves L' = (mid + 1) / 2 := by
  have hl1 := congrArg List.length (leaves_prune_of_altSlice hp hm hL hL')
  rw [LeafBinaryTree.length_leaves, List.length_drop, List.length_take, List.length_finRange,
    Nat.min_eq_left (by omega : (mid - 1) / 2 + 1 ≤ n + 1)] at hl1
  omega

private lemma internalLevel_prune_left_branch {n p mid q : ℕ} (i : Fin n)
    (hp : p ≤ 2 * i.1) (hLeft : 2 * i.1 + 2 < mid) (hmid_q : mid ≤ q) (hq : q ≤ 2 * n + 1)
    {L R : LeafBinaryTree (Fin (n + 1) ⊕ Fin n)} (hU_nd : (L.node R).leaves.Nodup)
    (hL : L.leaves = ((altFrontier (n + 1)).take mid).drop p)
    (hR : R.leaves = ((altFrontier (n + 1)).take q).drop mid)
    (hU : (L.node R).leaves = ((altFrontier (n + 1)).take q).drop p)
    {U' : LeafBinaryTree (Fin (n + 1))} (hprune : (LeafBinaryTree.prune (L.node R)) = some U')
    (ihL : ∀ L' : LeafBinaryTree (Fin (n + 1)), LeafBinaryTree.prune L = some L' →
      internalLevel (leafTreeToBSTAux n ((p + 1) / 2) L') i + 1 ≤
        (L.toCode (Sum.inr i)).length) :
    internalLevel (leafTreeToBSTAux n ((p + 1) / 2) U') i + 1 ≤
      ((L.node R).toCode (Sum.inr i)).length := by
  have hi_mem : Sum.inr i ∈ L.leaves :=
    hL ▸ (mem_altSlice_inr_iff (by omega) i).mpr ⟨by omega, by omega⟩
  have hcast_mem : Sum.inl i.castSucc ∈ L.leaves :=
    hL ▸ (mem_altSlice_inl_iff (by omega) i.castSucc).mpr ⟨by simpa using hp, by simp; omega⟩
  obtain ⟨L', hL_prune⟩ :=
    Option.isSome_iff_exists.mp ((LeafBinaryTree.isSome_prune_iff L).mpr ⟨_, hcast_mem⟩)
  have ih := ihL L' hL_prune
  rw [LeafBinaryTree.toCode_node_of_mem_left hU_nd hi_mem, List.length_cons]
  rw [LeafBinaryTree.prune_node, hL_prune] at hprune
  cases hR_prune : LeafBinaryTree.prune R with
  | none => simp only [hR_prune, Option.some.injEq] at hprune; subst hprune; omega
  | some R' =>
    simp only [hR_prune, Option.some.injEq] at hprune; subst hprune
    have hL'_leaves := leaves_prune_of_altSlice (by omega) (by omega) hL hL_prune
    have hL'_len := add_numLeaves_prune_altSlice (by omega) (by omega) hL hL_prune
    have hR_real : (mid + 1) / 2 ≤ (q - 1) / 2 := by
      obtain ⟨j, hj⟩ := (LeafBinaryTree.isSome_prune_iff R).mp (by rw [hR_prune]; simp)
      rw [hR, mem_altSlice_inl_iff hq] at hj; omega
    have hsplit_lt : (p + 1) / 2 + LeafBinaryTree.numLeaves L' - 1 < n := by omega
    have hU'_leaves := leaves_prune_of_altSlice (by omega) hq hU
      (by rw [LeafBinaryTree.prune_node, hL_prune, hR_prune])
    have hi_TL : i ∈ (inorder (leafTreeToBSTAux n ((p + 1) / 2) L')) := by
      rw [inorder_leafTreeToBSTAux_of_slice (by omega) (by omega) L' hL'_leaves,
        mem_finRange_slice_iff (by omega)]; omega
    have hT_nd : (inorder (leafTreeToBSTAux n ((p + 1) / 2) (L'.node R'))).Nodup := by
      rw [inorder_leafTreeToBSTAux_of_slice (by omega) (by omega) _ hU'_leaves]
      exact ((List.nodup_finRange n).take).drop
    rw [leafTreeToBSTAux_node_of_lt L' R' hsplit_lt] at hT_nd ⊢
    rw [internalLevel_node_of_mem_left hT_nd hi_TL]; omega

private lemma internalLevel_prune_right_branch {n p mid q : ℕ} (i : Fin n)
    (hRight : mid ≤ 2 * i.1) (hq_gt : 2 * i.1 + 2 < q) (hq : q ≤ 2 * n + 1) (hp_mid : p < mid)
    {L R : LeafBinaryTree (Fin (n + 1) ⊕ Fin n)} (hU_nd : (L.node R).leaves.Nodup)
    (hL : L.leaves = ((altFrontier (n + 1)).take mid).drop p)
    (hR : R.leaves = ((altFrontier (n + 1)).take q).drop mid)
    (hU : (L.node R).leaves = ((altFrontier (n + 1)).take q).drop p)
    {U' : LeafBinaryTree (Fin (n + 1))} (hprune : (LeafBinaryTree.prune (L.node R)) = some U')
    (ihR : ∀ R' : LeafBinaryTree (Fin (n + 1)), LeafBinaryTree.prune R = some R' →
      internalLevel (leafTreeToBSTAux n ((mid + 1) / 2) R') i + 1 ≤
        (R.toCode (Sum.inr i)).length) :
    internalLevel (leafTreeToBSTAux n ((p + 1) / 2) U') i + 1 ≤
      ((L.node R).toCode (Sum.inr i)).length := by
  have hi_mem : Sum.inr i ∈ R.leaves := hR ▸ (mem_altSlice_inr_iff hq i).mpr ⟨by omega, by omega⟩
  have hsucc_mem : Sum.inl i.succ ∈ R.leaves :=
    hR ▸ (mem_altSlice_inl_iff hq i.succ).mpr ⟨by simp; omega, by simp; omega⟩
  obtain ⟨R', hR_prune⟩ :=
    Option.isSome_iff_exists.mp ((LeafBinaryTree.isSome_prune_iff R).mpr ⟨_, hsucc_mem⟩)
  have ih := ihR R' hR_prune
  rw [LeafBinaryTree.toCode_node_of_mem_right hU_nd hi_mem, List.length_cons]
  rw [LeafBinaryTree.prune_node, hR_prune] at hprune
  cases hL_prune : LeafBinaryTree.prune L with
  | none =>
    simp only [hL_prune, Option.some.injEq] at hprune; subst hprune
    have hL_nodummy := (LeafBinaryTree.prune_eq_none_iff L).mp hL_prune
    have hlen_l : L.leaves.length = mid - p := by
      rw [hL, List.length_drop, List.length_take, length_altFrontier,
        Nat.min_eq_left (by omega : mid ≤ 2 * (n + 1) - 1)]
    have hL_len1 : L.leaves.length = 1 := by
      by_contra hne1
      exact hL_nodummy ⟨(p + 1) / 2, by omega⟩
        (hL ▸ (mem_altSlice_inl_iff (by omega) ⟨(p + 1) / 2, by omega⟩).mpr
          ⟨by dsimp; omega, by dsimp; omega⟩)
    have hp_odd : p % 2 = 1 := by
      by_contra hne
      exact hL_nodummy ⟨p / 2, by omega⟩
        (hL ▸ (mem_altSlice_inl_iff (by omega) ⟨p / 2, by omega⟩).mpr
          ⟨by dsimp; omega, by dsimp; omega⟩)
    rw [show (p + 1) / 2 = (mid + 1) / 2 by omega]; omega
  | some L' =>
    simp only [hL_prune, Option.some.injEq] at hprune; subst hprune
    have hR'_leaves := leaves_prune_of_altSlice (by omega) hq hR hR_prune
    have hL'_len := add_numLeaves_prune_altSlice hp_mid (by omega) hL hL_prune
    have hsplit_lt : (p + 1) / 2 + LeafBinaryTree.numLeaves L' - 1 < n := by omega
    have hU'_leaves := leaves_prune_of_altSlice (by omega) hq hU
      (by rw [LeafBinaryTree.prune_node, hL_prune, hR_prune])
    have hi_TR : i ∈ (inorder (leafTreeToBSTAux n ((mid + 1) / 2) R')) := by
      rw [inorder_leafTreeToBSTAux_of_slice (by omega) (by omega) R' hR'_leaves,
        mem_finRange_slice_iff (by omega)]; omega
    have hT_nd : (inorder (leafTreeToBSTAux n ((p + 1) / 2) (L'.node R'))).Nodup := by
      rw [inorder_leafTreeToBSTAux_of_slice (by omega) (by omega) _ hU'_leaves]
      exact ((List.nodup_finRange n).take).drop
    have hTR_arg : leafTreeToBSTAux n ((p + 1) / 2 + LeafBinaryTree.numLeaves L') R' =
        leafTreeToBSTAux n ((mid + 1) / 2) R' := by rw [hL'_len]
    rw [leafTreeToBSTAux_node_of_lt L' R' hsplit_lt] at hT_nd ⊢
    rw [internalLevel_node_of_mem_right hT_nd (hTR_arg.symm ▸ hi_TR), hTR_arg]; omega

private lemma internalLevel_leafTreeToBSTAux_prune_le_slice {n : ℕ} (i : Fin n) :
    ∀ (U : LeafBinaryTree (Fin (n + 1) ⊕ Fin n)) (p q : ℕ),
      p < q → q ≤ 2 * n + 1 → p ≤ 2 * i.1 → 2 * i.1 + 2 < q →
      U.leaves = ((altFrontier (n + 1)).take q).drop p →
      ∀ U' : LeafBinaryTree (Fin (n + 1)), LeafBinaryTree.prune U = some U' →
        internalLevel (leafTreeToBSTAux n ((p + 1) / 2) U') i + 1 ≤
          (U.toCode (Sum.inr i)).length
  | .leaf x, p, q, hpq, hq, hp_le, hq_gt, hU, _, _ => by
    have hlen : 1 = q - p := by
      have h := congrArg List.length hU
      rwa [LeafBinaryTree.leaves_leaf, List.length_singleton, List.length_drop, List.length_take,
        length_altFrontier, Nat.min_eq_left (by omega : q ≤ 2 * (n + 1) - 1)] at h
    omega
  | .node L R, p, q, hpq, hq, hp_le, hq_gt, hU, U', hprune => by
    let mid := p + L.leaves.length
    have hLlen : L.leaves.length + R.leaves.length = q - p := by
      have h := congrArg List.length hU
      rwa [LeafBinaryTree.leaves_node, List.length_append, List.length_drop, List.length_take,
        length_altFrontier, Nat.min_eq_left (by omega : q ≤ 2 * (n + 1) - 1)] at h
    have hLpos := LeafBinaryTree.length_leaves_pos L
    have hRpos := LeafBinaryTree.length_leaves_pos R
    have hpmid : p < mid := by omega
    have hmidq : mid < q := by omega
    have hmid_le : mid ≤ 2 * n + 1 := by omega
    have hL_slice : L.leaves = ((altFrontier (n + 1)).take mid).drop p := by
      rw [show L.leaves = (L.leaves ++ R.leaves).take L.leaves.length by simp,
        ← LeafBinaryTree.leaves_node, hU, List.take_drop, List.take_take,
        Nat.min_eq_left (by omega)]
    have hR_slice : R.leaves = ((altFrontier (n + 1)).take q).drop mid := by
      rw [show R.leaves = (L.leaves ++ R.leaves).drop L.leaves.length by simp,
        ← LeafBinaryTree.leaves_node, hU, List.drop_drop]
    have hU_nd : (LeafBinaryTree.node L R).leaves.Nodup := by
      rw [hU]; exact ((nodup_altFrontier (n + 1)).take).drop
    by_cases hLeft : 2 * i.1 + 2 < mid
    · exact internalLevel_prune_left_branch i hp_le hLeft hmidq.le hq hU_nd hL_slice hR_slice
        hU hprune
        (internalLevel_leafTreeToBSTAux_prune_le_slice i L p mid hpmid hmid_le hp_le hLeft hL_slice)
    · by_cases hRight : mid ≤ 2 * i.1
      · exact internalLevel_prune_right_branch i hRight hq_gt hq hpmid hU_nd hL_slice hR_slice hU
          hprune (internalLevel_leafTreeToBSTAux_prune_le_slice i R mid q hmidq hq hRight hq_gt
            hR_slice)
      · have hL_nd : L.leaves.Nodup := by rw [hL_slice]; exact ((nodup_altFrontier _).take).drop
        have hR_nd : R.leaves.Nodup := by rw [hR_slice]; exact ((nodup_altFrontier _).take).drop
        have hmid_cases : mid = 2 * i.1 + 1 ∨ mid = 2 * i.1 + 2 := by omega
        have hcast_mem : Sum.inl i.castSucc ∈ L.leaves :=
          hL_slice ▸ (mem_altSlice_inl_iff hmid_le i.castSucc).mpr ⟨by simpa using hp_le,
            by simp; omega⟩
        have hsucc_mem : Sum.inl i.succ ∈ R.leaves :=
          hR_slice ▸ (mem_altSlice_inl_iff hq i.succ).mpr ⟨by simp; omega, by simp; omega⟩
        obtain ⟨L', hL_prune⟩ :=
          Option.isSome_iff_exists.mp ((LeafBinaryTree.isSome_prune_iff L).mpr ⟨_, hcast_mem⟩)
        obtain ⟨R', hR_prune⟩ :=
          Option.isSome_iff_exists.mp ((LeafBinaryTree.isSome_prune_iff R).mpr ⟨_, hsucc_mem⟩)
        rw [LeafBinaryTree.prune_node, hL_prune, hR_prune, Option.some.injEq] at hprune
        subst hprune
        have hL'_len := add_numLeaves_prune_altSlice hpmid hmid_le hL_slice hL_prune
        have hL'_len_i : (p + 1) / 2 + LeafBinaryTree.numLeaves L' = i.1 + 1 := by omega
        have hsplit_lt : (p + 1) / 2 + LeafBinaryTree.numLeaves L' - 1 < n := by omega
        have hroot : (⟨(p + 1) / 2 + LeafBinaryTree.numLeaves L' - 1, hsplit_lt⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        rw [leafTreeToBSTAux_node_of_lt L' R' hsplit_lt, hroot, internalLevel_node_self]
        rcases hmid_cases with hmid1 | hmid2
        · have hi_mem : Sum.inr i ∈ R.leaves :=
            hR_slice ▸ (mem_altSlice_inr_iff hq i).mpr ⟨by omega, by omega⟩
          have hR_len := one_le_length_toCode_of_two_mem hR_nd hi_mem hsucc_mem (by simp)
          rw [LeafBinaryTree.toCode_node_of_mem_right hU_nd hi_mem, List.length_cons]; omega
        · have hi_mem : Sum.inr i ∈ L.leaves :=
            hL_slice ▸ (mem_altSlice_inr_iff hmid_le i).mpr ⟨by omega, by omega⟩
          have hL_len := one_le_length_toCode_of_two_mem hL_nd hi_mem hcast_mem (by simp)
          rw [LeafBinaryTree.toCode_node_of_mem_left hU_nd hi_mem, List.length_cons]; omega

/-- **Internal key level reduction under dummy-key pruning**: if `b` is a full binary leaf tree
with alternating frontier `altFrontier (n + 1)` and `b.prune = some b'`, then every internal key
`i : Fin n` has `(leafTreeToBST b').internalLevel i + 1 ≤ (b.toCode (Sum.inr i)).length`
(i.e. $D_T(k_i) + 2 \le \mathrm{depth}_B(k_i)$). -/
theorem internalLevel_leafTreeToBST_prune_le {n : ℕ}
    {b : LeafBinaryTree (Fin (n + 1) ⊕ Fin n)} {b' : LeafBinaryTree (Fin (n + 1))}
    (hb : b.leaves = altFrontier (n + 1)) (hb' : LeafBinaryTree.prune b = some b') (i : Fin n) :
    internalLevel (leafTreeToBST b') i + 1 ≤ (b.toCode (Sum.inr i)).length := by
  have hb_slice : b.leaves = ((altFrontier (n + 1)).take (2 * n + 1)).drop 0 := by
    rw [hb, List.take_of_length_le (by rw [length_altFrontier]; omega), List.drop_zero]
  exact internalLevel_leafTreeToBSTAux_prune_le_slice i b 0 (2 * n + 1)
    (Nat.zero_lt_succ _) le_rfl (Nat.zero_le _) (by omega) hb_slice b' hb'

end PruningLevelReduction

/-! ### Alphabetic-to-BST conversion and cost reduction -/

section AlphabeticToBST

/-- Constructively converts any binary alphabetic code `c : Fin (2 * n + 1) → List Bool` into
a binary search tree on `Fin n` by unary-prefix compression, relabeling along
`(altSumEquiv (n + 1) (Nat.succ_pos n)).symm`, dummy-key pruning, and `leafTreeToBST`. -/
@[expose] def orderPreservingToBST {n : ℕ} (c : Fin (2 * n + 1) → List Bool)
    (hc : IsOrderPreservingCode c) : BinaryTree (Fin n) :=
  let t₀ := LeafBinaryTree.compressOfAlphabetic c hc
  let b := LeafBinaryTree.map (altSumEquiv (n + 1) (Nat.succ_pos n)).symm t₀
  ((LeafBinaryTree.prune b).map leafTreeToBST).getD BinaryTree.nil

/-- Definitional unfolding of `orderPreservingToBST`. -/
lemma orderPreservingToBST_def {n : ℕ} (c : Fin (2 * n + 1) → List Bool)
    (hc : IsOrderPreservingCode c) :
    orderPreservingToBST c hc =
      ((LeafBinaryTree.prune (LeafBinaryTree.map (altSumEquiv (n + 1) (Nat.succ_pos n)).symm
        (LeafBinaryTree.compressOfAlphabetic c hc : LeafBinaryTree (Fin (2 * n + 1))))).map
          leafTreeToBST).getD BinaryTree.nil := rfl

/-- When `n = 0`, `orderPreservingToBST c hc` equals `BinaryTree.nil`. -/
@[simp]
lemma orderPreservingToBST_zero (c : Fin 1 → List Bool) (hc : IsOrderPreservingCode c) :
    orderPreservingToBST (n := 0) c hc = BinaryTree.nil := by
  have hdef := orderPreservingToBST_def (n := 0) c hc
  rw [hdef]
  cases (LeafBinaryTree.prune (LeafBinaryTree.map (altSumEquiv 1 (Nat.succ_pos 0)).symm
      (LeafBinaryTree.compressOfAlphabetic c hc : LeafBinaryTree (Fin 1)))) <;> simp

private lemma compressed_altTree_spec {n : ℕ} (c : Fin (2 * n + 1) → List Bool)
    (hc : IsOrderPreservingCode c) :
    let t₀ := LeafBinaryTree.compressOfAlphabetic c hc
    let b := LeafBinaryTree.map (altSumEquiv (n + 1) (Nat.succ_pos n)).symm t₀
    b.leaves = altFrontier (n + 1) ∧
      ∃ b' : LeafBinaryTree (Fin (n + 1)), LeafBinaryTree.prune b = some b' ∧
        b'.leaves = List.finRange (n + 1) ∧ orderPreservingToBST c hc = leafTreeToBST b' := by
  let t₀ := LeafBinaryTree.compressOfAlphabetic c hc
  let e := altSumEquiv (n + 1) (Nat.succ_pos n)
  let b := LeafBinaryTree.map e.symm t₀
  have ht₀ : t₀.leaves = List.finRange (2 * n + 1) :=
    LeafBinaryTree.leaves_compressOfAlphabetic_fin (Nat.succ_pos _) c hc
  have hb : b.leaves = altFrontier (n + 1) := by
    rw [LeafBinaryTree.leaves_map, ht₀, altFrontier_pos (Nat.succ_pos n)]
    rfl
  have hmem : Sum.inl (0 : Fin (n + 1)) ∈ b.leaves := by
    rw [hb]; exact mem_altFrontier _
  obtain ⟨b', hb'⟩ :=
    Option.isSome_iff_exists.mp ((LeafBinaryTree.isSome_prune_iff b).mpr ⟨0, hmem⟩)
  have hb'_leaves : b'.leaves = List.finRange (n + 1) := by
    rw [LeafBinaryTree.leaves_prune hb', hb, filterMap_inl_altFrontier]
  have heq : orderPreservingToBST c hc = leafTreeToBST b' := by
    rw [orderPreservingToBST_def]
    simp [t₀, b, e, hb']
  exact ⟨hb, b', hb', hb'_leaves, heq⟩

/-- Rewriting `orderPreservingToBST c hc` as `leafTreeToBST b'` when `prune` returns `some b'`. -/
lemma orderPreservingToBST_eq_leafTreeToBST {n : ℕ} (c : Fin (2 * n + 1) → List Bool)
    (hc : IsOrderPreservingCode c) {b' : LeafBinaryTree (Fin (n + 1))}
    (hb' : (LeafBinaryTree.prune (LeafBinaryTree.map (altSumEquiv (n + 1) (Nat.succ_pos n)).symm
      (LeafBinaryTree.compressOfAlphabetic c hc : LeafBinaryTree (Fin (2 * n + 1))))) = some b') :
    orderPreservingToBST c hc = leafTreeToBST b' := by
  rw [orderPreservingToBST_def, hb']
  rfl

/-- The in-order traversal of `orderPreservingToBST c hc` is `List.finRange n`. -/
theorem inorder_orderPreservingToBST {n : ℕ} (c : Fin (2 * n + 1) → List Bool)
    (hc : IsOrderPreservingCode c) :
    (inorder (orderPreservingToBST c hc)) = List.finRange n := by
  obtain ⟨_, b', _, hb'_leaves, heq⟩ := compressed_altTree_spec c hc
  rw [heq]
  exact inorder_leafTreeToBST hb'_leaves

/-- For every binary alphabetic code `c : Fin (2 * n + 1) → List Bool`, `orderPreservingToBST c hc`
is a binary search tree (`BinaryTree.IsBinarySearchTree`). -/
theorem isBinarySearchTree_orderPreservingToBST {n : ℕ} (c : Fin (2 * n + 1) → List Bool)
    (hc : IsOrderPreservingCode c) :
    IsBinarySearchTree (orderPreservingToBST c hc) :=
  isBinarySearchTree_of_inorder_finRange (inorder_orderPreservingToBST c hc)

private lemma sum_fin_two_mul_add_one {n : ℕ} (f : Fin (2 * n + 1) → ℝ) :
    ∑ k : Fin (2 * n + 1), f k =
      (∑ j : Fin (n + 1), f ⟨2 * j.1, by omega⟩) +
        ∑ i : Fin n, f ⟨2 * i.1 + 1, by omega⟩ := by
  have h := (altSumEquiv (n + 1) (Nat.succ_pos n)).sum_comp f
  rw [Fintype.sum_sum_type] at h
  exact h.symm

/-- **Alphabetic-to-BST conversion cost reduction**: for every `n : ℕ`, every search probability
distribution `σ : PMF (Fin (2 * n + 1))`, and every binary alphabetic code `c`,
$$
  \mathbb{E}[\mathrm{orderPreservingToBST}(c), \sigma] \le L(\sigma, c)
    - \sum_{i=0}^{n-1} q_i - \sum_{j=0}^{n-1} \min(p_j, p_{j+1}).
$$ -/
theorem bstCost_orderPreservingToBST_le {n : ℕ} (σ : PMF (Fin (2 * n + 1)))
    (c : Fin (2 * n + 1) → List Bool) (hc : IsOrderPreservingCode c) :
    bstCost (orderPreservingToBST c hc) σ ≤
      expectedCodeLength σ (fun k ↦ (c k).length) -
        (∑ i : Fin n, bstSuccessProb σ i) -
        ∑ j : Fin n, min (bstFailProb σ j.castSucc) (bstFailProb σ j.succ) := by
  let t₀ := LeafBinaryTree.compressOfAlphabetic c hc
  let e := altSumEquiv (n + 1) (Nat.succ_pos n)
  let b := LeafBinaryTree.map e.symm t₀
  obtain ⟨hb_leaves, b', hb_prune, hb'_leaves, heq⟩ := compressed_altTree_spec c hc
  change b.leaves = altFrontier (n + 1) at hb_leaves
  change LeafBinaryTree.prune b = some b' at hb_prune
  obtain ⟨U', a, bend, _, hU_prune, hU_leaves, _, hsave⟩ :=
    boundary_prune_saving (Nat.succ_pos n) (bstFailProb σ) (bstFailProb_nonneg σ)
      ⟨[], [], by rw [List.nil_append, List.append_nil]; exact hb_leaves⟩
      ⟨0, by rw [hb_leaves]; exact mem_altFrontier _⟩
  rw [Option.some.inj (hU_prune.symm.trans hb_prune)] at hU_leaves hsave
  have ha0 : a = 0 := by
    have hmem : (0 : Fin (n + 1)) ∈ b'.leaves := hb'_leaves ▸ List.mem_finRange _
    rw [hU_leaves, mem_finRange_slice_iff (by omega : bend.1 + 1 ≤ n + 1)] at hmem
    exact le_antisymm (Fin.le_def.mpr hmem.1) (Fin.le_def.mpr (Nat.zero_le _))
  have hbn : bend = ⟨n, Nat.lt_succ_self n⟩ := by
    have hmem : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∈ b'.leaves :=
      hb'_leaves ▸ List.mem_finRange _
    rw [hU_leaves, mem_finRange_slice_iff (by omega : bend.1 + 1 ≤ n + 1)] at hmem
    exact le_antisymm (Fin.le_def.mpr (by dsimp; omega))
      (Fin.le_def.mpr (by dsimp at hmem ⊢; omega))
  rw [hb_leaves, leftBoundaryBonus_altFrontier, rightBoundaryBonus_altFrontier] at hsave
  change (0 + ∑ j : Fin n, if a.1 ≤ j.1 ∧ j.1 < bend.1 then
      min (bstFailProb σ ⟨j.1, by omega⟩) (bstFailProb σ ⟨j.1 + 1, by omega⟩) else 0) + 0 ≤
    ∑ j : Fin (n + 1), if a ≤ j ∧ j ≤ bend then
      bstFailProb σ j *
        ((LeafBinaryTree.depth b (Sum.inl j) : ℝ) - (LeafBinaryTree.depth b' j : ℝ)) else 0 at hsave
  have hmin_eq : (∑ j : Fin n, if a.1 ≤ j.1 ∧ j.1 < bend.1 then
      min (bstFailProb σ ⟨j.1, by omega⟩) (bstFailProb σ ⟨j.1 + 1, by omega⟩) else 0) =
      ∑ j : Fin n, min (bstFailProb σ j.castSucc) (bstFailProb σ j.succ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [show a.1 ≤ j.1 by rw [ha0]; simp, show j.1 < bend.1 by rw [hbn]; exact j.isLt,
      and_self, ↓reduceIte]; rfl
  have hfail_diff : (∑ j : Fin (n + 1), if a ≤ j ∧ j ≤ bend then
      bstFailProb σ j *
        ((LeafBinaryTree.depth b (Sum.inl j) : ℝ) - (LeafBinaryTree.depth b' j : ℝ)) else 0) =
      (∑ j : Fin (n + 1), bstFailProb σ j * ((b.toCode (Sum.inl j)).length : ℝ)) -
        ∑ j : Fin (n + 1), bstFailProb σ j * (leafDepth (leafTreeToBST b') j : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : a ≤ j ∧ j ≤ bend := by
      rw [ha0, hbn]; exact ⟨Fin.le_def.mpr (Nat.zero_le _), Fin.le_def.mpr (by dsimp; omega)⟩
    simp only [hj_le, and_self, ↓reduceIte]
    rw [LeafBinaryTree.depth_def, LeafBinaryTree.depth_def, leafDepth_leafTreeToBST hb'_leaves j]
    ring
  rw [hmin_eq, hfail_diff, zero_add, add_zero] at hsave
  have hsucc_bound :
      (∑ i : Fin n, bstSuccessProb σ i * (internalLevel (leafTreeToBST b') i : ℝ)) ≤
        (∑ i : Fin n, bstSuccessProb σ i * ((b.toCode (Sum.inr i)).length : ℝ)) -
          ∑ i : Fin n, bstSuccessProb σ i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcast : (internalLevel (leafTreeToBST b') i : ℝ) + 1 ≤
        ((b.toCode (Sum.inr i)).length : ℝ) := by
      exact_mod_cast internalLevel_leafTreeToBST_prune_le hb_leaves hb_prune i
    have hmul := mul_le_mul_of_nonneg_left (show (internalLevel (leafTreeToBST b') i : ℝ) ≤
      ((b.toCode (Sum.inr i)).length : ℝ) - 1 by linarith) (bstSuccessProb_nonneg σ i)
    linarith
  have hpath_inl : ∀ j : Fin (n + 1),
      (b.toCode (Sum.inl j)).length = (t₀.toCode ⟨2 * j.1, by omega⟩).length := fun j ↦ by
    have hmap := LeafBinaryTree.toCode_map e.symm.injective
      (LeafBinaryTree.leaves_compressOfAlphabetic_fin (Nat.succ_pos _) c hc ▸
        List.nodup_finRange _) ⟨2 * j.1, by omega⟩
    rw [show e.symm ⟨2 * j.1, by omega⟩ = Sum.inl j from altSumEquiv_symm_even _ _ j] at hmap
    exact congrArg List.length hmap
  have hpath_inr : ∀ i : Fin n,
      (b.toCode (Sum.inr i)).length = (t₀.toCode ⟨2 * i.1 + 1, by omega⟩).length := fun i ↦ by
    have hmap := LeafBinaryTree.toCode_map e.symm.injective
      (LeafBinaryTree.leaves_compressOfAlphabetic_fin (Nat.succ_pos _) c hc ▸
        List.nodup_finRange _) ⟨2 * i.1 + 1, by omega⟩
    rw [show e.symm ⟨2 * i.1 + 1, by omega⟩ = Sum.inr i from
      altSumEquiv_symm_odd (n + 1) (Nat.succ_pos n) i] at hmap
    exact congrArg List.length hmap
  have hexp_t₀ : expectedCodeLength σ (fun k ↦ (t₀.toCode k).length) =
      (∑ j : Fin (n + 1), bstFailProb σ j * ((b.toCode (Sum.inl j)).length : ℝ)) +
        ∑ i : Fin n, bstSuccessProb σ i * ((b.toCode (Sum.inr i)).length : ℝ) := by
    rw [expectedCodeLength_def, sum_fin_two_mul_add_one]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [bstFailProb_def, hpath_inl j]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [bstSuccessProb_def, hpath_inr i]
  have hexp_le := LeafBinaryTree.expectedCodeLength_compressOfAlphabetic_le c hc σ
  rw [heq, bstCost_eq_sum]; linarith

/-- **Existence of cost-reduced BST from any alphabetic code**: for any `σ : PMF (Fin (2 * n + 1))`
and binary alphabetic code `c`, there exists a valid binary search tree `t : BinaryTree (Fin n)`
with `t.inorder = List.finRange n` attaining the alphabetic-to-BST cost bound. -/
theorem exists_bst_le_orderPreservingCode {n : ℕ} (σ : PMF (Fin (2 * n + 1)))
    (c : Fin (2 * n + 1) → List Bool) (hc : IsOrderPreservingCode c) :
    ∃ t : BinaryTree (Fin n),
      inorder t = List.finRange n ∧ IsBinarySearchTree t ∧
      bstCost t σ ≤ expectedCodeLength σ (fun k ↦ (c k).length) -
        (∑ i : Fin n, bstSuccessProb σ i) -
        ∑ j : Fin n, min (bstFailProb σ j.castSucc) (bstFailProb σ j.succ) :=
  ⟨orderPreservingToBST c hc, inorder_orderPreservingToBST c hc,
    isBinarySearchTree_orderPreservingToBST c hc,
    bstCost_orderPreservingToBST_le σ c hc⟩

end AlphabeticToBST

/-! ### Non-vacuity and sharpness benchmarks -/

section Witnesses

/-- Benchmark at `n = 0`: the trivial alphabetic code `fun _ ↦ []` on `Fin 1` converts to
`BinaryTree.nil`, attaining exact equality `0 = 0` in `bstCost_orderPreservingToBST_le` for every
`σ : PMF (Fin 1)`. -/
theorem orderPreservingToBST_fin_zero_eq (σ : PMF (Fin 1)) :
    let c : Fin 1 → List Bool := fun _ ↦ []
    ∃ hc : IsOrderPreservingCode c,
      orderPreservingToBST (n := 0) c hc = BinaryTree.nil ∧
      (inorder (orderPreservingToBST (n := 0) c hc)) = List.finRange 0 ∧
      IsBinarySearchTree (orderPreservingToBST (n := 0) c hc) ∧
      bstCost (orderPreservingToBST (n := 0) c hc) σ = 0 ∧
      bstCost (orderPreservingToBST (n := 0) c hc) σ =
        expectedCodeLength σ (fun k ↦ (c k).length) -
          (∑ i : Fin 0, bstSuccessProb σ i) -
          ∑ j : Fin 0, min (bstFailProb σ j.castSucc) (bstFailProb σ j.succ) := by
  let c : Fin 1 → List Bool := fun _ ↦ []
  have hc : IsOrderPreservingCode c := by
    rw [isOrderPreservingCode_iff_forall_prefix_lex]
    refine ⟨fun x y _ ↦ Subsingleton.elim x y, fun x y hxy ↦ ?_⟩
    exact False.elim ((Subsingleton.elim x y ▸ hxy).false)
  refine ⟨hc, orderPreservingToBST_zero c hc, inorder_orderPreservingToBST (n := 0) c hc,
    isBinarySearchTree_orderPreservingToBST (n := 0) c hc, ?_, ?_⟩
  · rw [orderPreservingToBST_zero, bstCost_nil]
  · rw [orderPreservingToBST_zero, bstCost_nil, expectedCodeLength_def, Fin.sum_univ_one]
    simp

/-- Concrete conversion witness at `n = 1`: the `Fin 3` alphabetic code
`([false, false], [false, true], [true])` under the uniform distribution `(1/3, 1/3, 1/3)`
converts to the single-node BST `BinaryTree.node 0 .nil .nil` and attains exact equality `1 = 1`
in `bstCost_orderPreservingToBST_le`. -/
theorem exists_fin_one_orderPreservingToBST_eq :
    ∃ (c : Fin 3 → List Bool) (hc : IsOrderPreservingCode c) (σ : PMF (Fin 3)),
      (∀ k : Fin 3, σ k ≠ 0) ∧
      orderPreservingToBST (n := 1) c hc = BinaryTree.node 0 BinaryTree.nil BinaryTree.nil ∧
      (inorder (orderPreservingToBST (n := 1) c hc)) = List.finRange 1 ∧
      IsBinarySearchTree (orderPreservingToBST (n := 1) c hc) ∧
      bstCost (orderPreservingToBST (n := 1) c hc) σ = 1 ∧
      bstCost (orderPreservingToBST (n := 1) c hc) σ =
        expectedCodeLength σ (fun k ↦ (c k).length) -
          (∑ i : Fin 1, bstSuccessProb σ i) -
          ∑ j : Fin 1, min (bstFailProb σ j.castSucc) (bstFailProb σ j.succ) := by
  let c : Fin 3 → List Bool := ![[false, false], [false, true], [true]]
  have hc : IsOrderPreservingCode c := by
    rw [isOrderPreservingCode_iff_forall_prefix_lex]
    constructor
    · intro i j ⟨t, ht⟩; fin_cases i <;> fin_cases j <;> simp [c] at ht ⊢
    · intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  let w : Fin 3 → ℝ≥0∞ := fun _ ↦ 3⁻¹
  have hw_sum : ∑ k : Fin 3, w k = 1 := by
    rw [Fin.sum_univ_three]; dsimp [w]
    rw [show (3⁻¹ : ℝ≥0∞) + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ by ring,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  let σ : PMF (Fin 3) := PMF.ofFintype w hw_sum
  have hfull : ∀ k : Fin 3, σ k ≠ 0 := fun k ↦ by simp [σ, w]
  have htree : orderPreservingToBST (n :=
    1) c hc = BinaryTree.node 0 BinaryTree.nil BinaryTree.nil := by
    have hin := inorder_orderPreservingToBST (n := 1) c hc
    cases h : orderPreservingToBST (n := 1) c hc with
    | nil => simp [h] at hin
    | node a l r =>
      have hlen : l.numNodes + r.numNodes + 1 = 1 := by
        have hlen' := congrArg List.length hin
        rw [h, length_inorder, List.length_finRange] at hlen'
        simpa [BinaryTree.numNodes] using hlen'
      have hl : l = BinaryTree.nil := by cases l <;> simp at hlen ⊢
      have hr : r = BinaryTree.nil := by cases r <;> simp at hlen ⊢
      have ha : a = 0 := Fin.ext (by omega); subst hl; subst hr; subst ha; rfl
  have hσ_val : ∀ k : Fin 3, (σ k).toReal = 1 / 3 := fun k ↦ by simp [σ, w]
  have hcost : bstCost (orderPreservingToBST (n := 1) c hc) σ = 1 := by
    rw [htree, bstCost_eq_sum, Fin.sum_univ_one, Fin.sum_univ_two]
    have hl : internalLevel (BinaryTree.node (0 : Fin 1) BinaryTree.nil BinaryTree.nil) 0 = 1 := by
      decide
    have hd : ∀ j : Fin 2,
        leafDepth (BinaryTree.node (0 : Fin 1) BinaryTree.nil BinaryTree.nil) j = 1 := fun j ↦ by
      fin_cases j <;> decide
    simp only [bstSuccessProb_def, bstFailProb_def, hl, hd, hσ_val]; norm_num
  have hrhs : expectedCodeLength σ (fun k ↦ (c k).length) - (∑ i : Fin 1, bstSuccessProb σ i) -
      ∑ j : Fin 1, min (bstFailProb σ j.castSucc) (bstFailProb σ j.succ) = 1 := by
    rw [expectedCodeLength_def, Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [bstSuccessProb_def, bstFailProb_def, hσ_val, c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, List.length_cons, List.length_nil]; norm_num
  refine ⟨c, hc, σ, hfull, htree, inorder_orderPreservingToBST (n := 1) c hc,
    isBinarySearchTree_orderPreservingToBST (n := 1) c hc, hcost, hcost.trans hrhs.symm⟩

private lemma leafTree_left_kraft_half {α : Type*} [DecidableEq α] {l r : LeafBinaryTree α}
    (ht : (LeafBinaryTree.node l r).leaves.Nodup) :
    (l.leaves.map (fun x ↦ (1 / 2 : ℝ) ^ ((LeafBinaryTree.node l r).toCode x).length)).sum =
      1 / 2 := by
  have hnd := ht; rw [LeafBinaryTree.leaves_node, List.nodup_append] at hnd
  have hL : l.leaves.map (fun x ↦ (1 / 2 : ℝ) ^ ((LeafBinaryTree.node l r).toCode x).length) =
      l.leaves.map (fun x ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (l.toCode x).length) :=
    List.map_congr_left fun x hx ↦ by
      rw [LeafBinaryTree.toCode_node_of_mem_left ht hx, List.length_cons, pow_succ']
  rw [hL, List.sum_map_mul_left, LeafBinaryTree.sum_one_div_pow_length_leaves_eq_one hnd.1, mul_one]

private lemma leafTree_left_not_lt_of_eq_leaves {α : Type*} [DecidableEq α]
    {ul ur vl vr : LeafBinaryTree α} (hu_nd : (LeafBinaryTree.node ul ur).leaves.Nodup)
    (hlv : (LeafBinaryTree.node ul ur).leaves = (LeafBinaryTree.node vl vr).leaves)
    (hdep : ∀ x ∈ (LeafBinaryTree.node ul ur).leaves,
      ((LeafBinaryTree.node ul ur).toCode x).length =
        ((LeafBinaryTree.node vl vr).toCode x).length) :
    ¬ ul.leaves.length < vl.leaves.length := by
  intro hlt
  have hv_nd : (LeafBinaryTree.node vl vr).leaves.Nodup := hlv ▸ hu_nd
  have hk_u := leafTree_left_kraft_half hu_nd; have hk_v := leafTree_left_kraft_half hv_nd
  have hpref : vl.leaves.take ul.leaves.length = ul.leaves := by
    rw [LeafBinaryTree.leaves_node, LeafBinaryTree.leaves_node] at hlv
    have h := congrArg (List.take ul.leaves.length) hlv
    rw [List.take_left, List.take_append_of_le_length hlt.le] at h; exact h.symm
  have hsplit_vl : vl.leaves = ul.leaves ++ vl.leaves.drop ul.leaves.length := by
    conv_lhs => rw [← List.take_append_drop ul.leaves.length vl.leaves, hpref]
  let f : α → ℝ := fun x ↦ (1 / 2 : ℝ) ^ ((LeafBinaryTree.node vl vr).toCode x).length
  have hmap_u :
      ul.leaves.map (fun x ↦ (1 / 2 : ℝ) ^ ((LeafBinaryTree.node ul ur).toCode x).length) =
        ul.leaves.map f := List.map_congr_left fun x hx ↦
    hdep x (by rw [LeafBinaryTree.leaves_node, List.mem_append]; exact .inl hx) ▸ rfl
  have htail_pos : 0 < ((vl.leaves.drop ul.leaves.length).map f).sum := by
    cases hd : vl.leaves.drop ul.leaves.length with
    | nil =>
      have hlen := congrArg List.length hd; rw [List.length_drop, List.length_nil] at hlen; omega
    | cons z zs =>
      rw [List.map_cons, List.sum_cons]
      have hz : 0 < f z := pow_pos (by norm_num) _
      have hzs : 0 ≤ (zs.map f).sum := List.sum_nonneg fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; positivity
      linarith
  have hk_split : (vl.leaves.map f).sum = (ul.leaves.map f).sum +
      ((vl.leaves.drop ul.leaves.length).map f).sum := by
    conv_lhs => rw [hsplit_vl, List.map_append, List.sum_append]
  rw [hmap_u] at hk_u; linarith

private lemma eq_of_leaves_of_length_toCode {α : Type*} [DecidableEq α] :
    ∀ {u v : LeafBinaryTree α}, u.leaves.Nodup → u.leaves = v.leaves →
      (∀ x ∈ u.leaves, (u.toCode x).length = (v.toCode x).length) → u = v
  | .leaf a, .leaf b, _, hlv, _ => by
    simp only [LeafBinaryTree.leaves_leaf, List.singleton_inj] at hlv; rw [hlv]
  | .leaf a, .node vl vr, _, hlv, _ => by
    have h1 := LeafBinaryTree.length_leaves_pos vl; have h2 := LeafBinaryTree.length_leaves_pos vr
    have hlen := congrArg List.length hlv
    rw [LeafBinaryTree.leaves_leaf, LeafBinaryTree.leaves_node, List.length_singleton,
      List.length_append] at hlen; omega
  | .node ul ur, .leaf b, _, hlv, _ => by
    have h1 := LeafBinaryTree.length_leaves_pos ul; have h2 := LeafBinaryTree.length_leaves_pos ur
    have hlen := congrArg List.length hlv
    rw [LeafBinaryTree.leaves_leaf, LeafBinaryTree.leaves_node, List.length_singleton,
      List.length_append] at hlen; omega
  | .node ul ur, .node vl vr, hnd, hlv, hdep => by
    have hv_nd : (LeafBinaryTree.node vl vr).leaves.Nodup := hlv ▸ hnd
    have hnot1 := leafTree_left_not_lt_of_eq_leaves hnd hlv hdep
    have hnot2 := leafTree_left_not_lt_of_eq_leaves hv_nd hlv.symm fun x hx ↦
      (hdep x (hlv ▸ hx)).symm
    have hlen_eq : ul.leaves.length = vl.leaves.length := by omega
    have hL_lv : ul.leaves = vl.leaves := by
      have h := congrArg (List.take ul.leaves.length) hlv
      simpa [LeafBinaryTree.leaves_node, hlen_eq] using h
    have hR_lv : ur.leaves = vr.leaves := by
      have h := congrArg (List.drop ul.leaves.length) hlv
      simpa [LeafBinaryTree.leaves_node, hlen_eq] using h
    have hnd_split := hnd; rw [LeafBinaryTree.leaves_node, List.nodup_append] at hnd_split
    have hL_dep : ∀ x ∈ ul.leaves, (ul.toCode x).length = (vl.toCode x).length := fun x hx ↦ by
      have h := hdep x (by rw [LeafBinaryTree.leaves_node, List.mem_append]; exact .inl hx)
      rw [LeafBinaryTree.toCode_node_of_mem_left hnd hx,
        LeafBinaryTree.toCode_node_of_mem_left hv_nd (hL_lv ▸ hx), List.length_cons,
        List.length_cons] at h; omega
    have hR_dep : ∀ x ∈ ur.leaves, (ur.toCode x).length = (vr.toCode x).length := fun x hx ↦ by
      have h := hdep x (by rw [LeafBinaryTree.leaves_node, List.mem_append]; exact .inr hx)
      rw [LeafBinaryTree.toCode_node_of_mem_right hnd hx,
        LeafBinaryTree.toCode_node_of_mem_right hv_nd (hR_lv ▸ hx), List.length_cons,
        List.length_cons] at h; omega
    rw [eq_of_leaves_of_length_toCode hnd_split.1 hL_lv hL_dep,
      eq_of_leaves_of_length_toCode hnd_split.2.1 hR_lv hR_dep]

/-- Concrete conversion witness at `n = 3`: a 7-symbol alphabetic code with codeword lengths
`(3, 3, 2, 3, 4, 4, 2)` and a full-support distribution `σ : PMF (Fin 7)` converts via
`orderPreservingToBST` to the balanced BST `node 1 (node 0 nil nil) (node 2 nil nil)` with
cost `15 / 8`, strictly beating the conversion upper bound `33 / 16` as well as the naive
right-comb BST cost `17 / 8`. -/
theorem exists_fin_three_orderPreservingToBST_strict :
    ∃ (c : Fin 7 → List Bool) (hc : IsOrderPreservingCode c) (σ : PMF (Fin 7)),
      (∀ k : Fin 7, σ k ≠ 0) ∧
      orderPreservingToBST (n := 3) c hc =
        BinaryTree.node 1
          (BinaryTree.node 0 BinaryTree.nil BinaryTree.nil)
          (BinaryTree.node 2 BinaryTree.nil BinaryTree.nil) ∧
      (inorder (orderPreservingToBST (n := 3) c hc)) = List.finRange 3 ∧
      IsBinarySearchTree (orderPreservingToBST (n := 3) c hc) ∧
      bstCost (orderPreservingToBST (n := 3) c hc) σ = 15 / 8 ∧
      bstCost (orderPreservingToBST (n := 3) c hc) σ <
        expectedCodeLength σ (fun k ↦ (c k).length) -
          (∑ i : Fin 3, bstSuccessProb σ i) -
          ∑ j : Fin 3, min (bstFailProb σ j.castSucc) (bstFailProb σ j.succ) ∧
      bstCost (orderPreservingToBST (n := 3) c hc) σ <
        bstCost (BinaryTree.node (0 : Fin 3) BinaryTree.nil (BinaryTree.node 1 BinaryTree.nil
          (BinaryTree.node 2 BinaryTree.nil BinaryTree.nil))) σ := by
  let c : Fin 7 → List Bool := ![
    [false, false, false], [false, false, true], [false, true], [true, false, false],
    [true, false, true, false], [true, false, true, true], [true, true]
  ]
  have hc : IsOrderPreservingCode c := by
    rw [isOrderPreservingCode_iff_forall_prefix_lex]
    constructor
    · intro i j ⟨t, ht⟩; fin_cases i <;> fin_cases j <;> simp [c] at ht ⊢
    · intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  let wNN : Fin 7 → NNReal := ![8⁻¹, 8⁻¹, 4⁻¹, 8⁻¹, 16⁻¹, 16⁻¹, 4⁻¹]
  let w : Fin 7 → ℝ≥0∞ := fun k ↦ (wNN k : ℝ≥0∞)
  have hw_sum : ∑ k : Fin 7, w k = 1 := by
    rw [Fin.sum_univ_seven]; dsimp [w, wNN]; norm_cast; norm_num
  let σ : PMF (Fin 7) := PMF.ofFintype w hw_sum
  have hfull : ∀ k : Fin 7, σ k ≠ 0 := fun k ↦ by fin_cases k <;> simp [σ, w, wNN]
  have hσ_val : ∀ k : Fin 7, (σ k).toReal = (wNN k : ℝ) := fun k ↦ by
    fin_cases k <;> simp [σ, w, wNN]
  let t₀ := LeafBinaryTree.compressOfAlphabetic c hc
  let tLL : LeafBinaryTree (Fin 7) := .node (.leaf 0) (.leaf 1)
  let tL : LeafBinaryTree (Fin 7) := .node tLL (.leaf 2)
  let tRLR : LeafBinaryTree (Fin 7) := .node (.leaf 4) (.leaf 5)
  let tRL : LeafBinaryTree (Fin 7) := .node (.leaf 3) tRLR
  let tR : LeafBinaryTree (Fin 7) := .node tRL (.leaf 6)
  let tTarget : LeafBinaryTree (Fin 7) := .node tL tR
  have hkraft_c : ∑ k : Fin 7, (1 / (2 : ℝ)) ^ (c k).length = 1 := by
    rw [Fin.sum_univ_seven]; simp [c]; norm_num
  have hlen_eq : ∀ k : Fin 7, (t₀.toCode k).length = (c k).length :=
    (LeafBinaryTree.length_toCode_compressOfAlphabetic_eq_iff c hc).mpr hkraft_c
  have ht₀_leaves : t₀.leaves = List.finRange 7 :=
    LeafBinaryTree.leaves_compressOfAlphabetic_fin (by omega) c hc
  have htTarget_lv : List.finRange 7 = tTarget.leaves := by
    simp only [tTarget, tL, tLL, tR, tRL, tRLR, LeafBinaryTree.leaves_node,
      LeafBinaryTree.leaves_leaf, List.cons_append, List.nil_append]
    decide
  have htTarget_nd : (LeafBinaryTree.node tL tR).leaves.Nodup :=
    htTarget_lv ▸ List.nodup_finRange 7
  have hndL : (LeafBinaryTree.node tLL (.leaf 2)).leaves.Nodup := by simp [tLL]
  have hndLL : (LeafBinaryTree.node (LeafBinaryTree.leaf (0 : Fin 7)) (.leaf 1)).leaves.Nodup := by
    simp
  have hndR : (LeafBinaryTree.node tRL (.leaf 6)).leaves.Nodup := by simp [tRL, tRLR]
  have hndRL : (LeafBinaryTree.node (LeafBinaryTree.leaf (3 : Fin 7)) tRLR).leaves.Nodup := by
    simp [tRLR]
  have hndRLR : (LeafBinaryTree.node (LeafBinaryTree.leaf (4 : Fin 7)) (.leaf 5)).leaves.Nodup := by
    simp
  have ht₀_eq : t₀ = tTarget := by
    refine eq_of_leaves_of_length_toCode (ht₀_leaves ▸ List.nodup_finRange 7)
      (ht₀_leaves.trans htTarget_lv) fun k _ ↦ ?_
    rw [hlen_eq k]
    fin_cases k
    · rw [LeafBinaryTree.toCode_node_of_mem_left htTarget_nd (by simp [tL, tLL]),
        LeafBinaryTree.toCode_node_of_mem_left hndL (by simp [tLL]),
        LeafBinaryTree.toCode_node_of_mem_left hndLL (by simp)]
      simp [c]
    · rw [LeafBinaryTree.toCode_node_of_mem_left htTarget_nd (by simp [tL, tLL]),
        LeafBinaryTree.toCode_node_of_mem_left hndL (by simp [tLL]),
        LeafBinaryTree.toCode_node_of_mem_right hndLL (by simp)]
      simp [c]
    · rw [LeafBinaryTree.toCode_node_of_mem_left htTarget_nd (by simp [tL, tLL]),
        LeafBinaryTree.toCode_node_of_mem_right hndL (by simp)]
      simp [c]
    · rw [LeafBinaryTree.toCode_node_of_mem_right htTarget_nd (by simp [tR, tRL, tRLR]),
        LeafBinaryTree.toCode_node_of_mem_left hndR (by simp [tRL, tRLR]),
        LeafBinaryTree.toCode_node_of_mem_left hndRL (by simp)]
      simp [c]
    · rw [LeafBinaryTree.toCode_node_of_mem_right htTarget_nd (by simp [tR, tRL, tRLR]),
        LeafBinaryTree.toCode_node_of_mem_left hndR (by simp [tRL, tRLR]),
        LeafBinaryTree.toCode_node_of_mem_right hndRL (by simp [tRLR]),
        LeafBinaryTree.toCode_node_of_mem_left hndRLR (by simp)]
      simp [c]
    · rw [LeafBinaryTree.toCode_node_of_mem_right htTarget_nd (by simp [tR, tRL, tRLR]),
        LeafBinaryTree.toCode_node_of_mem_left hndR (by simp [tRL, tRLR]),
        LeafBinaryTree.toCode_node_of_mem_right hndRL (by simp [tRLR]),
        LeafBinaryTree.toCode_node_of_mem_right hndRLR (by simp)]
      simp [c]
    · rw [LeafBinaryTree.toCode_node_of_mem_right htTarget_nd (by simp [tR, tRL, tRLR]),
        LeafBinaryTree.toCode_node_of_mem_right hndR (by simp)]
      simp [c]
  have htree : orderPreservingToBST (n := 3) c hc = BinaryTree.node 1
      (BinaryTree.node 0 BinaryTree.nil BinaryTree.nil)
      (BinaryTree.node 2 BinaryTree.nil BinaryTree.nil) := by
    have hprune_eval :
        LeafBinaryTree.prune (LeafBinaryTree.map (altSumEquiv 4 (Nat.succ_pos 3)).symm t₀) =
        some (LeafBinaryTree.node (LeafBinaryTree.node (.leaf 0) (.leaf 1))
          (LeafBinaryTree.node (.leaf 2) (.leaf 3))) := by
      rw [ht₀_eq]
      rfl
    rw [orderPreservingToBST_eq_leafTreeToBST (n := 3) c hc hprune_eval]
    simp [leafTreeToBST, leafTreeToBSTAux]
  let tBal : BinaryTree (Fin 3) := BinaryTree.node 1
    (BinaryTree.node 0 BinaryTree.nil BinaryTree.nil)
    (BinaryTree.node 2 BinaryTree.nil BinaryTree.nil)
  let tNaive : BinaryTree (Fin 3) := BinaryTree.node (0 : Fin 3) BinaryTree.nil
    (BinaryTree.node 1 BinaryTree.nil (BinaryTree.node 2 BinaryTree.nil BinaryTree.nil))
  have hcost : bstCost (orderPreservingToBST (n := 3) c hc) σ = 15 / 8 := by
    have hl : ∀ i : Fin 3, internalLevel tBal i = ![2, 1, 2] i := fun i ↦ by fin_cases i <;> decide
    have hd : ∀ j : Fin 4, leafDepth tBal j = 2 := fun j ↦ by fin_cases j <;> decide
    rw [htree]; change bstCost tBal σ = 15 / 8
    rw [bstCost_eq_sum, Fin.sum_univ_three, Fin.sum_univ_four]
    simp only [bstSuccessProb_def, bstFailProb_def, hl, hd, hσ_val]; norm_num [wNN]
  have hrhs : expectedCodeLength σ (fun k ↦ (c k).length) - (∑ i : Fin 3, bstSuccessProb σ i) -
      ∑ j : Fin 3, min (bstFailProb σ j.castSucc) (bstFailProb σ j.succ) = 33 / 16 := by
    rw [expectedCodeLength_def, Fin.sum_univ_seven, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [bstSuccessProb_def, bstFailProb_def, hσ_val, c, wNN, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, List.length_cons, List.length_nil]; norm_num
  have hnaive : bstCost tNaive σ = 17 / 8 := by
    have hl : ∀ i : Fin 3, internalLevel tNaive i = ![1, 2, 3] i := fun i ↦ by
      fin_cases i <;> decide
    have hd : ∀ j : Fin 4, leafDepth tNaive j = ![1, 2, 3, 3] j := fun j ↦ by
      fin_cases j <;> decide
    rw [bstCost_eq_sum, Fin.sum_univ_three, Fin.sum_univ_four]
    simp only [bstSuccessProb_def, bstFailProb_def, hl, hd, hσ_val]; norm_num [wNN]
  refine ⟨c, hc, σ, hfull, htree, inorder_orderPreservingToBST (n := 3) c hc,
    isBinarySearchTree_orderPreservingToBST (n := 3) c hc, hcost, ?_, ?_⟩
  · rw [hcost, hrhs]; norm_num
  · rw [hcost]; change 15 / 8 < bstCost tNaive σ; rw [hnaive]; norm_num

end Witnesses

end PaperLib.InformationTheory

end
