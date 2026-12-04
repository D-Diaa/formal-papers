module

public import PaperLib.Combinatorics.WienerIndex.EdgeCut
public import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree Degree Sequences, Path-Slice Decompositions, and Tail-Swap 2-Switches

This module develops degree-multiset and non-leaf degree-sequence invariants of finite trees,
component-slice partitions along simple paths in trees (`SimpleGraph.pathSlice`), and the
degree-preserving `tailSwapGraph` 2-switch surgery together with its exact Wiener-index difference
identity.

## Main declarations

* **Degree multisets & non-leaf degree sequences**: `SimpleGraph.degreeMultiset`,
  `SimpleGraph.nonLeafDegreeSeq`, `SimpleGraph.Iso.degreeMultiset_eq`,
  `SimpleGraph.Iso.nonLeafDegreeSeq_eq`, `SimpleGraph.Connected.one_le_degree_of_nontrivial`,
  `SimpleGraph.degreeMultiset_eq_of_equiv_degree`,
  `SimpleGraph.IsTree.degreeMultiset_eq_iff_nonLeafDegreeSeq_eq`.
* **Indexed paths & telescoping path-slice partitions**: `SimpleGraph.IsIndexedTreePath`,
  `SimpleGraph.Walk.IsPath.isIndexedTreePath_getVert`, `SimpleGraph.pathSlice`,
  `SimpleGraph.self_mem_pathSlice`, `SimpleGraph.IsTree.disjoint_pathSlice`,
  `SimpleGraph.IsTree.biUnion_pathSlice_eq_univ`,
  `SimpleGraph.IsTree.edgeSide_castSucc_eq_biUnion_pathSlice`,
  `SimpleGraph.IsTree.edgeSide_succ_eq_biUnion_pathSlice`,
  `SimpleGraph.IsTree.sum_card_pathSlice`.
* **Degree-preserving tail-swap 2-switch surgery**: `SimpleGraph.tailSwapGraph`,
  `SimpleGraph.IsTree.degree_tailSwapGraph`, `SimpleGraph.IsTree.isTree_tailSwapGraph`,
  `SimpleGraph.IsTree.wienerIndex_tailSwapGraph_sub`,
  `SimpleGraph.nonLeafDegreeSeq_star_ne_pathGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

section DegreeSequence

open scoped Classical in
/-- The multiset of vertex degrees of a finite simple graph `G`. -/
noncomputable def degreeMultiset {V : Type*} [Fintype V] (G : SimpleGraph V) : Multiset ℕ :=
  Finset.univ.val.map fun v ↦ G.degree v

/-- Explicit unfolding of `SimpleGraph.degreeMultiset` given `[DecidableRel G.Adj]`. -/
theorem degreeMultiset_eq_map {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degreeMultiset = Finset.univ.val.map (fun v ↦ G.degree v) := by
  simp only [degreeMultiset]
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  congr 1
  exact Subsingleton.elim _ _

/-- The *non-leaf degree sequence* of a finite simple graph `G`, defined as the list of degrees
`≥ 2` sorted in non-increasing order. -/
noncomputable def nonLeafDegreeSeq {V : Type*} [Fintype V] (G : SimpleGraph V) : List ℕ :=
  (G.degreeMultiset.filter (2 ≤ ·)).sort (· ≥ ·)

/-- Explicit unfolding of `SimpleGraph.nonLeafDegreeSeq`. -/
theorem nonLeafDegreeSeq_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.nonLeafDegreeSeq = (G.degreeMultiset.filter (2 ≤ ·)).sort (· ≥ ·) := rfl

@[simp]
theorem card_degreeMultiset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.degreeMultiset.card = Fintype.card V := by
  classical
  rw [G.degreeMultiset_eq_map, Multiset.card_map, Finset.card_val, Finset.card_univ]

/-- If a bijection `e : V ≃ W` preserves vertex degrees between `G` and `H`, then `G` and `H` have
the same `degreeMultiset`. -/
theorem degreeMultiset_eq_of_equiv_degree {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : V ≃ W) (hdeg : ∀ v : V, H.degree (e v) = G.degree v) :
    G.degreeMultiset = H.degreeMultiset := by
  rw [G.degreeMultiset_eq_map, H.degreeMultiset_eq_map]
  have huniv : (Finset.univ : Finset W).val = Finset.univ.val.map e := by
    exact congrArg Finset.val (Finset.map_univ_equiv e).symm
  rw [huniv, Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ ↦ (hdeg v).symm

/-- If a bijection `e : V ≃ W` preserves vertex degrees between `G` and `H`, then `G` and `H` have
the same `nonLeafDegreeSeq`. -/
theorem nonLeafDegreeSeq_eq_of_equiv_degree {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : V ≃ W) (hdeg : ∀ v : V, H.degree (e v) = G.degree v) :
    G.nonLeafDegreeSeq = H.nonLeafDegreeSeq := by
  rw [nonLeafDegreeSeq, nonLeafDegreeSeq, degreeMultiset_eq_of_equiv_degree e hdeg]

/-- Graph isomorphisms preserve `degreeMultiset`. -/
theorem Iso.degreeMultiset_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.degreeMultiset = H.degreeMultiset := by
  classical
  exact degreeMultiset_eq_of_equiv_degree e.toEquiv fun v ↦ e.degree_eq v

/-- Graph isomorphisms preserve `nonLeafDegreeSeq`. -/
theorem Iso.nonLeafDegreeSeq_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.nonLeafDegreeSeq = H.nonLeafDegreeSeq := by
  rw [nonLeafDegreeSeq, nonLeafDegreeSeq, e.degreeMultiset_eq]

/-- In a connected graph on a nontrivial finite vertex type, every vertex has positive degree. -/
theorem Connected.one_le_degree_of_nontrivial {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nontrivial V] (hG : G.Connected) (v : V) : 1 ≤ G.degree v := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ u _ huv _ =>
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv⟩

/-- Two finite trees of the same order have the same full `degreeMultiset` if and only if they have
the same descending `nonLeafDegreeSeq`. -/
theorem IsTree.degreeMultiset_eq_iff_nonLeafDegreeSeq_eq {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V = Fintype.card W) :
    T₁.degreeMultiset = T₂.degreeMultiset ↔ T₁.nonLeafDegreeSeq = T₂.nonLeafDegreeSeq := by
  classical
  refine ⟨fun h ↦ by rw [nonLeafDegreeSeq, nonLeafDegreeSeq, h], fun hseq ↦ ?_⟩
  have hfilt : T₁.degreeMultiset.filter (2 ≤ ·) = T₂.degreeMultiset.filter (2 ≤ ·) := by
    have h1 := Multiset.sort_eq (r := (· ≥ ·)) (T₁.degreeMultiset.filter (2 ≤ ·))
    have h2 := Multiset.sort_eq (r := (· ≥ ·)) (T₂.degreeMultiset.filter (2 ≤ ·))
    rw [← h1, ← h2]
    exact congrArg Multiset.ofList hseq
  by_cases hle : Fintype.card V ≤ 1
  · let _ : Nonempty V := hT₁.connected.nonempty
    let _ : Nonempty W := hT₂.connected.nonempty
    have hv1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    have hw1 : Fintype.card W = 1 := by omega
    let _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hv1.le
    let _ : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hw1.le
    have hdeg1 : ∀ v : V, T₁.degree v = 0 := fun v ↦
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
        ((T₁.mem_neighborFinset v u).mp hu).ne (Subsingleton.elim v u))
    have hdeg2 : ∀ w : W, T₂.degree w = 0 := fun w ↦
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
        ((T₂.mem_neighborFinset w u).mp hu).ne (Subsingleton.elim w u))
    rw [T₁.degreeMultiset_eq_map, T₂.degreeMultiset_eq_map]
    have hm1 : Finset.univ.val.map (fun v ↦ T₁.degree v) =
        Multiset.replicate (Fintype.card V) 0 :=
      Multiset.eq_replicate.mpr ⟨by simp, fun d hd ↦ by
        obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hd; exact hdeg1 v⟩
    have hm2 : Finset.univ.val.map (fun w ↦ T₂.degree w) =
        Multiset.replicate (Fintype.card W) 0 :=
      Multiset.eq_replicate.mpr ⟨by simp, fun d hd ↦ by
        obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hd; exact hdeg2 w⟩
    rw [hm1, hm2, hcard]
  · let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hrem1 : T₁.degreeMultiset.filter (fun d ↦ ¬(2 ≤ d)) =
        Multiset.replicate (Fintype.card V - (T₁.degreeMultiset.filter (2 ≤ ·)).card) 1 := by
      refine Multiset.eq_replicate.mpr ⟨?_, fun d hd ↦ ?_⟩
      · have hc := congrArg Multiset.card (Multiset.filter_add_not (2 ≤ ·) T₁.degreeMultiset)
        rw [Multiset.card_add, card_degreeMultiset] at hc
        omega
      · obtain ⟨hd_mem, hd_lt⟩ := Multiset.mem_filter.mp hd
        rw [T₁.degreeMultiset_eq_map] at hd_mem
        obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hd_mem
        have hpos := hT₁.connected.one_le_degree_of_nontrivial v
        omega
    have hrem2 : T₂.degreeMultiset.filter (fun d ↦ ¬(2 ≤ d)) =
        Multiset.replicate (Fintype.card W - (T₂.degreeMultiset.filter (2 ≤ ·)).card) 1 := by
      refine Multiset.eq_replicate.mpr ⟨?_, fun d hd ↦ ?_⟩
      · have hc := congrArg Multiset.card (Multiset.filter_add_not (2 ≤ ·) T₂.degreeMultiset)
        rw [Multiset.card_add, card_degreeMultiset] at hc
        omega
      · obtain ⟨hd_mem, hd_lt⟩ := Multiset.mem_filter.mp hd
        rw [T₂.degreeMultiset_eq_map] at hd_mem
        obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hd_mem
        have hpos := hT₂.connected.one_le_degree_of_nontrivial w
        omega
    rw [← Multiset.filter_add_not (2 ≤ ·) T₁.degreeMultiset,
      ← Multiset.filter_add_not (2 ≤ ·) T₂.degreeMultiset,
      hrem1, hrem2, hfilt, hcard]

end DegreeSequence

section PathSlices

/-- An injective vertex tuple `p : Fin (L + 1) → V` whose consecutive entries are adjacent in `G`,
parametrizing a simple path of length `L`. -/
def IsIndexedTreePath {V : Type*} (G : SimpleGraph V) {L : ℕ} (p : Fin (L + 1) → V) : Prop :=
  Function.Injective p ∧ ∀ i : Fin L, G.Adj (p i.castSucc) (p i.succ)

/-- Every simple walk `w : G.Walk u v` (`hw : w.IsPath`) induces an `IsIndexedTreePath` via
`i ↦ w.getVert i.val`. -/
theorem Walk.IsPath.isIndexedTreePath_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    {w : G.Walk u v} (hw : w.IsPath) :
    G.IsIndexedTreePath (L := w.length) (fun i : Fin (w.length + 1) ↦ w.getVert i.val) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ w.adj_getVert_succ i.isLt⟩
  ext
  have hi : i.val < w.support.length := by rw [Walk.length_support]; exact i.isLt
  have hj : j.val < w.support.length := by rw [Walk.length_support]; exact j.isLt
  have hget : w.support[i.val] = w.support[j.val] := by
    rw [← Walk.getVert_eq_support_getElem w (Nat.le_of_lt_succ i.isLt),
      ← Walk.getVert_eq_support_getElem w (Nat.le_of_lt_succ j.isLt)]
    exact hij
  exact (List.Nodup.getElem_inj_iff hw.support_nodup).mp hget

/-- Reversing an `IsIndexedTreePath` yields an `IsIndexedTreePath`. -/
theorem IsIndexedTreePath.rev {V : Type*} {G : SimpleGraph V} {L : ℕ} {p : Fin (L + 1) → V}
    (hp : G.IsIndexedTreePath p) :
    G.IsIndexedTreePath (fun i : Fin (L + 1) ↦ p i.rev) := by
  refine ⟨hp.1.comp Fin.rev_injective, fun i ↦ ?_⟩
  dsimp only
  rw [Fin.rev_castSucc, Fin.rev_succ]
  exact (hp.2 i.rev).symm

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

open scoped Classical in
/-- The *path-component slice* `G.pathSlice p r` at index `r : Fin (L + 1)` along a path `p`: the
vertices on `p r`'s side of both incident path edges (the connected component of `p r` when all
edges of `p` are removed from a tree). -/
noncomputable def pathSlice (G : SimpleGraph V) {L : ℕ}
    (p : Fin (L + 1) → V) (r : Fin (L + 1)) : Finset V :=
  (if hr0 : 0 < r.val then G.edgeSide (p r) (p ⟨r.val - 1, by omega⟩) else Finset.univ) ∩
    (if hrL : r.val < L then G.edgeSide (p r) (p ⟨r.val + 1, by omega⟩) else Finset.univ)

/-- Membership criterion for `SimpleGraph.pathSlice`. -/
theorem mem_pathSlice_iff (G : SimpleGraph V) {L : ℕ}
    (p : Fin (L + 1) → V) (r : Fin (L + 1)) (x : V) :
    x ∈ G.pathSlice p r ↔
      (∀ hr0 : 0 < r.val, x ∈ G.edgeSide (p r) (p ⟨r.val - 1, by omega⟩)) ∧
      (∀ hrL : r.val < L, x ∈ G.edgeSide (p r) (p ⟨r.val + 1, by omega⟩)) := by
  classical
  simp only [pathSlice, Finset.mem_inter]
  refine and_congr ?_ ?_
  · split_ifs with h0 <;> simp [h0]
  · split_ifs with hL <;> simp [hL]

/-- Each path vertex `p r` belongs to its own `pathSlice`. -/
theorem self_mem_pathSlice (G : SimpleGraph V) {L : ℕ}
    (p : Fin (L + 1) → V) (r : Fin (L + 1)) :
    p r ∈ G.pathSlice p r :=
  (mem_pathSlice_iff G p r (p r)).mpr
    ⟨fun _ ↦ self_mem_edgeSide G _ _, fun _ ↦ self_mem_edgeSide G _ _⟩

private lemma IsTree.edgeSide_consec_ssubset (hT : T.IsTree) {a b c : V}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hac : a ≠ c) :
    T.edgeSide a b ⊂ T.edgeSide b c := by
  classical
  have hbr_ab : T.IsBridge s(a, b) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab
  have ha_in : a ∈ T.edgeSide b c := by
    have hne : s(b, a) ≠ s(b, c) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hac h2
      · exact hbc.ne h1
    exact (hab.symm.mem_edgeSide_iff hne).mp (self_mem_edgeSide T b c)
  have hsub : T.edgeSide a b ⊆ T.edgeSide b c := by
    intro x hx
    obtain ⟨q⟩ := mem_edgeSide.mp hx
    suffices hwalk : ∀ {u v : V} (w : (T.deleteEdges {s(a, b)}).Walk u v),
        u ∈ T.edgeSide a b → u ∈ T.edgeSide b c → v ∈ T.edgeSide b c from
      hwalk q (self_mem_edgeSide T a b) ha_in
    intro u v w
    induction w with
    | nil => exact fun _ hubc ↦ hubc
    | @cons u m v hum rest ih =>
      intro huab hubc
      have hmab : m ∈ T.edgeSide a b :=
        mem_edgeSide.mpr ((mem_edgeSide.mp huab).trans hum.reachable)
      obtain ⟨hadj, _⟩ := deleteEdges_adj.mp hum
      have hne_bc : s(u, m) ≠ s(b, c) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact hbr_ab.notMem_edgeSide huab
        · exact hbr_ab.notMem_edgeSide hmab
      exact ih hmab ((hadj.mem_edgeSide_iff hne_bc).mp hubc)
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
  have hmem := self_mem_edgeSide T b c
  rw [← heq] at hmem
  exact hbr_ab.notMem_edgeSide hmem

private lemma IsTree.edgeSide_step_ssubset (hT : T.IsTree) {L : ℕ} {p : Fin (L + 1) → V}
    (hp : T.IsIndexedTreePath p) {i j : Fin L} (hij : i < j) :
    T.edgeSide (p i.castSucc) (p i.succ) ⊂ T.edgeSide (p j.castSucc) (p j.succ) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val = i.val + 1 + d := ⟨j.val - i.val - 1, by omega⟩
  induction d generalizing j with
  | zero =>
    have hsucc : i.succ = j.castSucc := by ext; simp; omega
    have hne : p i.castSucc ≠ p j.succ := fun h ↦ by
      have hval := congrArg Fin.val (hp.1 h)
      simp only [Fin.val_castSucc, Fin.val_succ] at hval
      omega
    rw [hsucc]
    exact hT.edgeSide_consec_ssubset (hsucc ▸ hp.2 i) (hp.2 j) hne
  | succ d ih =>
    let k : Fin L := ⟨i.val + 1 + d, by omega⟩
    have hik : i < k := by simp [k, Fin.lt_def]; omega
    have hsucc : k.succ = j.castSucc := by ext; simp [k]; omega
    have hne : p k.castSucc ≠ p j.succ := fun h ↦ by
      have hval := congrArg Fin.val (hp.1 h)
      simp only [k, Fin.val_castSucc, Fin.val_succ] at hval
      omega
    have hstep1 := ih hik rfl
    have hstep2 : T.edgeSide (p k.castSucc) (p k.succ) ⊂ T.edgeSide (p j.castSucc) (p j.succ) := by
      rw [hsucc]
      exact hT.edgeSide_consec_ssubset (hsucc ▸ hp.2 k) (hp.2 j) hne
    exact hstep1.trans hstep2

/-- Distinct path slices along an indexed path in a tree are pairwise disjoint. -/
theorem IsTree.disjoint_pathSlice (hT : T.IsTree) {L : ℕ} {p : Fin (L + 1) → V}
    (hp : T.IsIndexedTreePath p) {r₁ r₂ : Fin (L + 1)} (hne : r₁ ≠ r₂) :
    Disjoint (T.pathSlice p r₁) (T.pathSlice p r₂) := by
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  have hr1L : r₁.val < L := by omega
  have hr20 : 0 < r₂.val := by omega
  have hx_left := ((mem_pathSlice_iff T p r₁ x).mp hx1).2 hr1L
  have hx_right := ((mem_pathSlice_iff T p r₂ x).mp hx2).1 hr20
  let i₁ : Fin L := ⟨r₁.val, hr1L⟩
  let i₂ : Fin L := ⟨r₂.val - 1, by omega⟩
  have hi_le : i₁ ≤ i₂ := by simp [i₁, i₂, Fin.le_def]; omega
  have hx_i₁ : x ∈ T.edgeSide (p i₁.castSucc) (p i₁.succ) := hx_left
  have hx_i₂ : x ∈ T.edgeSide (p i₂.castSucc) (p i₂.succ) := by
    rcases eq_or_lt_of_le hi_le with heq | hlt_i
    · exact heq ▸ hx_i₁
    · exact (hT.edgeSide_step_ssubset hp hlt_i).subset hx_i₁
  have hs_eq : p i₂.succ = p r₂ := by congr 1; ext; simp [i₂]; omega
  have hc_eq : p i₂.castSucc = p ⟨r₂.val - 1, by omega⟩ := rfl
  rw [hs_eq, hc_eq] at hx_i₂
  exact Finset.disjoint_left.mp
    (hT.disjoint_edgeSide (hs_eq ▸ hp.2 i₂)) hx_i₂ hx_right

/-- For every edge `p i.castSucc ~ p i.succ` on an indexed tree path, the near side
`T.edgeSide (p i.castSucc) (p i.succ)` is the disjoint union of `T.pathSlice p r` over
`r ≤ i.castSucc`. -/
theorem IsTree.edgeSide_castSucc_eq_biUnion_pathSlice [DecidableEq V] (hT : T.IsTree) {L : ℕ}
    {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p) (i : Fin L) :
    T.edgeSide (p i.castSucc) (p i.succ) =
      (Finset.univ.filter (· ≤ i.castSucc)).biUnion (T.pathSlice p) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hx ↦ ?_, fun ⟨r, hri, hxr⟩ ↦ ?_⟩
  · let S := (Finset.univ : Finset (Fin L)).filter fun j ↦ x ∈ T.edgeSide (p j.castSucc) (p j.succ)
    have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩⟩
    let j₀ := S.min' hS
    have hj₀_mem : x ∈ T.edgeSide (p j₀.castSucc) (p j₀.succ) :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hj₀_le : j₀ ≤ i := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)
    refine ⟨j₀.castSucc, Fin.castSucc_le_castSucc_iff.mpr hj₀_le, ?_⟩
    rw [mem_pathSlice_iff]
    refine ⟨fun h0 ↦ ?_, fun _ ↦ hj₀_mem⟩
    have hj₀_pos : 0 < j₀.val := h0
    let j_prev : Fin L := ⟨j₀.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j₀.isLt⟩
    have hj_lt : j_prev < j₀ := by simp [j_prev, Fin.lt_def]; omega
    have hnot_prev : j_prev ∉ S := fun hm ↦ not_le_of_gt hj_lt (Finset.min'_le S j_prev hm)
    have hx_not : x ∉ T.edgeSide (p j_prev.castSucc) (p j_prev.succ) := fun h ↦
      hnot_prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hx_rev : x ∈ T.edgeSide (p j_prev.succ) (p j_prev.castSucc) :=
      ((hT.connected.preconnected _ x).mem_edgeSide_or_mem_edgeSide).resolve_left hx_not
    have hs1 : j_prev.succ = j₀.castSucc := by ext; simp [j_prev]; omega
    have hs2 : j_prev.castSucc = ⟨j₀.castSucc.val - 1, by omega⟩ := rfl
    rwa [hs1, hs2] at hx_rev
  · have hrL : r.val < L := lt_of_le_of_lt hri i.isLt
    have hxr_right := ((mem_pathSlice_iff T p r x).mp hxr).2 hrL
    let j : Fin L := ⟨r.val, hrL⟩
    have hji : j ≤ i := hri
    have hxj : x ∈ T.edgeSide (p j.castSucc) (p j.succ) := hxr_right
    rcases eq_or_lt_of_le hji with heq | hlt
    · exact heq ▸ hxj
    · exact (hT.edgeSide_step_ssubset hp hlt).subset hxj

/-- The path slices `T.pathSlice p r` partition `Finset.univ`. -/
theorem IsTree.biUnion_pathSlice_eq_univ [DecidableEq V] (hT : T.IsTree) {L : ℕ}
    {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p) :
    Finset.univ.biUnion (T.pathSlice p) = Finset.univ := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨0, (mem_pathSlice_iff T p 0 x).mpr ⟨fun h ↦ (Nat.not_lt_zero _ h).elim,
      fun h ↦ (Nat.not_lt_zero _ h).elim⟩⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    let lastEdge : Fin L := ⟨L - 1, by omega⟩
    rcases (hT.connected.preconnected (p lastEdge.castSucc) x).mem_edgeSide_or_mem_edgeSide
      (v := p lastEdge.succ) with hx | hx
    · rw [hT.edgeSide_castSucc_eq_biUnion_pathSlice hp lastEdge] at hx
      obtain ⟨r, _, hxr⟩ := Finset.mem_biUnion.mp hx
      exact ⟨r, hxr⟩
    · refine ⟨Fin.last L,
        (mem_pathSlice_iff T p (Fin.last L) x).mpr ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩⟩
      have hsucc : lastEdge.succ = Fin.last L := by ext; simp [lastEdge]; omega
      have hcast : lastEdge.castSucc = ⟨(Fin.last L).val - 1, by omega⟩ := rfl
      rwa [hsucc, hcast] at hx

/-- For every edge `p i.castSucc ~ p i.succ` on an indexed tree path, the far side
`T.edgeSide (p i.succ) (p i.castSucc)` is the disjoint union of `T.pathSlice p r` over
`i.succ ≤ r`. -/
theorem IsTree.edgeSide_succ_eq_biUnion_pathSlice [DecidableEq V] (hT : T.IsTree) {L : ℕ}
    {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p) (i : Fin L) :
    T.edgeSide (p i.succ) (p i.castSucc) =
      (Finset.univ.filter (i.succ ≤ ·)).biUnion (T.pathSlice p) := by
  ext x
  have hpart := hT.biUnion_pathSlice_eq_univ hp
  have hnear := hT.edgeSide_castSucc_eq_biUnion_pathSlice hp i
  have hdisj_sides := hT.disjoint_edgeSide (hp.2 i)
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hx_univ : x ∈ Finset.univ.biUnion (T.pathSlice p) := by rw [hpart]; exact Finset.mem_univ x
    obtain ⟨r, _, hxr⟩ := Finset.mem_biUnion.mp hx_univ
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩, hxr⟩
    by_contra hnot
    have hr_le : r ≤ i.castSucc := by
      have : r < i.succ := not_le.mp hnot
      exact Fin.le_castSucc_iff.mpr this
    have hx_near : x ∈ T.edgeSide (p i.castSucc) (p i.succ) := by
      rw [hnear]
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_le⟩, hxr⟩
    exact Finset.disjoint_left.mp hdisj_sides hx_near hx
  · obtain ⟨r, hr_filt, hxr⟩ := Finset.mem_biUnion.mp hx
    have hr_ge : i.succ ≤ r := (Finset.mem_filter.mp hr_filt).2
    refine ((hT.connected.preconnected _ x).mem_edgeSide_or_mem_edgeSide).resolve_left fun hxn ↦ ?_
    rw [hnear] at hxn
    obtain ⟨s, hs_filt, hxs⟩ := Finset.mem_biUnion.mp hxn
    have hs_le : s ≤ i.castSucc := (Finset.mem_filter.mp hs_filt).2
    have hsr : s ≠ r := by
      intro heq
      rw [heq] at hs_le
      exact absurd (hr_ge.trans hs_le) (not_le_of_gt i.castSucc_lt_succ)
    exact Finset.disjoint_left.mp (hT.disjoint_pathSlice hp hsr) hxs hxr

/-- Cardinality of `T.edgeSide (p i.castSucc) (p i.succ)` as the prefix sum of path-slice
cardinalities. -/
theorem IsTree.card_edgeSide_castSucc_eq_sum_pathSlice (hT : T.IsTree) {L : ℕ}
    {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p) (i : Fin L) :
    (T.edgeSide (p i.castSucc) (p i.succ)).card =
      ∑ r ∈ Finset.univ.filter (· ≤ i.castSucc), (T.pathSlice p r).card := by
  classical
  rw [hT.edgeSide_castSucc_eq_biUnion_pathSlice hp i]
  exact Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ hT.disjoint_pathSlice hp hne

/-- Cardinality of `T.edgeSide (p i.succ) (p i.castSucc)` as the suffix sum of path-slice
cardinalities. -/
theorem IsTree.card_edgeSide_succ_eq_sum_pathSlice (hT : T.IsTree) {L : ℕ}
    {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p) (i : Fin L) :
    (T.edgeSide (p i.succ) (p i.castSucc)).card =
      ∑ r ∈ Finset.univ.filter (i.succ ≤ ·), (T.pathSlice p r).card := by
  classical
  rw [hT.edgeSide_succ_eq_biUnion_pathSlice hp i]
  exact Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ hT.disjoint_pathSlice hp hne

/-- Sum of all path-slice cardinalities along a tree path equals `Fintype.card V`. -/
theorem IsTree.sum_card_pathSlice (hT : T.IsTree) {L : ℕ}
    {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p) :
    ∑ r : Fin (L + 1), (T.pathSlice p r).card = Fintype.card V := by
  classical
  rw [← Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ hT.disjoint_pathSlice hp hne),
    hT.biUnion_pathSlice_eq_univ hp, Finset.card_univ]

/-- If `1 ≤ L` and `p 0` has degree `1`, then `T.pathSlice p 0 = {p 0}`. -/
theorem IsTree.pathSlice_zero_eq_singleton_of_degree_eq_one [DecidableRel T.Adj]
    {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p)
    (hdeg : T.degree (p 0) = 1) :
    T.pathSlice p 0 = {p 0} := by
  classical
  have hadj0 : T.Adj (p 0) (p ⟨1, by omega⟩) := hp.2 ⟨0, hL⟩
  have huniq : ∀ y : V, T.Adj (p 0) y → y = p ⟨1, by omega⟩ := by
    intro y hy
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdeg : (T.neighborFinset (p 0)).card = 1)
    have hyw : y = w := Finset.mem_singleton.mp (hw ▸ (T.mem_neighborFinset (p 0) y).mpr hy)
    have hp1w : p ⟨1, by omega⟩ = w :=
      Finset.mem_singleton.mp (hw ▸ (T.mem_neighborFinset (p 0) _).mpr hadj0)
    exact hyw.trans hp1w.symm
  ext x
  rw [mem_pathSlice_iff, Finset.mem_singleton, ← Finset.mem_singleton (a := p 0),
    ← edgeSide_eq_singleton huniq]
  exact ⟨fun h ↦ h.2 hL, fun hx ↦ ⟨fun h ↦ (Nat.not_lt_zero _ h).elim, fun _ ↦ hx⟩⟩

/-- If `1 ≤ L` and `p (Fin.last L)` has degree `1`, then
`T.pathSlice p (Fin.last L) = {p (Fin.last L)}`. -/
theorem IsTree.pathSlice_last_eq_singleton_of_degree_eq_one [DecidableRel T.Adj]
    {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p)
    (hdeg : T.degree (p (Fin.last L)) = 1) :
    T.pathSlice p (Fin.last L) = {p (Fin.last L)} := by
  classical
  have hadjL : T.Adj (p (Fin.last L)) (p ⟨L - 1, by omega⟩) := by
    have hstep := (hp.2 ⟨L - 1, by omega⟩).symm
    have hs : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := by ext; simp; omega
    rwa [hs] at hstep
  have huniq : ∀ y : V, T.Adj (p (Fin.last L)) y → y = p ⟨L - 1, by omega⟩ := by
    intro y hy
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdeg : (T.neighborFinset (p (Fin.last L))).card = 1)
    have hyw : y = w := Finset.mem_singleton.mp (hw ▸ (T.mem_neighborFinset _ y).mpr hy)
    have hpLw : p ⟨L - 1, by omega⟩ = w :=
      Finset.mem_singleton.mp (hw ▸ (T.mem_neighborFinset _ _).mpr hadjL)
    exact hyw.trans hpLw.symm
  ext x
  rw [mem_pathSlice_iff, Finset.mem_singleton, ← Finset.mem_singleton (a := p (Fin.last L)),
    ← edgeSide_eq_singleton huniq]
  exact ⟨fun h ↦ h.1 hL, fun hx ↦ ⟨fun _ ↦ hx, fun h ↦ by simp at h⟩⟩

/-- In a tree `T`, for any edge `a ~ b` that is not an edge of an indexed path `p`, either all
vertices of `p` lie in `T.edgeSide a b` or all vertices of `p` lie in `T.edgeSide b a`. -/
theorem IsTree.forall_mem_edgeSide_of_not_path_edge (hT : T.IsTree) {L : ℕ}
    {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p) {a b : V}
    (hnot : ∀ i : Fin L, s(a, b) ≠ s(p i.castSucc, p i.succ)) :
    (∀ r : Fin (L + 1), p r ∈ T.edgeSide a b) ∨
      (∀ r : Fin (L + 1), p r ∈ T.edgeSide b a) := by
  have hstep : ∀ (u v : V), (∀ i : Fin L, s(u, v) ≠ s(p i.castSucc, p i.succ)) →
      p 0 ∈ T.edgeSide u v → ∀ r : Fin (L + 1), p r ∈ T.edgeSide u v := by
    intro u v hne_uv h0 ⟨m, hm⟩
    induction m with
    | zero => exact h0
    | succ m ih =>
      let idx : Fin L := ⟨m, by omega⟩
      have hm_mem : p idx.castSucc ∈ T.edgeSide u v := ih (by omega)
      exact ((hp.2 idx).mem_edgeSide_iff (hne_uv idx).symm).mp hm_mem
  rcases (hT.connected.preconnected a (p 0)).mem_edgeSide_or_mem_edgeSide (v := b) with h0 | h0
  · exact Or.inl (hstep a b hnot h0)
  · refine Or.inr (hstep b a (fun i ↦ ?_) h0)
    rw [Sym2.eq_swap]
    exact hnot i

end PathSlices

section TailSwap

/-- The *tail-swap 2-switch* `G.tailSwapGraph y y' x x'` replacing edges `s(y, y')` and `s(x, x')`
with `s(y, x')` and `s(x, y')`. -/
def tailSwapGraph {V : Type*} (G : SimpleGraph V) (y y' x x' : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((G.Adj u v ∧ s(u, v) ≠ s(y, y') ∧ s(u, v) ≠ s(x, x')) ∨
    s(u, v) = s(y, x') ∨ s(u, v) = s(x, y'))
  symm := ⟨fun u v h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rw [Sym2.eq_swap (a := v) (b := u)]
    rcases h.2 with ⟨hadj, h1, h2⟩ | h1 | h2
    · exact Or.inl ⟨hadj.symm, h1, h2⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem tailSwapGraph_adj {V : Type*} (G : SimpleGraph V) (y y' x x' u v : V) :
    (G.tailSwapGraph y y' x x').Adj u v ↔
      u ≠ v ∧ ((G.Adj u v ∧ s(u, v) ≠ s(y, y') ∧ s(u, v) ≠ s(x, x')) ∨
        s(u, v) = s(y, x') ∨ s(u, v) = s(x, y')) := Iff.rfl

/-- Swapping the two endpoint pairs `(y, y')` and `(x, x')` leaves `tailSwapGraph` invariant. -/
theorem tailSwapGraph_symm_args {V : Type*} (G : SimpleGraph V) (y y' x x' : V) :
    G.tailSwapGraph x x' y y' = G.tailSwapGraph y y' x x' := by
  ext u v
  simp only [tailSwapGraph_adj]
  tauto

/-- Reversing the orientation of both switched edges `(y, y')` and `(x, x')` leaves
`tailSwapGraph` invariant. -/
theorem tailSwapGraph_flip_ends {V : Type*} (G : SimpleGraph V) (y y' x x' : V) :
    G.tailSwapGraph y' y x' x = G.tailSwapGraph y y' x x' := by
  ext u v
  simp only [tailSwapGraph_adj]
  rw [Sym2.eq_swap (a := y') (b := y), Sym2.eq_swap (a := x') (b := x),
    Sym2.eq_swap (a := y') (b := x), Sym2.eq_swap (a := x') (b := y)]
  tauto

variable {V : Type*} [Fintype V]

private lemma degree_tailSwapGraph_at_first {G : SimpleGraph V}
    {y y' x x' : V} [DecidableRel G.Adj] [DecidableRel (G.tailSwapGraph y y' x x').Adj]
    (hyy' : G.Adj y y') (hy_ne_x : y ≠ x) (hy_ne_x' : y ≠ x') (hnot_yx' : ¬G.Adj y x') :
    (G.tailSwapGraph y y' x x').degree y = G.degree y := by
  classical
  let H := G.tailSwapGraph y y' x x'
  have hset : H.neighborFinset y = insert x' ((G.neighborFinset y).erase y') := by
    ext w
    rw [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset,
      tailSwapGraph_adj]
    constructor
    · rintro ⟨_, ⟨hadj, h1, _⟩ | h_yx' | h_xy'⟩
      · exact Or.inr ⟨fun hwy' ↦ h1 (hwy' ▸ rfl), hadj⟩
      · rcases Sym2.eq_iff.mp h_yx' with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact Or.inl rfl
        · exact (hy_ne_x' h1).elim
      · rcases Sym2.eq_iff.mp h_xy' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hy_ne_x h1).elim
        · exact (hyy'.ne h1).elim
    · rintro (rfl | ⟨hne_y', hadj⟩)
      · exact ⟨hy_ne_x', Or.inr (Or.inl rfl)⟩
      · refine ⟨hadj.ne, Or.inl ⟨hadj, ?_, ?_⟩⟩
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact hne_y' rfl
          · exact hyy'.ne h1
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hy_ne_x h1
          · exact hy_ne_x' h1
  have hx'_not : x' ∉ (G.neighborFinset y).erase y' := by
    rw [Finset.mem_erase, G.mem_neighborFinset]
    exact fun h ↦ hnot_yx' h.2
  calc
    H.degree y = (insert x' ((G.neighborFinset y).erase y')).card := by
      change (H.neighborFinset y).card = _
      rw [hset]
    _ = ((G.neighborFinset y).erase y').card + 1 := Finset.card_insert_of_notMem hx'_not
    _ = G.degree y := Finset.card_erase_add_one ((G.mem_neighborFinset y y').mpr hyy')

private lemma IsTree.tailSwap_nonadj {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 3) → W} (hp : T.IsIndexedTreePath p) :
    ¬T.Adj (p 1) (p ⟨L + 2, by omega⟩) ∧ ¬T.Adj (p ⟨L + 1, by omega⟩) (p 0) := by
  let _ : Fintype W := Fintype.ofFinite W
  have hp_ne : ∀ (a b : Fin (L + 3)), a.val ≠ b.val → p a ≠ p b := fun a b h heq ↦
    h (congrArg Fin.val (hp.1 heq))
  have hval1 : (1 : Fin (L + 3)).val = 1 := Nat.mod_eq_of_lt (a := 1) (b := L + 3) (by omega)
  refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
  · have hy_mem : p 1 ∈ T.pathSlice p 1 := self_mem_pathSlice T p 1
    have hne_s : s(p ⟨L + 2, by omega⟩, p 1) ≠ s(p ⟨L + 2, by omega⟩, p ⟨L + 1, by omega⟩) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hp_ne 1 ⟨L + 1, by omega⟩ (by rw [hval1]; dsimp; omega) h2
      · exact hp_ne ⟨L + 2, by omega⟩ ⟨L + 1, by omega⟩ (by dsimp; omega) h1
    have hy_in : p 1 ∈ T.edgeSide (p ⟨L + 2, by omega⟩) (p ⟨L + 1, by omega⟩) :=
      (hadj.symm.mem_edgeSide_iff (u := p ⟨L + 2, by omega⟩) (v := p ⟨L + 1, by omega⟩)
        hne_s).mp (self_mem_edgeSide T _ _)
    have hx_slice : p 1 ∈ T.pathSlice p (Fin.last (L + 2)) :=
      (mem_pathSlice_iff T p (Fin.last (L + 2)) (p 1)).mpr ⟨fun _ ↦ hy_in, fun h ↦ by simp at h⟩
    exact Finset.disjoint_left.mp
      (hT.disjoint_pathSlice hp (fun h ↦ by
        have hv := congrArg Fin.val h; rw [hval1] at hv; dsimp [Fin.last] at hv; omega))
      hy_mem hx_slice
  · have hx_mem : p ⟨L + 1, by omega⟩ ∈ T.pathSlice p ⟨L + 1, by omega⟩ :=
      self_mem_pathSlice T p _
    have hne_s : s(p 0, p ⟨L + 1, by omega⟩) ≠ s(p 0, p 1) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hp_ne ⟨L + 1, by omega⟩ 1 (by rw [hval1]; dsimp; omega) h2
      · exact hp_ne 0 1 (by rw [hval1]; simp) h1
    have hx_in : p ⟨L + 1, by omega⟩ ∈ T.edgeSide (p 0) (p 1) :=
      (hadj.symm.mem_edgeSide_iff (u := p 0) (v := p 1) hne_s).mp (self_mem_edgeSide T _ _)
    have hx_slice : p ⟨L + 1, by omega⟩ ∈ T.pathSlice p 0 :=
      (mem_pathSlice_iff T p 0 _).mpr ⟨fun h ↦ (Nat.not_lt_zero _ h).elim, fun _ ↦ hx_in⟩
    exact Finset.disjoint_left.mp
      (hT.disjoint_pathSlice hp (fun h ↦ by have := congrArg Fin.val h; simp at this))
      hx_mem hx_slice

/-- Along an indexed tree path `p : Fin (L + 3) → V` (`1 ≤ L`), `tailSwapGraph` preserves the
degree of every vertex. -/
theorem IsTree.degree_tailSwapGraph {T : SimpleGraph V} (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L)
    {p : Fin (L + 3) → V} (hp : T.IsIndexedTreePath p)
    [DecidableRel T.Adj]
    [DecidableRel (T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)).Adj]
    (v : V) :
    (T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)).degree v =
      T.degree v := by
  obtain ⟨hnot_yx', hnot_xy'⟩ := hT.tailSwap_nonadj hL hp
  have hp_ne : ∀ (a b : Fin (L + 3)), a.val ≠ b.val → p a ≠ p b := fun a b h heq ↦
    h (congrArg Fin.val (hp.1 heq))
  have hyy' : T.Adj (p 1) (p 0) := (hp.2 0).symm
  have hxx' : T.Adj (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩) := hp.2 ⟨L + 1, by omega⟩
  have hy_ne_x : p 1 ≠ p ⟨L + 1, by omega⟩ := hp_ne 1 ⟨L + 1, by omega⟩ (by simp; omega)
  have hy_ne_x' : p 1 ≠ p ⟨L + 2, by omega⟩ := hp_ne 1 ⟨L + 2, by omega⟩ (by simp)
  have hx_ne_y' : p ⟨L + 1, by omega⟩ ≠ p 0 := hp_ne ⟨L + 1, by omega⟩ 0 (by simp)
  have hy'_ne_x' : p 0 ≠ p ⟨L + 2, by omega⟩ := hp_ne 0 ⟨L + 2, by omega⟩ (by simp)
  have hcongr_deg : ∀ {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
      G₁ = G₂ → ∀ u : V, G₁.degree u = G₂.degree u := by
    rintro G₁ _ _ _ rfl u; congr 1; exact Subsingleton.elim _ _
  by_cases hvy : v = p 1
  · subst hvy
    exact degree_tailSwapGraph_at_first hyy' hy_ne_x hy_ne_x' hnot_yx'
  · by_cases hvx : v = p ⟨L + 1, by omega⟩
    · subst hvx
      let H := T.tailSwapGraph (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩) (p 1) (p 0)
      let _ : DecidableRel H.Adj := Classical.decRel H.Adj
      have hd : H.degree (p ⟨L + 1, by omega⟩) = T.degree (p ⟨L + 1, by omega⟩) :=
        degree_tailSwapGraph_at_first hxx' hy_ne_x.symm hx_ne_y' hnot_xy'
      exact (hcongr_deg (T.tailSwapGraph_symm_args _ _ _ _).symm _).trans hd
    · by_cases hvy' : v = p 0
      · subst hvy'
        let H := T.tailSwapGraph (p 0) (p 1) (p ⟨L + 2, by omega⟩) (p ⟨L + 1, by omega⟩)
        let _ : DecidableRel H.Adj := Classical.decRel H.Adj
        have hd : H.degree (p 0) = T.degree (p 0) :=
          degree_tailSwapGraph_at_first hyy'.symm hy'_ne_x' hx_ne_y'.symm (fun h ↦ hnot_xy' h.symm)
        exact (hcongr_deg (T.tailSwapGraph_flip_ends _ _ _ _).symm _).trans hd
      · by_cases hvx' : v = p ⟨L + 2, by omega⟩
        · subst hvx'
          let H := T.tailSwapGraph (p ⟨L + 2, by omega⟩) (p ⟨L + 1, by omega⟩) (p 0) (p 1)
          let _ : DecidableRel H.Adj := Classical.decRel H.Adj
          have hd : H.degree (p ⟨L + 2, by omega⟩) = T.degree (p ⟨L + 2, by omega⟩) :=
            degree_tailSwapGraph_at_first hxx'.symm hy'_ne_x'.symm hy_ne_x'.symm
              (fun h ↦ hnot_yx' h.symm)
          have heq : H = T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩) :=
            (T.tailSwapGraph_symm_args _ _ _ _).trans (T.tailSwapGraph_flip_ends _ _ _ _)
          exact (hcongr_deg heq.symm _).trans hd
        · let H := T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)
          have hset : H.neighborFinset v = T.neighborFinset v := by
            ext w
            rw [H.mem_neighborFinset, T.mem_neighborFinset, tailSwapGraph_adj]
            constructor
            · rintro ⟨_, ⟨hadj, _, _⟩ | h1 | h2⟩
              · exact hadj
              · rcases Sym2.eq_iff.mp h1 with ⟨h, _⟩ | ⟨h, _⟩
                · exact (hvy h).elim
                · exact (hvx' h).elim
              · rcases Sym2.eq_iff.mp h2 with ⟨h, _⟩ | ⟨h, _⟩
                · exact (hvx h).elim
                · exact (hvy' h).elim
            · intro hadj
              refine ⟨hadj.ne, Or.inl ⟨hadj, ?_, ?_⟩⟩ <;> intro heq <;>
                rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
              · exact hvy h
              · exact hvy' h
              · exact hvx h
              · exact hvx' h
          exact congrArg Finset.card hset

/-- Along an indexed tree path `p : Fin (L + 3) → V` (`1 ≤ L`), `tailSwapGraph` produces a tree. -/
theorem IsTree.isTree_tailSwapGraph {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 3) → W} (hp : T.IsIndexedTreePath p) :
    (T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)).IsTree := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let T' := T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)
  let _ : Nonempty W := hT.connected.nonempty
  have hp_ne : ∀ (a b : Fin (L + 3)), a.val ≠ b.val → p a ≠ p b := fun a b h heq ↦
    h (congrArg Fin.val (hp.1 heq))
  have hadj_yx' : T'.Adj (p 1) (p ⟨L + 2, by omega⟩) :=
    (tailSwapGraph_adj T _ _ _ _ _ _).mpr
      ⟨hp_ne 1 ⟨L + 2, by omega⟩ (by simp), Or.inr (Or.inl rfl)⟩
  have hadj_xy' : T'.Adj (p ⟨L + 1, by omega⟩) (p 0) :=
    (tailSwapGraph_adj T _ _ _ _ _ _).mpr
      ⟨hp_ne ⟨L + 1, by omega⟩ 0 (by simp), Or.inr (Or.inr rfl)⟩
  have hspine_reach : ∀ k : ℕ, (hk : k ≤ L) → T'.Reachable (p 1) (p ⟨k + 1, by omega⟩) := by
    intro k hk
    induction k with
    | zero => exact Reachable.refl (p 1)
    | succ k ih =>
      let idx : Fin (L + 2) := ⟨k + 1, by omega⟩
      have hstep_T : T.Adj (p idx.castSucc) (p idx.succ) := hp.2 idx
      have hstep_T' : T'.Adj (p ⟨k + 1, by omega⟩) (p ⟨k + 2, by omega⟩) := by
        rw [tailSwapGraph_adj]
        refine ⟨hstep_T.ne, Or.inl ⟨hstep_T, ?_, ?_⟩⟩
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hp_ne ⟨k + 2, by omega⟩ 0 (by simp) h2
          · exact hp_ne ⟨k + 1, by omega⟩ 0 (by simp) h1
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hp_ne ⟨k + 2, by omega⟩ ⟨L + 2, by omega⟩ (by simp; omega) h2
          · exact hp_ne ⟨k + 1, by omega⟩ ⟨L + 2, by omega⟩ (by simp; omega) h1
      exact (ih (by omega)).trans hstep_T'.reachable
  have hxy_reach : T'.Reachable (p 1) (p ⟨L + 1, by omega⟩) := hspine_reach L le_rfl
  have hedge_reach : ∀ {a b : W}, T.Adj a b → T'.Reachable a b := by
    intro a b hab
    by_cases h1 : s(a, b) = s(p 1, p 0)
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy_reach.trans hadj_xy'.reachable
      · exact (hxy_reach.trans hadj_xy'.reachable).symm
    · by_cases h2 : s(a, b) = s(p ⟨L + 1, by omega⟩, p ⟨L + 2, by omega⟩)
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy_reach.symm.trans hadj_yx'.reachable
        · exact (hxy_reach.symm.trans hadj_yx'.reachable).symm
      · exact Adj.reachable ((tailSwapGraph_adj T _ _ _ _ a b).mpr ⟨hab.ne, Or.inl ⟨hab, h1, h2⟩⟩)
  have hpre : T'.Preconnected := fun u v ↦ by
    obtain ⟨q⟩ := hT.connected.preconnected u v
    induction q with
    | nil => exact Reachable.refl _
    | cons hab _ ih => exact (hedge_reach hab).trans ih
  have hdeg_sum : 2 * T'.edgeFinset.card = 2 * T.edgeFinset.card := by
    rw [← T'.sum_degrees_eq_twice_card_edges, ← T.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_congr rfl fun v _ ↦ hT.degree_tailSwapGraph hL hp v
  have hcard_T : T.edgeFinset.card + 1 = Fintype.card W := hT.card_edgeFinset
  exact isTree_of_connected_of_card_edgeFinset (G := T') ⟨hpre⟩ (by omega)

private lemma sum_linear_weights_fin (L : ℕ) (m : Fin (L + 1) → ℤ) :
    (∑ i : Fin L,
      ((∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ i.val < j.val), m j) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val), m j)) =
      ∑ j : Fin (L + 1), (2 * (j.val : ℤ) - L) * m j := by
  have hterm : ∀ i : Fin L,
      (∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ i.val < j.val), m j) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val), m j) =
      ∑ j : Fin (L + 1), if i.val < j.val then m j else -m j := by
    intro i
    have huniv : (Finset.univ : Finset (Fin (L + 1))) =
        Finset.univ.filter (fun j : Fin (L + 1) ↦ i.val < j.val) ∪
          Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (L + 1) ↦ i.val < j.val))
        (Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val)) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    conv_rhs => rw [huniv, Finset.sum_union hdisj]
    have h1 : (∑ x ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ i.val < j.val),
        if i.val < x.val then m x else -m x) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ i.val < j.val), m j :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    have h2 : (∑ x ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val),
        if i.val < x.val then m x else -m x) =
        -(∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val), m j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x hx ↦ by
        simp [not_lt.mpr (Finset.mem_filter.mp hx).2]
    rw [h1, h2, sub_eq_add_neg]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit : (Finset.univ : Finset (Fin L)) =
      Finset.univ.filter (fun i : Fin L ↦ i.val < j.val) ∪
        Finset.univ.filter (fun i : Fin L ↦ j.val ≤ i.val) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin L ↦ i.val < j.val))
      (Finset.univ.filter (fun i : Fin L ↦ j.val ≤ i.val)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hcard_lt : (Finset.univ.filter (fun i : Fin L ↦ i.val < j.val)).card = j.val := by
    have hjL : j.val ≤ L := Nat.le_of_lt_succ j.isLt
    have hbij : Finset.univ.filter (fun i : Fin L ↦ i.val < j.val) =
        (Finset.range j.val).attach.map
          ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) hjL⟩,
            fun k1 k2 h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach]
      exact ⟨fun hi ↦ ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩,
        fun ⟨k, hk_eq⟩ ↦ hk_eq ▸ Finset.mem_range.mp k.2⟩
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hcard_tot : (Finset.univ.filter (fun i : Fin L ↦ i.val < j.val)).card +
      (Finset.univ.filter (fun i : Fin L ↦ j.val ≤ i.val)).card = L := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, Finset.card_fin]
  conv_lhs => rw [hsplit, Finset.sum_union hdisj]
  have hs1 : (∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.val < j.val),
      if i.val < j.val then m j else -m j) = (j.val : ℤ) * m j := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.val < j.val),
        (if i.val < j.val then m j else -m j) = m j := fun i hi ↦ by
      simp [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard_lt]
  have hs2 : (∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ j.val ≤ i.val),
      if i.val < j.val then m j else -m j) = -(((L - j.val : ℕ) : ℤ) * m j) := by
    have hge : (Finset.univ.filter (fun i : Fin L ↦ j.val ≤ i.val)).card = L - j.val := by omega
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin L ↦ j.val ≤ i.val),
        (if i.val < j.val then m j else -m j) = -m j := fun i hi ↦ by
      simp [not_lt.mpr (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hge]
    ring
  rw [hs1, hs2, Int.ofNat_sub (Nat.le_of_lt_succ j.isLt)]
  ring

private lemma IsTree.tailSwap_edgeSide_ends {T : SimpleGraph V} (hT : T.IsTree)
    {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 3) → V} (hp : T.IsIndexedTreePath p) :
    (T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)).edgeSide
        (p ⟨L + 2, by omega⟩) (p 1) =
        T.edgeSide (p ⟨L + 2, by omega⟩) (p ⟨L + 1, by omega⟩) ∧
      (T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)).edgeSide
        (p 0) (p ⟨L + 1, by omega⟩) = T.edgeSide (p 0) (p 1) := by
  let T' := T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)
  have hT' : T'.IsTree := hT.isTree_tailSwapGraph hL hp
  have hx'_slice : T.edgeSide (p ⟨L + 2, by omega⟩) (p ⟨L + 1, by omega⟩) =
      T.pathSlice p (Fin.last (L + 2)) := by
    ext z; rw [mem_pathSlice_iff]
    exact ⟨fun hz ↦ ⟨fun _ ↦ hz, fun h ↦ by simp at h⟩, fun h ↦ h.1 (by simp)⟩
  have hy'_slice : T.edgeSide (p 0) (p 1) = T.pathSlice p 0 := by
    ext z; rw [mem_pathSlice_iff]
    exact ⟨fun hz ↦ ⟨fun h ↦ (Nat.not_lt_zero _ h).elim, fun _ ↦ hz⟩,
      fun h ↦ h.2 (by simp)⟩
  have hnot_x' : ∀ r : Fin (L + 3), r ≠ Fin.last (L + 2) →
      p r ∉ T.edgeSide (p ⟨L + 2, by omega⟩) (p ⟨L + 1, by omega⟩) := fun r hr hz ↦
    Finset.disjoint_left.mp (hT.disjoint_pathSlice hp hr) (self_mem_pathSlice T p r)
      (hx'_slice ▸ hz)
  have hnot_y' : ∀ r : Fin (L + 3), r ≠ 0 → p r ∉ T.edgeSide (p 0) (p 1) := fun r hr hz ↦
    Finset.disjoint_left.mp (hT.disjoint_pathSlice hp hr) (self_mem_pathSlice T p r)
      (hy'_slice ▸ hz)
  refine ⟨?_, ?_⟩
  · refine edgeSide_eq_of_forall_adj hT'.connected.preconnected (self_mem_edgeSide T _ _)
      (hnot_x' 1 (fun h ↦ by have := congrArg Fin.val h; simp at this)) fun u v huv hne ↦ ?_
    rcases (tailSwapGraph_adj T _ _ _ _ u v).mp huv with ⟨_, ⟨hadj, _, hnot_xx'⟩ | h_yx' | h_xy'⟩
    · exact hadj.mem_edgeSide_iff (u := p ⟨L + 2, by omega⟩) (v := p ⟨L + 1, by omega⟩)
        (fun h ↦ hnot_xx' (h.trans Sym2.eq_swap))
    · rcases Sym2.eq_iff.mp h_yx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hne Sym2.eq_swap).elim
      · exact (hne rfl).elim
    · have hx_out := hnot_x' ⟨L + 1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; simp at this)
      have hy'_out := hnot_x' 0 (fun h ↦ by have := congrArg Fin.val h; simp at this)
      rcases Sym2.eq_iff.mp h_xy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hx_out, hy'_out]
      · simp [hx_out, hy'_out]
  · refine edgeSide_eq_of_forall_adj hT'.connected.preconnected (self_mem_edgeSide T _ _)
      (hnot_y' ⟨L + 1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; simp at this))
      fun u v huv hne ↦ ?_
    rcases (tailSwapGraph_adj T _ _ _ _ u v).mp huv with ⟨_, ⟨hadj, hnot_yy', _⟩ | h_yx' | h_xy'⟩
    · exact hadj.mem_edgeSide_iff (u := p 0) (v := p 1)
        (fun h ↦ hnot_yy' (h.trans Sym2.eq_swap))
    · have hy_out := hnot_y' 1 (fun h ↦ by
        have hv := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < L + 3)] at hv)
      have hx'_out := hnot_y' ⟨L + 2, by omega⟩
        (fun h ↦ by have := congrArg Fin.val h; simp at this)
      rcases Sym2.eq_iff.mp h_yx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h ↦ (hy_out h).elim, fun h ↦ (hx'_out h).elim⟩
      · exact ⟨fun h ↦ (hx'_out h).elim, fun h ↦ (hy_out h).elim⟩
    · rcases Sym2.eq_iff.mp h_xy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hne Sym2.eq_swap).elim
      · exact (hne rfl).elim

private lemma IsTree.tailSwap_spine_side {T : SimpleGraph V} (hT : T.IsTree)
    {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 3) → V} (hp : T.IsIndexedTreePath p) (i : Fin L) :
    ((T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)).edgeSide
      (p ⟨i.val + 1, by omega⟩) (p ⟨i.val + 2, by omega⟩)).card =
      (T.pathSlice p (Fin.last (L + 2))).card +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val),
          (T.pathSlice p ⟨j.val + 1, by omega⟩).card := by
  classical
  let T' := T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)
  let idx : Fin (L + 2) := ⟨i.val + 1, by omega⟩
  have hT' : T'.IsTree := hT.isTree_tailSwapGraph hL hp
  let midSet : Finset V :=
    (Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val)).biUnion
      (fun j ↦ T.pathSlice p ⟨j.val + 1, by omega⟩)
  let S : Finset V := T.pathSlice p (Fin.last (L + 2)) ∪ midSet
  have hS_eq : T'.edgeSide (p idx.castSucc) (p idx.succ) = S := by
    have hu : p idx.castSucc ∈ S :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨i.val, by omega⟩,
        by simp, self_mem_pathSlice T p ⟨i.val + 1, by omega⟩⟩)
    have hv : p idx.succ ∉ S := by
      intro hm
      rcases Finset.mem_union.mp hm with hm1 | hm2
      · exact Finset.disjoint_left.mp
          (hT.disjoint_pathSlice hp (fun h ↦ by
            have hv := congrArg Fin.val h; have := i.isLt
            simp only [idx, Fin.val_succ, Fin.last] at hv; omega))
          (self_mem_pathSlice T p idx.succ) hm1
      · obtain ⟨j, hj_le, hj_mem⟩ := Finset.mem_biUnion.mp hm2
        have hlt : j.val ≤ i.val := (Finset.mem_filter.mp hj_le).2
        exact Finset.disjoint_left.mp
          (hT.disjoint_pathSlice hp (fun h ↦ by
            have hv := congrArg Fin.val h; simp only [idx, Fin.val_succ] at hv; omega))
          (self_mem_pathSlice T p idx.succ) hj_mem
    refine edgeSide_eq_of_forall_adj hT'.connected.preconnected hu hv fun u v huv hne ↦ ?_
    rcases (tailSwapGraph_adj T _ _ _ _ u v).mp huv with
      ⟨_, ⟨hadj, hnot_yy', hnot_xx'⟩ | h_yx' | h_xy'⟩
    · have hS_alt : S = (T.edgeSide (p idx.castSucc) (p idx.succ) \ T.edgeSide (p 0) (p 1)) ∪
          T.edgeSide (p ⟨L + 2, by omega⟩) (p ⟨L + 1, by omega⟩) := by
        ext z
        have hx'_eq : T.edgeSide (p ⟨L + 2, by omega⟩) (p ⟨L + 1, by omega⟩) =
            T.pathSlice p (Fin.last (L + 2)) := by
          ext w; rw [mem_pathSlice_iff]
          exact ⟨fun hw ↦ ⟨fun _ ↦ hw, fun h ↦ by simp at h⟩, fun h ↦ h.1 (by simp)⟩
        have hy'_eq : T.edgeSide (p 0) (p 1) = T.pathSlice p 0 := by
          ext w; rw [mem_pathSlice_iff]
          exact ⟨fun hw ↦ ⟨fun h ↦ (Nat.not_lt_zero _ h).elim, fun _ ↦ hw⟩,
            fun h ↦ h.2 (by simp)⟩
        rw [hx'_eq, hy'_eq, hT.edgeSide_castSucc_eq_biUnion_pathSlice hp idx]
        simp only [S, midSet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (hz_last | ⟨j, hj, hzj⟩)
          · exact Or.inr hz_last
          · refine Or.inl ⟨⟨⟨j.val + 1, by omega⟩, by simp [idx, Fin.le_def, hj], hzj⟩,
              fun hz0 ↦ Finset.disjoint_left.mp
                (hT.disjoint_pathSlice hp (fun h ↦ by have := congrArg Fin.val h; simp at this))
                hzj hz0⟩
        · rintro (⟨⟨r, hr_le, hzr⟩, hnot0⟩ | hz_last)
          · rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
            · have hr_eq : r = 0 := Fin.ext hr0
              subst hr_eq
              exact (hnot0 hzr).elim
            · have hr_bound : r.val ≤ i.val + 1 := by simpa [idx, Fin.le_def] using hr_le
              have hi_lt := i.isLt
              refine Or.inr ⟨⟨r.val - 1, by omega⟩, by dsimp; omega, ?_⟩
              have hfin : (⟨(⟨r.val - 1, by omega⟩ : Fin (L + 1)).val + 1, by omega⟩ :
                  Fin (L + 3)) = r := Fin.ext (by dsimp; omega)
              rw [hfin]; exact hzr
          · exact Or.inl hz_last
      rw [hS_alt]
      have h1 := hadj.mem_edgeSide_iff (u := p idx.castSucc) (v := p idx.succ) hne
      have h2 := hadj.mem_edgeSide_iff (u := p 0) (v := p 1)
        (fun h ↦ hnot_yy' (h.trans Sym2.eq_swap))
      have h3 := hadj.mem_edgeSide_iff (u := p ⟨L + 2, by omega⟩) (v := p ⟨L + 1, by omega⟩)
        (fun h ↦ hnot_xx' (h.trans Sym2.eq_swap))
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    · have hy_in : p 1 ∈ S := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨0, by simp, self_mem_pathSlice T p 1⟩)
      have hx'_in : p ⟨L + 2, by omega⟩ ∈ S :=
        Finset.mem_union_left _ (self_mem_pathSlice T p (Fin.last (L + 2)))
      rcases Sym2.eq_iff.mp h_yx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hy_in, hx'_in]
    · have hx_out : p ⟨L + 1, by omega⟩ ∉ S := by
        intro hm
        rcases Finset.mem_union.mp hm with hm1 | hm2
        · exact Finset.disjoint_left.mp
            (hT.disjoint_pathSlice hp (fun h ↦ by have := congrArg Fin.val h; simp at this))
            (self_mem_pathSlice T p ⟨L + 1, by omega⟩) hm1
        · obtain ⟨j, hj_le, hj_mem⟩ := Finset.mem_biUnion.mp hm2
          have := (Finset.mem_filter.mp hj_le).2
          have := i.isLt
          exact Finset.disjoint_left.mp
            (hT.disjoint_pathSlice hp (fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega))
            (self_mem_pathSlice T p ⟨L + 1, by omega⟩) hj_mem
      have hy'_out : p 0 ∉ S := by
        intro hm
        rcases Finset.mem_union.mp hm with hm1 | hm2
        · exact Finset.disjoint_left.mp
            (hT.disjoint_pathSlice hp (fun h ↦ by have := congrArg Fin.val h; simp at this))
            (self_mem_pathSlice T p 0) hm1
        · obtain ⟨j, _, hj_mem⟩ := Finset.mem_biUnion.mp hm2
          exact Finset.disjoint_left.mp
            (hT.disjoint_pathSlice hp (fun h ↦ by have := congrArg Fin.val h; simp at this))
            (self_mem_pathSlice T p 0) hj_mem
      rcases Sym2.eq_iff.mp h_xy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hx_out, hy'_out]
  change (T'.edgeSide (p idx.castSucc) (p idx.succ)).card = _
  rw [hS_eq]
  have hdisj_mid : Disjoint (T.pathSlice p (Fin.last (L + 2))) midSet := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    obtain ⟨j, hj_le, hz_j⟩ := Finset.mem_biUnion.mp hz2
    have := (Finset.mem_filter.mp hj_le).2
    have := i.isLt
    exact Finset.disjoint_left.mp
      (hT.disjoint_pathSlice hp (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))
      hz1 hz_j
  rw [Finset.card_union_of_disjoint hdisj_mid]
  congr 1
  exact Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hT.disjoint_pathSlice hp fun h ↦
    hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))

private lemma IsTree.tailSwap_edgeCutProd_of_not_path_edge {T : SimpleGraph V}
    (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 3) → V} (hp : T.IsIndexedTreePath p)
    {a b : V} (hab : T.Adj a b)
    (hnot_path : ∀ k : Fin (L + 2), s(a, b) ≠ s(p k.castSucc, p k.succ)) :
    (T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)).edgeCutProd s(a, b) =
      T.edgeCutProd s(a, b) := by
  let T' := T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)
  have hT' : T'.IsTree := hT.isTree_tailSwapGraph hL hp
  have hnot0 : s(a, b) ≠ s(p 1, p 0) := fun h ↦ hnot_path 0 (h.trans Sym2.eq_swap)
  have hnotL : s(a, b) ≠ s(p ⟨L + 1, by omega⟩, p ⟨L + 2, by omega⟩) :=
    hnot_path ⟨L + 1, by omega⟩
  have hab' : T'.Adj a b :=
    (tailSwapGraph_adj T _ _ _ _ a b).mpr ⟨hab.ne, Or.inl ⟨hab, hnot0, hnotL⟩⟩
  have hside_same : ∀ {u₀ v₀ : V}, T.Adj u₀ v₀ → (∀ r, p r ∈ T.edgeSide u₀ v₀) →
      T'.edgeSide v₀ u₀ = T.edgeSide v₀ u₀ := by
    intro u₀ v₀ huv₀ hall
    have hout : ∀ r, p r ∉ T.edgeSide v₀ u₀ := fun r hm ↦
      Finset.disjoint_left.mp (hT.disjoint_edgeSide huv₀) (hall r) hm
    refine edgeSide_eq_of_forall_adj hT'.connected.preconnected (self_mem_edgeSide T v₀ u₀)
      ((isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv₀.symm).notMem_edgeSide)
      fun w z hwz hne_wz ↦ ?_
    rcases (tailSwapGraph_adj T _ _ _ _ w z).mp hwz with ⟨_, ⟨hadj, _, _⟩ | h_yx' | h_xy'⟩
    · exact hadj.mem_edgeSide_iff hne_wz
    · rcases Sym2.eq_iff.mp h_yx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hout 1, hout ⟨L + 2, by omega⟩]
    · rcases Sym2.eq_iff.mp h_xy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hout ⟨L + 1, by omega⟩, hout 0]
  have hsum := hT.card_edgeSide_add_card_edgeSide hab
  have hsum' := hT'.card_edgeSide_add_card_edgeSide hab'
  rcases hT.forall_mem_edgeSide_of_not_path_edge hp hnot_path with hall | hall
  · have hba_card : (T'.edgeSide b a).card = (T.edgeSide b a).card :=
      congrArg Finset.card (hside_same hab hall)
    change T'.edgeCutProd s(a, b) = T.edgeCutProd s(a, b)
    rw [edgeCutProd_mk, edgeCutProd_mk, hba_card]
    have hab_card : (T'.edgeSide a b).card = (T.edgeSide a b).card := by omega
    rw [hab_card]
  · have hab_card : (T'.edgeSide a b).card = (T.edgeSide a b).card :=
      congrArg Finset.card (hside_same hab.symm hall)
    change T'.edgeCutProd s(a, b) = T.edgeCutProd s(a, b)
    rw [edgeCutProd_mk, edgeCutProd_mk, hab_card]
    have hba_card : (T'.edgeSide b a).card = (T.edgeSide b a).card := by omega
    rw [hba_card]

private lemma IsTree.tailSwap_spine_edgeCutProd_sub {T : SimpleGraph V}
    (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 3) → V} (hp : T.IsIndexedTreePath p)
    (i : Fin L) :
    (((T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)).edgeCutProd
        s(p ⟨i.val + 1, by omega⟩, p ⟨i.val + 2, by omega⟩) : ℤ) -
      T.edgeCutProd s(p ⟨i.val + 1, by omega⟩, p ⟨i.val + 2, by omega⟩)) =
      (((T.pathSlice p (Fin.last (L + 2))).card : ℤ) - (T.pathSlice p 0).card) *
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ i.val < j.val),
            ((T.pathSlice p ⟨j.val + 1, by omega⟩).card : ℤ)) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val),
            ((T.pathSlice p ⟨j.val + 1, by omega⟩).card : ℤ)) := by
  let T' := T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)
  have hT' : T'.IsTree := hT.isTree_tailSwapGraph hL hp
  have hval1 : (1 : Fin (L + 3)).val = 1 := Nat.mod_eq_of_lt (a := 1) (b := L + 3) (by omega)
  have hp_ne : ∀ (a b : Fin (L + 3)), a.val ≠ b.val → p a ≠ p b := fun a b h heq ↦
    h (congrArg Fin.val (hp.1 heq))
  let m : Fin (L + 1) → ℤ := fun j ↦ (T.pathSlice p ⟨j.val + 1, by omega⟩).card
  let Yt : ℤ := (T.pathSlice p 0).card
  let Xt : ℤ := (T.pathSlice p (Fin.last (L + 2))).card
  have htot_slices : Yt + (∑ j : Fin (L + 1), m j) + Xt = Fintype.card V := by
    have hcast : (∑ r : Fin (L + 3), ((T.pathSlice p r).card : ℤ)) = Fintype.card V := by
      exact_mod_cast hT.sum_card_pathSlice hp
    rw [← hcast]
    conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hlast : (Fin.last (L + 1)).succ = Fin.last (L + 2) := rfl
    have hmid : (∑ x_1 : Fin (L + 1), ((T.pathSlice p x_1.castSucc.succ).card : ℤ)) =
        ∑ j : Fin (L + 1), m j :=
      Finset.sum_congr rfl fun j _ ↦ rfl
    rw [hlast, hmid]; dsimp only [Yt, Xt]; ring
  let idx : Fin (L + 2) := ⟨i.val + 1, by omega⟩
  let Ai : ℤ := ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val), m j
  let Bi : ℤ := ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ i.val < j.val), m j
  have hAB : Ai + Bi = ∑ j : Fin (L + 1), m j := by
    have huniv : (Finset.univ : Finset (Fin (L + 1))) =
        Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val) ∪
          Finset.univ.filter (fun j : Fin (L + 1) ↦ i.val < j.val) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val))
        (Finset.univ.filter (fun j : Fin (L + 1) ↦ i.val < j.val)) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    conv_rhs => rw [huniv, Finset.sum_union hdisj]
  have hT'_left : ((T'.edgeSide (p idx.castSucc) (p idx.succ)).card : ℤ) = Xt + Ai := by
    have h := hT.tailSwap_spine_side hL hp i
    have hc1 : idx.castSucc = ⟨i.val + 1, by omega⟩ := rfl
    have hc2 : idx.succ = ⟨i.val + 2, by omega⟩ := rfl
    dsimp only [T', Xt, Ai, m]
    rw [hc1, hc2]
    exact_mod_cast h
  have hadj_i' : T'.Adj (p idx.castSucc) (p idx.succ) := by
    have hm : T.Adj (p idx.castSucc) (p idx.succ) := hp.2 idx
    rw [tailSwapGraph_adj]
    refine ⟨hm.ne, Or.inl ⟨hm, ?_, ?_⟩⟩ <;> intro heq <;> rcases Sym2.eq_iff.mp heq with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hp_ne ⟨i.val + 2, by omega⟩ 0 (by simp) h2
    · exact hp_ne ⟨i.val + 1, by omega⟩ 0 (by simp) h1
    · exact hp_ne ⟨i.val + 2, by omega⟩ ⟨L + 2, by omega⟩ (by have := i.isLt; simp; omega) h2
    · exact hp_ne ⟨i.val + 1, by omega⟩ ⟨L + 2, by omega⟩ (by have := i.isLt; simp; omega) h1
  have hT'_right : ((T'.edgeSide (p idx.succ) (p idx.castSucc)).card : ℤ) = Yt + Bi := by
    have hsum'_z : ((T'.edgeSide (p idx.castSucc) (p idx.succ)).card : ℤ) +
        (T'.edgeSide (p idx.succ) (p idx.castSucc)).card = Fintype.card V := by
      exact_mod_cast hT'.card_edgeSide_add_card_edgeSide hadj_i'
    linarith
  have hT_left : ((T.edgeSide (p idx.castSucc) (p idx.succ)).card : ℤ) = Yt + Ai := by
    have hz : ((T.edgeSide (p idx.castSucc) (p idx.succ)).card : ℤ) =
        ∑ r ∈ Finset.univ.filter (· ≤ idx.castSucc), ((T.pathSlice p r).card : ℤ) := by
      exact_mod_cast hT.card_edgeSide_castSucc_eq_sum_pathSlice hp idx
    rw [hz]
    let emb : Fin (L + 1) ↪ Fin (L + 3) :=
      ⟨fun j ↦ ⟨j.val + 1, by have := j.isLt; omega⟩, fun j1 j2 heq ↦
        Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)⟩
    have hfilt : Finset.univ.filter (· ≤ idx.castSucc) =
        insert (0 : Fin (L + 3))
          ((Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val)).map emb) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
      rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
      · have hr_eq : r = 0 := Fin.ext hr0
        subst hr_eq
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Fin.zero_le _⟩
      · constructor
        · intro hr_le
          have hrb : r.val ≤ i.val + 1 := by simpa [idx, Fin.le_def] using hr_le
          have hi_lt := i.isLt
          refine Or.inr ⟨⟨r.val - 1, by omega⟩, by dsimp; omega, Fin.ext ?_⟩
          change (r.val - 1) + 1 = r.val
          omega
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · simp at hr_pos
          · change j.val + 1 ≤ i.val + 1; omega
    have h0_not : (0 : Fin (L + 3)) ∉
        (Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val)).map emb := by
      simp only [Finset.mem_map, not_exists, not_and]
      intro j _ heq
      have hv : j.val + 1 = 0 := congrArg Fin.val heq
      omega
    rw [hfilt, Finset.sum_insert h0_not, Finset.sum_map]; rfl
  have hT_right : ((T.edgeSide (p idx.succ) (p idx.castSucc)).card : ℤ) = Xt + Bi := by
    have hsum_z : ((T.edgeSide (p idx.castSucc) (p idx.succ)).card : ℤ) +
        (T.edgeSide (p idx.succ) (p idx.castSucc)).card = Fintype.card V := by
      exact_mod_cast hT.card_edgeSide_add_card_edgeSide (hp.2 idx)
    linarith
  change (T'.edgeCutProd s(p idx.castSucc, p idx.succ) : ℤ) -
      T.edgeCutProd s(p idx.castSucc, p idx.succ) = (Xt - Yt) * (Bi - Ai)
  rw [edgeCutProd_mk, edgeCutProd_mk]
  push_cast
  rw [hT'_left, hT'_right, hT_left, hT_right]
  ring

open scoped Classical in
private lemma IsTree.tailSwap_sum_ends_eq {T : SimpleGraph V} (hT : T.IsTree) {L : ℕ}
    (hL : 1 ≤ L) {p : Fin (L + 3) → V} (hp : T.IsIndexedTreePath p) :
    ∑ e ∈ ({s(p 1, p ⟨L + 2, by omega⟩), s(p ⟨L + 1, by omega⟩, p 0)} : Finset (Sym2 V)),
        (T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)).edgeCutProd e =
      ∑ e ∈ ({s(p 1, p 0), s(p ⟨L + 1, by omega⟩, p ⟨L + 2, by omega⟩)} : Finset (Sym2 V)),
        T.edgeCutProd e := by
  classical
  let y' := p 0; let y := p 1; let x := p ⟨L + 1, by omega⟩; let x' := p ⟨L + 2, by omega⟩
  let T' := T.tailSwapGraph y y' x x'
  have hT' : T'.IsTree := hT.isTree_tailSwapGraph hL hp
  have hval1 : (1 : Fin (L + 3)).val = 1 := Nat.mod_eq_of_lt (a := 1) (b := L + 3) (by omega)
  have hp_ne : ∀ (a b : Fin (L + 3)), a.val ≠ b.val → p a ≠ p b := fun a b h heq ↦
    h (congrArg Fin.val (hp.1 heq))
  obtain ⟨hend_x', hend_y'⟩ := hT.tailSwap_edgeSide_ends hL hp
  have hne_new : s(y, x') ≠ s(x, y') := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hp_ne 1 ⟨L + 1, by omega⟩ (by simp; omega) h1
    · exact hp_ne 1 0 (by simp) h1
  have hne_old : s(y, y') ≠ s(x, x') := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hp_ne 1 ⟨L + 1, by omega⟩ (by simp; omega) h1
    · exact hp_ne 1 ⟨L + 2, by omega⟩ (by simp) h1
  rw [Finset.sum_pair hne_new, Finset.sum_pair hne_old]
  have hval1 : (1 : Fin (L + 3)).val = 1 := Nat.mod_eq_of_lt (a := 1) (b := L + 3) (by omega)
  have hs1 := hT'.card_edgeSide_add_card_edgeSide ((tailSwapGraph_adj T _ _ _ _ y x').mpr
    ⟨hp_ne 1 ⟨L + 2, by omega⟩ (by rw [hval1]; dsimp; omega), Or.inr (Or.inl rfl)⟩)
  have hadj_xx' : T.Adj x x' := hp.2 ⟨L + 1, by omega⟩
  have hs2 := hT.card_edgeSide_add_card_edgeSide hadj_xx'
  have hs3 := hT'.card_edgeSide_add_card_edgeSide ((tailSwapGraph_adj T _ _ _ _ x y').mpr
    ⟨hp_ne ⟨L + 1, by omega⟩ 0 (by simp), Or.inr (Or.inr rfl)⟩)
  have hadj_yy' : T.Adj y y' := by
    have h0 := (hp.2 0).symm
    have h1_eq : (Fin.succ (0 : Fin (L + 2))) = (1 : Fin (L + 3)) := Fin.ext hval1.symm
    have h0_eq : (Fin.castSucc (0 : Fin (L + 2))) = (0 : Fin (L + 3)) := rfl
    rwa [h1_eq, h0_eq] at h0
  have hs4 := hT.card_edgeSide_add_card_edgeSide hadj_yy'
  have h1 : T'.edgeCutProd s(y, x') = T.edgeCutProd s(x, x') := by
    have hxc : (T'.edgeSide x' y).card = (T.edgeSide x' x).card := congrArg Finset.card hend_x'
    change (T'.edgeSide y x').card * (T'.edgeSide x' y).card = _
    rw [edgeCutProd_mk, hxc]
    have hc : (T'.edgeSide y x').card = (T.edgeSide x x').card := by omega
    rw [hc]
  have h2 : T'.edgeCutProd s(x, y') = T.edgeCutProd s(y, y') := by
    have hyc : (T'.edgeSide y' x).card = (T.edgeSide y' y).card := congrArg Finset.card hend_y'
    change (T'.edgeSide x y').card * (T'.edgeSide y' x).card = _
    rw [edgeCutProd_mk, hyc]
    have hc : (T'.edgeSide x y').card = (T.edgeSide y y').card := by omega
    rw [hc]
  change T'.edgeCutProd s(y, x') + T'.edgeCutProd s(x, y') =
    T.edgeCutProd s(y, y') + T.edgeCutProd s(x, x')
  omega

/-- **Exact Wiener-index difference of `tailSwapGraph`**: along an indexed tree path
`p : Fin (L + 3) → V` (`1 ≤ L`), swapping the outer tails `p 0` and `p (L + 2)` changes the Wiener
index by `(|X_tail| - |Y_tail|) * ∑ j : Fin (L + 1), (2 * j - L) * |pathSlice p (j + 1)|`. -/
theorem IsTree.wienerIndex_tailSwapGraph_sub {T : SimpleGraph V} (hT : T.IsTree) {L : ℕ}
    (hL : 1 ≤ L) {p : Fin (L + 3) → V} (hp : T.IsIndexedTreePath p) :
    (((T.tailSwapGraph (p 1) (p 0) (p ⟨L + 1, by omega⟩) (p ⟨L + 2, by omega⟩)).wienerIndex : ℤ) -
      T.wienerIndex) =
      (((T.pathSlice p (Fin.last (L + 2))).card : ℤ) - (T.pathSlice p 0).card) *
        ∑ j : Fin (L + 1),
          (2 * (j.val : ℤ) - L) * (T.pathSlice p ⟨j.val + 1, by omega⟩).card := by
  classical
  let y' := p 0
  let y := p 1
  let x := p ⟨L + 1, by omega⟩
  let x' := p ⟨L + 2, by omega⟩
  let T' := T.tailSwapGraph y y' x x'
  have hT' : T'.IsTree := hT.isTree_tailSwapGraph hL hp
  have hval1 : (1 : Fin (L + 3)).val = 1 := Nat.mod_eq_of_lt (a := 1) (b := L + 3) (by omega)
  have hp_ne : ∀ (a b : Fin (L + 3)), a.val ≠ b.val → p a ≠ p b := fun a b h heq ↦
    h (congrArg Fin.val (hp.1 heq))
  let spineEmb : Fin L ↪ Sym2 V :=
    ⟨fun i ↦ s(p ⟨i.val + 1, by omega⟩, p ⟨i.val + 2, by omega⟩), fun i₁ i₂ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have v1 := congrArg Fin.val (hp.1 h1); dsimp at v1; exact Fin.ext (by omega)
      · have v1 := congrArg Fin.val (hp.1 h1)
        have v2 := congrArg Fin.val (hp.1 h2)
        dsimp at v1 v2; omega⟩
  let spineEdges : Finset (Sym2 V) := Finset.univ.map spineEmb
  let oldEnds : Finset (Sym2 V) := {s(y, y'), s(x, x')}
  let newEnds : Finset (Sym2 V) := {s(y, x'), s(x, y')}
  let offEdges : Finset (Sym2 V) := T.edgeFinset \ (oldEnds ∪ spineEdges)
  have hdisj_old_spine : Disjoint oldEnds spineEdges := by
    refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he2
    have hi := i.isLt
    rcases Finset.mem_insert.mp he1 with heq | heq
    · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · have v := congrArg Fin.val (hp.1 h2); dsimp [y'] at v; omega
      · have v := congrArg Fin.val (hp.1 h1); dsimp [y'] at v; omega
    · rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp heq) with ⟨_, h2⟩ | ⟨h1, _⟩
      · have v := congrArg Fin.val (hp.1 h2); dsimp [x'] at v; omega
      · have v := congrArg Fin.val (hp.1 h1); dsimp [x'] at v; omega
  have hold_sub : oldEnds ∪ spineEdges ⊆ T.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · rcases Finset.mem_insert.mp he1 with rfl | he1'
      · have h0 := (hp.2 0).symm
        have h1_eq : (Fin.succ (0 : Fin (L + 2))) = (1 : Fin (L + 3)) := Fin.ext hval1.symm
        rw [h1_eq] at h0
        exact mem_edgeFinset.mpr h0
      · rw [Finset.mem_singleton.mp he1']; exact mem_edgeFinset.mpr (hp.2 ⟨L + 1, by omega⟩)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he2
      exact mem_edgeFinset.mpr (hp.2 ⟨i.val + 1, by omega⟩)
  have hT_edges : T.edgeFinset = oldEnds ∪ (spineEdges ∪ offEdges) := by
    rw [← Finset.union_assoc, Finset.union_sdiff_of_subset hold_sub]
  have hT'_edges : T'.edgeFinset = newEnds ∪ (spineEdges ∪ offEdges) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, T'.mem_edgeSet, tailSwapGraph_adj]
      simp only [newEnds, offEdges, oldEnds, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_sdiff, not_or]
      constructor
      · rintro ⟨_, ⟨hadj, h1, h2⟩ | h1 | h2⟩
        · by_cases hs : s(u, v) ∈ spineEdges
          · exact Or.inr (Or.inl hs)
          · exact Or.inr (Or.inr ⟨mem_edgeFinset.mpr hadj, ⟨h1, h2⟩, hs⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
      · rintro ((h_yx' | h_xy') | hs | ⟨hT_mem, ⟨h1, h2⟩, _⟩)
        · rcases Sym2.eq_iff.mp h_yx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hp_ne 1 ⟨L + 2, by omega⟩ (by rw [hval1]; dsimp; omega), Or.inr (Or.inl rfl)⟩
          · exact ⟨hp_ne ⟨L + 2, by omega⟩ 1 (by rw [hval1]; dsimp; omega),
              Or.inr (Or.inl Sym2.eq_swap)⟩
        · rcases Sym2.eq_iff.mp h_xy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hp_ne ⟨L + 1, by omega⟩ 0 (by simp), Or.inr (Or.inr rfl)⟩
          · exact ⟨hp_ne 0 ⟨L + 1, by omega⟩ (by simp), Or.inr (Or.inr Sym2.eq_swap)⟩
        · have hmem : T.Adj u v := mem_edgeFinset.mp (hold_sub (Finset.mem_union_right _ hs))
          have hnot_old : s(u, v) ∉ oldEnds := Finset.disjoint_right.mp hdisj_old_spine hs
          simp only [oldEnds, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_old
          exact ⟨hmem.ne, Or.inl ⟨hmem, hnot_old.1, hnot_old.2⟩⟩
        · have hadj : T.Adj u v := mem_edgeFinset.mp hT_mem
          exact ⟨hadj.ne, Or.inl ⟨hadj, h1, h2⟩⟩
  have hdisj_new_rest : Disjoint newEnds (spineEdges ∪ offEdges) := by
    obtain ⟨hnot_yx', hnot_xy'⟩ := hT.tailSwap_nonadj hL hp
    refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    have h_in_T : e ∈ T.edgeFinset := by
      rcases Finset.mem_union.mp he2 with hs | ho
      · exact hold_sub (Finset.mem_union_right _ hs)
      · exact (Finset.mem_sdiff.mp ho).1
    rcases Finset.mem_insert.mp he1 with rfl | he1'
    · exact hnot_yx' (mem_edgeFinset.mp h_in_T)
    · rw [Finset.mem_singleton.mp he1'] at h_in_T
      exact hnot_xy' (mem_edgeFinset.mp h_in_T)
  have hdisj_old_rest : Disjoint oldEnds (spineEdges ∪ offEdges) :=
    Finset.disjoint_union_right.mpr ⟨hdisj_old_spine, Finset.disjoint_left.mpr fun e he1 he2 ↦
      (Finset.mem_sdiff.mp he2).2 (Finset.mem_union_left _ he1)⟩
  have hdisj_spine_off : Disjoint spineEdges offEdges :=
    Finset.disjoint_left.mpr fun e he1 he2 ↦
      (Finset.mem_sdiff.mp he2).2 (Finset.mem_union_right _ he1)
  have hoff_eq : ∀ e ∈ offEdges, T'.edgeCutProd e = T.edgeCutProd e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hab_mem, hnot_old_spine⟩ := Finset.mem_sdiff.mp he
      refine hT.tailSwap_edgeCutProd_of_not_path_edge hL hp (mem_edgeFinset.mp hab_mem) fun k hk ↦
        hnot_old_spine ?_
      rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
      · have hk_eq : k = 0 := Fin.ext hk0
        have h1_eq : (Fin.succ (0 : Fin (L + 2))) = (1 : Fin (L + 3)) := Fin.ext hval1.symm
        rw [hk_eq, h1_eq] at hk
        exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl (hk.trans Sym2.eq_swap)))
      · by_cases hk_last : k.val = L + 1
        · have hkeq : k = ⟨L + 1, by omega⟩ := Fin.ext hk_last
          rw [hkeq] at hk
          exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inr
            (Finset.mem_singleton.mpr hk)))
        · have hk_lt := k.isLt
          refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨k.val - 1, by omega⟩,
            Finset.mem_univ _, ?_⟩)
          have hc1 : (⟨(⟨k.val - 1, by omega⟩ : Fin L).val + 1, by omega⟩ : Fin (L + 3)) =
              k.castSucc := Fin.ext (by dsimp; omega)
          have hc2 : (⟨(⟨k.val - 1, by omega⟩ : Fin L).val + 2, by omega⟩ : Fin (L + 3)) =
              k.succ := Fin.ext (by dsimp; omega)
          change s(p ⟨(⟨k.val - 1, by omega⟩ : Fin L).val + 1, by omega⟩,
            p ⟨(⟨k.val - 1, by omega⟩ : Fin L).val + 2, by omega⟩) = s(a, b)
          rw [hc1, hc2, hk]
  have hends_eq : ∑ e ∈ newEnds, T'.edgeCutProd e = ∑ e ∈ oldEnds, T.edgeCutProd e :=
    hT.tailSwap_sum_ends_eq hL hp
  change (T'.wienerIndex : ℤ) - T.wienerIndex = _
  rw [hT'.wienerIndex_eq_sum_edgeFinset, hT.wienerIndex_eq_sum_edgeFinset,
    hT'_edges, hT_edges, Finset.sum_union hdisj_new_rest, Finset.sum_union hdisj_old_rest,
    Finset.sum_union hdisj_spine_off, Finset.sum_union hdisj_spine_off,
    Finset.sum_congr rfl hoff_eq, hends_eq]
  push_cast
  have hdiff_cancel : ∀ (a b1 b2 c : ℤ), (a + (b1 + c)) - (a + (b2 + c)) = b1 - b2 := by
    intros; ring
  rw [hdiff_cancel, Finset.sum_map, Finset.sum_map]
  have hspine_sub : ∀ i ∈ (Finset.univ : Finset (Fin L)),
      ((T'.edgeCutProd (spineEmb i) : ℤ) - T.edgeCutProd (spineEmb i)) =
        (((T.pathSlice p (Fin.last (L + 2))).card : ℤ) - (T.pathSlice p 0).card) *
          ((∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ i.val < j.val),
              ((T.pathSlice p ⟨j.val + 1, by omega⟩).card : ℤ)) -
            ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ j.val ≤ i.val),
              ((T.pathSlice p ⟨j.val + 1, by omega⟩).card : ℤ)) := fun i _ ↦ by
    dsimp only [T', y, y', x, x', spineEmb]
    exact hT.tailSwap_spine_edgeCutProd_sub hL hp i
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hspine_sub, ← Finset.mul_sum,
    sum_linear_weights_fin]

/-- Non-vacuity witness on `Fin 4` (`[Nontrivial (Fin 4)]`): `starGraph 0` and `pathGraph 4` have
distinct `nonLeafDegreeSeq` (`[3]` vs `[2, 2]`), while `tailSwapGraph` on `pathGraph 4` preserves
tree structure. -/
theorem nonLeafDegreeSeq_star_ne_pathGraph_four :
    (starGraph (0 : Fin 4)).nonLeafDegreeSeq ≠ (pathGraph 4).nonLeafDegreeSeq ∧
      ((pathGraph 4).tailSwapGraph 1 0 2 3).IsTree := by
  classical
  have hp : (pathGraph 4).IsIndexedTreePath (id : Fin 4 → Fin 4) :=
    ⟨Function.injective_id, fun i ↦ by fin_cases i <;> simp [pathGraph_adj]⟩
  have h0 : ∀ i : Fin 4, (pathGraph 4).Reachable 0 i := fun i ↦ by
    fin_cases i
    · exact Reachable.refl 0
    · exact Adj.reachable (by simp [pathGraph_adj])
    · exact (Adj.reachable (by simp [pathGraph_adj] : (pathGraph 4).Adj 0 1)).trans
        (Adj.reachable (by simp [pathGraph_adj]))
    · exact ((Adj.reachable (by simp [pathGraph_adj] : (pathGraph 4).Adj 0 1)).trans
        (Adj.reachable (by simp [pathGraph_adj] : (pathGraph 4).Adj 1 2))).trans
        (Adj.reachable (by simp [pathGraph_adj]))
  have hedges : (pathGraph 4).edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
    ext e; induction e using Sym2.ind with
    | _ a b => fin_cases a <;> fin_cases b <;> simp [mem_edgeFinset, pathGraph_adj]
  have htree : (pathGraph 4).IsTree :=
    isTree_of_connected_of_card_edgeFinset ⟨fun i j ↦ (h0 i).symm.trans (h0 j)⟩
      (by rw [hedges]; decide)
  refine ⟨fun heq ↦ ?_, htree.isTree_tailSwapGraph (L := 1) le_rfl hp⟩
  have hdm := (isTree_starGraph (0 : Fin 4)).degreeMultiset_eq_iff_nonLeafDegreeSeq_eq htree rfl
    |>.mpr heq
  have h3 : (3 : ℕ) ∈ (starGraph (0 : Fin 4)).degreeMultiset := by
    rw [(starGraph (0 : Fin 4)).degreeMultiset_eq_map]
    exact Multiset.mem_map.mpr ⟨0, Finset.mem_univ_val 0, by decide⟩
  rw [hdm, (pathGraph 4).degreeMultiset_eq_map] at h3
  obtain ⟨v, _, hv⟩ := Multiset.mem_map.mp h3
  fin_cases v <;> revert hv <;> decide

end TailSwap

end SimpleGraph
