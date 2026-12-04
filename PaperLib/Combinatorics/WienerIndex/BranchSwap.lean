module

public import PaperLib.Combinatorics.WienerIndex.PathSwitching

/-!
# Off-Path Subtree Decompositions and Branch-Swap Tree Preservation

Given an indexed simple path `p : Fin (L + 1) → V` (`1 ≤ L`) in a finite tree `T`, we formalize
off-path subtree decompositions (`SimpleGraph.IsTree.edgeSide_eq_insert_biUnion_erase`) and the
**off-path branch-swap operation** `SimpleGraph.branchSwapGraph`, proving exact vertex-degree
formulas, `degreeMultiset` / `nonLeafDegreeSeq` preservation, and tree preservation
(`SimpleGraph.IsTree.isTree_branchSwapGraph`).

## Main declarations

* `SimpleGraph.branchSwapGraph`, `SimpleGraph.starEdgeEmb`, `SimpleGraph.mem_map_starEdgeEmb`:
  off-path branch swap between two vertices `y` and `x` and star-edge embedding helper.
* `SimpleGraph.IsTree.edgeSide_sub_subset_of_adj_ne`: if `w ≠ u` are neighbors of `v`, then
  `T.edgeSide w v ⊆ T.edgeSide v u \ {v}`.
* `SimpleGraph.IsTree.disjoint_edgeSide_of_adj_ne`: distinct neighbors of a tree vertex span
  disjoint `edgeSide` subtrees.
* `SimpleGraph.IsTree.edgeSide_eq_insert_biUnion_erase`: `T.edgeSide v u` decomposes into `{v}`
  and the disjoint union of `T.edgeSide w v` over `w ∈ (T.neighborFinset v).erase u`.
* `SimpleGraph.pathSlice_zero_eq_edgeSide`, `SimpleGraph.pathSlice_last_eq_edgeSide`,
  `SimpleGraph.IsTree.offPath_mem_props`: endpoint `pathSlice` identities and off-path invariants.
* `SimpleGraph.IsTree.card_edgeSide_eq_one_iff_degree_eq_one` /
  `SimpleGraph.IsTree.card_pathSlice_ends_eq_one_iff`: leaf-endpoint slice characterization.
* `SimpleGraph.IsTree.degree_branchSwapGraph_zero`, `degree_branchSwapGraph_last`,
  `degree_branchSwapGraph_of_ne`, `degreeMultiset_branchSwapGraph_eq`: exact degree formulas and
  degree-sequence preservation.
* `SimpleGraph.IsTree.isTree_branchSwapGraph`: tree preservation under off-path branch swapping.
* `SimpleGraph.isTree_branchSwapGraph_star_fin4`: `[Nontrivial]` non-vacuity witness on `Fin 4`.
-/

@[expose] public section

namespace SimpleGraph

section BranchSwapDef

/-- Off-path branch swap `G.branchSwapGraph y x Ny Nx`: deletes edges `s(y, w)` (`w ∈ Ny`) and
`s(x, w)` (`w ∈ Nx`) and inserts edges `s(x, w)` (`w ∈ Ny`) and `s(y, w)` (`w ∈ Nx`). -/
def branchSwapGraph {V : Type*} (G : SimpleGraph V) (y x : V) (Ny Nx : Finset V) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧
    ((G.Adj u v ∧ ¬(u = y ∧ v ∈ Ny) ∧ ¬(v = y ∧ u ∈ Ny) ∧
        ¬(u = x ∧ v ∈ Nx) ∧ ¬(v = x ∧ u ∈ Nx)) ∨
      (u = x ∧ v ∈ Ny) ∨ (v = x ∧ u ∈ Ny) ∨
      (u = y ∧ v ∈ Nx) ∨ (v = y ∧ u ∈ Nx))
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨hadj, h1, h2, h3, h4⟩ | h1 | h2 | h3 | h4
    · exact Or.inl ⟨hadj.symm, h2, h1, h4, h3⟩
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem branchSwapGraph_adj {V : Type*} (G : SimpleGraph V) (y x : V) (Ny Nx : Finset V)
    (u v : V) :
    (G.branchSwapGraph y x Ny Nx).Adj u v ↔
      u ≠ v ∧
        ((G.Adj u v ∧ ¬(u = y ∧ v ∈ Ny) ∧ ¬(v = y ∧ u ∈ Ny) ∧
            ¬(u = x ∧ v ∈ Nx) ∧ ¬(v = x ∧ u ∈ Nx)) ∨
          (u = x ∧ v ∈ Ny) ∨ (v = x ∧ u ∈ Ny) ∨
          (u = y ∧ v ∈ Nx) ∨ (v = y ∧ u ∈ Nx)) := Iff.rfl

/-- Embedding mapping each vertex `w` to the undirected edge `s(a, w)`. -/
def starEdgeEmb {V : Type*} (a : V) : V ↪ Sym2 V :=
  ⟨fun w ↦ s(a, w), fun w₁ w₂ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1⟩

/-- Membership of `s(u, v)` in `S.map (starEdgeEmb a)`. -/
lemma mem_map_starEdgeEmb {V : Type*} (a : V) (S : Finset V) (u v : V) :
    s(u, v) ∈ S.map (starEdgeEmb a) ↔ (u = a ∧ v ∈ S) ∨ (v = a ∧ u ∈ S) := by
  simp only [Finset.mem_map, starEdgeEmb]
  constructor
  · rintro ⟨w, hw, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, hw⟩
    · exact Or.inr ⟨rfl, hw⟩
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · exact ⟨v, hv, rfl⟩
    · exact ⟨u, hu, Sym2.eq_swap⟩

end BranchSwapDef

section OffPathSubtrees

variable {V : Type*} [Fintype V]

/-- If `u` and `w` are distinct neighbors of `v` in a tree `T`, then `T.edgeSide w v` is contained
in `T.edgeSide v u \ {v}`. -/
theorem IsTree.edgeSide_sub_subset_of_adj_ne [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {v u w : V} (hu : T.Adj v u) (hw : T.Adj v w) (hne : w ≠ u) :
    T.edgeSide w v ⊆ T.edgeSide v u \ {v} := by
  have hbr_wv : T.IsBridge s(w, v) :=
    isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hw.symm
  have hw_in_vu : w ∈ T.edgeSide v u := by
    have hne_s : s(v, w) ≠ s(v, u) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne h2
      · exact hu.ne h1
    exact (hw.mem_edgeSide_iff (u := v) (v := u) hne_s).mp (self_mem_edgeSide T v u)
  let S : Finset V := T.edgeSide w v ∩ (T.edgeSide v u \ {v})
  have hsub : T.edgeSide w v ⊆ S := by
    refine edgeSide_subset
      (Finset.mem_inter.mpr ⟨self_mem_edgeSide T w v,
        Finset.mem_sdiff.mpr ⟨hw_in_vu, Finset.notMem_singleton.mpr hw.ne.symm⟩⟩)
      fun a b hab hne_ab ha ↦ ?_
    obtain ⟨ha_wv, ha_vu_s⟩ := Finset.mem_inter.mp ha
    obtain ⟨ha_vu, ha_ne_v⟩ := Finset.mem_sdiff.mp ha_vu_s
    have hb_wv : b ∈ T.edgeSide w v :=
      (hab.mem_edgeSide_iff (u := w) (v := v) hne_ab).mp ha_wv
    have hb_ne_v : b ≠ v := fun hbv ↦ hbr_wv.notMem_edgeSide (hbv ▸ hb_wv)
    have hne_vu : s(a, b) ≠ s(v, u) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Finset.notMem_singleton.mp ha_ne_v rfl
      · exact hb_ne_v rfl
    have hb_vu : b ∈ T.edgeSide v u :=
      (hab.mem_edgeSide_iff (u := v) (v := u) hne_vu).mp ha_vu
    exact Finset.mem_inter.mpr
      ⟨hb_wv, Finset.mem_sdiff.mpr ⟨hb_vu, Finset.notMem_singleton.mpr hb_ne_v⟩⟩
  exact fun z hz ↦ (Finset.mem_inter.mp (hsub hz)).2

/-- Distinct neighbors `w₁ ≠ w₂` of a vertex `v` in a tree `T` span disjoint subtrees
`T.edgeSide w₁ v` and `T.edgeSide w₂ v`. -/
theorem IsTree.disjoint_edgeSide_of_adj_ne {T : SimpleGraph V} (hT : T.IsTree)
    {v w₁ w₂ : V} (hw₁ : T.Adj v w₁) (hw₂ : T.Adj v w₂) (hne : w₁ ≠ w₂) :
    Disjoint (T.edgeSide w₁ v) (T.edgeSide w₂ v) := by
  classical
  have hbr₁ : T.IsBridge s(w₁, v) :=
    isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hw₁.symm
  let S : Finset V := T.edgeSide w₂ v \ T.edgeSide w₁ v
  have hsub : T.edgeSide w₂ v ⊆ S := by
    refine edgeSide_subset
      (Finset.mem_sdiff.mpr ⟨self_mem_edgeSide T w₂ v, hbr₁.notMem_edgeSide_of_adj hw₂ hne.symm⟩)
      fun a b hab hne_ab ha ↦ ?_
    obtain ⟨ha_2, ha_not1⟩ := Finset.mem_sdiff.mp ha
    have hb_2 : b ∈ T.edgeSide w₂ v :=
      (hab.mem_edgeSide_iff (u := w₂) (v := v) hne_ab).mp ha_2
    have ha_ne_v : a ≠ v := fun hav ↦
      (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hw₂.symm).notMem_edgeSide (hav ▸ ha_2)
    have hb_ne_v : b ≠ v := fun hbv ↦
      (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hw₂.symm).notMem_edgeSide (hbv ▸ hb_2)
    have hne_w₁v : s(a, b) ≠ s(w₁, v) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hb_ne_v rfl
      · exact ha_ne_v rfl
    have hb_not1 : b ∉ T.edgeSide w₁ v := fun hb_1 ↦
      ha_not1 ((hab.mem_edgeSide_iff (u := w₁) (v := v) hne_w₁v).mpr hb_1)
    exact Finset.mem_sdiff.mpr ⟨hb_2, hb_not1⟩
  exact Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ (Finset.mem_sdiff.mp (hsub hz₂)).2 hz₁

/-- For an edge `T.Adj v u` in a tree `T`, the component `T.edgeSide v u` decomposes into `{v}` and
the disjoint union of `T.edgeSide w v` over all off-edge neighbors
`w ∈ (T.neighborFinset v).erase u`. -/
theorem IsTree.edgeSide_eq_insert_biUnion_erase [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {v u : V} (hu : T.Adj v u) :
    T.edgeSide v u =
      insert v (((T.neighborFinset v).erase u).biUnion fun w ↦ T.edgeSide w v) := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_erase, T.mem_neighborFinset]
  constructor
  · intro hz
    by_cases hzv : z = v
    · exact Or.inl hzv
    · obtain ⟨w, hvw, hzw⟩ := (hT.connected v z).exists_adj_mem_edgeSide hzv
      have hwu : w ≠ u := fun h_eq ↦ by
        rw [h_eq] at hzw
        exact Finset.disjoint_left.mp (hT.disjoint_edgeSide hu) hz hzw
      exact Or.inr ⟨w, ⟨hwu, hvw⟩, hzw⟩
  · rintro (rfl | ⟨w, ⟨hwu, hvw⟩, hzw⟩)
    · exact self_mem_edgeSide T z u
    · exact (Finset.mem_sdiff.mp (hT.edgeSide_sub_subset_of_adj_ne hu hvw hwu hzw)).1

/-- For an edge `T.Adj v u` in a tree `T`, `(T.edgeSide v u).card = 1` if and only if `v` has
degree `1`. -/
theorem IsTree.card_edgeSide_eq_one_iff_degree_eq_one {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree)
    {v u : V} (hu : T.Adj v u) :
    (T.edgeSide v u).card = 1 ↔ T.degree v = 1 := by
  classical
  have hdecomp := hT.edgeSide_eq_insert_biUnion_erase hu
  have hv_not : v ∉ ((T.neighborFinset v).erase u).biUnion (fun w ↦ T.edgeSide w v) := by
    simp only [Finset.mem_biUnion, Finset.mem_erase, T.mem_neighborFinset, not_exists, not_and]
    intro w hw hv_in
    exact (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hw.2.symm).notMem_edgeSide hv_in
  have hcard : (T.edgeSide v u).card =
      1 + ∑ w ∈ (T.neighborFinset v).erase u, (T.edgeSide w v).card := by
    rw [hdecomp, Finset.card_insert_of_notMem hv_not, add_comm 1,
      Finset.card_biUnion fun w₁ hw₁ w₂ hw₂ hne ↦
        hT.disjoint_edgeSide_of_adj_ne
          ((T.mem_neighborFinset v w₁).mp (Finset.mem_erase.mp hw₁).2)
          ((T.mem_neighborFinset v w₂).mp (Finset.mem_erase.mp hw₂).2) hne]
  have hu_mem : u ∈ T.neighborFinset v := (T.mem_neighborFinset v u).mpr hu
  have hdeg : ((T.neighborFinset v).erase u).card + 1 = T.degree v :=
    Finset.card_erase_add_one hu_mem
  constructor
  · intro hc1
    have hsum0 : ∑ w ∈ (T.neighborFinset v).erase u, (T.edgeSide w v).card = 0 := by omega
    have hempty : (T.neighborFinset v).erase u = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
      have h0 : (T.edgeSide w v).card = 0 := Finset.sum_eq_zero_iff.mp hsum0 w hw
      have hpos : 0 < (T.edgeSide w v).card :=
        Finset.card_pos.mpr ⟨w, self_mem_edgeSide T w v⟩
      omega
    rw [hempty, Finset.card_empty] at hdeg
    omega
  · intro hd1
    have hempty : (T.neighborFinset v).erase u = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hcard, hempty, Finset.sum_empty]
    rfl

end OffPathSubtrees

section PathBranchSwap

/-- First slice `T.pathSlice p 0` equals `T.edgeSide (p 0) (p 1)` (`1 ≤ L`). -/
lemma pathSlice_zero_eq_edgeSide {V : Type*} [Fintype V] {T : SimpleGraph V}
    {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} :
    T.pathSlice p 0 = T.edgeSide (p 0) (p ⟨1, by omega⟩) := by
  ext z
  rw [mem_pathSlice_iff]
  exact ⟨fun hz ↦ hz.2 hL, fun hz ↦ ⟨fun h ↦ (Nat.not_lt_zero _ h).elim, fun _ ↦ hz⟩⟩

/-- Last slice `T.pathSlice p (Fin.last L)` equals `T.edgeSide (p L) (p (L - 1))` (`1 ≤ L`). -/
lemma pathSlice_last_eq_edgeSide {V : Type*} [Fintype V] {T : SimpleGraph V}
    {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} :
    T.pathSlice p (Fin.last L) = T.edgeSide (p (Fin.last L)) (p ⟨L - 1, by omega⟩) := by
  ext z
  rw [mem_pathSlice_iff]
  exact ⟨fun hz ↦ hz.1 (by dsimp [Fin.last]; omega),
    fun hz ↦ ⟨fun _ ↦ hz, fun h ↦ by dsimp [Fin.last] at h; omega⟩⟩

/-- Along an indexed path `p : Fin (L + 1) → V` (`1 ≤ L`), `(T.pathSlice p 0).card = 1` iff
`T.degree (p 0) = 1`, and `(T.pathSlice p (Fin.last L)).card = 1` iff
`T.degree (p (Fin.last L)) = 1`. -/
theorem IsTree.card_pathSlice_ends_eq_one_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V}
    (hp : T.IsIndexedTreePath p) :
    ((T.pathSlice p 0).card = 1 ↔ T.degree (p 0) = 1) ∧
      ((T.pathSlice p (Fin.last L)).card = 1 ↔ T.degree (p (Fin.last L)) = 1) := by
  have hadj0 : T.Adj (p 0) (p ⟨1, by omega⟩) := hp.2 ⟨0, hL⟩
  have hadjL : T.Adj (p (Fin.last L)) (p ⟨L - 1, by omega⟩) := by
    have h := (hp.2 ⟨L - 1, by omega⟩).symm
    have h1 : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L :=
      Fin.ext (by dsimp [Fin.last]; omega)
    rwa [h1] at h
  rw [pathSlice_zero_eq_edgeSide hL, pathSlice_last_eq_edgeSide hL]
  exact ⟨hT.card_edgeSide_eq_one_iff_degree_eq_one hadj0,
    hT.card_edgeSide_eq_one_iff_degree_eq_one hadjL⟩

/-- Disjointness and slice-containment invariants of off-path branch subsets `Ny`, `Nx`. -/
lemma IsTree.offPath_mem_props {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p)
    {Ny Nx : Finset V}
    (hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩)
    (hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩) :
    (∀ w ∈ Ny, T.edgeSide w (p 0) ⊆ T.pathSlice p 0 \ {p 0}) ∧
      (∀ w ∈ Nx, T.edgeSide w (p (Fin.last L)) ⊆ T.pathSlice p (Fin.last L) \ {p (Fin.last L)}) ∧
      Disjoint (Ny.biUnion fun w ↦ T.edgeSide w (p 0))
        (Nx.biUnion fun w ↦ T.edgeSide w (p (Fin.last L))) ∧
      Disjoint Ny Nx ∧
      p 0 ≠ p (Fin.last L) ∧
      p 0 ∉ Ny ∧ p 0 ∉ Nx ∧ p (Fin.last L) ∉ Ny ∧ p (Fin.last L) ∉ Nx ∧
      (∀ w ∈ Ny, ¬T.Adj (p (Fin.last L)) w) ∧
      (∀ w ∈ Nx, ¬T.Adj (p 0) w) := by
  have hadj0 : T.Adj (p 0) (p ⟨1, by omega⟩) := hp.2 ⟨0, hL⟩
  have hadjL : T.Adj (p (Fin.last L)) (p ⟨L - 1, by omega⟩) := by
    have h := (hp.2 ⟨L - 1, by omega⟩).symm
    have h1 : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L :=
      Fin.ext (by dsimp [Fin.last]; omega)
    rwa [h1] at h
  have hsub_y : ∀ w ∈ Ny, T.edgeSide w (p 0) ⊆ T.pathSlice p 0 \ {p 0} := fun w hw ↦ by
    rw [pathSlice_zero_eq_edgeSide hL]
    exact hT.edgeSide_sub_subset_of_adj_ne hadj0 (hNy w hw).1 (hNy w hw).2
  have hsub_x : ∀ w ∈ Nx, T.edgeSide w (p (Fin.last L)) ⊆
      T.pathSlice p (Fin.last L) \ {p (Fin.last L)} := fun w hw ↦ by
    rw [pathSlice_last_eq_edgeSide hL]
    exact hT.edgeSide_sub_subset_of_adj_ne hadjL (hNx w hw).1 (hNx w hw).2
  have h0_ne_L : (0 : Fin (L + 1)) ≠ Fin.last L := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; omega
  have hdisj_slices : Disjoint (T.pathSlice p 0) (T.pathSlice p (Fin.last L)) :=
    hT.disjoint_pathSlice hp h0_ne_L
  have hdisj_B : Disjoint (Ny.biUnion fun w ↦ T.edgeSide w (p 0))
      (Nx.biUnion fun w ↦ T.edgeSide w (p (Fin.last L))) := by
    refine Finset.disjoint_left.mpr fun z hzy hzx ↦ ?_
    obtain ⟨wy, hwy, hzy'⟩ := Finset.mem_biUnion.mp hzy
    obtain ⟨wx, hwx, hzx'⟩ := Finset.mem_biUnion.mp hzx
    exact Finset.disjoint_left.mp hdisj_slices
      (Finset.mem_sdiff.mp (hsub_y wy hwy hzy')).1
      (Finset.mem_sdiff.mp (hsub_x wx hwx hzx')).1
  have hw_in_y : ∀ w ∈ Ny, w ∈ T.pathSlice p 0 \ {p 0} := fun w hw ↦
    hsub_y w hw (self_mem_edgeSide T w (p 0))
  have hw_in_x : ∀ w ∈ Nx, w ∈ T.pathSlice p (Fin.last L) \ {p (Fin.last L)} := fun w hw ↦
    hsub_x w hw (self_mem_edgeSide T w (p (Fin.last L)))
  have hdisj_N : Disjoint Ny Nx := Finset.disjoint_left.mpr fun w hwy hwx ↦
    Finset.disjoint_left.mp hdisj_slices (Finset.mem_sdiff.mp (hw_in_y w hwy)).1
      (Finset.mem_sdiff.mp (hw_in_x w hwx)).1
  have hp0_ne_pL : p 0 ≠ p (Fin.last L) := fun h ↦ h0_ne_L (hp.1 h)
  have hp0_not_Ny : p 0 ∉ Ny := fun h ↦ (hNy _ h).1.ne rfl
  have hpL_not_Nx : p (Fin.last L) ∉ Nx := fun h ↦ (hNx _ h).1.ne rfl
  have hp0_not_Nx : p 0 ∉ Nx := fun h ↦
    Finset.disjoint_left.mp hdisj_slices (self_mem_pathSlice T p 0)
      (Finset.mem_sdiff.mp (hw_in_x _ h)).1
  have hpL_not_Ny : p (Fin.last L) ∉ Ny := fun h ↦
    Finset.disjoint_left.mp hdisj_slices (Finset.mem_sdiff.mp (hw_in_y _ h)).1
      (self_mem_pathSlice T p (Fin.last L))
  have hnot_adj_Lw : ∀ w ∈ Ny, ¬T.Adj (p (Fin.last L)) w := fun w hw hadj ↦ by
    have hw_ne_p0 : w ≠ p 0 := (hNy w hw).1.ne.symm
    have hw_in_0 : w ∈ T.edgeSide (p 0) (p ⟨1, by omega⟩) := by
      rw [← pathSlice_zero_eq_edgeSide hL]
      exact (Finset.mem_sdiff.mp (hw_in_y w hw)).1
    have hne_s : s(p (Fin.last L), w) ≠ s(p 0, p ⟨1, by omega⟩) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hp0_ne_pL h1.symm
      · exact hw_ne_p0 h2
    have hpL_in_0 : p (Fin.last L) ∈ T.pathSlice p 0 := by
      rw [pathSlice_zero_eq_edgeSide hL]
      exact (hadj.mem_edgeSide_iff (u := p 0) (v := p ⟨1, by omega⟩) hne_s).mpr hw_in_0
    exact Finset.disjoint_left.mp hdisj_slices hpL_in_0 (self_mem_pathSlice T p (Fin.last L))
  have hnot_adj_0w : ∀ w ∈ Nx, ¬T.Adj (p 0) w := fun w hw hadj ↦ by
    have hw_ne_pL : w ≠ p (Fin.last L) := (hNx w hw).1.ne.symm
    have hw_in_L : w ∈ T.edgeSide (p (Fin.last L)) (p ⟨L - 1, by omega⟩) := by
      rw [← pathSlice_last_eq_edgeSide hL]
      exact (Finset.mem_sdiff.mp (hw_in_x w hw)).1
    have hne_s : s(p 0, w) ≠ s(p (Fin.last L), p ⟨L - 1, by omega⟩) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hp0_ne_pL h1
      · exact hw_ne_pL h2
    have hp0_in_L : p 0 ∈ T.pathSlice p (Fin.last L) := by
      rw [pathSlice_last_eq_edgeSide hL]
      exact (hadj.mem_edgeSide_iff
        (u := p (Fin.last L)) (v := p ⟨L - 1, by omega⟩) hne_s).mpr hw_in_L
    exact Finset.disjoint_left.mp hdisj_slices (self_mem_pathSlice T p 0) hp0_in_L
  exact ⟨hsub_y, hsub_x, hdisj_B, hdisj_N, hp0_ne_pL, hp0_not_Ny, hp0_not_Nx, hpL_not_Ny,
    hpL_not_Nx, hnot_adj_Lw, hnot_adj_0w⟩

/-- Degree of `p 0` after `branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx`. -/
theorem IsTree.degree_branchSwapGraph_zero {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p)
    {Ny Nx : Finset V}
    (hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩)
    (hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩)
    [DecidableRel T.Adj]
    [DecidableRel (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).Adj] :
    (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).degree (p 0) =
      T.degree (p 0) - Ny.card + Nx.card := by
  classical
  let y := p 0; let x := p (Fin.last L)
  let T' := T.branchSwapGraph y x Ny Nx
  obtain ⟨_, _, _, _, hyx, hy_not_Ny, hy_not_Nx, hx_not_Ny, _, _, hnot_0w⟩ :=
    hT.offPath_mem_props hL hp hNy hNx
  have hNy_sub : Ny ⊆ T.neighborFinset y := fun w hw ↦
    (T.mem_neighborFinset y w).mpr (hNy w hw).1
  have hdisj_Nx : Disjoint (T.neighborFinset y \ Ny) Nx := Finset.disjoint_left.mpr fun w hw hwx ↦
    hnot_0w w hwx ((T.mem_neighborFinset y w).mp (Finset.mem_sdiff.mp hw).1)
  have hset : T'.neighborFinset y = (T.neighborFinset y \ Ny) ∪ Nx := by
    ext w
    rw [T'.mem_neighborFinset, Finset.mem_union, Finset.mem_sdiff, T.mem_neighborFinset,
      branchSwapGraph_adj]
    constructor
    · rintro ⟨_, ⟨hadj, h1, _, _, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact Or.inl ⟨hadj, fun hw ↦ h1 ⟨rfl, hw⟩⟩
      · exact (hyx h1).elim
      · exact (hy_not_Ny h2).elim
      · exact Or.inr h2
      · exact (hy_not_Nx h2).elim
    · rintro (⟨hadj, hnot_Ny⟩ | hwx)
      · refine ⟨hadj.ne, Or.inl ⟨hadj, fun h ↦ hnot_Ny h.2, fun h ↦ hadj.ne h.1.symm,
          fun h ↦ hyx h.1, fun h ↦ ?_⟩⟩
        exact hy_not_Nx h.2
      · exact ⟨fun hwy ↦ hy_not_Nx (by rw [← hwy] at hwx; exact hwx),
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hwx⟩)))⟩
  change (T'.neighborFinset y).card = _
  rw [hset, Finset.card_union_of_disjoint hdisj_Nx, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hNy_sub, T.card_neighborFinset_eq_degree]

/-- Degree of `p (Fin.last L)` after `branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx`. -/
theorem IsTree.degree_branchSwapGraph_last {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p)
    {Ny Nx : Finset V}
    (hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩)
    (hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩)
    [DecidableRel T.Adj]
    [DecidableRel (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).Adj] :
    (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).degree (p (Fin.last L)) =
      T.degree (p (Fin.last L)) - Nx.card + Ny.card := by
  classical
  let y := p 0; let x := p (Fin.last L)
  let T' := T.branchSwapGraph y x Ny Nx
  obtain ⟨_, _, _, _, hyx, _, _, hx_not_Ny, hx_not_Nx, hnot_Lw, _⟩ :=
    hT.offPath_mem_props hL hp hNy hNx
  have hNx_sub : Nx ⊆ T.neighborFinset x := fun w hw ↦
    (T.mem_neighborFinset x w).mpr (hNx w hw).1
  have hdisj_Ny : Disjoint (T.neighborFinset x \ Nx) Ny := Finset.disjoint_left.mpr fun w hw hwy ↦
    hnot_Lw w hwy ((T.mem_neighborFinset x w).mp (Finset.mem_sdiff.mp hw).1)
  have hset : T'.neighborFinset x = (T.neighborFinset x \ Nx) ∪ Ny := by
    ext w
    rw [T'.mem_neighborFinset, Finset.mem_union, Finset.mem_sdiff, T.mem_neighborFinset,
      branchSwapGraph_adj]
    constructor
    · rintro ⟨_, ⟨hadj, _, _, h3, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩⟩
      · exact Or.inl ⟨hadj, fun hw ↦ h3 ⟨rfl, hw⟩⟩
      · exact Or.inr h2
      · exact (hx_not_Ny h2).elim
      · exact (hyx h1.symm).elim
      · exact (hx_not_Nx h2).elim
    · rintro (⟨hadj, hnot_Nx⟩ | hwy)
      · refine ⟨hadj.ne, Or.inl ⟨hadj, fun h ↦ hyx h.1.symm, fun h ↦ hx_not_Ny h.2,
          fun h ↦ hnot_Nx h.2, fun h ↦ hadj.ne h.1.symm⟩⟩
      · exact ⟨fun hwx ↦ hx_not_Ny (by rw [← hwx] at hwy; exact hwy),
          Or.inr (Or.inl ⟨rfl, hwy⟩)⟩
  change (T'.neighborFinset x).card = _
  rw [hset, Finset.card_union_of_disjoint hdisj_Ny, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hNx_sub, T.card_neighborFinset_eq_degree]

/-- Every vertex other than `p 0` and `p (Fin.last L)` preserves its exact degree under
`branchSwapGraph`. -/
theorem IsTree.degree_branchSwapGraph_of_ne {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p)
    {Ny Nx : Finset V}
    (hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩)
    (hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩)
    [DecidableRel T.Adj]
    [DecidableRel (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).Adj]
    {v : V} (hv0 : v ≠ p 0) (hvL : v ≠ p (Fin.last L)) :
    (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).degree v = T.degree v := by
  classical
  let y := p 0; let x := p (Fin.last L)
  let T' := T.branchSwapGraph y x Ny Nx
  obtain ⟨_, _, _, hdisj_N, _, _, _, _, _, hnot_Lw, hnot_0w⟩ :=
    hT.offPath_mem_props hL hp hNy hNx
  by_cases hvNy : v ∈ Ny
  · have hv_not_Nx : v ∉ Nx := Finset.disjoint_left.mp hdisj_N hvNy
    have hset : T'.neighborFinset v = insert x ((T.neighborFinset v).erase y) := by
      ext w
      rw [T'.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, T.mem_neighborFinset,
        branchSwapGraph_adj]
      constructor
      · rintro ⟨_, ⟨hadj, _, h2, _, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact Or.inr ⟨fun hwy ↦ h2 ⟨hwy, hvNy⟩, hadj⟩
        · exact (hvL h1).elim
        · exact Or.inl h1
        · exact (hv0 h1).elim
        · exact (hv_not_Nx h2).elim
      · rintro (rfl | ⟨hwy, hadj⟩)
        · exact ⟨hvL, Or.inr (Or.inr (Or.inl ⟨rfl, hvNy⟩))⟩
        · refine ⟨hadj.ne, Or.inl ⟨hadj, fun h ↦ hv0 h.1, fun h ↦ hwy h.1,
            fun h ↦ hvL h.1, fun h ↦ hv_not_Nx h.2⟩⟩
    have hx_not : x ∉ (T.neighborFinset v).erase y := by
      rw [Finset.mem_erase, T.mem_neighborFinset]
      exact fun h ↦ hnot_Lw v hvNy h.2.symm
    change (T'.neighborFinset v).card = _
    rw [hset, Finset.card_insert_of_notMem hx_not,
      Finset.card_erase_add_one ((T.mem_neighborFinset v y).mpr (hNy v hvNy).1.symm),
      T.card_neighborFinset_eq_degree]
  · by_cases hvNx : v ∈ Nx
    · have hset : T'.neighborFinset v = insert y ((T.neighborFinset v).erase x) := by
        ext w
        rw [T'.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, T.mem_neighborFinset,
          branchSwapGraph_adj]
        constructor
        · rintro ⟨_, ⟨hadj, _, _, _, h4⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact Or.inr ⟨fun hwx ↦ h4 ⟨hwx, hvNx⟩, hadj⟩
          · exact (hvL h1).elim
          · exact (hvNy h2).elim
          · exact (hv0 h1).elim
          · exact Or.inl h1
        · rintro (rfl | ⟨hwx, hadj⟩)
          · exact ⟨hv0, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hvNx⟩)))⟩
          · refine ⟨hadj.ne, Or.inl ⟨hadj, fun h ↦ hv0 h.1, fun h ↦ hvNy h.2,
              fun h ↦ hvL h.1, fun h ↦ hwx h.1⟩⟩
      have hy_not : y ∉ (T.neighborFinset v).erase x := by
        rw [Finset.mem_erase, T.mem_neighborFinset]
        exact fun h ↦ hnot_0w v hvNx h.2.symm
      change (T'.neighborFinset v).card = _
      rw [hset, Finset.card_insert_of_notMem hy_not,
        Finset.card_erase_add_one ((T.mem_neighborFinset v x).mpr (hNx v hvNx).1.symm),
        T.card_neighborFinset_eq_degree]
    · have hset : T'.neighborFinset v = T.neighborFinset v := by
        ext w
        rw [T'.mem_neighborFinset, T.mem_neighborFinset, branchSwapGraph_adj]
        constructor
        · rintro ⟨_, ⟨hadj, _, _, _, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · exact hadj
          · exact (hvL h1).elim
          · exact (hvNy h2).elim
          · exact (hv0 h1).elim
          · exact (hvNx h2).elim
        · intro hadj
          exact ⟨hadj.ne, Or.inl ⟨hadj, fun h ↦ hv0 h.1, fun h ↦ hvNy h.2,
            fun h ↦ hvL h.1, fun h ↦ hvNx h.2⟩⟩
      change (T'.neighborFinset v).card = _
      rw [hset, T.card_neighborFinset_eq_degree]

/-- When `T.degree (p 0) - Ny.card = T.degree (p (Fin.last L)) - Nx.card`, `branchSwapGraph`
preserves both `degreeMultiset` and `nonLeafDegreeSeq` (via `Equiv.swap (p 0) (p (Fin.last L))`). -/
theorem IsTree.degreeMultiset_branchSwapGraph_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p)
    {Ny Nx : Finset V}
    [DecidableRel T.Adj]
    (hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩)
    (hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩)
    (hbal : T.degree (p 0) - Ny.card = T.degree (p (Fin.last L)) - Nx.card) :
    (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).degreeMultiset = T.degreeMultiset ∧
      (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).nonLeafDegreeSeq = T.nonLeafDegreeSeq := by
  classical
  let y := p 0; let x := p (Fin.last L)
  let T' := T.branchSwapGraph y x Ny Nx
  have hNy_le : Ny.card ≤ T.degree y :=
    Finset.card_le_card fun w hw ↦ (T.mem_neighborFinset y w).mpr (hNy w hw).1
  have hNx_le : Nx.card ≤ T.degree x :=
    Finset.card_le_card fun w hw ↦ (T.mem_neighborFinset x w).mpr (hNx w hw).1
  have hswap : ∀ v : V, T'.degree (Equiv.swap y x v) = T.degree v := fun v ↦ by
    by_cases hvy : v = y
    · subst hvy
      rw [Equiv.swap_apply_left]
      have hL_deg := hT.degree_branchSwapGraph_last hL hp hNy hNx
      dsimp only [T', y, x] at hNy_le hNx_le hL_deg ⊢
      convert (by omega :
        (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).degree (p (Fin.last L)) = T.degree (p 0))
    · by_cases hvx : v = x
      · subst hvx
        rw [Equiv.swap_apply_right]
        have h0_deg := hT.degree_branchSwapGraph_zero hL hp hNy hNx
        dsimp only [T', y, x] at hNy_le hNx_le h0_deg ⊢
        convert (by omega :
          (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).degree (p 0) =
            T.degree (p (Fin.last L)))
      · rw [Equiv.swap_apply_of_ne_of_ne hvy hvx]
        exact hT.degree_branchSwapGraph_of_ne hL hp hNy hNx hvy hvx
  exact ⟨(degreeMultiset_eq_of_equiv_degree (Equiv.swap y x) hswap).symm,
    (nonLeafDegreeSeq_eq_of_equiv_degree (Equiv.swap y x) hswap).symm⟩

/-- Off-path branch swapping along an indexed path in a tree produces a tree. -/
theorem IsTree.isTree_branchSwapGraph {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → W} (hp : T.IsIndexedTreePath p)
    {Ny Nx : Finset W}
    (hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩)
    (hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩) :
    (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).IsTree := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let y := p 0; let x := p (Fin.last L)
  let T' := T.branchSwapGraph y x Ny Nx
  let _ : Nonempty W := hT.connected.nonempty
  obtain ⟨_, _, _, _, hyx, hy_not_Ny, hy_not_Nx, hx_not_Ny, hx_not_Nx, _, _⟩ :=
    hT.offPath_mem_props hL hp hNy hNx
  have hspine : ∀ k : ℕ, (hk : k ≤ L) → T'.Reachable (p 0) (p ⟨k, by omega⟩) := by
    intro k hk
    induction k with
    | zero => exact Reachable.refl (p 0)
    | succ k ih =>
      let idx : Fin L := ⟨k, by omega⟩
      have hadj_T : T.Adj (p idx.castSucc) (p idx.succ) := hp.2 idx
      have hadj_T' : T'.Adj (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) := by
        rw [branchSwapGraph_adj]
        refine ⟨hadj_T.ne, Or.inl ⟨hadj_T, ?_, ?_, ?_, ?_⟩⟩
        · rintro ⟨h1, h2⟩
          have hk0 : k = 0 := congrArg Fin.val (hp.1 h1)
          subst hk0
          exact (hNy _ h2).2 rfl
        · rintro ⟨h1, _⟩
          have hv := congrArg Fin.val (hp.1 h1); dsimp at hv; omega
        · rintro ⟨h1, _⟩
          have hv := congrArg Fin.val (hp.1 h1); dsimp [x, Fin.last] at hv; omega
        · rintro ⟨h1, h2⟩
          have hkL : k + 1 = L := congrArg Fin.val (hp.1 h1)
          have hfin : (⟨k, by omega⟩ : Fin (L + 1)) = ⟨L - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          exact (hNx _ h2).2 (congrArg p hfin)
      exact (ih (by omega)).trans hadj_T'.reachable
  have hyx_reach : T'.Reachable y x := hspine L le_rfl
  have hedge_reach : ∀ {a b : W}, T.Adj a b → T'.Reachable a b := by
    intro a b hab
    by_cases h1 : a = y ∧ b ∈ Ny
    · obtain ⟨rfl, hb⟩ := h1
      have hxw : T'.Adj x b := (branchSwapGraph_adj T y x Ny Nx x b).mpr
        ⟨fun hxb ↦ hx_not_Ny (by rw [← hxb] at hb; exact hb), Or.inr (Or.inl ⟨rfl, hb⟩)⟩
      exact hyx_reach.trans hxw.reachable
    · by_cases h2 : b = y ∧ a ∈ Ny
      · obtain ⟨rfl, ha⟩ := h2
        have hxw : T'.Adj x a := (branchSwapGraph_adj T y x Ny Nx x a).mpr
          ⟨fun hxa ↦ hx_not_Ny (by rw [← hxa] at ha; exact ha), Or.inr (Or.inl ⟨rfl, ha⟩)⟩
        exact (hyx_reach.trans hxw.reachable).symm
      · by_cases h3 : a = x ∧ b ∈ Nx
        · obtain ⟨rfl, hb⟩ := h3
          have hyw : T'.Adj y b := (branchSwapGraph_adj T y x Ny Nx y b).mpr
            ⟨fun hyb ↦ hy_not_Nx (by rw [← hyb] at hb; exact hb),
              Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)))⟩
          exact hyx_reach.symm.trans hyw.reachable
        · by_cases h4 : b = x ∧ a ∈ Nx
          · obtain ⟨rfl, ha⟩ := h4
            have hyw : T'.Adj y a := (branchSwapGraph_adj T y x Ny Nx y a).mpr
              ⟨fun hya ↦ hy_not_Nx (by rw [← hya] at ha; exact ha),
                Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ha⟩)))⟩
            exact (hyx_reach.symm.trans hyw.reachable).symm
          · exact Adj.reachable ((branchSwapGraph_adj T y x Ny Nx a b).mpr
              ⟨hab.ne, Or.inl ⟨hab, h1, h2, h3, h4⟩⟩)
  have hpre : T'.Preconnected := fun u v ↦ by
    obtain ⟨q⟩ := hT.connected.preconnected u v
    induction q with
    | nil => exact Reachable.refl _
    | cons hab _ ih => exact (hedge_reach hab).trans ih
  have hNy_le : Ny.card ≤ T.degree y :=
    Finset.card_le_card fun w hw ↦ (T.mem_neighborFinset y w).mpr (hNy w hw).1
  have hNx_le : Nx.card ≤ T.degree x :=
    Finset.card_le_card fun w hw ↦ (T.mem_neighborFinset x w).mpr (hNx w hw).1
  have hsum_deg : ∑ v : W, T'.degree v = ∑ v : W, T.degree v := by
    have hsplit : ∀ f : W → ℕ, ∑ v : W, f v =
        f y + f x + ∑ v ∈ (Finset.univ.erase y).erase x, f v := fun f ↦ by
      have hy_mem : y ∈ (Finset.univ : Finset W) := Finset.mem_univ y
      have hx_mem : x ∈ (Finset.univ : Finset W).erase y :=
        Finset.mem_erase.mpr ⟨hyx.symm, Finset.mem_univ x⟩
      rw [← Finset.add_sum_erase _ f hy_mem, ← Finset.add_sum_erase _ f hx_mem, add_assoc]
    rw [hsplit (fun v ↦ T'.degree v), hsplit (fun v ↦ T.degree v)]
    have h0 := hT.degree_branchSwapGraph_zero hL hp hNy hNx
    have hL_d := hT.degree_branchSwapGraph_last hL hp hNy hNx
    have hrest : ∑ v ∈ (Finset.univ.erase y).erase x, T'.degree v =
        ∑ v ∈ (Finset.univ.erase y).erase x, T.degree v :=
      Finset.sum_congr rfl fun v hv ↦ by
        obtain ⟨hvx, hv_ey⟩ := Finset.mem_erase.mp hv
        exact hT.degree_branchSwapGraph_of_ne hL hp hNy hNx (Finset.mem_erase.mp hv_ey).1 hvx
    dsimp only [T', y, x] at hNy_le hNx_le h0 hL_d hrest ⊢
    rw [h0, hL_d, hrest]
    omega
  have hcard_eq : 2 * T'.edgeFinset.card = 2 * T.edgeFinset.card := by
    rw [← T'.sum_degrees_eq_twice_card_edges, ← T.sum_degrees_eq_twice_card_edges, hsum_deg]
  have hcard_T : T.edgeFinset.card + 1 = Fintype.card W := hT.card_edgeFinset
  exact isTree_of_connected_of_card_edgeFinset (G := T') ⟨hpre⟩ (by omega)


/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 4`: swapping off-path leaves `{2, 3}` of
`starGraph (0 : Fin 4)` to leaf `1` preserves `IsTree`. -/
theorem isTree_branchSwapGraph_star_fin4 :
    ((starGraph (0 : Fin 4)).branchSwapGraph 0 1 {2, 3} ∅).IsTree := by
  let p : Fin 2 → Fin 4 := ![0, 1]
  have hp : (starGraph (0 : Fin 4)).IsIndexedTreePath p := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
    · fin_cases i; simp [p, starGraph]
  have hNy : ∀ w ∈ ({2, 3} : Finset (Fin 4)),
      (starGraph (0 : Fin 4)).Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩ := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · simp [p, starGraph]
    · rw [Finset.mem_singleton.mp hw']; simp [p, starGraph]
  have hNx : ∀ w ∈ (∅ : Finset (Fin 4)),
      (starGraph (0 : Fin 4)).Adj (p (Fin.last 1)) w ∧ w ≠ p ⟨0, by omega⟩ :=
    fun _ hw ↦ (Finset.notMem_empty _ hw).elim
  exact (isTree_starGraph 0).isTree_branchSwapGraph le_rfl hp hNy hNx

end PathBranchSwap

end SimpleGraph
