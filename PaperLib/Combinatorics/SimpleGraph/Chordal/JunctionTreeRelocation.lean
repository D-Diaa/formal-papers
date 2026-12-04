module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Edge Relocation and Unique-Bag Vertices on Junction Trees

This module provides reusable tree-sector lemmas, edge-relocation operations on junction trees,
leaf counting, and unique-bag vertex existence lemmas for junction trees of simple graphs.

## Main Definitions

* `SimpleGraph.relocateEdge`: Relocates edge `s(u, v)` in a graph `T` to `s(y, v)`.
* `SimpleGraph.numLeaves`: Number of degree-`1` vertices (leaves) of a graph `T`.
* `SimpleGraph.IsUniqueBagVertex`: `z` belongs to `bag x` and to no other bag.

## Main Results

* `SimpleGraph.relocateEdge_isTree`: Relocating edge `s(u, v)` to `s(y, v)` with
  `y ∉ hT.sector u v` and `y ≠ u` preserves the tree property.
* `SimpleGraph.relocateEdge_isJunctionTree`: If additionally `bag u ∩ bag v ⊆ bag y`, edge
  relocation preserves the junction-tree property.
* `SimpleGraph.relocateEdge_ncard_u`, `SimpleGraph.relocateEdge_ncard_y`,
  `SimpleGraph.relocateEdge_ncard_of_ne`: Exact degree updates under edge relocation.
* `SimpleGraph.exists_isUniqueBagVertex_of_ncard_eq_one`,
  `SimpleGraph.exists_isUniqueBagVertex_of_ncard_eq_two`: Existence of unique-bag vertices at
  degree-`1` and separator-dominated degree-`2` nodes of a junction tree.

All results are proved under standard Lean axioms.
-/

public section

namespace SimpleGraph

section TreeSectors

variable {I : Type*} {T : SimpleGraph I}

/-- Any walk starting in `S` and ending outside `S` crosses an edge from `S` to `Sᶜ`. -/
theorem exists_edge_mem_notMem_of_walk {W : Type*} {H : SimpleGraph W} {S : Set W}
    {a b : W} (p : H.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x y : W, H.Adj x y ∧ x ∈ S ∧ y ∉ S ∧ y ∈ p.support ∧ s(x, y) ∈ p.edges := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ S
    · obtain ⟨x, y, hxy, hxS, hyS, hy_sup, he⟩ := ih hv hb
      exact ⟨x, y, hxy, hxS, hyS, List.mem_cons_of_mem _ hy_sup, List.mem_cons_of_mem _ he⟩
    · exact ⟨u, v, hadj, ha, hv, List.mem_cons_of_mem _ (Walk.start_mem_support _),
        List.mem_cons_self ..⟩

/-- If `v` does not appear on a walk `r`, then no edge of `r` is incident to `v`. -/
theorem ne_edge_of_notMem_support {u v a b : I} {r : T.Walk a b} (hv : v ∉ r.support) :
    ∀ e ∈ r.edges, e ≠ s(u, v) := fun _ he heq ↦
  hv (Walk.snd_mem_support_of_mem_edges _ (heq ▸ he))

/-- In a tree `T`, the unique edge crossing out of `hT.sector i j` along `T.Adj i j` is `(j, i)`. -/
theorem eq_of_adj_sector_notMem (hT : T.IsTree) {i j x y : I}
    (hij : T.Adj i j) (hxy : T.Adj x y) (hx : x ∈ hT.sector i j) (hy : y ∉ hT.sector i j) :
    x = j ∧ y = i := by
  have hchild_ij : hT.IsChild i i j := ⟨hij, hT.isAncestor_root i j⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := i)).mp hxy with hchild | hpar
  · exact (hy (hT.isAncestor_trans hx hchild.isAncestor)).elim
  · have hxi : x ≠ i := fun heq ↦ hT.notMem_sector_of_isChild hchild_ij (heq ▸ hx)
    have hparent : hT.treeParent i x = y := hT.isAncestor_treeParent_of_isChild hpar
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxi).mp hx with rfl | hanc
    · exact ⟨rfl, hpar.unique_parent hchild_ij⟩
    · exact (hy (hparent ▸ hanc)).elim

/-- Every walk from outside `hT.sector p q` into `hT.sector p q` traverses edge `s(p, q)`. -/
theorem mem_edges_of_notMem_sector_of_mem_sector (hT : T.IsTree) {p q x z : I}
    (hpq : T.Adj p q) (hx : x ∉ hT.sector p q) (hz : z ∈ hT.sector p q) (r : T.Walk x z) :
    s(p, q) ∈ r.edges := by
  obtain ⟨a, b, hab, ha, hb, -, he⟩ := exists_edge_mem_notMem_of_walk r.reverse hz hx
  obtain ⟨rfl, rfl⟩ := eq_of_adj_sector_notMem hT hpq hab ha hb
  rw [Walk.edges_reverse, List.mem_reverse] at he
  simpa only [Sym2.eq_swap] using he

/-- For an edge `T.Adj p q`, `z ∈ hT.sector p q` iff `p` is not on the unique path from `q` to `z`.
-/
theorem mem_sector_iff_notMem_uniquePath (hT : T.IsTree) {p q z : I} (hpq : T.Adj p q) :
    z ∈ hT.sector p q ↔ p ∉ (hT.uniquePath q z).support := by
  constructor
  · intro hz
    have hpq_eq : hT.uniquePath p q = Walk.cons hpq .nil :=
      (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp [hpq.ne]))).symm
    have happ : hT.uniquePath p z = Walk.cons hpq (hT.uniquePath q z) := by
      have h := hT.uniquePath_append_of_mem_support hz
      rw [hpq_eq] at h; exact h.symm
    have hp_isPath := hT.uniquePath_isPath p z
    rw [happ, Walk.cons_isPath_iff] at hp_isPath
    exact hp_isPath.2
  · intro hp_not
    have hcons : (Walk.cons hpq (hT.uniquePath q z)).IsPath :=
      (Walk.cons_isPath_iff hpq _).mpr ⟨hT.uniquePath_isPath q z, hp_not⟩
    have heq : hT.uniquePath p z = Walk.cons hpq (hT.uniquePath q z) :=
      (hT.uniquePath_eq_of_isPath hcons).symm
    rw [hT.mem_sector_iff, hT.isAncestor_def, heq, Walk.support_cons]
    exact List.mem_cons_of_mem _ (Walk.start_mem_support _)

/-- Any vertex on the unique path from `q` to `z ∈ hT.sector p q` also lies in `hT.sector p q`. -/
theorem mem_sector_of_mem_uniquePath (hT : T.IsTree) {p q z w : I} (hpq : T.Adj p q)
    (hz : z ∈ hT.sector p q) (hw : w ∈ (hT.uniquePath q z).support) : w ∈ hT.sector p q := by
  have hp_not : p ∉ (hT.uniquePath q z).support :=
    (mem_sector_iff_notMem_uniquePath hT hpq).mp hz
  rw [mem_sector_iff_notMem_uniquePath hT hpq]
  intro hp_w
  apply hp_not
  rw [← hT.uniquePath_append_of_mem_support hw, Walk.mem_support_append_iff]
  exact .inl hp_w

/-- Changing the root of a sector along a parent-child edge preserves the sector. -/
theorem sector_eq_of_isChild (hT : T.IsTree) {c u v : I} (hch : hT.IsChild c u v) :
    hT.sector u v = hT.sector c v := by
  ext z
  rw [mem_sector_iff_notMem_uniquePath hT hch.adj]
  constructor
  · intro hu_not
    by_contra hz_not
    obtain ⟨a, b, hab, ha, hb, hb_sup, -⟩ :=
      exists_edge_mem_notMem_of_walk (hT.uniquePath v z) (hT.self_mem_sector c v) hz_not
    rcases (hT.adj_iff_isChild_or_isChild (o := c)).mp hab with hca | hpar
    · exact hb (hT.isAncestor_trans ha hca.isAncestor)
    · have ha_ne_c : a ≠ c := hpar.ne_root
      have hb_eq : hT.treeParent c a = b := hT.isAncestor_treeParent_of_isChild hpar
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent ha_ne_c).mp ha with rfl | hanc
      · rw [hT.isAncestor_treeParent_of_isChild hch] at hb_eq
        exact hu_not (hb_eq ▸ hb_sup)
      · exact hb (hb_eq ▸ hanc)
  · intro hz hu_mem
    have happ : (hT.uniquePath c v).append (hT.uniquePath v z) = hT.uniquePath c z :=
      hT.uniquePath_append_of_mem_support hz
    have hnodup : (hT.uniquePath c z).support.Nodup := (hT.uniquePath_isPath c z).support_nodup
    rw [← happ, Walk.support_append] at hnodup
    have hu_tail : u ∈ (hT.uniquePath v z).support.tail := by
      cases hsup : (hT.uniquePath v z).support with
      | nil => simp [hsup] at hu_mem
      | cons hd tl =>
        have hhd : hd = v := by have := Walk.head_support (hT.uniquePath v z); simp_all
        rw [hsup, List.mem_cons] at hu_mem
        rcases hu_mem with rfl | hu_tl
        · exact (hch.ne hhd).elim
        · simpa [hsup] using hu_tl
    exact (List.nodup_append.mp hnodup).2.2 u hch.isAncestor u hu_tail rfl

/-- Any non-root ancestor `u` of `z ∈ hT.sector c a` also lies in `hT.sector c a`. -/
theorem mem_sector_of_isAncestor_ne_root (hT : T.IsTree) {c a u z : I}
    (hca : T.Adj c a) (hz : z ∈ hT.sector c a) (hanc : hT.IsAncestor c u z) (huc : u ≠ c) :
    u ∈ hT.sector c a := by
  have hca_eq : hT.uniquePath c a = Walk.cons hca .nil :=
    (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp [hca.ne]))).symm
  have happ : hT.uniquePath c z = Walk.cons hca (hT.uniquePath a z) := by
    have h := hT.uniquePath_append_of_mem_support hz
    rw [hca_eq] at h; exact h.symm
  rw [hT.isAncestor_def, happ, Walk.support_cons, List.mem_cons] at hanc
  rcases hanc with rfl | hu_az
  · exact (huc rfl).elim
  · exact mem_sector_of_mem_uniquePath hT hca hz hu_az

/-- Every finite sector away from a neighbor `a` of `c` contains a leaf of `T`. -/
theorem exists_leaf_in_sector [Finite I] (hT : T.IsTree) {c a : I} (hca : T.Adj c a) :
    ∃ ℓ ∈ hT.sector c a, (T.neighborSet ℓ).ncard = 1 := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let S : Finset I := Finset.univ.filter fun x : I ↦ x ∈ hT.sector c a
  have hS_ne : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hT.self_mem_sector c a⟩⟩
  obtain ⟨ℓ, hℓS, hℓ_max⟩ := Finset.exists_max_image S (fun x ↦ T.dist c x) hS_ne
  have hℓ_sec : ℓ ∈ hT.sector c a := (Finset.mem_filter.mp hℓS).2
  have hℓ_ne_c : ℓ ≠ c := fun heq ↦
    hT.notMem_sector_of_isChild ⟨hca, hT.isAncestor_root c a⟩ (heq ▸ hℓ_sec)
  let p := hT.treeParent c ℓ
  have hp_adj : T.Adj ℓ p := (hT.adj_treeParent hℓ_ne_c).symm
  refine ⟨ℓ, hℓ_sec, ?_⟩
  rw [ncard_neighborSet]
  by_contra hdeg_ne
  have hdeg_pos : 1 ≤ T.degree ℓ :=
    Finset.card_pos.mpr ⟨p, (T.mem_neighborFinset ℓ p).mpr hp_adj⟩
  have hdeg_ge : 2 ≤ T.degree ℓ := by omega
  obtain ⟨w, hw_mem, hw_ne_p⟩ := Finset.exists_mem_ne hdeg_ge p
  have hℓw : T.Adj ℓ w := (T.mem_neighborFinset ℓ w).mp hw_mem
  have hchild : hT.IsChild c ℓ w := by
    rcases (hT.adj_iff_isChild_or_isChild (o := c)).mp hℓw with hc | hp
    · exact hc
    · exact (hw_ne_p (hT.isAncestor_treeParent_of_isChild hp).symm).elim
  have hw_sec : w ∈ hT.sector c a := hT.isAncestor_trans hℓ_sec hchild.isAncestor
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_sec⟩
  have hdist : T.dist c w = T.dist c ℓ + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
  have hle := hℓ_max w hwS
  omega

/-- The unique path between vertices in distinct root-adjacent sectors passes through the root `c`.
-/
theorem mem_uniquePath_of_disjoint_sector (hT : T.IsTree) {c a₁ a₂ x₁ x₂ : I}
    (hca₁ : T.Adj c a₁) (hca₂ : T.Adj c a₂) (ha₁₂ : a₁ ≠ a₂)
    (hx₁ : x₁ ∈ hT.sector c a₁) (hx₂ : x₂ ∈ hT.sector c a₂) :
    c ∈ (hT.uniquePath x₁ x₂).support := by
  by_contra hc_not
  have hwalk_c : ∀ (y₁ y₂ : I) (q : T.Walk y₁ y₂), y₁ ∈ hT.sector c a₁ →
      c ∉ q.support → y₂ ∈ hT.sector c a₁ := by
    intro y₁ y₂ q hy₁ hc_q
    induction q with
    | nil => exact hy₁
    | @cons α β _ hαβ _ ih =>
      have hc_α : α ≠ c := fun h ↦ hc_q (h ▸ Walk.start_mem_support _)
      have hc_β : β ≠ c := fun h ↦
        hc_q (List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support _))
      have hβ_sec : β ∈ hT.sector c a₁ := by
        rcases (hT.adj_iff_isChild_or_isChild (o := c)).mp hαβ with hch | hpar
        · exact hT.isAncestor_trans hy₁ hch.isAncestor
        · have hpar_eq : hT.treeParent c α = β := hT.isAncestor_treeParent_of_isChild hpar
          have hα_ne_a₁ : α ≠ a₁ := fun h ↦
            hc_β (hpar_eq ▸ h ▸ hT.isAncestor_treeParent_of_isChild
              ⟨hca₁, hT.isAncestor_root c a₁⟩)
          rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hc_α).mp hy₁ with rfl | hanc'
          · exact (hα_ne_a₁ rfl).elim
          · exact hpar_eq ▸ hanc'
      exact ih hβ_sec fun h ↦ hc_q (List.mem_cons_of_mem _ h)
  exact Set.disjoint_left.mp
    (hT.disjoint_sector_of_isChild_ne ⟨hca₁, hT.isAncestor_root c a₁⟩
      ⟨hca₂, hT.isAncestor_root c a₂⟩ ha₁₂)
    (hwalk_c x₁ x₂ (hT.uniquePath x₁ x₂) hx₁ hc_not) hx₂

/-- For `u` in sector `(c, a₁)` above `v` and `x₃` in a disjoint sector `(c, a₃)`, the parent of
`u` lies on the unique path from `v` to `x₃`. -/
theorem parent_mem_uniquePath_across_root (hT : T.IsTree) {c a₁ a₃ u v x₃ : I}
    (hca₁ : T.Adj c a₁) (hca₃ : T.Adj c a₃) (ha₁₃ : a₁ ≠ a₃)
    (hu_sec : u ∈ hT.sector c a₁) (hanc_uv : hT.IsAncestor c u v) (hx₃ : x₃ ∈ hT.sector c a₃) :
    hT.treeParent c u ∈ (hT.uniquePath v x₃).support := by
  have hu_ne_c : u ≠ c := fun h ↦
    hT.notMem_sector_of_isChild ⟨hca₁, hT.isAncestor_root c a₁⟩ (h ▸ hu_sec)
  have hc_on_vx₃ : c ∈ (hT.uniquePath v x₃).support :=
    mem_uniquePath_of_disjoint_sector hT hca₁ hca₃ ha₁₃
      (hT.isAncestor_trans hu_sec hanc_uv) hx₃
  have hu_on_vc : u ∈ (hT.uniquePath v c).support := by
    rw [← hT.uniquePath_reverse c v, Walk.support_reverse, List.mem_reverse]; exact hanc_uv
  have hpu_on_uc : hT.treeParent c u ∈ (hT.uniquePath u c).support := by
    rw [← hT.uniquePath_reverse c u, Walk.support_reverse, List.mem_reverse]
    exact hT.treeParent_isAncestor hu_ne_c
  rw [← hT.uniquePath_append_of_mem_support hc_on_vx₃, Walk.mem_support_append_iff]; left
  rw [← hT.uniquePath_append_of_mem_support hu_on_vc, Walk.mem_support_append_iff]; right
  rw [← hT.uniquePath_append_of_mem_support hpu_on_uc, Walk.mem_support_append_iff]
  exact .inl (Walk.end_mem_support _)

end TreeSectors

section EdgeRelocation

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}

/-- Relocate tree edge `s(u, v)` to `s(y, v)`. -/
@[expose]
def relocateEdge (T : SimpleGraph I) (u v y : I) : SimpleGraph I where
  Adj x z := (T.Adj x z ∧ s(x, z) ≠ s(u, v)) ∨ (s(x, z) = s(y, v) ∧ x ≠ z)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hadj, hne⟩ | ⟨heq, hxz⟩
    · exact .inl ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩
    · exact .inr ⟨by rwa [Sym2.eq_swap], hxz.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hadj, -⟩ | ⟨-, hxx⟩
    · exact T.loopless.irrefl x hadj
    · exact hxx rfl⟩

/-- Adjacency characterization of `relocateEdge`. -/
@[simp, grind =]
theorem relocateEdge_adj_iff (T : SimpleGraph I) (u v y x z : I) :
    (relocateEdge T u v y).Adj x z ↔
      (T.Adj x z ∧ s(x, z) ≠ s(u, v)) ∨ (s(x, z) = s(y, v) ∧ x ≠ z) := Iff.rfl

/-- Definitional equality for `relocateEdge`. -/
theorem relocateEdge_def (T : SimpleGraph I) (u v y : I) :
    relocateEdge T u v y =
      { Adj := fun x z ↦ (T.Adj x z ∧ s(x, z) ≠ s(u, v)) ∨ (s(x, z) = s(y, v) ∧ x ≠ z)
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨hadj, hne⟩ | ⟨heq, hxz⟩
          · exact .inl ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩
          · exact .inr ⟨by rwa [Sym2.eq_swap], hxz.symm⟩⟩
        loopless := ⟨fun x h ↦ by
          rcases h with ⟨hadj, -⟩ | ⟨-, hxx⟩
          · exact T.loopless.irrefl x hadj
          · exact hxx rfl⟩ } := by
  ext x z
  exact relocateEdge_adj_iff T u v y x z

/-- Any edge of `T` distinct from `s(u, v)` remains an edge of `relocateEdge T u v y`. -/
theorem relocateEdge_adj_of_ne {x z u v y : I} (hadj : T.Adj x z)
    (hne : s(x, z) ≠ s(u, v)) : (relocateEdge T u v y).Adj x z :=
  (relocateEdge_adj_iff T u v y x z).mpr (.inl ⟨hadj, hne⟩)

/-- The newly added edge `s(y, v)` is present in `relocateEdge T u v y` when `y ≠ v`. -/
theorem relocateEdge_adj_new {u v y : I} (hyv : y ≠ v) :
    (relocateEdge T u v y).Adj y v :=
  (relocateEdge_adj_iff T u v y y v).mpr (.inr ⟨rfl, hyv⟩)

/-- Any walk in `T` avoiding edge `s(u, v)` lifts to `relocateEdge T u v y`. -/
theorem exists_walk_relocateEdge_of_walk {u v y a b : I} (r : T.Walk a b)
    (hne : ∀ e ∈ r.edges, e ≠ s(u, v)) :
    ∃ r' : (relocateEdge T u v y).Walk a b, r'.support = r.support ∧ (r.IsPath → r'.IsPath) := by
  induction r with
  | nil => exact ⟨.nil, rfl, fun _ ↦ Walk.IsPath.nil⟩
  | @cons α β _ hαβ rest ih =>
    have hαβ' := relocateEdge_adj_of_ne (y := y) hαβ (hne _ (List.mem_cons_self ..))
    obtain ⟨rest', hsup, hp⟩ := ih fun e he ↦ hne e (List.mem_cons_of_mem _ he)
    refine ⟨.cons hαβ' rest', by simp [hsup], fun h ↦ ?_⟩
    rw [Walk.cons_isPath_iff] at h ⊢
    exact ⟨hp h.1, hsup ▸ h.2⟩

private lemma relocateEdge_ne_v (hT : T.IsTree) {u v y : I} (hy : y ∉ hT.sector u v) :
    y ≠ v := fun h ↦ hy (h ▸ hT.self_mem_sector u v)

private lemma relocateEdge_not_adj_new (hT : T.IsTree) {u v y : I}
    (huv : T.Adj u v) (hy : y ∉ hT.sector u v) (hyu : y ≠ u) : ¬ T.Adj y v := fun hyv ↦
  hyu (eq_of_adj_sector_notMem hT huv hyv.symm (hT.self_mem_sector u v) hy).2

private lemma relocateEdge_connected (hT : T.IsTree) {u v y : I}
    (huv : T.Adj u v) (hy : y ∉ hT.sector u v) (hyu : y ≠ u) :
    (relocateEdge T u v y).Connected := by
  let T' := relocateEdge T u v y
  have huv_reach : T'.Reachable u v := by
    obtain ⟨r', -, -⟩ := exists_walk_relocateEdge_of_walk (y := y) (hT.uniquePath u y)
      (ne_edge_of_notMem_support (by simpa only [hT.mem_sector_iff, hT.isAncestor_def] using hy))
    exact r'.reachable.trans (relocateEdge_adj_new (relocateEdge_ne_v hT hy)).reachable
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨u⟩ }
  obtain ⟨p⟩ := hT.connected a b
  induction p with
  | nil => exact Reachable.refl _
  | @cons α β _ hαβ _ ih =>
    have hαβ' : T'.Reachable α β := by
      by_cases heq : s(α, β) = s(u, v)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv_reach
        · exact huv_reach.symm
      · exact (relocateEdge_adj_of_ne hαβ heq).reachable
    exact hαβ'.trans ih

private lemma relocateEdge_edgeFinset [Fintype I] [DecidableEq I] {u v y : I}
    [DecidableRel T.Adj] [DecidableRel (relocateEdge T u v y).Adj] (hyv : y ≠ v) :
    (relocateEdge T u v y).edgeFinset = insert s(y, v) (T.edgeFinset.erase s(u, v)) := by
  ext e
  induction e using Sym2.ind with
  | _ x z =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_erase,
      relocateEdge_adj_iff]
    constructor
    · rintro (⟨hadj, hne⟩ | ⟨heq, -⟩)
      · exact .inr ⟨hne, hadj⟩
      · exact .inl heq
    · rintro (heq | ⟨hne, hadj⟩)
      · refine .inr ⟨heq, fun hxz ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hyv hxz
        · exact hyv hxz.symm
      · exact .inl ⟨hadj, hne⟩

/-- Relocating edge `s(u, v)` to `s(y, v)` with `y ∉ hT.sector u v` and `y ≠ u` yields a tree. -/
theorem relocateEdge_isTree [Finite I] (hT : T.IsTree) {u v y : I}
    (huv : T.Adj u v) (hy : y ∉ hT.sector u v) (hyu : y ≠ u) :
    (relocateEdge T u v y).IsTree := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let T' := relocateEdge T u v y
  have hyv : y ≠ v := relocateEdge_ne_v hT hy
  have hconn : T'.Connected := relocateEdge_connected hT huv hy hyu
  have heq_edges : T'.edgeFinset = insert s(y, v) (T.edgeFinset.erase s(u, v)) :=
    relocateEdge_edgeFinset (T := T) hyv
  have hmem_old : s(u, v) ∈ T.edgeFinset := mem_edgeFinset.mpr huv
  have hnot_new : s(y, v) ∉ T.edgeFinset.erase s(u, v) := by
    rw [Finset.mem_erase, mem_edgeFinset]
    exact fun h ↦ relocateEdge_not_adj_new hT huv hy hyu h.2
  have hcard : T'.edgeFinset.card + 1 = Fintype.card I := by
    rw [heq_edges, Finset.card_insert_of_notMem hnot_new, Finset.card_erase_of_mem hmem_old,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, hmem_old⟩), hT.card_edgeFinset]
  rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
  have hncard : T'.edgeSet.ncard + 1 = Nat.card I := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]; exact hcard
  refine ⟨?_, hncard⟩
  intro w p hp
  let T₀ := T'.deleteEdges {s(y, v)}
  have hdel : T₀ ≤ T.deleteEdges {s(u, v)} := by
    intro x z hxz
    rw [deleteEdges_adj, Set.mem_singleton_iff, relocateEdge_adj_iff] at hxz
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    rcases hxz.1 with ⟨hadj, hne⟩ | ⟨heq, -⟩
    · exact ⟨hadj, hne⟩
    · exact (hxz.2 heq).elim
  have lift_T₀ : ∀ {a b : I} (r : T'.Walk a b), s(y, v) ∉ r.edges →
      ∃ r₀ : T₀.Walk a b, r₀.support = r.support ∧ r₀.edges = r.edges := by
    intro a b r hr
    induction r with
    | nil => exact ⟨.nil, rfl, rfl⟩
    | @cons α β _ hadj _ ih =>
      rw [Walk.edges_cons, List.mem_cons, not_or] at hr
      obtain ⟨r₀, hsup, hed⟩ := ih hr.2
      have hadj₀ : T₀.Adj α β := deleteEdges_adj.mpr ⟨hadj, fun hm ↦ hr.1 hm.symm⟩
      exact ⟨.cons hadj₀ r₀, by simp [hsup], by simp [hed]⟩
  by_cases hmem : s(y, v) ∈ p.edges
  · have hnot_reach : ¬ T₀.Reachable v y := by
      rintro ⟨q⟩
      obtain ⟨a, b, hab₀, haS, hbS, -, -⟩ :=
        exists_edge_mem_notMem_of_walk q (hT.self_mem_sector u v) hy
      have hab := hdel hab₀
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hab
      obtain ⟨rfl, rfl⟩ := eq_of_adj_sector_notMem hT huv hab.1 haS hbS
      exact hab.2 Sym2.eq_swap
    have split_at : ∀ {a b : I} (r : T'.Walk a b), r.edges.Nodup → s(y, v) ∈ r.edges →
        ∃ (c d : I) (r₁ : T'.Walk a c) (r₂ : T'.Walk d b),
          s(c, d) = s(y, v) ∧ s(y, v) ∉ r₁.edges ∧ s(y, v) ∉ r₂.edges := by
      intro a b r hnod hmem_r
      induction r with
      | nil => simp at hmem_r
      | @cons α β _ hadj rest ih =>
        rw [Walk.edges_cons, List.nodup_cons] at hnod
        rw [Walk.edges_cons, List.mem_cons] at hmem_r
        rcases hmem_r with heq | hmem_rest
        · exact ⟨α, β, .nil, rest, heq.symm, by simp, fun hm ↦ hnod.1 (heq ▸ hm)⟩
        · obtain ⟨c, d, r₁, r₂, hcd, h₁, h₂⟩ := ih hnod.2 hmem_rest
          refine ⟨c, d, .cons hadj r₁, r₂, hcd, ?_, h₂⟩
          rw [Walk.edges_cons, List.mem_cons, not_or]
          exact ⟨fun heq ↦ hnod.1 (heq ▸ hmem_rest), h₁⟩
    obtain ⟨c, d, r₁, r₂, hcd, h₁, h₂⟩ := split_at p hp.isTrail.edges_nodup hmem
    have hnot_app : s(y, v) ∉ (r₂.append r₁).edges := by
      rw [Walk.edges_append, List.mem_append]; exact not_or.mpr ⟨h₂, h₁⟩
    obtain ⟨q₀, -, -⟩ := lift_T₀ (r₂.append r₁) hnot_app
    rw [Sym2.eq_iff] at hcd
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot_reach ⟨q₀⟩
    · exact hnot_reach q₀.reachable.symm
  · obtain ⟨p₀, hsup, hed⟩ := lift_T₀ p hmem
    have hp₀_ne : p₀ ≠ .nil := fun heq ↦ by
      cases p with
      | nil => exact hp.ne_nil rfl
      | cons _ _ => simp [heq] at hed
    have hp₀_cyc : p₀.IsCycle := ⟨⟨⟨hed ▸ hp.isTrail.edges_nodup⟩, hp₀_ne⟩, hsup ▸ hp.support_nodup⟩
    exact hT.isAcyclic _ (hp₀_cyc.map (f := Hom.ofLE (hdel.trans (deleteEdges_le _)))
      Function.injective_id)

/-- If `bag u ∩ bag v ⊆ bag y` with `y ∉ hJT.isTree.sector u v` and `y ≠ u`, edge relocation
preserves the junction-tree property. -/
theorem relocateEdge_isJunctionTree [Finite I] (hJT : G.IsJunctionTree T bag)
    {u v y : I} (huv : T.Adj u v) (hy : y ∉ hJT.isTree.sector u v) (hyu : y ≠ u)
    (hsub : bag u ∩ bag v ⊆ bag y) :
    G.IsJunctionTree (relocateEdge T u v y) bag := by
  let hT := hJT.isTree
  let T' := relocateEdge T u v y
  have hyv : y ≠ v := relocateEdge_ne_v hT hy
  refine ⟨⟨relocateEdge_isTree hT huv hy hyu, hJT.isTreeDecomposition.iUnion_eq_univ,
    fun _ _ h ↦ hJT.isTreeDecomposition.exists_bag_of_adj h, fun w ↦ ?_⟩, hJT.bag_injective,
    hJT.bag_maximal_isClique, fun _ h ↦ hJT.exists_bag_eq_of_maximal_isClique h⟩
  intro x z
  obtain ⟨p⟩ := hJT.isTreeDecomposition.preconnected_fiber w x z
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b _ hab _ ih =>
    have hab' : (T'.induce {i : I | w ∈ bag i}).Reachable a b := by
      by_cases heq : s(a.1, b.1) = s(u, v)
      · have huv_w : w ∈ bag u ∩ bag v := by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨ha ▸ a.2, hb ▸ b.2⟩
          · exact ⟨hb ▸ b.2, ha ▸ a.2⟩
        have hy_w : w ∈ bag y := hsub huv_w
        have hv_not : v ∉ (hT.uniquePath u y).support := by
          simpa only [hT.mem_sector_iff, hT.isAncestor_def] using hy
        obtain ⟨r', hsup', -⟩ := exists_walk_relocateEdge_of_walk (y := y) (hT.uniquePath u y)
          (ne_edge_of_notMem_support hv_not)
        have hu_reach_y : (T'.induce {i : I | w ∈ bag i}).Reachable ⟨u, huv_w.1⟩ ⟨y, hy_w⟩ :=
          ⟨r'.induce {i : I | w ∈ bag i} fun t ht ↦ hJT.isTreeDecomposition.inter_subset_of_mem_path
            (hT.uniquePath_isPath u y) (hsup' ▸ ht) ⟨huv_w.1, hy_w⟩⟩
        have hy_adj_v : (T'.induce {i : I | w ∈ bag i}).Adj ⟨y, hy_w⟩ ⟨v, huv_w.2⟩ :=
          relocateEdge_adj_new hyv
        have huv_reach := hu_reach_y.trans hy_adj_v.reachable
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha_eq : a = ⟨u, huv_w.1⟩ := Subtype.ext ha
          have hb_eq : b = ⟨v, huv_w.2⟩ := Subtype.ext hb
          rw [ha_eq, hb_eq]; exact huv_reach
        · have ha_eq : a = ⟨v, huv_w.2⟩ := Subtype.ext ha
          have hb_eq : b = ⟨u, huv_w.1⟩ := Subtype.ext hb
          rw [ha_eq, hb_eq]; exact huv_reach.symm
      · exact Adj.reachable (relocateEdge_adj_of_ne hab heq)
    exact hab'.trans ih

private lemma relocateEdge_neighborSet_u (_hT : T.IsTree) {u v y : I}
    (huv : T.Adj u v) (hyu : y ≠ u) :
    (relocateEdge T u v y).neighborSet u = T.neighborSet u \ {v} := by
  ext z
  simp only [mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff, relocateEdge_adj_iff]
  constructor
  · rintro (⟨huz, hne⟩ | ⟨heq, -⟩)
    · exact ⟨huz, fun hzv ↦ hne (hzv ▸ rfl)⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> [exact (hyu h1.symm).elim; exact (huv.ne h1).elim]
  · rintro ⟨huz, hzv⟩; refine .inl ⟨huz, fun heq ↦ ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨-, h⟩ | ⟨h, -⟩ <;> [exact hzv h; exact huv.ne h]

private lemma relocateEdge_neighborSet_y (hT : T.IsTree) {u v y : I}
    (hy : y ∉ hT.sector u v) (hyu : y ≠ u) :
    (relocateEdge T u v y).neighborSet y = insert v (T.neighborSet y) := by
  have hyv : y ≠ v := relocateEdge_ne_v hT hy
  ext z; simp only [mem_neighborSet, Set.mem_insert_iff, relocateEdge_adj_iff]
  constructor
  · rintro (⟨hyz, -⟩ | ⟨heq, -⟩)
    · exact .inr hyz
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨-, h2⟩ | ⟨h1, -⟩ <;> [exact .inl h2; exact (hyv h1).elim]
  · rintro (rfl | hyz)
    · exact .inr ⟨rfl, hyv⟩
    · refine .inl ⟨hyz, fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> [exact hyu h1; exact hyv h1]

private lemma relocateEdge_neighborSet_v (hT : T.IsTree) {u v y : I}
    (huv : T.Adj u v) (hy : y ∉ hT.sector u v) :
    (relocateEdge T u v y).neighborSet v = insert y (T.neighborSet v \ {u}) := by
  have hyv : y ≠ v := relocateEdge_ne_v hT hy
  ext z
  simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    relocateEdge_adj_iff]
  constructor
  · rintro (⟨hvz, hne⟩ | ⟨heq, -⟩)
    · exact .inr ⟨hvz, fun hzu ↦ hne (by rw [hzu, Sym2.eq_swap])⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, -⟩ | ⟨-, h2⟩ <;> [exact (hyv h1.symm).elim; exact .inl h2]
  · rintro (rfl | ⟨hvz, hzu⟩)
    · exact .inr ⟨Sym2.eq_swap, hyv.symm⟩
    · refine .inl ⟨hvz, fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, -⟩ | ⟨-, h2⟩ <;> [exact huv.ne h1.symm; exact hzu h2]

private lemma relocateEdge_neighborSet_of_ne {u v y z : I}
    (hzu : z ≠ u) (hzv : z ≠ v) (hzy : z ≠ y) :
    (relocateEdge T u v y).neighborSet z = T.neighborSet z := by
  ext w; simp only [mem_neighborSet, relocateEdge_adj_iff]
  constructor
  · rintro (⟨hzw, -⟩ | ⟨heq, -⟩)
    · exact hzw
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> [exact (hzy h1).elim; exact (hzv h1).elim]
  · intro hzw; refine .inl ⟨hzw, fun heq ↦ ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> [exact hzu h1; exact hzv h1]

/-- Degree of `u` decreases by `1` when relocating `s(u, v)` to `s(y, v)`. -/
theorem relocateEdge_ncard_u [Finite I] (hT : T.IsTree) {u v y : I}
    (huv : T.Adj u v) (hyu : y ≠ u) :
    ((relocateEdge T u v y).neighborSet u).ncard + 1 = (T.neighborSet u).ncard := by
  rw [relocateEdge_neighborSet_u hT huv hyu, Set.ncard_sdiff_singleton_of_mem huv]
  have hpos : 0 < (T.neighborSet u).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, huv⟩
  omega

/-- Degree of `y` increases by `1` when relocating `s(u, v)` to `s(y, v)`. -/
theorem relocateEdge_ncard_y [Finite I] (hT : T.IsTree) {u v y : I}
    (huv : T.Adj u v) (hy : y ∉ hT.sector u v) (hyu : y ≠ u) :
    ((relocateEdge T u v y).neighborSet y).ncard = (T.neighborSet y).ncard + 1 := by
  rw [relocateEdge_neighborSet_y hT hy hyu,
    Set.ncard_insert_of_notMem (relocateEdge_not_adj_new hT huv hy hyu) (Set.toFinite _)]

/-- Degree of every vertex `z ∉ {u, y}` is unchanged under `relocateEdge T u v y`. -/
theorem relocateEdge_ncard_of_ne [Finite I] (hT : T.IsTree) {u v y z : I}
    (huv : T.Adj u v) (hy : y ∉ hT.sector u v) (hyu : y ≠ u) (hzu : z ≠ u) (hzy : z ≠ y) :
    ((relocateEdge T u v y).neighborSet z).ncard = (T.neighborSet z).ncard := by
  by_cases hzv : z = v
  · subst hzv
    have hy_not : y ∉ T.neighborSet z \ {u} := fun h ↦
      relocateEdge_not_adj_new hT huv hy hyu h.1.symm
    have hpos : 0 < (T.neighborSet z).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, huv.symm⟩
    rw [relocateEdge_neighborSet_v hT huv hy, Set.ncard_insert_of_notMem hy_not (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem huv.symm]
    omega
  · rw [relocateEdge_neighborSet_of_ne hzu hzv hzy]

/-- Sector invariance under edge relocation when `v` and `y` both lie outside `hT.sector p q`. -/
theorem relocateEdge_sector_eq (hT : T.IsTree) {u v y p q : I}
    (hT' : (relocateEdge T u v y).IsTree) (hpq : T.Adj p q) (hpq' : (relocateEdge T u v y).Adj p q)
    (hv_pq : v ∉ hT.sector p q) (hy_pq : y ∉ hT.sector p q) :
    hT'.sector p q = hT.sector p q := by
  let T' := relocateEdge T u v y
  ext z
  constructor
  · intro hz
    by_contra hz_not
    let r' := hT'.uniquePath q z
    have hp_not : p ∉ r'.support := (mem_sector_iff_notMem_uniquePath hT' hpq').mp hz
    obtain ⟨a, b, hab', ha, hb, hb_sup, -⟩ :=
      exists_edge_mem_notMem_of_walk r' (hT.self_mem_sector p q) hz_not
    rw [relocateEdge_adj_iff] at hab'
    rcases hab' with ⟨hab, -⟩ | ⟨heq, -⟩
    · exact hp_not ((eq_of_adj_sector_notMem hT hpq hab ha hb).2 ▸ hb_sup)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hy_pq ha; exact hv_pq ha]
  · intro hz
    let r := hT.uniquePath q z
    have hp_not : p ∉ r.support := (mem_sector_iff_notMem_uniquePath hT hpq).mp hz
    have hmem_e : ∀ e ∈ r.edges, e ≠ s(u, v) := fun e he heq ↦ hv_pq
      (mem_sector_of_mem_uniquePath hT hpq hz (Walk.snd_mem_support_of_mem_edges _ (heq ▸ he)))
    obtain ⟨r', hsup', hr'_path⟩ := exists_walk_relocateEdge_of_walk (y := y) r hmem_e
    have hcons : (Walk.cons hpq' r').IsPath :=
      (Walk.cons_isPath_iff hpq' r').mpr ⟨hr'_path (hT.uniquePath_isPath q z), hsup' ▸ hp_not⟩
    have heq : hT'.uniquePath p z = Walk.cons hpq' r' := (hT'.uniquePath_eq_of_isPath hcons).symm
    rw [hT'.mem_sector_iff, hT'.isAncestor_def, heq, Walk.support_cons]
    exact List.mem_cons_of_mem _ (Walk.start_mem_support _)

/-- Number of leaves (degree-`1` vertices) of `T`. -/
@[expose]
noncomputable def numLeaves (T : SimpleGraph I) : ℕ :=
  {x : I | (T.neighborSet x).ncard = 1}.ncard

/-- Definitional equality for `numLeaves`. -/
theorem numLeaves_def (T : SimpleGraph I) :
    T.numLeaves = {x : I | (T.neighborSet x).ncard = 1}.ncard := rfl

end EdgeRelocation

section UniqueBagVertex

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}

/-- `z : V` is a *unique-bag vertex* of `x : I` if `z` belongs to `bag x` and to no other bag. -/
@[expose]
def IsUniqueBagVertex (bag : I → Set V) (x : I) (z : V) : Prop :=
  z ∈ bag x ∧ ∀ t : I, t ≠ x → z ∉ bag t

/-- Definitional equality for `IsUniqueBagVertex`. -/
theorem isUniqueBagVertex_def (bag : I → Set V) (x : I) (z : V) :
    IsUniqueBagVertex bag x z = (z ∈ bag x ∧ ∀ t : I, t ≠ x → z ∉ bag t) := rfl

/-- Characterization of unique-bag vertices. -/
@[simp, grind =]
theorem isUniqueBagVertex_iff {x : I} {z : V} :
    IsUniqueBagVertex bag x z ↔ z ∈ bag x ∧ ∀ t : I, t ≠ x → z ∉ bag t := Iff.rfl

/-- Every leaf bag of a finite junction tree contains a unique-bag vertex. -/
theorem exists_isUniqueBagVertex_of_ncard_eq_one [Finite I]
    (hJT : G.IsJunctionTree T bag) {ℓ : I} (hdeg : (T.neighborSet ℓ).ncard = 1) :
    ∃ z : V, IsUniqueBagVertex bag ℓ z := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  rw [ncard_neighborSet] at hdeg
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hdeg
  have hℓp : T.Adj ℓ p := (T.mem_neighborFinset ℓ p).mp (hp ▸ Finset.mem_singleton_self p)
  have hbag_ne : bag ℓ ≠ bag p := fun heq ↦ hℓp.ne (hJT.bag_injective heq)
  have hnot_sub : ¬ (bag ℓ ⊆ bag p) := fun hsub ↦
    hbag_ne (hsub.antisymm ((hJT.bag_maximal_isClique ℓ).le_of_ge (hJT.bag_isClique p) hsub))
  obtain ⟨z, hzℓ, hzp⟩ := Set.not_subset.mp hnot_sub
  refine ⟨z, hzℓ, fun t ht hzt ↦ ?_⟩
  let q := hJT.isTree.uniquePath ℓ t
  have hsnd_mem : q.snd ∈ T.neighborFinset ℓ :=
    (T.mem_neighborFinset ℓ q.snd).mpr (q.adj_snd (Walk.not_nil_of_ne ht.symm))
  rw [hp, Finset.mem_singleton] at hsnd_mem
  have hp_mem : p ∈ q.support := hsnd_mem ▸ q.getVert_mem_support 1
  exact hzp (hJT.isTreeDecomposition.inter_subset_of_mem_path
    (hJT.isTree.uniquePath_isPath ℓ t) hp_mem ⟨hzℓ, hzt⟩)

/-- A degree-`2` node `u` of a finite junction tree whose separator with one neighbor `v` is
contained in its separator with the other neighbor `p` contains a unique-bag vertex. -/
theorem exists_isUniqueBagVertex_of_ncard_eq_two [Finite I]
    (hJT : G.IsJunctionTree T bag) {u v p : I}
    (hdeg : (T.neighborSet u).ncard = 2) (huv : T.Adj u v) (hup : T.Adj u p) (hvp : v ≠ p)
    (hsub : bag u ∩ bag v ⊆ bag u ∩ bag p) :
    ∃ z : V, IsUniqueBagVertex bag u z := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  rw [ncard_neighborSet] at hdeg
  have hnf : T.neighborFinset u = {v, p} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (T.mem_neighborFinset u _).mpr huv
      · exact (T.mem_neighborFinset u _).mpr hup
    · rw [Finset.card_pair hvp]; exact hdeg.le
  have hbag_ne : bag u ≠ bag p := fun heq ↦ hup.ne (hJT.bag_injective heq)
  have hnot_sub : ¬ (bag u ⊆ bag p) := fun hsub' ↦
    hbag_ne (hsub'.antisymm ((hJT.bag_maximal_isClique u).le_of_ge (hJT.bag_isClique p) hsub'))
  obtain ⟨z, hzu, hzp⟩ := Set.not_subset.mp hnot_sub
  have hzv : z ∉ bag v := fun hzv ↦ hzp (hsub ⟨hzu, hzv⟩).2
  refine ⟨z, hzu, fun t ht hzt ↦ ?_⟩
  let q := hJT.isTree.uniquePath u t
  have hsnd_mem : q.snd ∈ T.neighborFinset u :=
    (T.mem_neighborFinset u q.snd).mpr (q.adj_snd (Walk.not_nil_of_ne ht.symm))
  rw [hnf, Finset.mem_insert, Finset.mem_singleton] at hsnd_mem
  have hz_snd : z ∈ bag q.snd := hJT.isTreeDecomposition.inter_subset_of_mem_path
    (hJT.isTree.uniquePath_isPath u t) (q.getVert_mem_support 1) ⟨hzu, hzt⟩
  rcases hsnd_mem with h1 | h2
  · exact hzv (h1 ▸ hz_snd)
  · exact hzp (h2 ▸ hz_snd)

/-- The closed neighborhood of a unique-bag vertex of `x` is contained in `bag x`. -/
theorem closedNeighborSet_subset_bag_of_isUniqueBagVertex
    (hJT : G.IsJunctionTree T bag) {x : I} {z : V} (hz : IsUniqueBagVertex bag x z) :
    G.closedNeighborSet z ⊆ bag x := by
  intro y hy
  rw [mem_closedNeighborSet] at hy
  rcases hy with rfl | hadj
  · exact hz.1
  · obtain ⟨t, hzt, hyt⟩ := hJT.isTreeDecomposition.exists_bag_of_adj hadj
    by_cases htx : t = x
    · exact htx ▸ hyt
    · exact (hz.2 t htx hzt).elim

end UniqueBagVertex

end SimpleGraph
