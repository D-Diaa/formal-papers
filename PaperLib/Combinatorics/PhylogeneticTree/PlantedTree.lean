module

public import PaperLib.Combinatorics.PhylogeneticTree.CladeHierarchy
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# General Rooted-Tree LCA, Extended Vertex-Edge Poset, and Planted Phylogenetic Trees

This module provides three foundational building blocks on `SimpleGraph.IsTree` and
`PhylogeneticTreeGraph`:

1. **General rooted-tree LCA (`SimpleGraph.IsTree.lca`, `SimpleGraph.IsTree.lcaFinset`)**:
   binary and finite-set least common ancestors on arbitrary (not necessarily finite or
   degree-restricted) rooted trees, unifying with `PhylogeneticTreeGraph.lca`.
2. **Extended vertex-edge partial order (`SimpleGraph.IsTree.ExtLe`, `ExtLt`, `ExtIncomparable`)**:
   orientation `(edgeUpper, edgeLower)` of tree edges and the partial order on `V ⊕ G.edgeSet`
   placing the root `o` at the top and subdividing each edge `uv` strictly between `v` and `u`.
3. **Planted phylogenetic trees (`PhylogeneticTree.PlantedPhyloTree`)**: rooted phylogenetic
   trees with a degree-1 planted root `0_T` above the stem root `ρ_T`, bridging bidirectionally
   with `PhylogeneticTreeGraph` via `ofPhylogeneticTreeGraph` and `toPhylogeneticTreeGraph`.
-/

public section

namespace SimpleGraph

namespace IsTree

variable {V : Type*} {G : SimpleGraph V}

/-! ### 1. General Rooted-Tree LCA -/

private lemma isAncestor_of_dist_le (hG : G.IsTree) {o u₁ u₂ v : V}
    (h₁ : hG.IsAncestor o u₁ v) (h₂ : hG.IsAncestor o u₂ v)
    (hle : G.dist o u₁ ≤ G.dist o u₂) : hG.IsAncestor o u₁ u₂ := by
  have hlen₁ := hG.uniquePath_length_eq_dist o u₁
  have hlen₂ := hG.uniquePath_length_eq_dist o u₂
  have hget₁ : (hG.uniquePath o v).getVert (G.dist o u₁) = u₁ := by
    rw [← hG.uniquePath_append_of_mem_support h₁, Walk.getVert_append]; simp [hlen₁]
  have hget₂ : (hG.uniquePath o v).getVert (G.dist o u₁) =
      (hG.uniquePath o u₂).getVert (G.dist o u₁) := by
    rw [← hG.uniquePath_append_of_mem_support h₂, Walk.getVert_append]
    simp only [hlen₂]; split_ifs with hlt
    · rfl
    · simp [show G.dist o u₁ = G.dist o u₂ by omega, ← hlen₂]
  rw [hG.isAncestor_def, ← hget₁, hget₂]
  exact (hG.uniquePath o u₂).getVert_mem_support _

/-- Any two ancestors of a common vertex `v` in a rooted tree are linearly ordered. -/
theorem isAncestor_linear (hG : G.IsTree) {o u₁ u₂ v : V}
    (h₁ : hG.IsAncestor o u₁ v) (h₂ : hG.IsAncestor o u₂ v) :
    hG.IsAncestor o u₁ u₂ ∨ hG.IsAncestor o u₂ u₁ :=
  (le_total (G.dist o u₁) (G.dist o u₂)).imp
    (isAncestor_of_dist_le hG h₁ h₂) (isAncestor_of_dist_le hG h₂ h₁)

private lemma existsUnique_lca_finset (hG : G.IsTree) (o : V) (s : Finset V) (hs : s.Nonempty) :
    ∃! c : V, ∀ u : V, hG.IsAncestor o u c ↔ ∀ v ∈ s, hG.IsAncestor o u v := by
  classical
  obtain ⟨v₀, hv₀⟩ := hs
  let common : Finset V := (hG.uniquePath o v₀).support.toFinset.filter fun u ↦
    ∀ v ∈ s, hG.IsAncestor o u v
  have ho_mem : o ∈ common := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
    ((hG.uniquePath o v₀).start_mem_support), fun v _ ↦ hG.isAncestor_root o v⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image common (G.dist o) ⟨o, ho_mem⟩
  have hc_all : ∀ v ∈ s, hG.IsAncestor o c v := (Finset.mem_filter.mp hc).2
  refine ⟨c, fun u ↦ ⟨fun huc v hv ↦ hG.isAncestor_trans huc (hc_all v hv), fun hu ↦ ?_⟩,
    fun c' hc' ↦ ?_⟩
  · have hu_mem : u ∈ common := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((hG.isAncestor_def o u v₀).mp (hu v₀ hv₀)), hu⟩
    exact isAncestor_of_dist_le hG (hu v₀ hv₀) (hc_all v₀ hv₀) (hmax u hu_mem)
  · have hc'all : ∀ v ∈ s, hG.IsAncestor o c' v := (hc' c').mp (hG.isAncestor_refl o c')
    have hc'_mem : c' ∈ common := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((hG.isAncestor_def o c' v₀).mp (hc'all v₀ hv₀)), hc'all⟩
    exact hG.isAncestor_antisymm
      (isAncestor_of_dist_le hG (hc'all v₀ hv₀) (hc_all v₀ hv₀) (hmax c' hc'_mem))
      ((hc' c).mpr hc_all)

/-- Least common ancestor of a nonempty finite vertex set `s` in a rooted tree `(G, o)`. -/
noncomputable def lcaFinset (hG : G.IsTree) (o : V) (s : Finset V) (hs : s.Nonempty) : V :=
  Classical.choose (existsUnique_lca_finset hG o s hs)

/-- Universal property characterizing `hG.lcaFinset o s hs`. -/
theorem isAncestor_lcaFinset_iff (hG : G.IsTree) {o : V} {s : Finset V} {hs : s.Nonempty}
    {u : V} : hG.IsAncestor o u (hG.lcaFinset o s hs) ↔ ∀ v ∈ s, hG.IsAncestor o u v :=
  (Classical.choose_spec (existsUnique_lca_finset hG o s hs)).1 u

theorem lcaFinset_isAncestor (hG : G.IsTree) {o : V} {s : Finset V} {hs : s.Nonempty}
    {v : V} (hv : v ∈ s) : hG.IsAncestor o (hG.lcaFinset o s hs) v :=
  (hG.isAncestor_lcaFinset_iff.mp (hG.isAncestor_refl o _)) v hv

/-- Least common ancestor of two vertices `u` and `v` in a rooted tree `(G, o)`. -/
noncomputable def lca (hG : G.IsTree) (o u v : V) : V := by
  classical exact hG.lcaFinset o {u, v} (Finset.insert_nonempty u {v})

/-- Universal ancestor property characterizing `hG.lca o u v`. -/
theorem isAncestor_lca_iff (hG : G.IsTree) {o u v w : V} :
    hG.IsAncestor o w (hG.lca o u v) ↔ hG.IsAncestor o w u ∧ hG.IsAncestor o w v := by
  classical
  rw [lca, hG.isAncestor_lcaFinset_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]

theorem lca_eq_of_forall_isAncestor (hG : G.IsTree) {o u v c : V}
    (hc : ∀ w : V, hG.IsAncestor o w c ↔ hG.IsAncestor o w u ∧ hG.IsAncestor o w v) :
    hG.lca o u v = c :=
  hG.isAncestor_antisymm
    ((hc _).mpr ((hG.isAncestor_lca_iff).mp (hG.isAncestor_refl o _)))
    ((hG.isAncestor_lca_iff).mpr ((hc _).mp (hG.isAncestor_refl o _)))

theorem lca_comm (hG : G.IsTree) (o u v : V) : hG.lca o u v = hG.lca o v u :=
  hG.lca_eq_of_forall_isAncestor fun _ ↦ by rw [hG.isAncestor_lca_iff, and_comm]

@[simp]
theorem lca_self (hG : G.IsTree) (o u : V) : hG.lca o u u = u :=
  hG.lca_eq_of_forall_isAncestor fun _ ↦ by simp

theorem lca_isAncestor_left (hG : G.IsTree) (o u v : V) :
    hG.IsAncestor o (hG.lca o u v) u :=
  (hG.isAncestor_lca_iff.mp (hG.isAncestor_refl o _)).1

theorem lca_isAncestor_right (hG : G.IsTree) (o u v : V) :
    hG.IsAncestor o (hG.lca o u v) v :=
  (hG.isAncestor_lca_iff.mp (hG.isAncestor_refl o _)).2

theorem lca_eq_left_iff (hG : G.IsTree) {o u v : V} :
    hG.lca o u v = u ↔ hG.IsAncestor o u v := by
  refine ⟨fun h ↦ h ▸ hG.lca_isAncestor_right o u v, fun h ↦ ?_⟩
  exact hG.isAncestor_antisymm (hG.lca_isAncestor_left o u v)
    (hG.isAncestor_lca_iff.mpr ⟨hG.isAncestor_refl o u, h⟩)

theorem lca_eq_right_iff (hG : G.IsTree) {o u v : V} :
    hG.lca o u v = v ↔ hG.IsAncestor o v u := by
  rw [hG.lca_comm, hG.lca_eq_left_iff]

theorem lca_assoc (hG : G.IsTree) (o u v w : V) :
    hG.lca o (hG.lca o u v) w = hG.lca o u (hG.lca o v w) :=
  hG.isAncestor_antisymm
    (hG.isAncestor_lca_iff.mpr
      ⟨hG.isAncestor_trans (hG.lca_isAncestor_left o _ w) (hG.lca_isAncestor_left o u v),
       hG.isAncestor_lca_iff.mpr
        ⟨hG.isAncestor_trans (hG.lca_isAncestor_left o _ w) (hG.lca_isAncestor_right o u v),
         hG.lca_isAncestor_right o _ w⟩⟩)
    (hG.isAncestor_lca_iff.mpr
      ⟨hG.isAncestor_lca_iff.mpr
        ⟨hG.lca_isAncestor_left o u _,
         hG.isAncestor_trans (hG.lca_isAncestor_right o u _) (hG.lca_isAncestor_left o v w)⟩,
       hG.isAncestor_trans (hG.lca_isAncestor_right o u _) (hG.lca_isAncestor_right o v w)⟩)

/-! ### 2. Oriented Edges and Extended Vertex-Edge Partial Order -/

private lemma existsUnique_edgeLower (hG : G.IsTree) (o : V) (e : G.edgeSet) :
    ∃! v : V, v ≠ o ∧ s(hG.treeParent o v, v) = e.1 := by
  rcases e with ⟨⟨u, v⟩, huv⟩
  change G.Adj u v at huv
  rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp huv with hc | hc
  · refine ⟨v, ⟨hc.ne_root, by rw [hG.isAncestor_treeParent_of_isChild hc]⟩, ?_⟩
    rintro v' ⟨hv', heq⟩
    change s(hG.treeParent o v', v') = s(u, v) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨hpv, rfl⟩
    · rfl
    · exfalso
      have h1 := (hG.isChild_treeParent hv').vertexLength_eq
      have h2 := hc.vertexLength_eq
      rw [hpv] at h1
      simp only [SimpleGraph.vertexLength_def] at h1 h2
      omega
  · refine ⟨u, ⟨hc.ne_root, by rw [hG.isAncestor_treeParent_of_isChild hc, Sym2.eq_swap]⟩, ?_⟩
    rintro v' ⟨hv', heq⟩
    change s(hG.treeParent o v', v') = s(u, v) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hpv, rfl⟩ | ⟨_, rfl⟩
    · exfalso
      have h1 := (hG.isChild_treeParent hv').vertexLength_eq
      have h2 := hc.vertexLength_eq
      rw [hpv] at h1
      simp only [SimpleGraph.vertexLength_def] at h1 h2
      omega
    · rfl

/-- The lower (child) endpoint `v` of a tree edge `e = uv` with `v ≺_T u`. -/
noncomputable def edgeLower (hG : G.IsTree) (o : V) (e : G.edgeSet) : V :=
  Classical.choose (existsUnique_edgeLower hG o e)

/-- The upper (parent) endpoint `u = par(v)` of a tree edge `e = uv` with `v ≺_T u`. -/
noncomputable def edgeUpper (hG : G.IsTree) (o : V) (e : G.edgeSet) : V :=
  hG.treeParent o (hG.edgeLower o e)

theorem edgeUpper_def (hG : G.IsTree) (o : V) (e : G.edgeSet) :
    hG.edgeUpper o e = hG.treeParent o (hG.edgeLower o e) := by simp [edgeUpper]

theorem edgeLower_ne_root (hG : G.IsTree) (o : V) (e : G.edgeSet) : hG.edgeLower o e ≠ o :=
  (Classical.choose_spec (existsUnique_edgeLower hG o e)).1.1

theorem coe_edge_eq (hG : G.IsTree) (o : V) (e : G.edgeSet) :
    (e : Sym2 V) = s(hG.edgeUpper o e, hG.edgeLower o e) := by
  rw [edgeUpper_def]
  exact (Classical.choose_spec (existsUnique_edgeLower hG o e)).1.2.symm

theorem isChild_edgeUpper_edgeLower (hG : G.IsTree) (o : V) (e : G.edgeSet) :
    hG.IsChild o (hG.edgeUpper o e) (hG.edgeLower o e) := by
  rw [edgeUpper_def]; exact hG.isChild_treeParent (hG.edgeLower_ne_root o e)

theorem edgeLower_injective (hG : G.IsTree) (o : V) :
    Function.Injective (hG.edgeLower o) := fun e₁ e₂ h ↦ Subtype.ext <| by
  rw [hG.coe_edge_eq o e₁, hG.coe_edge_eq o e₂, hG.edgeUpper_def, hG.edgeUpper_def, h]

/-- Constructs an edge `e : G.edgeSet` from a parent-child pair `h : hG.IsChild o u v`. -/
def edgeOfChild (hG : G.IsTree) {o u v : V} (h : hG.IsChild o u v) : G.edgeSet :=
  ⟨s(u, v), h.adj⟩

@[simp]
theorem edgeLower_edgeOfChild (hG : G.IsTree) {o u v : V} (h : hG.IsChild o u v) :
    hG.edgeLower o (hG.edgeOfChild h) = v :=
  ((Classical.choose_spec (existsUnique_edgeLower hG o (hG.edgeOfChild h))).2 v
    ⟨h.ne_root, by rw [hG.isAncestor_treeParent_of_isChild h]; rfl⟩).symm

@[simp]
theorem edgeUpper_edgeOfChild (hG : G.IsTree) {o u v : V} (h : hG.IsChild o u v) :
    hG.edgeUpper o (hG.edgeOfChild h) = u := by
  rw [edgeUpper_def, hG.edgeLower_edgeOfChild h, hG.isAncestor_treeParent_of_isChild h]

@[simp]
theorem edgeOfChild_coe (hG : G.IsTree) {o u v : V} (h : hG.IsChild o u v) :
    (hG.edgeOfChild h : Sym2 V) = s(u, v) := by
  simp [edgeOfChild]

theorem edgeOfChild_def (hG : G.IsTree) {o u v : V} (h : hG.IsChild o u v) :
    hG.edgeOfChild h = ⟨s(u, v), h.adj⟩ := by
  simp [edgeOfChild]

theorem edgeLower_eq_of_isChild (hG : G.IsTree) {o u v : V} {e : G.edgeSet}
    (he : (e : Sym2 V) = s(u, v)) (h : hG.IsChild o u v) :
    hG.edgeLower o e = v := by
  have : e = hG.edgeOfChild h := Subtype.ext he
  simp [this]

theorem edgeUpper_eq_of_isChild (hG : G.IsTree) {o u v : V} {e : G.edgeSet}
    (he : (e : Sym2 V) = s(u, v)) (h : hG.IsChild o u v) :
    hG.edgeUpper o e = u := by
  have : e = hG.edgeOfChild h := Subtype.ext he
  simp [this]

/-- Lower vertex endpoint on `V ⊕ G.edgeSet` (identity on vertices, `edgeLower` on edges). -/
noncomputable def extLowerVert (hG : G.IsTree) (o : V) : V ⊕ G.edgeSet → V
  | .inl v => v
  | .inr e => hG.edgeLower o e

/-- Upper vertex endpoint on `V ⊕ G.edgeSet` (identity on vertices, `edgeUpper` on edges). -/
noncomputable def extUpperVert (hG : G.IsTree) (o : V) : V ⊕ G.edgeSet → V
  | .inl v => v
  | .inr e => hG.edgeUpper o e

@[simp] theorem extLowerVert_inl (hG : G.IsTree) (o v : V) :
    hG.extLowerVert o (.inl v) = v := by simp [extLowerVert]

@[simp] theorem extLowerVert_inr (hG : G.IsTree) (o : V) (e : G.edgeSet) :
    hG.extLowerVert o (.inr e) = hG.edgeLower o e := by simp [extLowerVert]

@[simp] theorem extUpperVert_inl (hG : G.IsTree) (o v : V) :
    hG.extUpperVert o (.inl v) = v := by simp [extUpperVert]

@[simp] theorem extUpperVert_inr (hG : G.IsTree) (o : V) (e : G.edgeSet) :
    hG.extUpperVert o (.inr e) = hG.edgeUpper o e := by simp [extUpperVert]

/-- Extended partial order `x ⪯_T y` on `V ⊕ G.edgeSet`: root `o` at the top, leaves minimal,
and each edge `uv` (`v ≺_T u`) ordered strictly between `v` and `u`. -/
def ExtLe (hG : G.IsTree) (o : V) : V ⊕ G.edgeSet → V ⊕ G.edgeSet → Prop
  | .inl x, .inl y => hG.IsAncestor o y x
  | .inl x, .inr e => hG.IsAncestor o (hG.edgeLower o e) x
  | .inr e, .inl x => hG.IsAncestor o x (hG.edgeUpper o e)
  | .inr e, .inr f => hG.IsAncestor o (hG.edgeLower o f) (hG.edgeLower o e)

theorem extLe_def (hG : G.IsTree) (o : V) (a b : V ⊕ G.edgeSet) :
    hG.ExtLe o a b = match a, b with
      | .inl x, .inl y => hG.IsAncestor o y x
      | .inl x, .inr e => hG.IsAncestor o (hG.edgeLower o e) x
      | .inr e, .inl x => hG.IsAncestor o x (hG.edgeUpper o e)
      | .inr e, .inr f => hG.IsAncestor o (hG.edgeLower o f) (hG.edgeLower o e) := by
  cases a <;> cases b <;> simp [ExtLe]

@[simp] theorem extLe_inl_inl (hG : G.IsTree) (o x y : V) :
    hG.ExtLe o (.inl x) (.inl y) ↔ hG.IsAncestor o y x := by simp [ExtLe]

@[simp] theorem extLe_inl_inr (hG : G.IsTree) (o x : V) (e : G.edgeSet) :
    hG.ExtLe o (.inl x) (.inr e) ↔ hG.IsAncestor o (hG.edgeLower o e) x := by simp [ExtLe]

@[simp] theorem extLe_inr_inl (hG : G.IsTree) (o : V) (e : G.edgeSet) (x : V) :
    hG.ExtLe o (.inr e) (.inl x) ↔ hG.IsAncestor o x (hG.edgeUpper o e) := by simp [ExtLe]

@[simp] theorem extLe_inr_inr (hG : G.IsTree) (o : V) (e f : G.edgeSet) :
    hG.ExtLe o (.inr e) (.inr f) ↔ hG.IsAncestor o (hG.edgeLower o f) (hG.edgeLower o e) := by
  simp [ExtLe]

/-- Strict extended order `a ≺_T b` on `V ⊕ G.edgeSet`. -/
def ExtLt (hG : G.IsTree) (o : V) (a b : V ⊕ G.edgeSet) : Prop :=
  hG.ExtLe o a b ∧ a ≠ b

theorem extLt_def (hG : G.IsTree) (o : V) (a b : V ⊕ G.edgeSet) :
    hG.ExtLt o a b = (hG.ExtLe o a b ∧ a ≠ b) := by simp [ExtLt]

@[simp] theorem extLt_iff (hG : G.IsTree) {o : V} {a b : V ⊕ G.edgeSet} :
    hG.ExtLt o a b ↔ hG.ExtLe o a b ∧ a ≠ b := by simp [ExtLt]

/-- Incomparability of two elements in the extended vertex-edge poset `V ⊕ G.edgeSet`. -/
def ExtIncomparable (hG : G.IsTree) (o : V) (a b : V ⊕ G.edgeSet) : Prop :=
  ¬ hG.ExtLe o a b ∧ ¬ hG.ExtLe o b a

theorem extIncomparable_def (hG : G.IsTree) (o : V) (a b : V ⊕ G.edgeSet) :
    hG.ExtIncomparable o a b = (¬ hG.ExtLe o a b ∧ ¬ hG.ExtLe o b a) := by
  simp [ExtIncomparable]

@[simp] theorem extIncomparable_iff (hG : G.IsTree) {o : V} {a b : V ⊕ G.edgeSet} :
    hG.ExtIncomparable o a b ↔ ¬ hG.ExtLe o a b ∧ ¬ hG.ExtLe o b a := by
  simp [ExtIncomparable]

theorem extLe_refl (hG : G.IsTree) (o : V) (a : V ⊕ G.edgeSet) : hG.ExtLe o a a := by
  cases a <;> simp

theorem extLe_antisymm (hG : G.IsTree) {o : V} {a b : V ⊕ G.edgeSet}
    (hab : hG.ExtLe o a b) (hba : hG.ExtLe o b a) : a = b := by
  cases a <;> cases b <;> simp only [extLe_inl_inl, extLe_inl_inr, extLe_inr_inl,
    extLe_inr_inr] at hab hba
  · exact congrArg Sum.inl (hG.isAncestor_antisymm hba hab)
  · rename_i x e
    have h1 := hG.vertexLength_le_of_isAncestor hab
    have h2 := hG.vertexLength_le_of_isAncestor hba
    have h3 := (hG.isChild_edgeUpper_edgeLower o e).vertexLength_eq
    omega
  · rename_i e x
    have h1 := hG.vertexLength_le_of_isAncestor hab
    have h2 := hG.vertexLength_le_of_isAncestor hba
    have h3 := (hG.isChild_edgeUpper_edgeLower o e).vertexLength_eq
    omega
  · exact congrArg Sum.inr (hG.edgeLower_injective o (hG.isAncestor_antisymm hba hab))

theorem extLe_trans (hG : G.IsTree) {o : V} {a b c : V ⊕ G.edgeSet}
    (hab : hG.ExtLe o a b) (hbc : hG.ExtLe o b c) : hG.ExtLe o a c := by
  cases a <;> cases b <;> cases c <;> simp only [extLe_inl_inl, extLe_inl_inr, extLe_inr_inl,
    extLe_inr_inr] at hab hbc ⊢
  · exact hG.isAncestor_trans hbc hab
  · exact hG.isAncestor_trans hbc hab
  · rename_i x e z
    exact hG.isAncestor_trans
      (hG.isAncestor_trans hbc (hG.isChild_edgeUpper_edgeLower o e).isAncestor) hab
  · exact hG.isAncestor_trans hbc hab
  · exact hG.isAncestor_trans hbc hab
  · rename_i e y f
    exact hG.isAncestor_trans (hG.isAncestor_trans hbc hab)
      (hG.isChild_edgeUpper_edgeLower o e).isAncestor
  · rename_i e f z
    exact ((hG.isAncestor_iff_eq_or_isAncestor_treeParent
        (hG.edgeLower_ne_root o e)).mp hab).elim
      (fun heq ↦ (hG.edgeLower_injective o heq) ▸ hbc)
      (fun h ↦ by
        rw [← hG.edgeUpper_def] at h
        exact hG.isAncestor_trans hbc
          (hG.isAncestor_trans (hG.isChild_edgeUpper_edgeLower o f).isAncestor h))
  · exact hG.isAncestor_trans hbc hab

private lemma isAncestor_upper_of_isAncestor_lower_ne (hG : G.IsTree) {o : V}
    {e : G.edgeSet} {b : V} (h : hG.IsAncestor o b (hG.edgeLower o e))
    (hne : b ≠ hG.edgeLower o e) : hG.IsAncestor o b (hG.edgeUpper o e) := by
  have h1 := (hG.isAncestor_iff_eq_or_isAncestor_treeParent (hG.edgeLower_ne_root o e)).mp h
  rw [← hG.edgeUpper_def] at h1
  exact h1.resolve_left hne

/-- If `a ≺_T b` strictly in `V ⊕ G.edgeSet`, then `b`'s lower endpoint is an ancestor of
`a`'s upper endpoint (`τ(upper a) ≤ τ(lower b)` in time-consistency arguments). -/
theorem extLt_implies_isAncestor_upper_lower (hG : G.IsTree) {o : V}
    {a b : V ⊕ G.edgeSet} (hlt : hG.ExtLt o a b) :
    hG.IsAncestor o (hG.extLowerVert o b) (hG.extUpperVert o a) := by
  rw [extLt_iff] at hlt
  rcases hlt with ⟨hle, hne⟩
  cases a <;> cases b <;> simp only [extLe_inl_inl, extLe_inl_inr, extLe_inr_inl,
    extLe_inr_inr, extLowerVert_inl, extLowerVert_inr, extUpperVert_inl, extUpperVert_inr]
    at hle ⊢
  · exact hle
  · exact hle
  · exact hle
  · rename_i e f
    exact isAncestor_upper_of_isAncestor_lower_ne hG hle
      (fun h ↦ hne (congrArg Sum.inr (hG.edgeLower_injective o h.symm)))

theorem extLe_root (hG : G.IsTree) (o : V) (a : V ⊕ G.edgeSet) :
    hG.ExtLe o a (.inl o) := by
  cases a <;> simp

theorem extIncomparable_symm (hG : G.IsTree) {o : V} {a b : V ⊕ G.edgeSet} :
    hG.ExtIncomparable o a b ↔ hG.ExtIncomparable o b a := by
  simp [and_comm]

theorem extLt_of_extLe_of_not_extLe (hG : G.IsTree) {o : V} {a b : V ⊕ G.edgeSet}
    (h1 : hG.ExtLe o a b) (h2 : ¬ hG.ExtLe o b a) : hG.ExtLt o a b :=
  ⟨h1, fun heq ↦ h2 (heq ▸ hG.extLe_refl o b)⟩

theorem extLt_edgeLower_edge (hG : G.IsTree) (o : V) (e : G.edgeSet) :
    hG.ExtLt o (.inl (hG.edgeLower o e)) (.inr e) :=
  hG.extLt_of_extLe_of_not_extLe (by simp) fun h ↦ by
    have hlen := hG.vertexLength_le_of_isAncestor h
    have hc := (hG.isChild_edgeUpper_edgeLower o e).vertexLength_eq
    omega

theorem extLt_edge_edgeUpper (hG : G.IsTree) (o : V) (e : G.edgeSet) :
    hG.ExtLt o (.inr e) (.inl (hG.edgeUpper o e)) :=
  hG.extLt_of_extLe_of_not_extLe (by simp) fun h ↦ by
    have hlen := hG.vertexLength_le_of_isAncestor h
    have hc := (hG.isChild_edgeUpper_edgeLower o e).vertexLength_eq
    omega

end IsTree

end SimpleGraph

namespace PhylogeneticTree

universe u v

/-! ### 3. Compatibility with `PhylogeneticTreeGraph` and Planted Phylogenetic Trees -/

theorem PhylogeneticTreeGraph.lca_eq_isTree_lca {ι : Type u} {V : Type v}
    (T : PhylogeneticTreeGraph ι V) (i j : ι) :
    T.lca i j = T.isTree.lca T.root (T.leaf i) (T.leaf j) :=
  T.isTree.isAncestor_antisymm
    ((T.isTree.isAncestor_lca_iff).mpr ⟨T.lca_isAncestor_left i j, T.lca_isAncestor_right i j⟩)
    ((T.isAncestor_lca_iff_isAncestor).mpr
      ⟨T.isTree.lca_isAncestor_left T.root _ _, T.isTree.lca_isAncestor_right T.root _ _⟩)

/-- A finite planted phylogenetic `ι`-tree: a finite tree on `V` with a degree-1 planted root
`plantedRoot` (`0_T`) whose unique child is `stemRoot` (`ρ_T`), an injective leaf map
`leaf : ι ↪ V` disjoint from `plantedRoot` covering all non-planted-root vertices of degree `≤ 1`,
and no vertex `v ≠ plantedRoot` of degree `2`. -/
structure PlantedPhyloTree (ι : Type u) (V : Type v) where
  /-- Underlying simple graph on vertices `V`. -/
  graph : SimpleGraph V
  /-- `graph` is a tree. -/
  isTree : graph.IsTree
  /-- `V` is finite. -/
  finite_verts : Finite V
  /-- Planted root `0_T` of degree `1`. -/
  plantedRoot : V
  /-- Unique child `ρ_T` of `0_T`. -/
  stemRoot : V
  /-- `stemRoot` is a child of `plantedRoot`. -/
  isChild_plantedRoot_stemRoot : isTree.IsChild plantedRoot plantedRoot stemRoot
  /-- `plantedRoot` has degree `1`. -/
  plantedRoot_ncard_eq_one : (graph.neighborSet plantedRoot).ncard = 1
  /-- Injective taxon-to-leaf map. -/
  leaf : ι ↪ V
  /-- No leaf equals the planted root `0_T`. -/
  leaf_ne_plantedRoot : ∀ i : ι, leaf i ≠ plantedRoot
  /-- Every labeled leaf has degree at most `1`. -/
  leaf_ncard_le_one : ∀ i : ι, (graph.neighborSet (leaf i)).ncard ≤ 1
  /-- No vertex other than `plantedRoot` has degree `2`. -/
  no_deg_two_of_ne : ∀ v : V, v ≠ plantedRoot → (graph.neighborSet v).ncard ≠ 2
  /-- Every vertex `v ≠ plantedRoot` of degree `≤ 1` is a labeled leaf. -/
  leaves_cover :
    ∀ v : V, v ≠ plantedRoot → (graph.neighborSet v).ncard ≤ 1 → v ∈ Set.range leaf

namespace PlantedPhyloTree

variable {ι : Type u} {V : Type v}

theorem finite_taxa (T : PlantedPhyloTree ι V) : Finite ι :=
  have := T.finite_verts; Finite.of_injective T.leaf T.leaf.injective

theorem nonempty_verts (T : PlantedPhyloTree ι V) : Nonempty V := ⟨T.plantedRoot⟩

theorem stemRoot_ne_plantedRoot (T : PlantedPhyloTree ι V) : T.stemRoot ≠ T.plantedRoot :=
  T.isChild_plantedRoot_stemRoot.ne_root

theorem nontrivial_verts (T : PlantedPhyloTree ι V) : Nontrivial V :=
  ⟨⟨T.stemRoot, T.plantedRoot, T.stemRoot_ne_plantedRoot⟩⟩

theorem nonempty_taxa (T : PlantedPhyloTree ι V) : Nonempty ι := by
  have := T.finite_verts; have := T.nontrivial_verts
  classical
  have : ∀ x : V, Fintype (T.graph.neighborSet x) := fun _ ↦ Fintype.ofFinite _
  obtain ⟨u, v, huv, hdu, hdv⟩ := T.isTree.exists_ne_and_degree_eq_one
  have hex : ∃ w : V, w ≠ T.plantedRoot ∧ (T.graph.neighborSet w).ncard ≤ 1 := by
    by_cases hu : u = T.plantedRoot
    · exact ⟨v, fun hv ↦ huv (hu.trans hv.symm), by rw [SimpleGraph.ncard_neighborSet, hdv]⟩
    · exact ⟨u, hu, by rw [SimpleGraph.ncard_neighborSet, hdu]⟩
  obtain ⟨w, hw, hcard⟩ := hex
  obtain ⟨i, _⟩ := T.leaves_cover w hw hcard
  exact ⟨i⟩

/-- Every vertex `v ≠ 0_T` is a descendant of `stemRoot = ρ_T`. -/
theorem stemRoot_isAncestor_of_ne (T : PlantedPhyloTree ι V) {v : V} (hv : v ≠ T.plantedRoot) :
    T.isTree.IsAncestor T.plantedRoot T.stemRoot v := by
  obtain ⟨c, hc, hcv⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child
    (o := T.plantedRoot) (u := T.plantedRoot) (v := v)).mp
    ⟨T.isTree.isAncestor_root _ _, hv⟩ |>.exists
  have hmem₁ : c ∈ T.graph.neighborSet T.plantedRoot := hc.adj
  have hmem₂ : T.stemRoot ∈ T.graph.neighborSet T.plantedRoot := T.isChild_plantedRoot_stemRoot.adj
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp T.plantedRoot_ncard_eq_one
  rw [ha, Set.mem_singleton_iff] at hmem₁ hmem₂
  exact (hmem₂.trans hmem₁.symm) ▸ hcv

/-- Inner vertices `V⁰(T) = V(T) \ (L(T) ∪ {0_T})` of a planted phylogenetic tree. -/
def innerVerts (T : PlantedPhyloTree ι V) : Set V :=
  {v : V | v ≠ T.plantedRoot ∧ v ∉ Set.range T.leaf}

theorem innerVerts_def (T : PlantedPhyloTree ι V) :
    T.innerVerts = {v : V | v ≠ T.plantedRoot ∧ v ∉ Set.range T.leaf} := by
  simp [innerVerts]

@[simp]
theorem mem_innerVerts_iff (T : PlantedPhyloTree ι V) {v : V} :
    v ∈ T.innerVerts ↔ v ≠ T.plantedRoot ∧ v ∉ Set.range T.leaf := by
  simp [innerVerts]

/-- Least common ancestor `lca_T(i, j)` of two leaves `i, j : ι` in `T`. -/
noncomputable def lca (T : PlantedPhyloTree ι V) (i j : ι) : V :=
  T.isTree.lca T.plantedRoot (T.leaf i) (T.leaf j)

theorem lca_def (T : PlantedPhyloTree ι V) (i j : ι) :
    T.lca i j = T.isTree.lca T.plantedRoot (T.leaf i) (T.leaf j) := by
  simp [lca]

theorem lca_comm (T : PlantedPhyloTree ι V) (i j : ι) : T.lca i j = T.lca j i := by
  simp [lca_def, T.isTree.lca_comm]

@[simp]
theorem lca_self (T : PlantedPhyloTree ι V) (i : ι) : T.lca i i = T.leaf i := by
  simp [lca_def]

theorem stemRoot_isAncestor_lca (T : PlantedPhyloTree ι V) (i j : ι) :
    T.isTree.IsAncestor T.plantedRoot T.stemRoot (T.lca i j) := by
  rw [lca_def]
  exact T.isTree.isAncestor_lca_iff.mpr
    ⟨T.stemRoot_isAncestor_of_ne (T.leaf_ne_plantedRoot i),
     T.stemRoot_isAncestor_of_ne (T.leaf_ne_plantedRoot j)⟩

theorem lca_ne_plantedRoot (T : PlantedPhyloTree ι V) (i j : ι) :
    T.lca i j ≠ T.plantedRoot := fun h ↦
  T.stemRoot_ne_plantedRoot (T.isTree.isAncestor_root_iff.mp (h ▸ T.stemRoot_isAncestor_lca i j))

theorem leaf_not_isAncestor_ne (T : PlantedPhyloTree ι V) (k : ι) {v : V}
    (hkv : T.isTree.IsAncestor T.plantedRoot (T.leaf k) v) : v = T.leaf k := by
  by_contra hne
  have := T.finite_verts; classical
  have : Fintype (T.graph.neighborSet (T.leaf k)) := Fintype.ofFinite _
  obtain ⟨c, hc, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child
    (o := T.plantedRoot) (u := T.leaf k) (v := v)).mp ⟨hkv, hne⟩ |>.exists
  have hp := T.isTree.isChild_treeParent (T.leaf_ne_plantedRoot k)
  have hpc_ne : T.isTree.treeParent T.plantedRoot (T.leaf k) ≠ c := fun heq ↦ by
    have h1 := hp.vertexLength_eq; have h2 := hc.vertexLength_eq; rw [heq] at h1; omega
  have hle : (T.graph.neighborSet (T.leaf k)).ncard ≤ 1 := T.leaf_ncard_le_one k
  have h2le : 2 ≤ (T.graph.neighborFinset (T.leaf k)).card :=
    Finset.one_lt_card.mpr ⟨_, by simpa using hp.adj.symm, _, by simpa using hc.adj, hpc_ne⟩
  rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree] at hle
  omega

theorem lca_mem_innerVerts_of_ne (T : PlantedPhyloTree ι V) {i j : ι} (hij : i ≠ j) :
    T.lca i j ∈ T.innerVerts := by
  refine (T.mem_innerVerts_iff).mpr ⟨T.lca_ne_plantedRoot i j, ?_⟩
  rintro ⟨k, hk⟩
  have hl := T.leaf_not_isAncestor_ne k
    (by rw [hk, T.lca_def]; exact T.isTree.lca_isAncestor_left T.plantedRoot _ _)
  have hr := T.leaf_not_isAncestor_ne k
    (by rw [hk, T.lca_def]; exact T.isTree.lca_isAncestor_right T.plantedRoot _ _)
  exact hij (T.leaf.injective (hl.trans hr.symm))

/-- Every non-leaf vertex of a planted phylogenetic tree (except `0_T`) has at least two
children; `0_T` has unique child `ρ_T`. -/
theorem exists_two_children_of_mem_innerVerts (T : PlantedPhyloTree ι V) {u : V}
    (hu : u ∈ T.innerVerts) :
    ∃ c₁ c₂ : V, T.isTree.IsChild T.plantedRoot u c₁ ∧
      T.isTree.IsChild T.plantedRoot u c₂ ∧ c₁ ≠ c₂ := by
  rw [mem_innerVerts_iff] at hu
  have := T.finite_verts; classical
  have : ∀ x : V, Fintype (T.graph.neighborSet x) := fun _ ↦ Fintype.ofFinite _
  have hp := T.isTree.isChild_treeParent hu.1
  have hdeg2 : 2 ≤ (T.graph.neighborFinset u).card := by
    by_contra hlt
    exact hu.2 (T.leaves_cover u hu.1 (by
      rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree]; omega))
  have hne2 : (T.graph.neighborFinset u).card ≠ 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.ncard_neighborSet]
    exact T.no_deg_two_of_ne u hu.1
  let s := (T.graph.neighborFinset u).erase (T.isTree.treeParent T.plantedRoot u)
  have hmem_p : T.isTree.treeParent T.plantedRoot u ∈ T.graph.neighborFinset u := by
    simpa using hp.adj.symm
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp
    (by rw [Finset.card_erase_of_mem hmem_p]; omega : 1 < s.card)
  have to_child : ∀ {c}, c ∈ s → T.isTree.IsChild T.plantedRoot u c := fun {c} hc ↦
    ((T.isTree.adj_iff_isChild_or_isChild (o := T.plantedRoot)).mp
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hc).2)).resolve_right
      fun hup ↦ (Finset.mem_erase.mp hc).1 (T.isTree.isAncestor_treeParent_of_isChild hup).symm
  exact ⟨c₁, c₂, to_child hc₁, to_child hc₂, hne⟩

private def plantedGraph {V : Type*} (G : SimpleGraph V) (o : V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | none, some v => v = o
    | some u, none => u = o
    | some u, some v => G.Adj u v
    | none, none => False
  symm := ⟨by
    intro a b h
    rcases a with _ | u <;> rcases b with _ | v <;> simp only at h ⊢
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro a h
    rcases a with _ | u <;> simp only at h
    exact G.loopless.irrefl u h⟩

private def someHom {V : Type*} (G : SimpleGraph V) (o : V) : G →g plantedGraph G o where
  toFun := some
  map_rel' h := h

private lemma walk_ne_end_pos_length {α : Type*} {G : SimpleGraph α} {u v : α}
    (w : G.Walk u v) (huv : u ≠ v) : 0 < w.length := by
  cases w with
  | nil => exact (huv rfl).elim
  | cons _ _ => simp

private lemma edge_none_eq {V : Type*} {G : SimpleGraph V} {o : V}
    {b : Option V} (w : (plantedGraph G o).Walk none b) (hw : 0 < w.length) :
    s(none, some o) ∈ w.edges := by
  cases w with
  | nil => simp at hw
  | cons hadj _ =>
    cases ‹Option V› with
    | none => simp [plantedGraph] at hadj
    | some x =>
      obtain rfl : x = o := hadj
      exact List.mem_cons_self

private lemma head_edges_none {V : Type*} {G : SimpleGraph V} {o : V}
    {b : Option V} (w : (plantedGraph G o).Walk none b) (hw : 0 < w.length) :
    w.edges[0]'(by simp [SimpleGraph.Walk.length_edges]; omega) = s(none, some o) := by
  cases w with
  | nil => simp at hw
  | cons hadj _ =>
    cases ‹Option V› with
    | none => simp [plantedGraph] at hadj
    | some x =>
      obtain rfl : x = o := hadj
      rfl

private lemma unliftWalk {V : Type*} {G : SimpleGraph V} (o : V) :
    ∀ {a b : Option V} (w : (plantedGraph G o).Walk a b), none ∉ w.support →
      ∃ (x y : V), a = some x ∧ b = some y ∧ ∃ u : G.Walk x y,
        w.edges = u.edges.map (Sym2.map some) ∧
        w.support = u.support.map some ∧
        w.length = u.length
  | none, _, w, h => absurd w.start_mem_support h
  | some x, _, .nil, _ => ⟨x, x, rfl, rfl, .nil, rfl, rfl, rfl⟩
  | some x, _, .cons (v := none) _ rest, h =>
    absurd (List.mem_cons_of_mem (some x) rest.start_mem_support) h
  | some x, _, .cons (v := some z) hadj rest, h => by
    have hrest : none ∉ rest.support := fun hm ↦ h (List.mem_cons_of_mem _ hm)
    obtain ⟨z', y, hz, hy, u, he, hs, hl⟩ := unliftWalk o rest hrest
    obtain rfl : z = z' := Option.some.inj hz
    have hadj' : G.Adj x z := hadj
    refine ⟨x, y, rfl, hy, .cons hadj' u, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.map_cons, he]; rfl
    · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons, hs]
    · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, hl]

private lemma planted_isTree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) :
    (plantedGraph G o).IsTree := by
  let G' := plantedGraph G o
  have reach_some : ∀ x y : V, G'.Reachable (some x) (some y) := fun x y ↦ by
    obtain ⟨p⟩ := hG.connected.preconnected x y
    exact ⟨p.map (someHom G o)⟩
  have reach_none : ∀ x : V, G'.Reachable none (some x) := fun x ↦
    SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable (by change o = o; rfl))
      (reach_some o x)
  have : Nonempty (Option V) := ⟨none⟩
  refine ⟨⟨fun a b ↦ ?_⟩, fun {v} c hc ↦ ?_⟩
  · rcases a with _ | x <;> rcases b with _ | y
    · exact SimpleGraph.Reachable.refl _
    · exact reach_none y
    · exact (reach_none x).symm
    · exact reach_some x y
  · by_cases hnone : none ∈ c.support
    · classical
      by_cases hv : v = none
      · subst hv
        have hlen_w : 3 ≤ c.length := hc.three_le_length
        have hlen : 2 ≤ c.edges.length := by simp [SimpleGraph.Walk.length_edges]; omega
        have hhead : c.edges[0]'(by omega) = s(none, some o) :=
          head_edges_none c (by omega)
        have hlast : c.edges[c.edges.length - 1]'(by omega) = s(none, some o) := by
          have hrev0 := head_edges_none c.reverse (by rw [SimpleGraph.Walk.length_reverse]; omega)
          have hgr := List.getElem_reverse (l := c.edges) (i := 0) (by simp; omega)
          simp only [Nat.sub_zero, ← c.edges_reverse] at hgr
          exact hgr.symm.trans hrev0
        have hnodup := hc.edges_nodup
        rw [List.nodup_iff_injective_getElem] at hnodup
        have h0eq : (⟨0, by omega⟩ : Fin c.edges.length) = ⟨c.edges.length - 1, by omega⟩ :=
          hnodup (hhead.trans hlast.symm)
        have : 0 = c.edges.length - 1 := congrArg Fin.val h0eq
        omega
      · let p := c.takeUntil none hnone
        let q := c.dropUntil none hnone
        have hp_len : 0 < p.reverse.length := by
          simpa [SimpleGraph.Walk.length_reverse] using walk_ne_end_pos_length p hv
        have hq_len : 0 < q.length := walk_ne_end_pos_length q (Ne.symm hv)
        have hp_mem : s(none, some o) ∈ p.edges := by
          rw [← List.mem_reverse, ← SimpleGraph.Walk.edges_reverse]
          exact edge_none_eq p.reverse hp_len
        have hq_mem : s(none, some o) ∈ q.edges := edge_none_eq q hq_len
        have hedges : c.edges = p.edges ++ q.edges := by
          rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
        have hnodup := hc.edges_nodup
        rw [hedges, List.nodup_append] at hnodup
        exact hnodup.2.2 _ hp_mem _ hq_mem rfl
    · obtain ⟨x, y, hx, hy, u, he, hs, hl⟩ := unliftWalk o c hnone
      obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
      have hu_cyc : u.IsCycle := by
        refine { edges_nodup := ?_, ne_nil := ?_, support_nodup := ?_ }
        · have hnd := hc.edges_nodup
          rw [he] at hnd
          exact List.Nodup.of_map _ hnd
        · intro hnil
          have h3 := hc.three_le_length
          rw [hl, hnil] at h3
          simp at h3
        · have hnd := hc.support_nodup
          rw [hs, ← List.map_tail] at hnd
          exact List.Nodup.of_map _ hnd
      exact hG.isAcyclic u hu_cyc

/-- Plants any finite rooted phylogenetic tree `T` (with `[Nonempty ι]`) by attaching a
degree-1 planted root `none` above `some T.root`. -/
def ofPhylogeneticTreeGraph [Nonempty ι] (T : PhylogeneticTreeGraph ι V) :
    PlantedPhyloTree ι (Option V) where
  graph := plantedGraph T.graph T.root
  isTree := planted_isTree T.isTree T.root
  finite_verts := let := T.finite_verts; inferInstance
  plantedRoot := none
  stemRoot := some T.root
  isChild_plantedRoot_stemRoot := ⟨rfl, (planted_isTree T.isTree T.root).isAncestor_root _ _⟩
  plantedRoot_ncard_eq_one := by
    have heq : ((plantedGraph T.graph T.root).neighborSet none) = {some T.root} := by
      ext b; rcases b with _ | x <;> simp [plantedGraph, SimpleGraph.mem_neighborSet]
    rw [heq, Set.ncard_singleton]
  leaf := T.leaf.trans ⟨some, Option.some_injective V⟩
  leaf_ne_plantedRoot _ := Option.some_ne_none _
  leaf_ncard_le_one i := by
    have := T.finite_verts; classical
    change ((plantedGraph T.graph T.root).neighborSet (some (T.leaf i))).ncard ≤ 1
    by_cases hroot : T.leaf i = T.root
    · have heq : (plantedGraph T.graph T.root).neighborSet (some (T.leaf i)) =
          insert none (some '' T.graph.neighborSet T.root) := by
        ext b; rcases b with _ | x <;> simp [hroot, plantedGraph, SimpleGraph.mem_neighborSet]
      have h0 : (T.graph.neighborSet T.root).ncard = 0 := by
        have h1 := T.leaf_ncard_le_one i; have hne := T.root_ncard_ne_one; rw [hroot] at h1; omega
      have hempty : T.graph.neighborSet T.root = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp h0
      rw [heq, hempty]; simp
    · have heq : (plantedGraph T.graph T.root).neighborSet (some (T.leaf i)) =
          some '' T.graph.neighborSet (T.leaf i) := by
        ext b; rcases b with _ | x <;> simp [hroot, plantedGraph, SimpleGraph.mem_neighborSet]
      rw [heq, Set.ncard_image_of_injective _ (Option.some_injective V)]
      exact T.leaf_ncard_le_one i
  no_deg_two_of_ne v hv := by
    have := T.finite_verts
    rcases v with _ | v
    · exact (hv rfl).elim
    · by_cases hroot : v = T.root
      · subst hroot
        have heq : (plantedGraph T.graph T.root).neighborSet (some T.root) =
            insert none (some '' T.graph.neighborSet T.root) := by
          ext b; rcases b with _ | x <;> simp [plantedGraph, SimpleGraph.mem_neighborSet]
        rw [heq, Set.ncard_insert_of_notMem (by simp),
          Set.ncard_image_of_injective _ (Option.some_injective V)]
        intro h2; exact T.root_ncard_ne_one (by omega)
      · have heq : (plantedGraph T.graph T.root).neighborSet (some v) =
            some '' T.graph.neighborSet v := by
          ext b; rcases b with _ | x <;> simp [hroot, plantedGraph, SimpleGraph.mem_neighborSet]
        rw [heq, Set.ncard_image_of_injective _ (Option.some_injective V)]
        exact T.no_nonroot_ncard_two v hroot
  leaves_cover v hv hle := by
    have := T.finite_verts
    rcases v with _ | v
    · exact (hv rfl).elim
    · by_cases hroot : v = T.root
      · subst hroot
        have heq : (plantedGraph T.graph T.root).neighborSet (some T.root) =
            insert none (some '' T.graph.neighborSet T.root) := by
          ext b; rcases b with _ | x <;> simp [plantedGraph, SimpleGraph.mem_neighborSet]
        rw [heq, Set.ncard_insert_of_notMem (by simp),
          Set.ncard_image_of_injective _ (Option.some_injective V)] at hle
        have hempty : T.graph.neighborSet T.root = ∅ :=
          (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
        have eq_root : ∀ x : V, x = T.root := fun x ↦ by
          obtain ⟨p⟩ := T.isTree.connected.preconnected T.root x
          cases p with
          | nil => rfl
          | cons h _ =>
            have hx : _ ∈ T.graph.neighborSet T.root := h
            rw [hempty] at hx; exact hx.elim
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact ⟨i₀, congrArg some (eq_root (T.leaf i₀))⟩
      · have heq : (plantedGraph T.graph T.root).neighborSet (some v) =
            some '' T.graph.neighborSet v := by
          ext b; rcases b with _ | x <;> simp [hroot, plantedGraph, SimpleGraph.mem_neighborSet]
        rw [heq, Set.ncard_image_of_injective _ (Option.some_injective V)] at hle
        obtain ⟨i, hi⟩ := T.leaves_cover_ncard_le_one v hroot hle
        exact ⟨i, congrArg some hi⟩

@[simp]
theorem ofPhylogeneticTreeGraph_plantedRoot [Nonempty ι] (T : PhylogeneticTreeGraph ι V) :
    (ofPhylogeneticTreeGraph T).plantedRoot = none := by simp [ofPhylogeneticTreeGraph]

@[simp]
theorem ofPhylogeneticTreeGraph_stemRoot [Nonempty ι] (T : PhylogeneticTreeGraph ι V) :
    (ofPhylogeneticTreeGraph T).stemRoot = some T.root := by simp [ofPhylogeneticTreeGraph]

@[simp]
theorem ofPhylogeneticTreeGraph_leaf [Nonempty ι] (T : PhylogeneticTreeGraph ι V) (i : ι) :
    (ofPhylogeneticTreeGraph T).leaf i = some (T.leaf i) := by
  simp [ofPhylogeneticTreeGraph]

@[simp]
theorem ofPhylogeneticTreeGraph_adj_some_some [Nonempty ι] (T : PhylogeneticTreeGraph ι V)
    (u v : V) :
    (ofPhylogeneticTreeGraph T).graph.Adj (some u) (some v) ↔ T.graph.Adj u v := by
  simp [ofPhylogeneticTreeGraph, plantedGraph]

@[simp]
theorem ofPhylogeneticTreeGraph_adj_none_some [Nonempty ι] (T : PhylogeneticTreeGraph ι V)
    (v : V) :
    (ofPhylogeneticTreeGraph T).graph.Adj none (some v) ↔ v = T.root := by
  simp [ofPhylogeneticTreeGraph, plantedGraph]

@[simp]
theorem ofPhylogeneticTreeGraph_adj_some_none [Nonempty ι] (T : PhylogeneticTreeGraph ι V)
    (u : V) :
    (ofPhylogeneticTreeGraph T).graph.Adj (some u) none ↔ u = T.root := by
  simp [ofPhylogeneticTreeGraph, plantedGraph]

private lemma edge_plantedRoot_of_ne (T : PlantedPhyloTree ι V) {v : V} (hv : v ≠ T.plantedRoot)
    (r : T.graph.Walk T.plantedRoot v) :
    s(T.plantedRoot, T.stemRoot) ∈ r.edges := by
  cases r with
  | nil => exact (hv rfl).elim
  | cons hadj _ =>
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp T.plantedRoot_ncard_eq_one
    have hs : T.stemRoot ∈ T.graph.neighborSet T.plantedRoot := T.isChild_plantedRoot_stemRoot.adj
    have hx : _ ∈ T.graph.neighborSet T.plantedRoot := hadj
    rw [ha, Set.mem_singleton_iff] at hs hx
    exact (hx.trans hs.symm) ▸ List.mem_cons_self

private lemma notMem_uniquePath_plantedRoot (T : PlantedPhyloTree ι V) {u w : V}
    (hu : u ≠ T.plantedRoot) (hw : w ≠ T.plantedRoot) :
    T.plantedRoot ∉ (T.isTree.uniquePath u w).support := by
  classical
  intro hm
  let p := (T.isTree.uniquePath u w).takeUntil T.plantedRoot hm
  let q := (T.isTree.uniquePath u w).dropUntil T.plantedRoot hm
  have hp_mem : s(T.plantedRoot, T.stemRoot) ∈ p.edges := by
    rw [← List.mem_reverse, ← SimpleGraph.Walk.edges_reverse]
    exact edge_plantedRoot_of_ne T hu p.reverse
  have hq_mem : s(T.plantedRoot, T.stemRoot) ∈ q.edges :=
    edge_plantedRoot_of_ne T hw q
  have hedges : (T.isTree.uniquePath u w).edges = p.edges ++ q.edges := by
    rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
  have hnd := (T.isTree.uniquePath_isPath u w).edges_nodup
  rw [hedges, List.nodup_append] at hnd
  exact hnd.2.2 _ hp_mem _ hq_mem rfl

/-- Deletes the planted root `0_T` from a planted phylogenetic tree `T`, recovering the
unplanted rooted phylogenetic tree `T|_{L(T)}` rooted at `stemRoot = ρ_T`. -/
def toPhylogeneticTreeGraph (T : PlantedPhyloTree ι V) :
    PhylogeneticTreeGraph ι {v : V // v ≠ T.plantedRoot} where
  graph := T.graph.induce {v : V | v ≠ T.plantedRoot}
  isTree := by
    have : Nonempty {v : V // v ≠ T.plantedRoot} := ⟨⟨T.stemRoot, T.stemRoot_ne_plantedRoot⟩⟩
    refine ⟨⟨fun u w ↦ ?_⟩, fun {v} c hc ↦ ?_⟩
    · have hnm := notMem_uniquePath_plantedRoot T u.2 w.2
      exact ⟨(T.isTree.uniquePath u.1 w.1).induce {v : V | v ≠ T.plantedRoot}
        fun z hz h ↦ hnm (h ▸ hz)⟩
    · exact T.isTree.isAcyclic
        (c.map (SimpleGraph.Embedding.induce (G := T.graph) _).toHom)
        (hc.map (SimpleGraph.Embedding.induce (G := T.graph) _).injective)
  finite_verts := let := T.finite_verts; inferInstance
  root := ⟨T.stemRoot, T.stemRoot_ne_plantedRoot⟩
  leaf := ⟨fun i ↦ ⟨T.leaf i, T.leaf_ne_plantedRoot i⟩,
    fun _ _ h ↦ T.leaf.injective (congrArg Subtype.val h)⟩
  leaf_ncard_le_one i := by
    have := T.finite_verts
    have himg : (Subtype.val : {v : V // v ≠ T.plantedRoot} → V) ''
        ((T.graph.induce {v : V | v ≠ T.plantedRoot}).neighborSet
          ⟨T.leaf i, T.leaf_ne_plantedRoot i⟩) ⊆ T.graph.neighborSet (T.leaf i) := by
      rintro x ⟨⟨y, hy⟩, hxy, rfl⟩; exact hxy
    calc _ = ((Subtype.val : {v : V // v ≠ T.plantedRoot} → V) ''
            ((T.graph.induce {v : V | v ≠ T.plantedRoot}).neighborSet
              ⟨T.leaf i, T.leaf_ne_plantedRoot i⟩)).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (T.graph.neighborSet (T.leaf i)).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
      _ ≤ 1 := T.leaf_ncard_le_one i
  no_nonroot_ncard_two v hv := by
    have := T.finite_verts
    have hv_ne : v.1 ≠ T.stemRoot := fun h ↦ hv (Subtype.ext h)
    have hnot : ¬ T.graph.Adj v.1 T.plantedRoot := fun hadj ↦ by
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp T.plantedRoot_ncard_eq_one
      have hs : T.stemRoot ∈ T.graph.neighborSet T.plantedRoot := T.isChild_plantedRoot_stemRoot.adj
      have hvs : v.1 ∈ T.graph.neighborSet T.plantedRoot := hadj.symm
      rw [ha, Set.mem_singleton_iff] at hs hvs
      exact hv_ne (hvs.trans hs.symm)
    have himg : (Subtype.val : {v : V // v ≠ T.plantedRoot} → V) ''
        ((T.graph.induce {v : V | v ≠ T.plantedRoot}).neighborSet v) =
        T.graph.neighborSet v.1 := by
      ext x; constructor
      · rintro ⟨⟨y, hy⟩, hxy, rfl⟩; exact hxy
      · intro hx; refine ⟨⟨x, fun h ↦ hnot (h ▸ hx)⟩, hx, rfl⟩
    rw [← Set.ncard_image_of_injective _
      (Subtype.val_injective (p := fun v : V ↦ v ≠ T.plantedRoot)), himg]
    exact T.no_deg_two_of_ne v.1 v.2
  leaves_cover_ncard_le_one v hv hle := by
    have := T.finite_verts
    have hv_ne : v.1 ≠ T.stemRoot := fun h ↦ hv (Subtype.ext h)
    have hnot : ¬ T.graph.Adj v.1 T.plantedRoot := fun hadj ↦ by
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp T.plantedRoot_ncard_eq_one
      have hs : T.stemRoot ∈ T.graph.neighborSet T.plantedRoot := T.isChild_plantedRoot_stemRoot.adj
      have hvs : v.1 ∈ T.graph.neighborSet T.plantedRoot := hadj.symm
      rw [ha, Set.mem_singleton_iff] at hs hvs
      exact hv_ne (hvs.trans hs.symm)
    have himg : (Subtype.val : {v : V // v ≠ T.plantedRoot} → V) ''
        ((T.graph.induce {v : V | v ≠ T.plantedRoot}).neighborSet v) =
        T.graph.neighborSet v.1 := by
      ext x; constructor
      · rintro ⟨⟨y, hy⟩, hxy, rfl⟩; exact hxy
      · intro hx; refine ⟨⟨x, fun h ↦ hnot (h ▸ hx)⟩, hx, rfl⟩
    rw [← Set.ncard_image_of_injective _
      (Subtype.val_injective (p := fun v : V ↦ v ≠ T.plantedRoot)), himg] at hle
    obtain ⟨i, hi⟩ := T.leaves_cover v.1 v.2 hle
    exact ⟨i, Subtype.ext hi⟩
  root_ncard_ne_one := by
    have := T.finite_verts
    intro h1
    have hsub : Subtype.val '' ((T.graph.induce {v : V | v ≠ T.plantedRoot}).neighborSet
        ⟨T.stemRoot, T.stemRoot_ne_plantedRoot⟩) =
        (T.graph.neighborSet T.stemRoot) \ {T.plantedRoot} := by
      ext x; constructor
      · rintro ⟨⟨y, hy⟩, hxy, rfl⟩; exact ⟨hxy, hy⟩
      · rintro ⟨hx, hne⟩; exact ⟨⟨x, hne⟩, hx, rfl⟩
    have hmem : T.plantedRoot ∈ T.graph.neighborSet T.stemRoot :=
      T.isChild_plantedRoot_stemRoot.adj.symm
    have hdiff := Set.ncard_sdiff_singleton_of_mem hmem
    rw [← hsub, Set.ncard_image_of_injective _ Subtype.val_injective, h1] at hdiff
    exact T.no_deg_two_of_ne T.stemRoot T.stemRoot_ne_plantedRoot (by omega)

@[simp]
theorem toPhylogeneticTreeGraph_adj (T : PlantedPhyloTree ι V)
    (u v : {x : V // x ≠ T.plantedRoot}) :
    T.toPhylogeneticTreeGraph.graph.Adj u v ↔ T.graph.Adj u.1 v.1 := by
  simp [toPhylogeneticTreeGraph]

@[simp]
theorem toPhylogeneticTreeGraph_root (T : PlantedPhyloTree ι V) :
    T.toPhylogeneticTreeGraph.root = ⟨T.stemRoot, T.stemRoot_ne_plantedRoot⟩ := by
  simp [toPhylogeneticTreeGraph]

@[simp]
theorem toPhylogeneticTreeGraph_leaf (T : PlantedPhyloTree ι V) (i : ι) :
    T.toPhylogeneticTreeGraph.leaf i = ⟨T.leaf i, T.leaf_ne_plantedRoot i⟩ := by
  simp [toPhylogeneticTreeGraph]; rfl

private lemma toPhylogeneticTreeGraph_dist (T : PlantedPhyloTree ι V)
    (u v : {x : V // x ≠ T.plantedRoot}) :
    T.toPhylogeneticTreeGraph.graph.dist u v = T.graph.dist u.1 v.1 := by
  let S : Set V := {x : V | x ≠ T.plantedRoot}
  let emb : T.graph.induce S ↪g T.graph := SimpleGraph.Embedding.induce S
  let p := T.toPhylogeneticTreeGraph.isTree.uniquePath u v
  have hp_map : (p.map emb.toHom : T.graph.Walk u.1 v.1) = T.isTree.uniquePath u.1 v.1 :=
    T.isTree.uniquePath_eq_of_isPath
      ((T.toPhylogeneticTreeGraph.isTree.uniquePath_isPath u v).map emb.injective)
  rw [← T.toPhylogeneticTreeGraph.isTree.uniquePath_length_eq_dist u v,
    ← T.isTree.uniquePath_length_eq_dist u.1 v.1, ← hp_map]
  dsimp only [toPhylogeneticTreeGraph, p]
  exact (SimpleGraph.Walk.length_map _ _).symm

/-- Ancestry in the unplanted reduction `T.toPhylogeneticTreeGraph` coincides with ancestry in
the planted tree `T`. -/
theorem toPhylogeneticTreeGraph_isAncestor_iff (T : PlantedPhyloTree ι V)
    {u v : {x : V // x ≠ T.plantedRoot}} :
    T.toPhylogeneticTreeGraph.isTree.IsAncestor T.toPhylogeneticTreeGraph.root u v ↔
      T.isTree.IsAncestor T.plantedRoot u.1 v.1 := by
  have hu := (T.isTree.isAncestor_iff_dist_add_dist_eq).mp (T.stemRoot_isAncestor_of_ne u.2)
  have hv := (T.isTree.isAncestor_iff_dist_add_dist_eq).mp (T.stemRoot_isAncestor_of_ne v.2)
  rw [T.toPhylogeneticTreeGraph.isTree.isAncestor_iff_dist_add_dist_eq,
    T.isTree.isAncestor_iff_dist_add_dist_eq, toPhylogeneticTreeGraph_root,
    toPhylogeneticTreeGraph_dist, toPhylogeneticTreeGraph_dist, toPhylogeneticTreeGraph_dist]
  change T.graph.dist T.stemRoot u.1 + T.graph.dist u.1 v.1 = T.graph.dist T.stemRoot v.1 ↔ _
  omega

/-- Least common ancestors of leaves in `T.toPhylogeneticTreeGraph` coincide with those in `T`. -/
theorem toPhylogeneticTreeGraph_lca (T : PlantedPhyloTree ι V) (i j : ι) :
    (T.toPhylogeneticTreeGraph.lca i j).1 = T.lca i j := by
  refine T.isTree.isAncestor_antisymm (o := T.plantedRoot) ?_ ?_
  · rw [T.lca_def, T.isTree.isAncestor_lca_iff,
      ← T.toPhylogeneticTreeGraph_isAncestor_iff
        (u := T.toPhylogeneticTreeGraph.lca i j)
        (v := ⟨T.leaf i, T.leaf_ne_plantedRoot i⟩),
      ← T.toPhylogeneticTreeGraph_isAncestor_iff
        (u := T.toPhylogeneticTreeGraph.lca i j)
        (v := ⟨T.leaf j, T.leaf_ne_plantedRoot j⟩),
      ← toPhylogeneticTreeGraph_leaf, ← toPhylogeneticTreeGraph_leaf]
    exact ⟨T.toPhylogeneticTreeGraph.lca_isAncestor_left i j,
      T.toPhylogeneticTreeGraph.lca_isAncestor_right i j⟩
  · let l : {x : V // x ≠ T.plantedRoot} := ⟨T.lca i j, T.lca_ne_plantedRoot i j⟩
    change T.isTree.IsAncestor T.plantedRoot l.1 (T.toPhylogeneticTreeGraph.lca i j).1
    rw [← T.toPhylogeneticTreeGraph_isAncestor_iff,
      T.toPhylogeneticTreeGraph.isAncestor_lca_iff_isAncestor,
      toPhylogeneticTreeGraph_leaf, toPhylogeneticTreeGraph_leaf,
      T.toPhylogeneticTreeGraph_isAncestor_iff, T.toPhylogeneticTreeGraph_isAncestor_iff]
    dsimp only [l]
    rw [T.lca_def]
    exact ⟨T.isTree.lca_isAncestor_left T.plantedRoot _ _,
      T.isTree.lca_isAncestor_right T.plantedRoot _ _⟩

theorem ofPhylogeneticTreeGraph_isAncestor_iff [Nonempty ι] (T : PhylogeneticTreeGraph ι V)
    {u v : V} :
    (ofPhylogeneticTreeGraph T).isTree.IsAncestor (ofPhylogeneticTreeGraph T).plantedRoot
        (some u) (some v) ↔
      T.isTree.IsAncestor T.root u v := by
  let P := ofPhylogeneticTreeGraph T
  let T' := P.toPhylogeneticTreeGraph
  have hne : ∀ x : V, some x ≠ P.plantedRoot := fun x ↦ by simp [P]
  let φ : T.Iso T' :=
    { graphIso :=
        { toEquiv :=
            { toFun := fun x ↦ ⟨some x, hne x⟩
              invFun := fun y ↦ match y with
                | ⟨some x, _⟩ => x
                | ⟨none, h⟩ => absurd (ofPhylogeneticTreeGraph_plantedRoot T).symm h
              left_inv := fun _ ↦ rfl
              right_inv := by
                rintro ⟨_ | x, h⟩
                · exact absurd (ofPhylogeneticTreeGraph_plantedRoot T).symm h
                · rfl }
          map_rel_iff' := by
            intro a b
            change T'.graph.Adj ⟨some a, hne a⟩ ⟨some b, hne b⟩ ↔ T.graph.Adj a b
            rw [toPhylogeneticTreeGraph_adj]
            exact ofPhylogeneticTreeGraph_adj_some_some T a b }
      map_root := Subtype.ext (ofPhylogeneticTreeGraph_stemRoot T).symm
      map_leaf := fun i ↦ Subtype.ext (ofPhylogeneticTreeGraph_leaf T i).symm }
  have h1 : T'.isTree.IsAncestor T'.root (φ.graphIso u) (φ.graphIso v) ↔
      T.isTree.IsAncestor T.root u v := by
    rw [T'.isTree.isAncestor_iff_dist_add_dist_eq, T.isTree.isAncestor_iff_dist_add_dist_eq,
      ← φ.map_root, φ.graphIso.dist_eq, φ.graphIso.dist_eq, φ.graphIso.dist_eq]
  have h2 := (P.toPhylogeneticTreeGraph_isAncestor_iff
    (u := φ.graphIso u) (v := φ.graphIso v)).symm
  exact h2.trans h1

theorem ofPhylogeneticTreeGraph_lca [Nonempty ι] (T : PhylogeneticTreeGraph ι V) (i j : ι) :
    (ofPhylogeneticTreeGraph T).lca i j = some (T.lca i j) := by
  let P := ofPhylogeneticTreeGraph T
  refine P.isTree.isAncestor_antisymm (o := P.plantedRoot) ?_ ?_
  · have hm : P.lca i j ≠ P.plantedRoot := P.lca_ne_plantedRoot i j
    rcases hp : P.lca i j with _ | w
    · exfalso; rw [ofPhylogeneticTreeGraph_plantedRoot] at hm; exact hm hp
    · rw [ofPhylogeneticTreeGraph_isAncestor_iff, T.isAncestor_lca_iff_isAncestor,
        ← ofPhylogeneticTreeGraph_isAncestor_iff, ← ofPhylogeneticTreeGraph_isAncestor_iff, ← hp]
      change P.isTree.IsAncestor P.plantedRoot (P.lca i j) (P.leaf i) ∧
        P.isTree.IsAncestor P.plantedRoot (P.lca i j) (P.leaf j)
      rw [P.lca_def]
      exact ⟨P.isTree.lca_isAncestor_left _ _ _, P.isTree.lca_isAncestor_right _ _ _⟩
  · rw [P.lca_def, P.isTree.isAncestor_lca_iff]
    simp only [P, ofPhylogeneticTreeGraph_leaf, ofPhylogeneticTreeGraph_isAncestor_iff]
    exact ⟨T.lca_isAncestor_left i j, T.lca_isAncestor_right i j⟩

theorem toPhylogeneticTreeGraph_isChild_iff (T : PlantedPhyloTree ι V)
    {u v : {x : V // x ≠ T.plantedRoot}} :
    T.toPhylogeneticTreeGraph.isTree.IsChild T.toPhylogeneticTreeGraph.root u v ↔
      T.isTree.IsChild T.plantedRoot u.1 v.1 := by
  rw [SimpleGraph.IsTree.isChild_def, SimpleGraph.IsTree.isChild_def,
    T.toPhylogeneticTreeGraph_adj, T.toPhylogeneticTreeGraph_isAncestor_iff]

theorem toPhylogeneticTreeGraph_mem_range_leaf_iff (T : PlantedPhyloTree ι V)
    {v : {x : V // x ≠ T.plantedRoot}} :
    v ∈ Set.range T.toPhylogeneticTreeGraph.leaf ↔ v.1 ∈ Set.range T.leaf := by
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩

theorem ofPhylogeneticTreeGraph_innerVerts_iff [Nonempty ι] (T : PhylogeneticTreeGraph ι V)
    (x : Option V) :
    x ∈ (ofPhylogeneticTreeGraph T).innerVerts ↔ ∃ v : V, x = some v ∧ v ∉ Set.range T.leaf := by
  rw [PlantedPhyloTree.mem_innerVerts_iff, ofPhylogeneticTreeGraph_plantedRoot]
  rcases x with _ | v
  · simp
  · simp [ofPhylogeneticTreeGraph_leaf]

end PlantedPhyloTree

end PhylogeneticTree
