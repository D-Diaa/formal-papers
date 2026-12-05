module

public import PaperLib.Combinatorics.GrundyDomination.Basic

/-!
# Graph Products and Wheel Graphs

Reusable Layer-3 simple graph product and family constructions on canonical Mathlib `SimpleGraph`
carriers: strong product bridges extending `PaperLib.Combinatorics.GrundyDomination.Basic`,
the lexicographic product `SimpleGraph.lexProd`, the Frucht--Harary corona `SimpleGraph.corona`,
and the wheel graph `SimpleGraph.wheelGraph`, together with adjacency characterizations,
decidability instances, canonical embeddings and isomorphisms, isolation and connectivity
criteria, complete-product identities, and graph-module classifications reusing
`SimpleGraph.IsModule` from `PaperLib.Combinatorics.StructuralDecomposition.Modular`.

## Main declarations

- **Strong product bridges**: `SimpleGraph.boxProd_le_strongProd`,
  `SimpleGraph.tensorProd_le_strongProd`, `SimpleGraph.isIsolated_strongProd_iff`,
  `SimpleGraph.Preconnected.strongProd`, `SimpleGraph.Connected.strongProd`,
  `SimpleGraph.completeGraph_strongProd_completeGraph`.
- **Lexicographic product**: `SimpleGraph.lexProd`, `SimpleGraph.lexProd_def`,
  `SimpleGraph.lexProd_adj`, `SimpleGraph.instDecidableRelLexProdAdj`,
  `SimpleGraph.neighborSet_lexProd`, `SimpleGraph.closedNeighborSet_lexProd`,
  `SimpleGraph.Embedding.lexProdFiber`, `SimpleGraph.Embedding.lexProdBase`,
  `SimpleGraph.Iso.lexProdCongr`, `SimpleGraph.Iso.lexProdAssoc`,
  `SimpleGraph.lexProdUniqueLeftIso`, `SimpleGraph.lexProdUniqueRightIso`,
  `SimpleGraph.strongProd_le_lexProd`, `SimpleGraph.boxProd_le_lexProd`,
  `SimpleGraph.isIsolated_lexProd_iff`, `SimpleGraph.Preconnected.lexProd`,
  `SimpleGraph.Connected.lexProd`, `SimpleGraph.Connected.lexProd_of_nontrivial`,
  `SimpleGraph.compl_lexProd`, `SimpleGraph.top_lexProd_top`,
  `SimpleGraph.completeGraph_lexProd_completeGraph`,
  `SimpleGraph.isModule_lexProd_fiber_of_isModule`, `SimpleGraph.isModule_lexProd_fiber_iff`,
  `SimpleGraph.isModule_lexProd_pair_same_fst_iff`, `SimpleGraph.isModule_lexProd_pair_ne_fst_iff`.
- **Frucht--Harary corona**: `SimpleGraph.corona`, `SimpleGraph.corona_def`,
  `SimpleGraph.corona_adj_inl_inl`, `SimpleGraph.corona_adj_inl_inr`,
  `SimpleGraph.corona_adj_inr_inl`, `SimpleGraph.corona_adj_inr_inr`,
  `SimpleGraph.instDecidableRelCoronaAdj`, `SimpleGraph.Embedding.coronaInl`,
  `SimpleGraph.Embedding.coronaFiber`, `SimpleGraph.Iso.coronaCongr`,
  `SimpleGraph.neighborSet_corona_inl`, `SimpleGraph.neighborSet_corona_inr`,
  `SimpleGraph.not_isIsolated_corona_of_nonempty`, `SimpleGraph.Preconnected.corona`,
  `SimpleGraph.Connected.corona`, `SimpleGraph.coronaLiftSet`, `SimpleGraph.coronaLiftSet_def`,
  `SimpleGraph.mem_coronaLiftSet_inl`, `SimpleGraph.mem_coronaLiftSet_inr`,
  `SimpleGraph.coronaLiftSet_eq`, `SimpleGraph.ncard_coronaLiftSet`,
  `SimpleGraph.isModule_corona_fiber_iff`, `SimpleGraph.isModule_corona_pair_inr_iff`,
  `SimpleGraph.exists_isModule_ncard_two_corona_iff`.
- **Wheel graphs**: `SimpleGraph.wheelGraph`, `SimpleGraph.wheelGraph_def`,
  `SimpleGraph.wheelGraph_adj_none_some`, `SimpleGraph.wheelGraph_adj_some_none`,
  `SimpleGraph.wheelGraph_adj_some_some`, `SimpleGraph.wheelGraph_adj_none_none`,
  `SimpleGraph.instDecidableRelWheelGraphAdj`, `SimpleGraph.Embedding.wheelGraphRim`,
  `SimpleGraph.connected_wheelGraph`, `SimpleGraph.not_isIsolated_wheelGraph`,
  `SimpleGraph.wheelGraph_eq_top_iff`, `SimpleGraph.wheelGraphThreeIsoTop`,
  `SimpleGraph.wheelGraphThreeIsoFinFour`, `SimpleGraph.isModule_wheelGraph_four_pair`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Strong Product Bridges -/

section StrongProdBridges

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The Cartesian (box) product `G □ H` is a spanning subgraph of the strong product `G ⊠ H`. -/
theorem boxProd_le_strongProd (G : SimpleGraph V) (H : SimpleGraph W) : G □ H ≤ G ⊠ H :=
  strongProd_eq_boxProd_sup_tensorProd G H ▸ le_sup_left

/-- The tensor (direct) product `G.tensorProd H` is a spanning subgraph of `G ⊠ H`. -/
theorem tensorProd_le_strongProd (G : SimpleGraph V) (H : SimpleGraph W) :
    G.tensorProd H ≤ G ⊠ H :=
  strongProd_eq_boxProd_sup_tensorProd G H ▸ le_sup_right

/-- A vertex `(u, w)` is isolated in `G ⊠ H` iff `u` is isolated in `G` and `w` is isolated in
`H`. -/
theorem isIsolated_strongProd_iff {p : V × W} :
    (G ⊠ H).IsIsolated p ↔ G.IsIsolated p.1 ∧ H.IsIsolated p.2 := by
  refine ⟨fun hp ↦ ⟨fun u hu ↦ hp (u, p.2) (boxProd_le_strongProd G H (Or.inl ⟨hu, rfl⟩)),
      fun w hw ↦ hp (p.1, w) (boxProd_le_strongProd G H (Or.inr ⟨hw, rfl⟩))⟩,
    fun ⟨h1, h2⟩ q hq ↦ ?_⟩
  rcases strongProd_adj_iff_three_cases.mp hq with ⟨_, hw⟩ | ⟨_, hu⟩ | ⟨hu, _⟩
  · exact h2 q.2 hw
  · exact h1 q.1 hu
  · exact h1 q.1 hu

/-- The strong product of two preconnected graphs is preconnected. -/
protected theorem Preconnected.strongProd (hG : G.Preconnected) (hH : H.Preconnected) :
    (G ⊠ H).Preconnected :=
  (hG.boxProd hH).mono (boxProd_le_strongProd G H)

/-- The strong product of two connected graphs is connected. -/
protected theorem Connected.strongProd (hG : G.Connected) (hH : H.Connected) :
    (G ⊠ H).Connected :=
  (hG.boxProd hH).mono (boxProd_le_strongProd G H)

/-- The strong product of two complete graphs is the complete graph on the product vertex set. -/
theorem completeGraph_strongProd_completeGraph (V W : Type*) :
    completeGraph V ⊠ completeGraph W = completeGraph (V × W) :=
  top_strongProd_top

end StrongProdBridges

/-! ### 2. Lexicographic Product of Simple Graphs -/

section LexProd

variable {U V V' V'' W W' W'' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {G'' : SimpleGraph V''} {H : SimpleGraph W} {H' : SimpleGraph W'} {H'' : SimpleGraph W''}

/-- The **lexicographic product** `G.lexProd H` (also denoted $G \cdot H$ or $G[H]$) of simple
graphs `G` and `H`: two pairs `(u₁, w₁)` and `(u₂, w₂)` are adjacent iff `G.Adj u₁ u₂`, or
`u₁ = u₂` and `H.Adj w₁ w₂`. -/
def lexProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)
  symm := ⟨fun _ _ h ↦ h.imp G.adj_symm fun ⟨h1, h2⟩ ↦ ⟨h1.symm, H.adj_symm h2⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) fun ⟨_, h2⟩ ↦ H.loopless.irrefl _ h2⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.lexProd`. -/
lemma lexProd_def (G : SimpleGraph V) (H : SimpleGraph W) (x y : V × W) :
    (G.lexProd H).Adj x y = (G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)) := rfl

@[simp, grind =] lemma lexProd_adj {x y : V × W} :
    (G.lexProd H).Adj x y ↔ G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2) := Iff.rfl

/-- Adjacency within a fixed fiber `{u} × W` of `G.lexProd H` coincides with adjacency in `H`. -/
lemma lexProd_adj_same_fst {u : V} {w₁ w₂ : W} :
    (G.lexProd H).Adj (u, w₁) (u, w₂) ↔ H.Adj w₁ w₂ := by
  simp

/-- Adjacency between vertices in distinct fibers of `G.lexProd H` reduces to adjacency in `G`. -/
lemma lexProd_adj_of_ne_fst {x y : V × W} (h : x.1 ≠ y.1) :
    (G.lexProd H).Adj x y ↔ G.Adj x.1 y.1 := by
  simp [h]

/-- Adjacency in `G.lexProd H` is decidable when equality on `V` and factor adjacencies are
decidable. -/
instance instDecidableRelLexProdAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G.lexProd H).Adj := fun x y ↦
  inferInstanceAs <| Decidable (G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2))

/-- Open neighborhood of a vertex `p` in `G.lexProd H`. -/
theorem neighborSet_lexProd (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    (G.lexProd H).neighborSet p =
      G.neighborSet p.1 ×ˢ (Set.univ : Set W) ∪ {p.1} ×ˢ H.neighborSet p.2 := by
  ext ⟨u, w⟩
  simp [mem_neighborSet, eq_comm]

/-- Closed neighborhood of a vertex `p` in `G.lexProd H`. -/
theorem closedNeighborSet_lexProd (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    (G.lexProd H).closedNeighborSet p =
      G.neighborSet p.1 ×ˢ (Set.univ : Set W) ∪ {p.1} ×ˢ H.closedNeighborSet p.2 := by
  ext ⟨u, w⟩
  simp only [mem_closedNeighborSet, Set.mem_union, Set.mem_prod, mem_neighborSet, Set.mem_univ,
    and_true, Set.mem_singleton_iff, lexProd_adj, Prod.ext_iff]
  by_cases hu : u = p.1
  · subst hu; simp
  · simp [hu, Ne.symm hu, G.adj_comm]

/-- Canonical induced graph embedding of the fiber `H` at base vertex `u : V` into `G.lexProd H`. -/
def Embedding.lexProdFiber (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    H ↪g G.lexProd H where
  toFun := Prod.mk u
  inj' := Prod.mk_right_injective u
  map_rel_iff' {_ _} := lexProd_adj_same_fst

@[simp] lemma Embedding.lexProdFiber_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (w : W) : Embedding.lexProdFiber G H u w = (u, w) := rfl

/-- Canonical induced graph embedding of the base graph `G` at fiber coordinate `w : W` into
`G.lexProd H`. -/
def Embedding.lexProdBase (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    G ↪g G.lexProd H where
  toFun u := (u, w)
  inj' := Prod.mk_left_injective w
  map_rel_iff' {_ _} := by simp [Function.Embedding.coeFn_mk]

@[simp] lemma Embedding.lexProdBase_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (w : W) (u : V) : Embedding.lexProdBase G H w u = (u, w) := rfl

/-- Congruence isomorphism `G.lexProd H ≃g G'.lexProd H'` induced by factor isomorphisms. -/
def Iso.lexProdCongr (e₁ : G ≃g G') (e₂ : H ≃g H') : G.lexProd H ≃g G'.lexProd H' where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' {x y} := by
    rcases x with ⟨u₁, w₁⟩; rcases y with ⟨u₂, w₂⟩
    simp [e₁.map_adj_iff, e₂.map_adj_iff]

@[simp] lemma Iso.lexProdCongr_apply (e₁ : G ≃g G') (e₂ : H ≃g H') (p : V × W) :
    Iso.lexProdCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl

@[simp] lemma Iso.lexProdCongr_symm (e₁ : G ≃g G') (e₂ : H ≃g H') :
    (Iso.lexProdCongr e₁ e₂).symm = Iso.lexProdCongr e₁.symm e₂.symm := by
  ext ⟨u, w⟩ <;> rfl

@[simp] lemma Iso.lexProdCongr_refl (G : SimpleGraph V) (H : SimpleGraph W) :
    Iso.lexProdCongr (Iso.refl (G := G)) (Iso.refl (G := H)) = Iso.refl := by
  ext ⟨u, w⟩ <;> rfl

lemma Iso.lexProdCongr_trans (e₁ : G ≃g G') (e₂ : H ≃g H')
    (f₁ : G' ≃g G'') (f₂ : H' ≃g H'') :
    (Iso.lexProdCongr e₁ e₂).trans (Iso.lexProdCongr f₁ f₂) =
      Iso.lexProdCongr (e₁.trans f₁) (e₂.trans f₂) := by
  ext ⟨u, w⟩ <;> rfl

/-- Associativity isomorphism `(G.lexProd H).lexProd I ≃g G.lexProd (H.lexProd I)`. -/
def Iso.lexProdAssoc (G : SimpleGraph V) (H : SimpleGraph W) (I : SimpleGraph U) :
    (G.lexProd H).lexProd I ≃g G.lexProd (H.lexProd I) where
  toEquiv := Equiv.prodAssoc V W U
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨u₁, w₁⟩, z₁⟩; rcases y with ⟨⟨u₂, w₂⟩, z₂⟩
    simp only [Equiv.prodAssoc_apply, lexProd_adj, Prod.ext_iff]
    tauto

@[simp] lemma Iso.lexProdAssoc_apply (G : SimpleGraph V) (H : SimpleGraph W) (I : SimpleGraph U)
    (u : V) (w : W) (z : U) : Iso.lexProdAssoc G H I ((u, w), z) = (u, (w, z)) := rfl

@[simp] lemma Iso.lexProdAssoc_symm_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (I : SimpleGraph U) (u : V) (w : W) (z : U) :
    (Iso.lexProdAssoc G H I).symm (u, (w, z)) = ((u, w), z) := rfl

/-- When the left factor has a unique vertex, `G.lexProd H` is isomorphic to `H`. -/
def lexProdUniqueLeftIso [Unique V] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.lexProd H ≃g H where
  toEquiv := Equiv.uniqueProd W V
  map_rel_iff' {x y} := by
    rcases x with ⟨u₁, w₁⟩; rcases y with ⟨u₂, w₂⟩
    have hu : u₁ = u₂ := Subsingleton.elim u₁ u₂
    subst hu
    simp

@[simp] lemma lexProdUniqueLeftIso_apply [Unique V] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V × W) : lexProdUniqueLeftIso G H p = p.2 := rfl

@[simp] lemma lexProdUniqueLeftIso_symm_apply [Unique V] (G : SimpleGraph V) (H : SimpleGraph W)
    (w : W) : (lexProdUniqueLeftIso G H).symm w = (default, w) := rfl

/-- When the right factor has a unique vertex, `G.lexProd H` is isomorphic to `G`. -/
def lexProdUniqueRightIso [Unique W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.lexProd H ≃g G where
  toEquiv := Equiv.prodUnique V W
  map_rel_iff' {x y} := by
    rcases x with ⟨u₁, w₁⟩; rcases y with ⟨u₂, w₂⟩
    have hw : w₁ = w₂ := Subsingleton.elim w₁ w₂
    subst hw
    simp

@[simp] lemma lexProdUniqueRightIso_apply [Unique W] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V × W) : lexProdUniqueRightIso G H p = p.1 := rfl

@[simp] lemma lexProdUniqueRightIso_symm_apply [Unique W] (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) : (lexProdUniqueRightIso G H).symm u = (u, default) := rfl

/-- The strong product `G ⊠ H` is a spanning subgraph of the lexicographic product
`G.lexProd H`. -/
theorem strongProd_le_lexProd (G : SimpleGraph V) (H : SimpleGraph W) : G ⊠ H ≤ G.lexProd H := by
  intro x y hxy
  rcases strongProd_adj_iff_three_cases.mp hxy with ⟨h1, h2⟩ | ⟨_, h1⟩ | ⟨h1, _⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inl h1

/-- The Cartesian (box) product `G □ H` is a spanning subgraph of `G.lexProd H`. -/
theorem boxProd_le_lexProd (G : SimpleGraph V) (H : SimpleGraph W) : G □ H ≤ G.lexProd H :=
  (boxProd_le_strongProd G H).trans (strongProd_le_lexProd G H)

/-- A vertex `p` is isolated in `G.lexProd H` iff both coordinates `p.1` and `p.2` are isolated
in their respective factors. -/
theorem isIsolated_lexProd_iff {p : V × W} :
    (G.lexProd H).IsIsolated p ↔ G.IsIsolated p.1 ∧ H.IsIsolated p.2 := by
  refine ⟨fun hp ↦ ⟨fun u hu ↦ hp (u, p.2) (Or.inl hu),
      fun w hw ↦ hp (p.1, w) (Or.inr ⟨rfl, hw⟩)⟩,
    fun ⟨h1, h2⟩ q hq ↦ hq.elim (h1 q.1) fun ⟨_, hw⟩ ↦ h2 q.2 hw⟩

/-- The lexicographic product of two preconnected graphs is preconnected. -/
protected theorem Preconnected.lexProd (hG : G.Preconnected) (hH : H.Preconnected) :
    (G.lexProd H).Preconnected :=
  (hG.boxProd hH).mono (boxProd_le_lexProd G H)

/-- The lexicographic product of two connected graphs is connected. -/
protected theorem Connected.lexProd (hG : G.Connected) (hH : H.Connected) :
    (G.lexProd H).Connected :=
  (hG.boxProd hH).mono (boxProd_le_lexProd G H)

/-- If `G` is connected on a nontrivial vertex type and `W` is nonempty, then `G.lexProd H` is
connected for every graph `H` on `W` (even when `H` is disconnected or edgeless). -/
protected theorem Connected.lexProd_of_nontrivial [Nontrivial V] [Nonempty W]
    (hG : G.Connected) (H : SimpleGraph W) : (G.lexProd H).Connected := by
  have hne : Nonempty (V × W) := ⟨⟨hG.nonempty.some, ‹Nonempty W›.some⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hbase : (G.lexProd H).Reachable (x.1, x.2) (y.1, x.2) := by
    obtain ⟨p⟩ := hG.preconnected x.1 y.1
    exact ⟨p.map (Embedding.lexProdBase G H x.2).toHom⟩
  have hfiber : (G.lexProd H).Reachable (y.1, x.2) (y.1, y.2) := by
    obtain ⟨v, hv⟩ := exists_ne y.1
    obtain ⟨p⟩ := hG.preconnected y.1 v
    cases p with
    | nil => exact absurd rfl hv
    | @cons _ u _ hadj _ =>
      have h1 : (G.lexProd H).Adj (y.1, x.2) (u, x.2) := Or.inl hadj
      have h2 : (G.lexProd H).Adj (u, x.2) (y.1, y.2) := Or.inl hadj.symm
      exact h1.reachable.trans h2.reachable
  exact hbase.trans hfiber

/-- Complementation distributes over the lexicographic product:
`(G.lexProd H)ᶜ = Gᶜ.lexProd Hᶜ`. -/
theorem compl_lexProd (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.lexProd H)ᶜ = Gᶜ.lexProd Hᶜ := by
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  simp only [compl_adj, lexProd_adj, ne_eq, Prod.mk.injEq]
  by_cases hu : u₁ = u₂
  · subst hu; simp
  · simp [hu]

/-- The lexicographic product of two complete graphs is complete. -/
@[simp] theorem top_lexProd_top : (⊤ : SimpleGraph V).lexProd (⊤ : SimpleGraph W) = ⊤ := by
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  simp only [lexProd_adj, top_adj, ne_eq, Prod.mk.injEq]
  by_cases hu : u₁ = u₂ <;> simp [hu]

/-- The lexicographic product of two complete graphs is the complete graph on the product vertex
set. -/
theorem completeGraph_lexProd_completeGraph (V W : Type*) :
    (completeGraph V).lexProd (completeGraph W) = completeGraph (V × W) :=
  top_lexProd_top

/-- The lexicographic product of two edgeless graphs is edgeless. -/
@[simp] theorem bot_lexProd_bot : (⊥ : SimpleGraph V).lexProd (⊥ : SimpleGraph W) = ⊥ := by
  ext x y; simp

/-- Lifting a module `M` of `H` into any fiber `{u} ×ˢ M` yields a module of `G.lexProd H`. -/
theorem isModule_lexProd_fiber_of_isModule {u : V} {M : Set W} (hM : H.IsModule M) :
    (G.lexProd H).IsModule ({u} ×ˢ M) := by
  rintro ⟨v, z⟩ hx ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ ⟨hu₁, hw₁⟩ ⟨hu₂, hw₂⟩
  have h1 : u₁ = u := hu₁
  have h2 : u₂ = u := hu₂
  subst u₁; subst u₂
  by_cases hvu : v = u
  · subst hvu
    have hz : z ∉ M := fun hzM ↦ hx ⟨rfl, hzM⟩
    simpa only [lexProd_adj_same_fst] using hM hz hw₁ hw₂
  · simp [hvu]

/-- A fiber subset `{u} ×ˢ M` is a module of `G.lexProd H` if and only if `M` is a module of `H`. -/
theorem isModule_lexProd_fiber_iff {u : V} {M : Set W} :
    (G.lexProd H).IsModule ({u} ×ˢ M) ↔ H.IsModule M := by
  refine ⟨fun hM z hz w₁ w₂ hw₁ hw₂ ↦ ?_, isModule_lexProd_fiber_of_isModule⟩
  have hxz : (u, z) ∉ ({u} ×ˢ M : Set (V × W)) := fun h ↦ hz h.2
  have hu₁ : (u, w₁) ∈ ({u} ×ˢ M : Set (V × W)) := ⟨rfl, hw₁⟩
  have hu₂ : (u, w₂) ∈ ({u} ×ˢ M : Set (V × W)) := ⟨rfl, hw₂⟩
  simpa only [lexProd_adj_same_fst] using hM hxz hu₁ hu₂

/-- Every full fiber `{u} ×ˢ Set.univ` is a module of `G.lexProd H`. -/
theorem isModule_lexProd_fiber (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    (G.lexProd H).IsModule ({u} ×ˢ (Set.univ : Set W)) :=
  isModule_lexProd_fiber_of_isModule (isModule_univ H)

/-- A pair `{(u, w₁), (u, w₂)}` in the same fiber is a module of `G.lexProd H` iff `{w₁, w₂}` is
a module of `H`. -/
theorem isModule_lexProd_pair_same_fst_iff {u : V} {w₁ w₂ : W} :
    (G.lexProd H).IsModule ({(u, w₁), (u, w₂)} : Set (V × W)) ↔ H.IsModule ({w₁, w₂} : Set W) := by
  have hset : ({(u, w₁), (u, w₂)} : Set (V × W)) = {u} ×ˢ {w₁, w₂} := by
    ext ⟨v, w⟩; simp [and_or_left]
  rw [hset, isModule_lexProd_fiber_iff]

/-- Characterization of cross-fiber `2`-element modules in `G.lexProd H`: for `u₁ ≠ u₂`, the pair
`{(u₁, w₁), (u₂, w₂)}` is a module of `G.lexProd H` iff `{u₁, u₂}` is a module of `G` and every
other vertex in `H` agrees with `G.Adj u₁ u₂` in its adjacency to both `w₁` and `w₂`. -/
theorem isModule_lexProd_pair_ne_fst_iff {u₁ u₂ : V} (hu : u₁ ≠ u₂) {w₁ w₂ : W} :
    (G.lexProd H).IsModule ({(u₁, w₁), (u₂, w₂)} : Set (V × W)) ↔
      G.IsModule ({u₁, u₂} : Set V) ∧
      (∀ w : W, w ≠ w₁ → (H.Adj w₁ w ↔ G.Adj u₁ u₂)) ∧
      (∀ w : W, w ≠ w₂ → (H.Adj w₂ w ↔ G.Adj u₁ u₂)) := by
  have hmem₁ : (u₁, w₁) ∈ ({(u₁, w₁), (u₂, w₂)} : Set (V × W)) := by simp
  have hmem₂ : (u₂, w₂) ∈ ({(u₁, w₁), (u₂, w₂)} : Set (V × W)) := by simp
  refine ⟨fun hM ↦ ⟨?_, ?_, ?_⟩, fun ⟨hG, hw₁, hw₂⟩ ↦ ?_⟩
  · intro x hx a b ha hb
    have hx₁ : x ≠ u₁ := fun h ↦ hx (by simp [h])
    have hx₂ : x ≠ u₂ := fun h ↦ hx (by simp [h])
    have hpair : G.Adj x u₁ ↔ G.Adj x u₂ := by
      have hmem : (x, w₁) ∉ ({(u₁, w₁), (u₂, w₂)} : Set (V × W)) := by simp [hx₁, hx₂]
      simpa [hx₁, hx₂] using hM hmem hmem₁ hmem₂
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Iff.rfl
    · exact hpair
    · exact hpair.symm
    · exact Iff.rfl
  · intro w hw
    have hmem : (u₁, w) ∉ ({(u₁, w₁), (u₂, w₂)} : Set (V × W)) := by simp [hw, hu]
    simpa [hu, H.adj_comm] using hM hmem hmem₁ hmem₂
  · intro w hw
    have hmem : (u₂, w) ∉ ({(u₁, w₁), (u₂, w₂)} : Set (V × W)) := by simp [hw, hu.symm]
    simpa [hu.symm, H.adj_comm, G.adj_comm] using hM hmem hmem₂ hmem₁
  · rintro ⟨v, z⟩ hx p q hp hq
    have hpair : (G.lexProd H).Adj (v, z) (u₁, w₁) ↔ (G.lexProd H).Adj (v, z) (u₂, w₂) := by
      by_cases hv₁ : v = u₁
      · subst hv₁
        have hz : z ≠ w₁ := fun h ↦ hx (by simp [h])
        simpa [hu, H.adj_comm] using hw₁ z hz
      · by_cases hv₂ : v = u₂
        · subst hv₂
          have hz : z ≠ w₂ := fun h ↦ hx (by simp [h])
          simpa [hu.symm, H.adj_comm, G.adj_comm] using (hw₂ z hz).symm
        · have hv : v ∉ ({u₁, u₂} : Set V) := by simp [hv₁, hv₂]
          simpa [hv₁, hv₂] using hG hv (by simp) (by simp)
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact Iff.rfl
    · exact hpair
    · exact hpair.symm
    · exact Iff.rfl

/-- Positive adjacency witness for `SimpleGraph.lexProd` on nontrivial factors (`Fin 2`). -/
theorem exists_lexProd_adj_nontrivial :
    ∃ x y : Fin 2 × Fin 2, ((pathGraph 2).lexProd (⊥ : SimpleGraph (Fin 2))).Adj x y :=
  ⟨(0, 0), (1, 1), Or.inl (by decide)⟩

/-- Negative adjacency witness for `SimpleGraph.lexProd` on nontrivial factors (`Fin 2`): distinct
vertices within an edgeless fiber are non-adjacent. -/
theorem exists_not_lexProd_adj_nontrivial :
    ∃ x y : Fin 2 × Fin 2, x ≠ y ∧ ¬ ((pathGraph 2).lexProd (⊥ : SimpleGraph (Fin 2))).Adj x y :=
  ⟨(0, 0), (0, 1), by decide, by simp⟩

end LexProd

/-! ### 3. Frucht--Harary Corona of Simple Graphs -/

section Corona

variable {V V' V'' W W' W'' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {G'' : SimpleGraph V''} {H : SimpleGraph W} {H' : SimpleGraph W'} {H'' : SimpleGraph W''}

/-- The **Frucht--Harary corona** `G.corona H` (denoted $G \circ H$) of simple graphs `G` and `H`
on `V ⊕ (V × W)`: one base copy of `G` on `Sum.inl '' Set.univ` and one fiber copy of `H` on
`{u} × W` for each `u : V`, joining `Sum.inl u` to every `Sum.inr (u, w)`. -/
def corona (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ (V × W)) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr p => u = p.1
    | .inr p, .inl v => p.1 = v
    | .inr p, .inr q => p.1 = q.1 ∧ H.Adj p.2 q.2
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inl _, .inr _ => Eq.symm
    | .inr _, .inl _ => Eq.symm
    | .inr _, .inr _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, H.adj_symm h2⟩
  loopless.irrefl
    | .inl u => G.loopless.irrefl u
    | .inr p => fun ⟨_, hw⟩ ↦ H.loopless.irrefl p.2 hw

/-- Definitional unfolding of adjacency in `SimpleGraph.corona`. -/
lemma corona_def (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.corona H).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr p => u = p.1
      | .inr p, .inl v => p.1 = v
      | .inr p, .inr q => p.1 = q.1 ∧ H.Adj p.2 q.2 := rfl

@[simp, grind =] lemma corona_adj_inl_inl {u v : V} :
    (G.corona H).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =] lemma corona_adj_inl_inr {u : V} {p : V × W} :
    (G.corona H).Adj (Sum.inl u) (Sum.inr p) ↔ u = p.1 := Iff.rfl

@[simp, grind =] lemma corona_adj_inr_inl {p : V × W} {v : V} :
    (G.corona H).Adj (Sum.inr p) (Sum.inl v) ↔ p.1 = v := Iff.rfl

@[simp, grind =] lemma corona_adj_inr_inr {p q : V × W} :
    (G.corona H).Adj (Sum.inr p) (Sum.inr q) ↔ p.1 = q.1 ∧ H.Adj p.2 q.2 := Iff.rfl

/-- Adjacency in `G.corona H` is decidable when equality on `V` and factor adjacencies are
decidable. -/
instance instDecidableRelCoronaAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G.corona H).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inl u, .inr p => ‹DecidableEq V› u p.1
  | .inr p, .inl v => ‹DecidableEq V› p.1 v
  | .inr p, .inr q => inferInstanceAs <| Decidable (p.1 = q.1 ∧ H.Adj p.2 q.2)

/-- Canonical induced graph embedding of the base graph `G` into `G.corona H`. -/
def Embedding.coronaInl (G : SimpleGraph V) (H : SimpleGraph W) : G ↪g G.corona H where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp] lemma Embedding.coronaInl_apply (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    Embedding.coronaInl G H u = Sum.inl u := rfl

/-- Canonical induced graph embedding of the fiber copy of `H` attached to `u : V` into
`G.corona H`. -/
def Embedding.coronaFiber (G : SimpleGraph V) (H : SimpleGraph W) (u : V) : H ↪g G.corona H where
  toFun := Sum.inr ∘ Prod.mk u
  inj' := Sum.inr_injective.comp (Prod.mk_right_injective u)
  map_rel_iff' {_ _} := by simp [Function.Embedding.coeFn_mk]

@[simp] lemma Embedding.coronaFiber_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (w : W) : Embedding.coronaFiber G H u w = Sum.inr (u, w) := rfl

/-- Congruence isomorphism `G.corona H ≃g G'.corona H'` induced by factor isomorphisms. -/
def Iso.coronaCongr (e₁ : G ≃g G') (e₂ : H ≃g H') : G.corona H ≃g G'.corona H' where
  toEquiv := e₁.toEquiv.sumCongr (e₁.toEquiv.prodCongr e₂.toEquiv)
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, w⟩ <;> rcases y with v | ⟨v, z⟩ <;>
      simp [e₁.map_adj_iff, e₂.map_adj_iff]

@[simp] lemma Iso.coronaCongr_apply_inl (e₁ : G ≃g G') (e₂ : H ≃g H') (u : V) :
    Iso.coronaCongr e₁ e₂ (Sum.inl u) = Sum.inl (e₁ u) := rfl

@[simp] lemma Iso.coronaCongr_apply_inr (e₁ : G ≃g G') (e₂ : H ≃g H') (p : V × W) :
    Iso.coronaCongr e₁ e₂ (Sum.inr p) = Sum.inr (e₁ p.1, e₂ p.2) := rfl

@[simp] lemma Iso.coronaCongr_symm (e₁ : G ≃g G') (e₂ : H ≃g H') :
    (Iso.coronaCongr e₁ e₂).symm = Iso.coronaCongr e₁.symm e₂.symm := by
  ext (u | ⟨u, w⟩) <;> rfl

@[simp] lemma Iso.coronaCongr_refl (G : SimpleGraph V) (H : SimpleGraph W) :
    Iso.coronaCongr (Iso.refl (G := G)) (Iso.refl (G := H)) = Iso.refl := by
  ext (u | ⟨u, w⟩) <;> rfl

lemma Iso.coronaCongr_trans (e₁ : G ≃g G') (e₂ : H ≃g H')
    (f₁ : G' ≃g G'') (f₂ : H' ≃g H'') :
    (Iso.coronaCongr e₁ e₂).trans (Iso.coronaCongr f₁ f₂) =
      Iso.coronaCongr (e₁.trans f₁) (e₂.trans f₂) := by
  ext (u | ⟨u, w⟩) <;> rfl

/-- Open neighborhood of a base vertex `Sum.inl u` in `G.corona H`. -/
theorem neighborSet_corona_inl (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    (G.corona H).neighborSet (Sum.inl u) =
      Sum.inl '' G.neighborSet u ∪ Sum.inr '' ({u} ×ˢ (Set.univ : Set W)) := by
  ext (v | ⟨v, w⟩) <;> simp [mem_neighborSet, eq_comm]

/-- Open neighborhood of a fiber vertex `Sum.inr p` in `G.corona H`. -/
theorem neighborSet_corona_inr (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    (G.corona H).neighborSet (Sum.inr p) =
      insert (Sum.inl p.1) (Sum.inr '' ({p.1} ×ˢ H.neighborSet p.2)) := by
  ext (v | ⟨v, w⟩) <;> simp [mem_neighborSet, eq_comm]

/-- When `W` is nonempty, no vertex of `G.corona H` is isolated. -/
theorem not_isIsolated_corona_of_nonempty [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    (x : V ⊕ (V × W)) : ¬ (G.corona H).IsIsolated x := by
  rcases x with u | ⟨u, w⟩
  · obtain ⟨w⟩ := ‹Nonempty W›
    exact fun h ↦ h (Sum.inr (u, w)) rfl
  · exact fun h ↦ h (Sum.inl u) rfl

/-- The corona `G.corona H` of a preconnected graph `G` with any graph `H` is preconnected. -/
protected theorem Preconnected.corona (hG : G.Preconnected) (H : SimpleGraph W) :
    (G.corona H).Preconnected := by
  have hbase : ∀ u v : V, (G.corona H).Reachable (Sum.inl u) (Sum.inl v) := fun u v ↦ by
    obtain ⟨p⟩ := hG u v
    exact ⟨p.map (Embedding.coronaInl G H).toHom⟩
  rintro (u | ⟨u, w⟩) (v | ⟨v, z⟩)
  · exact hbase u v
  · exact (hbase u v).trans (Adj.reachable (corona_adj_inl_inr.mpr rfl))
  · exact (Adj.reachable (corona_adj_inr_inl.mpr rfl)).trans (hbase u v)
  · exact ((Adj.reachable (corona_adj_inr_inl.mpr rfl)).trans (hbase u v)).trans
      (Adj.reachable (corona_adj_inl_inr.mpr rfl))

/-- The corona `G.corona H` of a connected graph `G` with any graph `H` is connected. -/
protected theorem Connected.corona (hG : G.Connected) (H : SimpleGraph W) :
    (G.corona H).Connected := by
  have : Nonempty (V ⊕ (V × W)) := ⟨Sum.inl hG.nonempty.some⟩
  exact ⟨hG.preconnected.corona H⟩

/-- The **corona lift** of a base vertex subset `S : Set V` into `V ⊕ (V × W)`, consisting of
every base vertex `Sum.inl u` with `u ∈ S` together with all fiber vertices `Sum.inr (u, w)`
attached to vertices `u ∈ S`. -/
def coronaLiftSet (W : Type*) (S : Set V) : Set (V ⊕ (V × W)) :=
  {x | match x with | .inl u => u ∈ S | .inr p => p.1 ∈ S}

/-- Definitional unfolding of `SimpleGraph.coronaLiftSet`. -/
lemma coronaLiftSet_def (W : Type*) (S : Set V) :
    coronaLiftSet W S = {x | match x with | .inl u => u ∈ S | .inr p => p.1 ∈ S} := rfl

@[simp, grind =] lemma mem_coronaLiftSet_inl (W : Type*) {S : Set V} {u : V} :
    Sum.inl u ∈ coronaLiftSet W S ↔ u ∈ S := Iff.rfl

@[simp, grind =] lemma mem_coronaLiftSet_inr (W : Type*) {S : Set V} {p : V × W} :
    Sum.inr p ∈ coronaLiftSet W S ↔ p.1 ∈ S := Iff.rfl

/-- Decomposition of `SimpleGraph.coronaLiftSet` into base and fiber images. -/
theorem coronaLiftSet_eq (W : Type*) (S : Set V) :
    coronaLiftSet W S = Sum.inl '' S ∪ Sum.inr '' (S ×ˢ (Set.univ : Set W)) := by
  ext (u | ⟨u, w⟩) <;> simp

/-- Cardinality of `SimpleGraph.coronaLiftSet W S` for a finite fiber type `W`. -/
theorem ncard_coronaLiftSet [Finite W] (S : Set V) :
    (coronaLiftSet W S).ncard = S.ncard * (Nat.card W + 1) := by
  rw [coronaLiftSet_eq]
  by_cases hS : S.Finite
  · have hdisj : Disjoint (Sum.inl '' S : Set (V ⊕ (V × W)))
        (Sum.inr '' (S ×ˢ (Set.univ : Set W))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    have hfin1 : (Sum.inl '' S : Set (V ⊕ (V × W))).Finite := hS.image _
    have hfin2 : (Sum.inr '' (S ×ˢ (Set.univ : Set W)) : Set (V ⊕ (V × W))).Finite :=
      (hS.prod Set.finite_univ).image _
    rw [Set.ncard_union_eq hdisj hfin1 hfin2, Set.ncard_image_of_injective S Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_prod, Set.ncard_univ]
    ring
  · have hinf : (Sum.inl '' S ∪ Sum.inr '' (S ×ˢ (Set.univ : Set W)) :
        Set (V ⊕ (V × W))).Infinite :=
      ((Set.infinite_image_iff Sum.inl_injective.injOn).mpr hS).mono Set.subset_union_left
    rw [hinf.ncard, Set.Infinite.ncard hS, zero_mul]

/-- A subset inside a single fiber `{u} × W` is a module of `G.corona H` iff its coordinate
projection is a module of `H`. -/
theorem isModule_corona_fiber_iff {u : V} {M : Set W} :
    (G.corona H).IsModule ((fun w ↦ Sum.inr (u, w)) '' M) ↔ H.IsModule M := by
  refine ⟨fun hM z hz w₁ w₂ hw₁ hw₂ ↦ ?_, fun hM x hx p q hp hq ↦ ?_⟩
  · have hxz : Sum.inr (u, z) ∉ ((fun w ↦ Sum.inr (u, w)) '' M : Set (V ⊕ (V × W))) := by
      rintro ⟨w, hw, heq⟩
      exact hz ((Prod.mk.inj (Sum.inr.inj heq)).2 ▸ hw)
    have h1 : Sum.inr (u, w₁) ∈ ((fun w ↦ Sum.inr (u, w)) '' M : Set (V ⊕ (V × W))) :=
      ⟨w₁, hw₁, rfl⟩
    have h2 : Sum.inr (u, w₂) ∈ ((fun w ↦ Sum.inr (u, w)) '' M : Set (V ⊕ (V × W))) :=
      ⟨w₂, hw₂, rfl⟩
    simpa using hM hxz h1 h2
  · obtain ⟨w₁, hw₁, rfl⟩ := hp
    obtain ⟨w₂, hw₂, rfl⟩ := hq
    rcases x with v | ⟨v, z⟩
    · simp
    · by_cases hvu : v = u
      · subst hvu
        have hz : z ∉ M := fun hzM ↦ hx ⟨z, hzM, rfl⟩
        simpa using hM hz hw₁ hw₂
      · simp [hvu]

/-- A pair `{Sum.inr (u, w₁), Sum.inr (u, w₂)}` in the same fiber is a module of `G.corona H` iff
`{w₁, w₂}` is a module of `H`. -/
theorem isModule_corona_pair_inr_iff {u : V} {w₁ w₂ : W} :
    (G.corona H).IsModule ({Sum.inr (u, w₁), Sum.inr (u, w₂)} : Set (V ⊕ (V × W))) ↔
      H.IsModule ({w₁, w₂} : Set W) := by
  have hset : ({Sum.inr (u, w₁), Sum.inr (u, w₂)} : Set (V ⊕ (V × W))) =
      (fun w ↦ Sum.inr (u, w)) '' ({w₁, w₂} : Set W) := by
    rw [Set.image_pair]
  rw [hset, isModule_corona_fiber_iff]

private lemma not_isModule_corona_pair_inl_inr {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ u : V, ¬ G.IsIsolated u) (u v : V) (w : W) :
    ¬ (G.corona H).IsModule ({Sum.inl u, Sum.inr (v, w)} : Set (V ⊕ (V × W))) := by
  intro hM
  have hmem₁ : (Sum.inl u : V ⊕ (V × W)) ∈ ({Sum.inl u, Sum.inr (v, w)} : Set _) := by simp
  have hmem₂ : (Sum.inr (v, w) : V ⊕ (V × W)) ∈ ({Sum.inl u, Sum.inr (v, w)} : Set _) := by simp
  by_cases huv : u = v
  · subst huv
    have hex : ∃ u' : V, G.Adj u u' := by
      by_contra hall; push Not at hall; exact hG u hall
    obtain ⟨u', hu'⟩ := hex
    have hne : u' ≠ u := (G.ne_of_adj hu').symm
    have hx : (Sum.inl u' : V ⊕ (V × W)) ∉ ({Sum.inl u, Sum.inr (u, w)} : Set _) := by simp [hne]
    have hiff := hM hx hmem₁ hmem₂
    simp only [corona_adj_inl_inl, corona_adj_inl_inr, hne, iff_false] at hiff
    exact hiff hu'.symm
  · have hx : (Sum.inr (u, w) : V ⊕ (V × W)) ∉ ({Sum.inl u, Sum.inr (v, w)} : Set _) := by
      simp [huv]
    have hiff := hM hx hmem₁ hmem₂
    simp [huv] at hiff

/-- When `V` and `W` are nonempty and `G` has no isolated vertices, the corona `G.corona H` admits
a `2`-element module if and only if `H` admits a `2`-element module. -/
theorem exists_isModule_ncard_two_corona_iff [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : ∀ u : V, ¬ G.IsIsolated u) :
    (∃ M : Set (V ⊕ (V × W)), (G.corona H).IsModule M ∧ M.ncard = 2) ↔
      (∃ M : Set W, H.IsModule M ∧ M.ncard = 2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨M, hM, hcard⟩
    obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hcard
    rcases x with u | ⟨u, w₁⟩ <;> rcases y with v | ⟨v, w₂⟩
    · have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
      obtain ⟨w⟩ := ‹Nonempty W›
      have hx : (Sum.inr (u, w) : V ⊕ (V × W)) ∉ ({Sum.inl u, Sum.inl v} : Set _) := by simp
      have h1 : (Sum.inl u : V ⊕ (V × W)) ∈ ({Sum.inl u, Sum.inl v} : Set _) := by simp
      have h2 : (Sum.inl v : V ⊕ (V × W)) ∈ ({Sum.inl u, Sum.inl v} : Set _) := by simp
      have hiff := hM hx h1 h2
      simp [huv] at hiff
    · exact (not_isModule_corona_pair_inl_inr hG u v w₂ hM).elim
    · rw [Set.pair_comm] at hM
      exact (not_isModule_corona_pair_inl_inr hG v u w₁ hM).elim
    · by_cases huv : u = v
      · subst huv
        have hw : w₁ ≠ w₂ := fun h ↦ hxy (by rw [h])
        exact ⟨{w₁, w₂}, isModule_corona_pair_inr_iff.mp hM, Set.ncard_pair hw⟩
      · have hx : (Sum.inl u : V ⊕ (V × W)) ∉ ({Sum.inr (u, w₁), Sum.inr (v, w₂)} : Set _) := by
          simp
        have h1 : (Sum.inr (u, w₁) : V ⊕ (V × W)) ∈ ({Sum.inr (u, w₁), Sum.inr (v, w₂)} : Set _) :=
          by simp
        have h2 : (Sum.inr (v, w₂) : V ⊕ (V × W)) ∈ ({Sum.inr (u, w₁), Sum.inr (v, w₂)} : Set _) :=
          by simp
        have hiff := hM hx h1 h2
        simp [huv] at hiff
  · rintro ⟨M, hM, hcard⟩
    obtain ⟨u⟩ := ‹Nonempty V›
    have hinj : Function.Injective (fun w : W ↦ (Sum.inr (u, w) : V ⊕ (V × W))) :=
      fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
    exact ⟨(fun w ↦ Sum.inr (u, w)) '' M, isModule_corona_fiber_iff.mpr hM,
      by rw [Set.ncard_image_of_injective M hinj, hcard]⟩

/-- Positive adjacency witness for `SimpleGraph.corona` on nontrivial factors (`Fin 2`). -/
theorem exists_corona_adj_nontrivial :
    ∃ x y : Fin 2 ⊕ (Fin 2 × Fin 2),
      ((pathGraph 2).corona (⊥ : SimpleGraph (Fin 2))).Adj x y :=
  ⟨Sum.inl 0, Sum.inr (0, 0), rfl⟩

/-- Negative adjacency witness for `SimpleGraph.corona` on nontrivial factors (`Fin 2`): a base
vertex is not adjacent to a vertex in another base vertex's fiber. -/
theorem exists_not_corona_adj_nontrivial :
    ∃ x y : Fin 2 ⊕ (Fin 2 × Fin 2),
      x ≠ y ∧ ¬ ((pathGraph 2).corona (⊥ : SimpleGraph (Fin 2))).Adj x y :=
  ⟨Sum.inl 0, Sum.inr (1, 0), by decide, by simp⟩

end Corona

/-! ### 4. Wheel Graphs -/

section WheelGraph

/-- The **wheel graph** `wheelGraph n` on `Option (Fin n)` (`n + 1` vertices): a central hub
`none` joined to every rim vertex `some i`, with rim vertices forming `cycleGraph n`. -/
def wheelGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => (cycleGraph n).Adj i j
  symm.symm
    | none, none => id
    | none, some _ => id
    | some _, none => id
    | some _, some _ => (cycleGraph n).adj_symm
  loopless.irrefl
    | none => id
    | some i => (cycleGraph n).loopless.irrefl i

/-- Definitional unfolding of adjacency in `SimpleGraph.wheelGraph`. -/
lemma wheelGraph_def (n : ℕ) :
    (wheelGraph n).Adj = fun x y ↦ match x, y with
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some i, some j => (cycleGraph n).Adj i j := rfl

@[simp, grind .] lemma wheelGraph_adj_none_some (n : ℕ) (i : Fin n) :
    (wheelGraph n).Adj none (some i) := trivial

@[simp, grind .] lemma wheelGraph_adj_some_none (n : ℕ) (i : Fin n) :
    (wheelGraph n).Adj (some i) none := trivial

@[simp, grind =] lemma wheelGraph_adj_some_some (n : ℕ) (i j : Fin n) :
    (wheelGraph n).Adj (some i) (some j) ↔ (cycleGraph n).Adj i j := Iff.rfl

/-- The hub `none` is not adjacent to itself in `wheelGraph n`. -/
lemma wheelGraph_adj_none_none (n : ℕ) : ¬ (wheelGraph n).Adj none none := id

/-- Adjacency in `wheelGraph n` is decidable. -/
instance instDecidableRelWheelGraphAdj (n : ℕ) : DecidableRel (wheelGraph n).Adj
  | none, none => isFalse id
  | none, some _ => isTrue trivial
  | some _, none => isTrue trivial
  | some i, some j => inferInstanceAs <| Decidable ((cycleGraph n).Adj i j)

/-- Canonical induced graph embedding of the rim cycle `cycleGraph n` into `wheelGraph n`. -/
def Embedding.wheelGraphRim (n : ℕ) : cycleGraph n ↪g wheelGraph n where
  toFun := some
  inj' := Option.some_injective _
  map_rel_iff' := Iff.rfl

@[simp] lemma Embedding.wheelGraphRim_apply (n : ℕ) (i : Fin n) :
    Embedding.wheelGraphRim n i = some i := rfl

/-- Every wheel graph `wheelGraph n` is connected. -/
theorem connected_wheelGraph (n : ℕ) : (wheelGraph n).Connected := by
  have hnone : ∀ x : Option (Fin n), (wheelGraph n).Reachable x none := fun x ↦ by
    cases x with
    | none => exact Reachable.refl none
    | some i => exact Adj.reachable (wheelGraph_adj_some_none n i)
  exact ⟨fun x y ↦ (hnone x).trans (hnone y).symm⟩

/-- For `1 ≤ n`, no vertex of `wheelGraph n` is isolated. -/
theorem not_isIsolated_wheelGraph {n : ℕ} (hn : 1 ≤ n) (x : Option (Fin n)) :
    ¬ (wheelGraph n).IsIsolated x := by
  cases x with
  | none => exact fun h ↦ h (some ⟨0, by omega⟩) (wheelGraph_adj_none_some n _)
  | some i => exact fun h ↦ h none (wheelGraph_adj_some_none n i)

/-- The wheel graph `wheelGraph n` is complete if and only if `n ≤ 3`. -/
theorem wheelGraph_eq_top_iff {n : ℕ} : wheelGraph n = ⊤ ↔ n ≤ 3 := by
  rw [← cycleGraph_eq_top_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    have := congrArg (fun G : SimpleGraph (Option (Fin n)) ↦ G.Adj (some i) (some j)) h
    simpa using this
  · ext (i | i) (j | j) <;> simp [h]

/-- The wheel graph `wheelGraph 3` equals the complete graph `⊤` on `Option (Fin 3)`. -/
theorem wheelGraph_three_eq_top : wheelGraph 3 = ⊤ :=
  wheelGraph_eq_top_iff.mpr (by decide)

/-- Explicit isomorphism identifying `wheelGraph 3` with the complete graph `⊤` on
`Option (Fin 3)`. -/
def wheelGraphThreeIsoTop : wheelGraph 3 ≃g (⊤ : SimpleGraph (Option (Fin 3))) where
  toEquiv := Equiv.refl _
  map_rel_iff' {x y} := by rw [wheelGraph_three_eq_top]; rfl

@[simp] lemma wheelGraphThreeIsoTop_apply (x : Option (Fin 3)) :
    wheelGraphThreeIsoTop x = x := rfl

@[simp] lemma wheelGraphThreeIsoTop_symm_apply (x : Option (Fin 3)) :
    wheelGraphThreeIsoTop.symm x = x := rfl

/-- Explicit isomorphism `wheelGraph 3 ≃g (⊤ : SimpleGraph (Fin 4))`, sending the hub `none` to
`0` and each rim vertex `some i` to `i.succ`. -/
def wheelGraphThreeIsoFinFour : wheelGraph 3 ≃g (⊤ : SimpleGraph (Fin 4)) where
  toFun
    | none => 0
    | some i => i.succ
  invFun i := Fin.cases none some i
  left_inv x := by cases x <;> simp
  right_inv i := by refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_rel_iff' {x y} := by
    rw [wheelGraph_three_eq_top]
    cases x <;> cases y <;> simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

@[simp] lemma wheelGraphThreeIsoFinFour_apply_none :
    wheelGraphThreeIsoFinFour none = 0 := rfl

@[simp] lemma wheelGraphThreeIsoFinFour_apply_some (i : Fin 3) :
    wheelGraphThreeIsoFinFour (some i) = i.succ := rfl

@[simp] lemma wheelGraphThreeIsoFinFour_symm_apply_zero :
    wheelGraphThreeIsoFinFour.symm 0 = none := rfl

@[simp] lemma wheelGraphThreeIsoFinFour_symm_apply_succ (i : Fin 3) :
    wheelGraphThreeIsoFinFour.symm i.succ = some i := rfl

/-- The opposite rim vertices `{some 0, some 2}` form a `2`-element module of `wheelGraph 4`. -/
theorem isModule_wheelGraph_four_pair :
    (wheelGraph 4).IsModule ({some 0, some 2} : Set (Option (Fin 4))) := by
  intro x hx u v hu hv
  cases x with
  | none => rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
  | some i =>
    have hi : i ∉ ({0, 2} : Set (Fin 4)) := fun h ↦ hx (by simpa using h)
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Iff.rfl
    · simpa only [wheelGraph_adj_some_some] using
        isModule_cycleGraph_four_pair hi (by simp) (by simp)
    · simpa only [wheelGraph_adj_some_some] using
        isModule_cycleGraph_four_pair hi (by simp) (by simp)
    · exact Iff.rfl

/-- Positive adjacency witness for `SimpleGraph.wheelGraph` on the nontrivial graph
`wheelGraph 4`. -/
theorem exists_wheelGraph_adj_nontrivial :
    ∃ x y : Option (Fin 4), (wheelGraph 4).Adj x y :=
  ⟨none, some 0, wheelGraph_adj_none_some 4 0⟩

/-- Negative adjacency witness for `SimpleGraph.wheelGraph` on the nontrivial graph
`wheelGraph 4`: opposite rim vertices `some 0` and `some 2` are distinct and non-adjacent. -/
theorem exists_not_wheelGraph_adj_nontrivial :
    ∃ x y : Option (Fin 4), x ≠ y ∧ ¬ (wheelGraph 4).Adj x y :=
  ⟨some 0, some 2, by decide, by decide⟩

end WheelGraph

end SimpleGraph
