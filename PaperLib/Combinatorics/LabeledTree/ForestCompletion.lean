module

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTreeAssociation
public import PaperLib.Combinatorics.LabeledTree.Cayley

/-!
# Forest Completion Counts and Spanning-Tree Containment Probabilities

This module establishes Moon's exact forest-completion enumeration theorem on `SimpleGraph V` and
deduces the exact containment probability of any spanning forest in a uniform spanning tree of the
complete graph `K_V = (⊤ : SimpleGraph V)` under standard Lean axioms:

1. **Forest component-count and maximality identities**: every connected component `c` of an
   acyclic graph `F : SimpleGraph V` induces a tree (`SimpleGraph.IsAcyclic.isTree_induce_supp` and
   `SimpleGraph.IsAcyclic.isTree_connectedComponent`), finite acyclic graphs satisfy
   `F.edgeFinset.card + Fintype.card F.ConnectedComponent = Fintype.card V`
   (`SimpleGraph.IsAcyclic.card_edgeFinset_add_card_connectedComponent`), trees admit a unique
   tree completion (`SimpleGraph.IsTree.natCard_isTree_le`), and non-acyclic graphs admit `0` tree
   completions (`SimpleGraph.not_isAcyclic_natCard_isTree_le_eq_zero`).
2. **Component contraction and cross-edge fiber bijection**: `SimpleGraph.contractComponents F T`
   contracts the connected components of `F` inside a supergraph `T`. When `F ≤ T` and `T` is a
   tree, `T` introduces no intra-component chords beyond `F`
   (`SimpleGraph.IsAcyclic.adj_of_le_of_mem_supp`), every edge of `contractComponents F T` lifts to
   a unique edge of `T` (`SimpleGraph.IsAcyclic.existsUnique_edge_map_connectedComponentMk`), and
   `contractComponents F T` is itself a tree (`SimpleGraph.IsTree.contractComponents_of_le`).
   Conversely, `SimpleGraph.liftComponents F T₀ φ` adjoins any cross-edge selection `φ` over a
   component tree `T₀ : SimpleGraph F.ConnectedComponent` to `F`, yielding an explicit equivalence
   `SimpleGraph.IsAcyclic.treeCompletionFiberEquiv` whose finite fiber cardinality is
   `∏ c : F.ConnectedComponent, c.supp.ncard ^ (T₀.neighborSet c).ncard`
   (`SimpleGraph.IsAcyclic.natCard_isTree_le_contractComponents_eq`).
3. **Moon's forest-completion formula and uniform spanning tree containment**: summing the fiber
   product over component trees `T₀` grouped by shifted degree sequences via Moon's multinomial
   formula (`SimpleGraph.natCard_isTree_ncard_neighborSet_eq_succ`) and the multinomial theorem
   (`Finset.sum_pow_eq_sum_piAntidiag`) yields
   `Fintype.card V * Nat.card {T : SimpleGraph V // T.IsTree ∧ F ≤ T} =
     (Fintype.card V) ^ (Fintype.card F.ConnectedComponent - 1) *
       ∏ c : F.ConnectedComponent, c.supp.ncard`
   (`SimpleGraph.IsAcyclic.mul_natCard_isTree_le`) and the disconnected division-free form
   `SimpleGraph.IsAcyclic.natCard_isTree_le_of_not_connected`. Combining this with Cayley's
   `n ^ (n - 2)` count for `(⊤ : SimpleGraph V).spanningTrees`
   (`SimpleGraph.card_spanningTrees_top`)
   gives the exact containment probability
   `(∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ)) / (Fintype.card V : ℝ) ^ F.edgeFinset.card`
   under `(⊤ : SimpleGraph V).uniformSpanningTree`
   (`SimpleGraph.IsAcyclic.uniformSpanningTree_top_real_le`,
   `SimpleGraph.IsAcyclic.uniformOn_spanningTrees_top_real_le`).
4. **Concrete witnesses**: evaluations on `Fin 3` and `Fin 4` for single edges, a disjoint
   two-edge matching, and the non-acyclic triangle `⊤` on `Fin 3`.

## Main declarations

- `SimpleGraph.IsAcyclic.isTree_induce_supp`,
  `SimpleGraph.IsAcyclic.card_edgeFinset_add_card_connectedComponent`,
  `SimpleGraph.IsTree.eq_of_isTree_of_le`, `SimpleGraph.IsTree.natCard_isTree_le`,
  `SimpleGraph.not_isAcyclic_natCard_isTree_le_eq_zero`
- `SimpleGraph.contractComponents`, `SimpleGraph.contractComponents_def`,
  `SimpleGraph.contractComponents_adj`, `SimpleGraph.Connected.contractComponents`,
  `SimpleGraph.IsAcyclic.adj_of_le_of_mem_supp`,
  `SimpleGraph.IsAcyclic.existsUnique_edge_map_connectedComponentMk`,
  `SimpleGraph.IsTree.contractComponents_of_le`
- `SimpleGraph.liftComponents`, `SimpleGraph.liftComponents_def`, `SimpleGraph.le_liftComponents`,
  `SimpleGraph.liftComponents_adj`, `SimpleGraph.contractComponents_liftComponents`,
  `SimpleGraph.IsAcyclic.isTree_liftComponents`,
  `SimpleGraph.IsAcyclic.treeCompletionFiberEquiv`, `SimpleGraph.crossEdgeEquiv`,
  `SimpleGraph.natCard_crossEdge_eq_mul`,
  `SimpleGraph.IsAcyclic.natCard_isTree_le_contractComponents_eq`
- `SimpleGraph.IsAcyclic.natCard_isTree_le_of_two_le_card_connectedComponent`,
  `SimpleGraph.IsAcyclic.natCard_isTree_le_of_not_connected`,
  `SimpleGraph.IsAcyclic.mul_natCard_isTree_le`,
  `SimpleGraph.IsAcyclic.mul_ncard_setOf_isTree_le`,
  `SimpleGraph.card_spanningTrees_top`,
  `SimpleGraph.IsAcyclic.uniformSpanningTree_top_real_le`,
  `SimpleGraph.IsAcyclic.uniformOn_spanningTrees_top_real_le`,
  `SimpleGraph.not_isAcyclic_uniformSpanningTree_top_real_le_eq_zero`,
  `SimpleGraph.not_isAcyclic_uniformOn_spanningTrees_top_real_le_eq_zero`
- `SimpleGraph.natCard_isTree_edge_fin_three`,
  `SimpleGraph.uniformSpanningTree_top_real_edge_fin_three`,
  `SimpleGraph.natCard_isTree_edge_fin_four`,
  `SimpleGraph.uniformSpanningTree_top_real_edge_fin_four`,
  `SimpleGraph.natCard_isTree_matching_fin_four`,
  `SimpleGraph.uniformSpanningTree_top_real_matching_fin_four`,
  `SimpleGraph.natCard_isTree_top_fin_three`,
  `SimpleGraph.uniformSpanningTree_top_real_top_fin_three`
-/

public section

open MeasureTheory ProbabilityTheory

namespace SimpleGraph

/-! ### 1. Component-Count Identity and Tree-Completion Boundary Cases -/

section ForestComponents

variable {V : Type*}

/-- Every connected component `c` of an acyclic simple graph `F` induces a tree `F.induce c.supp`.
This complements `SimpleGraph.IsAcyclic.isTree_connectedComponent` on `c.toSimpleGraph`. -/
theorem IsAcyclic.isTree_induce_supp {F : SimpleGraph V} (hF : F.IsAcyclic)
    (c : F.ConnectedComponent) : (F.induce c.supp).IsTree :=
  hF.isTree_connectedComponent c

/-- For any finite acyclic simple graph `F : SimpleGraph V`, the number of edges plus the number of
connected components equals the number of vertices. -/
theorem IsAcyclic.card_edgeFinset_add_card_connectedComponent [Fintype V] {F : SimpleGraph V}
    [DecidableRel F.Adj] [Fintype F.ConnectedComponent] (hF : F.IsAcyclic) :
    F.edgeFinset.card + Fintype.card F.ConnectedComponent = Fintype.card V := by
  have h := hF.ncard_edgeSet_add_card_connectedComponent
  rwa [← F.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at h

/-- Any tree `T` containing a tree `F` on the same vertex type coincides with `F`. -/
theorem IsTree.eq_of_isTree_of_le {F T : SimpleGraph V} (hF : F.IsTree) (hT : T.IsTree)
    (hFT : F ≤ T) : T = F := by
  have _ : Nonempty V := hF.connected.nonempty
  have hmax : Maximal IsAcyclic F := maximal_isAcyclic_iff_isTree.mpr hF
  exact le_antisymm (hmax.le_of_ge hT.isAcyclic hFT) hFT

/-- A tree `F` on `V` admits a unique tree completion `T ≥ F`, namely `F` itself. -/
theorem IsTree.natCard_isTree_le {F : SimpleGraph V} (hF : F.IsTree) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ F ≤ T} = 1 := by
  let instUnique : Unique {T : SimpleGraph V // T.IsTree ∧ F ≤ T} :=
    { default := ⟨F, hF, le_rfl⟩
      uniq := fun ⟨T, hT, hFT⟩ ↦ Subtype.ext (hF.eq_of_isTree_of_le hT hFT) }
  exact Nat.card_unique

/-- A non-acyclic graph `F` admits zero tree completions `T ≥ F`. -/
theorem not_isAcyclic_natCard_isTree_le_eq_zero {F : SimpleGraph V} (hF : ¬ F.IsAcyclic) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ F ≤ T} = 0 := by
  have _ : IsEmpty {T : SimpleGraph V // T.IsTree ∧ F ≤ T} :=
    ⟨fun ⟨_, hT, hFT⟩ ↦ hF (hT.isAcyclic.anti hFT)⟩
  exact Nat.card_of_isEmpty

end ForestComponents

/-! ### 2. Component Contraction, Cross-Edge Lifting, and Fiber Enumeration -/

section ComponentContraction

variable {V : Type*}

/-- Contraction of the connected components of `F` inside a graph `T` on the same vertex type `V`:
two distinct `F`-components `c₁ ≠ c₂` are adjacent when `T` contains an edge between a vertex of
`c₁` and a vertex of `c₂`. -/
def contractComponents (F T : SimpleGraph V) : SimpleGraph F.ConnectedComponent where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ u ∈ c₁.supp, ∃ v ∈ c₂.supp, T.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.contractComponents`. -/
theorem contractComponents_def (F T : SimpleGraph V) :
    contractComponents F T =
      { Adj := fun c₁ c₂ ↦ c₁ ≠ c₂ ∧ ∃ u ∈ c₁.supp, ∃ v ∈ c₂.supp, T.Adj u v
        symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

@[simp, grind =]
theorem contractComponents_adj (F T : SimpleGraph V) (c₁ c₂ : F.ConnectedComponent) :
    (contractComponents F T).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ u ∈ c₁.supp, ∃ v ∈ c₂.supp, T.Adj u v := by
  rfl

private lemma reachable_contractComponents_of_walk {F T : SimpleGraph V} {x y : V}
    (p : T.Walk x y) :
    (contractComponents F T).Reachable (F.connectedComponentMk x) (F.connectedComponentMk y) := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b _ hadj _ ih =>
    by_cases hcomp : F.connectedComponentMk a = F.connectedComponentMk b
    · exact hcomp ▸ ih
    · have hadj_c : (contractComponents F T).Adj
          (F.connectedComponentMk a) (F.connectedComponentMk b) :=
        ⟨hcomp, a, ConnectedComponent.connectedComponentMk_mem,
          b, ConnectedComponent.connectedComponentMk_mem, hadj⟩
      exact hadj_c.reachable.trans ih

/-- If `T` is connected, then `SimpleGraph.contractComponents F T` is connected for every graph `F`
on `V`. -/
theorem Connected.contractComponents (F : SimpleGraph V) {T : SimpleGraph V} (hT : T.Connected) :
    (SimpleGraph.contractComponents F T).Connected := by
  have _ : Nonempty F.ConnectedComponent := hT.nonempty.map F.connectedComponentMk
  refine Connected.mk fun c₁ c₂ ↦ ?_
  obtain ⟨u, hu⟩ := c₁.nonempty_supp
  obtain ⟨v, hv⟩ := c₂.nonempty_supp
  obtain ⟨p⟩ := hT u v
  rw [← (ConnectedComponent.mem_supp_iff _ _).mp hu,
    ← (ConnectedComponent.mem_supp_iff _ _).mp hv]
  exact reachable_contractComponents_of_walk p

/-- An acyclic supergraph `T ≥ F` has no intra-component chords: any `T`-edge between two vertices
in the same connected component of `F` already belongs to `F`. -/
theorem IsAcyclic.adj_of_le_of_mem_supp {F T : SimpleGraph V} (hT : T.IsAcyclic) (hFT : F ≤ T)
    {c : F.ConnectedComponent} {u v : V} (hu : u ∈ c.supp) (hv : v ∈ c.supp) (hadj : T.Adj u v) :
    F.Adj u v := by
  obtain ⟨p, hp⟩ := (c.reachable_of_mem_supp hu hv).exists_isPath
  have heq : (⟨p.mapLe hFT, hp.mapLe hFT⟩ : T.Path u v) = Path.singleton hadj :=
    (hT.subsingleton_path u v).elim _ _
  have hmem : s(u, v) ∈ (p.mapLe hFT).edges := by
    rw [congrArg (fun q : T.Path u v ↦ q.1.edges) heq]
    simp
  simp only [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at hmem
  exact p.adj_of_mem_edges hmem

private lemma exists_fPath_supp {F : SimpleGraph V} {c : F.ConnectedComponent} {x y : V}
    (hx : x ∈ c.supp) (hy : y ∈ c.supp) :
    ∃ p : F.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ c.supp := by
  classical
  obtain ⟨p, hp⟩ := (c.reachable_of_mem_supp hx hy).exists_isPath
  refine ⟨p, hp, fun z hz ↦ ?_⟩
  rw [ConnectedComponent.mem_supp_iff] at hx ⊢
  exact (ConnectedComponent.sound (p.takeUntil z hz).reachable.symm).trans hx

private lemma crossEdge_endpoints_unique {F T : SimpleGraph V} (hT : T.IsAcyclic) (hFT : F ≤ T)
    {c₁ c₂ : F.ConnectedComponent} (hne : c₁ ≠ c₂)
    {u₁ v₁ u₂ v₂ : V} (hu₁ : u₁ ∈ c₁.supp) (hv₁ : v₁ ∈ c₂.supp)
    (hu₂ : u₂ ∈ c₁.supp) (hv₂ : v₂ ∈ c₂.supp)
    (hadj₁ : T.Adj u₁ v₁) (hadj₂ : T.Adj u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨P₁, hP₁, hsupp₁⟩ := exists_fPath_supp hu₁ hu₂
  obtain ⟨P₂, hP₂, hsupp₂⟩ := exists_fPath_supp hv₁ hv₂
  have hdisj : ∀ z, z ∈ c₁.supp → z ∈ c₂.supp → False := fun z hz₁ hz₂ ↦
    hne (((ConnectedComponent.mem_supp_iff _ _).mp hz₁).symm.trans
      ((ConnectedComponent.mem_supp_iff _ _).mp hz₂))
  let W₁ : T.Walk u₁ v₂ := Walk.cons hadj₁ (P₂.mapLe hFT)
  have hW₁_path : W₁.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hP₂.mapLe hFT, fun hmem ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hmem
    obtain ⟨z, hz, rfl⟩ := hmem
    exact hdisj z hu₁ (hsupp₂ z hz)
  let W₂ : T.Walk u₁ v₂ := (P₁.mapLe hFT).concat hadj₂
  have hW₂_path : W₂.IsPath := by
    refine (hP₁.mapLe hFT).concat ?_ hadj₂
    intro hmem
    rw [Walk.support_map, List.mem_map] at hmem
    obtain ⟨z, hz, rfl⟩ := hmem
    exact hdisj z (hsupp₁ z hz) hv₂
  have hWeq : W₁ = W₂ :=
    congrArg Subtype.val ((hT.subsingleton_path u₁ v₂).elim ⟨W₁, hW₁_path⟩ ⟨W₂, hW₂_path⟩)
  have hu₂_mem : u₂ ∈ W₁.support := by
    rw [hWeq]
    exact (P₁.mapLe hFT).support_subset_support_concat hadj₂ (P₁.mapLe hFT).end_mem_support
  have hv₁_mem : v₁ ∈ W₂.support := by
    rw [← hWeq]
    simp [W₁]
  refine ⟨?_, ?_⟩
  · simp only [W₁, Walk.support_cons, Walk.support_map, List.mem_cons, List.mem_map] at hu₂_mem
    rcases hu₂_mem with h | ⟨z, hz, hzu⟩
    · exact h.symm
    · exact (hdisj u₂ hu₂ (hzu ▸ hsupp₂ z hz)).elim
  · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv₁_mem
    rcases hv₁_mem with hmem | h
    · rw [Walk.support_map, List.mem_map] at hmem
      obtain ⟨z, hz, hzv⟩ := hmem
      exact (hdisj v₁ (hzv ▸ hsupp₁ z hz) hv₁).elim
    · exact h

/-- In an acyclic supergraph `T ≥ F`, every edge `e` of `SimpleGraph.contractComponents F T` lifts
to a unique edge `p ∈ T.edgeSet` satisfying `p.map F.connectedComponentMk = e`. -/
theorem IsAcyclic.existsUnique_edge_map_connectedComponentMk {F T : SimpleGraph V}
    (hT : T.IsAcyclic) (hFT : F ≤ T) {e : Sym2 F.ConnectedComponent}
    (he : e ∈ (contractComponents F T).edgeSet) :
    ∃! p : Sym2 V, p ∈ T.edgeSet ∧ p.map F.connectedComponentMk = e := by
  induction e using Sym2.ind with
  | _ c₁ c₂ =>
    rw [mem_edgeSet, contractComponents_adj] at he
    obtain ⟨hne, u, hu, v, hv, hadj⟩ := he
    refine ⟨s(u, v), ⟨hadj, ?_⟩, ?_⟩
    · rw [Sym2.map_mk, (ConnectedComponent.mem_supp_iff _ _).mp hu,
        (ConnectedComponent.mem_supp_iff _ _).mp hv]
    · rintro p ⟨hpT, hpmap⟩
      induction p using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at hpT
        rw [Sym2.map_mk, Sym2.eq_iff] at hpmap
        rcases hpmap with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · obtain ⟨rfl, rfl⟩ := crossEdge_endpoints_unique hT hFT hne hu hv
            ((ConnectedComponent.mem_supp_iff _ _).mpr hx)
            ((ConnectedComponent.mem_supp_iff _ _).mpr hy)
            hadj hpT
          rfl
        · obtain ⟨rfl, rfl⟩ := crossEdge_endpoints_unique hT hFT hne hu hv
            ((ConnectedComponent.mem_supp_iff _ _).mpr hy)
            ((ConnectedComponent.mem_supp_iff _ _).mpr hx)
            hadj hpT.symm
          exact Sym2.eq_swap

private lemma lift_contractPath {F T : SimpleGraph V} (hFT : F ≤ T)
    {a b : F.ConnectedComponent} {q : (contractComponents F T).Walk a b} (hq : q.IsPath)
    {x y : V} (hx : x ∈ a.supp) (hy : y ∈ b.supp) :
    ∃ W : T.Walk x y, W.IsPath ∧
      (∀ z ∈ W.support, F.connectedComponentMk z ∈ q.support) ∧
      (∀ e ∈ W.edges, ¬ (e.map F.connectedComponentMk).IsDiag →
        e.map F.connectedComponentMk ∈ q.edges) := by
  induction q generalizing x with
  | nil =>
    obtain ⟨P, hP, hPsupp⟩ := exists_fPath_supp hx hy
    refine ⟨P.mapLe hFT, hP.mapLe hFT, ?_, ?_⟩
    · intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      simp [(ConnectedComponent.mem_supp_iff _ _).mp (hPsupp w hw)]
    · intro e he hdiag
      simp only [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at he
      induction e using Sym2.ind with
      | _ u₁ u₂ =>
        have hadjF : F.Adj u₁ u₂ := P.adj_of_mem_edges he
        exact (hdiag (Sym2.mk_isDiag_iff.mpr
          (ConnectedComponent.connectedComponentMk_eq_of_adj hadjF))).elim
  | @cons a c b hadj rest ih =>
    rw [Walk.cons_isPath_iff] at hq
    obtain ⟨hrest, ha_not_mem⟩ := hq
    obtain ⟨_, u, hu, v, hv, hadjT⟩ := (contractComponents_adj F T a c).mp hadj
    obtain ⟨P₀, hP₀, hP₀supp⟩ := exists_fPath_supp hx hu
    obtain ⟨W', hW'path, hW'supp, hW'edges⟩ := ih hrest hv hy
    let P₀' : T.Walk x u := P₀.mapLe hFT
    let W : T.Walk x y := P₀'.append (Walk.cons hadjT W')
    have hsupp_eq : W.support = P₀'.support ++ W'.support := by
      rw [Walk.support_append, Walk.support_cons, List.tail_cons]
    have hP₀'_comp : ∀ z ∈ P₀'.support, F.connectedComponentMk z = a := by
      intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact (ConnectedComponent.mem_supp_iff _ _).mp (hP₀supp w hw)
    have hWpath : W.IsPath := by
      rw [Walk.isPath_def, hsupp_eq, List.nodup_append']
      refine ⟨(hP₀.mapLe hFT).support_nodup, hW'path.support_nodup, fun z hz₁ hz₂ ↦ ?_⟩
      exact ha_not_mem (hP₀'_comp z hz₁ ▸ hW'supp z hz₂)
    refine ⟨W, hWpath, ?_, ?_⟩
    · intro z hz
      rw [hsupp_eq, List.mem_append] at hz
      rcases hz with hz | hz
      · simp [hP₀'_comp z hz]
      · exact List.mem_cons_of_mem _ (hW'supp z hz)
    · intro e he hdiag
      rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at he
      rcases he with he | (rfl | he)
      · simp only [P₀', Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at he
        induction e using Sym2.ind with
        | _ u₁ u₂ =>
          have hadjF : F.Adj u₁ u₂ := P₀.adj_of_mem_edges he
          exact (hdiag (Sym2.mk_isDiag_iff.mpr
            (ConnectedComponent.connectedComponentMk_eq_of_adj hadjF))).elim
      · rw [Walk.edges_cons, List.mem_cons]
        left
        rw [Sym2.map_mk, (ConnectedComponent.mem_supp_iff _ _).mp hu,
          (ConnectedComponent.mem_supp_iff _ _).mp hv]
      · exact List.mem_cons_of_mem _ (hW'edges e he hdiag)

/-- If `T` is a tree containing `F`, then `SimpleGraph.contractComponents F T` is a tree. -/
theorem IsTree.contractComponents_of_le {F T : SimpleGraph V} (hT : T.IsTree) (hFT : F ≤ T) :
    (contractComponents F T).IsTree := by
  refine ⟨hT.connected.contractComponents F, ?_⟩
  intro a γ hγ
  cases γ with
  | nil => exact hγ.not_nil Walk.Nil.nil
  | @cons _ c _ hadj rest =>
    have hrest_path : rest.IsPath := by
      have hsn := hγ.support_nodup
      rw [Walk.support_cons, List.tail_cons] at hsn
      exact Walk.IsPath.mk' hsn
    have hnot_mem : s(a, c) ∉ rest.edges := by
      have hnd : (s(a, c) :: rest.edges).Nodup := hγ.edges_nodup
      exact (List.nodup_cons.mp hnd).1
    obtain ⟨hne, u, hu, v, hv, hadjT⟩ := hadj
    obtain ⟨W, hWpath, _, hWedges⟩ := lift_contractPath hFT hrest_path hv hu
    have hWeq : W = Walk.cons hadjT.symm Walk.nil :=
      congrArg Subtype.val
        ((hT.isAcyclic.subsingleton_path v u).elim ⟨W, hWpath⟩ (Path.singleton hadjT.symm))
    have he_mem : s(v, u) ∈ W.edges := by
      rw [hWeq]
      simp
    have hmap : s(v, u).map F.connectedComponentMk = s(a, c) := by
      rw [Sym2.map_mk, (ConnectedComponent.mem_supp_iff _ _).mp hv,
        (ConnectedComponent.mem_supp_iff _ _).mp hu, Sym2.eq_swap]
    have hdiag : ¬ (s(v, u).map F.connectedComponentMk).IsDiag := by
      rw [hmap, Sym2.mk_isDiag_iff]
      exact hne
    exact hnot_mem (hmap ▸ hWedges s(v, u) he_mem hdiag)

/-- Lift a graph `T₀` on `F.ConnectedComponent` back to `SimpleGraph V` by adjoining to `F` one
chosen cross-edge `(φ e).1 : Sym2 V` over each edge `e : T₀.edgeSet`. -/
def liftComponents (F : SimpleGraph V) (T₀ : SimpleGraph F.ConnectedComponent)
    (φ : (e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1}) :
    SimpleGraph V :=
  F ⊔ SimpleGraph.fromEdgeSet (Set.range fun e : T₀.edgeSet ↦ (φ e).1)

/-- Definitional unfolding of `SimpleGraph.liftComponents`. -/
theorem liftComponents_def (F : SimpleGraph V) (T₀ : SimpleGraph F.ConnectedComponent)
    (φ : (e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1}) :
    liftComponents F T₀ φ =
      F ⊔ SimpleGraph.fromEdgeSet (Set.range fun e : T₀.edgeSet ↦ (φ e).1) := by
  rfl

/-- `SimpleGraph.liftComponents F T₀ φ` always contains `F`. -/
@[simp]
theorem le_liftComponents (F : SimpleGraph V) (T₀ : SimpleGraph F.ConnectedComponent)
    (φ : (e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1}) :
    F ≤ liftComponents F T₀ φ :=
  le_sup_left

private lemma not_isDiag_lift_edge {F : SimpleGraph V} {T₀ : SimpleGraph F.ConnectedComponent}
    (φ : (e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1})
    (e : T₀.edgeSet) : ¬ (φ e).1.IsDiag := by
  intro hdiag
  induction h : (φ e).1 using Sym2.ind with
  | _ x y =>
    rw [h, Sym2.mk_isDiag_iff] at hdiag
    subst hdiag
    have he := (φ e).2
    rw [h, Sym2.map_mk] at he
    exact T₀.not_isDiag_of_mem_edgeSet e.2 (he ▸ Sym2.mk_isDiag_iff.mpr rfl)

@[simp, grind =]
theorem liftComponents_adj (F : SimpleGraph V) (T₀ : SimpleGraph F.ConnectedComponent)
    (φ : (e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1}) (x y : V) :
    (liftComponents F T₀ φ).Adj x y ↔ F.Adj x y ∨ ∃ e : T₀.edgeSet, (φ e).1 = s(x, y) := by
  rw [liftComponents_def, sup_adj, fromEdgeSet_adj, Set.mem_range]
  refine or_congr Iff.rfl ⟨fun ⟨⟨e, he⟩, _⟩ ↦ ⟨e, he⟩, fun ⟨e, he⟩ ↦ ⟨⟨e, he⟩, ?_⟩⟩
  intro hxy
  subst hxy
  exact not_isDiag_lift_edge φ e (he ▸ Sym2.mk_isDiag_iff.mpr rfl)

/-- Contracting `F`-components in `SimpleGraph.liftComponents F T₀ φ` recovers `T₀`. -/
@[simp, grind =]
theorem contractComponents_liftComponents (F : SimpleGraph V)
    (T₀ : SimpleGraph F.ConnectedComponent)
    (φ : (e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1}) :
    contractComponents F (liftComponents F T₀ φ) = T₀ := by
  ext c₁ c₂
  rw [contractComponents_adj]
  constructor
  · rintro ⟨hne, u, hu, v, hv, hadj⟩
    rw [liftComponents_adj] at hadj
    rcases hadj with hadjF | ⟨e, he⟩
    · exact (hne (((ConnectedComponent.mem_supp_iff _ _).mp hu).symm.trans
        ((ConnectedComponent.connectedComponentMk_eq_of_adj hadjF).trans
          ((ConnectedComponent.mem_supp_iff _ _).mp hv)))).elim
    · have hmap := (φ e).2
      rw [he, Sym2.map_mk, (ConnectedComponent.mem_supp_iff _ _).mp hu,
        (ConnectedComponent.mem_supp_iff _ _).mp hv] at hmap
      have he₂ := e.2
      rwa [← hmap, mem_edgeSet] at he₂
  · intro hadj₀
    have hne : c₁ ≠ c₂ := T₀.ne_of_adj hadj₀
    let e : T₀.edgeSet := ⟨s(c₁, c₂), hadj₀⟩
    refine ⟨hne, ?_⟩
    induction h : (φ e).1 using Sym2.ind with
    | _ x y =>
      have hmap := (φ e).2
      rw [h, Sym2.map_mk] at hmap
      rcases Sym2.eq_iff.mp hmap with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨x, hx, y, hy, (liftComponents_adj F T₀ φ x y).mpr (Or.inr ⟨e, h⟩)⟩
      · exact ⟨y, hy, x, hx,
          (liftComponents_adj F T₀ φ y x).mpr (Or.inr ⟨e, h.trans Sym2.eq_swap⟩)⟩

private lemma connected_liftComponents {F : SimpleGraph V} {T₀ : SimpleGraph F.ConnectedComponent}
    (hT₀ : T₀.Connected)
    (φ : (e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1}) :
    (liftComponents F T₀ φ).Connected := by
  let T := liftComponents F T₀ φ
  obtain ⟨c₀⟩ := hT₀.nonempty
  obtain ⟨v₀, _⟩ := c₀.nonempty_supp
  let _ : Nonempty V := ⟨v₀⟩
  have hsame : ∀ {x y : V}, F.connectedComponentMk x = F.connectedComponentMk y →
      T.Reachable x y := fun h ↦ (ConnectedComponent.exact h).mono (le_liftComponents F T₀ φ)
  have hstep : ∀ {c₁ c₂ : F.ConnectedComponent}, T₀.Adj c₁ c₂ →
      ∀ {x y : V}, F.connectedComponentMk x = c₁ → F.connectedComponentMk y = c₂ →
        T.Reachable x y := by
    intro c₁ c₂ hadj₀ x y hx hy
    let e : T₀.edgeSet := ⟨s(c₁, c₂), hadj₀⟩
    induction h : (φ e).1 using Sym2.ind with
    | _ a b =>
      have hmap := (φ e).2
      rw [h, Sym2.map_mk] at hmap
      rcases Sym2.eq_iff.mp hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hadjT : T.Adj a b := (liftComponents_adj F T₀ φ a b).mpr (Or.inr ⟨e, h⟩)
        exact (hsame (hx.trans ha.symm)).trans (hadjT.reachable.trans (hsame (hb.trans hy.symm)))
      · have hadjT : T.Adj b a :=
          (liftComponents_adj F T₀ φ b a).mpr (Or.inr ⟨e, h.trans Sym2.eq_swap⟩)
        exact (hsame (hx.trans hb.symm)).trans (hadjT.reachable.trans (hsame (ha.trans hy.symm)))
  refine Connected.mk fun x y ↦ ?_
  obtain ⟨w⟩ := hT₀ (F.connectedComponentMk x) (F.connectedComponentMk y)
  have hwalk : ∀ {c₁ c₂ : F.ConnectedComponent} (q : T₀.Walk c₁ c₂) {x y : V},
      F.connectedComponentMk x = c₁ → F.connectedComponentMk y = c₂ → T.Reachable x y := by
    intro c₁ c₂ q
    induction q with
    | nil => exact fun hx hy ↦ hsame (hx.trans hy.symm)
    | @cons a b _ hadj₀ rest ih =>
      intro x y hx hy
      obtain ⟨z, hz⟩ := b.nonempty_supp
      exact (hstep hadj₀ hx ((ConnectedComponent.mem_supp_iff _ _).mp hz)).trans
        (ih ((ConnectedComponent.mem_supp_iff _ _).mp hz) hy)
  exact hwalk w rfl rfl

private noncomputable def projectLiftWalk {F : SimpleGraph V}
    {T₀ : SimpleGraph F.ConnectedComponent}
    (φ : (e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1})
    {x y : V} :
    (liftComponents F T₀ φ).Walk x y →
      T₀.Walk (F.connectedComponentMk x) (F.connectedComponentMk y)
  | .nil => .nil
  | @Walk.cons _ _ a b _ hadj rest => by
    classical
    exact if h : F.connectedComponentMk a = F.connectedComponentMk b then
      (projectLiftWalk φ rest).copy h.symm rfl
    else
      have hadj₀ : T₀.Adj (F.connectedComponentMk a) (F.connectedComponentMk b) := by
        rw [← contractComponents_liftComponents F T₀ φ, contractComponents_adj]
        exact ⟨h, a, ConnectedComponent.connectedComponentMk_mem,
          b, ConnectedComponent.connectedComponentMk_mem, hadj⟩
      Walk.cons hadj₀ (projectLiftWalk φ rest)

private lemma edges_projectLiftWalk_sublist_map {F : SimpleGraph V}
    {T₀ : SimpleGraph F.ConnectedComponent}
    (φ : (e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1})
    {x y : V} (w : (liftComponents F T₀ φ).Walk x y) :
    ((projectLiftWalk φ w).edges).Sublist (w.edges.map (Sym2.map F.connectedComponentMk)) := by
  induction w with
  | nil => simp [projectLiftWalk]
  | @cons a b _ hadj rest ih =>
    simp only [projectLiftWalk, Walk.edges_cons, List.map_cons, Sym2.map_mk]
    split_ifs with h
    · rw [Walk.edges_copy]
      exact ih.cons _
    · rw [Walk.edges_cons]
      exact ih.cons_cons _

private lemma mem_edges_projectLiftWalk_of_ne {F : SimpleGraph V}
    {T₀ : SimpleGraph F.ConnectedComponent}
    (φ : (e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1})
    {x y : V} (w : (liftComponents F T₀ φ).Walk x y) {e : Sym2 V}
    (he : e ∈ w.edges) (hdiag : ¬ (e.map F.connectedComponentMk).IsDiag) :
    e.map F.connectedComponentMk ∈ (projectLiftWalk φ w).edges := by
  induction w with
  | nil => simp at he
  | @cons a b _ hadj rest ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    simp only [projectLiftWalk]
    split_ifs with h
    · rw [Walk.edges_copy]
      rcases he with rfl | he
      · exact (hdiag (Sym2.mk_isDiag_iff.mpr h)).elim
      · exact ih he
    · rw [Walk.edges_cons, List.mem_cons]
      rcases he with rfl | he
      · exact Or.inl (Sym2.map_mk _ _ _)
      · exact Or.inr (ih he)

private lemma nodup_edges_projectLiftWalk {F : SimpleGraph V}
    {T₀ : SimpleGraph F.ConnectedComponent}
    (φ : (e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1})
    {x y : V} (w : (liftComponents F T₀ φ).Walk x y) (hnd : w.edges.Nodup) :
    (projectLiftWalk φ w).edges.Nodup := by
  induction w with
  | nil => simp [projectLiftWalk]
  | @cons a b _ hadj rest ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    obtain ⟨hnot_mem, hrest_nd⟩ := hnd
    simp only [projectLiftWalk]
    split_ifs with h
    · rw [Walk.edges_copy]
      exact ih hrest_nd
    · rw [Walk.edges_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih hrest_nd⟩
      have hsub := edges_projectLiftWalk_sublist_map φ rest
      have hmem_map := hsub.subset hmem
      rw [List.mem_map] at hmem_map
      obtain ⟨p, hp_mem, hp_eq⟩ := hmem_map
      have hp_edge : p ∈ (liftComponents F T₀ φ).edgeSet := rest.edges_subset_edgeSet hp_mem
      have hp_cross : ∃ e : T₀.edgeSet, (φ e).1 = p := by
        induction p using Sym2.ind with
        | _ u₁ u₂ =>
          rw [mem_edgeSet, liftComponents_adj] at hp_edge
          rcases hp_edge with hpF | hpcross
          · have hd : F.connectedComponentMk u₁ = F.connectedComponentMk u₂ :=
              ConnectedComponent.connectedComponentMk_eq_of_adj hpF
            rw [Sym2.map_mk, hd, Sym2.eq_iff] at hp_eq
            rcases hp_eq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
            · exact (h (h₁.symm.trans h₂)).elim
            · exact (h (h₂.symm.trans h₁)).elim
          · exact hpcross
      have hab_cross : ∃ e : T₀.edgeSet, (φ e).1 = s(a, b) := by
        rw [liftComponents_adj] at hadj
        rcases hadj with habF | habcross
        · exact (h (ConnectedComponent.connectedComponentMk_eq_of_adj habF)).elim
        · exact habcross
      obtain ⟨e₁, rfl⟩ := hp_cross
      obtain ⟨e₂, hab_eq⟩ := hab_cross
      have he_eq : e₁ = e₂ := by
        refine Subtype.ext ?_
        rw [← (φ e₁).2, ← (φ e₂).2, hab_eq, hp_eq, Sym2.map_mk]
      rw [← hab_eq, ← he_eq] at hnot_mem
      exact hnot_mem hp_mem

/-- If `F` is acyclic and `T₀` is a tree on `F.ConnectedComponent`, then lifting `T₀` along any
cross-edge selection `φ` yields a tree on `V`. -/
theorem IsAcyclic.isTree_liftComponents {F : SimpleGraph V} (hF : F.IsAcyclic)
    {T₀ : SimpleGraph F.ConnectedComponent} (hT₀ : T₀.IsTree)
    (φ : (e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1}) :
    (liftComponents F T₀ φ).IsTree := by
  refine ⟨connected_liftComponents hT₀.connected φ, ?_⟩
  intro v γ hγ
  have htrail₀ : (projectLiftWalk φ γ).IsTrail := ⟨nodup_edges_projectLiftWalk φ γ hγ.edges_nodup⟩
  have hpath₀ : (projectLiftWalk φ γ).IsPath :=
    (hT₀.isAcyclic.isPath_iff_isTrail _).mpr htrail₀
  have hnil₀ : (projectLiftWalk φ γ).Nil := by
    cases h : projectLiftWalk φ γ with
    | nil => exact Walk.Nil.nil
    | cons _ rest =>
      rw [h, Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hpath₀
      exact (hpath₀.1 rest.end_mem_support).elim
  have hedges₀ : (projectLiftWalk φ γ).edges = [] := Walk.edges_eq_nil.mpr hnil₀
  have hallF : ∀ e ∈ γ.edges, e ∈ F.edgeSet := by
    intro e he
    have heT : e ∈ (liftComponents F T₀ φ).edgeSet := γ.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet, liftComponents_adj] at heT
      rcases heT with hFadj | ⟨e₀, he₀⟩
      · exact hFadj
      · have hnd : ¬ (s(x, y).map F.connectedComponentMk).IsDiag := by
          rw [← he₀, (φ e₀).2]
          exact T₀.not_isDiag_of_mem_edgeSet e₀.2
        have hmem₀ := mem_edges_projectLiftWalk_of_ne φ γ he hnd
        rw [hedges₀] at hmem₀
        simp at hmem₀
  exact hF (γ.transfer F hallF) (hγ.transfer hallF)

private lemma mem_contractComponents_of_eq {F T : SimpleGraph V}
    {T₀ : SimpleGraph F.ConnectedComponent} (hT₀_eq : contractComponents F T = T₀)
    (e : T₀.edgeSet) : e.1 ∈ (contractComponents F T).edgeSet := by
  rw [hT₀_eq]
  exact e.2

private lemma liftComponents_extract_self {F T : SimpleGraph V} (hT : T.IsAcyclic) (hFT : F ≤ T)
    {T₀ : SimpleGraph F.ConnectedComponent} (hT₀_eq : contractComponents F T = T₀) :
    liftComponents F T₀
      (fun e ↦
        ⟨(hT.existsUnique_edge_map_connectedComponentMk hFT
            (mem_contractComponents_of_eq hT₀_eq e)).choose,
          (hT.existsUnique_edge_map_connectedComponentMk hFT
            (mem_contractComponents_of_eq hT₀_eq e)).choose_spec.1.2⟩) = T := by
  subst hT₀_eq
  ext x y
  rw [liftComponents_adj]
  constructor
  · rintro (hFadj | ⟨e, he⟩)
    · exact hFT hFadj
    · have hpT :=
        (hT.existsUnique_edge_map_connectedComponentMk hFT
          (mem_contractComponents_of_eq rfl e)).choose_spec.1.1
      dsimp only at he
      rwa [he, mem_edgeSet] at hpT
  · intro hadjT
    by_cases hcomp : F.connectedComponentMk x = F.connectedComponentMk y
    · exact Or.inl (hT.adj_of_le_of_mem_supp hFT
        ConnectedComponent.connectedComponentMk_mem
        ((ConnectedComponent.mem_supp_iff _ _).mpr hcomp.symm) hadjT)
    · have he₀ : s(F.connectedComponentMk x, F.connectedComponentMk y) ∈
          (contractComponents F T).edgeSet := by
        rw [mem_edgeSet, contractComponents_adj]
        exact ⟨hcomp, x, ConnectedComponent.connectedComponentMk_mem,
          y, ConnectedComponent.connectedComponentMk_mem, hadjT⟩
      refine Or.inr ⟨⟨_, he₀⟩, ?_⟩
      exact ((hT.existsUnique_edge_map_connectedComponentMk hFT
        (mem_contractComponents_of_eq rfl ⟨_, he₀⟩)).choose_spec.2
        s(x, y) ⟨hadjT, Sym2.map_mk _ _ _⟩).symm

/-- Explicit bijection between tree completions `T` of an acyclic graph `F` whose component
contraction equals a fixed component tree `T₀` and cross-edge selections
`φ : (e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1}`. -/
noncomputable def IsAcyclic.treeCompletionFiberEquiv {F : SimpleGraph V} (hF : F.IsAcyclic)
    {T₀ : SimpleGraph F.ConnectedComponent} (hT₀ : T₀.IsTree) :
    {T : SimpleGraph V // T.IsTree ∧ F ≤ T ∧ contractComponents F T = T₀} ≃
      ((e : T₀.edgeSet) → {p : Sym2 V // p.map F.connectedComponentMk = e.1}) where
  toFun T := fun e ↦
    ⟨(T.2.1.isAcyclic.existsUnique_edge_map_connectedComponentMk T.2.2.1
        (mem_contractComponents_of_eq T.2.2.2 e)).choose,
      (T.2.1.isAcyclic.existsUnique_edge_map_connectedComponentMk T.2.2.1
        (mem_contractComponents_of_eq T.2.2.2 e)).choose_spec.1.2⟩
  invFun φ :=
    ⟨liftComponents F T₀ φ, hF.isTree_liftComponents hT₀ φ, le_liftComponents F T₀ φ,
      contractComponents_liftComponents F T₀ φ⟩
  left_inv T := Subtype.ext (liftComponents_extract_self T.2.1.isAcyclic T.2.2.1 T.2.2.2)
  right_inv φ := by
    funext e
    refine Subtype.ext ?_
    let T := liftComponents F T₀ φ
    have hT : T.IsAcyclic := (hF.isTree_liftComponents hT₀ φ).isAcyclic
    have hFT : F ≤ T := le_liftComponents F T₀ φ
    have hT₀_eq : contractComponents F T = T₀ := contractComponents_liftComponents F T₀ φ
    have hmemT : (φ e).1 ∈ T.edgeSet := by
      induction h : (φ e).1 using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, liftComponents_adj]
        exact Or.inr ⟨e, h⟩
    exact ((hT.existsUnique_edge_map_connectedComponentMk hFT
      (mem_contractComponents_of_eq hT₀_eq e)).choose_spec.2
      (φ e).1 ⟨hmemT, (φ e).2⟩).symm

/-- For distinct connected components `c₁ ≠ c₂` of `F`, unordered vertex pairs `p : Sym2 V`
mapping to `s(c₁, c₂)` correspond bijectively to `c₁.supp × c₂.supp`. -/
noncomputable def crossEdgeEquiv {F : SimpleGraph V} {c₁ c₂ : F.ConnectedComponent}
    (hne : c₁ ≠ c₂) :
    (c₁.supp × c₂.supp) ≃ {p : Sym2 V // p.map F.connectedComponentMk = s(c₁, c₂)} := by
  refine Equiv.ofBijective
    (fun xy ↦ ⟨s(xy.1.1, xy.2.1), by
      rw [Sym2.map_mk, (ConnectedComponent.mem_supp_iff _ _).mp xy.1.2,
        (ConnectedComponent.mem_supp_iff _ _).mp xy.2.2]⟩)
    ⟨?_, ?_⟩
  · rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ heq
    have hs : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hne (((ConnectedComponent.mem_supp_iff _ _).mp hu₁).symm.trans
        ((ConnectedComponent.mem_supp_iff _ _).mp hv₂))).elim
  · rintro ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk, Sym2.eq_iff] at hp
      rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨(⟨x, (ConnectedComponent.mem_supp_iff _ _).mpr hx⟩,
          ⟨y, (ConnectedComponent.mem_supp_iff _ _).mpr hy⟩), rfl⟩
      · exact ⟨(⟨y, (ConnectedComponent.mem_supp_iff _ _).mpr hy⟩,
          ⟨x, (ConnectedComponent.mem_supp_iff _ _).mpr hx⟩), Subtype.ext Sym2.eq_swap⟩

/-- For distinct connected components `c₁ ≠ c₂` of `F`, the `Nat.card` of unordered pairs
`p : Sym2 V` projecting to `s(c₁, c₂)` equals `c₁.supp.ncard * c₂.supp.ncard`. -/
theorem natCard_crossEdge_eq_mul {F : SimpleGraph V} {c₁ c₂ : F.ConnectedComponent}
    (hne : c₁ ≠ c₂) :
    Nat.card {p : Sym2 V // p.map F.connectedComponentMk = s(c₁, c₂)} =
      c₁.supp.ncard * c₂.supp.ncard := by
  rw [← Nat.card_congr (crossEdgeEquiv hne), Nat.card_prod, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq]

private lemma prod_edgeSet_mul_eq_prod_pow_ncard_neighborSet {C : Type*} [Fintype C]
    (G : SimpleGraph C) [Fintype G.edgeSet] (w : C → ℕ) :
    (∏ e : G.edgeSet, Sym2.lift ⟨fun a b ↦ w a * w b, fun a b ↦ mul_comm (w a) (w b)⟩ e.1) =
      ∏ c : C, (w c) ^ (G.neighborSet c).ncard := by
  classical
  have hcoe : (∏ e : G.edgeSet,
      Sym2.lift ⟨fun a b ↦ w a * w b, fun a b ↦ mul_comm (w a) (w b)⟩ e.1) =
        ∏ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun a b ↦ w a * w b, fun a b ↦ mul_comm (w a) (w b)⟩ e := by
    rw [← Finset.prod_coe_sort G.edgeFinset
      (fun e ↦ Sym2.lift ⟨fun a b ↦ w a * w b, fun a b ↦ mul_comm (w a) (w b)⟩ e)]
    exact Fintype.prod_equiv (Set.equivOfEq G.coe_edgeFinset).symm _ _ fun _ ↦ rfl
  rw [hcoe]
  have hedge : ∀ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun a b ↦ w a * w b, fun a b ↦ mul_comm (w a) (w b)⟩ e =
        ∏ c : C, if c ∈ e then w c else 1 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (G.mem_edgeFinset.mp he)
      have hfilt : (Finset.univ.filter fun c : C ↦ c ∈ s(a, b)) = {a, b} := by
        ext c
        simp [Sym2.mem_iff]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt, Finset.prod_pair hab]
      rfl
  rw [Finset.prod_congr rfl hedge, Finset.prod_comm]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  rw [G.ncard_neighborSet c, ← G.card_incidenceFinset_eq_degree c, G.incidenceFinset_eq_filter]

/-- For an acyclic graph `F : SimpleGraph V` with finitely many connected components and any tree
`T₀` on `F.ConnectedComponent`, the `Nat.card` of tree completions `T ≥ F` satisfying
`contractComponents F T = T₀` equals
`∏ c : F.ConnectedComponent, c.supp.ncard ^ (T₀.neighborSet c).ncard`. -/
theorem IsAcyclic.natCard_isTree_le_contractComponents_eq {F : SimpleGraph V}
    [Fintype F.ConnectedComponent] (hF : F.IsAcyclic)
    {T₀ : SimpleGraph F.ConnectedComponent} (hT₀ : T₀.IsTree) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ F ≤ T ∧ contractComponents F T = T₀} =
      ∏ c : F.ConnectedComponent, c.supp.ncard ^ (T₀.neighborSet c).ncard := by
  classical
  rw [Nat.card_congr (hF.treeCompletionFiberEquiv hT₀), Nat.card_pi]
  have hfactor : ∀ e : T₀.edgeSet,
      Nat.card {p : Sym2 V // p.map F.connectedComponentMk = e.1} =
        Sym2.lift ⟨fun a b : F.ConnectedComponent ↦ a.supp.ncard * b.supp.ncard,
          fun a b ↦ mul_comm _ _⟩ e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ c₁ c₂ =>
      exact natCard_crossEdge_eq_mul (T₀.ne_of_adj he)
  simp_rw [hfactor]
  exact prod_edgeSet_mul_eq_prod_pow_ncard_neighborSet T₀ (fun c ↦ c.supp.ncard)

end ComponentContraction

/-! ### 3. Moon's Forest-Completion Theorem and UST Containment Probability -/

section MoonForestCompletion

/-- **Moon's forest-completion formula (`2 ≤ k` division-free form).** For any finite acyclic graph
`F : SimpleGraph V` with `2 ≤ Fintype.card F.ConnectedComponent`, the number of trees `T` on `V`
containing `F` is `(Fintype.card V) ^ (Fintype.card F.ConnectedComponent - 2) *
∏ c : F.ConnectedComponent, c.supp.ncard`. -/
theorem IsAcyclic.natCard_isTree_le_of_two_le_card_connectedComponent {V : Type*} [Fintype V]
    {F : SimpleGraph V} [Fintype F.ConnectedComponent] (hF : F.IsAcyclic)
    (hk : 2 ≤ Fintype.card F.ConnectedComponent) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ F ≤ T} =
      (Fintype.card V) ^ (Fintype.card F.ConnectedComponent - 2) *
        ∏ c : F.ConnectedComponent, c.supp.ncard := by
  classical
  let C := F.ConnectedComponent
  let k := Fintype.card C
  have hk' : 2 ≤ Fintype.card C := hk
  have _ : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let TreeC := {T₀ : SimpleGraph C // T₀.IsTree}
  let proj : {T : SimpleGraph V // T.IsTree ∧ F ≤ T} → TreeC :=
    fun T ↦ ⟨contractComponents F T.1, T.2.1.contractComponents_of_le T.2.2⟩
  have hproj_fib : ∀ T₀ : TreeC,
      {T : {T : SimpleGraph V // T.IsTree ∧ F ≤ T} // proj T = T₀} ≃
        {T : SimpleGraph V // T.IsTree ∧ F ≤ T ∧ contractComponents F T = T₀.1} :=
    fun T₀ ↦
      { toFun := fun ⟨⟨T, hT, hFT⟩, hp⟩ ↦ ⟨T, hT, hFT, congrArg Subtype.val hp⟩
        invFun := fun ⟨T, hT, hFT, hc⟩ ↦ ⟨⟨T, hT, hFT⟩, Subtype.ext hc⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv proj), Nat.card_sigma]
  have hfib_eq : ∀ T₀ : TreeC,
      Nat.card {T : {T : SimpleGraph V // T.IsTree ∧ F ≤ T} // proj T = T₀} =
        (∏ c : C, c.supp.ncard ^ ((T₀.1.neighborSet c).ncard - 1)) *
          ∏ c : C, c.supp.ncard := by
    intro T₀
    rw [Nat.card_congr (hproj_fib T₀), hF.natCard_isTree_le_contractComponents_eq T₀.2,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    have hpos : 1 ≤ (T₀.1.neighborSet c).ncard := T₀.2.pos_ncard_neighborSet c
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  simp_rw [hfib_eq, ← Finset.sum_mul]
  congr 1
  let Anti := ↥(Finset.piAntidiag (Finset.univ : Finset C) (k - 2))
  let degMap : TreeC → Anti :=
    fun T₀ ↦ ⟨fun c ↦ (T₀.1.neighborSet c).ncard - 1,
      Finset.mem_piAntidiag.mpr ⟨T₀.2.sum_ncard_neighborSet_sub_one,
        fun c _ ↦ Finset.mem_univ c⟩⟩
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv degMap), Fintype.sum_sigma]
  have hdeg_sum : ∀ f : Anti,
      (∑ x : {T₀ : TreeC // degMap T₀ = f},
        ∏ c : C, c.supp.ncard ^ ((x.1.1.neighborSet c).ncard - 1)) =
        Nat.multinomial Finset.univ f.1 * ∏ c : C, c.supp.ncard ^ (f.1 c) := by
    intro f
    have hconst : ∀ x : {T₀ : TreeC // degMap T₀ = f},
        (∏ c : C, c.supp.ncard ^ ((x.1.1.neighborSet c).ncard - 1)) =
          ∏ c : C, c.supp.ncard ^ (f.1 c) := by
      intro x
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      have hc : (x.1.1.neighborSet c).ncard - 1 = f.1 c :=
        congrFun (congrArg Subtype.val x.2) c
      rw [hc]
    simp_rw [hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    have hfib_deg : {T₀ : TreeC // degMap T₀ = f} ≃
        {T₀ : SimpleGraph C // T₀.IsTree ∧ ∀ c, (T₀.neighborSet c).ncard = f.1 c + 1} :=
      { toFun := fun ⟨⟨T₀, hT₀⟩, hm⟩ ↦ ⟨T₀, hT₀, fun c ↦ by
          have hc : (T₀.neighborSet c).ncard - 1 = f.1 c :=
            congrFun (congrArg Subtype.val hm) c
          have hpos := hT₀.pos_ncard_neighborSet c
          omega⟩
        invFun := fun ⟨T₀, hT₀, hf⟩ ↦ ⟨⟨T₀, hT₀⟩, Subtype.ext <| funext fun c ↦ by
          dsimp only [degMap]
          rw [hf c]
          rfl⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_congr hfib_deg,
      natCard_isTree_ncard_neighborSet_eq_succ hk' f.1,
      ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_piAntidiag.mp f.2).1).elim)]
  have hsum_eq :
      (∑ f : Anti, ∑ x : {T₀ : TreeC // degMap T₀ = f},
        ∏ c : C,
          c.supp.ncard ^
            ((((Equiv.sigmaFiberEquiv degMap) ⟨f, x⟩).1.neighborSet c).ncard - 1)) =
      ∑ f : Anti, Nat.multinomial Finset.univ f.1 * ∏ c : C, c.supp.ncard ^ (f.1 c) :=
    Finset.sum_congr rfl fun f _ ↦ hdeg_sum f
  rw [hsum_eq, Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset C) (k - 2))
    (fun f ↦ Nat.multinomial Finset.univ f * ∏ c : C, c.supp.ncard ^ (f c))]
  have hmult := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset C)
    (fun c : C ↦ c.supp.ncard) (k - 2)
  rw [F.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card] at hmult
  exact hmult.symm

/-- **Moon's forest-completion formula (disconnected form).** For any finite nonempty vertex type
`V` and disconnected acyclic graph `F : SimpleGraph V`, the number of labeled trees `T` on `V`
containing `F` equals
`(Fintype.card V) ^ (Fintype.card F.ConnectedComponent - 2) *
  ∏ c : F.ConnectedComponent, c.supp.ncard`. -/
theorem IsAcyclic.natCard_isTree_le_of_not_connected {V : Type*} [Fintype V] [Nonempty V]
    {F : SimpleGraph V} [Fintype F.ConnectedComponent] (hF : F.IsAcyclic) (hconn : ¬ F.Connected) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ F ≤ T} =
      (Fintype.card V) ^ (Fintype.card F.ConnectedComponent - 2) *
        ∏ c : F.ConnectedComponent, c.supp.ncard := by
  have _ : Nonempty F.ConnectedComponent := ‹Nonempty V›.map F.connectedComponentMk
  have hpos : 0 < Fintype.card F.ConnectedComponent := Fintype.card_pos
  have hne1 : Fintype.card F.ConnectedComponent ≠ 1 := by
    intro h1
    have _ : Subsingleton F.ConnectedComponent :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hconn (Connected.mk fun u v ↦ ConnectedComponent.exact (Subsingleton.elim _ _))
  exact hF.natCard_isTree_le_of_two_le_card_connectedComponent (by omega)

/-- **Moon's forest-completion theorem.** For any finite nonempty vertex type `V` and acyclic
simple graph `F : SimpleGraph V`,
`Fintype.card V * Nat.card {T : SimpleGraph V // T.IsTree ∧ F ≤ T} =
  (Fintype.card V) ^ (Fintype.card F.ConnectedComponent - 1) *
    ∏ c : F.ConnectedComponent, c.supp.ncard`. -/
theorem IsAcyclic.mul_natCard_isTree_le {V : Type*} [Fintype V] [Nonempty V]
    {F : SimpleGraph V} [Fintype F.ConnectedComponent] (hF : F.IsAcyclic) :
    Fintype.card V * Nat.card {T : SimpleGraph V // T.IsTree ∧ F ≤ T} =
      (Fintype.card V) ^ (Fintype.card F.ConnectedComponent - 1) *
        ∏ c : F.ConnectedComponent, c.supp.ncard := by
  by_cases hconn : F.Connected
  · have htree : F.IsTree := ⟨hconn, hF⟩
    rw [htree.natCard_isTree_le, mul_one]
    let c₀ : F.ConnectedComponent := F.connectedComponentMk ‹Nonempty V›.some
    let instUnique : Unique F.ConnectedComponent :=
      { default := c₀
        uniq := fun c ↦ by
          obtain ⟨v, rfl⟩ := Quot.exists_rep c
          exact ConnectedComponent.sound (hconn v _) }
    have hcard1 : Fintype.card F.ConnectedComponent = 1 := Fintype.card_unique
    have hprod_eq_sum : (∏ c : F.ConnectedComponent, c.supp.ncard) =
        ∑ c : F.ConnectedComponent, c.supp.ncard := by
      rw [Fintype.prod_unique, Fintype.sum_unique]
    rw [hcard1, Nat.sub_self, pow_zero, one_mul, hprod_eq_sum,
      F.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card]
  · have _ : Nonempty F.ConnectedComponent := ‹Nonempty V›.map F.connectedComponentMk
    have hpos : 0 < Fintype.card F.ConnectedComponent := Fintype.card_pos
    have hne1 : Fintype.card F.ConnectedComponent ≠ 1 := by
      intro h1
      have _ : Subsingleton F.ConnectedComponent :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact hconn (Connected.mk fun u v ↦ ConnectedComponent.exact (Subsingleton.elim _ _))
    have hk2 : 2 ≤ Fintype.card F.ConnectedComponent := by omega
    rw [hF.natCard_isTree_le_of_not_connected hconn, ← mul_assoc, ← pow_succ']
    have hexp : Fintype.card F.ConnectedComponent - 2 + 1 =
        Fintype.card F.ConnectedComponent - 1 := by omega
    rw [hexp]

/-- `Set.ncard` form of Moon's forest-completion theorem. -/
theorem IsAcyclic.mul_ncard_setOf_isTree_le {V : Type*} [Fintype V] [Nonempty V]
    {F : SimpleGraph V} [Fintype F.ConnectedComponent] (hF : F.IsAcyclic) :
    Fintype.card V * {T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard =
      (Fintype.card V) ^ (Fintype.card F.ConnectedComponent - 1) *
        ∏ c : F.ConnectedComponent, c.supp.ncard := by
  rw [← Nat.card_coe_set_eq]
  exact hF.mul_natCard_isTree_le

/-- The complete graph `⊤ : SimpleGraph V` on a finite nonempty vertex type `V` has exactly
`(Fintype.card V) ^ (Fintype.card V - 2)` spanning trees. -/
theorem card_spanningTrees_top (V : Type*) [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).spanningTrees.card = (Fintype.card V) ^ (Fintype.card V - 2) := by
  rw [← Set.ncard_coe_finset]
  have hset : ((⊤ : SimpleGraph V).spanningTrees : Set (SimpleGraph V)) =
      {T : SimpleGraph V | T.IsTree} := by
    ext T
    simp [mem_spanningTrees_iff]
  rw [hset, ncard_setOf_isTree V, Nat.card_eq_fintype_card]

/-- **Uniform spanning tree forest-containment probability (`uniformSpanningTree` form).** For any
finite nonempty vertex type `V` and acyclic simple graph `F : SimpleGraph V`, the probability that
a uniform spanning tree of `K_V = (⊤ : SimpleGraph V)` contains `F` equals
`(∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ)) / (Fintype.card V : ℝ) ^ F.edgeFinset.card`. -/
theorem IsAcyclic.uniformSpanningTree_top_real_le {V : Type*} [Fintype V] [Nonempty V]
    {F : SimpleGraph V} [DecidableRel F.Adj] [Fintype F.ConnectedComponent] (hF : F.IsAcyclic) :
    ((⊤ : SimpleGraph V).uniformSpanningTree).real {T | F ≤ T} =
      (∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ)) /
        (Fintype.card V : ℝ) ^ F.edgeFinset.card := by
  rw [uniformSpanningTree_real_apply, card_spanningTrees_top V]
  have hevent : {T ∈ ((⊤ : SimpleGraph V).spanningTrees : Set (SimpleGraph V)) |
      T ∈ {T : SimpleGraph V | F ≤ T}} = {T : SimpleGraph V | T.IsTree ∧ F ≤ T} := by
    ext T
    simp [mem_spanningTrees_iff]
  rw [hevent, ← Nat.card_coe_set_eq]
  set n : ℕ := Fintype.card V
  set k : ℕ := Fintype.card F.ConnectedComponent
  set m : ℕ := F.edgeFinset.card
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have _ : Nonempty F.ConnectedComponent := ‹Nonempty V›.map F.connectedComponentMk
  have hk_pos : 0 < k := Fintype.card_pos
  have hmk : m + k = n := hF.card_edgeFinset_add_card_connectedComponent
  have hmoon : (n : ℝ) * (Nat.card {T : SimpleGraph V // T.IsTree ∧ F ≤ T} : ℝ) =
      (n : ℝ) ^ (k - 1) * ∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ) := by
    exact_mod_cast hF.mul_natCard_isTree_le
  rw [Nat.cast_pow, div_eq_div_iff (pow_ne_zero _ hn_ne) (pow_ne_zero _ hn_ne)]
  refine mul_left_cancel₀ hn_ne ?_
  calc
    (n : ℝ) * ((Nat.card {T : SimpleGraph V // T.IsTree ∧ F ≤ T} : ℝ) * (n : ℝ) ^ m)
      = ((n : ℝ) * (Nat.card {T : SimpleGraph V // T.IsTree ∧ F ≤ T} : ℝ)) * (n : ℝ) ^ m :=
        (mul_assoc _ _ _).symm
    _ = ((n : ℝ) ^ (k - 1) * ∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ)) * (n : ℝ) ^ m := by
        rw [hmoon]
    _ = (∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ)) * ((n : ℝ) ^ (k - 1) * (n : ℝ) ^ m) := by
        ring
    _ = (∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ)) * (n : ℝ) ^ (k - 1 + m) := by
        rw [← pow_add]
    _ = (n : ℝ) * ((∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ)) * (n : ℝ) ^ (n - 2)) := by
        by_cases hn1 : n = 1
        · rw [hn1]
          simp
        · have hexp : k - 1 + m = (n - 2) + 1 := by omega
          rw [hexp, pow_succ]
          ring

/-- **Uniform spanning tree forest-containment probability (`ProbabilityTheory.uniformOn` form).**
For any finite nonempty vertex type `V` and acyclic simple graph `F : SimpleGraph V`, the
probability under `ProbabilityTheory.uniformOn ((⊤ : SimpleGraph V).spanningTrees : Set _)` of
`{T | F ≤ T}` equals
`(∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ)) / (Fintype.card V : ℝ) ^ F.edgeFinset.card`. -/
theorem IsAcyclic.uniformOn_spanningTrees_top_real_le {V : Type*} [Fintype V] [Nonempty V]
    {F : SimpleGraph V} [DecidableRel F.Adj] [Fintype F.ConnectedComponent] (hF : F.IsAcyclic) :
    (ProbabilityTheory.uniformOn ((⊤ : SimpleGraph V).spanningTrees : Set (SimpleGraph V))).real
        {T | F ≤ T} =
      (∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ)) /
        (Fintype.card V : ℝ) ^ F.edgeFinset.card := by
  rw [← uniformSpanningTree_def]
  exact hF.uniformSpanningTree_top_real_le

/-- If `F` is not acyclic, the probability that a uniform spanning tree of `⊤` contains `F` is `0`
(`uniformSpanningTree` form). -/
theorem not_isAcyclic_uniformSpanningTree_top_real_le_eq_zero {V : Type*} [Fintype V]
    {F : SimpleGraph V} (hF : ¬ F.IsAcyclic) :
    ((⊤ : SimpleGraph V).uniformSpanningTree).real {T | F ≤ T} = 0 := by
  rw [uniformSpanningTree_real_apply]
  have hempty : {T ∈ ((⊤ : SimpleGraph V).spanningTrees : Set (SimpleGraph V)) |
      T ∈ {T : SimpleGraph V | F ≤ T}} = ∅ := by
    ext T
    simp only [Finset.mem_coe, mem_spanningTrees_iff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hT hFT
    exact hF (hT.2.isAcyclic.anti hFT)
  rw [hempty, Set.ncard_empty, Nat.cast_zero, zero_div]

/-- If `F` is not acyclic, the probability that a uniform spanning tree of `⊤` contains `F` is `0`
(`ProbabilityTheory.uniformOn` form). -/
theorem not_isAcyclic_uniformOn_spanningTrees_top_real_le_eq_zero {V : Type*} [Fintype V]
    {F : SimpleGraph V} (hF : ¬ F.IsAcyclic) :
    (ProbabilityTheory.uniformOn ((⊤ : SimpleGraph V).spanningTrees : Set (SimpleGraph V))).real
        {T | F ≤ T} = 0 := by
  rw [← uniformSpanningTree_def]
  exact not_isAcyclic_uniformSpanningTree_top_real_le_eq_zero hF

end MoonForestCompletion

/-! ### 4. Concrete Witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

private lemma isAcyclic_single_edge {V : Type*} {u v : V} (huv : u ≠ v) :
    (SimpleGraph.edge u v).IsAcyclic := by
  rw [← bot_sup_eq (SimpleGraph.edge u v)]
  refine isAcyclic_bot.sup_edge_of_not_reachable ?_
  rintro ⟨p⟩
  cases p with
  | nil => exact huv rfl
  | cons h _ => exact h

private lemma not_connected_of_isolated {V : Type*} {F : SimpleGraph V} {u z : V}
    (huz : u ≠ z) (hiso : ∀ w : V, ¬ F.Adj z w) : ¬ F.Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn z u
  cases p with
  | nil => exact huz rfl
  | cons hadj _ => exact hiso _ hadj

private lemma connectedComponent_equiv_of_reps {V : Type*} {F : SimpleGraph V}
    [Fintype F.ConnectedComponent] {k : ℕ} (r : Fin k → V)
    (hcov : ∀ v : V, ∃ i : Fin k, F.Reachable (r i) v)
    (hdisj : Pairwise fun i j : Fin k ↦ ¬ F.Reachable (r i) (r j)) :
    Nonempty (Fin k ≃ F.ConnectedComponent) ∧
      Fintype.card F.ConnectedComponent = k ∧
      (∏ c : F.ConnectedComponent, c.supp.ncard) =
        ∏ i : Fin k, (F.connectedComponentMk (r i)).supp.ncard := by
  have hbij : Function.Bijective (fun i : Fin k ↦ F.connectedComponentMk (r i)) := by
    refine ⟨fun i j hij ↦ ?_, fun c ↦ ?_⟩
    · by_contra hne
      exact hdisj hne (ConnectedComponent.exact hij)
    · obtain ⟨v, rfl⟩ := Quot.exists_rep c
      obtain ⟨i, hi⟩ := hcov v
      exact ⟨i, ConnectedComponent.sound hi⟩
  let e : Fin k ≃ F.ConnectedComponent := Equiv.ofBijective _ hbij
  refine ⟨⟨e⟩, ?_, ?_⟩
  · rw [← Fintype.card_fin k]
    exact Fintype.card_congr e.symm
  · exact (Equiv.prod_comp e (fun c ↦ c.supp.ncard)).symm

private lemma supp_edge_pair {V : Type*} {u v : V} (huv : u ≠ v) :
    ((SimpleGraph.edge u v).connectedComponentMk u).supp = ({u, v} : Set V) := by
  let F := SimpleGraph.edge u v
  have hadj : F.Adj u v := by simp [F, edge_adj, huv]
  have hmem_walk : ∀ {a b : V} (q : F.Walk a b), a ∈ ({u, v} : Set V) →
      b ∈ ({u, v} : Set V) := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons a₁ b₁ _ hab _ ih =>
      rw [edge_adj] at hab
      rcases hab.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ih (Or.inr rfl)
      · exact ih (Or.inl rfl)
  ext x
  rw [ConnectedComponent.mem_supp_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    obtain ⟨p⟩ := ConnectedComponent.exact hx.symm
    exact hmem_walk p (Or.inl rfl)
  · rintro (rfl | rfl)
    · rfl
    · exact ConnectedComponent.sound hadj.symm.reachable

private lemma supp_isolated {V : Type*} {F : SimpleGraph V} {z : V}
    (hiso : ∀ w : V, ¬ F.Adj z w) :
    (F.connectedComponentMk z).supp = ({z} : Set V) := by
  ext x
  rw [ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ rfl⟩
  obtain ⟨p⟩ := ConnectedComponent.exact hx.symm
  cases p with
  | nil => rfl
  | cons hadj _ => exact (hiso _ hadj).elim

/-- Single edge `s(0, 1)` on `Fin 3`: `k = 2` components of sizes `2` and `1`, yielding `2` tree
completions (`3 * 2 = 3 ^ 1 * 2`). -/
theorem natCard_isTree_edge_fin_three :
    Nat.card {T : SimpleGraph (Fin 3) // T.IsTree ∧ SimpleGraph.edge 0 1 ≤ T} = 2 := by
  classical
  let F : SimpleGraph (Fin 3) := SimpleGraph.edge 0 1
  have hF : F.IsAcyclic := isAcyclic_single_edge (by decide)
  have hiso2 : ∀ w : Fin 3, ¬ F.Adj 2 w := by
    intro w; fin_cases w <;> simp [F, edge_adj]
  have hconn : ¬ F.Connected := not_connected_of_isolated (u := 0) (by decide) hiso2
  have hrep := connectedComponent_equiv_of_reps (F := F) ![0, 2]
    (fun v ↦ by
      fin_cases v
      · exact ⟨0, Reachable.refl _⟩
      · exact ⟨0, (by simp [F, edge_adj] : F.Adj 0 1).reachable⟩
      · exact ⟨1, Reachable.refl _⟩)
    (fun i j hij hr ↦ by
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · obtain ⟨p⟩ := hr.symm
        cases p with
        | cons hadj _ => exact hiso2 _ hadj
      · obtain ⟨p⟩ := hr
        cases p with
        | cons hadj _ => exact hiso2 _ hadj
      · exact hij rfl)
  change Nat.card {T : SimpleGraph (Fin 3) // T.IsTree ∧ F ≤ T} = 2
  rw [hF.natCard_isTree_le_of_not_connected hconn, hrep.2.1, hrep.2.2, Fintype.card_fin,
    Fin.prod_univ_two]
  have hs0 : (F.connectedComponentMk 0).supp.ncard = 2 := by
    rw [supp_edge_pair (by decide : (0 : Fin 3) ≠ 1), Set.ncard_pair (by decide)]
  have hs2 : (F.connectedComponentMk 2).supp.ncard = 1 := by
    rw [supp_isolated hiso2, Set.ncard_singleton]
  simp [hs0, hs2]

/-- Single edge `s(0, 1)` on `Fin 3`: containment probability in a uniform spanning tree of `K₃` is
`2 / 3`. -/
theorem uniformSpanningTree_top_real_edge_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).uniformSpanningTree).real
      {T | SimpleGraph.edge 0 1 ≤ T} = 2 / 3 := by
  rw [uniformSpanningTree_real_apply, card_spanningTrees_top (Fin 3), Fintype.card_fin]
  have hevent : {T ∈ ((⊤ : SimpleGraph (Fin 3)).spanningTrees : Set (SimpleGraph (Fin 3))) |
      T ∈ {T : SimpleGraph (Fin 3) | SimpleGraph.edge 0 1 ≤ T}} =
        {T : SimpleGraph (Fin 3) | T.IsTree ∧ SimpleGraph.edge 0 1 ≤ T} := by
    ext T; simp [mem_spanningTrees_iff]
  have hcard : {T : SimpleGraph (Fin 3) | T.IsTree ∧ SimpleGraph.edge 0 1 ≤ T}.ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact natCard_isTree_edge_fin_three
  rw [hevent, hcard]
  norm_num

/-- Single edge `s(0, 1)` on `Fin 4`: `k = 3` components of sizes `2, 1, 1`, yielding `8` tree
completions (`4 * 8 = 4 ^ 2 * 2`). -/
theorem natCard_isTree_edge_fin_four :
    Nat.card {T : SimpleGraph (Fin 4) // T.IsTree ∧ SimpleGraph.edge 0 1 ≤ T} = 8 := by
  classical
  let F : SimpleGraph (Fin 4) := SimpleGraph.edge 0 1
  have hF : F.IsAcyclic := isAcyclic_single_edge (by decide)
  have hiso2 : ∀ w : Fin 4, ¬ F.Adj 2 w := by
    intro w; fin_cases w <;> simp [F, edge_adj]
  have hiso3 : ∀ w : Fin 4, ¬ F.Adj 3 w := by
    intro w; fin_cases w <;> simp [F, edge_adj]
  have hconn : ¬ F.Connected := not_connected_of_isolated (u := 0) (by decide) hiso2
  have hrep := connectedComponent_equiv_of_reps (F := F) ![0, 2, 3]
    (fun v ↦ by
      fin_cases v
      · exact ⟨0, Reachable.refl _⟩
      · exact ⟨0, (by simp [F, edge_adj] : F.Adj 0 1).reachable⟩
      · exact ⟨1, Reachable.refl _⟩
      · exact ⟨2, Reachable.refl _⟩)
    (fun i j hij hr ↦ by
      fin_cases i <;> fin_cases j <;> try exact hij rfl
      · obtain ⟨p⟩ := hr.symm
        cases p with
        | cons hadj _ => exact hiso2 _ hadj
      · obtain ⟨p⟩ := hr.symm
        cases p with
        | cons hadj _ => exact hiso3 _ hadj
      · obtain ⟨p⟩ := hr
        cases p with
        | cons hadj _ => exact hiso2 _ hadj
      · obtain ⟨p⟩ := hr
        cases p with
        | cons hadj _ => exact hiso2 _ hadj
      · obtain ⟨p⟩ := hr
        cases p with
        | cons hadj _ => exact hiso3 _ hadj
      · obtain ⟨p⟩ := hr
        cases p with
        | cons hadj _ => exact hiso3 _ hadj)
  change Nat.card {T : SimpleGraph (Fin 4) // T.IsTree ∧ F ≤ T} = 8
  rw [hF.natCard_isTree_le_of_not_connected hconn, hrep.2.1, hrep.2.2, Fintype.card_fin,
    Fin.prod_univ_three]
  have hs0 : (F.connectedComponentMk 0).supp.ncard = 2 := by
    rw [supp_edge_pair (by decide : (0 : Fin 4) ≠ 1), Set.ncard_pair (by decide)]
  have hs2 : (F.connectedComponentMk 2).supp.ncard = 1 := by
    rw [supp_isolated hiso2, Set.ncard_singleton]
  have hs3 : (F.connectedComponentMk 3).supp.ncard = 1 := by
    rw [supp_isolated hiso3, Set.ncard_singleton]
  simp [hs0, hs2, hs3]

/-- Single edge `s(0, 1)` on `Fin 4`: containment probability in a uniform spanning tree of `K₄` is
`8 / 16 = 1 / 2`. -/
theorem uniformSpanningTree_top_real_edge_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).uniformSpanningTree).real
      {T | SimpleGraph.edge 0 1 ≤ T} = 1 / 2 := by
  rw [uniformSpanningTree_real_apply, card_spanningTrees_top (Fin 4), Fintype.card_fin]
  have hevent : {T ∈ ((⊤ : SimpleGraph (Fin 4)).spanningTrees : Set (SimpleGraph (Fin 4))) |
      T ∈ {T : SimpleGraph (Fin 4) | SimpleGraph.edge 0 1 ≤ T}} =
        {T : SimpleGraph (Fin 4) | T.IsTree ∧ SimpleGraph.edge 0 1 ≤ T} := by
    ext T; simp [mem_spanningTrees_iff]
  have hcard : {T : SimpleGraph (Fin 4) | T.IsTree ∧ SimpleGraph.edge 0 1 ≤ T}.ncard = 8 := by
    rw [← Nat.card_coe_set_eq]
    exact natCard_isTree_edge_fin_four
  rw [hevent, hcard]
  norm_num

/-- Disjoint two-edge matching `{s(0, 1), s(2, 3)}` on `Fin 4`: `k = 2` components of sizes `2` and
`2`, yielding `4` tree completions (`4 * 4 = 4 ^ 1 * 4`). -/
theorem natCard_isTree_matching_fin_four :
    Nat.card {T : SimpleGraph (Fin 4) //
      T.IsTree ∧ SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 2 3 ≤ T} = 4 := by
  classical
  let F : SimpleGraph (Fin 4) := SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 2 3
  have hiso2_e01 : ∀ w : Fin 4, ¬ (SimpleGraph.edge (0 : Fin 4) 1).Adj 2 w := by
    intro w; fin_cases w <;> simp [edge_adj]
  have hF : F.IsAcyclic := by
    refine (isAcyclic_single_edge (by decide : (0 : Fin 4) ≠ 1)).sup_edge_of_not_reachable ?_
    rintro ⟨p⟩
    cases p with
    | cons hadj _ => exact hiso2_e01 _ hadj
  have hclosed01 : ∀ {a b : Fin 4}, F.Walk a b → a ∈ ({0, 1} : Set (Fin 4)) →
      b ∈ ({0, 1} : Set (Fin 4)) := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons a₁ b₁ _ hab _ ih =>
      refine ih ?_
      fin_cases a₁ <;> fin_cases b₁ <;>
        simp_all [F, sup_adj, edge_adj]
  have hnot_reach_02 : ¬ F.Reachable 0 2 := by
    rintro ⟨p⟩
    have h2 := hclosed01 p (by simp)
    simp at h2
  have hconn : ¬ F.Connected := fun hc ↦ hnot_reach_02 (hc 0 2)
  have hrep := connectedComponent_equiv_of_reps (F := F) ![0, 2]
    (fun v ↦ by
      fin_cases v
      · exact ⟨0, Reachable.refl _⟩
      · exact ⟨0, (by simp [F, sup_adj, edge_adj] : F.Adj 0 1).reachable⟩
      · exact ⟨1, Reachable.refl _⟩
      · exact ⟨1, (by simp [F, sup_adj, edge_adj] : F.Adj 2 3).reachable⟩)
    (fun i j hij hr ↦ by
      fin_cases i <;> fin_cases j <;> try exact hij rfl
      · exact hnot_reach_02 hr
      · exact hnot_reach_02 hr.symm)
  have hsupp0 : (F.connectedComponentMk 0).supp = ({0, 1} : Set (Fin 4)) := by
    ext x
    rw [ConnectedComponent.mem_supp_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨p⟩ := ConnectedComponent.exact hx.symm
      exact hclosed01 p (Or.inl rfl)
    · rintro (rfl | rfl)
      · rfl
      · exact ConnectedComponent.sound (by simp [F, sup_adj, edge_adj] : F.Adj 1 0).reachable
  have hsupp2 : (F.connectedComponentMk 2).supp = ({2, 3} : Set (Fin 4)) := by
    ext x
    rw [ConnectedComponent.mem_supp_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨p⟩ := ConnectedComponent.exact hx
      by_contra hnot
      have hx01 : x ∈ ({0, 1} : Set (Fin 4)) := by
        fin_cases x <;> simp_all
      have h201 := hclosed01 p hx01
      simp at h201
    · rintro (rfl | rfl)
      · rfl
      · exact ConnectedComponent.sound (by simp [F, sup_adj, edge_adj] : F.Adj 3 2).reachable
  change Nat.card {T : SimpleGraph (Fin 4) // T.IsTree ∧ F ≤ T} = 4
  rw [hF.natCard_isTree_le_of_not_connected hconn, hrep.2.1, hrep.2.2, Fintype.card_fin,
    Fin.prod_univ_two]
  have hs0 : (F.connectedComponentMk 0).supp.ncard = 2 := by
    rw [hsupp0, Set.ncard_pair (by decide)]
  have hs2 : (F.connectedComponentMk 2).supp.ncard = 2 := by
    rw [hsupp2, Set.ncard_pair (by decide)]
  simp [hs0, hs2]

/-- Disjoint two-edge matching `{s(0, 1), s(2, 3)}` on `Fin 4`: containment probability in a
uniform spanning tree of `K₄` is `4 / 16 = 1 / 4`. -/
theorem uniformSpanningTree_top_real_matching_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).uniformSpanningTree).real
      {T | SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 2 3 ≤ T} = 1 / 4 := by
  rw [uniformSpanningTree_real_apply, card_spanningTrees_top (Fin 4), Fintype.card_fin]
  have hevent : {T ∈ ((⊤ : SimpleGraph (Fin 4)).spanningTrees : Set (SimpleGraph (Fin 4))) |
      T ∈ {T : SimpleGraph (Fin 4) | SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 2 3 ≤ T}} =
        {T : SimpleGraph (Fin 4) |
          T.IsTree ∧ SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 2 3 ≤ T} := by
    ext T; simp [mem_spanningTrees_iff]
  have hcard : {T : SimpleGraph (Fin 4) |
      T.IsTree ∧ SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 2 3 ≤ T}.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]
    exact natCard_isTree_matching_fin_four
  rw [hevent, hcard]
  norm_num

private lemma not_isAcyclic_top_fin_three_aux : ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic := by
  intro hacyc
  have hle := hacyc.ncard_edgeSet_add_one_le_card
  rw [← (⊤ : SimpleGraph (Fin 3)).coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two, Nat.card_fin, Fintype.card_fin] at hle
  norm_num at hle

/-- The triangle `⊤` on `Fin 3` is non-acyclic and admits `0` tree completions. -/
theorem natCard_isTree_top_fin_three :
    Nat.card {T : SimpleGraph (Fin 3) // T.IsTree ∧ (⊤ : SimpleGraph (Fin 3)) ≤ T} = 0 :=
  not_isAcyclic_natCard_isTree_le_eq_zero not_isAcyclic_top_fin_three_aux

/-- The triangle `⊤` on `Fin 3` has containment probability `0` under the uniform spanning tree of
`K₃`. -/
theorem uniformSpanningTree_top_real_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).uniformSpanningTree).real
      {T | (⊤ : SimpleGraph (Fin 3)) ≤ T} = 0 :=
  not_isAcyclic_uniformSpanningTree_top_real_le_eq_zero not_isAcyclic_top_fin_three_aux

end Witnesses

end SimpleGraph
