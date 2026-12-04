module

public import PaperLib.Combinatorics.Digraph.Arborescence
public import PaperLib.Combinatorics.SimpleGraph.WeightedTreeSubdivision
public import PaperLib.Combinatorics.SimpleGraph.LeafPower
public import PaperLib.Combinatorics.SimpleGraph.SubtreeModel

/-!
# Rooted Directed Path Graphs and Leaf Powers

This module develops rooted directed path intersection models (`SimpleGraph.IsRDPModel`,
`SimpleGraph.IsRDPGraph`), universe reduction and chordality via subtree models, and the theorem
of Brandstädt–Hundt–Mancini–Wagner (2010) that every finite RDP graph is a leaf power, proved
under standard Lean axioms:

1. **Rooted directed path models (`SimpleGraph.IsRDPModel`, `SimpleGraph.IsRDPGraph`)**:
   structural covariance (`comap_digraphIso`, `map_iso`, `induce`), small ancestor-closure universe
   reduction (`IsRDPModel.isRDPGraph`), chordality via subtree models (`IsRDPModel.isSubtreeModel`,
   `IsRDPModel.isChordal`, `IsRDPGraph.isChordal`), and invariance under isomorphisms, induced
   subgraphs, and induced embeddings.
2. **Brandstädt–Hundt–Mancini–Wagner (2010), Theorem 5 (`IsRDPModel.exists_isRSModel`,
   `IsRDPGraph.isLeafPower`)**:
   explicit radial subtree model embedding in the exponentially weighted subdivision of the
   underlying tree `F.toSimpleGraphInclusive`, proving that every finite graph admitting an RDP
   model (in particular every finite RDP graph) is a leaf power.
3. **Concrete positive and negative witnesses**:
   `⊤`, `completeGraph (Fin 4)`, and `pathGraph 3` are RDP graphs (hence leaf powers), whereas
   `cycleGraph 4` admits no RDP model and is not an RDP graph.

## Main declarations

* `SimpleGraph.IsRDPModel`, `SimpleGraph.isRDPModel_def`, `SimpleGraph.isRDPModel_iff`,
  `SimpleGraph.IsRDPGraph`, `SimpleGraph.isRDPGraph_def`, `SimpleGraph.isRDPGraph_iff`
* `SimpleGraph.IsRDPModel.isSubtreeModel`, `SimpleGraph.IsRDPModel.isChordal`,
  `SimpleGraph.IsRDPModel.isRDPGraph`, `SimpleGraph.IsRDPGraph.isChordal`,
  `SimpleGraph.Iso.isRDPGraph_iff`, `SimpleGraph.IsRDPGraph.induce`,
  `SimpleGraph.Embedding.isRDPGraph`
* `SimpleGraph.IsRDPModel.exists_isRSModel`, `SimpleGraph.IsRDPModel.isLeafPower`,
  `SimpleGraph.IsRDPGraph.isLeafPower`
* `SimpleGraph.isRDPGraph_top`, `SimpleGraph.isRDPGraph_completeGraph_fin_four`,
  `SimpleGraph.isLeafPower_completeGraph_fin_four`, `SimpleGraph.isRDPGraph_pathGraph_three`,
  `SimpleGraph.isLeafPower_pathGraph_three`, `SimpleGraph.not_isRDPModel_cycleGraph_four`,
  `SimpleGraph.not_isRDPGraph_cycleGraph_four`
-/

public section

open Finset Function Relation

universe u v w

namespace SimpleGraph

section RDPModels

variable {V : Type u} {W : Type*} {I : Type v} {J : Type*}
  {G : SimpleGraph V} {H : SimpleGraph W} {F : Digraph I} {E : Digraph J}
  {r : I} {top bot : V → I}

/-- `(F, r, top, bot)` is a *rooted directed path model* (RDP model) of `G` if `F` is an
arborescence rooted at `r`, each `bot v` is reachable from `top v` in `F`, and distinct vertices
`u ≠ v` are adjacent in `G` if and only if the directed paths `F.directedPathVerts (top u) (bot u)`
and `F.directedPathVerts (top v) (bot v)` share at least one vertex. -/
def IsRDPModel (G : SimpleGraph V) (F : Digraph I) (r : I) (top bot : V → I) : Prop :=
  F.IsArborescence r ∧ (∀ v : V, ReflTransGen F.Adj (top v) (bot v)) ∧
    ∀ ⦃u v : V⦄, u ≠ v →
      (G.Adj u v ↔
        ((F.directedPathVerts (top u) (bot u)) ∩ (F.directedPathVerts (top v) (bot v))).Nonempty)

/-- Definitional unfolding of `SimpleGraph.IsRDPModel`. -/
lemma isRDPModel_def (G : SimpleGraph V) (F : Digraph I) (r : I) (top bot : V → I) :
    G.IsRDPModel F r top bot =
      (F.IsArborescence r ∧ (∀ v : V, ReflTransGen F.Adj (top v) (bot v)) ∧
        ∀ ⦃u v : V⦄, u ≠ v →
          (G.Adj u v ↔
            ((F.directedPathVerts (top u) (bot u)) ∩
              (F.directedPathVerts (top v) (bot v))).Nonempty)) := by
  unfold IsRDPModel
  rfl

/-- Characterization of `SimpleGraph.IsRDPModel`. -/
@[simp, grind =]
theorem isRDPModel_iff {G : SimpleGraph V} {F : Digraph I} {r : I} {top bot : V → I} :
    G.IsRDPModel F r top bot ↔
      F.IsArborescence r ∧ (∀ v : V, ReflTransGen F.Adj (top v) (bot v)) ∧
        ∀ ⦃u v : V⦄, u ≠ v →
          (G.Adj u v ↔
            ((F.directedPathVerts (top u) (bot u)) ∩
              (F.directedPathVerts (top v) (bot v))).Nonempty) := by
  unfold IsRDPModel
  rfl

/-- The host digraph of an RDP model is an arborescence rooted at `r`. -/
theorem IsRDPModel.isArborescence (h : G.IsRDPModel F r top bot) : F.IsArborescence r := h.1

/-- Every vertex `v : V` in an RDP model satisfies `ReflTransGen F.Adj (top v) (bot v)`. -/
theorem IsRDPModel.reflTransGen (h : G.IsRDPModel F r top bot) (v : V) :
    ReflTransGen F.Adj (top v) (bot v) :=
  h.2.1 v

/-- In an RDP model, distinct vertices `u ≠ v` are adjacent in `G` iff their directed paths
intersect. -/
theorem IsRDPModel.adj_iff (h : G.IsRDPModel F r top bot) {u v : V} (hne : u ≠ v) :
    G.Adj u v ↔
      ((F.directedPathVerts (top u) (bot u)) ∩ (F.directedPathVerts (top v) (bot v))).Nonempty :=
  h.2.2 hne

/-- Adjacent vertices in `G` have intersecting directed paths in any RDP model. -/
theorem IsRDPModel.inter_nonempty_of_adj (h : G.IsRDPModel F r top bot) {u v : V}
    (hadj : G.Adj u v) :
    ((F.directedPathVerts (top u) (bot u)) ∩ (F.directedPathVerts (top v) (bot v))).Nonempty :=
  (h.adj_iff hadj.ne).mp hadj

/-- Pulling back an RDP model along a digraph isomorphism `φ : E.Iso F` preserves `IsRDPModel`. -/
theorem IsRDPModel.comap_digraphIso (h : G.IsRDPModel F r top bot) (φ : E.Iso F) :
    G.IsRDPModel E (φ.symm r) (fun v ↦ φ.symm (top v)) (fun v ↦ φ.symm (bot v)) := by
  have hmap_rt : ∀ {a b : I}, ReflTransGen F.Adj a b →
      ReflTransGen E.Adj (φ.symm a) (φ.symm b) := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (φ.symm.map_rel_iff.mpr hadj)
  refine SimpleGraph.isRDPModel_iff.mpr
    ⟨(φ.isArborescence_iff (φ.symm r)).mpr
        (by simpa only [RelIso.apply_symm_apply] using h.isArborescence),
      fun v ↦ hmap_rt (h.reflTransGen v), fun u v hne ↦ ?_⟩
  rw [h.adj_iff hne]
  constructor
  · rintro ⟨x, hx₁, hx₂⟩
    refine ⟨φ.symm x, ?_, ?_⟩
    · rw [← φ.mem_directedPathVerts_iff, RelIso.apply_symm_apply, RelIso.apply_symm_apply,
        RelIso.apply_symm_apply]
      exact hx₁
    · rw [← φ.mem_directedPathVerts_iff, RelIso.apply_symm_apply, RelIso.apply_symm_apply,
        RelIso.apply_symm_apply]
      exact hx₂
  · rintro ⟨y, hy₁, hy₂⟩
    refine ⟨φ y, ?_, ?_⟩
    · simpa only [RelIso.apply_symm_apply] using (φ.mem_directedPathVerts_iff).mpr hy₁
    · simpa only [RelIso.apply_symm_apply] using (φ.mem_directedPathVerts_iff).mpr hy₂

/-- Transporting an RDP model along a graph isomorphism `e : G ≃g H`. -/
theorem IsRDPModel.map_iso (h : G.IsRDPModel F r top bot) (e : G ≃g H) :
    H.IsRDPModel F r (fun w ↦ top (e.symm w)) (fun w ↦ bot (e.symm w)) := by
  refine SimpleGraph.isRDPModel_iff.mpr
    ⟨h.isArborescence, fun w ↦ h.reflTransGen (e.symm w), fun u v hne ↦ ?_⟩
  rw [← e.symm.map_adj_iff]
  exact h.adj_iff (e.symm.injective.ne hne)

/-- Restricting an RDP model of `G` to `S : Set V` yields an RDP model of `G.induce S`. -/
theorem IsRDPModel.induce (h : G.IsRDPModel F r top bot) (S : Set V) :
    (G.induce S).IsRDPModel F r (fun v : S ↦ top v.1) (fun v : S ↦ bot v.1) :=
  SimpleGraph.isRDPModel_iff.mpr ⟨h.isArborescence, fun v ↦ h.reflTransGen v.1,
    fun _ _ hne ↦ h.adj_iff (Subtype.coe_ne_coe.mpr hne)⟩

/-- Every RDP model `(F, r, top, bot)` induces a subtree intersection model of `G` in the
underlying tree `F.toSimpleGraphInclusive`. -/
theorem IsRDPModel.isSubtreeModel (h : G.IsRDPModel F r top bot) :
    G.IsSubtreeModel F.toSimpleGraphInclusive
      (fun v ↦ h.isArborescence.isTree_toSimpleGraphInclusive.pathSubgraph (top v) (bot v)) := by
  let hT := h.isArborescence.isTree_toSimpleGraphInclusive
  refine SimpleGraph.isSubtreeModel_iff.mpr
    ⟨hT, fun v ↦ hT.isSubtree_pathSubgraph (top v) (bot v), fun u v hne ↦ ?_⟩
  rw [h.adj_iff hne, h.isArborescence.verts_pathSubgraph_eq_directedPathVerts (h.reflTransGen u),
    h.isArborescence.verts_pathSubgraph_eq_directedPathVerts (h.reflTransGen v)]

/-- Every graph admitting an RDP model is chordal. -/
theorem IsRDPModel.isChordal (h : G.IsRDPModel F r top bot) : G.IsChordal :=
  h.isSubtreeModel.isChordal

/-- A simple graph `G : SimpleGraph V` (`V : Type u`) is a *rooted directed path graph* (RDP graph)
if it admits an RDP model over some index type `I : Type u` in the same universe as `V`. -/
def IsRDPGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (I : Type u) (F : Digraph I) (r : I) (top bot : V → I), G.IsRDPModel F r top bot

/-- Definitional unfolding of `SimpleGraph.IsRDPGraph`. -/
lemma isRDPGraph_def {V : Type u} (G : SimpleGraph V) :
    G.IsRDPGraph =
      ∃ (I : Type u) (F : Digraph I) (r : I) (top bot : V → I), G.IsRDPModel F r top bot := by
  unfold IsRDPGraph
  rfl

/-- Characterization of `SimpleGraph.IsRDPGraph`. -/
@[simp, grind =]
theorem isRDPGraph_iff {V : Type u} {G : SimpleGraph V} :
    G.IsRDPGraph ↔
      ∃ (I : Type u) (F : Digraph I) (r : I) (top bot : V → I), G.IsRDPModel F r top bot := by
  unfold IsRDPGraph
  rfl

private lemma induce_reflTransGen_of_ancestorClosed {F : Digraph I} (S : Set I)
    (hclosed : ∀ ⦃x y : I⦄, y ∈ S → F.Adj x y → x ∈ S) {x y : I}
    (hxy : ReflTransGen F.Adj x y) (hy : y ∈ S) :
    ∃ hx : x ∈ S, ReflTransGen (F.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction hxy with
  | refl => exact ⟨hy, .refl⟩
  | @tail a b _ hab ih =>
    have ha : a ∈ S := hclosed hy hab
    obtain ⟨hx, hxa⟩ := ih ha
    exact ⟨hx, hxa.tail (Digraph.induce_adj.mpr hab)⟩

/-- **Index universe reduction**: any RDP model of `G : SimpleGraph V` (`V : Type u`), even over
an arbitrary universe `I : Type v`, induces an RDP model in `Type u`, witnessing `G.IsRDPGraph`. -/
theorem IsRDPModel.isRDPGraph {V : Type u} {I : Type v} {G : SimpleGraph V} {F : Digraph I}
    {r : I} {top bot : V → I} (h : G.IsRDPModel F r top bot) : G.IsRDPGraph := by
  classical
  let S : Set I := {r} ∪ ⋃ v : V, {x : I | ReflTransGen F.Adj x (bot v)}
  have hrS : r ∈ S := Or.inl rfl
  have hclosed : ∀ ⦃x y : I⦄, y ∈ S → F.Adj x y → x ∈ S := by
    intro x y hy hxy
    rcases hy with rfl | hyU
    · exact False.elim (h.isArborescence.isSource_root x hxy)
    · rw [Set.mem_iUnion] at hyU
      obtain ⟨v, hv⟩ := hyU
      exact Or.inr (Set.mem_iUnion.mpr ⟨v, .head hxy hv⟩)
  have htopS : ∀ v : V, top v ∈ S := fun v ↦
    Or.inr (Set.mem_iUnion.mpr ⟨v, h.reflTransGen v⟩)
  have hbotS : ∀ v : V, bot v ∈ S := fun v ↦
    Or.inr (Set.mem_iUnion.mpr ⟨v, .refl⟩)
  let hT := h.isArborescence.isTree_toSimpleGraphInclusive
  let cover : Option (V × ℕ) → S
    | none => ⟨r, hrS⟩
    | some (v, n) =>
      let w := (hT.uniquePath r (bot v)).getVert n
      if hw : w ∈ S then ⟨w, hw⟩ else ⟨r, hrS⟩
  have hsurj : Function.Surjective cover := by
    rintro ⟨x, hx⟩
    have hxS : x ∈ S := hx
    rcases hx with rfl | hxU
    · exact ⟨none, rfl⟩
    · rw [Set.mem_iUnion] at hxU
      obtain ⟨v, hv⟩ := hxU
      have hmem : x ∈ (hT.uniquePath r (bot v)).support :=
        h.isArborescence.reflTransGen_iff_mem_uniquePath_root.mp hv
      rw [Walk.mem_support_iff_exists_getVert] at hmem
      obtain ⟨n, hn, _⟩ := hmem
      refine ⟨some (v, n), ?_⟩
      dsimp only [cover]
      rw [hn]
      exact Subtype.ext (by simp only [hxS, ↓reduceDIte])
  have : Small.{u} S := small_of_surjective hsurj
  let J : Type u := Shrink.{u} S
  let eJ : S ≃ J := equivShrink S
  let F' : Digraph J := (F.induce S).mapEquiv eJ
  let φ : (F.induce S).Iso F' := (F.induce S).isoMapEquiv eJ
  have hFS_model : G.IsRDPModel (F.induce S) ⟨r, hrS⟩
      (fun v ↦ ⟨top v, htopS v⟩) (fun v ↦ ⟨bot v, hbotS v⟩) := by
    refine SimpleGraph.isRDPModel_iff.mpr
      ⟨Digraph.isArborescence_iff.mpr ⟨h.isArborescence.isOutForest.induce S, fun y ↦ ?_⟩,
        fun v ↦ ?_, fun u v hne ↦ ?_⟩
    · obtain ⟨_, hr⟩ := induce_reflTransGen_of_ancestorClosed S hclosed
        (h.isArborescence.reachable_from_root y.1) y.2
      exact hr
    · obtain ⟨_, htb⟩ := induce_reflTransGen_of_ancestorClosed S hclosed
        (h.reflTransGen v) (hbotS v)
      exact htb
    · rw [h.adj_iff hne]
      simp only [Set.nonempty_def, Set.mem_inter_iff, Digraph.mem_directedPathVerts_iff]
      constructor
      · rintro ⟨x, ⟨htx, hxb⟩, ⟨huy, hyb⟩⟩
        have hxS : x ∈ S := Or.inr (Set.mem_iUnion.mpr ⟨u, hxb⟩)
        obtain ⟨_, htx'⟩ := induce_reflTransGen_of_ancestorClosed S hclosed htx hxS
        obtain ⟨_, hxb'⟩ := induce_reflTransGen_of_ancestorClosed S hclosed hxb (hbotS u)
        obtain ⟨_, huy'⟩ := induce_reflTransGen_of_ancestorClosed S hclosed huy hxS
        obtain ⟨_, hyb'⟩ := induce_reflTransGen_of_ancestorClosed S hclosed hyb (hbotS v)
        exact ⟨⟨x, hxS⟩, ⟨htx', hxb'⟩, ⟨huy', hyb'⟩⟩
      · rintro ⟨⟨x, hxS⟩, ⟨htx, hxb⟩, ⟨huy, hyb⟩⟩
        have hlift : ∀ {a b : S}, ReflTransGen (F.induce S).Adj a b →
            ReflTransGen F.Adj a.1 b.1 := by
          intro a b hab
          induction hab with
          | refl => exact .refl
          | tail _ hstep ih => exact ih.tail (Digraph.induce_adj.mp hstep)
        exact ⟨x, ⟨hlift htx, hlift hxb⟩, ⟨hlift huy, hlift hyb⟩⟩
  refine SimpleGraph.isRDPGraph_iff.mpr
    ⟨J, F', φ ⟨r, hrS⟩, fun v ↦ φ ⟨top v, htopS v⟩, fun v ↦ φ ⟨bot v, hbotS v⟩, ?_⟩
  simpa only [RelIso.symm_symm] using hFS_model.comap_digraphIso φ.symm

/-- Every RDP graph is chordal. -/
theorem IsRDPGraph.isChordal {V : Type u} {G : SimpleGraph V} (h : G.IsRDPGraph) :
    G.IsChordal := by
  obtain ⟨_, _, _, _, _, hm⟩ := SimpleGraph.isRDPGraph_iff.mp h
  exact hm.isChordal

/-- Graph isomorphisms preserve `SimpleGraph.IsRDPGraph`, even across vertex universes. -/
theorem Iso.isRDPGraph_iff {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsRDPGraph ↔ H.IsRDPGraph :=
  ⟨fun h ↦ let ⟨_, _, _, _, _, hm⟩ := SimpleGraph.isRDPGraph_iff.mp h; (hm.map_iso e).isRDPGraph,
    fun h ↦ let ⟨_, _, _, _, _, hm⟩ := SimpleGraph.isRDPGraph_iff.mp h
      (hm.map_iso e.symm).isRDPGraph⟩

/-- Induced subgraphs of RDP graphs are RDP graphs. -/
theorem IsRDPGraph.induce {V : Type u} {G : SimpleGraph V} (h : G.IsRDPGraph) (S : Set V) :
    (G.induce S).IsRDPGraph := by
  obtain ⟨_, _, _, _, _, hm⟩ := SimpleGraph.isRDPGraph_iff.mp h
  exact (hm.induce S).isRDPGraph

/-- Induced embeddings pull back RDP graphs. -/
theorem Embedding.isRDPGraph {V : Type u} {W : Type v} {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H ↪g G) (h : G.IsRDPGraph) : H.IsRDPGraph := by
  have hind := h.induce (Set.range f)
  let e : H ≃g G.induce (Set.range f) :=
    { toEquiv := Equiv.ofInjective f f.injective
      map_rel_iff' := f.map_adj_iff }
  exact (e.isRDPGraph_iff).mpr hind

private lemma two_pow_add_le_two_mul_iff {a b c : ℕ} :
    2 ^ a + 2 ^ b ≤ 2 * 2 ^ c ↔ a ≤ c ∧ b ≤ c := by
  constructor
  · intro h
    have hpow : ∀ n : ℕ, 1 ≤ 2 ^ n := fun n ↦ Nat.one_le_pow n 2 (by decide)
    have hac : a ≤ c := by
      by_contra hca
      have hlt : c + 1 ≤ a := by omega
      have h1 : 2 * 2 ^ c ≤ 2 ^ a := by
        rw [mul_comm, ← pow_succ]
        exact Nat.pow_le_pow_right (by decide) hlt
      have h2 := hpow b
      omega
    have hbc : b ≤ c := by
      by_contra hcb
      have hlt : c + 1 ≤ b := by omega
      have h1 : 2 * 2 ^ c ≤ 2 ^ b := by
        rw [mul_comm, ← pow_succ]
        exact Nat.pow_le_pow_right (by decide) hlt
      have h2 := hpow a
      omega
    exact ⟨hac, hbc⟩
  · rintro ⟨hac, hbc⟩
    have ha := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hac
    have hb := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hbc
    omega

/-- **Brandstädt–Hundt–Mancini–Wagner (2010), Theorem 5**: every rooted directed path model
`(F, r, top, bot)` of `G` yields a radial subtree model of `G` on the exponentially weighted
subdivision `hT.rootedWeightedSubdiv r (fun c ↦ 2 ^ (T.dist r (hT.treeParent r c.1))) _` with
centers `fun v ↦ .inl (bot v)` and radii
`fun v ↦ (2 ^ (T.dist r (bot v)) - 1) - (2 ^ (T.dist r (top v)) - 1)`. -/
theorem IsRDPModel.exists_isRSModel {V : Type u} {I : Type v} {G : SimpleGraph V}
    {F : Digraph I} {r : I} {top bot : V → I} (h : G.IsRDPModel F r top bot) :
    let hT := h.isArborescence.isTree_toSimpleGraphInclusive
    let len : {c : I // c ≠ r} → ℕ :=
      fun c ↦ 2 ^ (F.toSimpleGraphInclusive.dist r (hT.treeParent r c.1))
    let hlen : ∀ c, 1 ≤ len c := fun _ ↦ Nat.one_le_pow _ 2 (by decide)
    G.IsRSModel (hT.rootedWeightedSubdiv r len hlen) (fun v ↦ .inl (bot v))
      (fun v ↦ (2 ^ (F.toSimpleGraphInclusive.dist r (bot v)) - 1) -
        (2 ^ (F.toSimpleGraphInclusive.dist r (top v)) - 1)) := by
  intro hT len hlen
  let T' := hT.rootedWeightedSubdiv r len hlen
  let hT' := hT.isTree_rootedWeightedSubdiv r len hlen
  refine isRSModel_iff.mpr ⟨hT', fun u v hne ↦ ?_⟩
  rw [hT'.exists_dist_le_and_dist_le_iff, h.adj_iff hne]
  rw [h.isArborescence.directedPathVerts_inter_nonempty_iff (h.reflTransGen u) (h.reflTransGen v)]
  dsimp only [T', len]
  rw [hT.dist_rootedWeightedSubdiv_inl_inl r hlen (bot u) (bot v)]
  have htu : F.toSimpleGraphInclusive.dist r (top u) ≤
      F.toSimpleGraphInclusive.dist r (bot u) := by
    have hmem := h.isArborescence.reflTransGen_iff_mem_uniquePath_root.mp (h.reflTransGen u)
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem
    omega
  have htv : F.toSimpleGraphInclusive.dist r (top v) ≤
      F.toSimpleGraphInclusive.dist r (bot v) := by
    have hmem := h.isArborescence.reflTransGen_iff_mem_uniquePath_root.mp (h.reflTransGen v)
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem
    omega
  have hlu : F.toSimpleGraphInclusive.dist r (hT.median r (bot u) (bot v)) ≤
      F.toSimpleGraphInclusive.dist r (bot u) := by
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support
      (hT.median_mem_uniquePath_left r (bot u) (bot v))
    omega
  have hlv : F.toSimpleGraphInclusive.dist r (hT.median r (bot u) (bot v)) ≤
      F.toSimpleGraphInclusive.dist r (bot v) := by
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support
      (hT.median_mem_uniquePath_right r (bot u) (bot v))
    omega
  have hdtu : 2 ^ (F.toSimpleGraphInclusive.dist r (top u)) - 1 ≤
      2 ^ (F.toSimpleGraphInclusive.dist r (bot u)) - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) htu) 1
  have hdtv : 2 ^ (F.toSimpleGraphInclusive.dist r (top v)) - 1 ≤
      2 ^ (F.toSimpleGraphInclusive.dist r (bot v)) - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) htv) 1
  have hdlu : 2 ^ (F.toSimpleGraphInclusive.dist r (hT.median r (bot u) (bot v))) - 1 ≤
      2 ^ (F.toSimpleGraphInclusive.dist r (bot u)) - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hlu) 1
  have hdlv : 2 ^ (F.toSimpleGraphInclusive.dist r (hT.median r (bot u) (bot v))) - 1 ≤
      2 ^ (F.toSimpleGraphInclusive.dist r (bot v)) - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hlv) 1
  have h1 : 1 ≤ 2 ^ (F.toSimpleGraphInclusive.dist r (top u)) := Nat.one_le_pow _ 2 (by decide)
  have h2 : 1 ≤ 2 ^ (F.toSimpleGraphInclusive.dist r (top v)) := Nat.one_le_pow _ 2 (by decide)
  have h3 : 1 ≤ 2 ^ (F.toSimpleGraphInclusive.dist r (hT.median r (bot u) (bot v))) :=
    Nat.one_le_pow _ 2 (by decide)
  have hpowu : 1 ≤ 2 ^ (F.toSimpleGraphInclusive.dist r (bot u)) := Nat.one_le_pow _ 2 (by decide)
  have hpowv : 1 ≤ 2 ^ (F.toSimpleGraphInclusive.dist r (bot v)) := Nat.one_le_pow _ 2 (by decide)
  rw [← two_pow_add_le_two_mul_iff]
  omega

/-- Every finite graph admitting an RDP model (over any host universe `I`) is a leaf power. -/
theorem IsRDPModel.isLeafPower [Finite V] (h : G.IsRDPModel F r top bot) : G.IsLeafPower :=
  h.exists_isRSModel.isLeafPower

/-- **Brandstädt–Hundt–Mancini–Wagner (2010), Theorem 5**: every finite rooted directed path graph
is a leaf power (under standard Lean axioms). -/
theorem IsRDPGraph.isLeafPower {V : Type u} [Finite V] {G : SimpleGraph V} (h : G.IsRDPGraph) :
    G.IsLeafPower := by
  obtain ⟨_, _, _, _, _, hm⟩ := SimpleGraph.isRDPGraph_iff.mp h
  exact hm.isLeafPower

end RDPModels

section Witnesses

/-- Every complete graph `⊤ : SimpleGraph V` is an RDP graph (modeled on the one-vertex
arborescence). -/
theorem isRDPGraph_top {V : Type u} : (⊤ : SimpleGraph V).IsRDPGraph := by
  refine SimpleGraph.isRDPGraph_iff.mpr
    ⟨PUnit.{u + 1}, ⊥, PUnit.unit, fun _ ↦ PUnit.unit, fun _ ↦ PUnit.unit, ?_⟩
  refine SimpleGraph.isRDPModel_iff.mpr
    ⟨Digraph.isArborescence_iff.mpr ⟨Digraph.isOutForest_bot, fun ⟨⟩ ↦ .refl⟩,
      fun _ ↦ .refl, fun u v hne ↦ ?_⟩
  simp only [top_adj, Set.nonempty_def, Set.mem_inter_iff, Digraph.mem_directedPathVerts_iff]
  exact ⟨fun _ ↦ ⟨PUnit.unit, ⟨.refl, .refl⟩, ⟨.refl, .refl⟩⟩, fun _ ↦ hne⟩

/-- Positive witness: `completeGraph (Fin 4)` is an RDP graph. -/
theorem isRDPGraph_completeGraph_fin_four : (completeGraph (Fin 4)).IsRDPGraph :=
  isRDPGraph_top

/-- Positive witness: `completeGraph (Fin 4)` is a leaf power. -/
theorem isLeafPower_completeGraph_fin_four : (completeGraph (Fin 4)).IsLeafPower :=
  isRDPGraph_completeGraph_fin_four.isLeafPower

/-- Positive witness: `pathGraph 3` is an RDP graph, modeled on the directed edge `0 → 1` of
`Fin 2`. -/
theorem isRDPGraph_pathGraph_three : (pathGraph 3).IsRDPGraph := by
  let F : Digraph (Fin 2) := Digraph.ofArcSet {(0, 1)}
  have hF01 : F.Adj 0 1 := by simp [F]
  have hF_out : F.IsOutForest := by
    refine ⟨fun v hv ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
    · obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hv
      simp only [F, Digraph.ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at hvw
      rcases hvw with ⟨rfl, rfl⟩
      cases hwv with
      | tail _ hstep =>
        simp only [F, Digraph.ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
        exact absurd hstep.2 (by decide)
    · simp only [F, Digraph.ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
      exact h₁.1.trans h₂.1.symm
  have hF_arb : F.IsArborescence 0 := by
    refine Digraph.isArborescence_iff.mpr ⟨hF_out, fun v ↦ ?_⟩
    fin_cases v
    · exact .refl
    · exact .single hF01
  let top : Fin 3 → Fin 2 := fun i ↦ if i = 2 then 1 else 0
  let bot : Fin 3 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  refine SimpleGraph.isRDPGraph_iff.mpr ⟨Fin 2, F, 0, top, bot,
    SimpleGraph.isRDPModel_iff.mpr ⟨hF_arb, fun v ↦ ?_, fun u v hne ↦ ?_⟩⟩
  · fin_cases v
    · exact .refl
    · exact .single hF01
    · exact .refl
  · simp only [Set.nonempty_def, Set.mem_inter_iff, Digraph.mem_directedPathVerts_iff]
    fin_cases u <;> fin_cases v
    · exact absurd rfl hne
    · refine iff_of_true (by decide) ⟨0, ⟨.refl, .refl⟩, ⟨.refl, .single hF01⟩⟩
    · refine iff_of_false (by decide) ?_
      rintro ⟨x, ⟨-, hx0⟩, ⟨hx1, -⟩⟩
      fin_cases x
      · cases hx1 with
        | tail _ hstep =>
          simp only [F, Digraph.ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
          exact absurd hstep.2 (by decide)
      · cases hx0 with
        | tail _ hstep =>
          simp only [F, Digraph.ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
          exact absurd hstep.2 (by decide)
    · refine iff_of_true (by decide) ⟨0, ⟨.refl, .single hF01⟩, ⟨.refl, .refl⟩⟩
    · exact absurd rfl hne
    · refine iff_of_true (by decide) ⟨1, ⟨.single hF01, .refl⟩, ⟨.refl, .refl⟩⟩
    · refine iff_of_false (by decide) ?_
      rintro ⟨x, ⟨hx1, -⟩, ⟨-, hx0⟩⟩
      fin_cases x
      · cases hx1 with
        | tail _ hstep =>
          simp only [F, Digraph.ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
          exact absurd hstep.2 (by decide)
      · cases hx0 with
        | tail _ hstep =>
          simp only [F, Digraph.ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
          exact absurd hstep.2 (by decide)
    · refine iff_of_true (by decide) ⟨1, ⟨.refl, .refl⟩, ⟨.single hF01, .refl⟩⟩
    · exact absurd rfl hne

/-- Positive witness: `pathGraph 3` is a leaf power (via `isRDPGraph_pathGraph_three`). -/
theorem isLeafPower_pathGraph_three : (pathGraph 3).IsLeafPower :=
  isRDPGraph_pathGraph_three.isLeafPower

/-- Negative witness: `cycleGraph 4` admits no rooted directed path model. -/
theorem not_isRDPModel_cycleGraph_four {I : Type v} {F : Digraph I} {r : I} {top bot : Fin 4 → I} :
    ¬ (cycleGraph 4).IsRDPModel F r top bot :=
  fun h ↦ not_isLeafPower_cycleGraph_four h.isLeafPower

/-- Negative witness: `cycleGraph 4` is not an RDP graph. -/
theorem not_isRDPGraph_cycleGraph_four : ¬ (cycleGraph 4).IsRDPGraph :=
  fun h ↦ not_isLeafPower_cycleGraph_four h.isLeafPower

end Witnesses

end SimpleGraph
