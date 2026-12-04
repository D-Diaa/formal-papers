module

public import PaperLib.Combinatorics.SimpleGraph.Covering
public import PaperLib.Combinatorics.SimpleGraph.LewisHomotopy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Local-Bijection Graph Coverings, Universal Covering Trees, and Half-Tree Partitions

Combinatorial theory (under standard Lean axioms) of local-bijection covering maps of simple graphs,
universal covering trees constructed from backtrack-reduced walks, pointed uniqueness of tree
coverings, infinitude of tree coverings over non-acyclic graphs, and half-tree edge partitions:

1. **Local-bijection covering maps (`SimpleGraph.IsCovering`)**: surjective graph homomorphisms
   inducing bijections on neighbor sets (`IsCovering.neighborSetEquiv`), canonical neighbor
   lifting (`IsCovering.liftNeighbor`), involution symmetry (`IsCovering.liftNeighbor_symm`), edge
   lifting (`IsCovering.exists_adj_lift`), composition closure (`IsCovering.comp`), and bridges to
   `IsStrongCovering` and `IsWeakCovering`.
2. **Combinatorial universal covering tree (`SimpleGraph.UniversalCoverVert`,
   `SimpleGraph.universalCover`, `SimpleGraph.universalCoverProj`)**: the tree of
   backtrack-reduced walks (`Walk.IsReduced`) starting at a basepoint `s₀`, proof that
   `G.universalCover s₀` is a tree (`isTree_universalCover`), covering projection for connected
   graphs (`Connected.isCovering_universalCoverProj`), pointed tree-covering isomorphism
   (`universalCoverIsoOfIsTree`), and infinitude of tree coverings over non-acyclic graphs
   (`IsCovering.infinite_of_not_isAcyclic`, `infinite_universalCoverVert_of_not_isAcyclic`).
3. **Half-tree partitions across an edge (`SimpleGraph.halfTree`)**: metric dichotomy across an
   edge in a tree (`dist_eq_add_one_or_symm_of_adj`), disjoint union decomposition into connected
   induced subtrees (`halfTree_union_symm`, `disjoint_halfTree_symm`, `connected_induce_halfTree`),
   geodesic closure and boundary-edge uniqueness (`mem_halfTree_of_mem_uniquePath_support`,
   `eq_of_adj_of_mem_halfTree_of_notMem`), and the infinitude dichotomy
   (`infinite_halfTree_or_symm`).
4. **Concrete `[Nontrivial]` witnesses**: positive infinite universal covering tree and half-tree
   witnesses on `completeGraph (Fin 3)`, finite universal covering tree witness on `pathGraph 3`,
   acyclicity-sharpness witness `cycleGraph 6 → completeGraph (Fin 3)`, and weak-covering
   separation witness `completeGraph (Fin 3) → completeGraph (Fin 2)`.

## Main declarations

* **Local-bijection coverings**: `SimpleGraph.IsCovering`, `SimpleGraph.isCovering_def`,
  `SimpleGraph.isCovering_iff`, `SimpleGraph.IsCovering.adj_map`,
  `SimpleGraph.IsCovering.map_ne_of_adj`, `SimpleGraph.IsCovering.toHom`,
  `SimpleGraph.IsCovering.toHom_apply`, `SimpleGraph.IsCovering.surjective`,
  `SimpleGraph.isCovering_id`, `SimpleGraph.Iso.isCovering`, `SimpleGraph.IsCovering.comp`,
  `SimpleGraph.IsCovering.isStrongCovering`, `SimpleGraph.IsCovering.isWeakCovering`,
  `SimpleGraph.IsCovering.neighborSetEquiv`, `SimpleGraph.IsCovering.liftNeighbor`,
  `SimpleGraph.IsCovering.adj_liftNeighbor`, `SimpleGraph.IsCovering.proj_liftNeighbor`,
  `SimpleGraph.IsCovering.liftNeighbor_eq_iff`, `SimpleGraph.IsCovering.eq_liftNeighbor_of_adj`,
  `SimpleGraph.IsCovering.liftNeighbor_symm`, `SimpleGraph.IsCovering.exists_adj_lift`.
* **Universal covering tree**: `SimpleGraph.UniversalCoverVert`,
  `SimpleGraph.universalCoverBase`, `SimpleGraph.universalCoverProj`,
  `SimpleGraph.universalCoverProj_base`, `SimpleGraph.universalCover`,
  `SimpleGraph.isTree_universalCover`, `SimpleGraph.Connected.isCovering_universalCoverProj`,
  `SimpleGraph.universalCoverIsoOfIsTree`, `SimpleGraph.IsCovering.infinite_of_not_isAcyclic`,
  `SimpleGraph.infinite_universalCoverVert_of_not_isAcyclic`.
* **Half-tree partitions**: `SimpleGraph.halfTree`, `SimpleGraph.halfTree_def`,
  `SimpleGraph.mem_halfTree_iff`, `SimpleGraph.self_mem_halfTree`,
  `SimpleGraph.right_notMem_halfTree`, `SimpleGraph.dist_eq_add_one_or_symm_of_adj`,
  `SimpleGraph.halfTree_union_symm`, `SimpleGraph.disjoint_halfTree_symm`,
  `SimpleGraph.mem_halfTree_of_mem_uniquePath_support`,
  `SimpleGraph.notMem_uniquePath_support_of_mem_halfTree`,
  `SimpleGraph.connected_induce_halfTree`, `SimpleGraph.eq_of_adj_of_mem_halfTree_of_notMem`,
  `SimpleGraph.infinite_halfTree_or_symm`.
* **Concrete witnesses**: `SimpleGraph.isTree_universalCover_completeGraph_fin_three`,
  `SimpleGraph.isCovering_universalCoverProj_completeGraph_fin_three`,
  `SimpleGraph.infinite_universalCoverVert_completeGraph_fin_three`,
  `SimpleGraph.halfTree_universalCover_completeGraph_fin_three_witness`,
  `SimpleGraph.universalCoverPathGraphThreeIso`,
  `SimpleGraph.finite_universalCoverVert_pathGraph_three`,
  `SimpleGraph.universalCover_pathGraph_three_witness`,
  `SimpleGraph.isCovering_cycleGraph_six_completeGraph_fin_three`,
  `SimpleGraph.exists_nontrivial_weakCovering_not_isCovering_witness`.
-/

public section

namespace SimpleGraph

/-! ### 1. Local-Bijection Covering Maps -/

section IsCovering

variable {V' V V'' : Type*}

/-- A map `p : V' → V` between simple graphs `G'` and `G` is a **local-bijection covering map**
if it preserves adjacency, is surjective on vertices, and maps each neighbor set `G'.neighborSet x`
bijectively onto `G.neighborSet (p x)`. -/
@[expose] def IsCovering (G' : SimpleGraph V') (G : SimpleGraph V) (p : V' → V) : Prop :=
  (∀ ⦃x y : V'⦄, G'.Adj x y → G.Adj (p x) (p y)) ∧
  Function.Surjective p ∧
  (∀ (x : V') (u : V), G.Adj (p x) u → ∃! y : V', G'.Adj x y ∧ p y = u)

/-- Definitional expansion of `SimpleGraph.IsCovering`. -/
lemma isCovering_def (G' : SimpleGraph V') (G : SimpleGraph V) (p : V' → V) :
    IsCovering G' G p =
      ((∀ ⦃x y : V'⦄, G'.Adj x y → G.Adj (p x) (p y)) ∧
       Function.Surjective p ∧
       (∀ (x : V') (u : V), G.Adj (p x) u → ∃! y : V', G'.Adj x y ∧ p y = u)) := rfl

/-- Logical characterization of `SimpleGraph.IsCovering`. -/
@[simp, grind =]
lemma isCovering_iff {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V} :
    IsCovering G' G p ↔
      (∀ ⦃x y : V'⦄, G'.Adj x y → G.Adj (p x) (p y)) ∧
      Function.Surjective p ∧
      (∀ (x : V') (u : V), G.Adj (p x) u → ∃! y : V', G'.Adj x y ∧ p y = u) := Iff.rfl

/-- A local-bijection covering map sends adjacent vertices to adjacent vertices. -/
lemma IsCovering.adj_map {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) {x y : V'} (h : G'.Adj x y) : G.Adj (p x) (p y) :=
  hp.1 h

/-- Adjacent vertices in the domain of a local-bijection covering map have distinct images. -/
lemma IsCovering.map_ne_of_adj {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) {x y : V'} (h : G'.Adj x y) : p x ≠ p y :=
  (hp.adj_map h).ne

/-- Underlying graph homomorphism `G' →g G` of a local-bijection covering map. -/
@[expose] def IsCovering.toHom {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) : G' →g G where
  toFun := p
  map_rel' := @hp.1

/-- Coercion equality for `IsCovering.toHom`. -/
lemma IsCovering.coe_toHom {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) : (hp.toHom : V' → V) = p := rfl

/-- Evaluation of `IsCovering.toHom` on vertices. -/
@[simp]
lemma IsCovering.toHom_apply {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) (x : V') : hp.toHom x = p x := rfl

/-- Every local-bijection covering map is surjective on vertices. -/
lemma IsCovering.surjective {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) : Function.Surjective p :=
  hp.2.1

/-- The identity map is a local-bijection covering map. -/
lemma isCovering_id (G : SimpleGraph V) : IsCovering G G id :=
  ⟨fun _ _ h ↦ h, Function.surjective_id, fun _ u h ↦ ⟨u, ⟨h, rfl⟩, fun _ ⟨_, heq⟩ ↦ heq⟩⟩

/-- Every graph isomorphism is a local-bijection covering map. -/
lemma Iso.isCovering {G' : SimpleGraph V'} {G : SimpleGraph V} (e : G' ≃g G) :
    IsCovering G' G e :=
  ⟨fun _ _ h ↦ e.map_rel_iff.mpr h, e.surjective, fun _ u h ↦
    ⟨e.symm u, ⟨e.map_rel_iff.mp (by simpa using h), e.apply_symm_apply u⟩,
      fun y ⟨_, hy⟩ ↦ by simpa [hy] using (e.symm_apply_apply y).symm⟩⟩

/-- Local-bijection covering maps are closed under composition. -/
theorem IsCovering.comp {G'' : SimpleGraph V''} {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p₂ : V' → V} {p₁ : V'' → V'}
    (h₂ : IsCovering G' G p₂) (h₁ : IsCovering G'' G' p₁) :
    IsCovering G'' G (p₂ ∘ p₁) := by
  refine ⟨fun _ _ hxy ↦ h₂.adj_map (h₁.adj_map hxy), h₂.surjective.comp h₁.surjective, ?_⟩
  intro x u hxu
  obtain ⟨w, ⟨hw, hwu⟩, hw_uniq⟩ := h₂.2.2 (p₁ x) u hxu
  obtain ⟨y, ⟨hy, hyw⟩, hy_uniq⟩ := h₁.2.2 x w hw
  refine ⟨y, ⟨hy, by simp [Function.comp_apply, hyw, hwu]⟩, fun y' ⟨hy', hy'u⟩ ↦ ?_⟩
  exact hy_uniq y' ⟨hy', hw_uniq (p₁ y') ⟨h₁.adj_map hy', hy'u⟩⟩

/-- Every local-bijection covering map is a strong covering map. -/
theorem IsCovering.isStrongCovering {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) : PaperLib.SimpleGraph.IsStrongCovering G' G p :=
  PaperLib.SimpleGraph.isStrongCovering_iff.mpr ⟨fun _ _ h ↦ hp.adj_map h, hp.2.2⟩

/-- Every local-bijection covering map is a weak covering map. -/
theorem IsCovering.isWeakCovering {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) : PaperLib.SimpleGraph.IsWeakCovering G' G p :=
  hp.isStrongCovering.isWeakCovering

/-- The unique neighbor of `x : V'` in `G'` projecting to a neighbor `u : V` of `p x` in `G`. -/
@[expose] noncomputable def IsCovering.liftNeighbor {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p : V' → V} (hp : IsCovering G' G p) (x : V') {u : V} (hu : G.Adj (p x) u) : V' :=
  (hp.2.2 x u hu).choose

/-- The lifted neighbor `hp.liftNeighbor x hu` is adjacent to `x` in `G'`. -/
@[simp]
lemma IsCovering.adj_liftNeighbor {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) (x : V') {u : V} (hu : G.Adj (p x) u) :
    G'.Adj x (hp.liftNeighbor x hu) :=
  (hp.2.2 x u hu).choose_spec.1.1

/-- The lifted neighbor `hp.liftNeighbor x hu` projects to `u` under `p`. -/
lemma IsCovering.proj_liftNeighbor {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) (x : V') {u : V} (hu : G.Adj (p x) u) :
    p (hp.liftNeighbor x hu) = u :=
  (hp.2.2 x u hu).choose_spec.1.2

/-- Characterization of equality with `hp.liftNeighbor x hu`. -/
lemma IsCovering.liftNeighbor_eq_iff {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) (x : V') {u : V} (hu : G.Adj (p x) u) {y : V'} :
    hp.liftNeighbor x hu = y ↔ G'.Adj x y ∧ p y = u := by
  constructor
  · rintro rfl
    exact ⟨hp.adj_liftNeighbor x hu, hp.proj_liftNeighbor x hu⟩
  · intro hy
    exact ((hp.2.2 x u hu).choose_spec.2 y hy).symm

/-- Any neighbor `y` of `x` projecting to `u` equals `hp.liftNeighbor x hu`. -/
lemma IsCovering.eq_liftNeighbor_of_adj {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) {x y : V'} {u : V} {hu : G.Adj (p x) u}
    (hxy : G'.Adj x y) (hpy : p y = u) :
    y = hp.liftNeighbor x hu :=
  ((hp.liftNeighbor_eq_iff x hu).mpr ⟨hxy, hpy⟩).symm

/-- Lifting back along the projection of `x` from `hp.liftNeighbor x hu` recovers `x`. -/
@[simp]
lemma IsCovering.liftNeighbor_symm {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) (x : V') {u : V} (hu : G.Adj (p x) u)
    {hu' : G.Adj (p (hp.liftNeighbor x hu)) (p x)} :
    hp.liftNeighbor (hp.liftNeighbor x hu) hu' = x :=
  (hp.eq_liftNeighbor_of_adj (hp.adj_liftNeighbor x hu).symm rfl).symm

/-- The bijection `G'.neighborSet x ≃ G.neighborSet (p x)` induced by a local-bijection covering
map `p`. -/
@[expose] noncomputable def IsCovering.neighborSetEquiv {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p : V' → V} (hp : IsCovering G' G p) (x : V') :
    G'.neighborSet x ≃ G.neighborSet (p x) where
  toFun y := ⟨p y.1, hp.adj_map y.2⟩
  invFun u := ⟨hp.liftNeighbor x u.2, hp.adj_liftNeighbor x u.2⟩
  left_inv y := Subtype.ext (hp.eq_liftNeighbor_of_adj (hu := hp.adj_map y.2) y.2 rfl).symm
  right_inv u := Subtype.ext (hp.proj_liftNeighbor x u.2)

/-- Forward action of `IsCovering.neighborSetEquiv` on underlying vertices. -/
@[simp]
lemma IsCovering.neighborSetEquiv_apply {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) (x : V') (y : G'.neighborSet x) :
    (hp.neighborSetEquiv x y : V) = p y.1 := rfl

/-- Inverse action of `IsCovering.neighborSetEquiv` on underlying vertices. -/
@[simp]
lemma IsCovering.neighborSetEquiv_symm_apply {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p : V' → V} (hp : IsCovering G' G p) (x : V') (u : G.neighborSet (p x)) :
    ((hp.neighborSetEquiv x).symm u : V') = hp.liftNeighbor x u.2 := rfl

/-- Every edge of the base graph `G` lifts to an edge of `G'` under a local-bijection covering
map. -/
theorem IsCovering.exists_adj_lift {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) {s₁ s₂ : V} (h : G.Adj s₁ s₂) :
    ∃ s₁' s₂' : V', G'.Adj s₁' s₂' ∧ p s₁' = s₁ ∧ p s₂' = s₂ := by
  obtain ⟨s₁', hs₁'⟩ := hp.surjective s₁
  refine ⟨s₁', hp.liftNeighbor s₁' (hs₁' ▸ h), hp.adj_liftNeighbor s₁' (hs₁' ▸ h), hs₁',
    hp.proj_liftNeighbor s₁' (hs₁' ▸ h)⟩

end IsCovering

/-! ### 2. Combinatorial Universal Covering Tree -/

section UniversalCover

variable {V V' : Type*}

/-- Vertex type of the combinatorial universal covering tree of `G` based at `s₀`: pairs
`⟨u, w⟩` where `w : G.Walk s₀ u` is backtrack-reduced (`w.IsReduced`). -/
@[expose] def UniversalCoverVert (G : SimpleGraph V) (s₀ : V) : Type _ :=
  {w : Σ u : V, G.Walk s₀ u // w.2.IsReduced}

/-- The canonical basepoint vertex `⟨s₀, .nil⟩` of `G.UniversalCoverVert s₀`. -/
@[expose] def universalCoverBase (G : SimpleGraph V) (s₀ : V) : G.UniversalCoverVert s₀ :=
  ⟨⟨s₀, .nil⟩, Walk.isReduced_nil s₀⟩

/-- Definitional expansion of `SimpleGraph.universalCoverBase`. -/
lemma universalCoverBase_def (G : SimpleGraph V) (s₀ : V) :
    G.universalCoverBase s₀ = ⟨⟨s₀, .nil⟩, Walk.isReduced_nil s₀⟩ := rfl

/-- Every combinatorial universal cover vertex type `G.UniversalCoverVert s₀` is nonempty via
`G.universalCoverBase s₀`. -/
@[expose] instance instNonemptyUniversalCoverVert (G : SimpleGraph V) (s₀ : V) :
    Nonempty (G.UniversalCoverVert s₀) :=
  ⟨G.universalCoverBase s₀⟩

/-- The canonical covering projection sending a reduced walk `⟨u, w⟩` to its endpoint `u`. -/
@[expose] def universalCoverProj (G : SimpleGraph V) (s₀ : V) (x : G.UniversalCoverVert s₀) : V :=
  x.1.1

/-- Definitional expansion of `SimpleGraph.universalCoverProj`. -/
lemma universalCoverProj_def (G : SimpleGraph V) (s₀ : V) (x : G.UniversalCoverVert s₀) :
    G.universalCoverProj s₀ x = x.1.1 := rfl

/-- The covering projection sends `G.universalCoverBase s₀` to `s₀`. -/
@[simp]
lemma universalCoverProj_base (G : SimpleGraph V) (s₀ : V) :
    G.universalCoverProj s₀ (G.universalCoverBase s₀) = s₀ := rfl

/-- The **combinatorial universal covering graph** `G.universalCover s₀` on reduced walks starting
at `s₀`, where two vertices are adjacent iff one walk extends the other by one terminal edge. -/
@[expose] def universalCover (G : SimpleGraph V) (s₀ : V) :
    SimpleGraph (G.UniversalCoverVert s₀) where
  Adj x y :=
    (∃ h : G.Adj x.1.1 y.1.1, y.1.2 = x.1.2.concat h) ∨
    (∃ h : G.Adj y.1.1 x.1.1, x.1.2 = y.1.2.concat h)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨hadj, _⟩ | ⟨hadj, _⟩ <;> exact G.ne_of_adj hadj rfl⟩

/-- Definitional expansion of adjacency in `SimpleGraph.universalCover`. -/
lemma universalCover_adj_def (G : SimpleGraph V) (s₀ : V) (x y : G.UniversalCoverVert s₀) :
    (G.universalCover s₀).Adj x y =
      ((∃ h : G.Adj x.1.1 y.1.1, y.1.2 = x.1.2.concat h) ∨
       (∃ h : G.Adj y.1.1 x.1.1, x.1.2 = y.1.2.concat h)) := rfl

/-- Logical characterization of adjacency in `SimpleGraph.universalCover`. -/
@[simp, grind =]
lemma universalCover_adj_iff {G : SimpleGraph V} {s₀ : V} {x y : G.UniversalCoverVert s₀} :
    (G.universalCover s₀).Adj x y ↔
      (∃ h : G.Adj x.1.1 y.1.1, y.1.2 = x.1.2.concat h) ∨
      (∃ h : G.Adj y.1.1 x.1.1, x.1.2 = y.1.2.concat h) := Iff.rfl

private lemma walk_eq_of_support_eq {G : SimpleGraph V} {u v : V} :
    ∀ {w₁ w₂ : G.Walk u v}, w₁.support = w₂.support → w₁ = w₂
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _, h => by simp [Walk.support_cons] at h
  | .cons _ _, .nil, h => by simp [Walk.support_cons] at h
  | .cons (v := v₁) _ p₁, .cons (v := v₂) _ p₂, h => by
    simp only [Walk.support_cons, List.cons.injEq] at h
    have hv : some v₁ = some v₂ := by
      have hhd := congrArg List.head? h.2
      rwa [← p₁.cons_tail_support, ← p₂.cons_tail_support, List.head?_cons, List.head?_cons]
        at hhd
    obtain rfl : v₁ = v₂ := Option.some.inj hv
    rw [walk_eq_of_support_eq h.2]

private def mkUCV {G : SimpleGraph V} {s₀ u : V} (p : G.Walk s₀ u) (hp : p.IsReduced) :
    G.UniversalCoverVert s₀ := ⟨⟨u, p⟩, hp⟩

private lemma universalCoverVert_ext {G : SimpleGraph V} {s₀ : V}
    {x y : G.UniversalCoverVert s₀} (hu : x.1.1 = y.1.1)
    (hw : x.1.2.copy rfl hu = y.1.2) : x = y := by
  apply Subtype.ext
  cases x with | mk xw _ =>
  cases y with | mk yw _ =>
  cases xw with | mk xu xp =>
  cases yw with | mk yu yp =>
  dsimp at hu hw
  subst hu
  simpa using hw

private lemma universalCoverVert_ext_support {G : SimpleGraph V} {s₀ : V}
    {x y : G.UniversalCoverVert s₀} (hu : x.1.1 = y.1.1)
    (hsupp : x.1.2.support = y.1.2.support) : x = y :=
  universalCoverVert_ext hu (walk_eq_of_support_eq ((Walk.support_copy _ _ _).trans hsupp))

private lemma walk_cons_inj {G : SimpleGraph V} {u v w : V} {h₁ h₂ : G.Adj u v}
    {p₁ p₂ : G.Walk v w} (heq : Walk.cons h₁ p₁ = Walk.cons h₂ p₂) : p₁ = p₂ := by
  cases heq; rfl

private lemma sigma_walk_eq_of_concat_eq {G : SimpleGraph V} {s u₁ u₂ v : V}
    {p₁ : G.Walk s u₁} {h₁ : G.Adj u₁ v} {p₂ : G.Walk s u₂} {h₂ : G.Adj u₂ v}
    (heq : p₁.concat h₁ = p₂.concat h₂) :
    (⟨u₁, p₁⟩ : Σ u : V, G.Walk s u) = ⟨u₂, p₂⟩ := by
  have hrev := congrArg Walk.reverse heq
  rw [Walk.reverse_concat, Walk.reverse_concat] at hrev
  have hu : u₁ = u₂ := by simpa using congrArg Walk.snd hrev
  subst hu
  simp [Walk.reverse_injective (walk_cons_inj hrev)]

private lemma isReduced_of_concat {G : SimpleGraph V} {u v w : V} {p : G.Walk u v}
    {h : G.Adj v w} (hp : (p.concat h).IsReduced) : p.IsReduced := by
  rw [Walk.concat_eq_append] at hp
  exact hp.of_append_left

private lemma universalCover_walk_to_vert {G : SimpleGraph V} {s₀ : V} :
    ∀ (n : ℕ) {u : V} (p : G.Walk s₀ u) (hp : p.IsReduced), p.length = n →
      ∃ q : (G.universalCover s₀).Walk (G.universalCoverBase s₀) (mkUCV p hp),
        q.support.map (G.universalCoverProj s₀) = p.support
  | 0, _, .nil, _, _ => ⟨.nil, rfl⟩
  | 0, _, .cons _ _, _, hlen => by simp at hlen
  | n + 1, _, .nil, _, hlen => by simp at hlen
  | n + 1, u, .cons h₀ p₀, hp, hlen => by
    obtain ⟨w, q, h', hq_eq⟩ := Walk.exists_cons_eq_concat h₀ p₀
    have hq_red : q.IsReduced := isReduced_of_concat (hq_eq ▸ hp)
    have hq_len : q.length = n := by
      have h1 : (q.concat h').length = n + 1 := hq_eq ▸ hlen
      rw [Walk.length_concat] at h1
      omega
    obtain ⟨r, hr⟩ := universalCover_walk_to_vert n q hq_red hq_len
    have hadj : (G.universalCover s₀).Adj (mkUCV q hq_red) (mkUCV (.cons h₀ p₀) hp) :=
      universalCover_adj_iff.mpr (Or.inl ⟨h', hq_eq⟩)
    refine ⟨r.concat hadj, ?_⟩
    rw [Walk.support_concat, List.map_append, List.map_singleton, hr]
    change q.support ++ [u] = (Walk.cons h₀ p₀).support
    rw [hq_eq, Walk.support_concat]

/-- Every combinatorial universal covering graph `G.universalCover s₀` is connected. -/
theorem connected_universalCover (G : SimpleGraph V) (s₀ : V) :
    (G.universalCover s₀).Connected := by
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, inferInstance⟩
  obtain ⟨qx, _⟩ := universalCover_walk_to_vert x.1.2.length x.1.2 x.2 rfl
  obtain ⟨qy, _⟩ := universalCover_walk_to_vert y.1.2.length y.1.2 y.2 rfl
  exact qx.reachable.symm.trans qy.reachable

/-- Every combinatorial universal covering graph `G.universalCover s₀` is acyclic. -/
theorem isAcyclic_universalCover (G : SimpleGraph V) (s₀ : V) :
    (G.universalCover s₀).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq (fun x : G.UniversalCoverVert s₀ ↦ x.1.2.length) ?_
  intro v u w hvu hvw hu hv
  rcases universalCover_adj_iff.mp hvu with ⟨_, heq⟩ | ⟨_, heq1⟩
  · have hlen := congrArg Walk.length heq
    rw [Walk.length_concat] at hlen
    omega
  · rcases universalCover_adj_iff.mp hvw with ⟨_, heq⟩ | ⟨_, heq2⟩
    · have hlen := congrArg Walk.length heq
      rw [Walk.length_concat] at hlen
      omega
    · apply Subtype.ext
      exact sigma_walk_eq_of_concat_eq (heq1.symm.trans heq2)

/-- Every combinatorial universal covering graph `G.universalCover s₀` is a tree. -/
theorem isTree_universalCover (G : SimpleGraph V) (s₀ : V) :
    (G.universalCover s₀).IsTree :=
  ⟨connected_universalCover G s₀, isAcyclic_universalCover G s₀⟩

private lemma universalCover_adj_map {G : SimpleGraph V} {s₀ : V}
    {x y : G.UniversalCoverVert s₀} (h : (G.universalCover s₀).Adj x y) :
    G.Adj (G.universalCoverProj s₀ x) (G.universalCoverProj s₀ y) := by
  rcases universalCover_adj_iff.mp h with ⟨hadj, _⟩ | ⟨hadj, _⟩
  · exact hadj
  · exact hadj.symm

private lemma isReduced_concat_of_ne {G : SimpleGraph V} {s₀ w v u : V}
    {q : G.Walk s₀ w} {h' : G.Adj w v} (hp : (q.concat h').IsReduced)
    {h : G.Adj v u} (hne : u ≠ w) : ((q.concat h').concat h).IsReduced := by
  rw [← Walk.isReduced_reverse_iff, Walk.reverse_concat, Walk.reverse_concat]
  have hrev : (Walk.cons h'.symm q.reverse).IsReduced := by
    rw [← Walk.reverse_concat, Walk.isReduced_reverse_iff]
    exact hp
  exact (Walk.isReduced_cons_cons_iff h.symm h'.symm q.reverse).mpr ⟨hne, hrev⟩

private lemma not_extends_concat_concat {G : SimpleGraph V} {s₀ v u : V}
    {p₁ p₂ : G.Walk s₀ v} (h₁ : G.Adj u v) (h₂ : G.Adj v u)
    (heq : p₁ = (p₂.concat h₂).concat h₁) (hp₁ : p₁.IsReduced) : False := by
  refine hp₁ ⟨p₂, v, u, p₂, h₂, .nil, (Walk.append_nil _).symm, ?_⟩
  rw [heq, Walk.concat_eq_append, Walk.concat_eq_append, ← Walk.append_assoc]
  rfl

private lemma universalCover_existsUnique_adj_proj {G : SimpleGraph V} {s₀ : V}
    (x : G.UniversalCoverVert s₀) (u : V) (hu : G.Adj (G.universalCoverProj s₀ x) u) :
    ∃! y : G.UniversalCoverVert s₀,
      (G.universalCover s₀).Adj x y ∧ G.universalCoverProj s₀ y = u := by
  have hex : ∃ y : G.UniversalCoverVert s₀,
      (G.universalCover s₀).Adj x y ∧ G.universalCoverProj s₀ y = u := by
    cases x with | mk xw hx =>
    cases xw with | mk v p =>
    dsimp [universalCoverProj] at hu ⊢
    cases p with
    | nil =>
      exact ⟨⟨⟨u, .cons hu .nil⟩, Walk.isReduced_cons_nil hu⟩,
        universalCover_adj_iff.mpr (Or.inl ⟨hu, rfl⟩), rfl⟩
    | cons h₀ p₀ =>
      obtain ⟨w, q, h', hq_eq⟩ := Walk.exists_cons_eq_concat h₀ p₀
      have hp_red : (q.concat h').IsReduced := hq_eq ▸ hx
      by_cases huw : u = w
      · subst huw
        exact ⟨⟨⟨u, q⟩, isReduced_of_concat hp_red⟩,
          universalCover_adj_iff.mpr (Or.inr ⟨h', hq_eq⟩), rfl⟩
      · exact ⟨⟨⟨u, (Walk.cons h₀ p₀).concat hu⟩, hq_eq ▸ isReduced_concat_of_ne hp_red huw⟩,
          universalCover_adj_iff.mpr (Or.inl ⟨hu, rfl⟩), rfl⟩
  obtain ⟨y, hy_adj, hy_proj⟩ := hex
  refine ⟨y, ⟨hy_adj, hy_proj⟩, fun y' ⟨hy'_adj, hy'_proj⟩ ↦ ?_⟩
  have hproj : y'.1.1 = y.1.1 := hy'_proj.trans hy_proj.symm
  rcases universalCover_adj_iff.mp hy_adj with ⟨h₁, heq₁⟩ | ⟨h₁, heq₁⟩ <;>
    rcases universalCover_adj_iff.mp hy'_adj with ⟨h₂, heq₂⟩ | ⟨h₂, heq₂⟩
  · cases y with | mk yw _ => cases y' with | mk y'w _ =>
    cases yw with | mk yu yp => cases y'w with | mk y'u y'p =>
    dsimp at hproj heq₁ heq₂; subst hproj
    apply Subtype.ext
    change (⟨y'u, y'p⟩ : Σ w : V, G.Walk s₀ w) = ⟨y'u, yp⟩
    rw [heq₂, heq₁]
  · exfalso
    cases y with | mk yw hy => cases y' with | mk y'w _ =>
    cases yw with | mk yu yp => cases y'w with | mk y'u y'p =>
    dsimp at hproj heq₁ heq₂; subst hproj
    exact not_extends_concat_concat h₁ h₂ (heq₁.trans (congrArg (·.concat h₁) heq₂)) hy
  · exfalso
    cases y with | mk yw _ => cases y' with | mk y'w hy' =>
    cases yw with | mk yu yp => cases y'w with | mk y'u y'p =>
    dsimp at hproj heq₁ heq₂; subst hproj
    exact not_extends_concat_concat h₂ h₁ (heq₂.trans (congrArg (·.concat h₂) heq₁)) hy'
  · exact Subtype.ext (sigma_walk_eq_of_concat_eq (heq₁.symm.trans heq₂)).symm

/-- For any connected graph `G`, the projection `G.universalCoverProj s₀` is a local-bijection
covering map from `G.universalCover s₀` onto `G`. -/
theorem Connected.isCovering_universalCoverProj {G : SimpleGraph V} (hG : G.Connected)
    (s₀ : V) :
    IsCovering (G.universalCover s₀) G (G.universalCoverProj s₀) := by
  refine isCovering_iff.mpr ⟨fun _ _ h ↦ universalCover_adj_map h, fun u ↦ ?_,
    fun x u hu ↦ universalCover_existsUnique_adj_proj x u hu⟩
  obtain ⟨w⟩ := hG s₀ u
  exact ⟨⟨⟨u, w.reduce⟩, w.isReduced_reduce⟩, rfl⟩

private lemma isReduced_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : p.IsReduced := by
  rw [Walk.isReduced_iff_not_extends]
  rintro ⟨_, x, y, _, _, p₂, _, hq⟩
  have he := hp.isTrail.edges_nodup
  rw [hq, Walk.edges_append, Walk.edges_cons, Walk.edges_cons, List.nodup_append] at he
  exact (by rw [Sym2.eq_swap]; simp : ¬(s(x, y) :: s(y, x) :: p₂.edges).Nodup) he.2.1

private lemma isPath_of_isReduced {G' : SimpleGraph V'} (hG' : G'.IsAcyclic)
    {a b : V'} {q : G'.Walk a b} (hq : q.IsReduced) : q.IsPath := by
  rw [hG'.isPath_iff_isChain]
  induction q with
  | nil => simp
  | cons h p ih =>
    cases p with
    | nil => simp
    | @cons b c d h₂ r =>
      obtain ⟨hne, htail⟩ := (Walk.isReduced_cons_cons_iff h h₂ r).mp hq
      rw [Walk.edges_cons, Walk.edges_cons, List.isChain_cons_cons]
      refine ⟨fun heq ↦ ?_, by simpa [Walk.edges_cons] using ih htail⟩
      rcases Sym2.eq_iff.mp heq with ⟨hab, _⟩ | ⟨hac, _⟩
      · exact h.ne hab
      · exact hne hac

private lemma isReduced_of_support_map_eq {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    {a b : V'} (q : G'.Walk a b) :
    ∀ {u v : V} {w : G.Walk u v}, w.IsReduced → q.support.map p = w.support → q.IsReduced := by
  induction q with
  | nil => exact fun _ _ ↦ Walk.isReduced_nil _
  | @cons a b e h₁ r ih =>
    intro u v w hw hsupp
    cases r with
    | nil => exact Walk.isReduced_cons_nil h₁
    | @cons b c d h₂ r' =>
      cases w with
      | nil => simp [Walk.support_cons] at hsupp
      | @cons u u₁ v₁ hw₁ w₁ =>
        cases w₁ with
        | nil => simp [Walk.support_cons] at hsupp
        | @cons u₁ u₂ v₁ hw₂ w₂ =>
          simp only [Walk.support_cons, List.map_cons, List.cons.injEq] at hsupp
          obtain ⟨rfl, rfl, hsupp'⟩ := hsupp
          have hu₂ : p c = u₂ := by
            have hhd := congrArg List.head? hsupp'
            rw [← r'.cons_tail_support, ← w₂.cons_tail_support, List.head?_map,
              List.head?_cons, List.head?_cons] at hhd
            exact Option.some.inj hhd
          obtain ⟨hne, hw_tail⟩ := (Walk.isReduced_cons_cons_iff hw₁ hw₂ w₂).mp hw
          have hac : a ≠ c := fun hac ↦ hne (by rw [← hu₂, hac])
          exact (Walk.isReduced_cons_cons_iff h₁ h₂ r').mpr
            ⟨hac, ih hw_tail (by simpa [Walk.support_cons] using hsupp')⟩

private lemma isReduced_map_of_isCovering {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    (hp : IsCovering G' G p) {a b : V'} {q : G'.Walk a b} (hq : q.IsReduced) :
    (q.map hp.toHom).IsReduced := by
  induction q with
  | nil => exact Walk.isReduced_nil _
  | @cons a₀ b₀ _ h r ih =>
    cases r with
    | nil => exact Walk.isReduced_cons_nil (hp.adj_map h)
    | @cons _ c d h₂ r' =>
      obtain ⟨hne, htail⟩ := (Walk.isReduced_cons_cons_iff h h₂ r').mp hq
      have hpac : p a₀ ≠ p c := fun heq ↦ by
        obtain ⟨_, _, huniq⟩ := hp.2.2 b₀ (p c) (hp.adj_map h₂)
        exact hne ((huniq a₀ ⟨h.symm, heq⟩).trans (huniq c ⟨h₂, rfl⟩).symm)
      exact (Walk.isReduced_cons_cons_iff (hp.adj_map h) (hp.adj_map h₂) _).mpr ⟨hpac, ih htail⟩

private lemma isReduced_copy {G : SimpleGraph V} {u v u' v' : V} {p : G.Walk u v}
    (hp : p.IsReduced) (hu : u = u') (hv : v = v') : (p.copy hu hv).IsReduced := by
  subst hu; subst hv; exact hp

private lemma proj_eq_of_support_map_eq {G' : SimpleGraph V'} {G : SimpleGraph V} {p : V' → V}
    {x y : V'} {u v : V} {q : G'.Walk x y} {w : G.Walk u v}
    (h : q.support.map p = w.support) : p y = v := by
  have hlast := congrArg List.getLast? h
  rw [List.getLast?_map, q.support.getLast?_eq_some_getLast q.support_ne_nil,
    w.support.getLast?_eq_some_getLast w.support_ne_nil,
    Walk.getLast_support, Walk.getLast_support] at hlast
  exact Option.some.inj hlast

private noncomputable def universalCoverIsoInv {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p : V' → V} (hp : IsCovering G' G p) (hT' : G'.IsTree) {x₀ : V'} {s₀ : V}
    (hx₀ : p x₀ = s₀) (y : V') : G.UniversalCoverVert s₀ :=
  ⟨⟨p y, ((hT'.uniquePath x₀ y).map hp.toHom).copy ((hp.toHom_apply x₀).trans hx₀)
    (hp.toHom_apply y)⟩,
    isReduced_copy
      (isReduced_map_of_isCovering hp (isReduced_of_isPath (hT'.uniquePath_isPath x₀ y)))
      ((hp.toHom_apply x₀).trans hx₀) (hp.toHom_apply y)⟩

private lemma support_universalCoverIsoInv {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p : V' → V} (hp : IsCovering G' G p) (hT' : G'.IsTree) {x₀ : V'} {s₀ : V}
    (hx₀ : p x₀ = s₀) (y : V') :
    (universalCoverIsoInv hp hT' hx₀ y).1.2.support = (hT'.uniquePath x₀ y).support.map p := by
  dsimp [universalCoverIsoInv]
  refine (Walk.support_copy _ _ _).trans ((Walk.support_map _ _).trans ?_)
  simp [IsCovering.coe_toHom]

private lemma universalCoverIso_left_inv {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p : V' → V} (hp : IsCovering G' G p) (hT' : G'.IsTree) {x₀ : V'} {s₀ : V}
    (hx₀ : p x₀ = s₀) (x : G.UniversalCoverVert s₀) :
    universalCoverIsoInv hp hT' hx₀
      (hp.isStrongCovering.existsUnique_walk_lift x.1.2 hx₀).choose.1 = x := by
  let l := (hp.isStrongCovering.existsUnique_walk_lift x.1.2 hx₀).choose
  have hl_supp : l.2.support.map p = x.1.2.support :=
    (hp.isStrongCovering.existsUnique_walk_lift x.1.2 hx₀).choose_spec.1
  have hp_end : p l.1 = x.1.1 := proj_eq_of_support_map_eq hl_supp
  have hq_eq : l.2 = hT'.uniquePath x₀ l.1 :=
    hT'.uniquePath_eq_of_isPath
      (isPath_of_isReduced hT'.isAcyclic (isReduced_of_support_map_eq l.2 x.2 hl_supp))
  exact universalCoverVert_ext_support hp_end
    (by rw [support_universalCoverIsoInv, ← hq_eq, hl_supp])

private lemma adj_universalCoverIso_forward {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p : V' → V} (hp : IsCovering G' G p) {x₀ : V'} {s₀ : V} (hx₀ : p x₀ = s₀)
    {x₁ x₂ : G.UniversalCoverVert s₀} {h : G.Adj x₁.1.1 x₂.1.1}
    (heq : x₂.1.2 = x₁.1.2.concat h) :
    G'.Adj (hp.isStrongCovering.existsUnique_walk_lift x₁.1.2 hx₀).choose.1
      (hp.isStrongCovering.existsUnique_walk_lift x₂.1.2 hx₀).choose.1 := by
  let l₁ := (hp.isStrongCovering.existsUnique_walk_lift x₁.1.2 hx₀).choose
  have hl₁ : l₁.2.support.map p = x₁.1.2.support :=
    (hp.isStrongCovering.existsUnique_walk_lift x₁.1.2 hx₀).choose_spec.1
  have hy₁p : p l₁.1 = x₁.1.1 := proj_eq_of_support_map_eq hl₁
  have hstep : G.Adj (p l₁.1) x₂.1.1 := hy₁p ▸ h
  let y₂ := hp.liftNeighbor l₁.1 hstep
  have hconcat_supp : (l₁.2.concat (hp.adj_liftNeighbor l₁.1 hstep)).support.map p =
      x₂.1.2.support := by
    rw [Walk.support_concat, List.map_append, List.map_singleton, hp.proj_liftNeighbor, hl₁, heq,
      Walk.support_concat]
  have hy₂_eq : (⟨y₂, l₁.2.concat (hp.adj_liftNeighbor l₁.1 hstep)⟩ : Σ y, G'.Walk x₀ y) =
      (hp.isStrongCovering.existsUnique_walk_lift x₂.1.2 hx₀).choose :=
    (hp.isStrongCovering.existsUnique_walk_lift x₂.1.2 hx₀).choose_spec.2
      ⟨y₂, l₁.2.concat (hp.adj_liftNeighbor l₁.1 hstep)⟩ hconcat_supp
  exact (congrArg Sigma.fst hy₂_eq) ▸ hp.adj_liftNeighbor l₁.1 hstep

private lemma universalCover_adj_of_support_concat {G : SimpleGraph V} {s₀ : V}
    {x y : G.UniversalCoverVert s₀} (h : G.Adj x.1.1 y.1.1)
    (hsupp : y.1.2.support = (x.1.2.concat h).support) :
    (G.universalCover s₀).Adj x y :=
  universalCover_adj_iff.mpr (Or.inl ⟨h, walk_eq_of_support_eq hsupp⟩)

/-- **Pointed tree-covering uniqueness**: if `G'` is a tree covering `G` via `p` and `p x₀ = s₀`,
then `G.universalCover s₀` is canonically isomorphic to `G'` via a pointed graph isomorphism
commuting with `p` and `G.universalCoverProj s₀`. -/
noncomputable def universalCoverIsoOfIsTree {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p : V' → V} (hp : IsCovering G' G p) (hT' : G'.IsTree)
    {x₀ : V'} {s₀ : V} (hx₀ : p x₀ = s₀) :
    G.universalCover s₀ ≃g G' where
  toFun x := (hp.isStrongCovering.existsUnique_walk_lift x.1.2 hx₀).choose.1
  invFun := universalCoverIsoInv hp hT' hx₀
  left_inv := universalCoverIso_left_inv hp hT' hx₀
  right_inv y := by
    have hw_supp : (hT'.uniquePath x₀ y).support.map p =
        (universalCoverIsoInv hp hT' hx₀ y).1.2.support :=
      (support_universalCoverIsoInv hp hT' hx₀ y).symm
    have huniq := (hp.isStrongCovering.existsUnique_walk_lift
      (universalCoverIsoInv hp hT' hx₀ y).1.2 hx₀).choose_spec.2
      ⟨y, hT'.uniquePath x₀ y⟩ hw_supp
    exact (congrArg Sigma.fst huniq).symm
  map_rel_iff' {x₁ x₂} := by
    refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
    · rw [← universalCoverIso_left_inv hp hT' hx₀ x₁, ← universalCoverIso_left_inv hp hT' hx₀ x₂]
      set y₁ := (hp.isStrongCovering.existsUnique_walk_lift x₁.1.2 hx₀).choose.1
      set y₂ := (hp.isStrongCovering.existsUnique_walk_lift x₂.1.2 hx₀).choose.1
      rcases (hT'.adj_iff_isChild_or_isChild (o := x₀)).mp hadj with hc | hc
      · refine universalCover_adj_of_support_concat (hp.adj_map hadj) ?_
        have hcat : hT'.uniquePath x₀ y₂ = (hT'.uniquePath x₀ y₁).concat hadj :=
          hT'.isAcyclic.path_concat (hT'.uniquePath_isPath x₀ y₁) (hT'.uniquePath_isPath x₀ y₂)
            hadj hc.isAncestor
        refine (support_universalCoverIsoInv hp hT' hx₀ y₂).trans ?_
        refine Eq.trans ?_ (Walk.support_concat _ _).symm
        rw [hcat, Walk.support_concat, List.map_append, List.map_singleton,
          support_universalCoverIsoInv]
        rfl
      · refine (universalCover_adj_of_support_concat (hp.adj_map hadj.symm) ?_).symm
        have hcat : hT'.uniquePath x₀ y₁ = (hT'.uniquePath x₀ y₂).concat hadj.symm :=
          hT'.isAcyclic.path_concat (hT'.uniquePath_isPath x₀ y₂) (hT'.uniquePath_isPath x₀ y₁)
            hadj.symm hc.isAncestor
        refine (support_universalCoverIsoInv hp hT' hx₀ y₁).trans ?_
        refine Eq.trans ?_ (Walk.support_concat _ _).symm
        rw [hcat, Walk.support_concat, List.map_append, List.map_singleton,
          support_universalCoverIsoInv]
        rfl
    · rcases universalCover_adj_iff.mp hadj with ⟨_, heq⟩ | ⟨_, heq⟩
      · exact adj_universalCoverIso_forward hp hx₀ heq
      · exact (adj_universalCoverIso_forward hp hx₀ heq).symm

/-- `universalCoverIsoOfIsTree` sends the canonical basepoint to `x₀`. -/
@[simp]
lemma universalCoverIsoOfIsTree_base {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p : V' → V} (hp : IsCovering G' G p) (hT' : G'.IsTree)
    {x₀ : V'} {s₀ : V} (hx₀ : p x₀ = s₀) :
    universalCoverIsoOfIsTree hp hT' hx₀ (G.universalCoverBase s₀) = x₀ := by
  apply (universalCoverIsoOfIsTree hp hT' hx₀).symm.injective
  rw [RelIso.symm_apply_apply]
  dsimp [universalCoverIsoOfIsTree]
  refine universalCoverVert_ext_support hx₀.symm ?_
  rw [support_universalCoverIsoInv, hT'.uniquePath_self]
  simp [universalCoverBase, hx₀]

/-- The inverse of `universalCoverIsoOfIsTree` sends `x₀` to the canonical basepoint. -/
@[simp]
lemma universalCoverIsoOfIsTree_symm_base {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p : V' → V} (hp : IsCovering G' G p) (hT' : G'.IsTree)
    {x₀ : V'} {s₀ : V} (hx₀ : p x₀ = s₀) :
    (universalCoverIsoOfIsTree hp hT' hx₀).symm x₀ = G.universalCoverBase s₀ := by
  apply (universalCoverIsoOfIsTree hp hT' hx₀).injective
  simp

/-- The inverse of `universalCoverIsoOfIsTree` intertwines `G.universalCoverProj s₀` with `p`. -/
@[simp]
lemma universalCoverProj_universalCoverIsoOfIsTree_symm {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p : V' → V} (hp : IsCovering G' G p) (hT' : G'.IsTree)
    {x₀ : V'} {s₀ : V} (hx₀ : p x₀ = s₀) (y : V') :
    G.universalCoverProj s₀ ((universalCoverIsoOfIsTree hp hT' hx₀).symm y) = p y := by
  dsimp [universalCoverIsoOfIsTree, universalCoverIsoInv, universalCoverProj]

/-- `universalCoverIsoOfIsTree` intertwines `p` with `G.universalCoverProj s₀`. -/
lemma proj_universalCoverIsoOfIsTree {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p : V' → V} (hp : IsCovering G' G p) (hT' : G'.IsTree)
    {x₀ : V'} {s₀ : V} (hx₀ : p x₀ = s₀) (x : G.UniversalCoverVert s₀) :
    p (universalCoverIsoOfIsTree hp hT' hx₀ x) = G.universalCoverProj s₀ x := by
  let y := universalCoverIsoOfIsTree hp hT' hx₀ x
  have hxy : x = (universalCoverIsoOfIsTree hp hT' hx₀).symm y :=
    ((universalCoverIsoOfIsTree hp hT' hx₀).symm_apply_apply x).symm
  rw [hxy, RelIso.apply_symm_apply, universalCoverProj_universalCoverIsoOfIsTree_symm]

private def cyclePowerWalk {G : SimpleGraph V} {v : V} (c : G.Walk v v) : ℕ → G.Walk v v
  | 0 => .nil
  | k + 1 => c.append (cyclePowerWalk c k)

private lemma length_cyclePowerWalk {G : SimpleGraph V} {v : V} (c : G.Walk v v) (k : ℕ) :
    (cyclePowerWalk c k).length = k * c.length := by
  induction k with
  | zero => simp [cyclePowerWalk]
  | succ k ih =>
    simp only [cyclePowerWalk, Walk.length_append, ih, Nat.succ_mul]
    omega

private lemma isReduced_cyclePowerWalk {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) (k : ℕ) : (cyclePowerWalk c k).IsReduced := by
  induction k with
  | zero => exact Walk.isReduced_nil v
  | succ k ih =>
    have hcr := hc.isCyclicallyReduced
    refine Walk.isReduced_append_of_isReduced hcr.1 ih fun _ hk_not_nil ↦ ?_
    cases k with
    | zero => simp [cyclePowerWalk] at hk_not_nil
    | succ k' =>
      cases c with
      | nil => exact (hc.not_nil .nil).elim
      | @cons _ u _ h c' =>
        have hsnd : (cyclePowerWalk (.cons h c') (k' + 1)).snd = u := by
          simp [cyclePowerWalk, Walk.cons_append]
        simpa [hsnd] using hc.snd_ne_penultimate.symm

/-- Any tree `G'` admitting a local-bijection covering map onto a non-acyclic graph `G` has
infinitely many vertices. -/
theorem IsCovering.infinite_of_not_isAcyclic {G' : SimpleGraph V'} {G : SimpleGraph V}
    {p : V' → V} (hp : IsCovering G' G p) (hT' : G'.IsTree) (hG : ¬ G.IsAcyclic) :
    Infinite V' := by
  obtain ⟨v, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hG
  obtain ⟨x₀, hx₀⟩ := hp.surjective v
  let e : G.universalCover v ≃g G' := universalCoverIsoOfIsTree hp hT' hx₀
  let f : ℕ → G.UniversalCoverVert v :=
    fun k ↦ ⟨⟨v, cyclePowerWalk c k⟩, isReduced_cyclePowerWalk hc k⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
    have hlen : (cyclePowerWalk c k₁).length = (cyclePowerWalk c k₂).length := by
      have h1 := congrArg (fun z : G.UniversalCoverVert v ↦ z.1.2.length) h
      exact h1
    rw [length_cyclePowerWalk, length_cyclePowerWalk] at hlen
    have hc_pos : 0 < c.length := by have := hc.three_le_length; omega
    exact Nat.eq_of_mul_eq_mul_right hc_pos hlen
  exact Infinite.of_injective (fun k ↦ e (f k)) (e.injective.comp hf_inj)

/-- For any connected non-acyclic graph `G` and basepoint `s₀`, the vertex type
`G.UniversalCoverVert s₀` is infinite. -/
theorem infinite_universalCoverVert_of_not_isAcyclic {G : SimpleGraph V}
    (hG : G.Connected) (hacyc : ¬ G.IsAcyclic) (s₀ : V) :
    Infinite (G.UniversalCoverVert s₀) :=
  (hG.isCovering_universalCoverProj s₀).infinite_of_not_isAcyclic
    (isTree_universalCover G s₀) hacyc

end UniversalCover

/-! ### 3. Half-Tree Partitions Across an Edge -/

section HalfTree

variable {V' V'' : Type*}

/-- The **half-tree** `G'.halfTree u v` on the `u`-side of an ordered pair `(u, v)`: all vertices
strictly closer to `u` than to `v` in `G'.dist`. -/
@[expose] def halfTree (G' : SimpleGraph V') (u v : V') : Set V' :=
  {a : V' | G'.dist a u < G'.dist a v}

/-- Definitional expansion of `SimpleGraph.halfTree`. -/
lemma halfTree_def (G' : SimpleGraph V') (u v : V') :
    G'.halfTree u v = {a : V' | G'.dist a u < G'.dist a v} := rfl

/-- Membership characterization of `SimpleGraph.halfTree`. -/
@[simp, grind =]
lemma mem_halfTree_iff {G' : SimpleGraph V'} {u v a : V'} :
    a ∈ G'.halfTree u v ↔ G'.dist a u < G'.dist a v := Iff.rfl

/-- For any edge `G'.Adj u v`, the endpoint `u` belongs to `G'.halfTree u v`. -/
lemma self_mem_halfTree {G' : SimpleGraph V'} {u v : V'} (hadj : G'.Adj u v) :
    u ∈ G'.halfTree u v := by
  rw [mem_halfTree_iff, dist_self, dist_eq_one_iff_adj.mpr hadj]
  omega

/-- For any edge `G'.Adj u v`, the opposite endpoint `v` does not belong to `G'.halfTree u v`. -/
lemma right_notMem_halfTree {G' : SimpleGraph V'} {u v : V'} (hadj : G'.Adj u v) :
    v ∉ G'.halfTree u v := by
  rw [mem_halfTree_iff, dist_self, dist_eq_one_iff_adj.mpr hadj.symm]
  omega

/-- The two half-trees `G'.halfTree u v` and `G'.halfTree v u` are always disjoint. -/
lemma disjoint_halfTree_symm (G' : SimpleGraph V') (u v : V') :
    Disjoint (G'.halfTree u v) (G'.halfTree v u) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    lt_asymm (mem_halfTree_iff.mp h₁) (mem_halfTree_iff.mp h₂)

/-- Graph isomorphisms preserve `halfTree`. -/
lemma Iso.image_halfTree {G' : SimpleGraph V'} {G'' : SimpleGraph V''}
    (e : G' ≃g G'') (u v : V') :
    e '' G'.halfTree u v = G''.halfTree (e u) (e v) := by
  ext w
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [mem_halfTree_iff, e.dist_eq] using ha
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    have h1 := e.dist_eq (e.symm w) u
    have h2 := e.dist_eq (e.symm w) v
    rw [e.apply_symm_apply] at h1 h2
    rw [mem_halfTree_iff, ← h1, ← h2]
    exact hw

/-- In a tree `G'`, across any edge `G'.Adj u v`, every vertex `a` satisfies
`G'.dist a v = G'.dist a u + 1` or `G'.dist a u = G'.dist a v + 1`. -/
theorem dist_eq_add_one_or_symm_of_adj {G' : SimpleGraph V'} (hT : G'.IsTree)
    {u v : V'} (hadj : G'.Adj u v) (a : V') :
    G'.dist a v = G'.dist a u + 1 ∨ G'.dist a u = G'.dist a v + 1 := by
  rcases (hT.adj_iff_isChild_or_isChild (o := a)).mp hadj with hc | hc
  · exact Or.inl (hT.isChild_iff_adj_and_dist_eq.mp hc).2
  · exact Or.inr (hT.isChild_iff_adj_and_dist_eq.mp hc).2

/-- In a tree `G'`, the half-trees across any edge `G'.Adj u v` cover all of `Set.univ`. -/
theorem halfTree_union_symm {G' : SimpleGraph V'} (hT : G'.IsTree)
    {u v : V'} (hadj : G'.Adj u v) :
    G'.halfTree u v ∪ G'.halfTree v u = Set.univ := by
  ext a
  simp only [Set.mem_union, mem_halfTree_iff, Set.mem_univ, iff_true]
  rcases dist_eq_add_one_or_symm_of_adj hT hadj a with h | h <;> omega

/-- In a tree `G'` with edge `G'.Adj u v`, a vertex misses `G'.halfTree u v` iff it lies in
`G'.halfTree v u`. -/
lemma notMem_halfTree_iff {G' : SimpleGraph V'} (hT : G'.IsTree)
    {u v a : V'} (hadj : G'.Adj u v) :
    a ∉ G'.halfTree u v ↔ a ∈ G'.halfTree v u := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ Set.disjoint_right.mp (disjoint_halfTree_symm G' u v) ha⟩
  have hmem : a ∈ G'.halfTree u v ∪ G'.halfTree v u := by
    rw [halfTree_union_symm hT hadj]
    trivial
  exact hmem.resolve_left ha

/-- In a tree `G'`, if `a ∈ G'.halfTree u v` then every vertex on the unique path from `a` to `u`
also lies in `G'.halfTree u v`. -/
theorem mem_halfTree_of_mem_uniquePath_support {G' : SimpleGraph V'} (hT : G'.IsTree)
    {u v a x : V'} (hadj : G'.Adj u v) (ha : a ∈ G'.halfTree u v)
    (hx : x ∈ (hT.uniquePath a u).support) :
    x ∈ G'.halfTree u v := by
  have hdist_a : G'.dist a v = G'.dist a u + 1 := by
    rcases dist_eq_add_one_or_symm_of_adj hT hadj a with h | h
    · exact h
    · rw [mem_halfTree_iff] at ha; omega
  have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hx
  by_contra hxnot
  have hdist_x : G'.dist x u = G'.dist x v + 1 := by
    rcases dist_eq_add_one_or_symm_of_adj hT hadj x with h | h
    · exfalso; apply hxnot; rw [mem_halfTree_iff]; omega
    · exact h
  have htri : G'.dist a v ≤ G'.dist a x + G'.dist x v := hT.connected.dist_triangle
  omega

/-- In a tree `G'`, if `a ∈ G'.halfTree u v`, then `v` does not lie on the unique path from `a`
to `u`. -/
theorem notMem_uniquePath_support_of_mem_halfTree {G' : SimpleGraph V'} (hT : G'.IsTree)
    {u v a : V'} (hadj : G'.Adj u v) (ha : a ∈ G'.halfTree u v) :
    v ∉ (hT.uniquePath a u).support :=
  fun hv ↦ right_notMem_halfTree hadj (mem_halfTree_of_mem_uniquePath_support hT hadj ha hv)

/-- In a tree `G'`, the induced subgraph on any half-tree `G'.halfTree u v` across an edge is
connected. -/
theorem connected_induce_halfTree {G' : SimpleGraph V'} (hT : G'.IsTree)
    {u v : V'} (hadj : G'.Adj u v) :
    (G'.induce (G'.halfTree u v)).Connected := by
  refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨u, self_mem_halfTree hadj⟩⟩⟩
  have hreach_u : ∀ w : G'.halfTree u v,
      (G'.induce (G'.halfTree u v)).Reachable w ⟨u, self_mem_halfTree hadj⟩ := fun w ↦
    ⟨(hT.uniquePath w.1 u).induce (G'.halfTree u v)
      fun _ hz ↦ mem_halfTree_of_mem_uniquePath_support hT hadj w.2 hz⟩
  exact (hreach_u a).trans (hreach_u b).symm

/-- In a tree `G'`, the induced subgraph on any half-tree `G'.halfTree u v` across an edge is a
subtree. -/
theorem isTree_induce_halfTree {G' : SimpleGraph V'} (hT : G'.IsTree)
    {u v : V'} (hadj : G'.Adj u v) :
    (G'.induce (G'.halfTree u v)).IsTree :=
  ⟨connected_induce_halfTree hT hadj, hT.isAcyclic.induce _⟩

/-- In a tree `G'`, `(u, v)` is the unique directed edge crossing from `G'.halfTree u v` to its
complement. -/
theorem eq_of_adj_of_mem_halfTree_of_notMem {G' : SimpleGraph V'} (hT : G'.IsTree)
    {u v a b : V'} (hadj : G'.Adj u v) (ha : a ∈ G'.halfTree u v)
    (hb : b ∉ G'.halfTree u v) (hab : G'.Adj a b) :
    a = u ∧ b = v := by
  have hda : G'.dist a v = G'.dist a u + 1 := by
    rcases dist_eq_add_one_or_symm_of_adj hT hadj a with h | h
    · exact h
    · rw [mem_halfTree_iff] at ha; omega
  have hdb : G'.dist b u = G'.dist b v + 1 := by
    rcases dist_eq_add_one_or_symm_of_adj hT hadj b with h | h
    · exfalso; apply hb; rw [mem_halfTree_iff]; omega
    · exact h
  have h1 : G'.dist a v ≤ G'.dist a b + G'.dist b v := hT.connected.dist_triangle
  have h2 : G'.dist b u ≤ G'.dist b a + G'.dist a u := hT.connected.dist_triangle
  rw [dist_eq_one_iff_adj.mpr hab] at h1
  rw [dist_eq_one_iff_adj.mpr hab.symm] at h2
  have hdist_eq : G'.dist a u = G'.dist b v := by omega
  have hv_mem : v ∈ (hT.uniquePath u b).support := by
    rw [← hT.isAncestor_def, hT.isAncestor_iff_dist_add_dist_eq,
      dist_eq_one_iff_adj.mpr hadj, dist_comm (u := u) (v := b), dist_comm (u := v) (v := b)]
    omega
  have ha_mem : a ∈ (hT.uniquePath u b).support := by
    rw [← hT.isAncestor_def, hT.isAncestor_iff_dist_add_dist_eq,
      dist_eq_one_iff_adj.mpr hab, dist_comm (u := u) (v := a), dist_comm (u := u) (v := b)]
    omega
  have hconcat : hT.uniquePath u b = (hT.uniquePath u a).concat hab :=
    hT.isAcyclic.path_concat (hT.uniquePath_isPath u a) (hT.uniquePath_isPath u b) hab ha_mem
  rw [hconcat, Walk.support_concat, List.mem_append, List.mem_singleton] at hv_mem
  rcases hv_mem with hv_ua | rfl
  · exfalso
    apply notMem_uniquePath_support_of_mem_halfTree hT hadj ha
    rwa [← hT.uniquePath_reverse u a, Walk.support_reverse, List.mem_reverse]
  · refine ⟨?_, rfl⟩
    rw [← hT.connected.dist_eq_zero_iff]
    simpa [dist_self] using hdist_eq

/-- In an infinite tree `G'`, across any edge `G'.Adj u v`, at least one of the two half-trees
`G'.halfTree u v` or `G'.halfTree v u` is infinite. -/
theorem infinite_halfTree_or_symm {G' : SimpleGraph V'} (hT : G'.IsTree)
    [Infinite V'] {u v : V'} (hadj : G'.Adj u v) :
    Infinite (G'.halfTree u v) ∨ Infinite (G'.halfTree v u) := by
  rw [Set.infinite_coe_iff, Set.infinite_coe_iff]
  by_contra! hfin
  have huniv : (Set.univ : Set V').Finite := by
    rw [← halfTree_union_symm hT hadj]
    exact hfin.1.union hfin.2
  exact Set.infinite_univ huniv

end HalfTree

/-! ### 4. Concrete Nontrivial Positive and Negative Witnesses -/

section Witnesses

private lemma isCycle_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (Walk.cons hab (.cons hbc (.cons hca .nil))).IsCycle :=
  Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [Walk.isPath_def, hca.ne, hbc.ne, hab.ne.symm], by simp⟩

private lemma completeThree_not_isAcyclic : ¬ (completeGraph (Fin 3)).IsAcyclic :=
  fun hacyc ↦ hacyc _ (isCycle_triangle (G := completeGraph (Fin 3)) (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide))

private lemma universalCover_walk_from_cons {V : Type*} {G : SimpleGraph V} {s₀ v u : V}
    (h : G.Adj s₀ v) {w' : G.Walk v u} (hw : (Walk.cons h w').IsReduced) :
    ∃ (y : G.UniversalCoverVert s₀) (hy : (G.universalCover s₀).Adj (G.universalCoverBase s₀) y)
      (q₀ : (G.universalCover s₀).Walk y (mkUCV (.cons h w') hw)),
      G.universalCoverProj s₀ y = v ∧
        (Walk.cons hy q₀).IsPath ∧ q₀.length = w'.length := by
  obtain ⟨q, hsupp⟩ := universalCover_walk_to_vert (Walk.cons h w').length (.cons h w') hw rfl
  have hq_path : q.IsPath :=
    isPath_of_isReduced (isAcyclic_universalCover G s₀) (isReduced_of_support_map_eq q hw hsupp)
  have hq_len : q.length = w'.length + 1 := by
    have hl : (q.support.map (G.universalCoverProj s₀)).length = (Walk.cons h w').support.length :=
      congrArg List.length hsupp
    rw [List.length_map, Walk.length_support, Walk.length_support, Walk.length_cons] at hl
    omega
  revert hq_len; revert hsupp; revert hq_path
  cases q with
  | @cons _ y _ hy q₀ =>
    intro hq_path hsupp hq_len
    have hy_proj : G.universalCoverProj s₀ y = v := by
      have h1 := congrArg List.tail hsupp
      rw [Walk.support_cons, List.map_cons, List.tail_cons,
        Walk.support_cons, List.tail_cons] at h1
      have h2 := congrArg List.head? h1
      rw [List.head?_map, ← q₀.cons_tail_support, ← w'.cons_tail_support,
        List.head?_cons, List.head?_cons] at h2
      exact Option.some.inj (by simpa using h2)
    have hq₀_len : q₀.length = w'.length := by
      rw [Walk.length_cons] at hq_len
      omega
    exact ⟨y, hy, q₀, hy_proj, hq_path, hq₀_len⟩

private lemma mem_halfTree_universalCover_of_cons_eq {V : Type*} {G : SimpleGraph V} {s₀ v u : V}
    (h : G.Adj s₀ v) {w' : G.Walk v u} (hw : (Walk.cons h w').IsReduced) :
    (mkUCV (.cons h w') hw : G.UniversalCoverVert s₀) ∈
      (G.universalCover s₀).halfTree (mkUCV (.cons h .nil) (Walk.isReduced_cons_nil h))
        (G.universalCoverBase s₀) := by
  let v₁ := mkUCV (.cons h .nil) (Walk.isReduced_cons_nil h)
  let x := mkUCV (.cons h w') hw
  change x ∈ (G.universalCover s₀).halfTree v₁ (G.universalCoverBase s₀)
  obtain ⟨y, hy, q₀, hy_proj, hq_path, hq₀_len⟩ := universalCover_walk_from_cons h hw
  have hadj : (G.universalCover s₀).Adj (G.universalCoverBase s₀) v₁ :=
    universalCover_adj_iff.mpr (Or.inl ⟨h, rfl⟩)
  obtain ⟨_, _, huniq⟩ := universalCover_existsUnique_adj_proj (G.universalCoverBase s₀) v h
  have hy_eq : y = v₁ := (huniq y ⟨hy, hy_proj⟩).trans (huniq v₁ ⟨hadj, rfl⟩).symm
  let q₀' : (G.universalCover s₀).Walk v₁ x := q₀.copy hy_eq rfl
  have hT := isTree_universalCover G s₀
  have hdu : (G.universalCover s₀).dist x (G.universalCoverBase s₀) = w'.length + 1 := by
    rw [dist_comm, ← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hq_path,
      Walk.length_cons, hq₀_len]
  have hdv : (G.universalCover s₀).dist x v₁ ≤ w'.length := by
    have hlen : q₀'.length = w'.length := by simpa [q₀'] using hq₀_len
    exact (dist_le q₀'.reverse).trans (by rw [Walk.length_reverse, hlen])
  rw [mem_halfTree_iff]
  omega

private lemma mem_halfTree_universalCover_of_cons_ne {V : Type*} {G : SimpleGraph V}
    {s₀ v v' u : V}
    (h : G.Adj s₀ v) (h' : G.Adj s₀ v') (hne : v' ≠ v) {w' : G.Walk v' u}
    (hw : (Walk.cons h' w').IsReduced) :
    (mkUCV (.cons h' w') hw : G.UniversalCoverVert s₀) ∈
      (G.universalCover s₀).halfTree (G.universalCoverBase s₀)
        (mkUCV (.cons h .nil) (Walk.isReduced_cons_nil h)) := by
  let v₁ := mkUCV (.cons h .nil) (Walk.isReduced_cons_nil h)
  let x := mkUCV (.cons h' w') hw
  change x ∈ (G.universalCover s₀).halfTree (G.universalCoverBase s₀) v₁
  obtain ⟨y, hy, q₀, hy_proj, hq_path, hq₀_len⟩ := universalCover_walk_from_cons h' hw
  have hadj : (G.universalCover s₀).Adj (G.universalCoverBase s₀) v₁ :=
    universalCover_adj_iff.mpr (Or.inl ⟨h, rfl⟩)
  have hyv : v₁ ≠ y := fun heq ↦ hne (by rw [← hy_proj, ← heq]; rfl)
  have hcons_red : (Walk.cons hadj.symm (Walk.cons hy q₀)).IsReduced :=
    (Walk.isReduced_cons_cons_iff hadj.symm hy q₀).mpr ⟨hyv, isReduced_of_isPath hq_path⟩
  have hT := isTree_universalCover G s₀
  have hcons_path : (Walk.cons hadj.symm (Walk.cons hy q₀)).IsPath :=
    isPath_of_isReduced hT.isAcyclic hcons_red
  have hdu : (G.universalCover s₀).dist x (G.universalCoverBase s₀) = w'.length + 1 := by
    rw [dist_comm, ← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hq_path,
      Walk.length_cons, hq₀_len]
  have hdv : (G.universalCover s₀).dist x v₁ = w'.length + 2 := by
    rw [dist_comm, ← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hcons_path,
      Walk.length_cons, Walk.length_cons, hq₀_len]
  rw [mem_halfTree_iff]
  omega

/-- Positive witness: `(completeGraph (Fin 3)).universalCover 0` is a tree. -/
theorem isTree_universalCover_completeGraph_fin_three :
    ((completeGraph (Fin 3)).universalCover 0).IsTree :=
  isTree_universalCover (completeGraph (Fin 3)) 0

/-- Positive witness: `(completeGraph (Fin 3)).universalCoverProj 0` is a local-bijection
covering map onto `completeGraph (Fin 3)`. -/
theorem isCovering_universalCoverProj_completeGraph_fin_three :
    IsCovering ((completeGraph (Fin 3)).universalCover 0) (completeGraph (Fin 3))
      ((completeGraph (Fin 3)).universalCoverProj 0) :=
  (connected_top (V := Fin 3)).isCovering_universalCoverProj 0

/-- Positive infinite witness: the universal cover vertex type
`(completeGraph (Fin 3)).UniversalCoverVert 0` is infinite. -/
theorem infinite_universalCoverVert_completeGraph_fin_three :
    Infinite ((completeGraph (Fin 3)).UniversalCoverVert 0) :=
  infinite_universalCoverVert_of_not_isAcyclic (connected_top (V := Fin 3))
    completeThree_not_isAcyclic 0

/-- Positive half-tree witness on `(completeGraph (Fin 3)).universalCover 0`: across the edge from
the basepoint `u₀` to the lifted neighbor `v₁` over `1`, the two half-trees form a disjoint union
partition of `Set.univ` into connected subtrees, both of which are infinite. -/
theorem halfTree_universalCover_completeGraph_fin_three_witness :
    let G := completeGraph (Fin 3)
    let T := G.universalCover 0
    let u₀ := G.universalCoverBase 0
    let v₁ : G.UniversalCoverVert 0 :=
      ⟨⟨1, .cons (by decide : G.Adj 0 1) .nil⟩, Walk.isReduced_cons_nil _⟩
    T.Adj u₀ v₁ ∧
      T.halfTree u₀ v₁ ∪ T.halfTree v₁ u₀ = Set.univ ∧
      Disjoint (T.halfTree u₀ v₁) (T.halfTree v₁ u₀) ∧
      (T.induce (T.halfTree u₀ v₁)).Connected ∧
      (T.induce (T.halfTree v₁ u₀)).Connected ∧
      Infinite (T.halfTree u₀ v₁) ∧
      Infinite (T.halfTree v₁ u₀) := by
  intro G T u₀ v₁
  have hT : T.IsTree := isTree_universalCover_completeGraph_fin_three
  have h01 : G.Adj 0 1 := by decide
  have h02 : G.Adj 0 2 := by decide
  have h12 : G.Adj 1 2 := by decide
  have h20 : G.Adj 2 0 := by decide
  have hadj : T.Adj u₀ v₁ := universalCover_adj_iff.mpr (Or.inl ⟨h01, rfl⟩)
  let c₁ : G.Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
  let c₂ : G.Walk 0 0 := .cons h02 (.cons h12.symm (.cons h01.symm .nil))
  have hc₁ : c₁.IsCycle := isCycle_triangle h01 h12 h20
  have hc₂ : c₂.IsCycle := isCycle_triangle h02 h12.symm h01.symm
  let w₁ : ℕ → G.Walk 1 0 := fun k ↦ .cons h12 (.cons h20 (cyclePowerWalk c₁ k))
  let w₂ : ℕ → G.Walk 2 0 := fun k ↦ .cons h12.symm (.cons h01.symm (cyclePowerWalk c₂ k))
  let f₁ : ℕ → T.halfTree v₁ u₀ := fun k ↦
    ⟨mkUCV (.cons h01 (w₁ k)) (isReduced_cyclePowerWalk hc₁ (k + 1)),
      mem_halfTree_universalCover_of_cons_eq h01 (isReduced_cyclePowerWalk hc₁ (k + 1))⟩
  let f₂ : ℕ → T.halfTree u₀ v₁ := fun k ↦
    ⟨mkUCV (.cons h02 (w₂ k)) (isReduced_cyclePowerWalk hc₂ (k + 1)),
      mem_halfTree_universalCover_of_cons_ne h01 h02 (by decide)
        (isReduced_cyclePowerWalk hc₂ (k + 1))⟩
  have hf₁_inj : Function.Injective f₁ := fun k₁ k₂ h ↦ by
    have hlen := congrArg (fun z : T.halfTree v₁ u₀ ↦ z.1.1.2.length) h
    change (cyclePowerWalk c₁ (k₁ + 1)).length = (cyclePowerWalk c₁ (k₂ + 1)).length at hlen
    rw [length_cyclePowerWalk, length_cyclePowerWalk] at hlen
    have := Nat.eq_of_mul_eq_mul_right (by simp [c₁] : 0 < c₁.length) hlen
    omega
  have hf₂_inj : Function.Injective f₂ := fun k₁ k₂ h ↦ by
    have hlen := congrArg (fun z : T.halfTree u₀ v₁ ↦ z.1.1.2.length) h
    change (cyclePowerWalk c₂ (k₁ + 1)).length = (cyclePowerWalk c₂ (k₂ + 1)).length at hlen
    rw [length_cyclePowerWalk, length_cyclePowerWalk] at hlen
    have := Nat.eq_of_mul_eq_mul_right (by simp [c₂] : 0 < c₂.length) hlen
    omega
  exact ⟨hadj, halfTree_union_symm hT hadj, disjoint_halfTree_symm T u₀ v₁,
    connected_induce_halfTree hT hadj, connected_induce_halfTree hT hadj.symm,
    Infinite.of_injective f₂ hf₂_inj, Infinite.of_injective f₁ hf₁_inj⟩

private lemma isTree_pathGraph_three : (pathGraph 3).IsTree :=
  isTree_iff_connected_and_card.mpr ⟨connected_pathGraph_add_one 2, by
    have hcard : (pathGraph 3).edgeFinset.card = 2 := by decide
    rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset, hcard,
      Nat.card_eq_fintype_card]
    decide⟩

/-- Tree/negative witness: the universal cover of `pathGraph 3` based at `0` is isomorphic to
`pathGraph 3`. -/
noncomputable def universalCoverPathGraphThreeIso :
    (pathGraph 3).universalCover 0 ≃g pathGraph 3 :=
  universalCoverIsoOfIsTree (isCovering_id (pathGraph 3)) isTree_pathGraph_three (x₀ := 0) rfl

/-- Tree/negative witness: `(pathGraph 3).UniversalCoverVert 0` is finite. -/
theorem finite_universalCoverVert_pathGraph_three :
    Finite ((pathGraph 3).UniversalCoverVert 0) :=
  Finite.of_equiv (Fin 3) universalCoverPathGraphThreeIso.toEquiv.symm

/-- Combined tree witness on `pathGraph 3`: `(pathGraph 3).universalCover 0 ≃g pathGraph 3`, its
vertex type is finite, and its cardinality equals `3`. -/
theorem universalCover_pathGraph_three_witness :
    Nontrivial (Fin 3) ∧
      Nonempty ((pathGraph 3).universalCover 0 ≃g pathGraph 3) ∧
      Finite ((pathGraph 3).UniversalCoverVert 0) ∧
      Nat.card ((pathGraph 3).UniversalCoverVert 0) = 3 :=
  ⟨inferInstance, ⟨universalCoverPathGraphThreeIso⟩,
    finite_universalCoverVert_pathGraph_three, by
    rw [Nat.card_congr universalCoverPathGraphThreeIso.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_fin]⟩

private def fin3ToFin2 (i : Fin 3) : Fin 2 := if i = 0 then 0 else 1

/-- Sharpness witness for `hT' : G'.IsTree` in `IsCovering.infinite_of_not_isAcyclic`: the
modulo-3 projection `C₆ → K₃` is a local-bijection covering map onto the non-acyclic graph
`completeGraph (Fin 3)` whose domain `Fin 6` is finite because `cycleGraph 6` is not acyclic. -/
theorem isCovering_cycleGraph_six_completeGraph_fin_three :
    IsCovering (cycleGraph 6) (completeGraph (Fin 3))
        (fun i : Fin 6 ↦ (⟨i.1 % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3)) ∧
      ¬ (completeGraph (Fin 3)).IsAcyclic ∧
      Finite (Fin 6) ∧
      ¬ (cycleGraph 6).IsTree := by
  let fin6ToFin3 : Fin 6 → Fin 3 := fun i ↦ ⟨i.1 % 3, Nat.mod_lt _ (by omega)⟩
  refine ⟨⟨by decide, ?_, ?_⟩, completeThree_not_isAcyclic, inferInstance, fun hT ↦ ?_⟩
  · intro u
    fin_cases u
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · intro x u hxu
    have hex : ∀ (a : Fin 6) (b : Fin 3),
        (completeGraph (Fin 3)).Adj (fin6ToFin3 a) b →
        ∃ y : Fin 6, ((cycleGraph 6).Adj a y ∧ fin6ToFin3 y = b) ∧
          ∀ y' : Fin 6, ((cycleGraph 6).Adj a y' ∧ fin6ToFin3 y' = b) → y' = y := by decide
    exact hex x u hxu
  · have hcard := hT.ncard_edgeSet_add_one
    have hedg : (cycleGraph 6).edgeSet.ncard = 6 := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
      decide
    rw [hedg, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega

/-- Separation witness between weak coverings and local-bijection coverings: collapsing two
vertices of `K₃` yields a surjective weak covering `K₃ → K₂` that is not a local-bijection
covering map. -/
theorem exists_nontrivial_weakCovering_not_isCovering_witness :
    ∃ (G' : SimpleGraph (Fin 3)) (G : SimpleGraph (Fin 2)) (p : Fin 3 → Fin 2),
      PaperLib.SimpleGraph.IsWeakCovering G' G p ∧
        Function.Surjective p ∧ ¬ IsCovering G' G p := by
  refine ⟨completeGraph (Fin 3), completeGraph (Fin 2), fin3ToFin2, ?_, ?_, ?_⟩
  · exact PaperLib.SimpleGraph.isWeakCovering_iff.mpr
      ⟨by decide, fun x u hxu ↦ (by decide : ∀ (a : Fin 3) (b : Fin 2),
        (completeGraph (Fin 2)).Adj (fin3ToFin2 a) b →
          ∃ y : Fin 3, (completeGraph (Fin 3)).Adj a y ∧ fin3ToFin2 y = b) x u hxu⟩
  · intro u
    fin_cases u
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro hcov
    obtain ⟨_, _, huniq⟩ := hcov.2.2 0 1 (by decide)
    exact (by decide : (1 : Fin 3) ≠ 2)
      ((huniq 1 ⟨by decide, by decide⟩).trans (huniq 2 ⟨by decide, by decide⟩).symm)

end Witnesses

end SimpleGraph
