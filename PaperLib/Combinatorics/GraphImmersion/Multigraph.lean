module

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.GraphImmersion.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph
public import TauCeti.Combinatorics.Graph.Simple

/-!
# Finite Loopless Multigraphs, Multigraph Immersions, Edge Lifting, and Quotient Poset

Develops multigraph immersion theory on Mathlib's `Graph α β`, canonical finite loopless
skeletons `Graph.FinLooplessGraph`, single edge-lifting, and the quotient poset
`Graph.FinLooplessGraphIso`:

1. **Canonical finite loopless skeletons (`Graph.FinLooplessGraph`)**: bundles `(numVerts,
   numEdges, graph)` with full vertex/edge sets and looplessness, `Countable`, extensionality,
   and canonical skeletonization `Graph.toFinLooplessGraph` + `Graph.isoToFinLooplessGraph`.
2. **Multigraph immersions (`Graph.IsImmersion`, `Graph.HasImmersion`)**: injective branch-vertex
   maps with unoriented pairwise edge-disjoint trails (equivalent to simple paths via
   `isImmersion_iff_exists_isPath`), preorder laws, subgraph/homomorphism/iso functoriality,
   single edge-lifting `Graph.liftEdges`, and `Graph.ofSimpleGraph` equivalence.
3. **Monotonicity, finite antisymmetry, and `Graph.FinLooplessGraphIso`**: `Nat.card` vertex/edge
   bounds, `incidenceCount` monotonicity, `HasImmersion.nonempty_iso`, and the countable
   nontrivial well-founded partial order `Graph.FinLooplessGraphIso`.
4. **Simple-graph skeleton embedding (`Graph.ofSimpleGraphFin`)**: canonical embedding of
   `SimpleGraph (Fin n)` into `Graph.FinLooplessGraph` preserving immersion.

## Main declarations

* `Graph.FinLooplessGraph`, `Graph.toFinLooplessGraph`, `Graph.isoToFinLooplessGraph`,
  `Graph.FinLooplessGraphIso`, `Graph.toFinLooplessGraphIso`.
* `Graph.IsImmersion`, `Graph.HasImmersion`, `Graph.isImmersion_iff_exists_isPath`,
  `Graph.liftEdges`, `Graph.hasImmersion_liftEdges`, `Graph.hasImmersion_ofSimpleGraph_iff`.
* `Graph.HasImmersion.natCard_vertexSet_le`, `Graph.HasImmersion.natCard_edgeSet_le`,
  `Graph.IsImmersion.incidenceCount_le`, `Graph.HasImmersion.nonempty_iso`.
* `Graph.simpleToFinGraph`, `Graph.ofSimpleGraphFin`, `Graph.isoOfSimpleGraphFin`,
  `Graph.hasImmersion_ofSimpleGraphFin_iff`.
-/

@[expose] public section

open Set
open scoped Graph Sym2

namespace Graph

/-! ### Section 1: Canonical Finite Loopless Multigraph Skeletons -/

section FinLooplessGraphSec

/-- Canonical finite loopless multigraph skeleton on `Fin n` and `Fin m` with full vertex and
edge sets (`V = Set.univ`, `E = Set.univ`). -/
abbrev FinLooplessGraph : Type :=
  {G : Σ n m : ℕ, Graph (Fin n) (Fin m) //
    V(G.2.2) = Set.univ ∧ E(G.2.2) = Set.univ ∧ G.2.2.Loopless}

namespace FinLooplessGraph

/-- Constructs a canonical finite loopless multigraph skeleton on `Fin numVerts` and
`Fin numEdges`. -/
abbrev mk (numVerts numEdges : ℕ) (graph : Graph (Fin numVerts) (Fin numEdges))
    (vertexSet_eq : V(graph) = Set.univ) (edgeSet_eq : E(graph) = Set.univ)
    (loopless : graph.Loopless) : FinLooplessGraph :=
  ⟨⟨numVerts, numEdges, graph⟩, vertexSet_eq, edgeSet_eq, loopless⟩

/-- Number of vertices of a canonical finite loopless multigraph skeleton. -/
abbrev numVerts (G : FinLooplessGraph) : ℕ := G.1.1

/-- Number of edges of a canonical finite loopless multigraph skeleton. -/
abbrev numEdges (G : FinLooplessGraph) : ℕ := G.1.2.1

/-- Underlying `Graph` of a canonical finite loopless multigraph skeleton. -/
abbrev graph (G : FinLooplessGraph) : Graph (Fin G.numVerts) (Fin G.numEdges) := G.1.2.2

theorem vertexSet_eq (G : FinLooplessGraph) : V(G.graph) = Set.univ := G.2.1

theorem edgeSet_eq (G : FinLooplessGraph) : E(G.graph) = Set.univ := G.2.2.1

instance loopless (G : FinLooplessGraph) : G.graph.Loopless := G.2.2.2

theorem mem_vertexSet (G : FinLooplessGraph) (v : Fin G.numVerts) : v ∈ V(G.graph) :=
  G.vertexSet_eq.symm ▸ Set.mem_univ v

theorem mem_edgeSet (G : FinLooplessGraph) (e : Fin G.numEdges) : e ∈ E(G.graph) :=
  G.edgeSet_eq.symm ▸ Set.mem_univ e

theorem natCard_vertexSet (G : FinLooplessGraph) : Nat.card V(G.graph) = G.numVerts := by
  rw [G.vertexSet_eq, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]

theorem natCard_edgeSet (G : FinLooplessGraph) : Nat.card E(G.graph) = G.numEdges := by
  rw [G.edgeSet_eq, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]

theorem ncard_vertexSet (G : FinLooplessGraph) : V(G.graph).ncard = G.numVerts := by
  rw [G.vertexSet_eq, Set.ncard_univ, Nat.card_fin]

theorem ncard_edgeSet (G : FinLooplessGraph) : E(G.graph).ncard = G.numEdges := by
  rw [G.edgeSet_eq, Set.ncard_univ, Nat.card_fin]

/-- Extensionality for `Graph.FinLooplessGraph` via `IsLink` equivalence. -/
theorem ext_isLink {G H : FinLooplessGraph} (hV : G.numVerts = H.numVerts)
    (hE : G.numEdges = H.numEdges)
    (hlink : ∀ (e : Fin G.numEdges) (x y : Fin G.numVerts),
      G.graph.IsLink e x y ↔ H.graph.IsLink (Fin.cast hE e) (Fin.cast hV x) (Fin.cast hV y)) :
    G = H := by
  rcases G with ⟨⟨n₁, m₁, g₁⟩, hV₁, hE₁, hL₁⟩; rcases H with ⟨⟨n₂, m₂, g₂⟩, hV₂, hE₂, hL₂⟩
  change n₁ = n₂ at hV; change m₁ = m₂ at hE; subst hV; subst hE
  have hg : g₁ = g₂ := Graph.ext (hV₁.trans hV₂.symm) fun e x y ↦ by simpa using hlink e x y
  subst hg; rfl

end FinLooplessGraph

/-- `Graph.FinLooplessGraph` is countable. -/
instance instCountableFinLooplessGraph : Countable FinLooplessGraph := by
  classical
  let enc : FinLooplessGraph → Σ n m : ℕ, Fin m → Fin n → Fin n → Bool :=
    fun G ↦ ⟨G.numVerts, G.numEdges, fun e x y ↦ decide (G.graph.IsLink e x y)⟩
  refine Function.Injective.countable (f := enc) fun G H hGH ↦ ?_
  have hV : (enc G).1 = (enc H).1 := congrArg Sigma.fst hGH
  rcases G with ⟨⟨n₁, m₁, g₁⟩, hV₁, hE₁, hL₁⟩; rcases H with ⟨⟨n₂, m₂, g₂⟩, hV₂, hE₂, hL₂⟩
  change n₁ = n₂ at hV; subst hV
  have h1 : (⟨m₁, fun e x y ↦ decide (g₁.IsLink e x y)⟩ :
      Σ m : ℕ, Fin m → Fin n₁ → Fin n₁ → Bool) =
      ⟨m₂, fun e x y ↦ decide (g₂.IsLink e x y)⟩ := eq_of_heq (Sigma.ext_iff.mp hGH).2
  have hE : m₁ = m₂ := congrArg Sigma.fst h1; subst hE
  have hfun : (fun e x y ↦ decide (g₁.IsLink e x y)) = (fun e x y ↦ decide (g₂.IsLink e x y)) :=
    eq_of_heq (Sigma.ext_iff.mp h1).2
  refine FinLooplessGraph.ext_isLink rfl rfl fun e x y ↦ ?_
  simpa using congrArg (· = true) (congrFun (congrFun (congrFun hfun e) x) y)

/-- Canonical finite skeleton of an arbitrary finite loopless multigraph. -/
noncomputable def toFinLooplessGraph {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] : FinLooplessGraph :=
  let eV := Finite.equivFin V(G); let eE := Finite.equivFin E(G)
  FinLooplessGraph.mk (Nat.card V(G)) (Nat.card E(G))
    { vertexSet := Set.univ, edgeSet := Set.univ
      IsLink := fun e i j ↦ G.IsLink (eE.symm e).1 (eV.symm i).1 (eV.symm j).1
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦
        (h₁.left_eq_or_eq h₂).imp (fun h ↦ eV.symm.injective (Subtype.ext h))
          (fun h ↦ eV.symm.injective (Subtype.ext h))
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun _ ↦ let ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (eE.symm e).2
          ⟨eV ⟨x, hxy.left_mem⟩, eV ⟨y, hxy.right_mem⟩, by
            simpa only [Equiv.symm_apply_apply] using hxy⟩, fun _ ↦ Set.mem_univ e⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
    rfl rfl ⟨fun e x h ↦ G.not_isLoopAt (eE.symm e).1 (eV.symm x).1 h⟩

/-- Canonical isomorphism between `G` and `(Graph.toFinLooplessGraph G).graph`. -/
noncomputable def isoToFinLooplessGraph {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] : G.Iso (toFinLooplessGraph G).graph where
  vertexEquiv := (Finite.equivFin V(G)).trans (Equiv.Set.univ _).symm
  edgeEquiv := (Finite.equivFin E(G)).trans (Equiv.Set.univ _).symm
  map_isLink_iff e x y := by
    change G.IsLink ((Finite.equivFin E(G)).symm ((Finite.equivFin E(G)) e)).1
      ((Finite.equivFin V(G)).symm ((Finite.equivFin V(G)) x)).1
      ((Finite.equivFin V(G)).symm ((Finite.equivFin V(G)) y)).1 ↔ G.IsLink e.1 x.1 y.1
    simp only [Equiv.symm_apply_apply]

theorem nonempty_iso_toFinLooplessGraph {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] :
    Nonempty (G.Iso (toFinLooplessGraph G).graph) := ⟨isoToFinLooplessGraph G⟩

end FinLooplessGraphSec

/-! ### Section 2: Multigraph Immersions and Path Equivalence -/

section ImmersionDefs

variable {α₁ β₁ α₂ β₂ : Type*}

/-- An injective vertex map `f : V(H) → V(G)` extends to an *immersion* of `H` in `G` if there
is an unoriented family of pairwise edge-disjoint trails in `G` realizing every edge of `H`. -/
def IsImmersion (H : Graph α₁ β₁) (G : Graph α₂ β₂) (f : V(H) → V(G)) : Prop :=
  Function.Injective f ∧
    ∃ P : ∀ (e : E(H)) (x y : V(H)), H.IsLink e.1 x.1 y.1 → G.Walk (f x).1 (f y).1,
      (∀ e x y h, P e y x h.symm = (P e x y h).reverse) ∧
      (∀ e x y h, (P e x y h).IsTrail) ∧
      ∀ (e₁ e₂ : E(H)), e₁ ≠ e₂ → ∀ x₁ y₁ x₂ y₂ h₁ h₂,
        List.Disjoint (P e₁ x₁ y₁ h₁).edges (P e₂ x₂ y₂ h₂).edges

theorem isImmersion_def (H : Graph α₁ β₁) (G : Graph α₂ β₂) (f : V(H) → V(G)) :
    IsImmersion H G f = (Function.Injective f ∧
      ∃ P : ∀ (e : E(H)) (x y : V(H)), H.IsLink e.1 x.1 y.1 → G.Walk (f x).1 (f y).1,
        (∀ e x y h, P e y x h.symm = (P e x y h).reverse) ∧ (∀ e x y h, (P e x y h).IsTrail) ∧
        ∀ (e₁ e₂ : E(H)), e₁ ≠ e₂ → ∀ x₁ y₁ x₂ y₂ h₁ h₂,
          List.Disjoint (P e₁ x₁ y₁ h₁).edges (P e₂ x₂ y₂ h₂).edges) := rfl

@[grind =]
theorem isImmersion_iff (H : Graph α₁ β₁) (G : Graph α₂ β₂) (f : V(H) → V(G)) :
    IsImmersion H G f ↔ Function.Injective f ∧
      ∃ P : ∀ (e : E(H)) (x y : V(H)), H.IsLink e.1 x.1 y.1 → G.Walk (f x).1 (f y).1,
        (∀ e x y h, P e y x h.symm = (P e x y h).reverse) ∧ (∀ e x y h, (P e x y h).IsTrail) ∧
        ∀ (e₁ e₂ : E(H)), e₁ ≠ e₂ → ∀ x₁ y₁ x₂ y₂ h₁ h₂,
          List.Disjoint (P e₁ x₁ y₁ h₁).edges (P e₂ x₂ y₂ h₂).edges := Iff.rfl

theorem IsImmersion.injective {H : Graph α₁ β₁} {G : Graph α₂ β₂} {f : V(H) → V(G)}
    (hf : IsImmersion H G f) : Function.Injective f := hf.1

/-- A host multigraph `G` *contains an immersion* of `H` if some vertex map extends to an
immersion of `H` in `G`. -/
def HasImmersion (G : Graph α₂ β₂) (H : Graph α₁ β₁) : Prop := ∃ f : V(H) → V(G), IsImmersion H G f

theorem hasImmersion_def (G : Graph α₂ β₂) (H : Graph α₁ β₁) :
    G.HasImmersion H = ∃ f : V(H) → V(G), IsImmersion H G f := rfl

@[grind =] theorem hasImmersion_iff (G : Graph α₂ β₂) (H : Graph α₁ β₁) :
    G.HasImmersion H ↔ ∃ f : V(H) → V(G), IsImmersion H G f := Iff.rfl

private noncomputable def canonEndpoints {H : Graph α₁ β₁} (e : E(H)) :
    Σ x y : V(H), { _h : H.IsLink e.1 x.1 y.1 // True } :=
  let h := H.exists_isLink_of_mem_edgeSet e.2
  ⟨⟨h.choose, h.choose_spec.choose_spec.left_mem⟩,
   ⟨h.choose_spec.choose, h.choose_spec.choose_spec.right_mem⟩,
   ⟨h.choose_spec.choose_spec, trivial⟩⟩

private lemma ne_of_canonEndpoints {H : Graph α₁ β₁} [H.Loopless] (e : E(H)) :
    (canonEndpoints e).1 ≠ (canonEndpoints e).2.1 := fun heq ↦
  H.not_isLoopAt e.1 (canonEndpoints e).1.1
    (by have h0 := (canonEndpoints e).2.2.1; rwa [← congrArg Subtype.val heq] at h0)

private noncomputable def symmWalkFam {H : Graph α₁ β₁} {G : Graph α₂ β₂} {f : V(H) → V(G)}
    (P : ∀ (e : E(H)) (x y : V(H)), H.IsLink e.1 x.1 y.1 → G.Walk (f x).1 (f y).1)
    (e : E(H)) (x y : V(H)) (h : H.IsLink e.1 x.1 y.1) : G.Walk (f x).1 (f y).1 := by
  classical
  let c := canonEndpoints e
  exact if hxy : x = c.1 ∧ y = c.2.1 then
    (P e c.1 c.2.1 c.2.2.1).copy (congrArg (fun v ↦ (f v).1) hxy.1.symm)
      (congrArg (fun v ↦ (f v).1) hxy.2.symm)
  else
    have hyx : x = c.2.1 ∧ y = c.1 := by
      rcases h.eq_and_eq_or_eq_and_eq c.2.2.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      exacts [(hxy ⟨Subtype.ext hx, Subtype.ext hy⟩).elim, ⟨Subtype.ext hx, Subtype.ext hy⟩]
    (P e c.1 c.2.1 c.2.2.1).reverse.copy (congrArg (fun v ↦ (f v).1) hyx.1.symm)
      (congrArg (fun v ↦ (f v).1) hyx.2.symm)

private lemma symmWalkFam_edges_perm {H : Graph α₁ β₁} {G : Graph α₂ β₂} {f : V(H) → V(G)}
    (P : ∀ (e : E(H)) (x y : V(H)), H.IsLink e.1 x.1 y.1 → G.Walk (f x).1 (f y).1)
    (e : E(H)) (x y : V(H)) (h : H.IsLink e.1 x.1 y.1) :
    (symmWalkFam P e x y h).edges =
        (P e (canonEndpoints e).1 (canonEndpoints e).2.1 (canonEndpoints e).2.2.1).edges ∨
      (symmWalkFam P e x y h).edges =
        (P e (canonEndpoints e).1 (canonEndpoints e).2.1
          (canonEndpoints e).2.2.1).edges.reverse := by
  classical
  dsimp only [symmWalkFam]
  split_ifs <;> simp

private lemma symmWalkFam_symm_of_path {H : Graph α₁ β₁} {G : Graph α₂ β₂} {f : V(H) → V(G)}
    (P : ∀ (e : E(H)) (x y : V(H)), H.IsLink e.1 x.1 y.1 → G.Walk (f x).1 (f y).1)
    (hpath : ∀ e x y h, (P e x y h).IsPath) (e : E(H)) (x y : V(H)) (h : H.IsLink e.1 x.1 y.1) :
    symmWalkFam P e y x h.symm = (symmWalkFam P e x y h).reverse := by
  classical
  dsimp only [symmWalkFam]
  split_ifs with hyx hxy hxy
  · have hloop : (f (canonEndpoints e).1).1 = (f (canonEndpoints e).2.1).1 :=
      congrArg (fun v ↦ (f v).1) (hxy.1.symm.trans hyx.2)
    have hnil : ((P e (canonEndpoints e).1 (canonEndpoints e).2.1
        (canonEndpoints e).2.2.1).copy rfl hloop.symm).IsPath := by
      rw [Walk.isPath_copy]; exact hpath _ _ _ _
    have hedges : (P e (canonEndpoints e).1 (canonEndpoints e).2.1
        (canonEndpoints e).2.2.1).edges = [] := by
      have h0 := congrArg Walk.edges (Walk.isPath_iff_nil.mp hnil).eq_nil; simpa using h0
    exact Walk.ext_edges (by simp [hedges])
  · simp [Walk.reverse_copy]
  · simp
  · rcases h.eq_and_eq_or_eq_and_eq (canonEndpoints e).2.2.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    exacts [(hxy ⟨Subtype.ext hx, Subtype.ext hy⟩).elim,
      (hyx ⟨Subtype.ext hy, Subtype.ext hx⟩).elim]

/-- Constructor for `Graph.IsImmersion` from an unsymmetrized trail family on a loopless pattern
multigraph. -/
theorem IsImmersion.of_unsymmetrized {H : Graph α₁ β₁} {G : Graph α₂ β₂} [H.Loopless]
    {f : V(H) → V(G)} (hf : Function.Injective f)
    (P : ∀ (e : E(H)) (x y : V(H)), H.IsLink e.1 x.1 y.1 → G.Walk (f x).1 (f y).1)
    (htrail : ∀ e x y h, (P e x y h).IsTrail)
    (hdisj : ∀ (e₁ e₂ : E(H)), e₁ ≠ e₂ → ∀ x₁ y₁ x₂ y₂ h₁ h₂,
      List.Disjoint (P e₁ x₁ y₁ h₁).edges (P e₂ x₂ y₂ h₂).edges) :
    IsImmersion H G f := by
  classical
  refine ⟨hf, symmWalkFam P, fun e x y h ↦ ?_, fun e x y h ↦ ?_,
    fun e₁ e₂ hne x₁ y₁ x₂ y₂ h₁ h₂ a ha₁ ha₂ ↦ ?_⟩
  · dsimp only [symmWalkFam]
    split_ifs with h1 h2 h2
    · exact (ne_of_canonEndpoints e (h2.1.symm.trans h1.2)).elim
    · simp
    · simp
    · rcases h.eq_and_eq_or_eq_and_eq (canonEndpoints e).2.2.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      exacts [(h2 ⟨Subtype.ext hx, Subtype.ext hy⟩).elim,
        (h1 ⟨Subtype.ext hy, Subtype.ext hx⟩).elim]
  · rw [Walk.isTrail_def]
    rcases symmWalkFam_edges_perm P e x y h with hp | hp
    · rw [hp]; exact (Walk.isTrail_def _).mp (htrail _ _ _ _)
    · rw [hp, List.nodup_reverse]; exact (Walk.isTrail_def _).mp (htrail _ _ _ _)
  · rcases symmWalkFam_edges_perm P e₁ x₁ y₁ h₁ with hp₁ | hp₁ <;>
      rcases symmWalkFam_edges_perm P e₂ x₂ y₂ h₂ with hp₂ | hp₂
    · exact hdisj e₁ e₂ hne _ _ _ _ _ _ (hp₁ ▸ ha₁) (hp₂ ▸ ha₂)
    · rw [hp₂, List.mem_reverse] at ha₂; exact hdisj e₁ e₂ hne _ _ _ _ _ _ (hp₁ ▸ ha₁) ha₂
    · rw [hp₁, List.mem_reverse] at ha₁; exact hdisj e₁ e₂ hne _ _ _ _ _ _ ha₁ (hp₂ ▸ ha₂)
    · rw [hp₁, List.mem_reverse] at ha₁; rw [hp₂, List.mem_reverse] at ha₂
      exact hdisj e₁ e₂ hne _ _ _ _ _ _ ha₁ ha₂

/-- Any pairwise edge-disjoint symmetrized family of simple paths yields a multigraph immersion. -/
theorem IsImmersion.of_isPath {H : Graph α₁ β₁} {G : Graph α₂ β₂} {f : V(H) → V(G)}
    (hf : Function.Injective f)
    (P : ∀ (e : E(H)) (x y : V(H)), H.IsLink e.1 x.1 y.1 → G.Walk (f x).1 (f y).1)
    (hsymm : ∀ e x y h, P e y x h.symm = (P e x y h).reverse)
    (hpath : ∀ e x y h, (P e x y h).IsPath)
    (hdisj : ∀ (e₁ e₂ : E(H)), e₁ ≠ e₂ → ∀ x₁ y₁ x₂ y₂ h₁ h₂,
      List.Disjoint (P e₁ x₁ y₁ h₁).edges (P e₂ x₂ y₂ h₂).edges) :
    IsImmersion H G f :=
  ⟨hf, P, hsymm, fun e x y h ↦ (hpath e x y h).isTrail, hdisj⟩

/-- Trail-based and simple-path-based multigraph immersions coincide. -/
theorem isImmersion_iff_exists_isPath (H : Graph α₁ β₁) (G : Graph α₂ β₂) (f : V(H) → V(G)) :
    IsImmersion H G f ↔ Function.Injective f ∧
      ∃ P : ∀ (e : E(H)) (x y : V(H)), H.IsLink e.1 x.1 y.1 → G.Walk (f x).1 (f y).1,
        (∀ e x y h, P e y x h.symm = (P e x y h).reverse) ∧
        (∀ e x y h, (P e x y h).IsPath) ∧
        ∀ (e₁ e₂ : E(H)), e₁ ≠ e₂ → ∀ x₁ y₁ x₂ y₂ h₁ h₂,
          List.Disjoint (P e₁ x₁ y₁ h₁).edges (P e₂ x₂ y₂ h₂).edges := by
  classical
  refine ⟨fun ⟨hf, P, _, _, hdisj⟩ ↦ ?_,
    fun ⟨hf, P, hsymm, hpath, hdisj⟩ ↦ IsImmersion.of_isPath hf P hsymm hpath hdisj⟩
  let Q : ∀ (e : E(H)) (x y : V(H)), H.IsLink e.1 x.1 y.1 → G.Walk (f x).1 (f y).1 :=
    fun e x y h ↦ (P e x y h).bypass
  refine ⟨hf, symmWalkFam Q,
    symmWalkFam_symm_of_path Q (fun e x y h ↦ (P e x y h).bypass_isPath), ?_, ?_⟩
  · intro e x y h; dsimp only [symmWalkFam]; split_ifs
    · rw [Walk.isPath_copy]; exact (P _ _ _ _).bypass_isPath
    · rw [Walk.isPath_copy, Walk.isPath_reverse]; exact (P _ _ _ _).bypass_isPath
  · intro e₁ e₂ hne x₁ y₁ x₂ y₂ h₁ h₂ a ha₁ ha₂
    let c₁ := canonEndpoints e₁; let c₂ := canonEndpoints e₂
    have ha₁' : a ∈ (Q e₁ c₁.1 c₁.2.1 c₁.2.2.1).edges := by
      rcases symmWalkFam_edges_perm Q e₁ x₁ y₁ h₁ with hp₁ | hp₁
      · exact hp₁ ▸ ha₁
      · rw [hp₁, List.mem_reverse] at ha₁; exact ha₁
    have ha₂' : a ∈ (Q e₂ c₂.1 c₂.2.1 c₂.2.2.1).edges := by
      rcases symmWalkFam_edges_perm Q e₂ x₂ y₂ h₂ with hp₂ | hp₂
      · exact hp₂ ▸ ha₂
      · rw [hp₂, List.mem_reverse] at ha₂; exact ha₂
    exact hdisj e₁ e₂ hne _ _ _ _ _ _
      ((P e₁ c₁.1 c₁.2.1 c₁.2.2.1).edges_bypass_subset_edges ha₁')
      ((P e₂ c₂.1 c₂.2.1 c₂.2.2.1).edges_bypass_subset_edges ha₂')

/-- Existential simple-path characterization of `Graph.HasImmersion`. -/
theorem hasImmersion_iff_exists_isPath (G : Graph α₂ β₂) (H : Graph α₁ β₁) :
    G.HasImmersion H ↔ ∃ f : V(H) → V(G), Function.Injective f ∧
      ∃ P : ∀ (e : E(H)) (x y : V(H)), H.IsLink e.1 x.1 y.1 → G.Walk (f x).1 (f y).1,
        (∀ e x y h, P e y x h.symm = (P e x y h).reverse) ∧ (∀ e x y h, (P e x y h).IsPath) ∧
        ∀ (e₁ e₂ : E(H)), e₁ ≠ e₂ → ∀ x₁ y₁ x₂ y₂ h₁ h₂,
          List.Disjoint (P e₁ x₁ y₁ h₁).edges (P e₂ x₂ y₂ h₂).edges := by
  simp only [hasImmersion_iff, isImmersion_iff_exists_isPath]

@[simp] theorem hasImmersion_noEdge_iff (G : Graph α₂ β₂) (S : Set α₁) :
    G.HasImmersion (Graph.noEdge S β₁) ↔ Nonempty (S ↪ V(G)) :=
  ⟨fun ⟨f, hf, _⟩ ↦ ⟨⟨f, hf⟩⟩, fun ⟨emb⟩ ↦ ⟨emb, emb.injective,
    fun e ↦ (Set.notMem_empty e.1 e.2).elim, fun e ↦ (Set.notMem_empty e.1 e.2).elim,
    fun e ↦ (Set.notMem_empty e.1 e.2).elim, fun e₁ ↦ (Set.notMem_empty e₁.1 e₁.2).elim⟩⟩

@[simp] theorem hasImmersion_bot (G : Graph α₂ β₂) : G.HasImmersion (⊥ : Graph α₁ β₁) := by
  rw [← noEdge_empty, hasImmersion_noEdge_iff]
  exact ⟨⟨fun x ↦ (Set.notMem_empty x.1 x.2).elim, fun x ↦ (Set.notMem_empty x.1 x.2).elim⟩⟩

end ImmersionDefs

/-! ### Section 3: Preorder, Subgraph Containment, Isomorphisms, Edge Lifting, and Simple Graphs -/

section PreorderAndLifting

variable {α β α₁ β₁ α₂ β₂ α₃ β₃ : Type*}

theorem IsImmersion.refl (G : Graph α β) : IsImmersion G G id := by
  refine ⟨Function.injective_id, fun _ _ _ h ↦ h.toWalk, fun _ _ _ h ↦ h.reverse_toWalk.symm,
    fun _ _ _ _ ↦ by simp [Walk.isTrail_def], fun e₁ e₂ hne _ _ _ _ _ _ a ha₁ ha₂ ↦ ?_⟩
  simp only [IsLink.edges_toWalk, List.mem_singleton] at ha₁ ha₂
  exact hne (Subtype.ext (ha₁.symm.trans ha₂))

@[refl]
theorem HasImmersion.refl (G : Graph α β) : G.HasImmersion G := ⟨id, IsImmersion.refl G⟩

private def expandWalk {K : Graph α₂ β₂} {G : Graph α₃ β₃} {g : V(K) → V(G)}
    (Q : ∀ (e : E(K)) (x y : V(K)), K.IsLink e.1 x.1 y.1 → G.Walk (g x).1 (g y).1) :
    ∀ {x y : α₂}, K.Walk x y → (_hx : x ∈ V(K)) → (_hy : y ∈ V(K)) →
      G.Walk (g ⟨x, _hx⟩).1 (g ⟨y, _hy⟩).1
  | _, _, .nil, _, _ => .nil
  | _, _, .cons e h p, _, hz =>
    (Q ⟨e, h.edge_mem⟩ ⟨_, h.left_mem⟩ ⟨_, h.right_mem⟩ h).append
      (expandWalk Q p h.right_mem hz)

private lemma expandWalk_append {K : Graph α₂ β₂} {G : Graph α₃ β₃} {g : V(K) → V(G)}
    (Q : ∀ (e : E(K)) (x y : V(K)), K.IsLink e.1 x.1 y.1 → G.Walk (g x).1 (g y).1)
    {x y z : α₂} (p : K.Walk x y) : ∀ (q : K.Walk y z) (hx : x ∈ V(K)) (hy : y ∈ V(K))
    (hz : z ∈ V(K)),
      expandWalk Q (p.append q) hx hz = (expandWalk Q p hx hy).append (expandWalk Q q hy hz) := by
  induction p with
  | nil => intro _ _ _ _; simp [expandWalk]
  | cons e h p ih =>
    intro q hx hy hz; simp only [Walk.cons_append, expandWalk]
    rw [ih q h.right_mem hy hz, Walk.append_assoc]

private lemma expandWalk_reverse {K : Graph α₂ β₂} {G : Graph α₃ β₃} {g : V(K) → V(G)}
    {Q : ∀ (e : E(K)) (x y : V(K)), K.IsLink e.1 x.1 y.1 → G.Walk (g x).1 (g y).1}
    (hQ_symm : ∀ e x y h, Q e y x h.symm = (Q e x y h).reverse)
    {x y : α₂} (p : K.Walk x y) : ∀ (hx : x ∈ V(K)) (hy : y ∈ V(K)),
      expandWalk Q p.reverse hy hx = (expandWalk Q p hx hy).reverse := by
  induction p with
  | nil => intro _ _; simp [expandWalk]
  | cons e h p ih =>
    intro hx hy
    rw [Walk.reverse_cons, expandWalk_append Q p.reverse h.symm.toWalk hy h.right_mem hx,
      ih h.right_mem hy, expandWalk, IsLink.toWalk_eq_cons]
    simp only [expandWalk, Walk.append_nil, hQ_symm ⟨e, h.edge_mem⟩ ⟨_, h.left_mem⟩
      ⟨_, h.right_mem⟩ h, Walk.reverse_append]

private lemma mem_edges_expandWalk_imp {K : Graph α₂ β₂} {G : Graph α₃ β₃} {g : V(K) → V(G)}
    {Q : ∀ (e : E(K)) (x y : V(K)), K.IsLink e.1 x.1 y.1 → G.Walk (g x).1 (g y).1}
    {x y : α₂} {p : K.Walk x y} {d : β₃} :
    ∀ {hx : x ∈ V(K)} {hy : y ∈ V(K)}, d ∈ (expandWalk Q p hx hy).edges →
      ∃ (e : E(K)) (a b : V(K)) (h : K.IsLink e.1 a.1 b.1),
        e.1 ∈ p.edges ∧ d ∈ (Q e a b h).edges := by
  induction p with
  | nil => intro _ _ hd; simp [expandWalk] at hd
  | cons e h p ih =>
    intro _ _ hd; simp only [expandWalk, Walk.edges_append, List.mem_append] at hd
    rcases hd with hd₁ | hd₂
    · exact ⟨⟨e, h.edge_mem⟩, ⟨_, h.left_mem⟩, ⟨_, h.right_mem⟩, h, by simp, hd₁⟩
    · obtain ⟨e', a, b, h', he', hd'⟩ := ih hd₂
      exact ⟨e', a, b, h', by simp [he'], hd'⟩

private lemma isTrail_expandWalk {K : Graph α₂ β₂} {G : Graph α₃ β₃} {g : V(K) → V(G)}
    {Q : ∀ (e : E(K)) (x y : V(K)), K.IsLink e.1 x.1 y.1 → G.Walk (g x).1 (g y).1}
    (hQ_trail : ∀ e x y h, (Q e x y h).IsTrail)
    (hQ_disj : ∀ (e₁ e₂ : E(K)), e₁ ≠ e₂ →
      ∀ x₁ y₁ x₂ y₂ h₁ h₂, List.Disjoint (Q e₁ x₁ y₁ h₁).edges (Q e₂ x₂ y₂ h₂).edges)
    {x y : α₂} (p : K.Walk x y) :
    p.IsTrail → ∀ (hx : x ∈ V(K)) (hy : y ∈ V(K)), (expandWalk Q p hx hy).IsTrail := by
  induction p with
  | nil => intro _ _ _; simp [expandWalk]
  | cons e h p ih =>
    intro hp hx hy
    rw [Walk.isTrail_cons] at hp
    rw [expandWalk, Walk.isTrail_def, Walk.edges_append, List.nodup_append]
    refine ⟨(Walk.isTrail_def _).mp (hQ_trail _ _ _ _),
      (Walk.isTrail_def _).mp (ih hp.1 h.right_mem hy), ?_⟩
    intro d hd₁ b hb hdb
    subst hdb
    obtain ⟨e', a, b', h', he', hd'⟩ := mem_edges_expandWalk_imp hb
    have hne : (⟨e, h.edge_mem⟩ : E(K)) ≠ e' := fun heq ↦ by
      rw [Subtype.ext_iff] at heq; dsimp at heq; subst heq; exact hp.2 he'
    exact hQ_disj _ _ hne _ _ _ _ _ _ hd₁ hd'

/-- Composition (transitivity) of `Graph.IsImmersion`. -/
theorem IsImmersion.trans {H : Graph α₁ β₁} {K : Graph α₂ β₂} {G : Graph α₃ β₃}
    {f : V(H) → V(K)} {g : V(K) → V(G)}
    (hf : IsImmersion H K f) (hg : IsImmersion K G g) : IsImmersion H G (g ∘ f) := by
  rcases hf with ⟨hf_inj, P, hP_symm, hP_trail, hP_disj⟩
  rcases hg with ⟨hg_inj, Q, hQ_symm, hQ_trail, hQ_disj⟩
  refine ⟨hg_inj.comp hf_inj, fun e x y h ↦ expandWalk Q (P e x y h) (f x).2 (f y).2, ?_, ?_, ?_⟩
  · intro e x y h; dsimp only; rw [hP_symm e x y h]
    exact expandWalk_reverse hQ_symm (P e x y h) (f x).2 (f y).2
  · intro e x y h
    exact isTrail_expandWalk hQ_trail hQ_disj (P e x y h) (hP_trail e x y h) (f x).2 (f y).2
  · intro e₁ e₂ hne x₁ y₁ x₂ y₂ h₁ h₂ d hd₁ hd₂
    obtain ⟨a₁, u₁, v₁, ha₁, hea₁, hda₁⟩ := mem_edges_expandWalk_imp hd₁
    obtain ⟨a₂, u₂, v₂, ha₂, hea₂, hda₂⟩ := mem_edges_expandWalk_imp hd₂
    have ha_ne : a₁ ≠ a₂ := fun heq ↦ by
      rw [Subtype.ext_iff] at heq; exact hP_disj e₁ e₂ hne _ _ _ _ _ _ hea₁ (heq ▸ hea₂)
    exact hQ_disj a₁ a₂ ha_ne _ _ _ _ _ _ hda₁ hda₂

theorem HasImmersion.trans {H : Graph α₁ β₁} {K : Graph α₂ β₂} {G : Graph α₃ β₃}
    (hGK : G.HasImmersion K) (hKH : K.HasImmersion H) : G.HasImmersion H :=
  let ⟨g, hg⟩ := hGK; let ⟨f, hf⟩ := hKH; ⟨g ∘ f, hf.trans hg⟩

theorem IsImmersion.mono {H : Graph α₁ β₁} {G G₁ : Graph α₂ β₂} {f : V(H) → V(G)}
    (hle : G ≤ G₁) (hf : IsImmersion H G f) :
    IsImmersion H G₁ (fun x ↦ ⟨(f x).1, hle.vertexSet_mono (f x).2⟩) := by
  rcases hf with ⟨hf_inj, P, hP_symm, hP_trail, hP_disj⟩
  refine ⟨fun x y hxy ↦ hf_inj (Subtype.ext (Subtype.mk.inj hxy)),
    fun e x y h ↦ (P e x y h).mapLe hle, fun e x y h ↦ ?_, fun e x y h ↦ ?_,
    fun e₁ e₂ hne x₁ y₁ x₂ y₂ h₁ h₂ a ha₁ ha₂ ↦ ?_⟩
  · dsimp only; rw [hP_symm e x y h, Walk.reverse_mapLe]
  · exact (Walk.isTrail_mapLe hle _).mpr (hP_trail e x y h)
  · simp only [Walk.edges_mapLe_eq_edges] at ha₁ ha₂
    exact hP_disj e₁ e₂ hne _ _ _ _ _ _ ha₁ ha₂

theorem HasImmersion.of_le {G₁ G₂ : Graph α β} (hle : G₁ ≤ G₂) : G₂.HasImmersion G₁ :=
  ⟨fun x ↦ ⟨x.1, hle.vertexSet_mono x.2⟩, (IsImmersion.refl G₁).mono hle⟩

theorem HasImmersion.mono {H : Graph α₁ β₁} {G G₁ : Graph α₂ β₂}
    (hle : G ≤ G₁) (h : G.HasImmersion H) : G₁.HasImmersion H := (HasImmersion.of_le hle).trans h

theorem HasImmersion.mono_left {H₀ H : Graph α₁ β₁} {G : Graph α₂ β₂}
    (hle : H₀ ≤ H) (h : G.HasImmersion H) : G.HasImmersion H₀ := h.trans (HasImmersion.of_le hle)

theorem Hom.isImmersion {H : Graph α₁ β₁} {G : Graph α₂ β₂} (φ : H.Hom G)
    (hV : Function.Injective φ.vertexFun) (hE : Function.Injective φ.edgeFun) :
    IsImmersion H G φ.vertexFun := by
  refine ⟨hV, fun _ _ _ h ↦ (φ.map_isLink_coe h).toWalk,
    fun _ _ _ h ↦ (φ.map_isLink_coe h).reverse_toWalk.symm,
    fun _ _ _ _ ↦ by simp [Walk.isTrail_def], fun e₁ e₂ hne _ _ _ _ _ _ a ha₁ ha₂ ↦ ?_⟩
  simp only [IsLink.edges_toWalk, List.mem_singleton] at ha₁ ha₂
  exact hne (hE (Subtype.ext (ha₁.symm.trans ha₂)))

theorem Hom.hasImmersion {H : Graph α₁ β₁} {G : Graph α₂ β₂} (φ : H.Hom G)
    (hV : Function.Injective φ.vertexFun) (hE : Function.Injective φ.edgeFun) :
    G.HasImmersion H := ⟨φ.vertexFun, φ.isImmersion hV hE⟩

theorem Iso.isImmersion {H : Graph α₁ β₁} {G : Graph α₂ β₂} (Φ : H.Iso G) :
    IsImmersion H G Φ.vertexEquiv := by
  refine ⟨Φ.vertexEquiv.injective, fun _ _ _ h ↦ (Φ.map_isLink h).toWalk,
    fun _ _ _ h ↦ (Φ.map_isLink h).reverse_toWalk.symm,
    fun _ _ _ _ ↦ by simp [Walk.isTrail_def], fun e₁ e₂ hne _ _ _ _ _ _ a ha₁ ha₂ ↦ ?_⟩
  simp only [IsLink.edges_toWalk, List.mem_singleton] at ha₁ ha₂
  exact hne (Φ.edgeEquiv.injective (Subtype.ext (ha₁.symm.trans ha₂)))

theorem Iso.hasImmersion {H : Graph α₁ β₁} {G : Graph α₂ β₂} (Φ : H.Iso G) : G.HasImmersion H :=
  ⟨Φ.vertexEquiv, Φ.isImmersion⟩

theorem Iso.hasImmersion_congr_right {H : Graph α₁ β₁} {G₁ : Graph α₂ β₂} {G₂ : Graph α₃ β₃}
    (Φ : G₁.Iso G₂) : G₁.HasImmersion H ↔ G₂.HasImmersion H :=
  ⟨fun h ↦ Φ.hasImmersion.trans h, fun h ↦ Φ.symm.hasImmersion.trans h⟩

theorem Iso.hasImmersion_congr_left {H₁ : Graph α₁ β₁} {H₂ : Graph α₂ β₂} {G : Graph α₃ β₃}
    (Φ : H₁.Iso H₂) : G.HasImmersion H₁ ↔ G.HasImmersion H₂ :=
  ⟨fun h ↦ h.trans Φ.symm.hasImmersion, fun h ↦ h.trans Φ.hasImmersion⟩

/-- Single edge-lifting (splitting off) on `G`: removes `e₂` and redirects `e₁` (formerly linking
`{x, y}`, with `e₂` linking `{y, z}`) to link `{x, z}`. -/
def liftEdges (G : Graph α β) (e₁ e₂ : β) (x y z : α) (hne : e₁ ≠ e₂)
    (h₁ : G.IsLink e₁ x y) (h₂ : G.IsLink e₂ y z) : Graph α β where
  vertexSet := V(G)
  edgeSet := E(G) \ {e₂}
  IsLink e a b :=
    (e = e₁ ∧ ((a = x ∧ b = z) ∨ (a = z ∧ b = x))) ∨ (e ≠ e₁ ∧ e ≠ e₂ ∧ G.IsLink e a b)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h1, h2, hlink⟩
    exacts [Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
      Or.inr ⟨h1, h2, hlink.symm⟩]⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ ha hb := by
    rcases ha with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h1a, _, ha'⟩ <;>
      rcases hb with ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h1b, _, hb'⟩
    exacts [Or.inl rfl, Or.inr rfl, (h1b rfl).elim, Or.inr rfl, Or.inl rfl, (h1b rfl).elim,
      (h1a he).elim, (h1a he).elim, ha'.left_eq_or_eq hb']
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun he ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
    · by_cases he1 : e = e₁
      · exact ⟨x, z, Or.inl ⟨he1, Or.inl ⟨rfl, rfl⟩⟩⟩
      · obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he.1
        exact ⟨a, b, Or.inr ⟨he1, he.2, hab⟩⟩
    · rcases hab with ⟨rfl, _⟩ | ⟨_, he2, hab⟩
      exacts [⟨h₁.edge_mem, hne⟩, ⟨hab.edge_mem, he2⟩]
  left_mem_of_isLink _ _ _ h := by
    rcases h with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, hlink⟩
    exacts [h₁.left_mem, h₂.right_mem, hlink.left_mem]

@[simp, grind =] theorem vertexSet_liftEdges (G : Graph α β) (e₁ e₂ : β) (x y z : α) (hne : e₁ ≠ e₂)
    (h₁ : G.IsLink e₁ x y) (h₂ : G.IsLink e₂ y z) :
    V(G.liftEdges e₁ e₂ x y z hne h₁ h₂) = V(G) := rfl

@[simp, grind =] theorem edgeSet_liftEdges (G : Graph α β) (e₁ e₂ : β) (x y z : α) (hne : e₁ ≠ e₂)
    (h₁ : G.IsLink e₁ x y) (h₂ : G.IsLink e₂ y z) :
    E(G.liftEdges e₁ e₂ x y z hne h₁ h₂) = E(G) \ {e₂} := rfl

@[simp, grind =] theorem isLink_liftEdges (G : Graph α β) (e₁ e₂ : β) (x y z : α) (hne : e₁ ≠ e₂)
    (h₁ : G.IsLink e₁ x y) (h₂ : G.IsLink e₂ y z) (e : β) (a b : α) :
    (G.liftEdges e₁ e₂ x y z hne h₁ h₂).IsLink e a b ↔
      (e = e₁ ∧ ((a = x ∧ b = z) ∨ (a = z ∧ b = x))) ∨ (e ≠ e₁ ∧ e ≠ e₂ ∧ G.IsLink e a b) :=
  Iff.rfl

theorem loopless_liftEdges {G : Graph α β} [G.Loopless] {e₁ e₂ : β} {x y z : α} (hne : e₁ ≠ e₂)
    (h₁ : G.IsLink e₁ x y) (h₂ : G.IsLink e₂ y z) (hxz : x ≠ z) :
    (G.liftEdges e₁ e₂ x y z hne h₁ h₂).Loopless := ⟨fun e a hloop ↦ by
  rw [IsLoopAt, isLink_liftEdges] at hloop
  rcases hloop with ⟨_, ⟨rfl, hax⟩ | ⟨rfl, hax⟩⟩ | ⟨_, _, hG⟩
  exacts [hxz hax, hxz hax.symm, G.not_isLoopAt e a hG]⟩

/-- A multigraph `G` contains an immersion of `G.liftEdges e₁ e₂ x y z hne h₁ h₂` when `x ≠ z`. -/
theorem hasImmersion_liftEdges (G : Graph α β) {e₁ e₂ : β} {x y z : α} (hne : e₁ ≠ e₂)
    (h₁ : G.IsLink e₁ x y) (h₂ : G.IsLink e₂ y z) (hxz : x ≠ z) :
    G.HasImmersion (G.liftEdges e₁ e₂ x y z hne h₁ h₂) := by
  classical
  let G' := G.liftEdges e₁ e₂ x y z hne h₁ h₂; let p₁ : G.Walk x z := .cons e₁ h₁ (.cons e₂ h₂ .nil)
  let P : ∀ (e : E(G')) (a b : V(G')), G'.IsLink e.1 a.1 b.1 → G.Walk a.1 b.1 := fun e a b h ↦
    if he : e.1 = e₁ then
      if hab : a.1 = x ∧ b.1 = z then p₁.copy hab.1.symm hab.2.symm
      else
        have hba : a.1 = z ∧ b.1 = x := by
          rcases (isLink_liftEdges G e₁ e₂ x y z hne h₁ h₂ e.1 a.1 b.1).mp h with ⟨_, hp⟩ | ⟨hn, _⟩
          exacts [hp.resolve_left hab, (hn he).elim]
        p₁.reverse.copy hba.1.symm hba.2.symm
    else (by rcases (isLink_liftEdges G e₁ e₂ x y z hne h₁ h₂ e.1 a.1 b.1).mp h with
        ⟨he1, _⟩ | ⟨_, _, hG⟩; exacts [(he he1).elim, hG] : G.IsLink e.1 a.1 b.1).toWalk
  refine ⟨fun v ↦ ⟨v.1, v.2⟩, Function.injective_id, P, fun e a b h ↦ ?_,
    fun e a b h ↦ ?_, fun ea eb hne_ab xa ya xb yb ha hb ↦ ?_⟩
  · dsimp only [P]; split_ifs with he hba hab hab
    · exact (hxz (hba.1.symm.trans hab.2)).elim
    · simp [Walk.reverse_copy]
    · simp [Walk.reverse_copy]
    · rcases (isLink_liftEdges G e₁ e₂ x y z hne h₁ h₂ e.1 a.1 b.1).mp h with
        ⟨_, ⟨hax, hbz⟩ | ⟨haz, hbx⟩⟩ | ⟨hn, _⟩
      exacts [(hab ⟨hax, hbz⟩).elim, (hba ⟨hbx, haz⟩).elim, (hn he).elim]
    · exact (IsLink.reverse_toWalk _).symm
  · dsimp only [P]; split_ifs
    · rw [Walk.isTrail_copy, Walk.isTrail_def]; simp [p₁, hne]
    · rw [Walk.isTrail_copy, Walk.isTrail_reverse, Walk.isTrail_def]; simp [p₁, hne]
    · simp [Walk.isTrail_def]
  · intro d hda hdb
    have hedges : ∀ (e : E(G')) (a b : V(G')) (h : G'.IsLink e.1 a.1 b.1) (c : β),
        c ∈ (P e a b h).edges → (e.1 = e₁ ∧ (c = e₁ ∨ c = e₂)) ∨ (e.1 ≠ e₁ ∧ c = e.1) := by
      intro e a b h c hc; dsimp only [P] at hc; split_ifs at hc with he
      · exact .inl ⟨he, by simpa [Walk.edges_copy, p₁] using hc⟩
      · exact .inl ⟨he, by
          rcases (by simpa [Walk.edges_copy, p₁] using hc : c = e₂ ∨ c = e₁) with rfl | rfl
          exacts [.inr rfl, .inl rfl]⟩
      · exact .inr ⟨he, by simpa [IsLink.edges_toWalk] using hc⟩
    rcases hedges ea xa ya ha d hda with ⟨hea1, hda'⟩ | ⟨hea1, hda_eq⟩ <;>
      rcases hedges eb xb yb hb d hdb with ⟨heb1, hdb'⟩ | ⟨heb1, hdb_eq⟩
    · exact hne_ab (Subtype.ext (hea1.trans heb1.symm))
    · rcases hda' with rfl | rfl <;> first | exact heb1 hdb_eq.symm | exact eb.2.2 hdb_eq.symm
    · rcases hdb' with rfl | rfl <;> first | exact hea1 hda_eq.symm | exact ea.2.2 hda_eq.symm
    · exact hne_ab (Subtype.ext (hda_eq.symm.trans hdb_eq))

theorem ncard_edgeSet_liftEdges_add_one {G : Graph α β} [Finite E(G)] {e₁ e₂ : β} {x y z : α}
    (hne : e₁ ≠ e₂) (h₁ : G.IsLink e₁ x y) (h₂ : G.IsLink e₂ y z) :
    E(G.liftEdges e₁ e₂ x y z hne h₁ h₂).ncard + 1 = E(G).ncard := by
  rw [edgeSet_liftEdges, ← Set.ncard_sdiff_singleton_add_one h₂.edge_mem (Set.toFinite E(G))]

theorem incidenceCount_liftEdges_mid {G : Graph α β} [G.Loopless] [Finite E(G)] {e₁ e₂ : β}
    {x y z : α} (hne : e₁ ≠ e₂) (h₁ : G.IsLink e₁ x y) (h₂ : G.IsLink e₂ y z) :
    (G.liftEdges e₁ e₂ x y z hne h₁ h₂).incidenceCount y + 2 = G.incidenceCount y := by
  have hset : (G.liftEdges e₁ e₂ x y z hne h₁ h₂).incidenceSet y = G.incidenceSet y \ {e₁, e₂} := by
    ext e; simp only [mem_incidenceSet, Inc, isLink_liftEdges, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨b, ⟨_, ⟨hyx, _⟩ | ⟨hyz, _⟩⟩ | ⟨he1, he2, hG⟩⟩
      exacts [(h₁.ne hyx.symm).elim, (h₂.ne hyz).elim, ⟨⟨b, hG⟩, he1, he2⟩]
    · rintro ⟨⟨b, hG⟩, he1, he2⟩; exact ⟨b, Or.inr ⟨he1, he2, hG⟩⟩
  have hsub : {e₁, e₂} ⊆ G.incidenceSet y := fun e he ↦ by
    rcases he with rfl | rfl; exacts [h₁.inc_right, h₂.inc_left]
  rw [incidenceCount_def, incidenceCount_def, hset]
  have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub (G.finite_incidenceSet y)
  rwa [Set.ncard_pair hne] at hadd

theorem incidenceCount_liftEdges_left {G : Graph α β} [G.Loopless] {e₁ e₂ : β} {x y z : α}
    (hne : e₁ ≠ e₂) (h₁ : G.IsLink e₁ x y) (h₂ : G.IsLink e₂ y z) (hxz : x ≠ z) :
    (G.liftEdges e₁ e₂ x y z hne h₁ h₂).incidenceCount x = G.incidenceCount x := by
  have hset : (G.liftEdges e₁ e₂ x y z hne h₁ h₂).incidenceSet x = G.incidenceSet x := by
    ext e; rw [mem_incidenceSet, mem_incidenceSet, Inc, Inc]; simp only [isLink_liftEdges]
    constructor
    · rintro ⟨b, ⟨rfl, _⟩ | ⟨_, _, hG⟩⟩
      exacts [h₁.inc_left, ⟨b, hG⟩]
    · rintro ⟨b, hG⟩; by_cases he1 : e = e₁
      · exact ⟨z, Or.inl ⟨he1, Or.inl ⟨trivial, rfl⟩⟩⟩
      · by_cases he2 : e = e₂
        · subst he2; rcases hG.left_eq_or_eq h₂ with rfl | rfl
          exacts [(h₁.ne rfl).elim, (hxz rfl).elim]
        · exact ⟨b, Or.inr ⟨he1, he2, hG⟩⟩
  rw [incidenceCount_def, incidenceCount_def, hset]

theorem incidenceCount_liftEdges_right {G : Graph α β} [G.Loopless] [Finite E(G)] {e₁ e₂ : β}
    {x y z : α} (hne : e₁ ≠ e₂) (h₁ : G.IsLink e₁ x y) (h₂ : G.IsLink e₂ y z) (hxz : x ≠ z) :
    (G.liftEdges e₁ e₂ x y z hne h₁ h₂).incidenceCount z = G.incidenceCount z := by
  have he1_not : e₁ ∉ G.incidenceSet z := fun ⟨b, hb⟩ ↦ by
    rcases hb.left_eq_or_eq h₁ with rfl | rfl; exacts [hxz rfl, h₂.ne rfl]
  have hset : (G.liftEdges e₁ e₂ x y z hne h₁ h₂).incidenceSet z =
      insert e₁ (G.incidenceSet z \ {e₂}) := by
    ext e; rw [mem_incidenceSet, Inc, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      mem_incidenceSet, Inc]; simp only [isLink_liftEdges]
    constructor
    · rintro ⟨b, ⟨he1, _⟩ | ⟨_, he2, hG⟩⟩
      exacts [Or.inl he1, Or.inr ⟨⟨b, hG⟩, he2⟩]
    · rintro (rfl | ⟨⟨b, hG⟩, he2⟩)
      exacts [⟨x, Or.inl ⟨rfl, Or.inr ⟨trivial, rfl⟩⟩⟩,
        ⟨b, Or.inr ⟨fun heq ↦ he1_not (heq ▸ ⟨b, hG⟩), he2, hG⟩⟩]
  have hnot : e₁ ∉ G.incidenceSet z \ {e₂} := fun h ↦ he1_not h.1
  rw [incidenceCount_def, incidenceCount_def, hset,
    Set.ncard_insert_of_notMem hnot ((G.finite_incidenceSet z).subset Set.sdiff_subset),
    Set.ncard_sdiff_singleton_add_one h₂.inc_right (G.finite_incidenceSet z)]

/-- Equivalence between multigraph immersion on `Graph.ofSimpleGraph` and
`SimpleGraph.HasImmersion`. -/
theorem hasImmersion_ofSimpleGraph_iff {W V : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (Graph.ofSimpleGraph G).HasImmersion (Graph.ofSimpleGraph H) ↔ G.HasImmersion H := by
  constructor
  · intro h; rw [hasImmersion_iff_exists_isPath] at h
    rcases h with ⟨f', hf'_inj, P', _, hP'_path, hP'_disj⟩
    refine ⟨fun w ↦ (f' ⟨w, Set.mem_univ w⟩).1, SimpleGraph.IsImmersion.of_unsymmetrized
      (fun u v huv ↦ congrArg Subtype.val (hf'_inj (Subtype.ext huv)))
      (fun u v h ↦ (P' ⟨s(u, v), H.mem_edgeSet.mpr h⟩ ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩
        ⟨rfl, H.mem_edgeSet.mpr h⟩).toSimpleGraph)
      (fun _ _ _ ↦ (Walk.isPath_toSimpleGraph_iff _).mpr (hP'_path _ _ _ _))
      (fun u₁ v₁ u₂ v₂ h₁ h₂ hne a ha₁ ha₂ ↦ ?_)⟩
    rw [Walk.edges_toSimpleGraph] at ha₁ ha₂
    exact hP'_disj _ _ (fun heq ↦ hne (congrArg Subtype.val heq)) _ _ _ _ _ _ ha₁ ha₂
  · rintro ⟨f, hf_inj, P, hP_symm, hP_path, hP_disj⟩
    have hadj : ∀ {e : E(Graph.ofSimpleGraph H)} {x y : V(Graph.ofSimpleGraph H)},
        (Graph.ofSimpleGraph H).IsLink e.1 x.1 y.1 → H.Adj x.1 y.1 :=
      fun h ↦ H.mem_edgeSet.mp (h.1 ▸ h.2)
    refine ⟨fun u ↦ ⟨f u.1, Set.mem_univ _⟩,
      fun u v huv ↦ Subtype.ext (hf_inj (congrArg Subtype.val huv)),
      fun e x y h ↦ (P (hadj h)).toGraph,
      fun e x y h ↦ by dsimp only; rw [← SimpleGraph.Walk.toGraph_reverse, ← hP_symm (hadj h)],
      fun e x y h ↦ ((SimpleGraph.Walk.isPath_toGraph_iff _).mpr (hP_path (hadj h))).isTrail,
      fun e₁ e₂ hne x₁ y₁ x₂ y₂ h₁ h₂ a ha₁ ha₂ ↦ ?_⟩
    rw [SimpleGraph.Walk.edges_toGraph] at ha₁ ha₂
    exact hP_disj (hadj h₁) (hadj h₂)
      (fun heq ↦ hne (Subtype.ext (h₁.1.trans (heq.trans h₂.1.symm)))) a ha₁ ha₂

end PreorderAndLifting

/-! ### Section 4: Size Monotonicity, Finite Antisymmetry, and `FinLooplessGraphIso` -/

section MonotonicityAndPoset

variable {α₁ β₁ α₂ β₂ : Type*}

private lemma walk_edges_nonempty_of_ne {G : Graph α₂ β₂} {u v : α₂} (p : G.Walk u v)
    (hne : u ≠ v) : p.edges ≠ [] := fun he ↦ hne (Walk.edges_eq_nil.mp he).eq

private lemma isTrail_length_one_or_two_edges {G : Graph α₂ β₂} {u v : α₂} (p : G.Walk u v)
    (htr : p.IsTrail) (hne : u ≠ v) :
    G.IsLink (p.edges.head (walk_edges_nonempty_of_ne p hne)) u v ∨
      ∃ d₂ ∈ p.edges, d₂ ≠ p.edges.head (walk_edges_nonempty_of_ne p hne) := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons d₁ hd₁ q =>
    cases q with
    | nil => exact Or.inl (by simpa [Walk.edges_cons] using hd₁)
    | cons d₂ hd₂ q₂ =>
      refine Or.inr ⟨d₂, by simp, ?_⟩
      rw [Walk.isTrail_cons] at htr
      intro heq; simp only [Walk.edges_cons, List.head_cons] at heq
      subst heq; exact htr.2 (by simp)

theorem HasImmersion.natCard_vertexSet_le {H : Graph α₁ β₁} {G : Graph α₂ β₂}
    [Finite V(G)] (h : G.HasImmersion H) : Nat.card V(H) ≤ Nat.card V(G) :=
  let ⟨f, hf⟩ := h; Nat.card_le_card_of_injective f hf.injective

/-- Injection `E(H) ↪ E(G)` induced by an immersion of a loopless multigraph `H` into `G`. -/
noncomputable def IsImmersion.edgeEmbedding {H : Graph α₁ β₁} {G : Graph α₂ β₂} [H.Loopless]
    {f : V(H) → V(G)} (hf : IsImmersion H G f) : E(H) ↪ E(G) := by
  classical
  let P := hf.2.choose; have hP_disj := hf.2.choose_spec.2.2
  have hex : ∀ e : E(H), ∃ d : E(G),
      ∃ (x y : V(H)) (h : H.IsLink e.1 x.1 y.1), d.1 ∈ (P e x y h).edges := fun e ↦ by
    obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet e.2
    have hne : (f ⟨x, hxy.left_mem⟩).1 ≠ (f ⟨y, hxy.right_mem⟩).1 := fun heq ↦
      hxy.ne (congrArg Subtype.val (hf.injective (Subtype.ext heq)))
    let p := P e ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩ hxy
    have hnn := walk_edges_nonempty_of_ne p hne
    exact ⟨⟨p.edges.head hnn, p.edges_subset_edgeSet (List.head_mem hnn)⟩,
      ⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩, hxy, List.head_mem hnn⟩
  refine ⟨fun e ↦ (hex e).choose, fun e₁ e₂ heq ↦ ?_⟩
  by_contra hne
  obtain ⟨x₁, y₁, h₁, hd₁⟩ := (hex e₁).choose_spec; obtain ⟨x₂, y₂, h₂, hd₂⟩ := (hex e₂).choose_spec
  exact hP_disj e₁ e₂ hne _ _ _ _ _ _ hd₁ ((congrArg Subtype.val heq) ▸ hd₂)

theorem HasImmersion.natCard_edgeSet_le {H : Graph α₁ β₁} {G : Graph α₂ β₂}
    [H.Loopless] [Finite E(G)] (h : G.HasImmersion H) : Nat.card E(H) ≤ Nat.card E(G) :=
  let ⟨_, hf⟩ := h; Nat.card_le_card_of_injective hf.edgeEmbedding hf.edgeEmbedding.injective

/-- Injection `H.incidenceSet u.1 ↪ G.incidenceSet (f u).1` induced by an immersion. -/
noncomputable def IsImmersion.incidenceSetEmbedding {H : Graph α₁ β₁} {G : Graph α₂ β₂}
    [H.Loopless] {f : V(H) → V(G)} (hf : IsImmersion H G f) (u : V(H)) :
    H.incidenceSet u.1 ↪ G.incidenceSet (f u).1 := by
  classical
  let P := hf.2.choose; have hP_disj := hf.2.choose_spec.2.2
  have hhead : ∀ {a b : α₂} (p : G.Walk a b), a ≠ b →
      ∃ d w, G.IsLink d a w ∧ d ∈ p.edges := fun p hne ↦ by
    cases p with | nil => exact (hne rfl).elim | cons d hd _ => exact ⟨d, _, hd, by simp⟩
  have step : ∀ e : H.incidenceSet u.1, ∃ d : G.incidenceSet (f u).1,
      ∃ (y : V(H)) (h : H.IsLink e.1 u.1 y.1), d.1 ∈ (P ⟨e.1, e.2.edge_mem⟩ u y h).edges := by
    intro e; obtain ⟨y, hy⟩ := e.2
    have hne : (f u).1 ≠ (f ⟨y, hy.right_mem⟩).1 := fun heq ↦ H.not_isLoopAt e.1 u.1 (by
      have h0 : u.1 = y := congrArg Subtype.val (hf.injective (Subtype.ext heq)); rwa [← h0] at hy)
    obtain ⟨d, _, hdw, hd_mem⟩ := hhead (P ⟨e.1, hy.edge_mem⟩ u ⟨y, hy.right_mem⟩ hy) hne
    exact ⟨⟨d, hdw.inc_left⟩, ⟨y, hy.right_mem⟩, hy, hd_mem⟩
  refine ⟨fun e ↦ (step e).choose, fun e₁ e₂ heq ↦ Subtype.ext ?_⟩
  by_contra hne
  obtain ⟨y₁, hy₁, hd₁⟩ := (step e₁).choose_spec; obtain ⟨y₂, hy₂, hd₂⟩ := (step e₂).choose_spec
  have he_ne : (⟨e₁.1, e₁.2.edge_mem⟩ : E(H)) ≠ ⟨e₂.1, e₂.2.edge_mem⟩ :=
    fun he ↦ hne (Subtype.mk.inj he)
  exact hP_disj _ _ he_ne _ _ _ _ _ _ hd₁ ((congrArg Subtype.val heq) ▸ hd₂)

theorem IsImmersion.encard_incidenceSet_le {H : Graph α₁ β₁} {G : Graph α₂ β₂}
    [H.Loopless] {f : V(H) → V(G)} (hf : IsImmersion H G f) (u : V(H)) :
    (H.incidenceSet u.1).encard ≤ (G.incidenceSet (f u).1).encard :=
  (hf.incidenceSetEmbedding u).encard_le

theorem IsImmersion.incidenceCount_le {H : Graph α₁ β₁} {G : Graph α₂ β₂}
    [H.Loopless] [Finite E(G)] {f : V(H) → V(G)} (hf : IsImmersion H G f) (u : V(H)) :
    H.incidenceCount u.1 ≤ G.incidenceCount (f u).1 := by
  rw [incidenceCount_def, incidenceCount_def]
  have hle := hf.encard_incidenceSet_le u; have hGfin := G.finite_incidenceSet (f u).1
  have hHfin : (H.incidenceSet u.1).Finite := hGfin.finite_of_encard_le hle
  rwa [← Nat.cast_le (α := ℕ∞), hHfin.cast_ncard_eq, hGfin.cast_ncard_eq]

/-- An immersion between finite loopless multigraphs of equal vertex and edge cardinalities is an
isomorphism. -/
theorem nonempty_iso_of_hasImmersion_of_natCard_eq {H : Graph α₁ β₁} {G : Graph α₂ β₂}
    [H.Loopless] [Finite V(G)] [Finite E(G)]
    (h : G.HasImmersion H) (hV : Nat.card V(H) = Nat.card V(G))
    (hE : Nat.card E(H) = Nat.card E(G)) : Nonempty (H.Iso G) := by
  classical
  obtain ⟨f, hf⟩ := h
  have hf_bij : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).mpr ⟨hf.injective, hV⟩
  let P := hf.2.choose; have hP_trail := hf.2.choose_spec.2.1; have hP_disj := hf.2.choose_spec.2.2
  have hne_f : ∀ e : E(H), (f (canonEndpoints e).1).1 ≠ (f (canonEndpoints e).2.1).1 :=
    fun e heq ↦ ne_of_canonEndpoints e (hf.injective (Subtype.ext heq))
  let headEdge : E(H) → E(G) := fun e ↦
    let c := canonEndpoints e
    let hnn := walk_edges_nonempty_of_ne (P e c.1 c.2.1 c.2.2.1) (hne_f e)
    ⟨(P e c.1 c.2.1 c.2.2.1).edges.head hnn,
      (P e c.1 c.2.1 c.2.2.1).edges_subset_edgeSet (List.head_mem hnn)⟩
  have hhead_inj : Function.Injective headEdge := fun e₁ e₂ heq ↦ by
    by_contra hne; let c₁ := canonEndpoints e₁; let c₂ := canonEndpoints e₂
    have hm₁ := List.head_mem
      (walk_edges_nonempty_of_ne (P e₁ c₁.1 c₁.2.1 c₁.2.2.1) (hne_f e₁))
    have hm₂ := List.head_mem
      (walk_edges_nonempty_of_ne (P e₂ c₂.1 c₂.2.1 c₂.2.2.1) (hne_f e₂))
    have hval : (headEdge e₁).1 = (headEdge e₂).1 := congrArg Subtype.val heq
    change (P e₁ c₁.1 c₁.2.1 c₁.2.2.1).edges.head _ = (P e₂ c₂.1 c₂.2.1 c₂.2.2.1).edges.head _
      at hval
    rw [hval] at hm₁; exact hP_disj e₁ e₂ hne _ _ _ _ _ _ hm₁ hm₂
  have hhead_bij : Function.Bijective headEdge :=
    (Nat.bijective_iff_injective_and_card headEdge).mpr ⟨hhead_inj, hE⟩
  have hlink_all : ∀ e : E(H),
      G.IsLink (headEdge e).1 (f (canonEndpoints e).1).1 (f (canonEndpoints e).2.1).1 := by
    intro e; let c := canonEndpoints e
    rcases isTrail_length_one_or_two_edges (P e c.1 c.2.1 c.2.2.1)
        (hP_trail e c.1 c.2.1 c.2.2.1) (hne_f e) with hlink | ⟨d₂, hd₂, hd₂_ne⟩
    · exact hlink
    · exfalso
      obtain ⟨e', he'⟩ := hhead_bij.2 ⟨d₂, (P e c.1 c.2.1 c.2.2.1).edges_subset_edgeSet hd₂⟩
      have hne' : e ≠ e' := by rintro rfl; exact hd₂_ne (congrArg Subtype.val he').symm
      let c' := canonEndpoints e'
      have hm2 : d₂ ∈ (P e' c'.1 c'.2.1 c'.2.2.1).edges := by
        have hhd := List.head_mem (walk_edges_nonempty_of_ne (P e' c'.1 c'.2.1 c'.2.2.1) (hne_f e'))
        have heval : (headEdge e').1 = d₂ := congrArg Subtype.val he'
        change (P e' c'.1 c'.2.1 c'.2.2.1).edges.head _ = d₂ at heval; rwa [← heval]
      exact hP_disj e e' hne' _ _ _ _ _ _ hd₂ hm2
  refine ⟨⟨Equiv.ofBijective f hf_bij, Equiv.ofBijective headEdge hhead_bij, fun e x y ↦ ?_⟩⟩
  change G.IsLink (headEdge e).1 (f x).1 (f y).1 ↔ H.IsLink e.1 x.1 y.1
  rw [(hlink_all e).isLink_iff, (canonEndpoints e).2.2.1.isLink_iff]
  simp only [Subtype.coe_inj, hf.injective.eq_iff]

/-- Finite antisymmetry for multigraph immersion. -/
theorem HasImmersion.nonempty_iso {H : Graph α₁ β₁} {G : Graph α₂ β₂}
    [H.Loopless] [G.Loopless] [Finite V(H)] [Finite V(G)] [Finite E(H)] [Finite E(G)]
    (hGH : G.HasImmersion H) (hHG : H.HasImmersion G) : Nonempty (H.Iso G) :=
  nonempty_iso_of_hasImmersion_of_natCard_eq hGH
    (le_antisymm hGH.natCard_vertexSet_le hHG.natCard_vertexSet_le)
    (le_antisymm hGH.natCard_edgeSet_le hHG.natCard_edgeSet_le)

theorem HasImmersion.natCard_add_lt_of_not_iso {H : Graph α₁ β₁} {G : Graph α₂ β₂}
    [H.Loopless] [Finite V(G)] [Finite E(G)]
    (hGH : G.HasImmersion H) (hniso : ¬ Nonempty (H.Iso G)) :
    Nat.card V(H) + Nat.card E(H) < Nat.card V(G) + Nat.card E(G) :=
  lt_of_le_of_ne (Nat.add_le_add hGH.natCard_vertexSet_le hGH.natCard_edgeSet_le) fun heq ↦
    hniso (nonempty_iso_of_hasImmersion_of_natCard_eq hGH
      (by have := hGH.natCard_vertexSet_le; have := hGH.natCard_edgeSet_le; omega)
      (by have := hGH.natCard_vertexSet_le; have := hGH.natCard_edgeSet_le; omega))

/-- Multigraph isomorphism setoid on `Graph.FinLooplessGraph`. -/
@[instance_reducible] def finLooplessGraphIsoSetoid : Setoid FinLooplessGraph where
  r G H := Nonempty (G.graph.Iso H.graph)
  iseqv := ⟨fun G ↦ ⟨Iso.refl G.graph⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

@[simp, grind =] theorem finLooplessGraphIsoSetoid_rel_iff {G H : FinLooplessGraph} :
    finLooplessGraphIsoSetoid.r G H ↔ Nonempty (G.graph.Iso H.graph) := Iff.rfl

/-- Isomorphism classes of finite loopless multigraphs. -/
def FinLooplessGraphIso : Type := Quotient finLooplessGraphIsoSetoid

/-- Canonical projection from `Graph.FinLooplessGraph` to `Graph.FinLooplessGraphIso`. -/
def FinLooplessGraphIso.mk (G : FinLooplessGraph) : FinLooplessGraphIso :=
  Quotient.mk finLooplessGraphIsoSetoid G

theorem FinLooplessGraphIso.mk_def (G : FinLooplessGraph) :
    FinLooplessGraphIso.mk G = Quotient.mk finLooplessGraphIsoSetoid G := rfl

@[simp, grind =] theorem mk_eq_mk_finLooplessGraphIso_iff {G H : FinLooplessGraph} :
    FinLooplessGraphIso.mk G = FinLooplessGraphIso.mk H ↔ Nonempty (G.graph.Iso H.graph) :=
  ⟨Quotient.exact, fun h ↦ Quotient.sound h⟩

/-- Canonical isomorphism class in `Graph.FinLooplessGraphIso` associated to a finite loopless
multigraph `G`. -/
noncomputable def toFinLooplessGraphIso {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] : FinLooplessGraphIso :=
  FinLooplessGraphIso.mk (toFinLooplessGraph G)

theorem toFinLooplessGraphIso_def {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] :
    toFinLooplessGraphIso G = FinLooplessGraphIso.mk (toFinLooplessGraph G) := rfl

theorem nonempty_iso_out_toFinLooplessGraphIso {α β : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] :
    Nonempty ((toFinLooplessGraphIso G).out.graph.Iso G) := by
  obtain ⟨e₀⟩ : Nonempty ((toFinLooplessGraphIso G).out.graph.Iso (toFinLooplessGraph G).graph) :=
    Quotient.exact (Quotient.out_eq (toFinLooplessGraphIso G))
  exact ⟨e₀.trans (isoToFinLooplessGraph G).symm⟩

@[simp, grind =] theorem toFinLooplessGraphIso_eq_iff {H : Graph α₁ β₁} {G : Graph α₂ β₂}
    [H.Loopless] [G.Loopless] [Finite V(H)] [Finite V(G)] [Finite E(H)] [Finite E(G)] :
    toFinLooplessGraphIso H = toFinLooplessGraphIso G ↔ Nonempty (H.Iso G) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ Quotient.sound ?_⟩
  · obtain ⟨eH⟩ := nonempty_iso_out_toFinLooplessGraphIso H
    obtain ⟨eG⟩ := nonempty_iso_out_toFinLooplessGraphIso G
    rw [heq] at eH; exact ⟨eH.symm.trans eG⟩
  · exact ⟨(isoToFinLooplessGraph H).symm.trans (e.trans (isoToFinLooplessGraph G))⟩

instance instPartialOrderFinLooplessGraphIso : PartialOrder FinLooplessGraphIso where
  le := Quotient.lift₂ (fun H G : FinLooplessGraph ↦ G.graph.HasImmersion H.graph)
    fun _ _ _ _ ⟨eH⟩ ⟨eG⟩ ↦
      propext (eH.hasImmersion_congr_left.trans eG.hasImmersion_congr_right)
  le_refl := Quotient.ind fun G ↦ HasImmersion.refl G.graph
  le_trans a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    exact fun hab hbc ↦ hbc.trans hab
  le_antisymm := Quotient.ind₂ fun _ _ hxy hyx ↦ Quotient.sound (hxy.nonempty_iso hyx)

@[simp, grind =] theorem mk_le_mk_finLooplessGraphIso_iff {H G : FinLooplessGraph} :
    FinLooplessGraphIso.mk H ≤ FinLooplessGraphIso.mk G ↔ G.graph.HasImmersion H.graph := Iff.rfl

theorem mk_lt_mk_finLooplessGraphIso_iff {H G : FinLooplessGraph} :
    FinLooplessGraphIso.mk H < FinLooplessGraphIso.mk G ↔
      G.graph.HasImmersion H.graph ∧ ¬ Nonempty (H.graph.Iso G.graph) := by
  rw [lt_iff_le_not_ge, mk_le_mk_finLooplessGraphIso_iff, mk_le_mk_finLooplessGraphIso_iff]
  exact and_congr_right fun hHG ↦ not_congr
    ⟨fun hGH ↦ hHG.nonempty_iso hGH, fun ⟨e⟩ ↦ e.symm.hasImmersion⟩

@[simp, grind =] theorem toFinLooplessGraphIso_le_iff {H : Graph α₁ β₁} {G : Graph α₂ β₂}
    [H.Loopless] [G.Loopless] [Finite V(H)] [Finite V(G)] [Finite E(H)] [Finite E(G)] :
    toFinLooplessGraphIso H ≤ toFinLooplessGraphIso G ↔ G.HasImmersion H :=
  (isoToFinLooplessGraph H).symm.hasImmersion_congr_left.trans
    (isoToFinLooplessGraph G).symm.hasImmersion_congr_right

instance instWellFoundedLTFinLooplessGraphIso : WellFoundedLT FinLooplessGraphIso :=
  Subrelation.wf (q := (· < ·))
    (r := InvImage (· < ·) fun c : FinLooplessGraphIso ↦ c.out.numVerts + c.out.numEdges)
    (fun {c₁ c₂} hlt ↦ by
      have h₁ : FinLooplessGraphIso.mk c₁.out = c₁ := Quotient.out_eq c₁
      have h₂ : FinLooplessGraphIso.mk c₂.out = c₂ := Quotient.out_eq c₂
      rw [← h₁, ← h₂, mk_lt_mk_finLooplessGraphIso_iff] at hlt
      have hcard := hlt.1.natCard_add_lt_of_not_iso hlt.2
      rwa [c₁.out.natCard_vertexSet, c₁.out.natCard_edgeSet,
        c₂.out.natCard_vertexSet, c₂.out.natCard_edgeSet] at hcard)
    (InvImage.wf _ wellFounded_lt)

instance instCountableFinLooplessGraphIso : Countable FinLooplessGraphIso := Quotient.countable

instance instNontrivialFinLooplessGraphIso : Nontrivial FinLooplessGraphIso := by
  let G₀ : FinLooplessGraph := FinLooplessGraph.mk 0 0 (Graph.noEdge Set.univ (Fin 0))
    rfl (by ext e; exact e.elim0) ⟨fun e ↦ e.elim0⟩
  let G₁ : FinLooplessGraph := FinLooplessGraph.mk 1 0 (Graph.noEdge Set.univ (Fin 0))
    rfl (by ext e; exact e.elim0) ⟨fun e ↦ e.elim0⟩
  refine ⟨⟨FinLooplessGraphIso.mk G₀, FinLooplessGraphIso.mk G₁, fun h ↦ ?_⟩⟩
  obtain ⟨e⟩ := mk_eq_mk_finLooplessGraphIso_iff.mp h
  have hcard := Nat.card_congr e.vertexEquiv
  rw [G₀.natCard_vertexSet, G₁.natCard_vertexSet] at hcard; exact absurd hcard (by decide)

end MonotonicityAndPoset

/-! ### Section 5: Simple-Graph Finite Skeleton Embedding -/

section SimpleGraphFinEmbedding

/-- Underlying finite multigraph of a `SimpleGraph (Fin n)`. -/
noncomputable def simpleToFinGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    Graph (Fin n) (Fin (Nat.card G.edgeSet)) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink := fun e x y ↦ ((Finite.equivFin G.edgeSet).symm e).1 = s(x, y)
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦
    (Sym2.eq_iff.mp (h₁.symm.trans h₂)).imp (fun h ↦ h.1) (fun h ↦ h.1)
  edge_mem_iff_exists_isLink := fun e ↦
    ⟨fun _ ↦ let ⟨x, y, hxy⟩ := Sym2.exists.mp ⟨((Finite.equivFin G.edgeSet).symm e).1, rfl⟩
      ⟨x, y, hxy⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

instance instLooplessSimpleToFinGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    (simpleToFinGraph G).Loopless :=
  ⟨fun e x h ↦ G.loopless.irrefl x
    (G.mem_edgeSet.mp (h ▸ ((Finite.equivFin G.edgeSet).symm e).2))⟩

/-- Canonical embedding of `G : SimpleGraph (Fin n)` into `Graph.FinLooplessGraph`. -/
noncomputable abbrev ofSimpleGraphFin {n : ℕ} (G : SimpleGraph (Fin n)) : FinLooplessGraph :=
  FinLooplessGraph.mk n (Nat.card G.edgeSet) (simpleToFinGraph G) rfl rfl
    (instLooplessSimpleToFinGraph G)

/-- Canonical isomorphism `(Graph.ofSimpleGraph G).Iso (Graph.ofSimpleGraphFin G).graph`. -/
noncomputable def isoOfSimpleGraphFin {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Graph.ofSimpleGraph G).Iso (ofSimpleGraphFin G).graph where
  vertexEquiv := (Equiv.Set.univ (Fin n)).trans (Equiv.Set.univ (Fin n)).symm
  edgeEquiv := ((Graph.ofSimpleGraphEdgeSetEquiv G).trans (Finite.equivFin G.edgeSet)).trans
    (Equiv.Set.univ _).symm
  map_isLink_iff e x y := by
    change ((Finite.equivFin G.edgeSet).symm
      ((Finite.equivFin G.edgeSet) (Graph.ofSimpleGraphEdgeSetEquiv G e))).1 = s(x.1, y.1) ↔
      e.1 = s(x.1, y.1) ∧ e.1 ∈ G.edgeSet
    rw [Equiv.symm_apply_apply, coe_ofSimpleGraphEdgeSetEquiv_apply]
    exact ⟨fun h ↦ ⟨h, by simpa only [edgeSet_ofSimpleGraph] using e.2⟩, fun h ↦ h.1⟩

/-- Immersion on `Graph.ofSimpleGraphFin` coincides with `SimpleGraph.HasImmersion`. -/
theorem hasImmersion_ofSimpleGraphFin_iff {m n : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    (ofSimpleGraphFin G).graph.HasImmersion (ofSimpleGraphFin H).graph ↔ G.HasImmersion H :=
  ((isoOfSimpleGraphFin H).symm.hasImmersion_congr_left.trans
    (isoOfSimpleGraphFin G).symm.hasImmersion_congr_right).trans
    (hasImmersion_ofSimpleGraph_iff G H)

end SimpleGraphFinEmbedding

end Graph
