module

public import PaperLib.Combinatorics.GraphMinor.SocietyTransaction

import Mathlib.Tactic.FinCases

/-!
# Graph Bridges, Strip Societies, Nests, and Vortex Depth

This module develops graph bridges, strip societies, nested grounded cycles, orthogonal
linkages, and vortex depth on `SimpleGraph.Society`, `SimpleGraph.SigmaRendition`, and
`SimpleGraph.CylindricalRendition`:

1. **Graph bridges and strip societies**: $H$-bridges (`SimpleGraph.IsGraphBridge`), isolated
   vertex subgraphs (`SimpleGraph.isolatedVertsSubgraph`), subgraph restrictions
   (`SimpleGraph.restrictSubgraphLe`), strip subgraphs (`SimpleGraph.Society.stripSubgraph`),
   strip societies (`SimpleGraph.Society.IsStripSociety`), and isolated, separating, flat, and
   even-faced transactions.
2. **Nests, cozy nests, orthogonal linkages, and vortex depth**: grounded nested cycles
   (`SimpleGraph.Nest`), even-faced cylindrical renditions
   (`SimpleGraph.CylindricalRendition.IsEvenFaced`), cycle paths (`SimpleGraph.IsCyclePath`),
   sticking-out predicates, cozy nests, orthogonal radial linkages and transactions, vortex
   societies, and vortex/rendition depth.
3. **Concrete witnesses**: positive and negative witnesses on small finite complete graphs for
   `SimpleGraph.IsGraphBridge` and `SimpleGraph.IsCyclePath`.

All results are proved under standard Lean axioms.
-/

public section

namespace SimpleGraph

/-! ### Part D: Graph Bridges, Strip Societies, and Strip Transaction Types -/

section Strips

variable {V : Type*}

/-- A subgraph `B` is an *$H$-bridge* in `G` if `B` is connected, edge-disjoint from `H`, and is
either a single chord edge between two vertices of `H` or the union of a component `C` of
`G - V(H)` together with the nonempty set of edges from `V(C)` to `V(H)`. -/
@[expose] def IsGraphBridge (G : SimpleGraph V) (H B : G.Subgraph) : Prop :=
  B.coe.Connected ∧ Disjoint B.edgeSet H.edgeSet ∧
    ((∃ u v : V, u ∈ H.verts ∧ v ∈ H.verts ∧ ∃ hadj : G.Adj u v, B = G.subgraphOfAdj hadj) ∨
      ∃ C : ((⊤ : G.Subgraph).deleteVerts H.verts).coe.ConnectedComponent,
        (∃ c ∈ Subtype.val '' C.supp, ∃ w ∈ H.verts, G.Adj c w) ∧
        B.verts = (Subtype.val '' C.supp) ∪
          {w ∈ H.verts | ∃ c ∈ Subtype.val '' C.supp, G.Adj c w} ∧
        ∀ u v : V, B.Adj u v ↔ G.Adj u v ∧
          ((u ∈ Subtype.val '' C.supp ∧ v ∈ Subtype.val '' C.supp) ∨
           (u ∈ Subtype.val '' C.supp ∧ v ∈ H.verts) ∨
           (u ∈ H.verts ∧ v ∈ Subtype.val '' C.supp)))

/-- Equivalence characterization for `SimpleGraph.IsGraphBridge`. -/
@[simp] theorem isGraphBridge_iff {G : SimpleGraph V} {H B : G.Subgraph} :
    G.IsGraphBridge H B ↔
      B.coe.Connected ∧ Disjoint B.edgeSet H.edgeSet ∧
        ((∃ u v : V, u ∈ H.verts ∧ v ∈ H.verts ∧ ∃ hadj : G.Adj u v, B = G.subgraphOfAdj hadj) ∨
          ∃ C : ((⊤ : G.Subgraph).deleteVerts H.verts).coe.ConnectedComponent,
            (∃ c ∈ Subtype.val '' C.supp, ∃ w ∈ H.verts, G.Adj c w) ∧
            B.verts = (Subtype.val '' C.supp) ∪
              {w ∈ H.verts | ∃ c ∈ Subtype.val '' C.supp, G.Adj c w} ∧
            ∀ u v : V, B.Adj u v ↔ G.Adj u v ∧
              ((u ∈ Subtype.val '' C.supp ∧ v ∈ Subtype.val '' C.supp) ∨
               (u ∈ Subtype.val '' C.supp ∧ v ∈ H.verts) ∨
               (u ∈ H.verts ∧ v ∈ Subtype.val '' C.supp))) := Iff.rfl

/-- The edgeless subgraph of `G` with vertex set `W`. -/
@[expose] def isolatedVertsSubgraph (G : SimpleGraph V) (W : Set V) : G.Subgraph where
  verts := W
  Adj _ _ := False
  adj_sub := False.elim
  edge_vert := False.elim
  symm := ⟨fun _ _ ↦ False.elim⟩

/-- Vertex set of `SimpleGraph.isolatedVertsSubgraph`. -/
@[simp] theorem isolatedVertsSubgraph_verts (G : SimpleGraph V) (W : Set V) :
    (G.isolatedVertsSubgraph W).verts = W := rfl

/-- Adjacency characterization for `SimpleGraph.isolatedVertsSubgraph`. -/
@[simp] theorem isolatedVertsSubgraph_adj (G : SimpleGraph V) (W : Set V) (u v : V) :
    (G.isolatedVertsSubgraph W).Adj u v ↔ False := Iff.rfl

/-- Restricting a subgraph `H ≤ K` to a subgraph of `K.coe`. -/
@[expose] def restrictSubgraphLe {G : SimpleGraph V} {H K : G.Subgraph} (h : H ≤ K) :
    K.coe.Subgraph where
  verts := {v : K.verts | v.1 ∈ H.verts}
  Adj u v := H.Adj u.1 v.1
  adj_sub hadj := h.2 hadj
  edge_vert hadj := H.edge_vert hadj
  symm := ⟨fun _ _ hadj ↦ H.adj_symm hadj⟩

/-- Vertex set of `SimpleGraph.restrictSubgraphLe`. -/
@[simp] theorem restrictSubgraphLe_verts {G : SimpleGraph V} {H K : G.Subgraph} (h : H ≤ K) :
    (restrictSubgraphLe h).verts = {v : K.verts | v.1 ∈ H.verts} := rfl

/-- Adjacency characterization for `SimpleGraph.restrictSubgraphLe`. -/
@[simp] theorem restrictSubgraphLe_adj {G : SimpleGraph V} {H K : G.Subgraph} (h : H ≤ K)
    {u v : K.verts} : (restrictSubgraphLe h).Adj u v ↔ H.Adj u.1 v.1 := Iff.rfl

namespace Society

variable {G : SimpleGraph V}

/-- The vertex set of the boundary paths $P_1 \cup P_k$ of a family `P : Fin k → Walk`. -/
@[expose] def boundaryPathVerts {k : ℕ} {a b : Fin k → V} (P : ∀ i, G.Walk (a i) (b i)) :
    Set V :=
  {v : V | ∃ hk : 0 < k,
    v ∈ (P ⟨0, hk⟩).support ∨ v ∈ (P ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).support}

/-- Membership characterization for `Society.boundaryPathVerts`. -/
@[simp] theorem mem_boundaryPathVerts_iff {k : ℕ} {a b : Fin k → V}
    {P : ∀ i, G.Walk (a i) (b i)} {v : V} :
    v ∈ boundaryPathVerts P ↔
      ∃ hk : 0 < k,
        v ∈ (P ⟨0, hk⟩).support ∨ v ∈ (P ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).support := Iff.rfl

/-- The union subgraph of the paths in `P`. -/
@[expose] def pathsSubgraph {k : ℕ} {a b : Fin k → V} (P : ∀ i, G.Walk (a i) (b i)) :
    G.Subgraph :=
  ⨆ i : Fin k, (P i).toSubgraph

/-- Unfolding lemma for `Society.pathsSubgraph`. -/
theorem pathsSubgraph_def {k : ℕ} {a b : Fin k → V} (P : ∀ i, G.Walk (a i) (b i)) :
    pathsSubgraph P = ⨆ i : Fin k, (P i).toSubgraph := rfl

/-- The *strip subgraph* $G_1$ of a transaction `P` between segments `X, Y` in `S`. -/
@[expose] def stripSubgraph (S : G.Society) {k : ℕ} (X Y : Set V)
    {a b : Fin k → V} (P : ∀ i, G.Walk (a i) (b i)) : G.Subgraph :=
  let H := pathsSubgraph P ⊔ G.isolatedVertsSubgraph S.order.vertexSet
  let H' := pathsSubgraph P ⊔ G.isolatedVertsSubgraph (X ∪ Y)
  H' ⊔ ⨆ (B : G.Subgraph)
    (_ : G.IsGraphBridge H B ∧ (B.verts ∩ (H'.verts \ boundaryPathVerts P)).Nonempty),
    B.deleteVerts (H.verts \ H'.verts)

/-- Unfolding lemma for `Society.stripSubgraph`. -/
theorem stripSubgraph_def (S : G.Society) {k : ℕ} (X Y : Set V)
    {a b : Fin k → V} (P : ∀ i, G.Walk (a i) (b i)) :
    S.stripSubgraph X Y P =
      (pathsSubgraph P ⊔ G.isolatedVertsSubgraph (X ∪ Y)) ⊔
        ⨆ (B : G.Subgraph)
          (_ : G.IsGraphBridge (pathsSubgraph P ⊔ G.isolatedVertsSubgraph S.order.vertexSet) B ∧
            (B.verts ∩ ((pathsSubgraph P ⊔ G.isolatedVertsSubgraph (X ∪ Y)).verts \
              boundaryPathVerts P)).Nonempty),
          B.deleteVerts
            ((pathsSubgraph P ⊔ G.isolatedVertsSubgraph S.order.vertexSet).verts \
              (pathsSubgraph P ⊔ G.isolatedVertsSubgraph (X ∪ Y)).verts) := rfl

/-- The path union `pathsSubgraph P` is contained in `S.stripSubgraph X Y P`. -/
theorem pathsSubgraph_le_stripSubgraph (S : G.Society) {k : ℕ} (X Y : Set V)
    {a b : Fin k → V} (P : ∀ i, G.Walk (a i) (b i)) :
    pathsSubgraph P ≤ S.stripSubgraph X Y P :=
  le_sup_left.trans le_sup_left

/-- A society `S₁` on `(S.stripSubgraph X Y P).coe` is a *strip society* of `(X, Y, x, y, P)` if
`V(Ω₁) = X ∪ Y` and `Ω₁` is the concatenation of `X` ordered from `x_0` to `x_{k-1}` and `Y`
ordered from `y_{k-1}` to `y_0`. -/
@[expose] def IsStripSociety (S : G.Society) {k : ℕ} (X Y : Set V)
    {x y : Fin k → V} (P : ∀ i, G.Walk (x i) (y i))
    (S₁ : (S.stripSubgraph X Y P).coe.Society) : Prop :=
  S₁.order.vertexSet = Subtype.val ⁻¹' (X ∪ Y) ∧
    ∃ (mX mY : ℕ) (hm : mX + mY = S₁.order.len),
      S.order.TraversesSegment X x mX (fun i ↦ (S₁.order.vertex ⟨i.1, by omega⟩).1) ∧
      S.order.TraversesSegment Y (fun i ↦ y i.rev) mY
        (fun j ↦ (S₁.order.vertex ⟨mX + j.1, by omega⟩).1)

/-- Equivalence characterization for `Society.IsStripSociety`. -/
@[simp] theorem isStripSociety_iff {S : G.Society} {k : ℕ} {X Y : Set V}
    {x y : Fin k → V} {P : ∀ i, G.Walk (x i) (y i)}
    {S₁ : (S.stripSubgraph X Y P).coe.Society} :
    S.IsStripSociety X Y P S₁ ↔
      S₁.order.vertexSet = Subtype.val ⁻¹' (X ∪ Y) ∧
        ∃ (mX mY : ℕ) (hm : mX + mY = S₁.order.len),
          S.order.TraversesSegment X x mX (fun i ↦ (S₁.order.vertex ⟨i.1, by omega⟩).1) ∧
          S.order.TraversesSegment Y (fun i ↦ y i.rev) mY
            (fun j ↦ (S₁.order.vertex ⟨mX + j.1, by omega⟩).1) := Iff.rfl

/-- A transaction `(X, Y, a, b, P)` is *isolated* in `S` if no edge of `G` has one endpoint in
`V(G₁) \ V(P₁ ∪ P_k)` and the other in `V(G) \ V(G₁)`. -/
@[expose] def IsIsolatedTransaction (S : G.Society) {k : ℕ} (X Y : Set V)
    {a b : Fin k → V} (P : ∀ i, G.Walk (a i) (b i)) : Prop :=
  S.IsTransactionOf X Y a b P ∧
    ∀ u v : V, G.Adj u v →
      u ∈ (S.stripSubgraph X Y P).verts \ boundaryPathVerts P →
      v ∈ (S.stripSubgraph X Y P).verts

/-- Equivalence characterization for `Society.IsIsolatedTransaction`. -/
@[simp] theorem isIsolatedTransaction_iff {S : G.Society} {k : ℕ} {X Y : Set V}
    {a b : Fin k → V} {P : ∀ i, G.Walk (a i) (b i)} :
    S.IsIsolatedTransaction X Y P ↔
      S.IsTransactionOf X Y a b P ∧
        ∀ u v : V, G.Adj u v →
          u ∈ (S.stripSubgraph X Y P).verts \ boundaryPathVerts P →
          v ∈ (S.stripSubgraph X Y P).verts := Iff.rfl

/-- An isolated transaction `(X, Y, a, b, P)` is *separating* if for the two complementary
segments `X', Y'` of `V(Ω) \ (X ∪ Y)`, there is no `X'`-`Y'`-walk in `G - V(G₁)`. -/
@[expose] def IsSeparatingTransaction (S : G.Society) {k : ℕ} (X Y : Set V)
    {a b : Fin k → V} (P : ∀ i, G.Walk (a i) (b i)) : Prop :=
  S.IsIsolatedTransaction X Y P ∧
    ∃ X' Y' : Set V, S.order.IsFourPart X X' Y Y' ∧
      ∀ u ∈ X', ∀ v ∈ Y',
        ∀ (hu : u ∈ ((⊤ : G.Subgraph).deleteVerts (S.stripSubgraph X Y P).verts).verts)
          (hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S.stripSubgraph X Y P).verts).verts),
          IsEmpty (((⊤ : G.Subgraph).deleteVerts (S.stripSubgraph X Y P).verts).coe.Walk
            ⟨u, hu⟩ ⟨v, hv⟩)

/-- Equivalence characterization for `Society.IsSeparatingTransaction`. -/
@[simp] theorem isSeparatingTransaction_iff {S : G.Society} {k : ℕ} {X Y : Set V}
    {a b : Fin k → V} {P : ∀ i, G.Walk (a i) (b i)} :
    S.IsSeparatingTransaction X Y P ↔
      S.IsIsolatedTransaction X Y P ∧
        ∃ X' Y' : Set V, S.order.IsFourPart X X' Y Y' ∧
          ∀ u ∈ X', ∀ v ∈ Y',
            ∀ (hu : u ∈ ((⊤ : G.Subgraph).deleteVerts (S.stripSubgraph X Y P).verts).verts)
              (hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S.stripSubgraph X Y P).verts).verts),
              IsEmpty (((⊤ : G.Subgraph).deleteVerts (S.stripSubgraph X Y P).verts).coe.Walk
                ⟨u, hu⟩ ⟨v, hv⟩) := Iff.rfl

/-- A transaction `(X, Y, x, y, P)` is *flat* if its strip society admits a vortex-free
rendition in the closed unit disk `Surface.unitClosedDisk`. -/
@[expose] def IsFlatTransaction (S : G.Society) {k : ℕ} (X Y : Set V)
    (x y : Fin k → V) (P : ∀ i, G.Walk (x i) (y i)) : Prop :=
  S.IsTransactionOf X Y x y P ∧
    ∃ (S₁ : (S.stripSubgraph X Y P).coe.Society)
      (ρ : SocietyRendition S₁ Surface.unitClosedDisk),
      S.IsStripSociety X Y P S₁ ∧
      ρ.boundary = {z : Surface.unitClosedDisk | z.1 ∈ Surface.unitCircleBoundary} ∧
      ρ.rendition.IsVortexFree

/-- Equivalence characterization for `Society.IsFlatTransaction`. -/
@[simp] theorem isFlatTransaction_iff {S : G.Society} {k : ℕ} {X Y : Set V}
    {x y : Fin k → V} {P : ∀ i, G.Walk (x i) (y i)} :
    S.IsFlatTransaction X Y x y P ↔
      S.IsTransactionOf X Y x y P ∧
        ∃ (S₁ : (S.stripSubgraph X Y P).coe.Society)
          (ρ : SocietyRendition S₁ Surface.unitClosedDisk),
          S.IsStripSociety X Y P S₁ ∧
          ρ.boundary = {z : Surface.unitClosedDisk | z.1 ∈ Surface.unitCircleBoundary} ∧
          ρ.rendition.IsVortexFree := Iff.rfl

/-- A transaction `(X, Y, x, y, P)` is *even-faced* if its strip society admits a vortex-free
rendition in `Surface.unitClosedDisk` that is even-faced around the union of the paths in `P`. -/
@[expose] def IsEvenFacedTransaction (S : G.Society) {k : ℕ} (X Y : Set V)
    (x y : Fin k → V) (P : ∀ i, G.Walk (x i) (y i)) : Prop :=
  S.IsTransactionOf X Y x y P ∧
    ∃ (S₁ : (S.stripSubgraph X Y P).coe.Society)
      (ρ : SocietyRendition S₁ Surface.unitClosedDisk),
      S.IsStripSociety X Y P S₁ ∧
      ρ.boundary = {z : Surface.unitClosedDisk | z.1 ∈ Surface.unitCircleBoundary} ∧
      ρ.rendition.IsVortexFree ∧
      ρ.rendition.IsEvenFacedAround
        (restrictSubgraphLe (S.pathsSubgraph_le_stripSubgraph X Y P))

/-- Equivalence characterization for `Society.IsEvenFacedTransaction`. -/
@[simp] theorem isEvenFacedTransaction_iff {S : G.Society} {k : ℕ} {X Y : Set V}
    {x y : Fin k → V} {P : ∀ i, G.Walk (x i) (y i)} :
    S.IsEvenFacedTransaction X Y x y P ↔
      S.IsTransactionOf X Y x y P ∧
        ∃ (S₁ : (S.stripSubgraph X Y P).coe.Society)
          (ρ : SocietyRendition S₁ Surface.unitClosedDisk),
          S.IsStripSociety X Y P S₁ ∧
          ρ.boundary = {z : Surface.unitClosedDisk | z.1 ∈ Surface.unitCircleBoundary} ∧
          ρ.rendition.IsVortexFree ∧
          ρ.rendition.IsEvenFacedAround
            (restrictSubgraphLe (S.pathsSubgraph_le_stripSubgraph X Y P)) := Iff.rfl

end Society

end Strips

/-! ### Part E: Nests, Cozy Nests, Orthogonal Linkages, and Vortex Depth -/

section NestsAndVortexDepth

variable {V : Type*} {G : SimpleGraph V}

/-- A *nest* of order `s` in a `SigmaRendition` `ρ` consists of `s` pairwise vertex-disjoint
grounded cycles $C_0, \dots, C_{s-1}$ whose traces bound nested regions containing all vortices. -/
structure Nest {Surf : Type*} [TopologicalSpace Surf] (ρ : G.SigmaRendition Surf) (s : ℕ) where
  /-- Base vertices of the cycles $C_0, \dots, C_{s-1}$. -/
  base : Fin s → V
  /-- The grounded cycles $C_0, \dots, C_{s-1}$. -/
  cycle : ∀ i : Fin s, G.Walk (base i) (base i)
  /-- Each $C_i$ is a cycle in $G$. -/
  isCycle : ∀ i : Fin s, (cycle i).IsCycle
  /-- Each $C_i$ is grounded in $\rho$. -/
  isGrounded : ∀ i : Fin s, ρ.IsGroundedWalk (cycle i)
  /-- The cycles are pairwise vertex-disjoint. -/
  disjoint : Pairwise fun i j ↦ (cycle i).support.Disjoint (cycle j).support
  /-- Traces $T_0, \dots, T_{s-1} \subseteq \mathrm{Surf}$ of the cycles. -/
  trace : Fin s → Set Surf
  /-- Each `trace i` is a trace of `cycle i` in $\rho$. -/
  isTrace : ∀ i : Fin s, ρ.IsTraceOfCycle (cycle i) (trace i)
  /-- Nested bounding regions $\Sigma_0 \subseteq \cdots \subseteq \Sigma_{s-1}$. -/
  region : Fin s → Set Surf
  /-- Each region $\Sigma_i$ is closed. -/
  region_closed : ∀ i : Fin s, IsClosed (region i)
  /-- The frontier of $\Sigma_i$ is the trace of $C_i$. -/
  region_frontier : ∀ i : Fin s, frontier (region i) = trace i
  /-- The regions are nested: $\Sigma_i \subseteq \Sigma_j$ for `i ≤ j`. -/
  nested : ∀ ⦃i j : Fin s⦄, i ≤ j → region i ⊆ region j
  /-- Every vortex cell of $\rho$ is contained in every $\Sigma_i$. -/
  vortices_subset : ∀ c ∈ ρ.vortices, ∀ i : Fin s, c ⊆ region i

/-- A cylindrical rendition `ρ` with a nest `N` is *even-faced* if `ρ` is even-faced around the
union $\bigcup_i C_i$ of the nest cycles. -/
@[expose] def CylindricalRendition.IsEvenFaced {S : G.Society} (ρ : CylindricalRendition S)
    {s : ℕ} (N : Nest ρ.toSocietyRendition.rendition s) : Prop :=
  ρ.toSocietyRendition.rendition.IsEvenFacedAround (⨆ i : Fin s, (N.cycle i).toSubgraph)

/-- Equivalence characterization for `CylindricalRendition.IsEvenFaced`. -/
@[simp] theorem CylindricalRendition.isEvenFaced_iff {S : G.Society}
    {ρ : CylindricalRendition S} {s : ℕ} {N : Nest ρ.toSocietyRendition.rendition s} :
    ρ.IsEvenFaced N ↔
      ρ.toSocietyRendition.rendition.IsEvenFacedAround
        (⨆ i : Fin s, (N.cycle i).toSubgraph) := Iff.rfl

/-- A path `P` of length `≥ 1` is a *$C$-path* for a cycle `C` if its endpoints lie on `C`, its
internal vertices avoid `C`, and its edges are disjoint from `C`. -/
@[expose] def IsCyclePath {u : V} (C : G.Walk u u) {x y : V} (P : G.Walk x y) : Prop :=
  x ∈ C.support ∧ y ∈ C.support ∧ 1 ≤ P.length ∧ P.IsPath ∧
    (∀ z ∈ P.support, z ≠ x → z ≠ y → z ∉ C.support) ∧
    Disjoint P.toSubgraph.edgeSet C.toSubgraph.edgeSet

/-- Equivalence characterization for `SimpleGraph.IsCyclePath`. -/
@[simp] theorem isCyclePath_iff {u : V} {C : G.Walk u u} {x y : V} {P : G.Walk x y} :
    IsCyclePath C P ↔
      x ∈ C.support ∧ y ∈ C.support ∧ 1 ≤ P.length ∧ P.IsPath ∧
        (∀ z ∈ P.support, z ≠ x → z ≠ y → z ∉ C.support) ∧
        Disjoint P.toSubgraph.edgeSet C.toSubgraph.edgeSet := Iff.rfl

/-- A grounded $C_i$-path `P` *sticks out towards the vortices* in a nest `N` if `P ∪ C_i`
contains a grounded cycle bounding a closed disk containing all vortices that is strictly
contained in `N.region i`. -/
@[expose] def Nest.SticksOutTowards {Surf : Type*} [TopologicalSpace Surf]
    {ρ : G.SigmaRendition Surf} {s : ℕ} (N : Nest ρ s) (i : Fin s)
    {x y : V} (P : G.Walk x y) : Prop :=
  ∃ (w : V) (Q : G.Walk w w) (T D : Set Surf),
    Q.IsCycle ∧ (∀ e ∈ Q.edges, e ∈ ((N.cycle i).toSubgraph ⊔ P.toSubgraph).edgeSet) ∧
    ρ.IsTraceOfCycle Q T ∧ Surface.IsClosedDiskIn Surf D ∧ frontier D = T ∧
    (∀ c ∈ ρ.vortices, c ⊆ D) ∧ D ⊂ N.region i

/-- Equivalence characterization for `Nest.SticksOutTowards`. -/
@[simp] theorem Nest.sticksOutTowards_iff {Surf : Type*} [TopologicalSpace Surf]
    {ρ : G.SigmaRendition Surf} {s : ℕ} {N : Nest ρ s} {i : Fin s}
    {x y : V} {P : G.Walk x y} :
    N.SticksOutTowards i P ↔
      ∃ (w : V) (Q : G.Walk w w) (T D : Set Surf),
        Q.IsCycle ∧ (∀ e ∈ Q.edges, e ∈ ((N.cycle i).toSubgraph ⊔ P.toSubgraph).edgeSet) ∧
        ρ.IsTraceOfCycle Q T ∧ Surface.IsClosedDiskIn Surf D ∧ frontier D = T ∧
        (∀ c ∈ ρ.vortices, c ⊆ D) ∧ D ⊂ N.region i := Iff.rfl

/-- A grounded $C_i$-path `P` *sticks out away from the vortices* if it does not stick out towards
them. -/
@[expose] def Nest.SticksOutAway {Surf : Type*} [TopologicalSpace Surf]
    {ρ : G.SigmaRendition Surf} {s : ℕ} (N : Nest ρ s) (i : Fin s)
    {x y : V} (P : G.Walk x y) : Prop :=
  ¬ N.SticksOutTowards i P

/-- Equivalence characterization for `Nest.SticksOutAway`. -/
@[simp] theorem Nest.sticksOutAway_iff {Surf : Type*} [TopologicalSpace Surf]
    {ρ : G.SigmaRendition Surf} {s : ℕ} {N : Nest ρ s} {i : Fin s}
    {x y : V} {P : G.Walk x y} :
    N.SticksOutAway i P ↔ ¬ N.SticksOutTowards i P := Iff.rfl

/-- A nest `N` for a society `S` is *cozy* if every grounded $C_i$-path sticking out away from the
vortices meets either `V(Ω)` or another cycle $C_j$ ($j \ne i$). -/
@[expose] def Nest.IsCozy (S : G.Society) {Surf : Type*} [TopologicalSpace Surf]
    {ρ : G.SigmaRendition Surf} {s : ℕ} (N : Nest ρ s) : Prop :=
  ∀ (i : Fin s) (x y : V) (P : G.Walk x y),
    IsCyclePath (N.cycle i) P → ρ.IsGroundedWalk P → N.SticksOutAway i P →
    (∃ z ∈ P.support, z ∈ S.order.vertexSet) ∨
      ∃ j : Fin s, j ≠ i ∧ ∃ z ∈ P.support, z ∈ (N.cycle j).support

/-- Equivalence characterization for `Nest.IsCozy`. -/
@[simp] theorem Nest.isCozy_iff {S : G.Society} {Surf : Type*} [TopologicalSpace Surf]
    {ρ : G.SigmaRendition Surf} {s : ℕ} {N : Nest ρ s} :
    N.IsCozy S ↔
      ∀ (i : Fin s) (x y : V) (P : G.Walk x y),
        IsCyclePath (N.cycle i) P → ρ.IsGroundedWalk P → N.SticksOutAway i P →
        (∃ z ∈ P.support, z ∈ S.order.vertexSet) ∨
          ∃ j : Fin s, j ≠ i ∧ ∃ z ∈ P.support, z ∈ (N.cycle j).support := Iff.rfl

/-- A $V(\Omega)$-$V(C_0)$-linkage `R` is a *radial linkage orthogonal to `N`* if for every cycle
$C_i$ in the nest and every path $R_j \in \mathcal{R}$, the intersection subgraph $C_i \cap R_j$
is a single path. -/
@[expose] def IsOrthogonalRadialLinkage (S : G.Society) {Surf : Type*} [TopologicalSpace Surf]
    {ρ : G.SigmaRendition Surf} {s : ℕ} (hs : 0 < s) (N : Nest ρ s)
    {k : ℕ} (a b : Fin k → V) (R : ∀ j, G.Walk (a j) (b j)) : Prop :=
  (∀ j, a j ∈ S.order.vertexSet) ∧
  (∀ j, b j ∈ (N.cycle ⟨0, hs⟩).support) ∧
  (∀ j, (R j).IsPath) ∧
  (∀ j, ∀ v ∈ (R j).support, v ≠ a j → v ≠ b j →
    v ∉ S.order.vertexSet ∧ v ∉ (N.cycle ⟨0, hs⟩).support) ∧
  Pairwise (fun j₁ j₂ ↦ (R j₁).support.Disjoint (R j₂).support) ∧
  ∀ (i : Fin s) (j : Fin k), ∃ (u v : V) (Q : G.Walk u v),
    Q.IsPath ∧ (N.cycle i).toSubgraph ⊓ (R j).toSubgraph = Q.toSubgraph

/-- Equivalence characterization for `SimpleGraph.IsOrthogonalRadialLinkage`. -/
@[simp] theorem isOrthogonalRadialLinkage_iff {S : G.Society} {Surf : Type*}
    [TopologicalSpace Surf] {ρ : G.SigmaRendition Surf} {s : ℕ} {hs : 0 < s} {N : Nest ρ s}
    {k : ℕ} {a b : Fin k → V} {R : ∀ j, G.Walk (a j) (b j)} :
    IsOrthogonalRadialLinkage S hs N a b R ↔
      (∀ j, a j ∈ S.order.vertexSet) ∧
      (∀ j, b j ∈ (N.cycle ⟨0, hs⟩).support) ∧
      (∀ j, (R j).IsPath) ∧
      (∀ j, ∀ v ∈ (R j).support, v ≠ a j → v ≠ b j →
        v ∉ S.order.vertexSet ∧ v ∉ (N.cycle ⟨0, hs⟩).support) ∧
      Pairwise (fun j₁ j₂ ↦ (R j₁).support.Disjoint (R j₂).support) ∧
      ∀ (i : Fin s) (j : Fin k), ∃ (u v : V) (Q : G.Walk u v),
        Q.IsPath ∧ (N.cycle i).toSubgraph ⊓ (R j).toSubgraph = Q.toSubgraph := Iff.rfl

/-- A transaction `(A, B, a, b, P)` in `S` is *orthogonal to `N`* if for every cycle $C_i$ in
`N` and every path $P_j \in \mathcal{P}$, the intersection $C_i \cap P_j$ consists of exactly
two vertex-disjoint paths. -/
@[expose] def Society.IsOrthogonalTransaction (S : G.Society) {Surf : Type*}
    [TopologicalSpace Surf] {ρ : G.SigmaRendition Surf} {s : ℕ} (N : Nest ρ s)
    {k : ℕ} (A B : Set V) (a b : Fin k → V) (P : ∀ j, G.Walk (a j) (b j)) : Prop :=
  S.IsTransactionOf A B a b P ∧
    ∀ (i : Fin s) (j : Fin k),
      ∃ (u₁ v₁ u₂ v₂ : V) (Q₁ : G.Walk u₁ v₁) (Q₂ : G.Walk u₂ v₂),
        Q₁.IsPath ∧ Q₂.IsPath ∧ List.Disjoint Q₁.support Q₂.support ∧
        (N.cycle i).toSubgraph ⊓ (P j).toSubgraph = Q₁.toSubgraph ⊔ Q₂.toSubgraph

/-- Equivalence characterization for `Society.IsOrthogonalTransaction`. -/
@[simp] theorem Society.isOrthogonalTransaction_iff {S : G.Society} {Surf : Type*}
    [TopologicalSpace Surf] {ρ : G.SigmaRendition Surf} {s : ℕ} {N : Nest ρ s}
    {k : ℕ} {A B : Set V} {a b : Fin k → V} {P : ∀ j, G.Walk (a j) (b j)} :
    S.IsOrthogonalTransaction N A B a b P ↔
      S.IsTransactionOf A B a b P ∧
        ∀ (i : Fin s) (j : Fin k),
          ∃ (u₁ v₁ u₂ v₂ : V) (Q₁ : G.Walk u₁ v₁) (Q₂ : G.Walk u₂ v₂),
            Q₁.IsPath ∧ Q₂.IsPath ∧ List.Disjoint Q₁.support Q₂.support ∧
            (N.cycle i).toSubgraph ⊓ (P j).toSubgraph = Q₁.toSubgraph ⊔ Q₂.toSubgraph := Iff.rfl

/-- `S₀` is a *vortex society* of a vortex cell `c₀` in `ρ` if `V(S₀)` equals the boundary node
vertices of `c₀` ordered around `frontier (closure c₀)`. -/
@[expose] def SigmaRendition.IsVortexSociety {Surf : Type*} [TopologicalSpace Surf]
    (ρ : G.SigmaRendition Surf) (c₀ : Set Surf) (S₀ : (ρ.cellGraph c₀).coe.Society) : Prop :=
  c₀ ∈ ρ.vortices ∧
    Subtype.val '' S₀.order.vertexSet = ρ.cellNodeVerts c₀ ∧
    ∃ (φ : Circle ≃ₜ frontier (closure c₀)) (ori : Bool) (θ : Fin S₀.order.len → ℝ),
      StrictMono θ ∧ (∀ i, 0 ≤ θ i ∧ θ i < 1) ∧
      ∀ i : Fin S₀.order.len, ∃ x : ρ.painting.N,
        x.1 ∈ ρ.painting.cellNodes c₀ ∧
        ρ.nodeMap x = (S₀.order.vertex i).1 ∧
        x.1 = (φ (Circle.exp ((if ori then 1 else -1) * (2 * Real.pi * θ i)))).1

/-- Equivalence characterization for `SigmaRendition.IsVortexSociety`. -/
@[simp] theorem SigmaRendition.isVortexSociety_iff {Surf : Type*} [TopologicalSpace Surf]
    {ρ : G.SigmaRendition Surf} {c₀ : Set Surf} {S₀ : (ρ.cellGraph c₀).coe.Society} :
    ρ.IsVortexSociety c₀ S₀ ↔
      c₀ ∈ ρ.vortices ∧
        Subtype.val '' S₀.order.vertexSet = ρ.cellNodeVerts c₀ ∧
        ∃ (φ : Circle ≃ₜ frontier (closure c₀)) (ori : Bool) (θ : Fin S₀.order.len → ℝ),
          StrictMono θ ∧ (∀ i, 0 ≤ θ i ∧ θ i < 1) ∧
          ∀ i : Fin S₀.order.len, ∃ x : ρ.painting.N,
            x.1 ∈ ρ.painting.cellNodes c₀ ∧
            ρ.nodeMap x = (S₀.order.vertex i).1 ∧
            x.1 = (φ (Circle.exp ((if ori then 1 else -1) * (2 * Real.pi * θ i)))).1 := Iff.rfl

/-- The *depth* of a vortex `c₀` in a finite `SigmaRendition` `ρ`. -/
@[expose] noncomputable def SigmaRendition.vortexDepth [Finite V]
    {Surf : Type*} [TopologicalSpace Surf] (ρ : G.SigmaRendition Surf) (c₀ : Set Surf) : ℕ :=
  let _ := ‹Finite V›
  sSup {d : ℕ | ∃ S₀ : (ρ.cellGraph c₀).coe.Society, ρ.IsVortexSociety c₀ S₀ ∧ S₀.depth = d}

/-- Unfolding lemma for `SigmaRendition.vortexDepth`. -/
theorem SigmaRendition.vortexDepth_def [Finite V] {Surf : Type*} [TopologicalSpace Surf]
    (ρ : G.SigmaRendition Surf) (c₀ : Set Surf) :
    ρ.vortexDepth c₀ =
      sSup {d : ℕ | ∃ S₀ : (ρ.cellGraph c₀).coe.Society,
        ρ.IsVortexSociety c₀ S₀ ∧ S₀.depth = d} := rfl

/-- The *depth* of a finite `SigmaRendition` `ρ`, i.e., the maximum depth of its vortex
societies (and `0` if `ρ` is vortex-free). -/
@[expose] noncomputable def SigmaRendition.depth [Finite V]
    {Surf : Type*} [TopologicalSpace Surf] (ρ : G.SigmaRendition Surf) : ℕ :=
  let _ := ‹Finite V›
  sSup {d : ℕ | ∃ c₀ ∈ ρ.vortices, ρ.vortexDepth c₀ = d}

/-- Unfolding lemma for `SigmaRendition.depth`. -/
theorem SigmaRendition.depth_def [Finite V] {Surf : Type*} [TopologicalSpace Surf]
    (ρ : G.SigmaRendition Surf) :
    ρ.depth = sSup {d : ℕ | ∃ c₀ ∈ ρ.vortices, ρ.vortexDepth c₀ = d} := rfl

end NestsAndVortexDepth

/-! ### Concrete Positive and Negative Bridge and Cycle-Path Witnesses -/

section Witnesses

/-- Positive bridge witness: in $K_3$, a single edge between two vertices of an edgeless spanning
subgraph is a graph bridge. -/
theorem completeGraph3_isGraphBridge_chord :
    (completeGraph (Fin 3)).IsGraphBridge
      ((completeGraph (Fin 3)).isolatedVertsSubgraph Set.univ)
      ((completeGraph (Fin 3)).subgraphOfAdj
        (show (completeGraph (Fin 3)).Adj 0 1 by decide)) := by
  have hadj : (completeGraph (Fin 3)).Adj 0 1 := by decide
  have hconn : ((completeGraph (Fin 3)).subgraphOfAdj hadj).coe.Connected := by
    let : Nonempty ((completeGraph (Fin 3)).subgraphOfAdj hadj).verts := ⟨⟨0, by simp⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      have hx : x.1 = 0 ∨ x.1 = 1 := by simpa using x.2
      have hy : y.1 = 0 ∨ y.1 = 1 := by simpa using y.2
      have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      change ((completeGraph (Fin 3)).subgraphOfAdj hadj).Adj x.1 y.1
      rw [subgraphOfAdj_adj]
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact absurd (hx.trans hy.symm) hne
      · rw [hx, hy]
      · rw [hx, hy]; exact Sym2.eq_swap
      · exact absurd (hx.trans hy.symm) hne
  refine ⟨hconn, ?_, Or.inl ⟨0, 1, trivial, trivial, hadj, rfl⟩⟩
  rw [Set.disjoint_left]
  intro e _ heH
  induction e using Sym2.ind with
  | _ u v => exact heH

/-- Negative bridge witness: an edge subgraph of $K_3$ is not a `⊤`-bridge because it is not
edge-disjoint from `⊤`. -/
theorem completeGraph3_not_isGraphBridge_top :
    ¬ (completeGraph (Fin 3)).IsGraphBridge ⊤
      ((completeGraph (Fin 3)).subgraphOfAdj
        (show (completeGraph (Fin 3)).Adj 0 1 by decide)) := by
  have hadj : (completeGraph (Fin 3)).Adj 0 1 := by decide
  rintro ⟨_, hdisj, _⟩
  have heB :
      s((0 : Fin 3), 1) ∈ ((completeGraph (Fin 3)).subgraphOfAdj hadj).edgeSet := by
    change ((completeGraph (Fin 3)).subgraphOfAdj hadj).Adj 0 1
    rw [subgraphOfAdj_adj]
  have heT : s((0 : Fin 3), 1) ∈ (⊤ : (completeGraph (Fin 3)).Subgraph).edgeSet := hadj
  exact Set.disjoint_left.mp hdisj heB heT

/-- Positive cycle-path witness: in $K_4$, the chord `0 → 2` is a $C$-path for the 4-cycle
`C = (0, 1, 2, 3, 0)`. -/
theorem completeGraph4_exists_isCyclePath :
    ∃ (C : (completeGraph (Fin 4)).Walk (0 : Fin 4) 0)
      (P : (completeGraph (Fin 4)).Walk (0 : Fin 4) 2),
      C.IsCycle ∧ IsCyclePath C P := by
  let C : (completeGraph (Fin 4)).Walk (0 : Fin 4) 0 :=
    Walk.cons (show (completeGraph (Fin 4)).Adj 0 1 by decide)
      (Walk.cons (show (completeGraph (Fin 4)).Adj 1 2 by decide)
        (Walk.cons (show (completeGraph (Fin 4)).Adj 2 3 by decide)
          (Walk.cons (show (completeGraph (Fin 4)).Adj 3 0 by decide) .nil)))
  let P : (completeGraph (Fin 4)).Walk (0 : Fin 4) 2 := Walk.cons (by decide) .nil
  refine ⟨C, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Walk.isCycle_def]
    exact ⟨⟨by simp [C]⟩, by simp [C], by simp [C]⟩
  · exact C.start_mem_support
  · simp [C]
  · simp [P]
  · exact Walk.IsPath.cons .nil (by decide)
  · intro z hz hz0 hz2
    change z ∈ P.support at hz
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
    rcases hz with rfl | rfl <;> contradiction
  · rw [Set.disjoint_left]
    intro e heP heC
    have heP' : e = s((0 : Fin 4), 2) := by simpa [P] using heP
    subst heP'
    have heC' : s((0 : Fin 4), 2) ∈ C.edges := by simpa using heC
    revert heC'
    simp [C]

/-- Negative cycle-path witness: in $K_3$, the cycle edge `0 → 1` is not a $C$-path for the
3-cycle `C = (0, 1, 2, 0)` because it is not edge-disjoint from `C`. -/
theorem completeGraph3_not_isCyclePath_edge :
    ¬ IsCyclePath
      (Walk.cons (show (completeGraph (Fin 3)).Adj 0 1 by decide)
        (Walk.cons (show (completeGraph (Fin 3)).Adj 1 2 by decide)
          (Walk.cons (show (completeGraph (Fin 3)).Adj 2 0 by decide) .nil)))
      (Walk.cons (show (completeGraph (Fin 3)).Adj 0 1 by decide) .nil) := by
  rintro ⟨_, _, _, _, _, hdisj⟩
  have he : s((0 : Fin 3), 1) ∈
      (Walk.cons (show (completeGraph (Fin 3)).Adj 0 1 by decide) .nil).toSubgraph.edgeSet := by
    simp
  have heC : s((0 : Fin 3), 1) ∈
      (Walk.cons (show (completeGraph (Fin 3)).Adj 0 1 by decide)
        (Walk.cons (show (completeGraph (Fin 3)).Adj 1 2 by decide)
          (Walk.cons (show (completeGraph (Fin 3)).Adj 2 0 by decide)
            .nil))).toSubgraph.edgeSet := by
    simp
  exact Set.disjoint_left.mp hdisj he heC

end Witnesses

end SimpleGraph
