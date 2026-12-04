module

public import PaperLib.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph
public import TauCeti.Combinatorics.Quiver.Symmetric
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix

/-!
# Digraph, Quiver, and Simple Graph Carrier Conversions and Incidence Factorizations

This module provides functorial interoperability bridges among directed graphs (`Digraph V`),
thin and `PLift`-valued quivers (`Quiver V`), and undirected simple graphs (`SimpleGraph V`),
together with vertex-edge incidence matrix factorizations for combinatorial Laplacians and line
graphs.

## Main declarations

- `SimpleGraph.DigraphQuiverInterop.toSymmetricDigraph`: order embedding
  `SimpleGraph V ↪o Digraph V` mapping a simple graph to its loopless symmetric biorientation.
- `SimpleGraph.DigraphQuiverInterop.toLooplessSymmetricDigraph`: order embedding of simple graphs
  into loopless digraphs.
- `SimpleGraph.DigraphQuiverInterop.toReflexiveDigraph`: order embedding of simple graphs into
  digraphs with all self-loops adjoined.
- `SimpleGraph.DigraphQuiverInterop.symmetrizeDigraph` and
  `SimpleGraph.DigraphQuiverInterop.strictCoreDigraph`: inclusive underlying symmetrization and
  strict symmetric core of a digraph.
- `SimpleGraph.DigraphQuiverInterop.digraphSymmetrize_galoisConnection`,
  `SimpleGraph.DigraphQuiverInterop.digraphSymmetrize_reflexive_galoisConnection`, and
  `SimpleGraph.DigraphQuiverInterop.toSymmetricDigraph_strictCore_galoisConnection`: Galois
  adjunctions forming the adjoint triple on loopless digraphs and global adjunctions on `Digraph V`.
- `SimpleGraph.DigraphQuiverInterop.IsPropQuiver`,
  `SimpleGraph.DigraphQuiverInterop.quiverToDigraph`,
  `SimpleGraph.DigraphQuiverInterop.digraphToPropQuiverEquiv`, and
  `SimpleGraph.DigraphQuiverInterop.thinQuiverHomEquiv`: equivalence between `Digraph V` and
  `PLift`-valued quivers, compatibility with `TauCeti.Quiver.underlyingGraph`, `Quiver.Symmetrify`,
  and path reversal length invariance (`Quiver.Path.length_reverse`).
- `SimpleGraph.DigraphQuiverInterop.isOrientationOf_iff`,
  `SimpleGraph.DigraphQuiverInterop.isOrientationOf_arcCount_eq_card_edgeFinset`, and
  `SimpleGraph.DigraphQuiverInterop.isOrientationOf_inDegree_add_outDegree`: orientation bridges.
- `SimpleGraph.DigraphQuiverInterop.orientedIncidence` and
  `SimpleGraph.DigraphQuiverInterop.orientedIncidence_mul_transpose_eq_lapMatrix`: oriented
  vertex-edge incidence matrix `B : Matrix V G.edgeSet R` satisfying `B * Bᵀ = G.lapMatrix R`.
- `SimpleGraph.DigraphQuiverInterop.edgeIncidence`,
  `SimpleGraph.DigraphQuiverInterop.edgeIncidence_transpose_mul_eq_lineGraph_adjMatrix_add_two`,
  `SimpleGraph.DigraphQuiverInterop.lineGraph_adjMatrix_eq_incidence`, and
  `SimpleGraph.DigraphQuiverInterop.edgeIncidence_mul_transpose_eq_degMatrix_add_adjMatrix`:
  unoriented vertex-edge incidence identities `Nᵀ * N = A(L(G)) + 2 I` and `N * Nᵀ = D + A`.
-/

public section

universe u v

namespace SimpleGraph.DigraphQuiverInterop

open Matrix

/-! ### Biorientation Embeddings, Symmetrization, Strict Core, and Galois Adjunctions -/

section BiorientationAndAdjunctions

variable {V : Type u}

/-- The order embedding sending a simple graph `G` to its loopless symmetric biorientation
`G.toDigraph`. -/
def toSymmetricDigraph (V : Type u) : SimpleGraph V ↪o Digraph V where
  toFun := SimpleGraph.toDigraph
  inj' := SimpleGraph.toDigraph_injective
  map_rel_iff' := SimpleGraph.toDigraph_le_toDigraph_iff

/-- Applying `toSymmetricDigraph V` yields `SimpleGraph.toDigraph`. -/
@[simp, grind =]
theorem toSymmetricDigraph_apply (G : SimpleGraph V) :
    toSymmetricDigraph V G = G.toDigraph := by rfl

/-- Adjacency in `toSymmetricDigraph V G` coincides with adjacency in `G`. -/
theorem toSymmetricDigraph_adj (G : SimpleGraph V) (u v : V) :
    (toSymmetricDigraph V G).Adj u v ↔ G.Adj u v := by rfl

/-- The symmetric biorientation of any simple graph is loopless. -/
theorem isLoopless_toSymmetricDigraph (G : SimpleGraph V) :
    (toSymmetricDigraph V G).IsLoopless :=
  G.isLoopless_toDigraph

/-- The symmetric biorientation of any simple graph is symmetric. -/
theorem isSymmetric_toSymmetricDigraph (G : SimpleGraph V) :
    (toSymmetricDigraph V G).IsSymmetric :=
  G.isSymmetric_toDigraph

/-- `toSymmetricDigraph V` sends `⊥` to `⊥`. -/
theorem toSymmetricDigraph_bot : toSymmetricDigraph V ⊥ = ⊥ := by rfl

/-- `toSymmetricDigraph V` preserves binary suprema. -/
theorem toSymmetricDigraph_sup (G₁ G₂ : SimpleGraph V) :
    toSymmetricDigraph V (G₁ ⊔ G₂) = toSymmetricDigraph V G₁ ⊔ toSymmetricDigraph V G₂ := by rfl

/-- `toSymmetricDigraph V` preserves binary infima. -/
theorem toSymmetricDigraph_inf (G₁ G₂ : SimpleGraph V) :
    toSymmetricDigraph V (G₁ ⊓ G₂) = toSymmetricDigraph V G₁ ⊓ toSymmetricDigraph V G₂ := by rfl

/-- `toSymmetricDigraph` commutes with vertex-set induction (`Digraph.induce`). -/
theorem toSymmetricDigraph_induce (G : SimpleGraph V) (S : Set V) :
    toSymmetricDigraph S (G.induce S) = (toSymmetricDigraph V G).induce S := by
  ext u v
  simp [Digraph.induce_adj]

/-- The order embedding sending a simple graph `G` to its loopless symmetric biorientation
inside the subtype `{D : Digraph V // D.IsLoopless}` of loopless digraphs. -/
def toLooplessSymmetricDigraph (V : Type u) :
    SimpleGraph V ↪o {D : Digraph V // D.IsLoopless} where
  toFun G := ⟨toSymmetricDigraph V G, isLoopless_toSymmetricDigraph G⟩
  inj' _ _ h := SimpleGraph.toDigraph_injective (congrArg Subtype.val h)
  map_rel_iff' := SimpleGraph.toDigraph_le_toDigraph_iff

/-- Coercing `toLooplessSymmetricDigraph V G` to `Digraph V` gives `G.toDigraph`. -/
@[simp, grind =]
theorem toLooplessSymmetricDigraph_apply_coe (G : SimpleGraph V) :
    (toLooplessSymmetricDigraph V G : Digraph V) = G.toDigraph := by rfl

/-- The order embedding sending a simple graph `G` to the reflexive symmetric digraph
`G.toDigraph ⊔ Digraph.diagDigraph V` obtained by adjoining all self-loops. -/
def toReflexiveDigraph (V : Type u) : SimpleGraph V ↪o Digraph V where
  toFun G := G.toDigraph ⊔ Digraph.diagDigraph V
  inj' G₁ G₂ h := by
    ext u v
    have huv := congrArg (fun D : Digraph V ↦ D.Adj u v) h
    simp only [Digraph.sup_adj, SimpleGraph.toDigraph_adj, Digraph.diagDigraph_adj] at huv
    constructor
    · intro h₁
      exact (huv.mp (.inl h₁)).resolve_right h₁.ne
    · intro h₂
      exact (huv.mpr (.inl h₂)).resolve_right h₂.ne
  map_rel_iff' {G₁ G₂} := by
    constructor
    · intro h u v h₁
      have h₂ := h (show (G₁.toDigraph ⊔ Digraph.diagDigraph V).Adj u v from .inl h₁)
      exact h₂.resolve_right h₁.ne
    · intro h u v h₁
      exact h₁.elim (fun hG ↦ .inl (h hG)) .inr

/-- Definitional formula for `toReflexiveDigraph`. -/
theorem toReflexiveDigraph_def (G : SimpleGraph V) :
    toReflexiveDigraph V G = G.toDigraph ⊔ Digraph.diagDigraph V := by rfl

/-- Two vertices are adjacent in `toReflexiveDigraph V G` iff they are adjacent in `G` or equal. -/
@[simp, grind =]
theorem toReflexiveDigraph_adj (G : SimpleGraph V) (u v : V) :
    (toReflexiveDigraph V G).Adj u v ↔ G.Adj u v ∨ u = v := by
  simp [toReflexiveDigraph_def]

/-- The inclusive underlying simple graph obtained by symmetrizing a digraph `D` and forgetting
self-loops: two distinct vertices are adjacent if joined by an arc in either direction. -/
def symmetrizeDigraph (D : Digraph V) : SimpleGraph V :=
  D.toSimpleGraphInclusive

/-- Definitional unfolding of `symmetrizeDigraph` to `Digraph.toSimpleGraphInclusive`. -/
theorem symmetrizeDigraph_def (D : Digraph V) :
    symmetrizeDigraph D = D.toSimpleGraphInclusive := by rfl

/-- Two vertices are adjacent in `symmetrizeDigraph D` iff they are distinct and joined by an arc
of `D` in at least one direction. -/
@[simp, grind =]
theorem symmetrizeDigraph_adj (D : Digraph V) (u v : V) :
    (symmetrizeDigraph D).Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [symmetrizeDigraph_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

/-- Symmetrizing the bidirected digraph `G.toDigraph` recovers `G`. -/
@[simp]
theorem symmetrizeDigraph_toDigraph (G : SimpleGraph V) :
    symmetrizeDigraph G.toDigraph = G :=
  G.toSimpleGraphInclusive_toDigraph

/-- Symmetrizing the symmetric biorientation of `G` recovers `G`. -/
theorem symmetrizeDigraph_toSymmetricDigraph (G : SimpleGraph V) :
    symmetrizeDigraph (toSymmetricDigraph V G) = G :=
  G.toSimpleGraphInclusive_toDigraph

/-- Symmetrizing the reflexive biorientation of `G` recovers `G`. -/
@[simp]
theorem symmetrizeDigraph_toReflexiveDigraph (G : SimpleGraph V) :
    symmetrizeDigraph (toReflexiveDigraph V G) = G := by
  ext u v
  simp only [symmetrizeDigraph_adj, toReflexiveDigraph_adj]
  constructor
  · rintro ⟨hne, (h | rfl) | (h | hvu)⟩
    · exact h
    · exact (hne rfl).elim
    · exact h.symm
    · exact (hne hvu.symm).elim
  · intro h
    exact ⟨h.ne, .inl (.inl h)⟩

/-- Arc reversal does not change the underlying symmetrized simple graph. -/
@[simp]
theorem symmetrizeDigraph_reverse (D : Digraph V) :
    symmetrizeDigraph D.reverse = symmetrizeDigraph D :=
  D.toSimpleGraphInclusive_reverse

/-- Removing self-loops does not change the underlying symmetrized simple graph. -/
@[simp]
theorem symmetrizeDigraph_loopless (D : Digraph V) :
    symmetrizeDigraph D.loopless = symmetrizeDigraph D :=
  D.toSimpleGraphInclusive_loopless

/-- `symmetrizeDigraph` commutes with vertex-set induction (`Digraph.induce`). -/
theorem symmetrizeDigraph_induce (D : Digraph V) (S : Set V) :
    symmetrizeDigraph (D.induce S) = (symmetrizeDigraph D).induce S := by
  ext u v
  simp [Digraph.induce_adj, Subtype.ext_iff]

/-- The strict symmetric core of a digraph `D`: two distinct vertices are adjacent iff both
opposite arcs `(u, v)` and `(v, u)` belong to `D`. -/
def strictCoreDigraph (D : Digraph V) : SimpleGraph V :=
  D.toSimpleGraphStrict

/-- Definitional unfolding of `strictCoreDigraph` to `Digraph.toSimpleGraphStrict`. -/
theorem strictCoreDigraph_def (D : Digraph V) :
    strictCoreDigraph D = D.toSimpleGraphStrict := by rfl

/-- Two vertices are adjacent in `strictCoreDigraph D` iff they are distinct and joined by arcs in
both directions. -/
@[simp, grind =]
theorem strictCoreDigraph_adj (D : Digraph V) (u v : V) :
    (strictCoreDigraph D).Adj u v ↔ u ≠ v ∧ D.Adj u v ∧ D.Adj v u := by rfl

/-- Taking the strict symmetric core of `G.toDigraph` recovers `G`. -/
@[simp]
theorem strictCoreDigraph_toDigraph (G : SimpleGraph V) :
    strictCoreDigraph G.toDigraph = G :=
  G.toSimpleGraphStrict_toDigraph

/-- Taking the strict symmetric core of the symmetric biorientation of `G` recovers `G`. -/
theorem strictCoreDigraph_toSymmetricDigraph (G : SimpleGraph V) :
    strictCoreDigraph (toSymmetricDigraph V G) = G :=
  G.toSimpleGraphStrict_toDigraph

/-- The strict symmetric core is a subgraph of the inclusive symmetrization. -/
theorem strictCoreDigraph_le_symmetrizeDigraph (D : Digraph V) :
    strictCoreDigraph D ≤ symmetrizeDigraph D :=
  D.toSimpleGraphStrict_subgraph_toSimpleGraphInclusive

/-- `strictCoreDigraph` commutes with vertex-set induction (`Digraph.induce`). -/
theorem strictCoreDigraph_induce (D : Digraph V) (S : Set V) :
    strictCoreDigraph (D.induce S) = (strictCoreDigraph D).induce S := by
  ext u v
  simp [Digraph.induce_adj, Subtype.ext_iff]

/-- **Galois adjunction on loopless digraphs**: underlying symmetrization is left adjoint to the
symmetric biorientation embedding `toLooplessSymmetricDigraph V`. -/
theorem digraphSymmetrize_galoisConnection (V : Type u) :
    GaloisConnection
      (fun D : {D : Digraph V // D.IsLoopless} ↦ symmetrizeDigraph D.1)
      (toLooplessSymmetricDigraph V) := by
  intro ⟨D, hD⟩ G
  dsimp only
  rw [symmetrizeDigraph_def, Digraph.toSimpleGraphInclusive_le_iff,
    Digraph.isLoopless_iff_loopless_eq.mp hD]
  rfl

/-- `symmetrizeDigraph` and `toLooplessSymmetricDigraph V` form a `GaloisInsertion` on loopless
digraphs. -/
def digraphSymmetrizeGaloisInsertion (V : Type u) :
    GaloisInsertion
      (fun D : {D : Digraph V // D.IsLoopless} ↦ symmetrizeDigraph D.1)
      (toLooplessSymmetricDigraph V) where
  choice D _ := symmetrizeDigraph D.1
  gc := digraphSymmetrize_galoisConnection V
  le_l_u G := (symmetrizeDigraph_toSymmetricDigraph G).ge
  choice_eq _ _ := rfl

/-- **Global Galois adjunction on all digraphs**: `symmetrizeDigraph` is left adjoint to the
reflexive biorientation `toReflexiveDigraph V`. -/
theorem digraphSymmetrize_reflexive_galoisConnection (V : Type u) :
    GaloisConnection (symmetrizeDigraph (V := V)) (toReflexiveDigraph V) := by
  intro D G
  constructor
  · intro h u v huv
    by_cases hne : u = v
    · exact .inr hne
    · exact .inl (h ((symmetrizeDigraph_adj D u v).mpr ⟨hne, .inl huv⟩))
  · intro h u v huv
    rcases (symmetrizeDigraph_adj D u v).mp huv with ⟨hne, hdir | hrev⟩
    · exact ((toReflexiveDigraph_adj G u v).mp (h hdir)).resolve_right hne
    · exact (((toReflexiveDigraph_adj G v u).mp (h hrev)).resolve_right hne.symm).symm

/-- `symmetrizeDigraph` and `toReflexiveDigraph V` form a `GaloisInsertion` on `Digraph V`. -/
def digraphSymmetrizeReflexiveGaloisInsertion (V : Type u) :
    GaloisInsertion (symmetrizeDigraph (V := V)) (toReflexiveDigraph V) where
  choice D _ := symmetrizeDigraph D
  gc := digraphSymmetrize_reflexive_galoisConnection V
  le_l_u G := (symmetrizeDigraph_toReflexiveDigraph G).ge
  choice_eq _ _ := rfl

/-- **Global right Galois adjunction**: `toSymmetricDigraph V` is left adjoint to the strict
symmetric core `strictCoreDigraph`. -/
theorem toSymmetricDigraph_strictCore_galoisConnection (V : Type u) :
    GaloisConnection (toSymmetricDigraph V) (strictCoreDigraph (V := V)) :=
  fun _ _ ↦ Digraph.toDigraph_le_iff

/-- `toSymmetricDigraph V` and `strictCoreDigraph` form a `GaloisCoinsertion`. -/
def toSymmetricDigraphStrictCoreGaloisCoinsertion (V : Type u) :
    GaloisCoinsertion (toSymmetricDigraph V) (strictCoreDigraph (V := V)) where
  choice D _ := strictCoreDigraph D
  gc := toSymmetricDigraph_strictCore_galoisConnection V
  u_l_le G := (strictCoreDigraph_toSymmetricDigraph G).le
  choice_eq _ _ := rfl

/-- Right half of the adjoint triple `symmetrizeDigraph ⊣ toLooplessSymmetricDigraph ⊣
strictCoreDigraph` on loopless digraphs. -/
theorem loopless_toSymmetricDigraph_strictCore_galoisConnection (V : Type u) :
    GaloisConnection
      (toLooplessSymmetricDigraph V)
      (fun D : {D : Digraph V // D.IsLoopless} ↦ strictCoreDigraph D.1) :=
  fun _ _ ↦ Digraph.toDigraph_le_iff

end BiorientationAndAdjunctions

/-! ### Digraphs, Thin Quivers, and `TauCeti.Quiver` Compatibility -/

section QuiverBridge

variable {V : Type u}

/-- A `Type 0`-valued quiver `Q` on `V` is proposition-valued (`IsPropQuiver`) if every hom type
is canonically the `PLift` of its nonemptiness proposition. -/
def IsPropQuiver (Q : Quiver.{0} V) : Prop :=
  ∀ u v : V, Q.Hom u v = PLift (Nonempty (Q.Hom u v))

/-- Definitional unfolding of `IsPropQuiver`. -/
theorem isPropQuiver_def (Q : Quiver.{0} V) :
    IsPropQuiver Q = ∀ u v : V, Q.Hom u v = PLift (Nonempty (Q.Hom u v)) := by rfl

/-- Characterization of `IsPropQuiver`. -/
@[simp, grind =]
theorem isPropQuiver_iff {Q : Quiver.{0} V} :
    IsPropQuiver Q ↔ ∀ u v : V, Q.Hom u v = PLift (Nonempty (Q.Hom u v)) := by rfl

/-- Every proposition-valued quiver is thin (every hom type is a subsingleton). -/
theorem isThin_of_isPropQuiver {Q : Quiver.{0} V} (hQ : IsPropQuiver Q) :
    @Quiver.IsThin V Q := by
  intro u v
  rw [hQ u v]
  infer_instance

/-- The digraph underlying an arbitrary quiver `V`: an arc `(u, v)` exists iff `Nonempty (u ⟶ v)`.
-/
def quiverToDigraph (V : Type u) [Quiver.{v} V] : Digraph V where
  Adj u v := Nonempty (u ⟶ v)

/-- Definitional unfolding of `quiverToDigraph`. -/
theorem quiverToDigraph_def (V : Type u) [Quiver.{v} V] :
    quiverToDigraph V = ⟨fun u v ↦ Nonempty (u ⟶ v)⟩ := by rfl

/-- Adjacency in `quiverToDigraph V` is existence of a quiver arrow. -/
@[simp, grind =]
theorem quiverToDigraph_adj (V : Type u) [Quiver.{v} V] (u v : V) :
    (quiverToDigraph V).Adj u v ↔ Nonempty (u ⟶ v) := by rfl

/-- Canonical bijection between digraphs on `V` and `PLift`-valued quivers on `V`, sending `D`
to the quiver with hom types `D.AdjHom u v = PLift (D.Adj u v)`. -/
def digraphToPropQuiverEquiv (V : Type u) :
    Digraph V ≃ {Q : Quiver.{0} V // IsPropQuiver Q} where
  toFun D :=
    ⟨⟨D.AdjHom⟩, fun u v ↦ congrArg PLift (propext D.nonempty_adjHom_iff).symm⟩
  invFun Q := @quiverToDigraph V Q.1
  left_inv D := by
    ext u v
    exact D.nonempty_adjHom_iff
  right_inv Q := by
    apply Subtype.ext
    rcases Q with ⟨⟨hom⟩, hq⟩
    dsimp only [quiverToDigraph]
    congr 1
    funext u v
    exact (hq u v).symm

/-- The hom type of `digraphToPropQuiverEquiv V D` is `PLift (D.Adj u v)`. -/
theorem digraphToPropQuiverEquiv_hom (D : Digraph V) (u v : V) :
    (digraphToPropQuiverEquiv V D).1.Hom u v = PLift (D.Adj u v) := by rfl

/-- Adjacency of `(digraphToPropQuiverEquiv V).symm Q` is arrow existence in `Q`. -/
@[simp, grind =]
theorem digraphToPropQuiverEquiv_symm_adj
    (Q : {Q : Quiver.{0} V // IsPropQuiver Q}) (u v : V) :
    ((digraphToPropQuiverEquiv V).symm Q).Adj u v ↔ Nonempty (Q.1.Hom u v) := by rfl

/-- The inverse of `digraphToPropQuiverEquiv V` is `quiverToDigraph`. -/
theorem digraphToPropQuiverEquiv_symm_eq_quiverToDigraph
    (Q : {Q : Quiver.{0} V // IsPropQuiver Q}) :
    (digraphToPropQuiverEquiv V).symm Q = @quiverToDigraph V Q.1 := by rfl

/-- For any thin quiver `V` (at any hom universe), each hom type `u ⟶ v` is canonically
equivalent to `PLift ((quiverToDigraph V).Adj u v)`. -/
noncomputable def thinQuiverHomEquiv [Quiver.{v} V] [Quiver.IsThin V] (u v : V) :
    (u ⟶ v) ≃ PLift ((quiverToDigraph V).Adj u v) where
  toFun f := ⟨⟨f⟩⟩
  invFun h := Classical.choice h.down
  left_inv f := Subsingleton.elim _ f
  right_inv h := Subsingleton.elim _ h

/-- Symmetrizing the digraph of a quiver yields `TauCeti.Quiver.underlyingGraph V`. -/
theorem symmetrizeDigraph_quiverToDigraph (V : Type u) [Quiver.{v} V] :
    symmetrizeDigraph (quiverToDigraph V) = TauCeti.Quiver.underlyingGraph V := by
  ext u v
  simp [TauCeti.Quiver.underlyingGraph_adj]

/-- Taking `TauCeti.Quiver.underlyingGraph` of the proposition-valued quiver of `D` yields
`symmetrizeDigraph D`. -/
theorem underlyingGraph_digraphToPropQuiver (D : Digraph V) :
    @TauCeti.Quiver.underlyingGraph V (digraphToPropQuiverEquiv V D).1 = symmetrizeDigraph D :=
  D.underlyingGraph_adjHom

/-- Passing to the symmetrified quiver `Quiver.Symmetrify V` corresponds to forming `D ⊔ D.reverse`
on the underlying digraph. -/
theorem quiverToDigraph_symmetrify (V : Type u) [Quiver.{v} V] (u v : V) :
    (quiverToDigraph (Quiver.Symmetrify V)).Adj
        (Quiver.Symmetrify.of.obj u) (Quiver.Symmetrify.of.obj v) ↔
      (quiverToDigraph V ⊔ (quiverToDigraph V).reverse).Adj u v := by
  rw [quiverToDigraph_adj, Digraph.sup_adj, Digraph.reverse_adj,
    quiverToDigraph_adj, quiverToDigraph_adj]
  exact nonempty_sum

/-- Symmetrifying a quiver leaves adjacency in its underlying simple graph unchanged. -/
theorem underlyingGraph_symmetrify_adj (V : Type u) [Quiver.{v} V] (u v : V) :
    (TauCeti.Quiver.underlyingGraph (Quiver.Symmetrify V)).Adj
        (Quiver.Symmetrify.of.obj u) (Quiver.Symmetrify.of.obj v) ↔
      (TauCeti.Quiver.underlyingGraph V).Adj u v := by
  rw [← symmetrizeDigraph_quiverToDigraph (Quiver.Symmetrify V),
    ← symmetrizeDigraph_quiverToDigraph V, symmetrizeDigraph_adj, symmetrizeDigraph_adj,
    quiverToDigraph_symmetrify V u v, quiverToDigraph_symmetrify V v u,
    Digraph.sup_adj, Digraph.sup_adj, Digraph.reverse_adj, Digraph.reverse_adj]
  have hne : Quiver.Symmetrify.of.obj u ≠ Quiver.Symmetrify.of.obj v ↔ u ≠ v := Iff.rfl
  rw [hne]
  tauto

/-- A quiver admitting arrow reversal (`Quiver.HasReverse`) has a symmetric underlying digraph. -/
theorem isSymmetric_quiverToDigraph_of_hasReverse (V : Type u) [Quiver.{v} V]
    [Quiver.HasReverse V] :
    (quiverToDigraph V).IsSymmetric := by
  intro u v ⟨f⟩
  exact ⟨Quiver.reverse f⟩

/-- Any symmetric digraph `D` equips its proposition-valued quiver with an involutive arrow
reversal (`Quiver.HasInvolutiveReverse`). -/
@[instance_reducible]
noncomputable def hasInvolutiveReverseOfIsSymmetric {D : Digraph V} (hD : D.IsSymmetric) :
    @Quiver.HasInvolutiveReverse V (digraphToPropQuiverEquiv V D).1 :=
  @Quiver.HasInvolutiveReverse.mk V (digraphToPropQuiverEquiv V D).1
    (@Quiver.HasReverse.mk V (digraphToPropQuiverEquiv V D).1
      (fun {a b} f ↦
        cast (digraphToPropQuiverEquiv_hom D b a).symm
          ⟨hD (cast (digraphToPropQuiverEquiv_hom D a b) f).down⟩))
    (fun {a b} f ↦
      @Subsingleton.elim _ (isThin_of_isPropQuiver (digraphToPropQuiverEquiv V D).2 a b) _ f)

/-- Path reversal in the quiver of a symmetric digraph preserves path length (bridging
`TauCeti.Combinatorics.Quiver.Symmetric`). -/
theorem path_length_reverse_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric) {a b : V}
    (p : @Quiver.Path V (digraphToPropQuiverEquiv V D).1 a b) :
    @Quiver.Path.length V (digraphToPropQuiverEquiv V D).1 b a
      (@Quiver.Path.reverse V (digraphToPropQuiverEquiv V D).1
        (hasInvolutiveReverseOfIsSymmetric hD).toHasReverse a b p) =
      @Quiver.Path.length V (digraphToPropQuiverEquiv V D).1 a b p :=
  @Quiver.Path.length_reverse V (digraphToPropQuiverEquiv V D).1
    (hasInvolutiveReverseOfIsSymmetric hD).toHasReverse a b p

end QuiverBridge

/-! ### Graph Orientations, Arc Counts, and Degree Decompositions -/

section Orientations

variable {V : Type u}

/-- Characterization of `Digraph.IsOrientationOf` in terms of `symmetrizeDigraph`: `D` is an
orientation of `G` iff `D` is asymmetric (`IsOriented`) and `symmetrizeDigraph D = G`. -/
theorem isOrientationOf_iff {D : Digraph V} {G : SimpleGraph V} :
    D.IsOrientationOf G ↔ D.IsOriented ∧ symmetrizeDigraph D = G :=
  Digraph.isOrientationOf_iff

/-- Characterization of `Digraph.IsOrientationOf` via disjointness from `D.reverse` and union
with `D.reverse` equaling `toSymmetricDigraph V G`. -/
theorem isOrientationOf_iff_disjoint_and_sup {D : Digraph V} {G : SimpleGraph V} :
    D.IsOrientationOf G ↔ D ⊓ D.reverse = ⊥ ∧ D ⊔ D.reverse = toSymmetricDigraph V G :=
  Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse

/-- An orientation of a finite simple graph has the same number of arcs as undirected edges. -/
theorem isOrientationOf_arcCount_eq_card_edgeFinset [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : D.IsOrientationOf G) :
    D.arcCount = G.edgeFinset.card :=
  h.arcCount_eq_card_edgeFinset

/-- For any orientation `D` of a finite simple graph `G`, the in-degree plus out-degree of every
vertex `v` equals its undirected degree `G.degree v`. -/
theorem isOrientationOf_inDegree_add_outDegree [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : D.IsOrientationOf G) (v : V) :
    D.inDegree v + D.outDegree v = G.degree v := by
  rw [Nat.add_comm]
  exact h.outDegree_add_inDegree v

end Orientations

/-! ### Oriented Vertex-Edge Incidence Matrix and Laplacian Factorization (`B * Bᵀ = L`) -/

section OrientedIncidence

variable {V : Type u} {R : Type*}

/-- The oriented vertex-edge incidence matrix `B : Matrix V G.edgeSet R` associated to a digraph
`D` and simple graph `G`: for each edge `e` of `G` oriented from `u` to `v` in `D`, `B v e = 1`,
`B u e = -1`, and `B w e = 0` for all `w ∉ e`. -/
noncomputable def orientedIncidence (D : Digraph V) (G : SimpleGraph V)
    (R : Type*) [Ring R] : Matrix V G.edgeSet R := by
  classical
  exact Matrix.of fun w e ↦
    if ∃ u : V, s(u, w) = (e : Sym2 V) ∧ D.Adj u w then (1 : R)
    else if ∃ v : V, s(w, v) = (e : Sym2 V) ∧ D.Adj w v then (-1 : R)
    else 0

/-- Definitional formula for `orientedIncidence` at entry `(w, e)`. -/
theorem orientedIncidence_def (D : Digraph V) (G : SimpleGraph V) (R : Type*) [Ring R]
    (w : V) (e : G.edgeSet) :
    orientedIncidence D G R w e =
      by
        classical
        exact if ∃ u : V, s(u, w) = (e : Sym2 V) ∧ D.Adj u w then (1 : R)
          else if ∃ v : V, s(w, v) = (e : Sym2 V) ∧ D.Adj w v then (-1 : R)
          else 0 := by rfl

/-- Private helper: a `Sym2 V` element containing two distinct vertices `a ≠ b` equals `s(a, b)`. -/
private theorem sym2_eq_of_mem_of_mem {a b : V} {e : Sym2 V} (hab : a ≠ b)
    (ha : a ∈ e) (hb : b ∈ e) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact (hab rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hab rfl).elim

/-- If `w` is not incident to edge `e`, the `(w, e)` entry of `orientedIncidence` is `0`. -/
theorem orientedIncidence_apply_of_notMem {D : Digraph V} {G : SimpleGraph V} [Ring R]
    {w : V} {e : G.edgeSet} (hw : w ∉ (e : Sym2 V)) :
    orientedIncidence D G R w e = 0 := by
  classical
  have h1 : ¬ ∃ u : V, s(u, w) = (e : Sym2 V) ∧ D.Adj u w := by
    rintro ⟨u, hu, _⟩
    exact hw (hu ▸ Sym2.mem_mk_right u w)
  have h2 : ¬ ∃ v : V, s(w, v) = (e : Sym2 V) ∧ D.Adj w v := by
    rintro ⟨v, hv, _⟩
    exact hw (hv ▸ Sym2.mem_mk_left w v)
  rw [orientedIncidence_def]
  split_ifs
  rfl

/-- On an arc `u → v` of an orientation `D` of `G`, the oriented incidence matrix takes value `1`
at the head `v` and `-1` at the tail `u`. -/
theorem orientedIncidence_apply_of_adj {D : Digraph V} {G : SimpleGraph V} [Ring R]
    (h : D.IsOrientationOf G) {u v : V} (huv : D.Adj u v) :
    orientedIncidence D G R v ⟨s(u, v), G.mem_edgeSet.mpr (h.adj_of_adj huv)⟩ = 1 ∧
      orientedIncidence D G R u ⟨s(u, v), G.mem_edgeSet.mpr (h.adj_of_adj huv)⟩ = -1 := by
  classical
  have hne : u ≠ v := h.isLoopless.ne_of_adj huv
  constructor
  · have hv : ∃ x : V, s(x, v) = (⟨s(u, v), G.mem_edgeSet.mpr (h.adj_of_adj huv)⟩ : G.edgeSet) ∧
        D.Adj x v := ⟨u, rfl, huv⟩
    rw [orientedIncidence_def, ite_eq_left_of_eq_true _ _ (eq_true hv)]
  · have hno : ¬ ∃ x : V,
        s(x, u) = (⟨s(u, v), G.mem_edgeSet.mpr (h.adj_of_adj huv)⟩ : G.edgeSet) ∧ D.Adj x u := by
      rintro ⟨x, hx, hxu⟩
      have hxv : x = v := by
        rcases Sym2.eq_iff.mp hx with ⟨_, hvu⟩ | ⟨hxu', _⟩
        · exact (hne hvu).elim
        · exact hxu'
      subst hxv
      exact h.isOriented.not_adj_symm huv hxu
    have hu : ∃ y : V,
        s(u, y) = (⟨s(u, v), G.mem_edgeSet.mpr (h.adj_of_adj huv)⟩ : G.edgeSet) ∧ D.Adj u y :=
      ⟨v, rfl, huv⟩
    rw [orientedIncidence_def, ite_eq_right_of_eq_false _ _ (eq_false hno),
      ite_eq_left_of_eq_true _ _ (eq_true hu)]

/-- For an orientation `D` of `G`, `Bᵀ *ᵥ x` evaluates on an oriented arc `u → v` to the
discrete gradient `x v - x u`. -/
theorem orientedIncidence_transpose_mulVec_apply [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    [Ring R] (h : D.IsOrientationOf G) (x : V → R) {u v : V} (huv : D.Adj u v) :
    ((orientedIncidence D G R)ᵀ *ᵥ x) ⟨s(u, v), G.mem_edgeSet.mpr (h.adj_of_adj huv)⟩ =
      x v - x u := by
  classical
  set e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr (h.adj_of_adj huv)⟩
  have hne : u ≠ v := h.isLoopless.ne_of_adj huv
  have hvals := orientedIncidence_apply_of_adj (R := R) h huv
  rw [mulVec, dotProduct]
  have hsum :
      ∑ w : V, (orientedIncidence D G R)ᵀ e w * x w =
        ∑ w ∈ ({v, u} : Finset V), (orientedIncidence D G R)ᵀ e w * x w := by
    refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun w hw ↦ ?_)
      (fun _ _ ↦ rfl)).symm
    have hw' : w ∉ ({v, u} : Finset V) := (Finset.mem_sdiff.mp hw).2
    have hwnot : w ∉ (e : Sym2 V) := by
      simp only [e, Sym2.mem_iff, not_or]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
      exact ⟨hw'.2, hw'.1⟩
    simp [orientedIncidence_apply_of_notMem hwnot]
  rw [hsum, Finset.sum_pair hne.symm, transpose_apply, transpose_apply, hvals.1, hvals.2]
  simp [sub_eq_add_neg]

/-- Every column of `orientedIncidence D G R` sums to `0` when `D` is an orientation of `G`. -/
theorem sum_orientedIncidence_col [Fintype V] {D : Digraph V} {G : SimpleGraph V} [Ring R]
    (h : D.IsOrientationOf G) (e : G.edgeSet) :
    ∑ w : V, orientedIncidence D G R w e = 0 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huvG : G.Adj u v := G.mem_edgeSet.mp he
    rcases h.adj_or_adj_of_adj huvG with huv | hvu
    · have hmul := orientedIncidence_transpose_mulVec_apply (R := R) h (fun _ ↦ (1 : R)) huv
      simpa [mulVec, dotProduct] using hmul
    · have heq : (⟨s(u, v), he⟩ : G.edgeSet) = ⟨s(v, u), G.mem_edgeSet.mpr huvG.symm⟩ := by
        apply Subtype.ext; exact Sym2.eq_swap
      rw [heq]
      have hmul := orientedIncidence_transpose_mulVec_apply (R := R) h (fun _ ↦ (1 : R)) hvu
      simpa [mulVec, dotProduct] using hmul

/-- Helper: for any orientation `D` of `G` and any vertex `x` and edge `e`, the squared incidence
entry `(B x e) * (B x e)` equals `1` if `x ∈ e` and `0` otherwise. -/
private theorem orientedIncidence_sq_eq_ite {D : Digraph V} {G : SimpleGraph V} [Ring R]
    (h : D.IsOrientationOf G) (x : V) (e : G.edgeSet) [Decidable (x ∈ (e : Sym2 V))] :
    orientedIncidence D G R x e * orientedIncidence D G R x e =
      if x ∈ (e : Sym2 V) then (1 : R) else 0 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huvG : G.Adj u v := G.mem_edgeSet.mp he
    by_cases hx : x ∈ s(u, v)
    · simp only [hx, ite_true]
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · rcases h.adj_or_adj_of_adj huvG with huv | hvu
        · rw [(orientedIncidence_apply_of_adj (R := R) h huv).2]; simp
        · have heq : (⟨s(x, v), he⟩ : G.edgeSet) = ⟨s(v, x), G.mem_edgeSet.mpr huvG.symm⟩ := by
            apply Subtype.ext; exact Sym2.eq_swap
          rw [heq, (orientedIncidence_apply_of_adj (R := R) h hvu).1]; simp
      · rcases h.adj_or_adj_of_adj huvG with huv | hvu
        · rw [(orientedIncidence_apply_of_adj (R := R) h huv).1]; simp
        · have heq : (⟨s(u, x), he⟩ : G.edgeSet) = ⟨s(x, u), G.mem_edgeSet.mpr huvG.symm⟩ := by
            apply Subtype.ext; exact Sym2.eq_swap
          rw [heq, (orientedIncidence_apply_of_adj (R := R) h hvu).2]; simp
    · simp only [hx, ite_false]
      rw [orientedIncidence_apply_of_notMem hx, zero_mul]

/-- **Oriented incidence factorization of the combinatorial Laplacian**: for any orientation `D` of
a finite simple graph `G` and any commutative ring `R`,
`orientedIncidence D G R * (orientedIncidence D G R)ᵀ = G.lapMatrix R`. -/
theorem orientedIncidence_mul_transpose_eq_lapMatrix [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    (R : Type*) [CommRing R] (h : D.IsOrientationOf G) :
    orientedIncidence D G R * (orientedIncidence D G R)ᵀ = G.lapMatrix R := by
  classical
  ext x y
  rw [Matrix.mul_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  simp only [transpose_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true, SimpleGraph.irrefl, ite_false, sub_zero]
    calc
      ∑ e : G.edgeSet, orientedIncidence D G R x e * orientedIncidence D G R x e
          = ∑ e : G.edgeSet, if x ∈ (e : Sym2 V) then (1 : R) else 0 := by
            refine Finset.sum_congr rfl fun e _ ↦ orientedIncidence_sq_eq_ite h x e
      _ = ∑ e ∈ G.edgeFinset, if x ∈ e then (1 : R) else 0 := by
            refine Finset.sum_bij (fun e _ ↦ (e : Sym2 V))
              (fun e _ ↦ G.mem_edgeFinset.mpr e.2)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun e he ↦ ⟨⟨e, G.mem_edgeFinset.mp he⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
      _ = ((G.incidenceFinset x).card : R) := by
            rw [Finset.sum_boole]
            congr 2
            ext e
            simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, and_comm]
      _ = (G.degree x : R) := by rw [G.card_incidenceFinset_eq_degree]
  · simp only [hxy, ite_false, zero_sub]
    by_cases hadj : G.Adj x y
    · simp only [hadj, ite_true]
      set e₀ : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
      have hsingle :
          ∑ e : G.edgeSet, orientedIncidence D G R x e * orientedIncidence D G R y e =
            orientedIncidence D G R x e₀ * orientedIncidence D G R y e₀ := by
        refine Finset.sum_eq_single e₀ (fun e _ he ↦ ?_)
          (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)
        by_cases hx : x ∈ (e : Sym2 V)
        · by_cases hy : y ∈ (e : Sym2 V)
          · exfalso
            apply he
            apply Subtype.ext
            exact sym2_eq_of_mem_of_mem hxy hx hy
          · rw [orientedIncidence_apply_of_notMem hy, mul_zero]
        · rw [orientedIncidence_apply_of_notMem hx, zero_mul]
      rw [hsingle]
      rcases h.adj_or_adj_of_adj hadj with hdir | hrev
      · have hvals := orientedIncidence_apply_of_adj (R := R) h hdir
        rw [show e₀ = ⟨s(x, y), G.mem_edgeSet.mpr (h.adj_of_adj hdir)⟩ from rfl, hvals.2, hvals.1]
        ring
      · have heq : e₀ = ⟨s(y, x), G.mem_edgeSet.mpr (h.adj_of_adj hrev)⟩ := by
          apply Subtype.ext; exact Sym2.eq_swap
        have hvals := orientedIncidence_apply_of_adj (R := R) h hrev
        rw [heq, hvals.1, hvals.2]
        ring
    · simp only [hadj, ite_false, neg_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hx : x ∈ (e : Sym2 V)
      · by_cases hy : y ∈ (e : Sym2 V)
        · exfalso
          have heq : (e : Sym2 V) = s(x, y) := sym2_eq_of_mem_of_mem hxy hx hy
          exact hadj (G.mem_edgeSet.mp (heq ▸ e.2))
        · rw [orientedIncidence_apply_of_notMem hy, mul_zero]
      · rw [orientedIncidence_apply_of_notMem hx, zero_mul]

end OrientedIncidence

/-! ### Unoriented Vertex-Edge Incidence Matrix and Line Graph Identities -/

section UnorientedIncidence

variable {V : Type u} {R : Type*}

/-- The unoriented vertex-edge incidence matrix `N : Matrix V G.edgeSet R` of a simple graph `G`,
with entry `(v, e)` equal to `1` if `v ∈ e` and `0` otherwise. -/
def edgeIncidence (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [DecidableEq V] :
    Matrix V G.edgeSet R :=
  Matrix.of fun v (e : G.edgeSet) ↦ if v ∈ (e : Sym2 V) then (1 : R) else 0

/-- Definitional formula for `edgeIncidence`. -/
theorem edgeIncidence_def (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [DecidableEq V] :
    edgeIncidence G R =
      Matrix.of fun v (e : G.edgeSet) ↦ if v ∈ (e : Sym2 V) then (1 : R) else 0 := by rfl

/-- Entry formula for `edgeIncidence`. -/
@[simp, grind =]
theorem edgeIncidence_apply (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [DecidableEq V]
    (v : V) (e : G.edgeSet) :
    edgeIncidence G R v e = if v ∈ (e : Sym2 V) then (1 : R) else 0 := by rfl

/-- `edgeIncidence G R` is the column restriction of Mathlib's `SimpleGraph.incMatrix G R` to
`G.edgeSet`. -/
theorem edgeIncidence_eq_submatrix_incMatrix (G : SimpleGraph V) (R : Type*) [Zero R] [One R]
    [DecidableEq V] [DecidableRel G.Adj] :
    edgeIncidence G R = (G.incMatrix R).submatrix id Subtype.val := by
  ext v e
  simp only [edgeIncidence_apply, submatrix_apply, id_eq, SimpleGraph.incMatrix_apply']
  have hiff : (e : Sym2 V) ∈ G.incidenceSet v ↔ v ∈ (e : Sym2 V) := by
    simp [SimpleGraph.incidenceSet, e.2]
  simp [hiff]

/-- **Unoriented incidence identity for the line graph** (over any semiring `R`):
`Nᵀ * N = A(L(G)) + 2 I`. -/
theorem edgeIncidence_transpose_mul_eq_lineGraph_adjMatrix_add_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.lineGraph.Adj] (R : Type*) [Semiring R] :
    (edgeIncidence G R)ᵀ * edgeIncidence G R =
      G.lineGraph.adjMatrix R + (2 : R) • (1 : Matrix G.edgeSet G.edgeSet R) := by
  ext e₁ e₂
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply]
  simp only [transpose_apply, edgeIncidence_apply]
  by_cases heq : e₁ = e₂
  · subst heq
    simp only [SimpleGraph.irrefl, ite_false, ite_true, zero_add, smul_eq_mul, mul_one]
    rcases e₁ with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := (G.mem_edgeSet.mp he).ne
      calc
        ∑ w : V, (if w ∈ s(u, v) then (1 : R) else 0) * (if w ∈ s(u, v) then 1 else 0)
            = ∑ w : V, if w ∈ s(u, v) then (1 : R) else 0 := by
              refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
        _ = ∑ w ∈ ({u, v} : Finset V), if w ∈ s(u, v) then (1 : R) else 0 := by
              refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun w hw ↦ ?_)
                (fun _ _ ↦ rfl)).symm
              have hw' : w ∉ ({u, v} : Finset V) := (Finset.mem_sdiff.mp hw).2
              have hwnot : w ∉ s(u, v) := by
                simp only [Sym2.mem_iff, not_or]
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
                exact hw'
              simp [hwnot]
        _ = 2 := by
              rw [Finset.sum_pair hne]
              simp [one_add_one_eq_two]
  · simp only [heq, ite_false, smul_zero, add_zero]
    by_cases hadj : G.lineGraph.Adj e₁ e₂
    · simp only [hadj, ite_true]
      obtain ⟨_, v₀, hv₁, hv₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
      refine (Finset.sum_eq_single v₀ (fun w _ hne ↦ ?_)
        (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)).trans ?_
      · by_cases hw₁ : w ∈ (e₁ : Sym2 V)
        · by_cases hw₂ : w ∈ (e₂ : Sym2 V)
          · exfalso
            apply heq
            apply Subtype.ext
            have h1 : (e₁ : Sym2 V) = s(w, v₀) := sym2_eq_of_mem_of_mem hne hw₁ hv₁
            have h2 : (e₂ : Sym2 V) = s(w, v₀) := sym2_eq_of_mem_of_mem hne hw₂ hv₂
            exact h1.trans h2.symm
          · simp [hw₂]
        · simp [hw₁]
      · simp [hv₁, hv₂]
    · simp only [hadj, ite_false]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hw₁ : w ∈ (e₁ : Sym2 V)
      · by_cases hw₂ : w ∈ (e₂ : Sym2 V)
        · exfalso
          exact hadj (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨heq, w, hw₁, hw₂⟩)
        · simp [hw₂]
      · simp [hw₁]

/-- **Line-graph adjacency matrix from unoriented vertex-edge incidence** (over any ring `R`):
`A(L(G)) = Nᵀ * N - 2 I`. -/
theorem lineGraph_adjMatrix_eq_incidence [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.lineGraph.Adj] (R : Type*) [Ring R] :
    G.lineGraph.adjMatrix R =
      (edgeIncidence G R)ᵀ * edgeIncidence G R - (2 : R) • (1 : Matrix G.edgeSet G.edgeSet R) := by
  rw [edgeIncidence_transpose_mul_eq_lineGraph_adjMatrix_add_two G R, add_sub_cancel_right]

/-- **Signless Laplacian factorization** (over any semiring `R`):
`N * Nᵀ = D + A`, where `N = edgeIncidence G R`. -/
theorem edgeIncidence_mul_transpose_eq_degMatrix_add_adjMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (R : Type*) [Semiring R] :
    edgeIncidence G R * (edgeIncidence G R)ᵀ = G.degMatrix R + G.adjMatrix R := by
  classical
  ext u v
  rw [Matrix.mul_apply, Matrix.add_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  simp only [transpose_apply, edgeIncidence_apply]
  by_cases huv : u = v
  · subst huv
    simp only [ite_true, SimpleGraph.irrefl, ite_false, add_zero]
    calc
      ∑ e : G.edgeSet, (if u ∈ (e : Sym2 V) then (1 : R) else 0) *
            (if u ∈ (e : Sym2 V) then 1 else 0)
          = ∑ e : G.edgeSet, if u ∈ (e : Sym2 V) then (1 : R) else 0 := by
            refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
      _ = ∑ e ∈ G.edgeFinset, if u ∈ e then (1 : R) else 0 := by
            refine Finset.sum_bij (fun e _ ↦ (e : Sym2 V))
              (fun e _ ↦ G.mem_edgeFinset.mpr e.2)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun e he ↦ ⟨⟨e, G.mem_edgeFinset.mp he⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
      _ = ((G.incidenceFinset u).card : R) := by
            rw [Finset.sum_boole]
            congr 2
            ext e
            simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, and_comm]
      _ = (G.degree u : R) := by rw [G.card_incidenceFinset_eq_degree]
  · simp only [huv, ite_false, zero_add]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ite_true]
      set e₀ : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
      refine (Finset.sum_eq_single e₀ (fun e _ he ↦ ?_)
        (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)).trans ?_
      · by_cases hu : u ∈ (e : Sym2 V)
        · by_cases hv : v ∈ (e : Sym2 V)
          · exfalso
            apply he
            apply Subtype.ext
            exact sym2_eq_of_mem_of_mem huv hu hv
          · simp [hv]
        · simp [hu]
      · simp [e₀]
    · simp only [hadj, ite_false]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hu : u ∈ (e : Sym2 V)
      · by_cases hv : v ∈ (e : Sym2 V)
        · exfalso
          have heq : (e : Sym2 V) = s(u, v) := sym2_eq_of_mem_of_mem huv hu hv
          exact hadj (G.mem_edgeSet.mp (heq ▸ e.2))
        · simp [hv]
      · simp [hu]

end UnorientedIncidence

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Non-degenerate witness on the complete graph `K₃` (`⊤ : SimpleGraph (Fin 3)`): the directed
3-cycle `0 → 1 → 2 → 0` is an orientation of `K₃` with `arcCount = 3`, induces a thin
`IsPropQuiver` whose `TauCeti.Quiver.underlyingGraph` equals `K₃`, satisfies
`orientedIncidence * orientedIncidenceᵀ = K₃.lapMatrix ℝ`, and satisfies both unoriented incidence
identities `Nᵀ * N = A(L(K₃)) + 2 I` and `N * Nᵀ = D + A`. -/
theorem witness_k3_orientation_and_incidence :
    let G : SimpleGraph (Fin 3) := ⊤
    let _ : DecidableRel G.lineGraph.Adj := Classical.decRel _
    ∃ D : Digraph (Fin 3),
      D.IsOrientationOf G ∧
      D.arcCount = 3 ∧
      IsPropQuiver (digraphToPropQuiverEquiv (Fin 3) D).1 ∧
      @TauCeti.Quiver.underlyingGraph (Fin 3) (digraphToPropQuiverEquiv (Fin 3) D).1 = G ∧
      orientedIncidence D G ℝ * (orientedIncidence D G ℝ)ᵀ = G.lapMatrix ℝ ∧
      (edgeIncidence G ℝ)ᵀ * edgeIncidence G ℝ = G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1 ∧
      edgeIncidence G ℝ * (edgeIncidence G ℝ)ᵀ = G.degMatrix ℝ + G.adjMatrix ℝ := by
  intro G _
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)⟩
  have hD : D.IsOrientationOf G := by
    rw [isOrientationOf_iff]
    refine ⟨?_, ?_⟩
    · intro u v huv hvu
      fin_cases u <;> fin_cases v <;> simp [D] at huv hvu
    · ext u v
      rw [symmetrizeDigraph_adj]
      fin_cases u <;> fin_cases v <;> simp [D, G]
  refine ⟨D, hD, ?_, (digraphToPropQuiverEquiv (Fin 3) D).2, ?_,
    orientedIncidence_mul_transpose_eq_lapMatrix ℝ hD,
    edgeIncidence_transpose_mul_eq_lineGraph_adjMatrix_add_two G ℝ,
    edgeIncidence_mul_transpose_eq_degMatrix_add_adjMatrix G ℝ⟩
  · rw [isOrientationOf_arcCount_eq_card_edgeFinset hD]
    decide
  · rw [underlyingGraph_digraphToPropQuiver, (isOrientationOf_iff.mp hD).2]

end Witnesses

end SimpleGraph.DigraphQuiverInterop

end
