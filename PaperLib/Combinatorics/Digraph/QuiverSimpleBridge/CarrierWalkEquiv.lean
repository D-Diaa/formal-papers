/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import PaperLib.Combinatorics.Digraph.ArcReversal

/-!
# Cross-Stack Digraph, Quiver, and SimpleGraph Carrier and Walk Bridges

This module bridges directed graphs (`Digraph V`), `Mathlib`'s `SimpleGraph V` and `Quiver V`,
`TauCeti`'s explicit arrow walks (`TauCeti.ArrowWalk`), and arc reversal (`Digraph.reverse`,
`Digraph.reverseArc`) through exact order equivalences, Galois adjunctions, and length- and
vertex-preserving walk bijections under standard Lean axioms.

## Main declarations

- **Symmetric loopless digraphs and `SimpleGraph` adjunctions**:
  - `Combinatorics.DigraphInterop.symmDigraphEquivSimpleGraph`: order isomorphism between loopless
    symmetric digraphs on `V` and `SimpleGraph V`.
  - `Combinatorics.DigraphInterop.biorientationStrictGaloisCoinsertion`,
    `Combinatorics.DigraphInterop.looplessSymmetrizationAdjunction`,
    `Combinatorics.DigraphInterop.looplessStrictGaloisCoinsertion`,
    `Combinatorics.DigraphInterop.loopless_adjoint_triple`: the Galois adjoint triple
    `toSimpleGraphInclusive ⊣ toDigraph ⊣ toSimpleGraphStrict` on loopless digraphs.
  - `Combinatorics.DigraphInterop.simpleGraphHomToDigraphHom`,
    `Combinatorics.DigraphInterop.digraphHomToInclusiveHom`,
    `Combinatorics.DigraphInterop.digraphHomToStrictHom`,
    `Combinatorics.DigraphInterop.digraphIsoEquivSimpleGraphIso`: functorial homomorphism and
    isomorphism bridges.
- **Digraph `ArrowWalk`, `Quiver.Path`, and `SimpleGraph.Walk` bijections**:
  - `Combinatorics.DigraphInterop.digraphQuiver`,
    `Combinatorics.DigraphInterop.digraphToQuiverWalkEquiv`,
    `Combinatorics.DigraphInterop.digraphToQuiverHom_walk_bijection`,
    `Combinatorics.DigraphInterop.digraphArrowWalkEquivQuiverPath`: canonical length-, vertex-,
    and composition-preserving bijections between `TauCeti.ArrowWalk D.AdjHom` and `Quiver.Path`.
  - `Combinatorics.DigraphInterop.simpleGraphWalkEquivArrowWalk`: canonical length-, support-,
    concatenation-, and path-preserving bijection between `G.Walk s t` and
    `TauCeti.ArrowWalk G.toDigraph.AdjHom s t`.
- **Arc-reversal involution and walk reversal duality**:
  - `Combinatorics.DigraphInterop.arrowWalkReverse`,
    `Combinatorics.DigraphInterop.arrowWalkReverseEquiv`,
    `Combinatorics.DigraphInterop.arcReversal_involution_walk_reverse`: involutive walk-reversal
    duality between `D` and `D.reverse`, preserving pathness, cyclicity, internal disjointness,
    avoiding reachability, and strong connectivity, and matching `SimpleGraph.Walk.reverse` on
    bidirected graphs.
  - `Combinatorics.DigraphInterop.arrowWalkMapReverseArc`,
    `Combinatorics.DigraphInterop.reverseArc_involution_and_walk_transport`: single-arc reversal
    walk transport on walks avoiding the reversed unordered pair.
- **Concrete finite witnesses**:
  - `Combinatorics.DigraphInterop.exists_fin_three_carrier_walk_bridge_witness`: non-vacuity
    witness on `Fin 3` verifying the order isomorphism, walk bijections, walk reversal, and
    single-arc reversal transport.
-/

public section

open Function Relation

namespace Combinatorics.DigraphInterop

/-! ### 1. Symmetric Loopless Digraphs, Simple Graphs, and Galois Adjunctions -/

section SymmDigraphSimpleGraph

variable {V W : Type*}

/-- Canonical order isomorphism from loopless symmetric digraphs on `V` to simple graphs on `V`,
sending a loopless symmetric digraph `D` to its underlying simple graph `D.toSimpleGraphInclusive`
and a simple graph `G` to its bidirected digraph `G.toDigraph`. -/
def symmDigraphEquivSimpleGraph (V : Type*) :
    {D : Digraph V // D.IsLoopless ∧ D.IsSymmetric} ≃o SimpleGraph V :=
  (Digraph.simpleGraphOrderIso V).symm

/-- Definitional unfolding of `symmDigraphEquivSimpleGraph`. -/
lemma symmDigraphEquivSimpleGraph_def (V : Type*) :
    symmDigraphEquivSimpleGraph V = (Digraph.simpleGraphOrderIso V).symm :=
  (rfl)

/-- Applying `symmDigraphEquivSimpleGraph V` extracts the inclusive underlying simple graph. -/
@[simp, grind =]
theorem symmDigraphEquivSimpleGraph_apply
    (D : {D : Digraph V // D.IsLoopless ∧ D.IsSymmetric}) :
    symmDigraphEquivSimpleGraph V D = D.1.toSimpleGraphInclusive :=
  (rfl)

/-- Applying `(symmDigraphEquivSimpleGraph V).symm` sends a simple graph `G` to its bidirected
digraph `G.toDigraph`. -/
@[simp, grind =]
theorem symmDigraphEquivSimpleGraph_symm_apply (G : SimpleGraph V) :
    ((symmDigraphEquivSimpleGraph V).symm G : Digraph V) = G.toDigraph :=
  (rfl)

/-- On loopless symmetric digraphs, the inclusive and strict underlying simple graphs agree. -/
theorem symmDigraphEquivSimpleGraph_strict_eq_inclusive
    (D : {D : Digraph V // D.IsLoopless ∧ D.IsSymmetric}) :
    D.1.toSimpleGraphStrict = symmDigraphEquivSimpleGraph V D := by
  ext u v
  simp only [symmDigraphEquivSimpleGraph_apply, Digraph.toSimpleGraphStrict,
    Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨hne, huv, _⟩ ↦ ⟨hne, .inl huv⟩,
    fun ⟨hne, h⟩ ↦ h.elim (fun huv ↦ ⟨hne, huv, D.2.2 huv⟩) (fun hvu ↦ ⟨hne, D.2.2 hvu, hvu⟩)⟩

/-- Adjacency in `symmDigraphEquivSimpleGraph V D` coincides directly with adjacency in `D.1`. -/
@[grind =]
theorem symmDigraphEquivSimpleGraph_adj
    (D : {D : Digraph V // D.IsLoopless ∧ D.IsSymmetric}) (u v : V) :
    (symmDigraphEquivSimpleGraph V D).Adj u v ↔ D.1.Adj u v := by
  simp only [symmDigraphEquivSimpleGraph_apply, Digraph.toSimpleGraphInclusive,
    SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id (fun hvu ↦ D.2.2 hvu),
    fun huv ↦ ⟨D.2.1.ne_of_adj huv, .inl huv⟩⟩

/-- Order-preservation equivalence for `symmDigraphEquivSimpleGraph`. -/
theorem symmDigraphEquivSimpleGraph_map_le_iff
    {D₁ D₂ : {D : Digraph V // D.IsLoopless ∧ D.IsSymmetric}} :
    symmDigraphEquivSimpleGraph V D₁ ≤ symmDigraphEquivSimpleGraph V D₂ ↔ D₁.1 ≤ D₂.1 :=
  (symmDigraphEquivSimpleGraph V).map_rel_iff

/-- Biorientation-to-strict-symmetrization Galois connection law: `G.toDigraph ≤ D` holds if and
only if `G ≤ D.toSimpleGraphStrict`. -/
theorem biorientation_le_iff_le_strict {G : SimpleGraph V} {D : Digraph V} :
    G.toDigraph ≤ D ↔ G ≤ D.toSimpleGraphStrict :=
  Digraph.toDigraph_le_iff

/-- Galois coinsertion embedding `SimpleGraph V` into `Digraph V` as left adjoint to
`Digraph.toSimpleGraphStrict`. -/
def biorientationStrictGaloisCoinsertion (V : Type*) :
    GaloisCoinsertion (SimpleGraph.toDigraph (V := V)) (Digraph.toSimpleGraphStrict (V := V)) :=
  Digraph.gciToDigraphStrict V

/-- Definitional unfolding of `biorientationStrictGaloisCoinsertion`. -/
lemma biorientationStrictGaloisCoinsertion_def (V : Type*) :
    biorientationStrictGaloisCoinsertion V = Digraph.gciToDigraphStrict V :=
  (rfl)

/-- Inclusive symmetrization adjunction law up to loopless truncation. -/
theorem inclusive_le_iff_loopless_le_biorientation {D : Digraph V} {G : SimpleGraph V} :
    D.toSimpleGraphInclusive ≤ G ↔ D.loopless ≤ G.toDigraph :=
  Digraph.toSimpleGraphInclusive_le_iff

/-- Galois insertion witnessing that inclusive symmetrization is left adjoint to biorientation on
loopless digraphs. -/
def looplessSymmetrizationAdjunction (V : Type*) :
    GaloisInsertion
      (fun D : {D : Digraph V // D.IsLoopless} ↦ D.1.toSimpleGraphInclusive)
      (fun G : SimpleGraph V ↦ ⟨G.toDigraph, G.isLoopless_toDigraph⟩) where
  choice D _ := D.1.toSimpleGraphInclusive
  gc D G := by
    change D.1.toSimpleGraphInclusive ≤ G ↔ D.1 ≤ G.toDigraph
    rw [Digraph.toSimpleGraphInclusive_le_iff, Digraph.isLoopless_iff_loopless_eq.mp D.2]
  le_l_u G := (SimpleGraph.toSimpleGraphInclusive_toDigraph G).ge
  choice_eq _ _ := rfl

/-- Definitional characterization of the Galois connection underlying
`looplessSymmetrizationAdjunction`. -/
theorem looplessSymmetrizationAdjunction_gc (D : {D : Digraph V // D.IsLoopless})
    (G : SimpleGraph V) :
    D.1.toSimpleGraphInclusive ≤ G ↔ D.1 ≤ G.toDigraph :=
  (looplessSymmetrizationAdjunction V).gc D G

/-- Galois coinsertion witnessing that biorientation is left adjoint to strict symmetrization on
loopless digraphs. -/
def looplessStrictGaloisCoinsertion (V : Type*) :
    GaloisCoinsertion
      (fun G : SimpleGraph V ↦ ⟨G.toDigraph, G.isLoopless_toDigraph⟩)
      (fun D : {D : Digraph V // D.IsLoopless} ↦ D.1.toSimpleGraphStrict) where
  choice D _ := D.1.toSimpleGraphStrict
  gc G D := by
    change G.toDigraph ≤ D.1 ↔ G ≤ D.1.toSimpleGraphStrict
    exact Digraph.toDigraph_le_iff
  u_l_le G := (SimpleGraph.toSimpleGraphStrict_toDigraph G).le
  choice_eq _ _ := rfl

/-- Adjoint triple on loopless digraphs: inclusive symmetrization is left adjoint to biorientation,
which in turn is left adjoint to strict symmetrization, and both compositions with biorientation
recover the identity on `SimpleGraph V`. -/
theorem loopless_adjoint_triple (V : Type*) :
    (∀ (D : {D : Digraph V // D.IsLoopless}) (G : SimpleGraph V),
        D.1.toSimpleGraphInclusive ≤ G ↔ D.1 ≤ G.toDigraph) ∧
      (∀ (G : SimpleGraph V) (D : {D : Digraph V // D.IsLoopless}),
        G.toDigraph ≤ D.1 ↔ G ≤ D.1.toSimpleGraphStrict) ∧
      (∀ G : SimpleGraph V,
        G.toDigraph.toSimpleGraphInclusive = G ∧ G.toDigraph.toSimpleGraphStrict = G) :=
  ⟨fun D G ↦ looplessSymmetrizationAdjunction_gc D G,
    fun G D ↦ (looplessStrictGaloisCoinsertion V).gc G D,
    fun G ↦ ⟨G.toSimpleGraphInclusive_toDigraph, G.toSimpleGraphStrict_toDigraph⟩⟩

/-- Lift a `SimpleGraph` homomorphism to a `Digraph` homomorphism between bidirected digraphs. -/
def simpleGraphHomToDigraphHom {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    G.toDigraph.Hom H.toDigraph where
  toFun := f
  map_rel' h := f.map_rel h

/-- Underlying function of `simpleGraphHomToDigraphHom`. -/
@[simp, grind =]
theorem simpleGraphHomToDigraphHom_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (v : V) :
    simpleGraphHomToDigraphHom f v = f v :=
  (rfl)

/-- An injective digraph homomorphism induces a homomorphism on inclusive underlying simple
graphs. -/
def digraphHomToInclusiveHom {D : Digraph V} {E : Digraph W} (f : D.Hom E)
    (hinj : Injective f) : D.toSimpleGraphInclusive →g E.toSimpleGraphInclusive where
  toFun := f
  map_rel' := by
    intro u v h
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at h ⊢
    exact ⟨hinj.ne h.1, h.2.imp (fun huv ↦ f.map_rel huv) (fun hvu ↦ f.map_rel hvu)⟩

/-- Underlying function of `digraphHomToInclusiveHom`. -/
@[simp, grind =]
theorem digraphHomToInclusiveHom_apply {D : Digraph V} {E : Digraph W} (f : D.Hom E)
    (hinj : Injective f) (v : V) :
    digraphHomToInclusiveHom f hinj v = f v :=
  (rfl)

/-- An injective digraph homomorphism induces a homomorphism on strict underlying simple graphs. -/
def digraphHomToStrictHom {D : Digraph V} {E : Digraph W} (f : D.Hom E)
    (hinj : Injective f) : D.toSimpleGraphStrict →g E.toSimpleGraphStrict where
  toFun := f
  map_rel' := by
    intro u v h
    simp only [Digraph.toSimpleGraphStrict] at h ⊢
    exact ⟨hinj.ne h.1, f.map_rel h.2.1, f.map_rel h.2.2⟩

/-- Underlying function of `digraphHomToStrictHom`. -/
@[simp, grind =]
theorem digraphHomToStrictHom_apply {D : Digraph V} {E : Digraph W} (f : D.Hom E)
    (hinj : Injective f) (v : V) :
    digraphHomToStrictHom f hinj v = f v :=
  (rfl)

/-- Digraph isomorphisms between bidirected simple graphs are in canonical bijection with
`SimpleGraph` isomorphisms. -/
def digraphIsoEquivSimpleGraphIso {G : SimpleGraph V} {H : SimpleGraph W} :
    G.toDigraph.Iso H.toDigraph ≃ (G ≃g H) where
  toFun φ :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := φ.map_rel_iff }
  invFun ψ :=
    { toEquiv := ψ.toEquiv
      map_rel_iff' := ψ.map_rel_iff }
  left_inv φ := by ext v; rfl
  right_inv ψ := by ext v; rfl

/-- Underlying vertex map of `digraphIsoEquivSimpleGraphIso`. -/
@[simp, grind =]
theorem digraphIsoEquivSimpleGraphIso_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G.toDigraph.Iso H.toDigraph) (v : V) :
    digraphIsoEquivSimpleGraphIso φ v = φ v :=
  (rfl)

/-- Underlying vertex map of `digraphIsoEquivSimpleGraphIso.symm`. -/
@[simp, grind =]
theorem digraphIsoEquivSimpleGraphIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (ψ : G ≃g H) (v : V) :
    digraphIsoEquivSimpleGraphIso.symm ψ v = ψ v :=
  (rfl)

/-- Biorientation lifting sends the identity simple-graph homomorphism to the identity digraph
homomorphism. -/
@[simp, grind =]
theorem simpleGraphHomToDigraphHom_id {G : SimpleGraph V} :
    simpleGraphHomToDigraphHom (SimpleGraph.Hom.id (G := G)) = RelHom.id G.toDigraph.Adj := by
  ext v
  rfl

/-- Biorientation lifting preserves composition of simple-graph homomorphisms. -/
@[simp, grind =]
theorem simpleGraphHomToDigraphHom_comp {U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} (g : H →g K) (f : G →g H) :
    simpleGraphHomToDigraphHom (g.comp f) =
      (simpleGraphHomToDigraphHom g).comp (simpleGraphHomToDigraphHom f) := by
  ext v
  rfl

/-- Digraph homomorphisms between bidirected simple graphs are in canonical bijection with
`SimpleGraph` homomorphisms, witnessing full faithfulness of the biorientation functor. -/
def digraphHomEquivSimpleGraphHom {G : SimpleGraph V} {H : SimpleGraph W} :
    G.toDigraph.Hom H.toDigraph ≃ (G →g H) where
  toFun f :=
    { toFun := f
      map_rel' := fun h ↦ f.map_rel h }
  invFun := simpleGraphHomToDigraphHom
  left_inv f := by ext v; rfl
  right_inv g := by ext v; rfl

/-- Underlying vertex map of `digraphHomEquivSimpleGraphHom`. -/
@[simp, grind =]
theorem digraphHomEquivSimpleGraphHom_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G.toDigraph.Hom H.toDigraph) (v : V) :
    digraphHomEquivSimpleGraphHom f v = f v :=
  (rfl)

/-- Underlying vertex map of `digraphHomEquivSimpleGraphHom.symm`. -/
@[simp, grind =]
theorem digraphHomEquivSimpleGraphHom_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G →g H) (v : V) :
    digraphHomEquivSimpleGraphHom.symm g v = g v :=
  (rfl)

end SymmDigraphSimpleGraph

/-! ### 2. Digraph `ArrowWalk`, `Quiver.Path`, and `SimpleGraph.Walk` Bijections -/

section QuiverAndSimpleGraphWalkBridge

universe u v

variable {V : Type u}

/-- Explicit `Quiver` structure on `V` whose arrow types are `D.AdjHom u v = PLift (D.Adj u v)`.
Defined as a plain value rather than an instance so multiple digraphs on `V` never collide. -/
@[expose, instance_reducible]
def digraphQuiver (D : Digraph V) : Quiver V :=
  ⟨D.AdjHom⟩

/-- Definitional unfolding of `digraphQuiver`. -/
lemma digraphQuiver_def (D : Digraph V) : digraphQuiver D = ⟨D.AdjHom⟩ :=
  rfl

/-- Hom-type of `digraphQuiver D`. -/
@[simp]
theorem digraphQuiver_hom (D : Digraph V) (u v : V) :
    @Quiver.Hom V (digraphQuiver D) u v = D.AdjHom u v :=
  rfl

/-- Prefunctor from `digraphQuiver D` to any quiver `Q` on `V` induced by a family of arrow maps. -/
@[expose]
def digraphToQuiverPrefunctor (D : Digraph V) (Q : Quiver.{v} V)
    (f : ∀ u v : V, D.AdjHom u v → @Quiver.Hom V Q u v) :
    @Prefunctor V (digraphQuiver D) V Q :=
  @Prefunctor.mk V (digraphQuiver D) V Q id (fun {u v} a ↦ f u v a)

/-- Prefunctor from a quiver `Q` on `V` to `digraphQuiver D` induced by a family of arrow maps. -/
@[expose]
def quiverToDigraphPrefunctor (D : Digraph V) (Q : Quiver.{v} V)
    (g : ∀ u v : V, @Quiver.Hom V Q u v → D.AdjHom u v) :
    @Prefunctor V Q V (digraphQuiver D) :=
  @Prefunctor.mk V Q V (digraphQuiver D) id (fun {u v} a ↦ g u v a)

/-- Length- and vertex-preserving equivalence between `TauCeti.ArrowWalk D.AdjHom s t` and
`@Quiver.Path V Q s t` for any quiver `Q` on `V` whose hom-types are equivalent to `D.AdjHom`. -/
def digraphToQuiverWalkEquiv (D : Digraph V) (Q : Quiver.{v} V)
    (e : ∀ u v : V, D.AdjHom u v ≃ @Quiver.Hom V Q u v) (s t : V) :
    TauCeti.ArrowWalk D.AdjHom s t ≃ @Quiver.Path V Q s t where
  toFun := @Prefunctor.mapPath V (digraphQuiver D) V Q
    (digraphToQuiverPrefunctor D Q fun u v ↦ (e u v)) s t
  invFun := @Prefunctor.mapPath V Q V (digraphQuiver D)
    (quiverToDigraphPrefunctor D Q fun u v ↦ (e u v).symm) s t
  left_inv p := by
    induction p with
    | nil => rfl
    | @cons b c p a ih =>
      change @Quiver.Path.cons V (digraphQuiver D) s b c
          (@Prefunctor.mapPath V Q V (digraphQuiver D)
            (quiverToDigraphPrefunctor D Q fun u v ↦ (e u v).symm) s b
            (@Prefunctor.mapPath V (digraphQuiver D) V Q
              (digraphToQuiverPrefunctor D Q fun u v ↦ (e u v)) s b p))
          ((e b c).symm (e b c a)) =
        @Quiver.Path.cons V (digraphQuiver D) s b c p a
      rw [ih, Equiv.symm_apply_apply]
  right_inv q := by
    induction q with
    | nil => rfl
    | @cons b c q a ih =>
      change @Quiver.Path.cons V Q s b c
          (@Prefunctor.mapPath V (digraphQuiver D) V Q
            (digraphToQuiverPrefunctor D Q fun u v ↦ (e u v)) s b
            (@Prefunctor.mapPath V Q V (digraphQuiver D)
              (quiverToDigraphPrefunctor D Q fun u v ↦ (e u v).symm) s b q))
          (e b c ((e b c).symm a)) =
        @Quiver.Path.cons V Q s b c q a
      rw [ih, Equiv.apply_symm_apply]

/-- `digraphToQuiverWalkEquiv` maps the empty walk to `Quiver.Path.nil`. -/
@[simp]
theorem digraphToQuiverWalkEquiv_nil (D : Digraph V) (Q : Quiver.{v} V)
    (e : ∀ u v : V, D.AdjHom u v ≃ @Quiver.Hom V Q u v) (s : V) :
    digraphToQuiverWalkEquiv D Q e s s (TauCeti.ArrowWalk.nil s) =
      @Quiver.Path.nil V Q s :=
  (rfl)

/-- `digraphToQuiverWalkEquiv` commutes with appending a single arrow. -/
@[simp]
theorem digraphToQuiverWalkEquiv_cons (D : Digraph V) (Q : Quiver.{v} V)
    (e : ∀ u v : V, D.AdjHom u v ≃ @Quiver.Hom V Q u v) {s b c : V}
    (p : TauCeti.ArrowWalk D.AdjHom s b) (a : D.AdjHom b c) :
    digraphToQuiverWalkEquiv D Q e s c (p.cons a) =
      @Quiver.Path.cons V Q s b c (digraphToQuiverWalkEquiv D Q e s b p) (e b c a) :=
  (rfl)

/-- `digraphToQuiverWalkEquiv` preserves walk composition. -/
theorem digraphToQuiverWalkEquiv_comp (D : Digraph V) (Q : Quiver.{v} V)
    (e : ∀ u v : V, D.AdjHom u v ≃ @Quiver.Hom V Q u v) {s u t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s u) (q : TauCeti.ArrowWalk D.AdjHom u t) :
    digraphToQuiverWalkEquiv D Q e s t (p.comp q) =
      @Quiver.Path.comp V Q s u t
        (digraphToQuiverWalkEquiv D Q e s u p)
        (digraphToQuiverWalkEquiv D Q e u t q) :=
  @Prefunctor.mapPath_comp V (digraphQuiver D) V Q
    (digraphToQuiverPrefunctor D Q fun x y ↦ e x y) s u p t q

/-- `digraphToQuiverWalkEquiv` preserves walk length. -/
@[simp, grind =]
theorem digraphToQuiverWalkEquiv_length (D : Digraph V) (Q : Quiver.{v} V)
    (e : ∀ u v : V, D.AdjHom u v ≃ @Quiver.Hom V Q u v) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    @Quiver.Path.length V Q s t (digraphToQuiverWalkEquiv D Q e s t p) = p.length := by
  induction p with
  | nil => rfl
  | cons p a ih =>
    simpa only [digraphToQuiverWalkEquiv_cons, Quiver.Path.length_cons] using
      congrArg (· + 1) ih

/-- `digraphToQuiverWalkEquiv` preserves vertex sequences. -/
@[simp, grind =]
theorem digraphToQuiverWalkEquiv_vertices (D : Digraph V) (Q : Quiver.{v} V)
    (e : ∀ u v : V, D.AdjHom u v ≃ @Quiver.Hom V Q u v) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    @Quiver.Path.vertices V Q s t (digraphToQuiverWalkEquiv D Q e s t p) =
      p.vertices := by
  induction p with
  | nil => rfl
  | @cons b c p a ih =>
    change (@Quiver.Path.vertices V Q s b
        (digraphToQuiverWalkEquiv D Q e s b p)).concat c =
      (TauCeti.ArrowWalk.vertices p).concat c
    rw [ih]

/-- The inverse of `digraphToQuiverWalkEquiv` preserves walk length. -/
@[simp, grind =]
theorem digraphToQuiverWalkEquiv_symm_length (D : Digraph V) (Q : Quiver.{v} V)
    (e : ∀ u v : V, D.AdjHom u v ≃ @Quiver.Hom V Q u v) {s t : V}
    (q : @Quiver.Path V Q s t) :
    ((digraphToQuiverWalkEquiv D Q e s t).symm q).length =
      @Quiver.Path.length V Q s t q := by
  simpa using (digraphToQuiverWalkEquiv_length D Q e
    ((digraphToQuiverWalkEquiv D Q e s t).symm q)).symm

/-- The inverse of `digraphToQuiverWalkEquiv` preserves vertex sequences. -/
@[simp, grind =]
theorem digraphToQuiverWalkEquiv_symm_vertices (D : Digraph V) (Q : Quiver.{v} V)
    (e : ∀ u v : V, D.AdjHom u v ≃ @Quiver.Hom V Q u v) {s t : V}
    (q : @Quiver.Path V Q s t) :
    ((digraphToQuiverWalkEquiv D Q e s t).symm q).vertices =
      @Quiver.Path.vertices V Q s t q := by
  simpa using (digraphToQuiverWalkEquiv_vertices D Q e
    ((digraphToQuiverWalkEquiv D Q e s t).symm q)).symm

/-- Length- and vertex-preserving bijection theorem between `TauCeti.ArrowWalk D.AdjHom s t` and
`@Quiver.Path V Q s t` for any quiver `Q` whose hom-types are equivalent to `D.AdjHom`. -/
theorem digraphToQuiverHom_walk_bijection (D : Digraph V) (Q : Quiver.{v} V)
    (e : ∀ u v : V, D.AdjHom u v ≃ @Quiver.Hom V Q u v) (s t : V) :
    Bijective (digraphToQuiverWalkEquiv D Q e s t) ∧
      (∀ p : TauCeti.ArrowWalk D.AdjHom s t,
        @Quiver.Path.length V Q s t (digraphToQuiverWalkEquiv D Q e s t p) = p.length) ∧
      (∀ p : TauCeti.ArrowWalk D.AdjHom s t,
        @Quiver.Path.vertices V Q s t (digraphToQuiverWalkEquiv D Q e s t p) = p.vertices) :=
  ⟨(digraphToQuiverWalkEquiv D Q e s t).bijective,
    fun p ↦ digraphToQuiverWalkEquiv_length D Q e p,
    fun p ↦ digraphToQuiverWalkEquiv_vertices D Q e p⟩

/-- Canonical walk equivalence between `TauCeti.ArrowWalk D.AdjHom s t` and
`@Quiver.Path V (digraphQuiver D) s t`. -/
def digraphArrowWalkEquivQuiverPath (D : Digraph V) (s t : V) :
    TauCeti.ArrowWalk D.AdjHom s t ≃ @Quiver.Path V (digraphQuiver D) s t :=
  digraphToQuiverWalkEquiv D (digraphQuiver D) (fun _ _ ↦ Equiv.refl _) s t

/-- Definitional unfolding of `digraphArrowWalkEquivQuiverPath`. -/
lemma digraphArrowWalkEquivQuiverPath_def (D : Digraph V) (s t : V) :
    digraphArrowWalkEquivQuiverPath D s t =
      digraphToQuiverWalkEquiv D (digraphQuiver D) (fun _ _ ↦ Equiv.refl _) s t :=
  (rfl)

/-- Forward action of `digraphArrowWalkEquivQuiverPath`. -/
@[simp, grind =]
theorem digraphArrowWalkEquivQuiverPath_apply (D : Digraph V) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    digraphArrowWalkEquivQuiverPath D s t p =
      digraphToQuiverWalkEquiv D (digraphQuiver D) (fun _ _ ↦ Equiv.refl _) s t p :=
  (rfl)

/-- Inverse action of `digraphArrowWalkEquivQuiverPath`. -/
@[simp, grind =]
theorem digraphArrowWalkEquivQuiverPath_symm_apply (D : Digraph V) {s t : V}
    (q : @Quiver.Path V (digraphQuiver D) s t) :
    (digraphArrowWalkEquivQuiverPath D s t).symm q =
      (digraphToQuiverWalkEquiv D (digraphQuiver D) (fun _ _ ↦ Equiv.refl _) s t).symm q :=
  (rfl)

/-- `digraphArrowWalkEquivQuiverPath` preserves walk length. -/
theorem digraphArrowWalkEquivQuiverPath_length (D : Digraph V) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    @Quiver.Path.length V (digraphQuiver D) s t (digraphArrowWalkEquivQuiverPath D s t p) =
      p.length :=
  digraphToQuiverWalkEquiv_length D (digraphQuiver D) (fun _ _ ↦ Equiv.refl _) p

/-- `digraphArrowWalkEquivQuiverPath` preserves vertex sequences. -/
theorem digraphArrowWalkEquivQuiverPath_vertices (D : Digraph V) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    @Quiver.Path.vertices V (digraphQuiver D) s t (digraphArrowWalkEquivQuiverPath D s t p) =
      p.vertices :=
  digraphToQuiverWalkEquiv_vertices D (digraphQuiver D) (fun _ _ ↦ Equiv.refl _) p

/-- Convert a `SimpleGraph.Walk` in `G` to a `TauCeti.ArrowWalk` in `G.toDigraph`. -/
def simpleGraphWalkToArrowWalk {G : SimpleGraph V} :
    ∀ {s t : V}, G.Walk s t → TauCeti.ArrowWalk G.toDigraph.AdjHom s t
  | s, _, .nil => TauCeti.ArrowWalk.nil s
  | s, _, .cons h p =>
    ((TauCeti.ArrowWalk.nil s).cons ⟨h⟩).comp (simpleGraphWalkToArrowWalk p)

/-- Convert a `TauCeti.ArrowWalk` in `G.toDigraph` to a `SimpleGraph.Walk` in `G`. -/
def arrowWalkToSimpleGraphWalk {G : SimpleGraph V} {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk G.toDigraph.AdjHom s t → G.Walk s t
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    (arrowWalkToSimpleGraphWalk p).concat ((SimpleGraph.toDigraph_adj G _ _).mp e.down)

/-- `simpleGraphWalkToArrowWalk` maps `SimpleGraph.Walk.nil` to `TauCeti.ArrowWalk.nil`. -/
@[simp]
theorem simpleGraphWalkToArrowWalk_nil {G : SimpleGraph V} (s : V) :
    simpleGraphWalkToArrowWalk (SimpleGraph.Walk.nil : G.Walk s s) =
      TauCeti.ArrowWalk.nil s :=
  (rfl)

/-- `simpleGraphWalkToArrowWalk` preserves walk length. -/
@[simp, grind =]
theorem length_simpleGraphWalkToArrowWalk {G : SimpleGraph V} {s t : V} (w : G.Walk s t) :
    (simpleGraphWalkToArrowWalk w).length = w.length := by
  induction w with
  | nil => rfl
  | cons h p ih =>
    simp only [simpleGraphWalkToArrowWalk, Quiver.Path.length_comp, Quiver.Path.length_cons,
      Quiver.Path.length_nil, SimpleGraph.Walk.length_cons, ih]
    omega

/-- `simpleGraphWalkToArrowWalk` maps `w.support` identically to `vertices`. -/
@[simp, grind =]
theorem vertices_simpleGraphWalkToArrowWalk {G : SimpleGraph V} {s t : V} (w : G.Walk s t) :
    (simpleGraphWalkToArrowWalk w).vertices = w.support := by
  induction w with
  | nil => rfl
  | cons h p ih =>
    simp only [simpleGraphWalkToArrowWalk, TauCeti.ArrowWalk.vertices_nil_cons_comp,
      SimpleGraph.Walk.support_cons, ih]

/-- `arrowWalkToSimpleGraphWalk` preserves walk length. -/
@[simp, grind =]
theorem length_arrowWalkToSimpleGraphWalk {G : SimpleGraph V} {s t : V}
    (p : TauCeti.ArrowWalk G.toDigraph.AdjHom s t) :
    (arrowWalkToSimpleGraphWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    change ((arrowWalkToSimpleGraphWalk p).concat
      ((SimpleGraph.toDigraph_adj G _ _).mp e.down)).length =
      (TauCeti.ArrowWalk.length p) + 1
    rw [SimpleGraph.Walk.length_concat, ih]

/-- `arrowWalkToSimpleGraphWalk` maps `p.vertices` identically to `support`. -/
@[simp, grind =]
theorem support_arrowWalkToSimpleGraphWalk {G : SimpleGraph V} {s t : V}
    (p : TauCeti.ArrowWalk G.toDigraph.AdjHom s t) :
    (arrowWalkToSimpleGraphWalk p).support = p.vertices := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    change ((arrowWalkToSimpleGraphWalk p).concat
      ((SimpleGraph.toDigraph_adj G _ _).mp e.down)).support =
      (TauCeti.ArrowWalk.vertices p).concat c
    rw [SimpleGraph.Walk.support_concat, ih, List.concat_eq_append]

/-- `arrowWalkToSimpleGraphWalk` sends walk composition to `SimpleGraph.Walk.append`. -/
theorem arrowWalkToSimpleGraphWalk_comp {G : SimpleGraph V} {s u t : V}
    (p : TauCeti.ArrowWalk G.toDigraph.AdjHom s u)
    (q : TauCeti.ArrowWalk G.toDigraph.AdjHom u t) :
    arrowWalkToSimpleGraphWalk (p.comp q) =
      (arrowWalkToSimpleGraphWalk p).append (arrowWalkToSimpleGraphWalk q) := by
  induction q with
  | nil =>
    change arrowWalkToSimpleGraphWalk p = (arrowWalkToSimpleGraphWalk p).append .nil
    rw [SimpleGraph.Walk.append_nil]
  | cons q e ih =>
    change (arrowWalkToSimpleGraphWalk (p.comp q)).concat
        ((SimpleGraph.toDigraph_adj G _ _).mp e.down) =
      (arrowWalkToSimpleGraphWalk p).append
        ((arrowWalkToSimpleGraphWalk q).concat ((SimpleGraph.toDigraph_adj G _ _).mp e.down))
    rw [ih, SimpleGraph.Walk.append_concat]

/-- Canonical equivalence between `SimpleGraph.Walk` in `G` and `TauCeti.ArrowWalk` in
`G.toDigraph`. -/
def simpleGraphWalkEquivArrowWalk (G : SimpleGraph V) (s t : V) :
    G.Walk s t ≃ TauCeti.ArrowWalk G.toDigraph.AdjHom s t where
  toFun := simpleGraphWalkToArrowWalk
  invFun := arrowWalkToSimpleGraphWalk
  left_inv w := by
    induction w with
    | nil => rfl
    | cons h p ih =>
      simp only [simpleGraphWalkToArrowWalk, arrowWalkToSimpleGraphWalk_comp, ih]
      rfl
  right_inv p := by
    apply TauCeti.ArrowWalk.vertices_injective
    rw [vertices_simpleGraphWalkToArrowWalk, support_arrowWalkToSimpleGraphWalk]

/-- Applying `simpleGraphWalkEquivArrowWalk` evaluates to `simpleGraphWalkToArrowWalk`. -/
@[simp]
theorem simpleGraphWalkEquivArrowWalk_apply (G : SimpleGraph V) {s t : V} (w : G.Walk s t) :
    simpleGraphWalkEquivArrowWalk G s t w = simpleGraphWalkToArrowWalk w :=
  (rfl)

/-- Applying `(simpleGraphWalkEquivArrowWalk G s t).symm` evaluates to
`arrowWalkToSimpleGraphWalk`. -/
@[simp]
theorem simpleGraphWalkEquivArrowWalk_symm_apply (G : SimpleGraph V) {s t : V}
    (p : TauCeti.ArrowWalk G.toDigraph.AdjHom s t) :
    (simpleGraphWalkEquivArrowWalk G s t).symm p = arrowWalkToSimpleGraphWalk p :=
  (rfl)

/-- `simpleGraphWalkEquivArrowWalk` sends `SimpleGraph.Walk.append` to `ArrowWalk.comp`. -/
theorem simpleGraphWalkEquivArrowWalk_append (G : SimpleGraph V) {s u t : V}
    (w₁ : G.Walk s u) (w₂ : G.Walk u t) :
    simpleGraphWalkEquivArrowWalk G s t (w₁.append w₂) =
      (simpleGraphWalkEquivArrowWalk G s u w₁).comp
        (simpleGraphWalkEquivArrowWalk G u t w₂) := by
  apply TauCeti.ArrowWalk.vertices_injective
  simp only [simpleGraphWalkEquivArrowWalk_apply, vertices_simpleGraphWalkToArrowWalk,
    TauCeti.ArrowWalk.vertices_comp, SimpleGraph.Walk.support_append_eq_support_dropLast_append]

/-- `simpleGraphWalkToArrowWalk` preserves and reflects simple paths (`IsPath`). -/
@[simp]
theorem isPath_simpleGraphWalkToArrowWalk_iff {G : SimpleGraph V} {s t : V} (w : G.Walk s t) :
    (simpleGraphWalkToArrowWalk w).IsPath ↔ w.IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, SimpleGraph.Walk.isPath_def,
    vertices_simpleGraphWalkToArrowWalk]

/-- `simpleGraphWalkEquivArrowWalk` preserves and reflects simple paths (`IsPath`). -/
theorem simpleGraphWalkEquivArrowWalk_isPath_iff (G : SimpleGraph V) {s t : V} (w : G.Walk s t) :
    (simpleGraphWalkEquivArrowWalk G s t w).IsPath ↔ w.IsPath := by
  rw [simpleGraphWalkEquivArrowWalk_apply, isPath_simpleGraphWalkToArrowWalk_iff]

/-- Reachability in a simple graph `G` coincides with the existence of an `ArrowWalk` in
`G.toDigraph`. -/
theorem simpleGraph_reachable_iff_nonempty_arrowWalk (G : SimpleGraph V) {s t : V} :
    G.Reachable s t ↔ Nonempty (TauCeti.ArrowWalk G.toDigraph.AdjHom s t) :=
  ⟨fun ⟨w⟩ ↦ ⟨simpleGraphWalkEquivArrowWalk G s t w⟩,
    fun ⟨p⟩ ↦ ⟨(simpleGraphWalkEquivArrowWalk G s t).symm p⟩⟩

/-- Preconnectedness of a simple graph `G` coincides with strong connectivity of its bidirected
digraph `G.toDigraph`. -/
theorem simpleGraph_preconnected_iff_isStronglyConnected (G : SimpleGraph V) :
    G.Preconnected ↔ @Quiver.IsStronglyConnected V ⟨G.toDigraph.AdjHom⟩ := by
  rw [Digraph.isStronglyConnected_iff]
  constructor
  · intro h v w
    exact (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := G.toDigraph)).mp
      ((simpleGraph_reachable_iff_nonempty_arrowWalk G).mp (h v w))
  · intro h v w
    exact (simpleGraph_reachable_iff_nonempty_arrowWalk G).mpr
      ((Digraph.nonempty_arrowWalk_iff_reflTransGen (D := G.toDigraph)).mpr (h v w))

end QuiverAndSimpleGraphWalkBridge

/-! ### 3. Arc-Reversal Involution and Walk-Reversal Duality -/

section ArcReversalWalkDuality

variable {V : Type*}

/-- Reverse an `ArrowWalk` in `D` from `s` to `t` into an `ArrowWalk` in `D.reverse` from `t` to
`s`. -/
def arrowWalkReverse {D : Digraph V} {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk D.AdjHom s t → TauCeti.ArrowWalk D.reverse.AdjHom t s
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ _ x p e =>
    ((TauCeti.ArrowWalk.nil x).cons ⟨e.down⟩).comp (arrowWalkReverse p)

/-- Reversing an `ArrowWalk` in `D.reverse` from `t` to `s` yields an `ArrowWalk` in `D` from `s`
to `t`. -/
def arrowWalkUnreverse {D : Digraph V} {t : V} :
    ∀ {s : V}, TauCeti.ArrowWalk D.reverse.AdjHom t s → TauCeti.ArrowWalk D.AdjHom s t
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil t
  | _, @Quiver.Path.cons _ .(_) _ _ x p e =>
    ((TauCeti.ArrowWalk.nil x).cons ⟨e.down⟩).comp (arrowWalkUnreverse p)

/-- `arrowWalkReverse` maps the empty walk to the empty walk. -/
@[simp]
theorem arrowWalkReverse_nil (D : Digraph V) (s : V) :
    arrowWalkReverse (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk D.AdjHom s s) =
      TauCeti.ArrowWalk.nil s :=
  (rfl)

/-- `arrowWalkReverse` preserves walk length identically. -/
@[simp, grind =]
theorem length_arrowWalkReverse {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (arrowWalkReverse p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    simp only [arrowWalkReverse, Quiver.Path.length_comp, Quiver.Path.length_cons,
      Quiver.Path.length_nil]
    change 0 + 1 + (arrowWalkReverse p).length = TauCeti.ArrowWalk.length p + 1
    rw [ih]
    omega

/-- `arrowWalkReverse` reverses the vertex sequence of the walk. -/
@[simp, grind =]
theorem vertices_arrowWalkReverse {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (arrowWalkReverse p).vertices = p.vertices.reverse := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    simp only [arrowWalkReverse, TauCeti.ArrowWalk.vertices_nil_cons_comp,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, ih]

/-- `arrowWalkUnreverse` reverses the vertex sequence of the walk. -/
@[simp, grind =]
theorem vertices_arrowWalkUnreverse {D : Digraph V} {t s : V}
    (q : TauCeti.ArrowWalk D.reverse.AdjHom t s) :
    (arrowWalkUnreverse q).vertices = q.vertices.reverse := by
  induction q with
  | nil => rfl
  | @cons b c q e ih =>
    simp only [arrowWalkUnreverse, TauCeti.ArrowWalk.vertices_nil_cons_comp,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, ih]

private theorem dropLast_reverse_eq_tail_reverse {α : Type*} (l : List α) :
    l.reverse.dropLast = l.tail.reverse := by
  cases l with
  | nil => rfl
  | cons a t =>
    simp [List.reverse_cons]

/-- `arrowWalkReverse` is anti-homomorphic with respect to walk composition. -/
theorem arrowWalkReverse_comp {D : Digraph V} {s u t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s u) (q : TauCeti.ArrowWalk D.AdjHom u t) :
    arrowWalkReverse (p.comp q) = (arrowWalkReverse q).comp (arrowWalkReverse p) := by
  apply TauCeti.ArrowWalk.vertices_injective
  simp only [vertices_arrowWalkReverse, TauCeti.ArrowWalk.vertices_comp]
  have hp : p.vertices.getLast? = some u := p.vertices_getLast?
  have hq : q.vertices = u :: q.vertices.tail := by
    have h := TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows q
    rw [h]; rfl
  have hp_eq : p.vertices.dropLast ++ [u] = p.vertices := by
    have hp_ne : p.vertices ≠ [] := by
      intro hnil; rw [hnil] at hp; cases hp
    have hlast : p.vertices.getLast hp_ne = u := by
      rw [List.getLast?_eq_some_getLast hp_ne] at hp
      exact Option.some.inj hp
    have h := List.dropLast_append_getLast hp_ne
    rwa [hlast] at h
  have hdrop : p.vertices.dropLast ++ q.vertices = p.vertices ++ q.vertices.tail := by
    conv_lhs => rw [hq]
    rw [← List.singleton_append, ← List.append_assoc, hp_eq]
  rw [hdrop, List.reverse_append, dropLast_reverse_eq_tail_reverse]

/-- Canonical equivalence reversing `ArrowWalk`s in `D` to `ArrowWalk`s in `D.reverse`. -/
def arrowWalkReverseEquiv (D : Digraph V) (s t : V) :
    TauCeti.ArrowWalk D.AdjHom s t ≃ TauCeti.ArrowWalk D.reverse.AdjHom t s where
  toFun := arrowWalkReverse
  invFun := arrowWalkUnreverse
  left_inv p := by
    apply TauCeti.ArrowWalk.vertices_injective
    rw [vertices_arrowWalkUnreverse, vertices_arrowWalkReverse, List.reverse_reverse]
  right_inv q := by
    apply TauCeti.ArrowWalk.vertices_injective
    rw [vertices_arrowWalkReverse, vertices_arrowWalkUnreverse, List.reverse_reverse]

/-- Applying `arrowWalkReverseEquiv` evaluates to `arrowWalkReverse`. -/
@[simp]
theorem arrowWalkReverseEquiv_apply (D : Digraph V) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    arrowWalkReverseEquiv D s t p = arrowWalkReverse p :=
  (rfl)

/-- Applying `(arrowWalkReverseEquiv D s t).symm` evaluates to `arrowWalkUnreverse`. -/
@[simp]
theorem arrowWalkReverseEquiv_symm_apply (D : Digraph V) {s t : V}
    (q : TauCeti.ArrowWalk D.reverse.AdjHom t s) :
    (arrowWalkReverseEquiv D s t).symm q = arrowWalkUnreverse q :=
  (rfl)

/-- `arrowWalkReverseEquiv` preserves and reflects simple directed paths (`IsPath`). -/
@[simp]
theorem isPath_arrowWalkReverse_iff {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (arrowWalkReverse p).IsPath ↔ p.IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.isPath_def, vertices_arrowWalkReverse,
    List.nodup_reverse]

/-- `arrowWalkReverse` preserves and reflects directed cycles (`IsCycle`). -/
@[simp]
theorem isCycle_arrowWalkReverse_iff {D : Digraph V} {s : V}
    (c : TauCeti.ArrowWalk D.AdjHom s s) :
    (arrowWalkReverse c).IsCycle ↔ c.IsCycle := by
  rw [TauCeti.ArrowWalk.isCycle_def, TauCeti.ArrowWalk.isCycle_def,
    length_arrowWalkReverse, vertices_arrowWalkReverse]
  have hhead : c.vertices = s :: c.vertices.tail := by
    have := TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows c
    rw [this]; rfl
  have hlast : c.vertices.dropLast ++ [s] = c.vertices := by
    have hget : c.vertices.getLast? = some s := c.vertices_getLast?
    have hne : c.vertices ≠ [] := by intro h; rw [h] at hget; cases hget
    have hl : c.vertices.getLast hne = s := by
      rw [List.getLast?_eq_some_getLast hne] at hget; exact Option.some.inj hget
    have h := List.dropLast_append_getLast hne
    rwa [hl] at h
  have htail_rev : c.vertices.reverse.tail = c.vertices.dropLast.reverse := by
    conv_lhs => rw [← hlast]
    simp
  have hnodup_iff : c.vertices.dropLast.Nodup ↔ c.vertices.tail.Nodup := by
    cases h : c.vertices with
    | nil => simp
    | cons a l =>
      have ha : a = s := by rw [h] at hhead; exact (List.cons.inj hhead).1
      subst a
      cases l with
      | nil => simp
      | cons b l' =>
        have hne : (b :: l') ≠ [] := List.cons_ne_nil _ _
        have hlast_bl : (b :: l').getLast hne = s := by
          have hget : (s :: b :: l').getLast? = some s := by rw [← h]; exact c.vertices_getLast?
          rw [List.getLast?_cons_cons] at hget
          rw [List.getLast?_eq_some_getLast hne] at hget
          exact Option.some.inj hget
        have hbl : (b :: l').dropLast ++ [s] = b :: l' := by
          have h' := List.dropLast_append_getLast hne
          rwa [hlast_bl] at h'
        have hdl : (s :: b :: l').dropLast = s :: (b :: l').dropLast := rfl
        rw [hdl, List.tail_cons]
        conv_rhs => rw [← hbl]
        rw [List.nodup_cons, List.nodup_append]
        simp only [List.mem_singleton]
        constructor
        · rintro ⟨hs, hnod⟩
          exact ⟨hnod, List.nodup_singleton s, fun x hx y hys hxy ↦ hs (hys ▸ hxy ▸ hx)⟩
        · rintro ⟨hnod, -, hdisj⟩
          exact ⟨fun hs ↦ hdisj s hs s rfl rfl, hnod⟩
  rw [htail_rev, List.nodup_reverse, hnodup_iff]

/-- `arrowWalkReverse` preserves and reflects internal disjointness of parallel walks. -/
@[simp]
theorem internallyDisjoint_arrowWalkReverse_iff {D : Digraph V} {s t : V}
    (p q : TauCeti.ArrowWalk D.AdjHom s t) :
    (arrowWalkReverse p).InternallyDisjoint (arrowWalkReverse q) ↔ p.InternallyDisjoint q := by
  simp only [TauCeti.ArrowWalk.internallyDisjoint_def, vertices_arrowWalkReverse,
    List.mem_reverse, or_comm]

/-- Avoiding reachability from `t` to `s` in `D.reverse` is equivalent to avoiding reachability
from `s` to `t` in `D`. -/
@[simp]
theorem reachableAvoiding_reverse_iff {D : Digraph V} {X : Set V} {s t : V} :
    TauCeti.ReachableAvoiding D.reverse.AdjHom X t s ↔
      TauCeti.ReachableAvoiding D.AdjHom X s t := by
  rw [TauCeti.reachableAvoiding_def, TauCeti.reachableAvoiding_def]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(arrowWalkReverseEquiv D s t).symm q, fun v hv ↦ hq v ?_⟩
    simpa [vertices_arrowWalkUnreverse] using hv
  · rintro ⟨p, hp⟩
    refine ⟨arrowWalkReverseEquiv D s t p, fun v hv ↦ hp v ?_⟩
    simpa [vertices_arrowWalkReverse] using hv

/-- Strong connectivity is invariant under global arc reversal `D ↦ D.reverse`. -/
theorem isStronglyConnected_reverse_iff {D : Digraph V} :
    @Quiver.IsStronglyConnected V ⟨D.reverse.AdjHom⟩ ↔
      @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩ := by
  rw [Digraph.isStronglyConnected_iff, Digraph.isStronglyConnected_iff]
  constructor
  · intro h v w
    exact (Digraph.reflTransGen_reverse_iff (D := D)).mp (h w v)
  · intro h v w
    exact (Digraph.reflTransGen_reverse_iff (D := D)).mpr (h w v)

/-- On a bidirected simple graph `G.toDigraph`, walk reversal via `arrowWalkReverse` matches
`SimpleGraph.Walk.reverse` under `simpleGraphWalkEquivArrowWalk`. -/
theorem simpleGraphWalkEquivArrowWalk_reverse (G : SimpleGraph V) {s t : V} (w : G.Walk s t) :
    (simpleGraphWalkEquivArrowWalk G t s w.reverse).vertices =
      (arrowWalkReverse (simpleGraphWalkEquivArrowWalk G s t w)).vertices := by
  simp only [simpleGraphWalkEquivArrowWalk_apply, vertices_simpleGraphWalkToArrowWalk,
    vertices_arrowWalkReverse, SimpleGraph.Walk.support_reverse]

/-- **Arc-reversal involution and walk-reversal duality**: global converse `D.reverse` is an
involution on `Digraph V`, and `arrowWalkReverseEquiv D s t` induces an involutive,
length-preserving, vertex-reversing bijection between directed walks in `D` and directed walks in
`D.reverse`. -/
theorem arcReversal_involution_walk_reverse (D : Digraph V) (s t : V)
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    D.reverse.reverse = D ∧
      (arrowWalkReverseEquiv D s t p).length = p.length ∧
      (arrowWalkReverseEquiv D s t p).vertices = p.vertices.reverse ∧
      (arrowWalkReverseEquiv D s t).symm (arrowWalkReverseEquiv D s t p) = p :=
  ⟨D.reverse_reverse, length_arrowWalkReverse p, vertices_arrowWalkReverse p,
    (arrowWalkReverseEquiv D s t).symm_apply_apply p⟩

/-- Transport a directed walk in `D` that traverses neither `(u, v)` nor `(v, u)` to a directed
walk in the single-arc reversal `D.reverseArc u v` with identical vertices and length. -/
def arrowWalkMapReverseArc {D : Digraph V} {u v s : V} :
    ∀ {t : V} (p : TauCeti.ArrowWalk D.AdjHom s t),
      (∀ a ∈ TauCeti.ArrowWalk.arrows p, ¬ (a.1 = u ∧ a.2.1 = v) ∧ ¬ (a.1 = v ∧ a.2.1 = u)) →
      TauCeti.ArrowWalk (D.reverseArc u v).AdjHom s t
  | _, @Quiver.Path.nil _ .(_) _, _ => TauCeti.ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ b c p e, h =>
    have hp : ∀ a ∈ TauCeti.ArrowWalk.arrows p,
        ¬ (a.1 = u ∧ a.2.1 = v) ∧ ¬ (a.1 = v ∧ a.2.1 = u) :=
      fun a ha ↦ h a (by simp [TauCeti.ArrowWalk.arrows_cons, ha])
    have he : ¬ (b = u ∧ c = v) ∧ ¬ (b = v ∧ c = u) :=
      h ⟨b, c, e⟩ (by simp [TauCeti.ArrowWalk.arrows_cons])
    (arrowWalkMapReverseArc p hp).cons
      ⟨(Digraph.reverseArc_adj_of_ne he.1 he.2).mpr e.down⟩

/-- `arrowWalkMapReverseArc` preserves walk length. -/
@[simp, grind =]
theorem length_arrowWalkMapReverseArc {D : Digraph V} {u v s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t)
    (hp : ∀ a ∈ p.arrows, ¬ (a.1 = u ∧ a.2.1 = v) ∧ ¬ (a.1 = v ∧ a.2.1 = u)) :
    (arrowWalkMapReverseArc p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change (arrowWalkMapReverseArc p _).length + 1 = TauCeti.ArrowWalk.length p + 1
    rw [ih]

/-- `arrowWalkMapReverseArc` preserves the vertex sequence identically. -/
@[simp, grind =]
theorem vertices_arrowWalkMapReverseArc {D : Digraph V} {u v s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t)
    (hp : ∀ a ∈ p.arrows, ¬ (a.1 = u ∧ a.2.1 = v) ∧ ¬ (a.1 = v ∧ a.2.1 = u)) :
    (arrowWalkMapReverseArc p hp).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    change (arrowWalkMapReverseArc p _).vertices.concat c = (TauCeti.ArrowWalk.vertices p).concat c
    rw [ih]

/-- Single-arc reversal is an involution commuting with global converse, and preserves any
`ArrowWalk` that avoids the reversed unordered pair `{u, v}` with identical length and vertices. -/
theorem reverseArc_involution_and_walk_transport (D : Digraph V) (u v s t : V)
    (p : TauCeti.ArrowWalk D.AdjHom s t)
    (hp : ∀ a ∈ p.arrows, ¬ (a.1 = u ∧ a.2.1 = v) ∧ ¬ (a.1 = v ∧ a.2.1 = u)) :
    (D.reverseArc u v).reverseArc u v = D ∧
      (D.reverseArc u v).reverse = D.reverse.reverseArc u v ∧
      ∃ q : TauCeti.ArrowWalk (D.reverseArc u v).AdjHom s t,
        q.length = p.length ∧ q.vertices = p.vertices :=
  ⟨D.reverseArc_reverseArc u v, D.reverse_reverseArc u v,
    arrowWalkMapReverseArc p hp, length_arrowWalkMapReverseArc p hp,
    vertices_arrowWalkMapReverseArc p hp⟩

end ArcReversalWalkDuality

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 3` exercising `symmDigraphEquivSimpleGraph`,
`simpleGraphWalkEquivArrowWalk`, `arrowWalkReverseEquiv`, and `arrowWalkMapReverseArc`. -/
theorem exists_fin_three_carrier_walk_bridge_witness :
    ∃ (G : SimpleGraph (Fin 3)) (D : Digraph (Fin 3))
      (w : G.Walk 0 2) (p : TauCeti.ArrowWalk D.AdjHom 0 2),
      symmDigraphEquivSimpleGraph (Fin 3)
          ⟨G.toDigraph, G.isLoopless_toDigraph, G.isSymmetric_toDigraph⟩ = G ∧
        (simpleGraphWalkEquivArrowWalk G 0 2 w).length = 2 ∧
        (simpleGraphWalkEquivArrowWalk G 0 2 w).vertices = [0, 1, 2] ∧
        (arrowWalkReverseEquiv D 0 2 p).length = 2 ∧
        (arrowWalkReverseEquiv D 0 2 p).vertices = [2, 1, 0] ∧
        D.reverseArc 0 2 ≠ D ∧
        ∃ q : TauCeti.ArrowWalk (D.reverseArc 0 2).AdjHom 0 2,
          q.length = 2 ∧ q.vertices = [0, 1, 2] := by
  let G : SimpleGraph (Fin 3) := ⊤
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)⟩
  have h01G : G.Adj 0 1 := by decide
  have h12G : G.Adj 1 2 := by decide
  let w : G.Walk 0 2 := SimpleGraph.Walk.cons h01G (SimpleGraph.Walk.cons h12G .nil)
  have h01D : D.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12D : D.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  let p : TauCeti.ArrowWalk D.AdjHom 0 2 :=
    ((TauCeti.ArrowWalk.nil 0).cons ⟨h01D⟩).cons ⟨h12D⟩
  have hpavoid : ∀ a ∈ p.arrows, ¬ (a.1 = 0 ∧ a.2.1 = 2) ∧ ¬ (a.1 = 2 ∧ a.2.1 = 0) := by
    intro a ha
    have ha' : a = ⟨0, 1, ⟨h01D⟩⟩ ∨ a = ⟨1, 2, ⟨h12D⟩⟩ := by
      simpa [p, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil] using ha
    rcases ha' with rfl | rfl
    · exact ⟨by rintro ⟨_, h2⟩; dsimp only at h2; exact absurd h2 (by decide),
        by rintro ⟨h1, _⟩; dsimp only at h1; exact absurd h1 (by decide)⟩
    · exact ⟨by rintro ⟨h1, _⟩; dsimp only at h1; exact absurd h1 (by decide),
        by rintro ⟨h1, _⟩; dsimp only at h1; exact absurd h1 (by decide)⟩
  refine ⟨G, D, w, p, ?_, ?_, ?_, ?_, ?_, ?_,
    arrowWalkMapReverseArc p hpavoid, ?_, ?_⟩
  · simp [symmDigraphEquivSimpleGraph_apply]
  · simp [w]
  · simp [w]
  · simp [p]
  · simp [p]
  · intro heq
    have h20 : (D.reverseArc 0 2).Adj 2 0 :=
      (Digraph.reverseArc_adj_right_left D 0 2).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rw [heq] at h20
    rcases h20 with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ <;> exact absurd h2 (by decide)
  · simp [p]
  · simp [p]

end Witnesses

end Combinatorics.DigraphInterop
