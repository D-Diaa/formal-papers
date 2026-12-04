/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.Directed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Directed Multigraph Feynman Molecules and Bond Decorations

Formalizes directed multigraph molecules, pseudomolecules, saturated components, atomic groups,
Euler characteristics, labeled parent-child / leaf-parent molecules, and bond decorations with
Kirchhoff conservation and quadratic resonance energies, built directly on
`DirectedMultigraph` from `PaperLib.Combinatorics.MatrixTree.Directed`.

## Main declarations

- `FeynmanMolecule.totalDeg`, `FeynmanMolecule.sum_totalDeg_eq_two_mul_card`,
  `FeynmanMolecule.disjoint_outEdges_inEdges`
- `FeynmanMolecule.IsPseudomolecule`, `FeynmanMolecule.IsPseudomolecule.totalDeg_le_four`
- `FeynmanMolecule.UndirReach`, `FeynmanMolecule.undirReach_equivalence`,
  `FeynmanMolecule.undirReachSetoid`, `FeynmanMolecule.ComponentSet`,
  `FeynmanMolecule.IsSaturatedComponent`, `FeynmanMolecule.IsMolecule`,
  `FeynmanMolecule.IsConnected`
- `FeynmanMolecule.atomCount`, `FeynmanMolecule.bondCount`, `FeynmanMolecule.componentCount`,
  `FeynmanMolecule.eulerChar`, `FeynmanMolecule.atomicGroup`,
  `FeynmanMolecule.isPseudomolecule_atomicGroup`
- `FeynmanMolecule.BondLabel`, `FeynmanMolecule.EndpointRole`, `FeynmanMolecule.LabeledMolecule`
- `FeynmanMolecule.bondFlow`, `FeynmanMolecule.IsMoleculeDecoration`,
  `FeynmanMolecule.sum_bondFlow_eq_zero`, `FeynmanMolecule.sum_bondFlow_component_eq_zero`,
  `FeynmanMolecule.IsMoleculeDecoration.sum_boundary_eq_zero`
- `FeynmanMolecule.atomResonance`, `FeynmanMolecule.sum_atomResonance_eq_zero`,
  `FeynmanMolecule.IsRestrictedDecoration`
- Positive and negative witnesses: `FeynmanMolecule.tripleBondMolecule`,
  `FeynmanMolecule.tripleBondLabeledMolecule`, `FeynmanMolecule.quadBondPseudomolecule`,
  `FeynmanMolecule.selfLoopDigraph`

## Axioms

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped BigOperators

namespace FeynmanMolecule

/-! ### Degrees, Pseudomolecules, Connectivity, and Molecules -/

section Structure

variable {V E : Type*}

/-- Total degree of an atom `v` in a directed multigraph `G`, defined as the sum of its
out-degree and in-degree. -/
def totalDeg [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) : ℕ :=
  G.outdeg v + G.indeg v

/-- Definitional expansion of `totalDeg`. -/
theorem totalDeg_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) :
    totalDeg G v = G.outdeg v + G.indeg v := by rfl

/-- In a loopless directed multigraph, the outgoing and incoming edge sets at every atom are
disjoint. -/
theorem disjoint_outEdges_inEdges [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : G.IsLoopless) (v : V) :
    Disjoint (G.outEdges v) (G.inEdges v) := by
  rw [Finset.disjoint_left]
  intro e hout hin
  rw [DirectedMultigraph.mem_outEdges] at hout
  rw [DirectedMultigraph.mem_inEdges] at hin
  exact hG e (hout.trans hin.symm)

/-- Handshaking lemma for directed multigraphs: the sum of total degrees over all atoms equals
twice the number of bonds. -/
theorem sum_totalDeg_eq_two_mul_card [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) :
    ∑ v : V, totalDeg G v = 2 * Fintype.card E := by
  simp only [totalDeg_def, Finset.sum_add_distrib, DirectedMultigraph.sum_outdeg_eq_card,
    DirectedMultigraph.sum_indeg_eq_card, two_mul]

/-- A directed multigraph is a *pseudomolecule* if it is loopless and every atom has out-degree
at most `2` and in-degree at most `2`. -/
def IsPseudomolecule [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) : Prop :=
  G.IsLoopless ∧ ∀ v : V, G.outdeg v ≤ 2 ∧ G.indeg v ≤ 2

/-- Definitional expansion of `IsPseudomolecule`. -/
theorem isPseudomolecule_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    IsPseudomolecule G ↔ G.IsLoopless ∧ ∀ v : V, G.outdeg v ≤ 2 ∧ G.indeg v ≤ 2 := Iff.rfl

/-- Characterization of `IsPseudomolecule`. -/
theorem isPseudomolecule_iff [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    IsPseudomolecule G ↔ G.IsLoopless ∧ ∀ v : V, G.outdeg v ≤ 2 ∧ G.indeg v ≤ 2 := Iff.rfl

/-- Every pseudomolecule is loopless. -/
theorem IsPseudomolecule.isLoopless [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : IsPseudomolecule G) : G.IsLoopless := hG.1

/-- Every atom of a pseudomolecule has out-degree at most `2`. -/
theorem IsPseudomolecule.outdeg_le_two [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : IsPseudomolecule G) (v : V) : G.outdeg v ≤ 2 :=
  (hG.2 v).1

/-- Every atom of a pseudomolecule has in-degree at most `2`. -/
theorem IsPseudomolecule.indeg_le_two [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : IsPseudomolecule G) (v : V) : G.indeg v ≤ 2 :=
  (hG.2 v).2

/-- Every atom of a pseudomolecule has total degree at most `4`. -/
theorem IsPseudomolecule.totalDeg_le_four [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : IsPseudomolecule G) (v : V) : totalDeg G v ≤ 4 := by
  rw [totalDeg_def]
  have ho := hG.outdeg_le_two v
  have hi := hG.indeg_le_two v
  omega

/-- Undirected reachability between atoms `u` and `v` in `G`, generated by traversing bonds in
either orientation. -/
def UndirReach (G : DirectedMultigraph V E) (u v : V) : Prop :=
  Relation.ReflTransGen
    (fun x y ↦ ∃ e : E, (G.src e = x ∧ G.tgt e = y) ∨ (G.src e = y ∧ G.tgt e = x)) u v

/-- Definitional expansion of `UndirReach`. -/
theorem undirReach_def (G : DirectedMultigraph V E) (u v : V) :
    UndirReach G u v ↔
      Relation.ReflTransGen
        (fun x y ↦ ∃ e : E, (G.src e = x ∧ G.tgt e = y) ∨ (G.src e = y ∧ G.tgt e = x)) u v :=
  Iff.rfl

/-- Characterization of `UndirReach` in terms of adjacency in the underlying undirected multigraph
`G.toGraph`. -/
theorem undirReach_iff_toGraph (G : DirectedMultigraph V E) (u v : V) :
    UndirReach G u v ↔
      Relation.ReflTransGen (fun x y ↦ ∃ e : E, G.toGraph.IsLink e x y) u v := by
  rw [undirReach_def]
  have hrel :
      (fun x y ↦ ∃ e : E, (G.src e = x ∧ G.tgt e = y) ∨ (G.src e = y ∧ G.tgt e = x)) =
        (fun x y ↦ ∃ e : E, G.toGraph.IsLink e x y) := by
    funext x y
    exact propext (exists_congr fun e ↦ (G.toGraph_isLink e x y).symm)
  rw [hrel]

/-- Undirected reachability is reflexive. -/
theorem UndirReach.refl (G : DirectedMultigraph V E) (u : V) : UndirReach G u u :=
  Relation.ReflTransGen.refl

/-- Every bond witnesses undirected reachability from its source to its target. -/
theorem UndirReach.of_edge {G : DirectedMultigraph V E} (e : E) :
    UndirReach G (G.src e) (G.tgt e) :=
  Relation.ReflTransGen.single ⟨e, Or.inl ⟨rfl, rfl⟩⟩

/-- Every bond witnesses undirected reachability from its target to its source. -/
theorem UndirReach.of_edge_symm {G : DirectedMultigraph V E} (e : E) :
    UndirReach G (G.tgt e) (G.src e) :=
  Relation.ReflTransGen.single ⟨e, Or.inr ⟨rfl, rfl⟩⟩

/-- Undirected reachability is transitive. -/
theorem UndirReach.trans {G : DirectedMultigraph V E} {u v w : V}
    (huv : UndirReach G u v) (hvw : UndirReach G v w) : UndirReach G u w :=
  Relation.ReflTransGen.trans huv hvw

/-- Undirected reachability is symmetric. -/
theorem UndirReach.symm {G : DirectedMultigraph V E} {u v : V}
    (h : UndirReach G u v) : UndirReach G v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, hst | hts⟩
    · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨e, Or.inr hst⟩) ih
    · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨e, Or.inl hts⟩) ih

/-- Undirected reachability is an equivalence relation on atoms. -/
theorem undirReach_equivalence (G : DirectedMultigraph V E) : Equivalence (UndirReach G) where
  refl := UndirReach.refl G
  symm := UndirReach.symm
  trans := UndirReach.trans

/-- The setoid on atoms induced by undirected reachability. -/
def undirReachSetoid (G : DirectedMultigraph V E) : Setoid V where
  r := UndirReach G
  iseqv := undirReach_equivalence G

@[simp]
theorem undirReachSetoid_r (G : DirectedMultigraph V E) (u v : V) :
    (undirReachSetoid G).r u v ↔ UndirReach G u v := by rfl

/-- The type of undirected connected components of `G`, defined as the quotient of `V` by
undirected reachability. -/
abbrev ComponentSet (G : DirectedMultigraph V E) : Type _ :=
  Quotient (undirReachSetoid G)

/-- Two atoms lie in the same connected component if and only if they are undirectedly
reachable from each other. -/
@[simp]
theorem component_mk_eq_iff (G : DirectedMultigraph V E) (u v : V) :
    (Quotient.mk (undirReachSetoid G) u : ComponentSet G) =
      Quotient.mk (undirReachSetoid G) v ↔ UndirReach G u v :=
  Quotient.eq'

/-- Both endpoints of a bond lie in the same connected component. -/
theorem component_mk_src_eq_tgt (G : DirectedMultigraph V E) (e : E) :
    (Quotient.mk (undirReachSetoid G) (G.src e) : ComponentSet G) =
      Quotient.mk (undirReachSetoid G) (G.tgt e) :=
  (component_mk_eq_iff G _ _).mpr (UndirReach.of_edge e)

/-- The finite set of atoms belonging to a connected component `C` of `G`. -/
noncomputable def componentAtoms [Fintype V] (G : DirectedMultigraph V E)
    (C : ComponentSet G) : Finset V := by
  classical
  exact Finset.univ.filter (fun v : V ↦ Quotient.mk (undirReachSetoid G) v = C)

/-- An atom belongs to `componentAtoms G C` if and only if its quotient class equals `C`. -/
@[simp, grind =]
theorem mem_componentAtoms [Fintype V] (G : DirectedMultigraph V E)
    (C : ComponentSet G) (v : V) :
    v ∈ componentAtoms G C ↔ Quotient.mk (undirReachSetoid G) v = C := by
  classical
  simp [componentAtoms]

/-- A connected component `C` of `G` is *saturated* if every atom belonging to `C` has total
degree `4`. -/
def IsSaturatedComponent [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (C : ComponentSet G) : Prop :=
  ∀ v : V, Quotient.mk (undirReachSetoid G) v = C → totalDeg G v = 4

/-- Definitional expansion of `IsSaturatedComponent`. -/
theorem isSaturatedComponent_def [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (C : ComponentSet G) :
    IsSaturatedComponent G C ↔
      ∀ v : V, Quotient.mk (undirReachSetoid G) v = C → totalDeg G v = 4 := Iff.rfl

/-- Characterization of `IsSaturatedComponent`. -/
theorem isSaturatedComponent_iff [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (C : ComponentSet G) :
    IsSaturatedComponent G C ↔
      ∀ v : V, Quotient.mk (undirReachSetoid G) v = C → totalDeg G v = 4 := Iff.rfl

/-- A directed multigraph is a *molecule* if it is a pseudomolecule with no saturated connected
component. -/
def IsMolecule [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) : Prop :=
  IsPseudomolecule G ∧ ∀ C : ComponentSet G, ¬ IsSaturatedComponent G C

/-- Definitional expansion of `IsMolecule`. -/
theorem isMolecule_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    IsMolecule G ↔ IsPseudomolecule G ∧ ∀ C : ComponentSet G, ¬ IsSaturatedComponent G C :=
  Iff.rfl

/-- Characterization of `IsMolecule`. -/
theorem isMolecule_iff [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    IsMolecule G ↔ IsPseudomolecule G ∧ ∀ C : ComponentSet G, ¬ IsSaturatedComponent G C :=
  Iff.rfl

/-- Every molecule is a pseudomolecule. -/
theorem IsMolecule.isPseudomolecule [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : IsMolecule G) : IsPseudomolecule G := hG.1

/-- No connected component of a molecule is saturated. -/
theorem IsMolecule.not_isSaturatedComponent [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : IsMolecule G) (C : ComponentSet G) :
    ¬ IsSaturatedComponent G C := hG.2 C

/-- Every connected component of a molecule contains an atom of total degree strictly less than
`4`. -/
theorem IsMolecule.exists_totalDeg_lt_four_in_component [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : IsMolecule G) (C : ComponentSet G) :
    ∃ v : V, Quotient.mk (undirReachSetoid G) v = C ∧ totalDeg G v < 4 := by
  have hns : ¬ IsSaturatedComponent G C := hG.not_isSaturatedComponent C
  rw [isSaturatedComponent_def] at hns
  push Not at hns
  rcases hns with ⟨v, hvC, hvne⟩
  exact ⟨v, hvC, lt_of_le_of_ne (hG.isPseudomolecule.totalDeg_le_four v) hvne⟩

/-- A directed multigraph is *connected* if its atom set is nonempty and every pair of atoms is
connected by an undirected walk. -/
def IsConnected (G : DirectedMultigraph V E) : Prop :=
  Nonempty V ∧ ∀ u v : V, UndirReach G u v

/-- Definitional expansion of `IsConnected`. -/
theorem isConnected_def (G : DirectedMultigraph V E) :
    IsConnected G ↔ Nonempty V ∧ ∀ u v : V, UndirReach G u v := Iff.rfl

/-- Characterization of `IsConnected`. -/
theorem isConnected_iff (G : DirectedMultigraph V E) :
    IsConnected G ↔ Nonempty V ∧ ∀ u v : V, UndirReach G u v := Iff.rfl

/-- A connected directed multigraph has at least one atom. -/
theorem IsConnected.nonempty {G : DirectedMultigraph V E} (hG : IsConnected G) : Nonempty V :=
  hG.1

/-- In a connected directed multigraph, any two atoms are undirectedly reachable. -/
theorem IsConnected.undirReach {G : DirectedMultigraph V E} (hG : IsConnected G) (u v : V) :
    UndirReach G u v := hG.2 u v

/-- The component set of a connected directed multigraph is a subsingleton. -/
theorem IsConnected.subsingleton_componentSet {G : DirectedMultigraph V E} (hG : IsConnected G) :
    Subsingleton (ComponentSet G) where
  allEq := by
    intro C₁ C₂
    refine Quotient.inductionOn₂ C₁ C₂ fun u v ↦ ?_
    exact (component_mk_eq_iff G u v).mpr (hG.undirReach u v)

end Structure

/-! ### Graph Invariants and Atomic Groups -/

section Invariants

variable {V E : Type*}

/-- Number of atoms (vertices) of `G`. -/
def atomCount [Fintype V] (_G : DirectedMultigraph V E) : ℕ :=
  Fintype.card V

/-- Definitional expansion of `atomCount`. -/
@[simp, grind =]
theorem atomCount_def [Fintype V] (G : DirectedMultigraph V E) :
    atomCount G = Fintype.card V := by rfl

/-- Number of bonds (directed edges) of `G`. -/
def bondCount [Fintype E] (_G : DirectedMultigraph V E) : ℕ :=
  Fintype.card E

/-- Definitional expansion of `bondCount`. -/
@[simp, grind =]
theorem bondCount_def [Fintype E] (G : DirectedMultigraph V E) :
    bondCount G = Fintype.card E := by rfl

/-- Number of undirected connected components of `G`. -/
noncomputable def componentCount (G : DirectedMultigraph V E) : ℕ :=
  Nat.card (ComponentSet G)

/-- Definitional expansion of `componentCount`. -/
theorem componentCount_def (G : DirectedMultigraph V E) :
    componentCount G = Nat.card (ComponentSet G) := by rfl

/-- A finite directed multigraph has a finite set of connected components. -/
theorem finite_componentSet [Finite V] (G : DirectedMultigraph V E) :
    Finite (ComponentSet G) :=
  Finite.of_surjective (Quotient.mk (undirReachSetoid G)) Quotient.mk_surjective

/-- Every nonempty finite directed multigraph has at least one connected component. -/
theorem componentCount_pos [Finite V] [Nonempty V] (G : DirectedMultigraph V E) :
    0 < componentCount G := by
  have : Finite (ComponentSet G) := finite_componentSet G
  have : Nonempty (ComponentSet G) :=
    ⟨Quotient.mk (undirReachSetoid G) (Classical.arbitrary V)⟩
  rw [componentCount_def]
  exact Nat.card_pos

/-- The number of connected components never exceeds the number of atoms. -/
theorem componentCount_le_atomCount [Fintype V] (G : DirectedMultigraph V E) :
    componentCount G ≤ atomCount G := by
  rw [componentCount_def, atomCount_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (Quotient.mk (undirReachSetoid G)) Quotient.mk_surjective

/-- A finite directed multigraph has exactly one connected component if and only if it is
connected. -/
theorem componentCount_eq_one_iff [Finite V] (G : DirectedMultigraph V E) :
    componentCount G = 1 ↔ IsConnected G := by
  have : Finite (ComponentSet G) := finite_componentSet G
  rw [componentCount_def, Nat.card_eq_one_iff_unique, isConnected_def]
  constructor
  · rintro ⟨hsub, ⟨C⟩⟩
    refine Quotient.inductionOn C fun v₀ ↦ ?_
    refine ⟨⟨v₀⟩, fun u v ↦ ?_⟩
    exact (component_mk_eq_iff G u v).mp (hsub.allEq _ _)
  · rintro ⟨⟨v₀⟩, hreach⟩
    refine ⟨?_, ⟨Quotient.mk (undirReachSetoid G) v₀⟩⟩
    exact ⟨fun C₁ C₂ ↦ Quotient.inductionOn₂ C₁ C₂ fun u v ↦
      (component_mk_eq_iff G u v).mpr (hreach u v)⟩

/-- A connected finite directed multigraph has component count `1`. -/
theorem IsConnected.componentCount_eq_one [Finite V]
    {G : DirectedMultigraph V E} (hG : IsConnected G) :
    componentCount G = 1 :=
  (componentCount_eq_one_iff G).mpr hG

/-- The combinatorial Euler characteristic `χ = E - V + F` (cycle rank / genus count) of a finite
directed multigraph, where `E` is the bond count, `V` is the atom count, and `F` is the
connected component count. -/
noncomputable def eulerChar [Fintype V] [Fintype E] (G : DirectedMultigraph V E) : ℤ :=
  (Fintype.card E : ℤ) - (Fintype.card V : ℤ) + (componentCount G : ℤ)

/-- Definitional expansion of `eulerChar`. -/
theorem eulerChar_def [Fintype V] [Fintype E] (G : DirectedMultigraph V E) :
    eulerChar G = (Fintype.card E : ℤ) - (Fintype.card V : ℤ) + (componentCount G : ℤ) := by rfl

/-- Expression of `eulerChar` in terms of `bondCount`, `atomCount`, and `componentCount`. -/
theorem eulerChar_eq_counts [Fintype V] [Fintype E] (G : DirectedMultigraph V E) :
    eulerChar G = (bondCount G : ℤ) - (atomCount G : ℤ) + (componentCount G : ℤ) := by rfl

/-- For a connected finite directed multigraph, `eulerChar G = E - V + 1`. -/
theorem IsConnected.eulerChar_eq [Fintype V] [Fintype E]
    {G : DirectedMultigraph V E} (hG : IsConnected G) :
    eulerChar G = (Fintype.card E : ℤ) - (Fintype.card V : ℤ) + 1 := by
  rw [eulerChar_def, hG.componentCount_eq_one, Nat.cast_one]

/-- The *atomic group* induced by a subset of atoms `S ⊆ V`: its atoms are the elements of `S`,
and its bonds are all bonds of `G` with both endpoints in `S`. -/
def atomicGroup (G : DirectedMultigraph V E) (S : Set V) :
    DirectedMultigraph S {e : E // G.src e ∈ S ∧ G.tgt e ∈ S} where
  src := fun e ↦ ⟨G.src e.1, e.2.1⟩
  tgt := fun e ↦ ⟨G.tgt e.1, e.2.2⟩

/-- Definitional unfolding of `atomicGroup`. -/
theorem atomicGroup_def (G : DirectedMultigraph V E) (S : Set V) :
    atomicGroup G S =
      { src := fun e ↦ ⟨G.src e.1, e.2.1⟩, tgt := fun e ↦ ⟨G.tgt e.1, e.2.2⟩ } := by rfl

/-- Source atom of a bond in an atomic group. -/
@[simp, grind =]
theorem atomicGroup_src (G : DirectedMultigraph V E) (S : Set V)
    (e : {e : E // G.src e ∈ S ∧ G.tgt e ∈ S}) :
    (atomicGroup G S).src e = ⟨G.src e.1, e.2.1⟩ := by rfl

/-- Target atom of a bond in an atomic group. -/
@[simp, grind =]
theorem atomicGroup_tgt (G : DirectedMultigraph V E) (S : Set V)
    (e : {e : E // G.src e ∈ S ∧ G.tgt e ∈ S}) :
    (atomicGroup G S).tgt e = ⟨G.tgt e.1, e.2.2⟩ := by rfl

/-- Every atomic group of a loopless directed multigraph is loopless. -/
theorem isLoopless_atomicGroup {G : DirectedMultigraph V E}
    (hG : G.IsLoopless) (S : Set V) :
    (atomicGroup G S).IsLoopless := by
  intro e he
  exact hG e.1 (congrArg Subtype.val he)

/-- Out-degrees in an atomic group are bounded above by out-degrees in the ambient multigraph. -/
theorem outdeg_atomicGroup_le [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (S : Set V)
    [Fintype {e : E // G.src e ∈ S ∧ G.tgt e ∈ S}] (v : S) :
    (atomicGroup G S).outdeg v ≤ G.outdeg v.1 := by
  rw [DirectedMultigraph.outdeg_def, DirectedMultigraph.outdeg_def]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
  · intro e he
    rw [Finset.mem_coe, DirectedMultigraph.mem_outEdges] at he ⊢
    exact congrArg Subtype.val he
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h

/-- In-degrees in an atomic group are bounded above by in-degrees in the ambient multigraph. -/
theorem indeg_atomicGroup_le [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (S : Set V)
    [Fintype {e : E // G.src e ∈ S ∧ G.tgt e ∈ S}] (v : S) :
    (atomicGroup G S).indeg v ≤ G.indeg v.1 := by
  rw [DirectedMultigraph.indeg_def, DirectedMultigraph.indeg_def]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
  · intro e he
    rw [Finset.mem_coe, DirectedMultigraph.mem_inEdges] at he ⊢
    exact congrArg Subtype.val he
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h

/-- Total degrees in an atomic group are bounded above by total degrees in the ambient
multigraph. -/
theorem totalDeg_atomicGroup_le [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (S : Set V)
    [Fintype {e : E // G.src e ∈ S ∧ G.tgt e ∈ S}] (v : S) :
    totalDeg (atomicGroup G S) v ≤ totalDeg G v.1 := by
  rw [totalDeg_def, totalDeg_def]
  exact Nat.add_le_add (outdeg_atomicGroup_le G S v) (indeg_atomicGroup_le G S v)

/-- Every atomic group of a pseudomolecule is again a pseudomolecule. -/
theorem isPseudomolecule_atomicGroup [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : IsPseudomolecule G) (S : Set V)
    [Fintype {e : E // G.src e ∈ S ∧ G.tgt e ∈ S}] :
    IsPseudomolecule (atomicGroup G S) := by
  refine ⟨isLoopless_atomicGroup hG.isLoopless S, fun v ↦ ⟨?_, ?_⟩⟩
  · exact le_trans (outdeg_atomicGroup_le G S v) (hG.outdeg_le_two v.1)
  · exact le_trans (indeg_atomicGroup_le G S v) (hG.indeg_le_two v.1)

end Invariants

/-! ### Bond Labels and Labeled Molecules -/

section Labeled

/-- Structural label of a bond in a labeled molecule: parent-child (`pc`) or leaf-parent (`lp`). -/
inductive BondLabel : Type
  | pc
  | lp
  deriving DecidableEq, Repr

/-- Role of an endpoint atom on a bond: `parent` or `child`. -/
inductive EndpointRole : Type
  | parent
  | child
  deriving DecidableEq, Repr

/-- A directed multigraph equipped with bond labels (`pc` / `lp`) and endpoint roles
(`parent` / `child`) such that every `pc` bond connects a `parent` endpoint to a `child`
endpoint. -/
@[ext]
structure LabeledMolecule (V E : Type*) extends DirectedMultigraph V E where
  /-- Label (`pc` or `lp`) assigned to each bond. -/
  bondLabel : E → BondLabel
  /-- Endpoint role at the source atom of each bond. -/
  srcRole : E → EndpointRole
  /-- Endpoint role at the target atom of each bond. -/
  tgtRole : E → EndpointRole
  /-- Every `pc` bond assigns opposite roles to its source and target endpoints. -/
  pc_opposite_roles : ∀ e : E, bondLabel e = .pc → srcRole e ≠ tgtRole e

/-- Every `pc` bond has one `parent` endpoint and one `child` endpoint. -/
theorem LabeledMolecule.pc_roles_pair {V E : Type*} (M : LabeledMolecule V E) {e : E}
    (h : M.bondLabel e = .pc) :
    (M.srcRole e = .parent ∧ M.tgtRole e = .child) ∨
      (M.srcRole e = .child ∧ M.tgtRole e = .parent) := by
  have hne := M.pc_opposite_roles e h
  cases hs : M.srcRole e <;> cases ht : M.tgtRole e
  · exact (hne (hs.trans ht.symm)).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hne (hs.trans ht.symm)).elim

end Labeled

/-! ### Bond Decorations, Kirchhoff Conservation, and Quadratic Resonances -/

section Decorations

variable {V E A : Type*}

/-- Net signed flow at atom `v` induced by bond assignments `k : E → A`, given by the sum over
outgoing bonds minus the sum over incoming bonds. -/
def bondFlow [AddCommGroup A] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (k : E → A) (v : V) : A :=
  ∑ e ∈ G.outEdges v, k e - ∑ e ∈ G.inEdges v, k e

/-- Definitional expansion of `bondFlow`. -/
theorem bondFlow_def [AddCommGroup A] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (k : E → A) (v : V) :
    bondFlow G k v = ∑ e ∈ G.outEdges v, k e - ∑ e ∈ G.inEdges v, k e := by rfl

/-- The zero bond assignment induces zero flow at every atom. -/
@[simp]
theorem bondFlow_zero [AddCommGroup A] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (v : V) :
    bondFlow G (0 : E → A) v = 0 := by
  simp [bondFlow_def]

/-- Bond flow is additive in the bond assignment. -/
theorem bondFlow_add [AddCommGroup A] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (k₁ k₂ : E → A) (v : V) :
    bondFlow G (k₁ + k₂) v = bondFlow G k₁ v + bondFlow G k₂ v := by
  simp only [bondFlow_def, Pi.add_apply, Finset.sum_add_distrib]
  abel

/-- Bond flow commutes with negation of the bond assignment. -/
theorem bondFlow_neg [AddCommGroup A] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (k : E → A) (v : V) :
    bondFlow G (-k) v = -bondFlow G k v := by
  simp only [bondFlow_def, Pi.neg_apply, Finset.sum_neg_distrib]
  abel

/-- Bond flow is subtractive in the bond assignment. -/
theorem bondFlow_sub [AddCommGroup A] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (k₁ k₂ : E → A) (v : V) :
    bondFlow G (k₁ - k₂) v = bondFlow G k₁ v - bondFlow G k₂ v := by
  rw [sub_eq_add_neg, bondFlow_add, bondFlow_neg, ← sub_eq_add_neg]

private theorem sum_outEdges_eq_sum_univ [AddCommGroup A] [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (k : E → A) :
    ∑ v : V, ∑ e ∈ G.outEdges v, k e = ∑ e : E, k e := by
  simp only [DirectedMultigraph.outEdges_def]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) k

private theorem sum_inEdges_eq_sum_univ [AddCommGroup A] [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (k : E → A) :
    ∑ v : V, ∑ e ∈ G.inEdges v, k e = ∑ e : E, k e := by
  simp only [DirectedMultigraph.inEdges_def]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) k

/-- **Global Kirchhoff conservation**: for any finite directed multigraph `G` and any abelian-group
bond assignment `k`, the sum of net bond flows over all atoms vanishes. -/
theorem sum_bondFlow_eq_zero [AddCommGroup A] [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (k : E → A) :
    ∑ v : V, bondFlow G k v = 0 := by
  simp only [bondFlow_def, Finset.sum_sub_distrib,
    sum_outEdges_eq_sum_univ, sum_inEdges_eq_sum_univ, sub_self]

/-- **Component-wise Kirchhoff conservation**: for every connected component `C` of a finite
directed multigraph `G`, the sum of net bond flows over all atoms in `C` vanishes. -/
theorem sum_bondFlow_component_eq_zero [AddCommGroup A] [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (k : E → A) (C : ComponentSet G) :
    ∑ v ∈ componentAtoms G C, bondFlow G k v = 0 := by
  classical
  let sE : Finset E :=
    Finset.univ.filter (fun e : E ↦ Quotient.mk (undirReachSetoid G) (G.src e) = C)
  have hout : ∑ v ∈ componentAtoms G C, ∑ e ∈ G.outEdges v, k e = ∑ e ∈ sE, k e := by
    have hfilt : ∀ v ∈ componentAtoms G C,
        G.outEdges v = sE.filter (fun e ↦ G.src e = v) := by
      intro v hv
      rw [mem_componentAtoms] at hv
      ext e
      simp only [DirectedMultigraph.mem_outEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        sE]
      exact ⟨fun hs ↦ ⟨hs.symm ▸ hv, hs⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hfilt v hv]]
    exact Finset.sum_fiberwise_of_maps_to (fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sE] at he
      exact (mem_componentAtoms G C _).mpr he) k
  have hin : ∑ v ∈ componentAtoms G C, ∑ e ∈ G.inEdges v, k e = ∑ e ∈ sE, k e := by
    have hfilt : ∀ v ∈ componentAtoms G C,
        G.inEdges v = sE.filter (fun e ↦ G.tgt e = v) := by
      intro v hv
      rw [mem_componentAtoms] at hv
      ext e
      simp only [DirectedMultigraph.mem_inEdges, Finset.mem_filter, Finset.mem_univ, true_and, sE]
      exact ⟨fun ht ↦ ⟨(component_mk_src_eq_tgt G e).trans (ht.symm ▸ hv), ht⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hfilt v hv]]
    exact Finset.sum_fiberwise_of_maps_to (fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sE] at he
      exact (mem_componentAtoms G C _).mpr ((component_mk_src_eq_tgt G e).symm.trans he)) k
  simp only [bondFlow_def, Finset.sum_sub_distrib]
  rw [hout, hin, sub_self]

/-- A bond assignment `k : E → A` is a *molecule decoration* with atom boundary parameters
`c : V → A` if every degree-`4` atom has vanishing boundary parameter (`c v = 0`) and Kirchhoff's
law `bondFlow G k v = c v` holds at every atom `v`. -/
def IsMoleculeDecoration [AddCommGroup A] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (c : V → A) (k : E → A) : Prop :=
  (∀ v : V, totalDeg G v = 4 → c v = 0) ∧ ∀ v : V, bondFlow G k v = c v

/-- Definitional expansion of `IsMoleculeDecoration`. -/
theorem isMoleculeDecoration_def [AddCommGroup A] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (c : V → A) (k : E → A) :
    IsMoleculeDecoration G c k ↔
      (∀ v : V, totalDeg G v = 4 → c v = 0) ∧ ∀ v : V, bondFlow G k v = c v := Iff.rfl

/-- Characterization of `IsMoleculeDecoration`. -/
theorem isMoleculeDecoration_iff [AddCommGroup A] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (c : V → A) (k : E → A) :
    IsMoleculeDecoration G c k ↔
      (∀ v : V, totalDeg G v = 4 → c v = 0) ∧ ∀ v : V, bondFlow G k v = c v := Iff.rfl

/-- If `k` is a molecule decoration with boundary parameters `c`, then the boundary parameters sum
to zero over all atoms. -/
theorem IsMoleculeDecoration.sum_boundary_eq_zero [AddCommGroup A] [Fintype V] [Fintype E]
    [DecidableEq V] {G : DirectedMultigraph V E} {c : V → A} {k : E → A}
    (h : IsMoleculeDecoration G c k) :
    ∑ v : V, c v = 0 := by
  have hcongr : ∑ v : V, c v = ∑ v : V, bondFlow G k v :=
    Finset.sum_congr rfl fun v _ ↦ (h.2 v).symm
  rw [hcongr, sum_bondFlow_eq_zero]

/-- If `k` is a molecule decoration with boundary parameters `c`, then the boundary parameters sum
to zero over every connected component. -/
theorem IsMoleculeDecoration.sum_boundary_component_eq_zero [AddCommGroup A] [Fintype V]
    [Fintype E] [DecidableEq V] {G : DirectedMultigraph V E} {c : V → A} {k : E → A}
    (h : IsMoleculeDecoration G c k) (C : ComponentSet G) :
    ∑ v ∈ componentAtoms G C, c v = 0 := by
  have hcongr :
      ∑ v ∈ componentAtoms G C, c v = ∑ v ∈ componentAtoms G C, bondFlow G k v :=
    Finset.sum_congr rfl fun v _ ↦ (h.2 v).symm
  rw [hcongr, sum_bondFlow_component_eq_zero]

/-- Quadratic resonance energy `Γ_v` at atom `v` for Euclidean bond vectors
`k : E → EuclideanSpace ℝ (Fin d)`, defined as the signed sum of squared norms over outgoing
minus incoming bonds. -/
noncomputable def atomResonance [Fintype E] [DecidableEq V] {d : ℕ}
    (G : DirectedMultigraph V E) (k : E → EuclideanSpace ℝ (Fin d)) (v : V) : ℝ :=
  ∑ e ∈ G.outEdges v, ‖k e‖ ^ 2 - ∑ e ∈ G.inEdges v, ‖k e‖ ^ 2

/-- Definitional expansion of `atomResonance`. -/
theorem atomResonance_def [Fintype E] [DecidableEq V] {d : ℕ}
    (G : DirectedMultigraph V E) (k : E → EuclideanSpace ℝ (Fin d)) (v : V) :
    atomResonance G k v = ∑ e ∈ G.outEdges v, ‖k e‖ ^ 2 - ∑ e ∈ G.inEdges v, ‖k e‖ ^ 2 := by rfl

/-- The quadratic resonance energy is the scalar bond flow of the squared bond norms. -/
theorem atomResonance_eq_bondFlow [Fintype E] [DecidableEq V] {d : ℕ}
    (G : DirectedMultigraph V E) (k : E → EuclideanSpace ℝ (Fin d)) (v : V) :
    atomResonance G k v = bondFlow G (fun e ↦ ‖k e‖ ^ 2) v := by rfl

/-- **Global resonance energy conservation**: for any finite directed multigraph `G` and any
Euclidean bond vectors `k`, the sum of quadratic resonance energies over all atoms vanishes. -/
theorem sum_atomResonance_eq_zero [Fintype V] [Fintype E] [DecidableEq V] {d : ℕ}
    (G : DirectedMultigraph V E) (k : E → EuclideanSpace ℝ (Fin d)) :
    ∑ v : V, atomResonance G k v = 0 := by
  simp only [atomResonance_eq_bondFlow, sum_bondFlow_eq_zero]

/-- **Component-wise resonance energy conservation**: the sum of quadratic resonance energies
over every connected component vanishes. -/
theorem sum_atomResonance_component_eq_zero [Fintype V] [Fintype E] [DecidableEq V] {d : ℕ}
    (G : DirectedMultigraph V E) (k : E → EuclideanSpace ℝ (Fin d)) (C : ComponentSet G) :
    ∑ v ∈ componentAtoms G C, atomResonance G k v = 0 := by
  simp only [atomResonance_eq_bondFlow, sum_bondFlow_component_eq_zero]

/-- A Euclidean bond assignment `k` is a *restricted decoration* with boundary parameters `c`,
resonance targets `β`, resonance window radius `R`, and reference bond vectors `k₀` if it is a
molecule decoration satisfying `|Γ_v - β_v| ≤ R` at every atom `v` and `‖k_e - k₀_e‖ ≤ 1` on
every bond `e`. -/
def IsRestrictedDecoration [Fintype E] [DecidableEq V] {d : ℕ}
    (G : DirectedMultigraph V E)
    (c : V → EuclideanSpace ℝ (Fin d)) (β : V → ℝ) (R : ℝ)
    (k₀ k : E → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsMoleculeDecoration G c k ∧
    (∀ v : V, |atomResonance G k v - β v| ≤ R) ∧
    ∀ e : E, ‖k e - k₀ e‖ ≤ 1

/-- Definitional expansion of `IsRestrictedDecoration`. -/
theorem isRestrictedDecoration_def [Fintype E] [DecidableEq V] {d : ℕ}
    (G : DirectedMultigraph V E)
    (c : V → EuclideanSpace ℝ (Fin d)) (β : V → ℝ) (R : ℝ)
    (k₀ k : E → EuclideanSpace ℝ (Fin d)) :
    IsRestrictedDecoration G c β R k₀ k ↔
      IsMoleculeDecoration G c k ∧
        (∀ v : V, |atomResonance G k v - β v| ≤ R) ∧
        ∀ e : E, ‖k e - k₀ e‖ ≤ 1 := Iff.rfl

/-- Characterization of `IsRestrictedDecoration`. -/
theorem isRestrictedDecoration_iff [Fintype E] [DecidableEq V] {d : ℕ}
    (G : DirectedMultigraph V E)
    (c : V → EuclideanSpace ℝ (Fin d)) (β : V → ℝ) (R : ℝ)
    (k₀ k : E → EuclideanSpace ℝ (Fin d)) :
    IsRestrictedDecoration G c β R k₀ k ↔
      IsMoleculeDecoration G c k ∧
        (∀ v : V, |atomResonance G k v - β v| ≤ R) ∧
        ∀ e : E, ‖k e - k₀ e‖ ≤ 1 := Iff.rfl

/-- Every restricted decoration is a molecule decoration. -/
theorem IsRestrictedDecoration.isMoleculeDecoration [Fintype E] [DecidableEq V] {d : ℕ}
    {G : DirectedMultigraph V E} {c : V → EuclideanSpace ℝ (Fin d)} {β : V → ℝ} {R : ℝ}
    {k₀ k : E → EuclideanSpace ℝ (Fin d)} (h : IsRestrictedDecoration G c β R k₀ k) :
    IsMoleculeDecoration G c k := h.1

/-- Resonance window bound for a restricted decoration. -/
theorem IsRestrictedDecoration.resonance_bound [Fintype E] [DecidableEq V] {d : ℕ}
    {G : DirectedMultigraph V E} {c : V → EuclideanSpace ℝ (Fin d)} {β : V → ℝ} {R : ℝ}
    {k₀ k : E → EuclideanSpace ℝ (Fin d)} (h : IsRestrictedDecoration G c β R k₀ k) (v : V) :
    |atomResonance G k v - β v| ≤ R := h.2.1 v

/-- Unit-ball localization bound for a restricted decoration. -/
theorem IsRestrictedDecoration.bond_dist_le_one [Fintype E] [DecidableEq V] {d : ℕ}
    {G : DirectedMultigraph V E} {c : V → EuclideanSpace ℝ (Fin d)} {β : V → ℝ} {R : ℝ}
    {k₀ k : E → EuclideanSpace ℝ (Fin d)} (h : IsRestrictedDecoration G c β R k₀ k) (e : E) :
    ‖k e - k₀ e‖ ≤ 1 := h.2.2 e

end Decorations

/-! ### Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: a two-atom, three-bond directed multigraph with two bonds `0 → 1` and one
bond `1 → 0`. Both atoms have total degree `3`, making it a connected molecule with Euler
characteristic `2`. -/
def tripleBondMolecule : DirectedMultigraph (Fin 2) (Fin 3) where
  src := fun e ↦ if e = 2 then 1 else 0
  tgt := fun e ↦ if e = 2 then 0 else 1

/-- Definitional unfolding of `tripleBondMolecule`. -/
theorem tripleBondMolecule_def :
    tripleBondMolecule =
      { src := fun e : Fin 3 ↦ if e = 2 then (1 : Fin 2) else 0
        tgt := fun e : Fin 3 ↦ if e = 2 then (0 : Fin 2) else 1 } := by rfl

@[simp, grind =]
theorem tripleBondMolecule_src (e : Fin 3) :
    tripleBondMolecule.src e = if e = 2 then 1 else 0 := by rfl

@[simp, grind =]
theorem tripleBondMolecule_tgt (e : Fin 3) :
    tripleBondMolecule.tgt e = if e = 2 then 0 else 1 := by rfl

/-- Both atoms of `tripleBondMolecule` have total degree `3`. -/
theorem totalDeg_tripleBondMolecule (v : Fin 2) : totalDeg tripleBondMolecule v = 3 := by
  fin_cases v <;> decide +kernel

/-- `tripleBondMolecule` is a pseudomolecule. -/
theorem isPseudomolecule_tripleBondMolecule : IsPseudomolecule tripleBondMolecule := by
  refine ⟨?_, ?_⟩
  · intro e
    fin_cases e <;> decide
  · intro v
    fin_cases v <;> decide +kernel

/-- `tripleBondMolecule` is connected. -/
theorem isConnected_tripleBondMolecule : IsConnected tripleBondMolecule := by
  refine ⟨⟨0⟩, fun u v ↦ ?_⟩
  have h01 : UndirReach tripleBondMolecule 0 1 := UndirReach.of_edge (0 : Fin 3)
  fin_cases u <;> fin_cases v
  · exact UndirReach.refl _ _
  · exact h01
  · exact h01.symm
  · exact UndirReach.refl _ _

/-- `tripleBondMolecule` is a molecule (no saturated component). -/
theorem isMolecule_tripleBondMolecule : IsMolecule tripleBondMolecule := by
  refine ⟨isPseudomolecule_tripleBondMolecule, fun C hsat ↦ ?_⟩
  refine Quotient.inductionOn C (fun v hsat ↦ ?_) hsat
  have h4 : totalDeg tripleBondMolecule v = 4 := hsat v rfl
  have h3 : totalDeg tripleBondMolecule v = 3 := totalDeg_tripleBondMolecule v
  omega

/-- `tripleBondMolecule` has exactly `1` connected component. -/
theorem componentCount_tripleBondMolecule : componentCount tripleBondMolecule = 1 :=
  isConnected_tripleBondMolecule.componentCount_eq_one

/-- The Euler characteristic of `tripleBondMolecule` is `3 - 2 + 1 = 2`. -/
theorem eulerChar_tripleBondMolecule : eulerChar tripleBondMolecule = 2 := by
  rw [eulerChar_def, componentCount_tripleBondMolecule]
  norm_num

/-- Nonzero integer bond decoration witnessing `IsMoleculeDecoration` on `tripleBondMolecule`. -/
theorem exists_nonzero_decoration_tripleBondMolecule :
    ∃ (c : Fin 2 → ℤ) (k : Fin 3 → ℤ),
      c ≠ 0 ∧ k ≠ 0 ∧ IsMoleculeDecoration tripleBondMolecule c k := by
  let k : Fin 3 → ℤ := fun _ ↦ 1
  let c : Fin 2 → ℤ := fun v ↦ if v = 0 then 1 else -1
  refine ⟨c, k, ?_, ?_, ?_, ?_⟩
  · intro hc
    have h0 : c 0 = 0 := congrFun hc 0
    simp [c] at h0
  · intro hk
    have h0 : k 0 = 0 := congrFun hk 0
    simp [k] at h0
  · intro v hv
    have h3 : totalDeg tripleBondMolecule v = 3 := totalDeg_tripleBondMolecule v
    omega
  · intro v
    fin_cases v <;> decide +kernel

/-- Concrete Euclidean restricted decoration witnessing `IsRestrictedDecoration` on
`tripleBondMolecule`. -/
theorem exists_nonzero_restrictedDecoration_tripleBondMolecule :
    ∃ (c : Fin 2 → EuclideanSpace ℝ (Fin 1)) (β : Fin 2 → ℝ)
      (k : Fin 3 → EuclideanSpace ℝ (Fin 1)),
      k ≠ 0 ∧ IsRestrictedDecoration tripleBondMolecule c β 0 k k := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let k : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e0
  let c : Fin 2 → EuclideanSpace ℝ (Fin 1) := bondFlow tripleBondMolecule k
  let β : Fin 2 → ℝ := atomResonance tripleBondMolecule k
  refine ⟨c, β, k, ?_, ⟨?_, fun _ ↦ rfl⟩, ?_, ?_⟩
  · intro hk
    have h0 : (k 0) 0 = 0 := by
      have := congrFun hk 0
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) this
    simp [k, e0] at h0
  · intro v hv
    have h3 := totalDeg_tripleBondMolecule v
    omega
  · intro v
    simp [β]
  · intro e
    simp

/-- Concrete `LabeledMolecule` structure on `tripleBondMolecule` with two `pc` bonds and one
`lp` bond. -/
@[expose] def tripleBondLabeledMolecule : LabeledMolecule (Fin 2) (Fin 3) where
  toDirectedMultigraph := tripleBondMolecule
  bondLabel := fun e ↦ if e = 2 then .lp else .pc
  srcRole := fun _ ↦ .parent
  tgtRole := fun e ↦ if e = 2 then .parent else .child
  pc_opposite_roles := by
    intro e he
    fin_cases e <;> simp_all

/-- Definitional unfolding of `tripleBondLabeledMolecule`. -/
theorem tripleBondLabeledMolecule_def :
    tripleBondLabeledMolecule =
      { toDirectedMultigraph := tripleBondMolecule
        bondLabel := fun e ↦ if e = 2 then .lp else .pc
        srcRole := fun _ ↦ .parent
        tgtRole := fun e ↦ if e = 2 then .parent else .child
        pc_opposite_roles := tripleBondLabeledMolecule.pc_opposite_roles } := by rfl

@[simp, grind =]
theorem tripleBondLabeledMolecule_toDirectedMultigraph :
    tripleBondLabeledMolecule.toDirectedMultigraph = tripleBondMolecule := by rfl

@[simp, grind =]
theorem tripleBondLabeledMolecule_bondLabel (e : Fin 3) :
    tripleBondLabeledMolecule.bondLabel e = if e = 2 then .lp else .pc := by rfl

@[simp, grind =]
theorem tripleBondLabeledMolecule_srcRole (e : Fin 3) :
    tripleBondLabeledMolecule.srcRole e = .parent := by rfl

@[simp, grind =]
theorem tripleBondLabeledMolecule_tgtRole (e : Fin 3) :
    tripleBondLabeledMolecule.tgtRole e = if e = 2 then .parent else .child := by rfl

/-- Negative witness: a two-atom, four-bond directed multigraph with two bonds `0 → 1` and two
bonds `1 → 0`. It is a pseudomolecule whose unique component is saturated (all atoms have total
degree `4`), hence it is not a molecule. -/
def quadBondPseudomolecule : DirectedMultigraph (Fin 2) (Fin 4) where
  src := fun e ↦ if e.1 < 2 then 0 else 1
  tgt := fun e ↦ if e.1 < 2 then 1 else 0

/-- Definitional unfolding of `quadBondPseudomolecule`. -/
theorem quadBondPseudomolecule_def :
    quadBondPseudomolecule =
      { src := fun e : Fin 4 ↦ if e.1 < 2 then (0 : Fin 2) else 1
        tgt := fun e : Fin 4 ↦ if e.1 < 2 then (1 : Fin 2) else 0 } := by rfl

@[simp, grind =]
theorem quadBondPseudomolecule_src (e : Fin 4) :
    quadBondPseudomolecule.src e = if e.1 < 2 then 0 else 1 := by rfl

@[simp, grind =]
theorem quadBondPseudomolecule_tgt (e : Fin 4) :
    quadBondPseudomolecule.tgt e = if e.1 < 2 then 1 else 0 := by rfl

/-- Both atoms of `quadBondPseudomolecule` have total degree `4`. -/
theorem totalDeg_quadBondPseudomolecule (v : Fin 2) :
    totalDeg quadBondPseudomolecule v = 4 := by
  fin_cases v <;> decide +kernel

/-- `quadBondPseudomolecule` is a pseudomolecule. -/
theorem isPseudomolecule_quadBondPseudomolecule :
    IsPseudomolecule quadBondPseudomolecule := by
  refine ⟨?_, ?_⟩
  · intro e
    fin_cases e <;> decide
  · intro v
    fin_cases v <;> decide +kernel

/-- `quadBondPseudomolecule` is not a molecule because its component is saturated. -/
theorem not_isMolecule_quadBondPseudomolecule :
    ¬ IsMolecule quadBondPseudomolecule := by
  intro hmol
  refine hmol.not_isSaturatedComponent (Quotient.mk (undirReachSetoid quadBondPseudomolecule) 0) ?_
  intro v _
  exact totalDeg_quadBondPseudomolecule v

/-- Negative witness: a single-atom directed multigraph with one self-loop. -/
def selfLoopDigraph : DirectedMultigraph Unit Unit where
  src := fun _ ↦ ()
  tgt := fun _ ↦ ()

/-- Definitional unfolding of `selfLoopDigraph`. -/
theorem selfLoopDigraph_def :
    selfLoopDigraph = { src := fun _ : Unit ↦ (), tgt := fun _ : Unit ↦ () } := by rfl

@[simp, grind =]
theorem selfLoopDigraph_src (e : Unit) : selfLoopDigraph.src e = () := by rfl

@[simp, grind =]
theorem selfLoopDigraph_tgt (e : Unit) : selfLoopDigraph.tgt e = () := by rfl

/-- `selfLoopDigraph` is not a pseudomolecule because its unique bond is a loop. -/
theorem not_isPseudomolecule_selfLoopDigraph : ¬ IsPseudomolecule selfLoopDigraph := by
  intro h
  exact h.isLoopless () rfl

end Witnesses

end FeynmanMolecule
