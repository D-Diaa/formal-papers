/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Constructions.CoanalyticSet
public import PaperLib.SetTheory.Descriptive.BorelSharpness
public import PaperLib.SetTheory.Descriptive.CantorPowerset
public import PaperLib.SetTheory.Descriptive.PrunedTree

import Mathlib.Topology.Baire.LocallyCompactRegular
import PaperLib.SetTheory.Descriptive.UniversalProjective
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Polish Spaces of Descriptive Trees and Lusin–Sierpiński $\boldsymbol{\Pi}^1_1$-Completeness

Viewing a descriptive tree `T` on an alphabet `A` as a prefix-closed subset of `List A` embeds the
collection of all descriptive trees on `A` as a closed subspace
`PaperLib.Descriptive.TreeSpace A` of `TopologicalSpace.CantorPowerset (List A)`. Over any
alphabet `A`, `TreeSpace A` is a nonempty nontrivial compact Hausdorff zero-dimensional Baire space
whose continuous maps are characterized nodewise by clopenness of `{y | u ∈ f y}`; when `A` is
countable, `TreeSpace A` is Polish and standard Borel. Over `A = ℕ`, Lusin and Sierpiński's
theorem shows that the well-founded locus `PaperLib.Descriptive.wellFoundedTrees ℕ` is Wadge
$\boldsymbol{\Pi}^1_1$-complete and hence neither analytic ($\boldsymbol{\Sigma}^1_1$) nor Borel.
All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Descriptive.TreeSpace`, `PaperLib.Descriptive.TreeSpace.ofTree`,
  `PaperLib.Descriptive.TreeSpace.toTree`, `PaperLib.Descriptive.TreeSpace.ofTreeOrderIso`:
  carrier and complete-lattice order isomorphism for descriptive trees equipped with the Cantor
  powerset subspace topology.
* `PaperLib.Descriptive.TreeSpace.toCantorPowerset`, `PaperLib.Descriptive.TreeSpace.posNodeEval`,
  `PaperLib.Descriptive.TreeSpace.negNodeEval`: canonical embedding into
  `TopologicalSpace.CantorPowerset (List A)` and clopen node-evaluation subbasic sets.
* `PaperLib.Descriptive.wellFoundedTrees`: the well-founded locus `WF(A) ⊆ TreeSpace A`.
* `PaperLib.Descriptive.branchIncidenceSet`: the closed branch-incidence relation in
  `TreeSpace A × (ℕ → A)`.
* `PaperLib.Descriptive.lusinSierpinskiTree`: the continuous Lusin–Sierpiński reduction map
  from a zero-dimensional Polish space into `TreeSpace ℕ`.

## Main results

* `PaperLib.Descriptive.isClosed_treeSet_cantorPowerset`,
  `PaperLib.Descriptive.TreeSpace.isClosedEmbedding_toCantorPowerset`,
  `PaperLib.Descriptive.TreeSpace.eq_generateFrom_posNodeEval_negNodeEval`,
  `PaperLib.Descriptive.TreeSpace.continuous_iff_forall_isClopen`,
  `PaperLib.Descriptive.TreeSpace.instPolishSpace`: closed embedding, subbasis, nodewise
  continuity criterion, and Polish / standard Borel structure for countable alphabets.
* `PaperLib.Descriptive.mem_wellFoundedTrees_iff_body_eq_empty`,
  `PaperLib.Descriptive.notMem_wellFoundedTrees_iff_exists_branch`,
  `PaperLib.Descriptive.analyticSet_iff_eq_empty_or_exists_continuous_range`,
  `PaperLib.Descriptive.isProjectiveSigma_one_iff_eq_empty_or_exists_continuous_range`,
  `PaperLib.Descriptive.isProjectivePi_one_iff_isCoanalyticSet`: well-founded locus and Polish
  analytic and coanalytic bridges.
* `PaperLib.Descriptive.isProjectivePi_one_wellFoundedTrees`,
  `PaperLib.Descriptive.isCoanalyticSet_wellFoundedTrees`,
  `PaperLib.Descriptive.continuous_lusinSierpinskiTree`,
  `PaperLib.Descriptive.body_lusinSierpinskiTree_eq`,
  `PaperLib.Descriptive.isWadgePi11Hard_wellFoundedTrees`,
  `PaperLib.Descriptive.isWadgePi11Complete_wellFoundedTrees`,
  `PaperLib.Descriptive.not_isProjectiveSigma_one_wellFoundedTrees`,
  `PaperLib.Descriptive.not_analyticSet_wellFoundedTrees`,
  `PaperLib.Descriptive.not_measurableSet_wellFoundedTrees`: Lusin–Sierpiński $\boldsymbol{\Pi}^1_1$
  completeness and strict exclusion from analytic and Borel sets.

## References

* N. Lusin, *Leçons sur les ensembles analytiques et leurs applications*, Gauthier-Villars, Paris,
  1930, `doi:10.14463/gbv:1022482815`.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer, 1995, `doi:10.1007/978-1-4612-4190-4`.
* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., Mathematical Surveys and Monographs
  **155**, American Mathematical Society, 2009, `doi:10.1090/surv/155`.

## Tags

descriptive set theory, well-founded trees, Polish space, coanalytic complete, Lusin-Sierpinski,
Wadge completeness, Cantor powerset
-/

public section

open Function MeasureTheory Order PiNat Set TopologicalSpace Topology

namespace PaperLib.Descriptive

open _root_.Descriptive

/-! ### 1. Tree-Space Carrier, Lattice Structure, and Closed Locus in `CantorPowerset` -/

/-- Type synonym for `Descriptive.tree A` carrying the subspace topology inherited from
`TopologicalSpace.CantorPowerset (List A)` and its Borel `σ`-algebra. -/
@[expose] def TreeSpace (A : Type*) : Type _ := tree A

/-- In `CantorPowerset (List A)`, the subset of prefix-closed word families decomposes as the
intersection of two-node clopen clauses `negEval v ∪ posEval u` over prefix pairs `u <+: v`. -/
theorem treeSet_cantorPowerset_eq_iInter (A : Type*) :
    {S : CantorPowerset (List A) |
      ∀ ⦃u v : List A⦄, u <+: v → v ∈ CantorPowerset.toSet S → u ∈ CantorPowerset.toSet S} =
      ⋂ (u : List A) (v : List A) (_ : u <+: v),
        CantorPowerset.negEval v ∪ CantorPowerset.posEval u := by
  ext S
  simp only [mem_ofPred_eq, mem_iInter, mem_union, CantorPowerset.mem_negEval,
    CantorPowerset.mem_posEval, CantorPowerset.toSet_eq_coe]
  exact ⟨fun h u v huv ↦ imp_iff_not_or.mp (h huv),
    fun h u v huv ↦ imp_iff_not_or.mpr (h u v huv)⟩

/-- The locus of prefix-closed subsets of `List A` is closed in `CantorPowerset (List A)`. -/
theorem isClosed_treeSet_cantorPowerset (A : Type*) :
    IsClosed {S : CantorPowerset (List A) |
      ∀ ⦃u v : List A⦄, u <+: v → v ∈ CantorPowerset.toSet S → u ∈ CantorPowerset.toSet S} := by
  rw [treeSet_cantorPowerset_eq_iInter]
  exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
    (CantorPowerset.isClosed_negEval v).union (CantorPowerset.isClosed_posEval u)

namespace TreeSpace

section CarrierAndOrder

variable {A : Type*}

/-- Canonical equivalence from `Descriptive.tree A` to `TreeSpace A`. -/
@[expose] def ofTree : tree A ≃ TreeSpace A := Equiv.refl _

/-- Canonical equivalence from `TreeSpace A` to `Descriptive.tree A`. -/
@[expose] def toTree : TreeSpace A ≃ tree A := Equiv.refl _

@[simp] theorem ofTree_symm : (ofTree (A := A)).symm = toTree := rfl

@[simp] theorem toTree_symm : (toTree (A := A)).symm = ofTree := rfl

@[simp, grind =] theorem toTree_ofTree (T : tree A) : toTree (ofTree T) = T := rfl

@[simp, grind =] theorem ofTree_toTree (T : TreeSpace A) : ofTree (toTree T) = T := rfl

/-- Membership and subset coercion on `TreeSpace A` viewing descriptive trees as subsets of
`List A`. -/
instance instSetLike (A : Type*) : SetLike (TreeSpace A) (List A) where
  coe T := (toTree T : Set (List A))
  coe_injective _ _ h := toTree.injective (SetLike.coe_injective h)

@[grind =] theorem coe_toTree (T : TreeSpace A) :
    (T.toTree : Set (List A)) = (T : Set (List A)) := rfl

@[simp, grind =] theorem coe_ofTree (T : tree A) :
    ((ofTree T : TreeSpace A) : Set (List A)) = (T : Set (List A)) := rfl

@[simp, grind =] theorem mem_toTree {T : TreeSpace A} {u : List A} : u ∈ T.toTree ↔ u ∈ T := Iff.rfl

@[simp, grind =] theorem mem_ofTree {T : tree A} {u : List A} : u ∈ ofTree T ↔ u ∈ T := Iff.rfl

/-- Extensionality for descriptive trees in `TreeSpace A`. -/
@[ext]
theorem ext {S T : TreeSpace A} (h : ∀ u : List A, u ∈ S ↔ u ∈ T) : S = T := SetLike.ext h

/-- Prefix stability of membership in `T : TreeSpace A`. -/
theorem mem_of_prefix {T : TreeSpace A} {u v : List A} (huv : u <+: v) (hv : v ∈ T) : u ∈ T :=
  Tree.mem_of_prefix huv hv

/-- Right-append stability of membership in `T : TreeSpace A`. -/
theorem mem_of_append {T : TreeSpace A} {u v : List A} (h : u ++ v ∈ T) : u ∈ T :=
  Tree.mem_of_append h

/-- Complete lattice structure on `TreeSpace A` transported from `Descriptive.tree A`. -/
instance instCompleteLattice (A : Type*) : CompleteLattice (TreeSpace A) :=
  inferInstanceAs (CompleteLattice (tree A))

/-- Order-inclusion compatibility on `TreeSpace A`. -/
instance instIsConcreteLE (A : Type*) : IsConcreteLE (TreeSpace A) (List A) where
  le_iff := Iff.rfl

/-- Canonical order isomorphism between `Descriptive.tree A` and `TreeSpace A`. -/
@[expose] def ofTreeOrderIso (A : Type*) : tree A ≃o TreeSpace A where
  toEquiv := ofTree
  map_rel_iff' := Iff.rfl

@[simp] theorem coe_ofTreeOrderIso (T : tree A) : (ofTreeOrderIso A T : TreeSpace A) = ofTree T :=
  rfl

@[simp] theorem ofTreeOrderIso_symm_apply (T : TreeSpace A) :
    (ofTreeOrderIso A).symm T = T.toTree := rfl

@[simp, grind =] theorem toTree_bot : (⊥ : TreeSpace A).toTree = ⊥ := rfl

@[simp, grind =] theorem toTree_top : (⊤ : TreeSpace A).toTree = ⊤ := rfl

@[simp, grind =] theorem ofTree_bot : ofTree (⊥ : tree A) = ⊥ := rfl

@[simp, grind =] theorem ofTree_top : ofTree (⊤ : tree A) = ⊤ := rfl

@[simp, grind =] theorem toTree_sup (S T : TreeSpace A) : (S ⊔ T).toTree = S.toTree ⊔ T.toTree :=
  rfl

@[simp, grind =] theorem toTree_inf (S T : TreeSpace A) : (S ⊓ T).toTree = S.toTree ⊓ T.toTree :=
  rfl

@[simp, grind =] theorem coe_bot : ((⊥ : TreeSpace A) : Set (List A)) = ∅ := rfl

@[simp, grind =] theorem coe_top : ((⊤ : TreeSpace A) : Set (List A)) = univ := rfl

@[simp, grind =] theorem coe_sup (S T : TreeSpace A) :
    ((S ⊔ T : TreeSpace A) : Set (List A)) = (S : Set (List A)) ∪ (T : Set (List A)) := rfl

@[simp, grind =] theorem coe_inf (S T : TreeSpace A) :
    ((S ⊓ T : TreeSpace A) : Set (List A)) = (S : Set (List A)) ∩ (T : Set (List A)) := rfl

@[simp, grind =] theorem mem_bot {u : List A} : u ∈ (⊥ : TreeSpace A) ↔ False := Iff.rfl

@[simp, grind =] theorem mem_top {u : List A} : u ∈ (⊤ : TreeSpace A) ↔ True := Iff.rfl

@[simp, grind =] theorem mem_sup {S T : TreeSpace A} {u : List A} : u ∈ S ⊔ T ↔ u ∈ S ∨ u ∈ T :=
  Iff.rfl

@[simp, grind =] theorem mem_inf {S T : TreeSpace A} {u : List A} : u ∈ S ⊓ T ↔ u ∈ S ∧ u ∈ T :=
  Iff.rfl

/-- A descriptive tree in `TreeSpace A` equals `⊥` if and only if it omits the root `[]`. -/
@[simp] theorem eq_bot_iff_nil_notMem {T : TreeSpace A} : T = ⊥ ↔ [] ∉ T := Tree.tree_eq_bot

/-- Default empty tree `⊥` on `TreeSpace A`. -/
instance instInhabited (A : Type*) : Inhabited (TreeSpace A) := ⟨⊥⟩

/-- `TreeSpace A` is nonempty for every alphabet `A`. -/
instance instNonempty (A : Type*) : Nonempty (TreeSpace A) := inferInstance

/-- The empty tree `⊥` and the full tree `⊤` are distinct in `TreeSpace A` for every `A`. -/
theorem bot_ne_top : (⊥ : TreeSpace A) ≠ (⊤ : TreeSpace A) := fun h ↦ by
  have hmem : ([] : List A) ∈ (⊤ : TreeSpace A) := trivial
  rw [← h] at hmem; exact hmem

/-- `TreeSpace A` is nontrivial for every alphabet `A` (`⊥ ≠ ⊤`). -/
instance instNontrivial (A : Type*) : Nontrivial (TreeSpace A) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩

end CarrierAndOrder

/-! ### 2. Subspace Topology, Clopen Node Evaluations, Continuity, and Polish Structure -/

section TopologyAndPolish

/-- Canonical inclusion of `TreeSpace A` into `CantorPowerset (List A)`. -/
@[expose] def toCantorPowerset {A : Type*} (T : TreeSpace A) : CantorPowerset (List A) :=
  CantorPowerset.ofSet (T : Set (List A))

/-- Definitional formula for `TreeSpace.toCantorPowerset`. -/
theorem toCantorPowerset_def {A : Type*} (T : TreeSpace A) :
    toCantorPowerset T = CantorPowerset.ofSet (T : Set (List A)) := rfl

@[simp, grind =] theorem coe_toCantorPowerset {A : Type*} (T : TreeSpace A) :
    SetLike.coe (toCantorPowerset T) = (T : Set (List A)) := rfl

@[simp, grind =] theorem mem_toCantorPowerset {A : Type*} {T : TreeSpace A} {u : List A} :
    u ∈ toCantorPowerset T ↔ u ∈ T := Iff.rfl

/-- `TreeSpace.toCantorPowerset` is injective. -/
theorem injective_toCantorPowerset (A : Type*) : Injective (toCantorPowerset (A := A)) :=
  fun _ _ h ↦ ext fun u ↦ CantorPowerset.ext_iff.mp h u

/-- The range of `toCantorPowerset` in `CantorPowerset (List A)` is precisely the locus of
prefix-closed subsets of `List A`. -/
theorem range_toCantorPowerset (A : Type*) :
    range (toCantorPowerset (A := A)) =
      {S : CantorPowerset (List A) |
        ∀ ⦃u v : List A⦄, u <+: v → v ∈ CantorPowerset.toSet S → u ∈ CantorPowerset.toSet S} := by
  ext S; simp only [mem_range, mem_ofPred_eq, CantorPowerset.toSet_eq_coe]
  refine ⟨?_, fun hS ↦ ?_⟩
  · rintro ⟨T, rfl⟩ u v huv hv; exact mem_of_prefix huv hv
  · exact ⟨ofTree ⟨(S : Set (List A)), fun x a h ↦ hS (List.prefix_append x [a]) h⟩, by ext u; rfl⟩

/-- Subspace topology on `TreeSpace A` induced from `CantorPowerset (List A)` along
`toCantorPowerset`. -/
noncomputable instance instTopologicalSpace (A : Type*) : TopologicalSpace (TreeSpace A) :=
  TopologicalSpace.induced toCantorPowerset inferInstance

/-- Borel `σ`-algebra on `TreeSpace A` generated by its subspace topology. -/
noncomputable instance instMeasurableSpace (A : Type*) : MeasurableSpace (TreeSpace A) :=
  borel (TreeSpace A)

/-- `TreeSpace A` carries the Borel `σ`-algebra of its topology. -/
instance instBorelSpace (A : Type*) : BorelSpace (TreeSpace A) := ⟨rfl⟩

/-- `TreeSpace.toCantorPowerset` is a closed embedding of `TreeSpace A` into
`CantorPowerset (List A)`. -/
theorem isClosedEmbedding_toCantorPowerset {A : Type*} :
    IsClosedEmbedding (toCantorPowerset (A := A)) where
  eq_induced := rfl
  injective := injective_toCantorPowerset A
  isClosed_range := range_toCantorPowerset A ▸ isClosed_treeSet_cantorPowerset A

/-- Continuity of the canonical inclusion `toCantorPowerset`. -/
@[fun_prop]
theorem continuous_toCantorPowerset {A : Type*} : Continuous (toCantorPowerset (A := A)) :=
  isClosedEmbedding_toCantorPowerset.continuous

section NodeEvaluations

variable {A : Type*}

/-- Positive node-membership evaluation set `{T : TreeSpace A | u ∈ T}` at `u : List A`. -/
@[expose] def posNodeEval (u : List A) : Set (TreeSpace A) := {T | u ∈ T}

theorem posNodeEval_def (u : List A) : posNodeEval u = {T : TreeSpace A | u ∈ T} := rfl

/-- Negative node-membership evaluation set `{T : TreeSpace A | u ∉ T}` at `u : List A`. -/
@[expose] def negNodeEval (u : List A) : Set (TreeSpace A) := {T | u ∉ T}

theorem negNodeEval_def (u : List A) : negNodeEval u = {T : TreeSpace A | u ∉ T} := rfl

@[simp, grind =] theorem mem_posNodeEval {u : List A} {T : TreeSpace A} :
    T ∈ posNodeEval u ↔ u ∈ T := Iff.rfl

@[simp, grind =] theorem mem_negNodeEval {u : List A} {T : TreeSpace A} :
    T ∈ negNodeEval u ↔ u ∉ T := Iff.rfl

@[simp, grind =] theorem compl_posNodeEval (u : List A) : (posNodeEval u)ᶜ = negNodeEval u := rfl

@[simp, grind =] theorem compl_negNodeEval (u : List A) : (negNodeEval u)ᶜ = posNodeEval u := by
  ext T; simp

@[simp, grind =] theorem preimage_toCantorPowerset_posEval (u : List A) :
    toCantorPowerset ⁻¹' CantorPowerset.posEval u = posNodeEval u := rfl

@[simp, grind =] theorem preimage_toCantorPowerset_negEval (u : List A) :
    toCantorPowerset ⁻¹' CantorPowerset.negEval u = negNodeEval u := rfl

/-- Every positive node-evaluation set `posNodeEval u` is clopen in `TreeSpace A`. -/
theorem isClopen_posNodeEval (u : List A) : IsClopen (posNodeEval u) :=
  (CantorPowerset.isClopen_posEval u).preimage continuous_toCantorPowerset

/-- Every negative node-evaluation set `negNodeEval u` is clopen in `TreeSpace A`. -/
theorem isClopen_negNodeEval (u : List A) : IsClopen (negNodeEval u) :=
  (CantorPowerset.isClopen_negEval u).preimage continuous_toCantorPowerset

/-- Positive node-evaluation sets are open in `TreeSpace A`. -/
theorem isOpen_posNodeEval (u : List A) : IsOpen (posNodeEval u) := (isClopen_posNodeEval u).isOpen

/-- Positive node-evaluation sets are closed in `TreeSpace A`. -/
theorem isClosed_posNodeEval (u : List A) : IsClosed (posNodeEval u) :=
  (isClopen_posNodeEval u).isClosed

/-- Negative node-evaluation sets are open in `TreeSpace A`. -/
theorem isOpen_negNodeEval (u : List A) : IsOpen (negNodeEval u) := (isClopen_negNodeEval u).isOpen

/-- Negative node-evaluation sets are closed in `TreeSpace A`. -/
theorem isClosed_negNodeEval (u : List A) : IsClosed (negNodeEval u) :=
  (isClopen_negNodeEval u).isClosed

/-- Positive and negative node-evaluation sets form a clopen subbasis generating the topology on
`TreeSpace A`. -/
theorem eq_generateFrom_posNodeEval_negNodeEval (A : Type*) :
    instTopologicalSpace A =
      TopologicalSpace.generateFrom
        (range (posNodeEval (A := A)) ∪ range (negNodeEval (A := A))) := by
  change TopologicalSpace.induced toCantorPowerset (CantorPowerset.instTopologicalSpace (List A)) =
    _
  rw [CantorPowerset.eq_generateFrom_posEval_negEval (List A), induced_generateFrom_eq,
    image_union, ← range_comp, ← range_comp]
  rfl

/-- **Nodewise continuity criterion**: a map `f : Y → TreeSpace A` is continuous if and only if
`{y : Y | u ∈ f y}` is clopen in `Y` for every finite word `u : List A`. -/
theorem continuous_iff_forall_isClopen {Y : Type*} [TopologicalSpace Y] {f : Y → TreeSpace A} :
    Continuous f ↔ ∀ u : List A, IsClopen {y : Y | u ∈ f y} := by
  rw [isClosedEmbedding_toCantorPowerset.isInducing.continuous_iff,
    CantorPowerset.continuous_iff_forall_isClopen]
  rfl

end NodeEvaluations

/-- `TreeSpace A` is compact for arbitrary `A` as a closed subspace of `CantorPowerset (List A)`. -/
instance instCompactSpace (A : Type*) : CompactSpace (TreeSpace A) :=
  isClosedEmbedding_toCantorPowerset.compactSpace

/-- `TreeSpace A` is Hausdorff for arbitrary `A`. -/
instance instT2Space (A : Type*) : T2Space (TreeSpace A) :=
  isClosedEmbedding_toCantorPowerset.t2Space

/-- `TreeSpace A` is totally disconnected for arbitrary `A`. -/
instance instTotallyDisconnectedSpace (A : Type*) : TotallyDisconnectedSpace (TreeSpace A) := by
  rw [← isClosedEmbedding_toCantorPowerset.isEmbedding.isTotallyDisconnected_range]
  exact isTotallyDisconnected_of_totallyDisconnectedSpace _

/-- `TreeSpace A` is zero-dimensional for arbitrary `A`. -/
instance instZeroDimensionalSpace (A : Type*) : ZeroDimensionalSpace (TreeSpace A) := by
  rw [zeroDimensionalSpace_iff_forall_isOpen]; intro T U hU hTU
  obtain ⟨W, hW_open, rfl⟩ := isClosedEmbedding_toCantorPowerset.isInducing.isOpen_iff.mp hU
  obtain ⟨V, hV_clopen, hTV, hVW⟩ := (zeroDimensionalSpace_iff_forall_isOpen.mp
    (inferInstance : ZeroDimensionalSpace (CantorPowerset (List A)))) (toCantorPowerset T) W
    hW_open hTU
  exact ⟨toCantorPowerset ⁻¹' V, hV_clopen.preimage continuous_toCantorPowerset, hTV,
    preimage_mono hVW⟩

/-- `TreeSpace A` is a Baire space for arbitrary `A`. -/
instance instBaireSpace (A : Type*) : BaireSpace (TreeSpace A) :=
  BaireSpace.of_t2Space_locallyCompactSpace

/-- When `A` is countable, `TreeSpace A` has a second-countable topology. -/
instance instSecondCountableTopology (A : Type*) [Countable A] :
    SecondCountableTopology (TreeSpace A) :=
  isClosedEmbedding_toCantorPowerset.isEmbedding.secondCountableTopology

/-- When `A` is countable, `TreeSpace A` is metrizable. -/
instance instMetrizableSpace (A : Type*) [Countable A] : MetrizableSpace (TreeSpace A) :=
  isClosedEmbedding_toCantorPowerset.isEmbedding.metrizableSpace

/-- When `A` is countable, `TreeSpace A` is a Polish space. -/
instance instPolishSpace (A : Type*) [Countable A] : PolishSpace (TreeSpace A) :=
  isClosedEmbedding_toCantorPowerset.polishSpace

/-- When `A` is countable, `TreeSpace A` is a standard Borel space under its Borel `σ`-algebra. -/
instance instStandardBorelSpace (A : Type*) [Countable A] : StandardBorelSpace (TreeSpace A) :=
  inferInstance

end TopologyAndPolish
end TreeSpace

/-! ### 3. Well-Founded Locus and Analytic / Coanalytic Polish Bridges -/

section WellFoundedLocusAndAnalyticBridges

/-- The **well-founded locus** `WF(A) ⊆ TreeSpace A` of well-founded descriptive trees on `A`. -/
@[expose] def wellFoundedTrees (A : Type*) : Set (TreeSpace A) :=
  {T : TreeSpace A | Tree.IsWellFounded T.toTree}

theorem wellFoundedTrees_def (A : Type*) :
    wellFoundedTrees A = {T : TreeSpace A | Tree.IsWellFounded T.toTree} := rfl

@[simp, grind =] theorem mem_wellFoundedTrees {A : Type*} {T : TreeSpace A} :
    T ∈ wellFoundedTrees A ↔ Tree.IsWellFounded T.toTree := Iff.rfl

/-- `T ∈ wellFoundedTrees A` holds if and only if its body `Tree.body T.toTree` is empty. -/
theorem mem_wellFoundedTrees_iff_body_eq_empty {A : Type*} {T : TreeSpace A} :
    T ∈ wellFoundedTrees A ↔ Tree.body T.toTree = ∅ := Tree.isWellFounded_iff_body_eq_empty

/-- `T ∉ wellFoundedTrees A` holds if and only if its body `Tree.body T.toTree` is nonempty. -/
theorem notMem_wellFoundedTrees_iff_nonempty_body {A : Type*} {T : TreeSpace A} :
    T ∉ wellFoundedTrees A ↔ (Tree.body T.toTree).Nonempty :=
  Tree.not_isWellFounded_iff_nonempty_body

/-- **Infinite-branch characterization of ill-foundedness**: `T ∉ wellFoundedTrees A` iff some
`α : ℕ → A` satisfies `seqPrefix α n ∈ T` for all `n : ℕ`. -/
theorem notMem_wellFoundedTrees_iff_exists_branch {A : Type*} {T : TreeSpace A} :
    T ∉ wellFoundedTrees A ↔ ∃ α : ℕ → A, ∀ n : ℕ, seqPrefix α n ∈ T :=
  Tree.not_isWellFounded_iff_nonempty_body

/-- Complement of `wellFoundedTrees A` as the locus of trees admitting an infinite branch. -/
theorem compl_wellFoundedTrees_eq (A : Type*) :
    (wellFoundedTrees A)ᶜ = {T : TreeSpace A | ∃ α : ℕ → A, ∀ n : ℕ, seqPrefix α n ∈ T} :=
  ext fun _ ↦ notMem_wellFoundedTrees_iff_exists_branch

/-- Downward monotonicity of `wellFoundedTrees A` under subtree inclusion. -/
theorem mem_wellFoundedTrees_of_le {A : Type*} {S T : TreeSpace A} (hST : S ≤ T)
    (hT : T ∈ wellFoundedTrees A) : S ∈ wellFoundedTrees A := hT.mono hST

/-- Base witness: the empty tree `⊥` belongs to `wellFoundedTrees A` for every alphabet `A`. -/
@[grind .] theorem bot_mem_wellFoundedTrees (A : Type*) :
    (⊥ : TreeSpace A) ∈ wellFoundedTrees A := Tree.isWellFounded_bot

/-- Concrete well-founded base witness over `ℕ`: `(⊥ : TreeSpace ℕ) ∈ wellFoundedTrees ℕ`. -/
theorem bot_mem_wellFoundedTrees_nat : (⊥ : TreeSpace ℕ) ∈ wellFoundedTrees ℕ :=
  bot_mem_wellFoundedTrees ℕ

/-- Nonempty well-founded tree witness: `ofTree (Tree.rootOnlyTree A) ∈ wellFoundedTrees A`. -/
theorem rootOnlyTree_mem_wellFoundedTrees (A : Type*) :
    TreeSpace.ofTree (Tree.rootOnlyTree A) ∈ wellFoundedTrees A := by
  rw [mem_wellFoundedTrees_iff_body_eq_empty, TreeSpace.toTree_ofTree, Tree.body_rootOnlyTree]

/-- Over any nonempty alphabet `A`, the full tree `⊤` does not belong to `wellFoundedTrees A`. -/
theorem top_notMem_wellFoundedTrees (A : Type*) [Nonempty A] :
    (⊤ : TreeSpace A) ∉ wellFoundedTrees A :=
  notMem_wellFoundedTrees_iff_exists_branch.mpr ⟨fun _ ↦ Classical.arbitrary A, fun _ ↦ trivial⟩

/-- Concrete ill-founded witness over `ℕ`: `(⊤ : TreeSpace ℕ) ∉ wellFoundedTrees ℕ`. -/
theorem top_notMem_wellFoundedTrees_nat : (⊤ : TreeSpace ℕ) ∉ wellFoundedTrees ℕ :=
  top_notMem_wellFoundedTrees ℕ

/-- In any topological space `Z`, `MeasureTheory.AnalyticSet A` holds iff `A = ∅` or `A = range h`
for some continuous map `h : (ℕ → ℕ) → Z`. -/
theorem analyticSet_iff_eq_empty_or_exists_continuous_range {Z : Type*} [TopologicalSpace Z]
    {A : Set Z} :
    MeasureTheory.AnalyticSet A ↔ A = ∅ ∨ ∃ h : (ℕ → ℕ) → Z, Continuous h ∧ range h = A where
  mp hA := by
    obtain ⟨P, tP, hPol, f, hf_cont, rfl⟩ :=
      MeasureTheory.analyticSet_iff_exists_polishSpace_range.mp hA
    let _ : TopologicalSpace P := tP
    rcases isEmpty_or_nonempty P with _ | _
    · exact Or.inl (range_eq_empty f)
    · obtain ⟨g, hg_cont, hg_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective P
      exact Or.inr ⟨f ∘ g, hf_cont.comp hg_cont, hg_surj.range_comp f⟩
  mpr := by
    rintro (rfl | ⟨h, hh_cont, rfl⟩)
    · exact MeasureTheory.analyticSet_empty
    · exact MeasureTheory.analyticSet_range_of_polishSpace hh_cont

/-- **Continuous Baire-image characterization of $\boldsymbol{\Sigma}^1_1$ on Polish spaces**. -/
theorem isProjectiveSigma_one_iff_eq_empty_or_exists_continuous_range {Z : Type*}
    [TopologicalSpace Z] [PolishSpace Z] {A : Set Z} :
    IsProjectiveSigma 1 A ↔ A = ∅ ∨ ∃ h : (ℕ → ℕ) → Z, Continuous h ∧ range h = A :=
  isProjectiveSigma_one_iff_analyticSet.trans analyticSet_iff_eq_empty_or_exists_continuous_range

/-- **Equivalence of $\boldsymbol{\Pi}^1_1$ and `MeasureTheory.IsCoanalyticSet` on Polish
spaces**. -/
theorem isProjectivePi_one_iff_isCoanalyticSet {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    {A : Set Z} : IsProjectivePi 1 A ↔ MeasureTheory.IsCoanalyticSet A := by
  rw [isProjectivePi_iff, isProjectiveSigma_one_iff_analyticSet, MeasureTheory.isCoanalyticSet_iff]

/-- Every $\boldsymbol{\Pi}^1_1$ subset of a Polish space is coanalytic. -/
theorem IsProjectivePi.isCoanalyticSet {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] {A : Set Z}
    (hA : IsProjectivePi 1 A) : MeasureTheory.IsCoanalyticSet A :=
  isProjectivePi_one_iff_isCoanalyticSet.mp hA

/-- In a Hausdorff space, every coanalytic subset belongs to $\boldsymbol{\Pi}^1_1$. -/
theorem isProjectivePi_one_of_isCoanalyticSet {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {A : Set Z} (hA : MeasureTheory.IsCoanalyticSet A) : IsProjectivePi 1 A :=
  hA.analyticSet_compl.isProjectiveSigma_one

end WellFoundedLocusAndAnalyticBridges

/-! ### 4. Lusin–Sierpiński $\boldsymbol{\Pi}^1_1$-Completeness of `wellFoundedTrees ℕ` -/

section LusinSierpinski

private lemma isClopen_biInter_finset_nat {Y : Type*} [TopologicalSpace Y] (s : Finset ℕ)
    (D : ℕ → Set Y) (hD : ∀ k ∈ s, IsClopen (D k)) : IsClopen (⋂ k ∈ s, D k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isClopen_univ]
  | @insert a t _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hD a (Finset.mem_insert_self a t)).inter
      (ih fun k hk ↦ hD k (Finset.mem_insert_of_mem hk))

/-- Closed branch-incidence relation `{(T, α) : TreeSpace A × (ℕ → A) | ∀ n, seqPrefix α n ∈ T}`. -/
@[expose] def branchIncidenceSet (A : Type*) : Set (TreeSpace A × (ℕ → A)) :=
  {p : TreeSpace A × (ℕ → A) | ∀ n : ℕ, seqPrefix p.2 n ∈ p.1}

theorem branchIncidenceSet_def (A : Type*) :
    branchIncidenceSet A = {p : TreeSpace A × (ℕ → A) | ∀ n : ℕ, seqPrefix p.2 n ∈ p.1} := rfl

@[grind =] theorem mem_branchIncidenceSet {A : Type*} {p : TreeSpace A × (ℕ → A)} :
    p ∈ branchIncidenceSet A ↔ ∀ n : ℕ, seqPrefix p.2 n ∈ p.1 := Iff.rfl

/-- Levelwise open-rectangle decomposition of `(branchIncidenceSet A)ᶜ`. -/
theorem compl_branchIncidenceSet_eq (A : Type*) :
    (branchIncidenceSet A)ᶜ =
      ⋃ (n : ℕ) (u : {w : List A // w.length = n}),
        TreeSpace.negNodeEval u.1 ×ˢ wordCylinder u.1 := by
  ext ⟨T, α⟩
  simp only [mem_compl_iff, mem_branchIncidenceSet, not_forall, mem_iUnion, Subtype.exists,
    mem_prod, TreeSpace.mem_negNodeEval, mem_wordCylinder_iff_seqPrefix_eq]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, seqPrefix α n, length_seqPrefix α n, hn, by simp⟩,
    fun ⟨n, u, hu_len, huT, hαu⟩ ↦ ⟨n, by rwa [← hu_len, hαu]⟩⟩

/-- Over a discrete alphabet `A`, `branchIncidenceSet A` is closed in `TreeSpace A × (ℕ → A)`. -/
theorem isClosed_branchIncidenceSet (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    IsClosed (branchIncidenceSet A) := by
  rw [← isOpen_compl_iff, compl_branchIncidenceSet_eq]
  exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun u ↦
    (TreeSpace.isOpen_negNodeEval u.1).prod (isOpen_wordCylinder u.1)

/-- The first projection of `branchIncidenceSet A` is the ill-founded locus `(wellFoundedTrees A)ᶜ`.
-/
theorem fst_image_branchIncidenceSet (A : Type*) :
    Prod.fst '' branchIncidenceSet A = (wellFoundedTrees A)ᶜ := by
  ext T; simp [compl_wellFoundedTrees_eq, mem_branchIncidenceSet]

/-- Over `ℕ`, `(wellFoundedTrees ℕ)ᶜ` belongs to $\boldsymbol{\Sigma}^1_1(\mathrm{TreeSpace}\ ℕ)$.
-/
theorem isProjectiveSigma_one_compl_wellFoundedTrees_nat :
    IsProjectiveSigma 1 (wellFoundedTrees ℕ)ᶜ :=
  ⟨branchIncidenceSet ℕ, isClosed_branchIncidenceSet ℕ, (fst_image_branchIncidenceSet ℕ).symm⟩

/-- Over any countable alphabet `A`, `wellFoundedTrees A` belongs to
$\boldsymbol{\Pi}^1_1(\mathrm{TreeSpace}\ A)$. -/
theorem isProjectivePi_one_wellFoundedTrees (A : Type*) [Countable A] :
    IsProjectivePi 1 (wellFoundedTrees A) := by
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  have _ : PolishSpace A := inferInstance
  rw [isProjectivePi_iff, ← fst_image_branchIncidenceSet]
  exact (isClosed_branchIncidenceSet A).isProjectiveSigma_one.fst_image_of_polish

/-- Over any countable alphabet `A`, `wellFoundedTrees A` is coanalytic. -/
theorem isCoanalyticSet_wellFoundedTrees (A : Type*) [Countable A] :
    MeasureTheory.IsCoanalyticSet (wellFoundedTrees A) :=
  IsProjectivePi.isCoanalyticSet (isProjectivePi_one_wellFoundedTrees A)

/-- **Lusin–Sierpiński witness tree** `Φ(y) : TreeSpace ℕ` associated to `C : ℕ → Set Y`,
`h : (ℕ → ℕ) → Y`, and `y : Y`. -/
@[expose] def lusinSierpinskiTree {Y : Type*} (C : ℕ → Set Y) (h : (ℕ → ℕ) → Y) (y : Y) :
    TreeSpace ℕ :=
  TreeSpace.ofTree
    { val := {w : List ℕ | ∀ k < w.length, y ∈ C k → (wordCylinder w ∩ h ⁻¹' C k).Nonempty}
      property := fun w a hw k hk hy ↦
        let ⟨α, hαw, hαh⟩ := hw k (by simp; omega) hy
        ⟨α, (List.prefix_append w [a]).wordCylinder_subset hαw, hαh⟩ }

theorem lusinSierpinskiTree_def {Y : Type*} (C : ℕ → Set Y) (h : (ℕ → ℕ) → Y) (y : Y) :
    (lusinSierpinskiTree C h y : Set (List ℕ)) =
      {w : List ℕ | ∀ k < w.length, y ∈ C k → (wordCylinder w ∩ h ⁻¹' C k).Nonempty} := rfl

@[grind =] theorem mem_lusinSierpinskiTree {Y : Type*} {C : ℕ → Set Y} {h : (ℕ → ℕ) → Y}
    {y : Y} {w : List ℕ} :
    w ∈ lusinSierpinskiTree C h y ↔
      ∀ k < w.length, y ∈ C k → (wordCylinder w ∩ h ⁻¹' C k).Nonempty := Iff.rfl

/-- When every `C k` is clopen in `Y`, `lusinSierpinskiTree C h : Y → TreeSpace ℕ` is continuous. -/
theorem continuous_lusinSierpinskiTree {Y : Type*} [TopologicalSpace Y] {C : ℕ → Set Y}
    (hC : ∀ k : ℕ, IsClopen (C k)) (h : (ℕ → ℕ) → Y) :
    Continuous (lusinSierpinskiTree C h) := by
  classical
  refine TreeSpace.continuous_iff_forall_isClopen.mpr fun w ↦ ?_
  have heq : {y : Y | w ∈ lusinSierpinskiTree C h y} =
      ⋂ k ∈ Finset.range w.length,
        if (wordCylinder w ∩ h ⁻¹' C k).Nonempty then univ else (C k)ᶜ := by
    ext y; simp only [mem_ofPred_eq, mem_lusinSierpinskiTree, mem_iInter, Finset.mem_range]
    refine forall₂_congr fun k _ ↦ ?_
    split_ifs with hne <;> simp [hne]
  rw [heq]
  refine isClopen_biInter_finset_nat (Finset.range w.length) _ fun k _ ↦ ?_
  split_ifs
  · exact isClopen_univ
  · exact (hC k).compl

/-- **Fiber-body identity**: if `Y` is Hausdorff, `C : ℕ → Set Y` is a clopen basis of `Y`, and `h`
is continuous, then `Tree.body (lusinSierpinskiTree C h y).toTree = h ⁻¹' {y}` for every `y : Y`. -/
theorem body_lusinSierpinskiTree_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {C : ℕ → Set Y}
    (hC_clopen : ∀ k : ℕ, IsClopen (C k)) (hC_basis : IsTopologicalBasis (range C))
    {h : (ℕ → ℕ) → Y} (hh : Continuous h) (y : Y) :
    Tree.body (lusinSierpinskiTree C h y).toTree = h ⁻¹' {y} := by
  ext α
  simp only [Tree.mem_body_iff, TreeSpace.mem_toTree, mem_lusinSierpinskiTree, length_seqPrefix,
    mem_preimage, mem_singleton_iff]
  refine ⟨fun hα ↦ by_contra fun hne ↦ ?_, fun hαy n k _ hyk ↦ ?_⟩
  · have hy_open : y ∈ ({h α} : Set Y)ᶜ := Ne.symm hne
    obtain ⟨V, ⟨k₀, rfl⟩, hy_k₀, hk₀_sub⟩ :=
      hC_basis.exists_subset_of_mem_open hy_open isClosed_singleton.isOpen_compl
    have hhα_not : h α ∉ C k₀ := fun hhα ↦ hk₀_sub hhα rfl
    obtain ⟨m₀, hm₀⟩ :=
      exists_wordCylinder_seqPrefix_subset ((hC_clopen k₀).isClosed.isOpen_compl.preimage hh)
        hhα_not
    obtain ⟨β, hβ_cyl, hβ_pre⟩ :=
      hα (max m₀ (k₀ + 1)) k₀ (lt_of_lt_of_le (Nat.lt_succ_self k₀) (le_max_right _ _)) hy_k₀
    exact hm₀ ((seqPrefix_prefix_of_le α (le_max_left m₀ (k₀ + 1))).wordCylinder_subset hβ_cyl)
      hβ_pre
  · exact ⟨α, self_mem_wordCylinder_seqPrefix α n, by simpa [hαy] using hyk⟩

/-- Under the hypotheses of `body_lusinSierpinskiTree_eq`, `lusinSierpinskiTree C h y` is
well-founded if and only if `y ∉ range h`. -/
theorem lusinSierpinskiTree_mem_wellFoundedTrees_iff {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {C : ℕ → Set Y} (hC_clopen : ∀ k : ℕ, IsClopen (C k))
    (hC_basis : IsTopologicalBasis (range C)) {h : (ℕ → ℕ) → Y} (hh : Continuous h) {y : Y} :
    lusinSierpinskiTree C h y ∈ wellFoundedTrees ℕ ↔ y ∉ range h := by
  rw [mem_wellFoundedTrees_iff_body_eq_empty, body_lusinSierpinskiTree_eq hC_clopen hC_basis hh y]
  simp [eq_empty_iff_forall_notMem]

/-- Under the hypotheses of `body_lusinSierpinskiTree_eq`, the preimage of `wellFoundedTrees ℕ`
along `lusinSierpinskiTree C h` is `(range h)ᶜ`. -/
theorem preimage_lusinSierpinskiTree_wellFoundedTrees {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {C : ℕ → Set Y} (hC_clopen : ∀ k : ℕ, IsClopen (C k))
    (hC_basis : IsTopologicalBasis (range C)) {h : (ℕ → ℕ) → Y} (hh : Continuous h) :
    lusinSierpinskiTree C h ⁻¹' wellFoundedTrees ℕ = (range h)ᶜ :=
  ext fun _ ↦ lusinSierpinskiTree_mem_wellFoundedTrees_iff hC_clopen hC_basis hh

/-- **Lusin–Sierpiński $\boldsymbol{\Pi}^1_1$-hardness**: every $\boldsymbol{\Pi}^1_1$ subset of
every zero-dimensional Polish space is Wadge reducible to `wellFoundedTrees ℕ`. -/
theorem isWadgePi11Hard_wellFoundedTrees : IsWadgePi11Hard (wellFoundedTrees ℕ) := by
  intro Y _ _ _ B hB
  rcases isProjectiveSigma_one_iff_eq_empty_or_exists_continuous_range.mp hB.isProjectiveSigma_compl
    with hBc | ⟨h, hh_cont, hh_range⟩
  · refine ⟨fun _ ↦ ⊥, continuous_const, ?_⟩
    rw [compl_empty_iff.mp hBc]; ext y; simp
  · obtain ⟨C, hC_clopen, hC_basis, -⟩ := exists_countable_isClopen_basis Y
    refine ⟨lusinSierpinskiTree C h, continuous_lusinSierpinskiTree hC_clopen h, ?_⟩
    rw [preimage_lusinSierpinskiTree_wellFoundedTrees hC_clopen hC_basis hh_cont, hh_range,
      compl_compl]

/-- **Lusin–Sierpiński Theorem**: in `TreeSpace ℕ`, `wellFoundedTrees ℕ` is Wadge
$\boldsymbol{\Pi}^1_1$-complete. -/
theorem isWadgePi11Complete_wellFoundedTrees : IsWadgePi11Complete (wellFoundedTrees ℕ) :=
  ⟨isProjectivePi_one_wellFoundedTrees ℕ, isWadgePi11Hard_wellFoundedTrees⟩

/-- Dually, `(wellFoundedTrees ℕ)ᶜ` is Wadge $\boldsymbol{\Sigma}^1_1$-hard. -/
theorem isWadgeSigma11Hard_compl_wellFoundedTrees : IsWadgeSigma11Hard (wellFoundedTrees ℕ)ᶜ :=
  isWadgeSigma11Hard_compl_iff.mpr isWadgePi11Hard_wellFoundedTrees

/-- Dually, `(wellFoundedTrees ℕ)ᶜ` is Wadge $\boldsymbol{\Sigma}^1_1$-complete in `TreeSpace ℕ`. -/
theorem isWadgeSigma11Complete_compl_wellFoundedTrees :
    IsWadgeSigma11Complete (wellFoundedTrees ℕ)ᶜ :=
  isWadgeSigma11Complete_compl_iff.mpr isWadgePi11Complete_wellFoundedTrees

private lemma not_countable_univ_cantor : ¬ (univ : Set (ℕ → Bool)).Countable := fun hcount ↦ by
  obtain ⟨g, hg⟩ := hcount.exists_eq_range ⟨fun _ ↦ false, mem_univ _⟩
  obtain ⟨k, hk⟩ := (hg ▸ mem_univ (fun n : ℕ ↦ !(g n n)) : (fun n : ℕ ↦ !(g n n)) ∈ range g)
  have hkk : g k k = !(g k k) := congrFun hk k
  cases g k k <;> simp at hkk

/-- No Wadge $\boldsymbol{\Pi}^1_1$-hard subset `A ⊆ Z` belongs to $\boldsymbol{\Sigma}^1_1(Z)$. -/
theorem IsWadgePi11Hard.not_isProjectiveSigma_one {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (hA : IsWadgePi11Hard A) : ¬ IsProjectiveSigma 1 A := fun hAsig ↦ by
  obtain ⟨B, hB_pi, hB_not_sig⟩ :=
    exists_isProjectivePi_not_isProjectiveSigma_of_polish not_countable_univ_cantor 1
  exact hB_not_sig (hAsig.of_wadgeReducible (hA (ℕ → Bool) B hB_pi))

/-- No Wadge $\boldsymbol{\Sigma}^1_1$-hard subset `A ⊆ Z` belongs to $\boldsymbol{\Pi}^1_1(Z)$. -/
theorem IsWadgeSigma11Hard.not_isProjectivePi_one {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (hA : IsWadgeSigma11Hard A) : ¬ IsProjectivePi 1 A := by
  rw [← isProjectiveSigma_compl_iff]
  exact IsWadgePi11Hard.not_isProjectiveSigma_one (isWadgePi11Hard_compl_iff.mpr hA)

/-- No Wadge $\boldsymbol{\Pi}^1_1$-hard subset `A ⊆ Z` belongs to $\boldsymbol{\Delta}^1_1(Z)$. -/
theorem IsWadgePi11Hard.not_isProjectiveDelta_one {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (hA : IsWadgePi11Hard A) : ¬ IsProjectiveDelta 1 A :=
  fun hD ↦ IsWadgePi11Hard.not_isProjectiveSigma_one hA hD.1

/-- `wellFoundedTrees ℕ` does not belong to $\boldsymbol{\Sigma}^1_1(\mathrm{TreeSpace}\ ℕ)$. -/
theorem not_isProjectiveSigma_one_wellFoundedTrees :
    ¬ IsProjectiveSigma 1 (wellFoundedTrees ℕ) :=
  IsWadgePi11Hard.not_isProjectiveSigma_one isWadgePi11Hard_wellFoundedTrees

/-- `wellFoundedTrees ℕ` does not belong to $\boldsymbol{\Delta}^1_1(\mathrm{TreeSpace}\ ℕ)$. -/
theorem not_isProjectiveDelta_one_wellFoundedTrees :
    ¬ IsProjectiveDelta 1 (wellFoundedTrees ℕ) :=
  IsWadgePi11Hard.not_isProjectiveDelta_one isWadgePi11Hard_wellFoundedTrees

/-- `wellFoundedTrees ℕ` is not an analytic set (`¬ MeasureTheory.AnalyticSet`). -/
theorem not_analyticSet_wellFoundedTrees : ¬ MeasureTheory.AnalyticSet (wellFoundedTrees ℕ) := by
  rw [← isProjectiveSigma_one_iff_analyticSet]
  exact not_isProjectiveSigma_one_wellFoundedTrees

/-- `wellFoundedTrees ℕ` is not bi-analytic (`¬ MeasureTheory.IsBiAnalyticSet`). -/
theorem not_isBiAnalyticSet_wellFoundedTrees :
    ¬ MeasureTheory.IsBiAnalyticSet (wellFoundedTrees ℕ) :=
  fun h ↦ not_analyticSet_wellFoundedTrees h.1

/-- `wellFoundedTrees ℕ` is not Borel measurable in `TreeSpace ℕ`. -/
theorem not_measurableSet_wellFoundedTrees : ¬ MeasurableSet (wellFoundedTrees ℕ) :=
  fun h ↦ not_analyticSet_wellFoundedTrees h.analyticSet

end LusinSierpinski

end PaperLib.Descriptive
