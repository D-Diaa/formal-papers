module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.ModelTheory.Decidability.EffectiveProof
public import PaperLib.ModelTheory.FiniteModelTheory.RelationalStructure
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import TauCeti.Computability.RE

import PaperLib.Computability.Primrec.NormalForm
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Width Measures, Instance Tree Decompositions, Friendly Measures, and Universal Models

This module develops width measures on relational instances (`RelModelTheory.WidthMeasure`),
generalization orderings (`RelModelTheory.WidthMeasure.Generalizes`), finite-domain expansion
width (`RelModelTheory.expansionWidth`), instance tree decompositions and treewidth via Gaifman
graphs (`RelModelTheory.InstanceTreeDecomp`, `PaperLib.RelModelTheory.RelInstance.treewidth`,
`PaperLib.RelModelTheory.RelInstance.gaifmanGraph`), logic-generic bounded-width decidability
predicates (`RelModelTheory.HasFiniteWidthModelProperty`, `RelModelTheory.WidthMeasure.IsFriendly`,
`RelModelTheory.IsEffectivelyExpressibleIn`, `RelModelTheory.IsWidthControllable`), and universal
and finitely universal model sets (`RelModelTheory.IsHomClosed`,
`RelModelTheory.IsUniversalModelSet`, `RelModelTheory.IsFinitelyUniversalModelSet`).

## Main declarations

- `RelModelTheory.WidthMeasure`, `RelModelTheory.WidthMeasure.Generalizes`,
  `RelModelTheory.WidthMeasure.Generalizes.refl`,
  `RelModelTheory.WidthMeasure.Generalizes.trans`,
  `RelModelTheory.WidthMeasure.Generalizes.isFiniteWidth`.
- `RelModelTheory.expansionWidth`, `RelModelTheory.expansionWidth_lt_top_iff`,
  `RelModelTheory.expansionWidth_chainInstance`,
  `RelModelTheory.expansionWidth_singletonDatabase`.
- `PaperLib.RelModelTheory.RelInstance.gaifmanGraph`, `RelModelTheory.InstanceTreeDecomp`,
  `RelModelTheory.InstanceTreeDecomp.width`, `PaperLib.RelModelTheory.RelInstance.treewidth`,
  `RelModelTheory.InstanceTreeDecomp.isTreeDecomposition_gaifmanGraph`,
  `RelModelTheory.InstanceTreeDecomp.ofGaifmanTreeDecomposition`,
  `RelModelTheory.chainInstance_treewidth_le_one`,
  `RelModelTheory.chainInstance_treewidth_eq_one`,
  `PaperLib.RelModelTheory.RelInstance.treewidth_lt_top_of_finite`,
  `RelModelTheory.treewidth_generalizes_expansionWidth`,
  `RelModelTheory.not_expansionWidth_generalizes_treewidth`.
- `PaperLib.RelModelTheory.RelInstance.IsCountable.exists_iso_nat`,
  `RelModelTheory.HasFiniteWidthModelProperty`, `RelModelTheory.WidthMeasure.IsFriendly`,
  `RelModelTheory.WidthMeasure.IsFriendly.rePred_satisfiable_finite_width`,
  `RelModelTheory.IsEffectivelyExpressibleIn`, `RelModelTheory.IsWidthControllable`,
  `RelModelTheory.IsWidthControllable.mono`,
  `RelModelTheory.IsEffectivelyExpressibleIn.isFriendly_transfer`.
- `RelModelTheory.IsHomClosed`, `RelModelTheory.IsUniversalModelSet`,
  `RelModelTheory.IsFinitelyUniversalModelSet`, `RelModelTheory.IsUniversalModel`,
  `RelModelTheory.IsFinitelyUniversalModel`,
  `RelModelTheory.IsUniversalModelSet.isFinitelyUniversalModelSet`,
  `RelModelTheory.IsWidthControllable.of_universalModelSet`.
-/

public section

namespace RelModelTheory

open PaperLib.RelModelTheory

universe u v w w₁ w₂

/-! ### 1. Width Measures, Generalization, and Expansion Width -/

section WidthMeasures

/-- A width measure assigns an extended natural number `ℕ∞` to every relational instance over
signature `sig` and constants `C` with null type `N : Type w`. -/
abbrev WidthMeasure (sig : RelSignature.{u}) (C : Type v) :=
  ∀ {N : Type w}, RelInstance sig C N → ℕ∞

namespace WidthMeasure

variable {sig : RelSignature.{u}} {C : Type v}

/-- A width measure `w₁` *generalizes* `w₂` (`w₁.Generalizes w₂`) if every countable instance
with infinite `w₁`-width also has infinite `w₂`-width (equivalently, finite `w₂`-width implies
finite `w₁`-width). -/
def Generalizes (w₁ w₂ : WidthMeasure.{u, v, w} sig C) : Prop :=
  ∀ {N : Type w} (I : RelInstance sig C N), I.IsCountable → w₁ I = ⊤ → w₂ I = ⊤

/-- Definitional unfolding of `WidthMeasure.Generalizes`. -/
theorem generalizes_def (w₁ w₂ : WidthMeasure.{u, v, w} sig C) :
    w₁.Generalizes w₂ =
      (∀ {N : Type w} (I : RelInstance sig C N), I.IsCountable → w₁ I = ⊤ → w₂ I = ⊤) := by rfl

/-- Characterization of `WidthMeasure.Generalizes`. -/
@[simp, grind =]
theorem generalizes_iff {w₁ w₂ : WidthMeasure.{u, v, w} sig C} :
    w₁.Generalizes w₂ ↔
      ∀ {N : Type w} (I : RelInstance sig C N), I.IsCountable → w₁ I = ⊤ → w₂ I = ⊤ := Iff.rfl

/-- Finite-width implication characterization of `WidthMeasure.Generalizes`. -/
theorem generalizes_iff_lt_top {w₁ w₂ : WidthMeasure.{u, v, w} sig C} :
    w₁.Generalizes w₂ ↔
      ∀ {N : Type w} (I : RelInstance sig C N), I.IsCountable → w₂ I < ⊤ → w₁ I < ⊤ := by
  simp only [generalizes_iff, lt_top_iff_ne_top]
  exact ⟨fun h _ I hI h2 h1 ↦ h2 (h I hI h1), fun h _ I hI h1 ↦ by_contra fun h2 ↦ h I hI h2 h1⟩

/-- Every width measure generalizes itself. -/
theorem Generalizes.refl (w : WidthMeasure.{u, v, w} sig C) : w.Generalizes w := by
  intro N I _ h
  exact h

/-- Generalization of width measures is transitive. -/
theorem Generalizes.trans {w₁ w₂ w₃ : WidthMeasure.{u, v, w} sig C}
    (h₁₂ : w₁.Generalizes w₂) (h₂₃ : w₂.Generalizes w₃) : w₁.Generalizes w₃ :=
  fun I hI h1 ↦ h₂₃ I hI (h₁₂ I hI h1)

/-- If `w₁` generalizes `w₂`, then any countable instance of finite `w₂`-width has finite
`w₁`-width. -/
theorem Generalizes.isFiniteWidth {w₁ w₂ : WidthMeasure.{u, v, w} sig C}
    (h : w₁.Generalizes w₂) {N : Type w} {I : RelInstance sig C N}
    (hI : I.IsCountable) (hw₂ : w₂ I < ⊤) : w₁ I < ⊤ :=
  generalizes_iff_lt_top.mp h I hI hw₂

end WidthMeasure

/-- The *expansion width* (domain cardinality) of an instance `I`, equal to `I.domain.encard`
(finite cardinality when `I.domain.Finite`, and `⊤` otherwise). -/
noncomputable def expansionWidth (sig : RelSignature.{u}) (C : Type v) :
    WidthMeasure.{u, v, w} sig C :=
  fun I ↦ I.domain.encard

/-- Definitional unfolding of `RelModelTheory.expansionWidth`. -/
theorem expansionWidth_def (sig : RelSignature.{u}) (C : Type v) :
    @expansionWidth.{u, v, w} sig C =
      fun {N : Type w} (I : RelInstance sig C N) ↦ I.domain.encard := by rfl

/-- Evaluation of `expansionWidth` on an instance `I`. -/
@[simp, grind =]
theorem expansionWidth_apply (sig : RelSignature.{u}) (C : Type v) {N : Type w}
    (I : RelInstance sig C N) :
    expansionWidth sig C I = I.domain.encard := by rfl

/-- On a finite-domain instance, `expansionWidth` equals the finite domain cardinality. -/
theorem expansionWidth_eq_card_of_finite {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    {I : RelInstance sig C N} (h : I.domain.Finite) :
    expansionWidth sig C I = (h.toFinset.card : ℕ∞) := by
  rw [expansionWidth_apply, h.encard_eq_coe_toFinset_card]

/-- On an infinite-domain instance, `expansionWidth` equals `⊤`. -/
theorem expansionWidth_eq_top_of_infinite {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    {I : RelInstance sig C N} (h : I.domain.Infinite) :
    expansionWidth sig C I = ⊤ := by
  rw [expansionWidth_apply, h.encard_eq]

/-- Classical `if`-expression form of `expansionWidth`. -/
theorem expansionWidth_eq_ite (sig : RelSignature.{u}) (C : Type v) {N : Type w}
    (I : RelInstance sig C N) [Decidable I.domain.Finite] :
    expansionWidth sig C I =
      if h : I.domain.Finite then (h.toFinset.card : ℕ∞) else ⊤ := by
  split_ifs with h
  · exact expansionWidth_eq_card_of_finite h
  · exact expansionWidth_eq_top_of_infinite h

/-- `expansionWidth sig C I` is finite if and only if `I.domain` is finite. -/
theorem expansionWidth_lt_top_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (I : RelInstance sig C N) :
    expansionWidth sig C I < ⊤ ↔ I.domain.Finite := by
  simp

/-- `expansionWidth sig C I` equals `⊤` if and only if `I.domain` is infinite. -/
theorem expansionWidth_eq_top_iff {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (I : RelInstance sig C N) :
    expansionWidth sig C I = ⊤ ↔ I.domain.Infinite := by
  simp

/-- The infinite chain instance has infinite expansion width. -/
theorem expansionWidth_chainInstance :
    expansionWidth chainSig Empty chainInstance = ⊤ := by
  rw [expansionWidth_eq_top_iff]
  have hsub : Set.range (Sum.inr : ℕ → Empty ⊕ ℕ) ⊆ chainInstance.domain := by
    rintro _ ⟨n, rfl⟩
    exact sum_inr_mem_chainInstance_domain n
  exact (Set.infinite_range_of_injective Sum.inr_injective).mono hsub

/-- The singleton database `S(0, 1)` over `Fin 2` has expansion width `2`. -/
theorem expansionWidth_singletonDatabase :
    expansionWidth chainSig (Fin 2) (singletonDatabase.toRelInstance Empty) = 2 := by
  have hdom : (singletonDatabase.toRelInstance Empty).domain =
      {Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)} := by
    ext t
    rw [Database.toRelInstance_def, RelInstance.ofFacts_domain,
      RelInstance.mem_activeDomainOfFacts_iff]
    have hatoms : singletonDatabase.atoms = {⟨(), ![0, 1]⟩} := rfl
    rw [hatoms]
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_singleton, exists_eq_left,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨_, rfl, ⟨0, by decide⟩, rfl⟩
      · exact ⟨_, rfl, ⟨1, by decide⟩, rfl⟩
  rw [expansionWidth_apply, hdom, Set.encard_pair (by decide)]

end WidthMeasures

/-! ### 2. Gaifman Graphs, Instance Tree Decompositions, and Treewidth -/

end RelModelTheory

namespace PaperLib.RelModelTheory

section InstanceTreewidthGaifman

universe u v w
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}

/-- The Gaifman graph of a relational instance `I`, with vertex set `I.domain` and edges joining
distinct terms that co-occur in some fact of `I`. -/
def RelInstance.gaifmanGraph (I : RelInstance sig C N) : SimpleGraph I.domain where
  Adj u v := u ≠ v ∧ ∃ a ∈ I.facts, ∃ i j, a.args i = u.1 ∧ a.args j = v.1
  symm := ⟨fun _ _ ⟨hne, a, ha, i, j, hi, hj⟩ ↦ ⟨hne.symm, a, ha, j, i, hj, hi⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `RelInstance.gaifmanGraph`. -/
theorem RelInstance.gaifmanGraph_def (I : RelInstance sig C N) :
    I.gaifmanGraph =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ a ∈ I.facts, ∃ i j, a.args i = u.1 ∧ a.args j = v.1
        symm := ⟨fun _ _ ⟨hne, a, ha, i, j, hi, hj⟩ ↦ ⟨hne.symm, a, ha, j, i, hj, hi⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

/-- Adjacency characterization in `I.gaifmanGraph`. -/
@[simp, grind =]
theorem RelInstance.gaifmanGraph_adj {I : RelInstance sig C N} {u v : I.domain} :
    I.gaifmanGraph.Adj u v ↔
      u ≠ v ∧ ∃ a ∈ I.facts, ∃ i j, a.args i = u.1 ∧ a.args j = v.1 := Iff.rfl

end InstanceTreewidthGaifman

end PaperLib.RelModelTheory

namespace RelModelTheory

open PaperLib.RelModelTheory

universe u v w w₁ w₂

section InstanceTreewidth

variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}

/-- A tree decomposition of a relational instance `I` consists of a tree `(Vert, tree)` and a
bag assignment `bag : Vert → Set (C ⊕ N)` inside `I.domain` covering `I.domain` and every fact
tuple, with preconnected term fibers. -/
structure InstanceTreeDecomp (I : RelInstance sig C N) : Type (max v w + 1) where
  /-- Vertex type of the decomposition tree. -/
  Vert : Type (max v w)
  /-- Underlying graph on `Vert`. -/
  tree : SimpleGraph Vert
  /-- Proof that `tree` is a tree. -/
  isTree : tree.IsTree
  /-- Bag of domain terms assigned to each tree node. -/
  bag : Vert → Set (C ⊕ N)
  /-- Every bag is a subset of `I.domain`. -/
  bag_subset : ∀ v, bag v ⊆ I.domain
  /-- The bags cover `I.domain`. -/
  union_eq : (⋃ v, bag v) = I.domain
  /-- Every fact of `I` has all its arguments in a single bag. -/
  fact_covered : ∀ a ∈ I.facts, ∃ v, ∀ i, a.args i ∈ bag v
  /-- Every term fiber induces a preconnected subgraph of `tree`. -/
  fiber_connected : ∀ t ∈ I.domain, (tree.induce {v | t ∈ bag v}).Preconnected

namespace InstanceTreeDecomp

/-- The width of an instance tree decomposition `td`, defined as
`⨆ v : td.Vert, (td.bag v).encard - 1`. -/
noncomputable def width {I : RelInstance sig C N} (td : InstanceTreeDecomp I) : ℕ∞ :=
  ⨆ v : td.Vert, (td.bag v).encard - 1

/-- Definitional unfolding of `InstanceTreeDecomp.width`. -/
theorem width_def {I : RelInstance sig C N} (td : InstanceTreeDecomp I) :
    td.width = ⨆ v : td.Vert, (td.bag v).encard - 1 := by rfl

/-- Characterization of `td.width ≤ k`. -/
theorem width_le_iff {I : RelInstance sig C N} {td : InstanceTreeDecomp I} {k : ℕ∞} :
    td.width ≤ k ↔ ∀ v : td.Vert, (td.bag v).encard - 1 ≤ k :=
  iSup_le_iff

/-- Restrict the bags of `td` to `I.domain` to obtain bags on `I.domain`. -/
def toDomainBags {I : RelInstance sig C N} (td : InstanceTreeDecomp I) :
    td.Vert → Set I.domain :=
  fun v ↦ Subtype.val ⁻¹' td.bag v

/-- Definitional unfolding of `InstanceTreeDecomp.toDomainBags`. -/
theorem toDomainBags_def {I : RelInstance sig C N} (td : InstanceTreeDecomp I) :
    td.toDomainBags = fun v ↦ Subtype.val ⁻¹' td.bag v := by rfl

/-- Membership characterization for `InstanceTreeDecomp.toDomainBags`. -/
@[simp, grind =]
theorem mem_toDomainBags_iff {I : RelInstance sig C N} (td : InstanceTreeDecomp I)
    {v : td.Vert} {x : I.domain} :
    x ∈ td.toDomainBags v ↔ x.1 ∈ td.bag v := Iff.rfl

/-- Each restricted bag `td.toDomainBags v` has the same `encard` as `td.bag v`. -/
theorem encard_toDomainBags {I : RelInstance sig C N} (td : InstanceTreeDecomp I)
    (v : td.Vert) :
    (td.toDomainBags v).encard = (td.bag v).encard := by
  have hbij : Set.BijOn Subtype.val (td.toDomainBags v) (td.bag v) :=
    ⟨fun _ hx ↦ hx, fun _ _ _ _ h ↦ Subtype.ext h,
      fun t ht ↦ ⟨⟨t, td.bag_subset v ht⟩, ht, rfl⟩⟩
  exact Set.encard_congr hbij.equiv

/-- Every `InstanceTreeDecomp I` induces a `SimpleGraph.IsTreeDecomposition` of
`I.gaifmanGraph`. -/
theorem isTreeDecomposition_gaifmanGraph {I : RelInstance sig C N} (td : InstanceTreeDecomp I) :
    I.gaifmanGraph.IsTreeDecomposition td.tree td.toDomainBags := by
  refine ⟨td.isTree, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, mem_toDomainBags_iff, Set.mem_univ, iff_true]
    have hx : x.1 ∈ ⋃ v, td.bag v := td.union_eq.symm ▸ x.2
    exact Set.mem_iUnion.mp hx
  · intro u v hadj
    obtain ⟨_, a, ha, i, j, hi, hj⟩ := hadj
    obtain ⟨w, hw⟩ := td.fact_covered a ha
    exact ⟨w, by simpa [mem_toDomainBags_iff, hi] using hw i,
      by simpa [mem_toDomainBags_iff, hj] using hw j⟩
  · intro x
    exact td.fiber_connected x.1 x.2

/-- Conversely, any `SimpleGraph.IsTreeDecomposition` of `I.gaifmanGraph` with vertex type in
`Type (max v w)` induces an `InstanceTreeDecomp I` via Helly's subtree theorem. -/
@[expose]
noncomputable def ofGaifmanTreeDecomposition {I : RelInstance sig C N}
    {V : Type (max v w)} {T : SimpleGraph V} {X : V → Set I.domain}
    (hTD : I.gaifmanGraph.IsTreeDecomposition T X) : InstanceTreeDecomp I where
  Vert := V
  tree := T
  isTree := hTD.isTree
  bag v := Subtype.val '' X v
  bag_subset _ _ := by rintro ⟨x, _, rfl⟩; exact x.2
  union_eq := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨v, x, _, rfl⟩; exact x.2
    · intro ht
      obtain ⟨v, hv⟩ := hTD.exists_mem_of_vertex ⟨t, ht⟩
      exact ⟨v, ⟨t, ht⟩, hv, rfl⟩
  fact_covered a ha := by
    by_cases h0 : sig.arity a.pred = 0
    · obtain ⟨v⟩ := hTD.isTree.connected.nonempty
      exact ⟨v, fun i ↦ Fin.elim0 (h0 ▸ i)⟩
    · let K : Set I.domain := Set.range fun i ↦ ⟨a.args i, I.mem_domain_of_mem_facts ha i⟩
      have hKfin : K.Finite := Set.finite_range _
      have hKcl : I.gaifmanGraph.IsClique K := by
        rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ hxy
        exact ⟨hxy, a, ha, i, j, rfl, rfl⟩
      obtain ⟨v, hv⟩ := hTD.exists_subset_bag_of_isClique hKfin hKcl
      exact ⟨v, fun i ↦ ⟨⟨a.args i, I.mem_domain_of_mem_facts ha i⟩, hv ⟨i, rfl⟩, rfl⟩⟩
  fiber_connected t ht := by
    have hset : {v : V | t ∈ Subtype.val '' X v} = {v : V | (⟨t, ht⟩ : I.domain) ∈ X v} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨x, hx, hxt⟩ ↦ (Subtype.ext hxt : x = ⟨t, ht⟩) ▸ hx, fun h ↦ ⟨⟨t, ht⟩, h, rfl⟩⟩
    change (T.induce {v : V | t ∈ Subtype.val '' X v}).Preconnected
    rw [hset]
    exact hTD.preconnected_fiber ⟨t, ht⟩

/-- Bags of `ofGaifmanTreeDecomposition hTD` match the cardinalities of `X`. -/
theorem encard_bag_ofGaifman {I : RelInstance sig C N} {V : Type (max v w)}
    {T : SimpleGraph V} {X : V → Set I.domain}
    (hTD : I.gaifmanGraph.IsTreeDecomposition T X) (v : V) :
    ((ofGaifmanTreeDecomposition hTD).bag v).encard = (X v).encard :=
  Subtype.val_injective.encard_image (X v)

end InstanceTreeDecomp

end InstanceTreewidth
end RelModelTheory

namespace PaperLib.RelModelTheory
open _root_.RelModelTheory

section
universe u v w
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}

/-- The treewidth of a relational instance `I`, defined as the infimum of `td.width` over all
instance tree decompositions `td` of `I`. -/
noncomputable def RelInstance.treewidth (I : RelInstance sig C N) : ℕ∞ :=
  ⨅ td : InstanceTreeDecomp I, td.width

/-- Definitional unfolding of `RelInstance.treewidth`. -/
theorem RelInstance.treewidth_def (I : RelInstance sig C N) :
    I.treewidth = ⨅ td : InstanceTreeDecomp I, td.width := by rfl

/-- Any tree decomposition `td` of `I` gives an upper bound `I.treewidth ≤ td.width`. -/
theorem RelInstance.treewidth_le_width {I : RelInstance sig C N} (td : InstanceTreeDecomp I) :
    I.treewidth ≤ td.width :=
  iInf_le (fun t : InstanceTreeDecomp I ↦ t.width) td

end
end PaperLib.RelModelTheory

namespace RelModelTheory
open PaperLib.RelModelTheory
universe u v w w₁ w₂
section InstanceTreewidth
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}

/-- Trivial single-bag tree decomposition of an instance `I`. -/
@[expose]
noncomputable def InstanceTreeDecomp.singleBag (I : RelInstance sig C N) :
    InstanceTreeDecomp I where
  Vert := ULift.{max v w} (Fin 1)
  tree := ⊥
  isTree := SimpleGraph.IsTree.of_subsingleton
  bag _ := I.domain
  bag_subset _ := Set.Subset.rfl
  union_eq := Set.iUnion_const I.domain
  fact_covered _ ha := ⟨⟨0⟩, fun i ↦ I.mem_domain_of_mem_facts ha i⟩
  fiber_connected _ _ := SimpleGraph.Preconnected.of_subsingleton

end InstanceTreewidth
end RelModelTheory

namespace PaperLib.RelModelTheory
open _root_.RelModelTheory

section
universe u v w
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}

/-- Every instance `I` has treewidth at most `I.domain.encard - 1`. -/
theorem RelInstance.treewidth_le_domain_encard_sub_one (I : RelInstance sig C N) :
    I.treewidth ≤ I.domain.encard - 1 := by
  refine (I.treewidth_le_width (InstanceTreeDecomp.singleBag I)).trans ?_
  exact iSup_le fun _ ↦ le_rfl

/-- Every instance with a finite domain has finite treewidth. -/
theorem RelInstance.treewidth_lt_top_of_finite {I : RelInstance sig C N}
    (hfin : I.domain.Finite) : I.treewidth < ⊤ := by
  refine (I.treewidth_le_domain_encard_sub_one).trans_lt ?_
  have hlt : I.domain.encard < ⊤ := hfin.encard_lt_top
  exact (tsub_le_self : I.domain.encard - 1 ≤ I.domain.encard).trans_lt hlt

/-- For a finite-domain instance `I`, `I.treewidth` is bounded above by the graph treewidth of
`I.gaifmanGraph`. -/
theorem RelInstance.treewidth_le_gaifman_treewidth {I : RelInstance sig C N}
    (hfin : I.domain.Finite) :
    I.treewidth ≤
      (let _ : Finite I.domain := hfin.to_subtype; (I.gaifmanGraph.treewidth : ℕ∞)) := by
  classical
  let _ : Finite I.domain := hfin.to_subtype
  obtain ⟨n, T, X, hTD, hbags⟩ := I.gaifmanGraph.hasTreewidthLe_treewidth
  let e : ULift.{max v w} (Fin n) ≃ Fin n := Equiv.ulift
  let hTD' : I.gaifmanGraph.IsTreeDecomposition (T.comap e) (X ∘ e) :=
    hTD.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hle : ∀ v : ULift.{max v w} (Fin n),
      ((InstanceTreeDecomp.ofGaifmanTreeDecomposition hTD').bag v).encard - 1 ≤
        (let _ : Finite I.domain := hfin.to_subtype; (I.gaifmanGraph.treewidth : ℕ∞)) := by
    intro v
    rw [InstanceTreeDecomp.encard_bag_ofGaifman hTD' v]
    have hfv := hbags (e v)
    change (X (e v)).encard - 1 ≤ _
    rw [← hfv.1.cast_ncard_eq]
    change ((X (e v)).ncard : ℕ∞) - ((1 : ℕ) : ℕ∞) ≤ _
    rw [← ENat.natCast_sub]
    exact Nat.cast_le.mpr (Nat.sub_le_of_le_add hfv.2)
  exact (I.treewidth_le_width (InstanceTreeDecomp.ofGaifmanTreeDecomposition hTD')).trans
    (InstanceTreeDecomp.width_le_iff.mpr hle)

end
end PaperLib.RelModelTheory

namespace RelModelTheory
open PaperLib.RelModelTheory
universe u v w w₁ w₂
section InstanceTreewidth
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}

private lemma hasse_nat_adj_iff (a b : ℕ) :
    (SimpleGraph.hasse ℕ).Adj a b ↔ a + 1 = b ∨ b + 1 = a := by
  rw [SimpleGraph.hasse_adj]
  have hcov (x y : ℕ) : x ⋖ y ↔ x + 1 = y := by
    constructor
    · rintro ⟨hlt, hnone⟩
      by_contra hne
      exact hnone (by omega : x < x + 1) (by omega : x + 1 < y)
    · rintro rfl
      exact ⟨Nat.lt_succ_self x, fun _ h1 h2 ↦ by omega⟩
  rw [hcov a b, hcov b a]

/-- Explicit width-`1` tree decomposition of `chainInstance` over `hasse ℕ` with bags
`{Sum.inr n, Sum.inr (n + 1)}`. -/
@[expose]
noncomputable def chainInstanceTreeDecomp : InstanceTreeDecomp chainInstance where
  Vert := ℕ
  tree := SimpleGraph.hasse ℕ
  isTree := by
    refine ⟨⟨SimpleGraph.preconnected_hasse_of_succOrder ℕ⟩, fun u c hc ↦ ?_⟩
    let S : Finset ℕ := c.support.toFinset
    have hSne : S.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
    let m : ℕ := S.max' hSne
    have hm_mem : m ∈ c.support := List.mem_toFinset.mp (S.max'_mem hSne)
    let cr := c.rotate m hm_mem
    have hcr : cr.IsCycle := hc.rotate hm_mem
    have hadj1 : (SimpleGraph.hasse ℕ).Adj m cr.snd := cr.adj_snd hcr.not_nil
    have hadj2 : (SimpleGraph.hasse ℕ).Adj cr.penultimate m := cr.adj_penultimate hcr.not_nil
    have hsnd_mem : cr.snd ∈ cr.support := cr.getVert_mem_support 1
    have hpen_mem : cr.penultimate ∈ cr.support := by
      have h := cr.reverse.getVert_mem_support 1
      change cr.reverse.snd ∈ cr.reverse.support at h
      rw [SimpleGraph.Walk.snd_reverse, SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
      exact h
    have hmem1 : cr.snd ∈ c.support := (c.mem_support_rotate_iff m hm_mem).mp hsnd_mem
    have hmem2 : cr.penultimate ∈ c.support := (c.mem_support_rotate_iff m hm_mem).mp hpen_mem
    have hle1 : cr.snd ≤ m := Finset.le_max' S cr.snd (List.mem_toFinset.mpr hmem1)
    have hle2 : cr.penultimate ≤ m := Finset.le_max' S cr.penultimate (List.mem_toFinset.mpr hmem2)
    rw [hasse_nat_adj_iff] at hadj1 hadj2
    have hsnd : cr.snd + 1 = m := by omega
    have hpen : cr.penultimate + 1 = m := by omega
    exact hcr.snd_ne_penultimate (by omega)
  bag n := {Sum.inr n, Sum.inr (n + 1)}
  bag_subset n := by
    rintro t (rfl | rfl)
    · exact sum_inr_mem_chainInstance_domain n
    · exact sum_inr_mem_chainInstance_domain (n + 1)
  union_eq := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl | rfl⟩
      · exact sum_inr_mem_chainInstance_domain n
      · exact sum_inr_mem_chainInstance_domain (n + 1)
    · rintro ⟨a, ⟨n, rfl⟩, i, rfl⟩
      fin_cases i
      · exact ⟨n, Or.inl rfl⟩
      · exact ⟨n, Or.inr rfl⟩
  fact_covered a := by
    rintro ⟨n, rfl⟩
    refine ⟨n, fun i ↦ ?_⟩
    fin_cases i
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  fiber_connected t ht := by
    rcases ht with ⟨a, ⟨n, rfl⟩, i, rfl⟩
    have hk_eq : ∀ k : ℕ, {m : ℕ | (Sum.inr k : Empty ⊕ ℕ) ∈
        ({Sum.inr m, Sum.inr (m + 1)} : Set (Empty ⊕ ℕ))} =
        {m : ℕ | m = k ∨ m + 1 = k} := by
      intro k
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq]
      exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
    have hconn (k : ℕ) :
        ((SimpleGraph.hasse ℕ).induce {m : ℕ | m = k ∨ m + 1 = k}).Preconnected := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      change a = k ∨ a + 1 = k at ha
      change b = k ∨ b + 1 = k at hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact SimpleGraph.Reachable.refl _
      · have hadj : ((SimpleGraph.hasse ℕ).induce {m : ℕ | m = a ∨ m + 1 = a}).Adj
            ⟨a, Or.inl rfl⟩ ⟨b, Or.inr hb⟩ := by
          change (SimpleGraph.hasse ℕ).Adj a b
          rw [hasse_nat_adj_iff]
          exact Or.inr hb
        exact hadj.reachable
      · have hadj : ((SimpleGraph.hasse ℕ).induce {m : ℕ | m = b ∨ m + 1 = b}).Adj
            ⟨a, Or.inr ha⟩ ⟨b, Or.inl rfl⟩ := by
          change (SimpleGraph.hasse ℕ).Adj a b
          rw [hasse_nat_adj_iff]
          exact Or.inl ha
        exact hadj.reachable
      · have hab : a = b := by omega
        subst hab
        exact SimpleGraph.Reachable.refl _
    fin_cases i
    · change ((SimpleGraph.hasse ℕ).induce {m : ℕ | (Sum.inr n : Empty ⊕ ℕ) ∈
          ({Sum.inr m, Sum.inr (m + 1)} : Set (Empty ⊕ ℕ))}).Preconnected
      rw [hk_eq n]
      exact hconn n
    · change ((SimpleGraph.hasse ℕ).induce {m : ℕ | (Sum.inr (n + 1) : Empty ⊕ ℕ) ∈
          ({Sum.inr m, Sum.inr (m + 1)} : Set (Empty ⊕ ℕ))}).Preconnected
      rw [hk_eq (n + 1)]
      exact hconn (n + 1)

/-- Vertex type of `chainInstanceTreeDecomp`. -/
@[simp]
theorem chainInstanceTreeDecomp_Vert : chainInstanceTreeDecomp.Vert = ℕ := rfl

/-- Underlying tree of `chainInstanceTreeDecomp`. -/
@[simp]
theorem chainInstanceTreeDecomp_tree :
    chainInstanceTreeDecomp.tree = SimpleGraph.hasse ℕ := rfl

/-- Bag assignment of `chainInstanceTreeDecomp`. -/
@[simp]
theorem chainInstanceTreeDecomp_bag (n : ℕ) :
    chainInstanceTreeDecomp.bag n = {Sum.inr n, Sum.inr (n + 1)} := rfl

/-- The infinite chain instance has treewidth at most `1`. -/
theorem chainInstance_treewidth_le_one : chainInstance.treewidth ≤ 1 := by
  refine (chainInstance.treewidth_le_width chainInstanceTreeDecomp).trans ?_
  have hle : ∀ n : ℕ, ({Sum.inr n, Sum.inr (n + 1)} : Set (Empty ⊕ ℕ)).encard - 1 ≤ 1 := by
    intro n
    have hcard : ({Sum.inr n, Sum.inr (n + 1)} : Set (Empty ⊕ ℕ)).encard = 2 :=
      Set.encard_pair fun h ↦ by cases Sum.inr.inj h
    rw [hcard]
    decide
  exact InstanceTreeDecomp.width_le_iff.mpr hle

/-- The infinite chain instance has treewidth equal to `1`. -/
theorem chainInstance_treewidth_eq_one : chainInstance.treewidth = 1 := by
  refine le_antisymm chainInstance_treewidth_le_one ?_
  refine le_iInf fun td ↦ ?_
  obtain ⟨v, hv⟩ := td.fact_covered ⟨(), ![Sum.inr 0, Sum.inr 1]⟩ ⟨0, rfl⟩
  have h0 : Sum.inr 0 ∈ td.bag v := by simpa using hv ⟨0, by decide⟩
  have h1 : Sum.inr 1 ∈ td.bag v := by simpa using hv ⟨1, by decide⟩
  have hsub : {Sum.inr 0, Sum.inr 1} ⊆ td.bag v := by
    rintro x (rfl | rfl) <;> assumption
  have hcard : (2 : ℕ∞) ≤ (td.bag v).encard := by
    rw [← Set.encard_pair (show (Sum.inr 0 : Empty ⊕ ℕ) ≠ Sum.inr 1 by simp)]
    exact Set.encard_le_encard hsub
  have hsub1 : (2 : ℕ∞) - 1 ≤ (td.bag v).encard - 1 := tsub_le_tsub_right hcard 1
  have h1le : (1 : ℕ∞) ≤ (2 : ℕ∞) - 1 := by decide
  exact (h1le.trans hsub1).trans (le_iSup (fun w : td.Vert ↦ (td.bag w).encard - 1) v)

end InstanceTreewidth
end RelModelTheory

namespace PaperLib.RelModelTheory
open _root_.RelModelTheory

private noncomputable def liftComapWalk {V₀ V : Type*} (G : SimpleGraph V) (f : V₀ → V)
    (hf : Function.Injective f) :
    ∀ {a b : V} (p : G.Walk a b), (∀ z ∈ p.support, z ∈ Set.range f) →
      ∀ u v : V₀, f u = a → f v = b →
        { q : (G.comap f).Walk u v // ∀ x ∈ q.support, f x ∈ p.support }
  | _, _, .nil, _, u, v, hu, hv => by
    have huv : u = v := hf (hu.trans hv.symm)
    subst huv
    exact ⟨.nil, fun x hx ↦ by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst hx
      simp [hu]⟩
  | _, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj p', hp, u, w, hu, hw => by
    let v : V₀ := Classical.choose (hp b (by simp))
    have hv : f v = b := Classical.choose_spec (hp b (by simp))
    have hadj' : (G.comap f).Adj u v := by
      simpa [SimpleGraph.comap_adj, hu, hv] using hadj
    obtain ⟨q', hq'⟩ := liftComapWalk G f hf p' (fun z hz ↦ hp z (by simp [hz])) v w hv hw
    exact ⟨.cons hadj' q', fun x hx ↦ by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [hu]
      · exact List.mem_cons_of_mem _ (hq' x hx)⟩

section
universe u v w₁ w₂
variable {sig : RelSignature.{u}} {C : Type v}

/-- Treewidth is monotone non-increasing under relational instance isomorphisms across arbitrary
null universes. -/
theorem RelInstance.Iso.treewidth_le {N₁ : Type w₁} {N₂ : Type w₂}
    {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (e : I.Iso J) :
    I.treewidth ≤ J.treewidth := by
  classical
  refine le_iInf fun td ↦ ?_
  let r₀ : td.Vert := td.isTree.nonempty.some
  let SeedIdx := Unit ⊕ I.domain ⊕ (Σ k : ℕ, Fin k → I.domain)
  let seed : SeedIdx → td.Vert
    | .inl () => r₀
    | .inr (.inl x) =>
      Classical.choose (Set.mem_iUnion.mp (td.union_eq.symm ▸ (e.toEquiv x).2 :
        (e.toEquiv x).1 ∈ ⋃ v, td.bag v))
    | .inr (.inr ⟨k, tup⟩) =>
      if h : ∃ v : td.Vert, ∀ i : Fin k, (e.toEquiv (tup i)).1 ∈ td.bag v then
        Classical.choose h
      else r₀
  have hseed_dom : ∀ x : I.domain, (e.toEquiv x).1 ∈ td.bag (seed (.inr (.inl x))) :=
    fun x ↦ Classical.choose_spec (Set.mem_iUnion.mp (td.union_eq.symm ▸ (e.toEquiv x).2 :
      (e.toEquiv x).1 ∈ ⋃ v, td.bag v))
  have hseed_tup : ∀ {k : ℕ} (tup : Fin k → I.domain)
      (h : ∃ v : td.Vert, ∀ i : Fin k, (e.toEquiv (tup i)).1 ∈ td.bag v),
      ∀ i : Fin k, (e.toEquiv (tup i)).1 ∈ td.bag (seed (.inr (.inr ⟨k, tup⟩))) := by
    intro k tup h
    dsimp [seed]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact Classical.choose_spec h
  let walkQ : ∀ q : SeedIdx, td.tree.Walk r₀ (seed q) :=
    fun q ↦ Classical.choice (td.isTree.connected r₀ (seed q))
  let φ : SeedIdx × ℕ → td.Vert := fun p ↦ (walkQ p.1).getVert p.2
  let V₀ := Quot (Setoid.ker φ)
  let mkV : SeedIdx × ℕ → V₀ := Quot.mk (Setoid.ker φ)
  let valV : V₀ → td.Vert := Quot.lift φ fun _ _ h ↦ h
  have valV_inj : Function.Injective valV := fun u v h ↦
    Quot.induction_on₂ u v (fun _ _ hab ↦ Quot.sound hab) h
  let tree₀ : SimpleGraph V₀ := td.tree.comap valV
  have hreach_pair : ∀ (q : SeedIdx) (n : ℕ),
      tree₀.Reachable (mkV (.inl (), 0)) (mkV (q, n)) := by
    intro q n
    induction n with
    | zero =>
      have h0 : mkV (q, 0) = mkV (.inl (), 0) :=
        Quot.sound (by
          change (walkQ q).getVert 0 = (walkQ (.inl ())).getVert 0
          rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_zero])
      rw [h0]
    | succ n ih =>
      by_cases hn : n < (walkQ q).length
      · have hadj : tree₀.Adj (mkV (q, n)) (mkV (q, n + 1)) :=
          (walkQ q).adj_getVert_succ hn
        exact ih.trans hadj.reachable
      · have hle : (walkQ q).length ≤ n := Nat.le_of_not_lt hn
        have hlen_eq : mkV (q, n + 1) = mkV (q, n) := Quot.sound (by
          change (walkQ q).getVert (n + 1) = (walkQ q).getVert n
          rw [(walkQ q).getVert_of_length_le (by omega),
            (walkQ q).getVert_of_length_le hle])
        rw [hlen_eq]
        exact ih
  have hpre : tree₀.Preconnected := by
    intro u v
    refine Quot.induction_on₂ u v (fun p₁ p₂ ↦ ?_)
    exact (hreach_pair p₁.1 p₁.2).symm.trans (hreach_pair p₂.1 p₂.2)
  have _ : Nonempty V₀ := ⟨mkV (.inl (), 0)⟩
  have htree₀ : tree₀.IsTree :=
    ⟨⟨hpre⟩, td.isTree.isAcyclic.comap ⟨valV, id⟩ valV_inj⟩
  let bag₀ : V₀ → Set (C ⊕ N₁) := fun v ↦
    {t | ∃ ht : t ∈ I.domain, (e.toEquiv ⟨t, ht⟩).1 ∈ td.bag (valV v)}
  let td' : InstanceTreeDecomp I :=
    { Vert := V₀
      tree := tree₀
      isTree := htree₀
      bag := bag₀
      bag_subset := fun _ _ ⟨ht, _⟩ ↦ ht
      union_eq := by
        ext t
        simp only [Set.mem_iUnion, bag₀]
        constructor
        · rintro ⟨_, ht, _⟩
          exact ht
        · intro ht
          let q : SeedIdx := .inr (.inl ⟨t, ht⟩)
          refine ⟨mkV (q, (walkQ q).length), ht, ?_⟩
          change (e.toEquiv ⟨t, ht⟩).1 ∈ td.bag ((walkQ q).getVert (walkQ q).length)
          rw [(walkQ q).getVert_length]
          exact hseed_dom ⟨t, ht⟩
      fact_covered := fun a ha ↦ by
        let k := sig.arity a.pred
        let tup : Fin k → I.domain := fun i ↦ ⟨a.args i, I.mem_domain_of_mem_facts ha i⟩
        have haJ : (⟨a.pred, fun i ↦ (e.toEquiv (tup i)).1⟩ : RelAtom sig (C ⊕ N₂)) ∈ J.facts :=
          (e.map_fact_iff (I.mem_domain_of_mem_facts ha)).mp ha
        obtain ⟨vJ, hvJ⟩ := td.fact_covered _ haJ
        have hex : ∃ v : td.Vert, ∀ i : Fin k, (e.toEquiv (tup i)).1 ∈ td.bag v :=
          ⟨vJ, fun i ↦ hvJ i⟩
        let q : SeedIdx := .inr (.inr ⟨k, tup⟩)
        refine ⟨mkV (q, (walkQ q).length), fun i ↦ ⟨I.mem_domain_of_mem_facts ha i, ?_⟩⟩
        change (e.toEquiv (tup i)).1 ∈ td.bag ((walkQ q).getVert (walkQ q).length)
        rw [(walkQ q).getVert_length]
        exact hseed_tup tup hex i
      fiber_connected := fun t ht ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ by
        rcases hu₁ with ⟨ht₁, hy₁⟩
        rcases hu₂ with ⟨ht₂, hy₂⟩
        have hy₂' : (e.toEquiv ⟨t, ht₁⟩).1 ∈ td.bag (valV u₂) := by
          convert hy₂ using 2
        let y : J.domain := e.toEquiv ⟨t, ht₁⟩
        obtain ⟨w₁⟩ := hpre (mkV (.inl (), 0)) u₁
        obtain ⟨w₂⟩ := hpre (mkV (.inl (), 0)) u₂
        let toTd : tree₀ →g td.tree := ⟨valV, id⟩
        let W_sub : td.tree.Walk (valV u₁) (valV u₂) := (w₁.reverse.append w₂).map toTd
        have hW_sub_range : ∀ z ∈ W_sub.support, z ∈ Set.range valV := by
          intro z hz
          rw [SimpleGraph.Walk.support_map] at hz
          rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
          exact ⟨x, rfl⟩
        obtain ⟨w_bag⟩ := td.fiber_connected y.1 y.2 ⟨valV u₁, hy₁⟩ ⟨valV u₂, hy₂'⟩
        let toTd_bag : (td.tree.induce {v | y.1 ∈ td.bag v}) →g td.tree := ⟨Subtype.val, id⟩
        let W_bag : td.tree.Walk (valV u₁) (valV u₂) := w_bag.map toTd_bag
        have hW_bag_mem : ∀ z ∈ W_bag.support, y.1 ∈ td.bag z := by
          intro z hz
          rw [SimpleGraph.Walk.support_map] at hz
          rcases List.mem_map.mp hz with ⟨⟨z', hz'⟩, _, rfl⟩
          exact hz'
        have hpath_eq : W_sub.toPath = W_bag.toPath :=
          (td.isTree.isAcyclic.subsingleton_path _ _).elim W_sub.toPath W_bag.toPath
        have hP_range : ∀ z ∈ W_sub.toPath.1.support, z ∈ Set.range valV :=
          fun z hz ↦ hW_sub_range z (SimpleGraph.Walk.support_toPath_subset_support W_sub hz)
        have hP_mem : ∀ z ∈ W_sub.toPath.1.support, y.1 ∈ td.bag z := by
          intro z hz
          rw [hpath_eq] at hz
          exact hW_bag_mem z (SimpleGraph.Walk.support_toPath_subset_support W_bag hz)
        obtain ⟨q₀, hq₀⟩ :=
          liftComapWalk td.tree valV valV_inj W_sub.toPath.1 hP_range u₁ u₂ rfl rfl
        have hq₀_fib : ∀ x ∈ q₀.support, x ∈ {v : V₀ | t ∈ bag₀ v} :=
          fun x hx ↦ ⟨ht₁, hP_mem (valV x) (hq₀ x hx)⟩
        exact ⟨q₀.induce {v : V₀ | t ∈ bag₀ v} hq₀_fib⟩ }
  refine (I.treewidth_le_width td').trans (iSup_le fun v ↦ ?_)
  have hequiv : ↥(td'.bag v) ≃ ↥(td.bag (valV v)) :=
    { toFun := fun x ↦ ⟨(e.toEquiv ⟨x.1, x.2.1⟩).1, x.2.2⟩
      invFun := fun y ↦
        ⟨(e.toEquiv.symm ⟨y.1, td.bag_subset (valV v) y.2⟩).1,
         (e.toEquiv.symm ⟨y.1, td.bag_subset (valV v) y.2⟩).2,
         by simp [y.2]⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  have henc : (td'.bag v).encard = (td.bag (valV v)).encard := Set.encard_congr hequiv
  exact (tsub_le_tsub_right henc.le 1).trans (le_iSup (fun w : td.Vert ↦ (td.bag w).encard - 1) _)

/-- Treewidth is invariant under relational instance isomorphisms across arbitrary null
universes. -/
theorem RelInstance.Iso.treewidth_eq {N₁ : Type w₁} {N₂ : Type w₂}
    {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (e : I.Iso J) :
    I.treewidth = J.treewidth :=
  le_antisymm e.treewidth_le e.symm.treewidth_le

/-- Isomorphic relational instances have equal treewidth across arbitrary null universes. -/
theorem RelInstance.Isomorphic.treewidth_eq {N₁ : Type w₁} {N₂ : Type w₂}
    {I : RelInstance sig C N₁} {J : RelInstance sig C N₂} (h : I.Isomorphic J) :
    I.treewidth = J.treewidth :=
  let ⟨e⟩ := h
  e.treewidth_eq

end
end PaperLib.RelModelTheory

namespace RelModelTheory
open PaperLib.RelModelTheory
universe u v w w₁ w₂
section InstanceTreewidth

/-- Treewidth generalizes expansion width on relational instances. -/
theorem treewidth_generalizes_expansionWidth {sig : RelSignature.{u}} {C : Type v} :
    WidthMeasure.Generalizes
      (fun {N : Type w} (I : RelInstance sig C N) ↦ I.treewidth)
      (expansionWidth sig C) := by
  rw [WidthMeasure.generalizes_iff_lt_top]
  intro N I _ hexp
  rw [expansionWidth_lt_top_iff] at hexp
  exact RelInstance.treewidth_lt_top_of_finite hexp

/-- Expansion width does not generalize treewidth: `chainInstance` has treewidth `1` but
infinite expansion width. -/
theorem not_expansionWidth_generalizes_treewidth :
    ¬ WidthMeasure.Generalizes.{0, 0, 0}
        (expansionWidth chainSig Empty)
        (fun I ↦ I.treewidth) := by
  intro hgen
  have htop : chainInstance.treewidth = ⊤ :=
    hgen chainInstance chainInstance_isCountable expansionWidth_chainInstance
  rw [chainInstance_treewidth_eq_one] at htop
  simp at htop

end InstanceTreewidth
end RelModelTheory

/-! ### 3. Countable Standardization, Friendliness, Expressibility, and Width Controllability -/

namespace PaperLib.RelModelTheory

section
universe u v w

/-- Every countable relational instance `I : RelInstance sig C N` is isomorphic to a countable
instance over natural-number nulls `ℕ`. -/
theorem RelInstance.IsCountable.exists_iso_nat {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    {I : RelInstance sig C N} (hI : I.IsCountable) :
    ∃ J : RelInstance sig C ℕ, J.IsCountable ∧ Nonempty (I.Iso J) := by
  classical
  let S : Set N := {n : N | Sum.inr n ∈ I.domain}
  have hinj_S : Function.Injective (fun x : S ↦ (⟨Sum.inr x.1, x.2⟩ : I.domain)) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val hab))
  have _ : Countable I.domain := hI.to_subtype
  have _ : Countable S := hinj_S.countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  let toTerm : I.domain → C ⊕ ℕ
    | ⟨.inl c, _⟩ => .inl c
    | ⟨.inr n, hn⟩ => .inr (f ⟨n, hn⟩)
  have htoTerm_inj : Function.Injective toTerm := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ hab
    · simp only [toTerm, Sum.inl.injEq] at hab
      subst hab; rfl
    · simp [toTerm] at hab
    · simp [toTerm] at hab
    · simp only [toTerm, Sum.inr.injEq] at hab
      have hsub : (⟨a, ha⟩ : S) = ⟨b, hb⟩ := hf hab
      exact Subtype.ext (congrArg (fun z : S ↦ (Sum.inr z.1 : C ⊕ N)) hsub)
  let J : RelInstance sig C ℕ :=
    { facts := {b | ∃ a ∈ I.facts, ∃ ha : a ∈ I.facts,
        b = ⟨a.pred, fun i ↦ toTerm ⟨a.args i, I.mem_domain_of_mem_facts ha i⟩⟩}
      domain := Set.range toTerm
      mem_domain_of_mem_facts := by
        rintro _ ⟨a, _, _, rfl⟩ i
        exact ⟨_, rfl⟩ }
  let eEquiv : I.domain ≃ J.domain := Equiv.ofInjective toTerm htoTerm_inj
  let e : I.Iso J :=
    { toEquiv := eEquiv
      map_const := fun _ _ ↦ rfl
      inv_const := fun c hcJ ↦ by
        rcases hcJ with ⟨⟨t | t, ht⟩, htc⟩
        · have hceq : t = c := Sum.inl.inj htc
          subst hceq
          have heq : eEquiv ⟨Sum.inl t, ht⟩ = ⟨Sum.inl t, ⟨⟨Sum.inl t, ht⟩, rfl⟩⟩ := rfl
          change (eEquiv.symm ⟨Sum.inl t, ⟨⟨Sum.inl t, ht⟩, rfl⟩⟩).1 = Sum.inl t
          rw [← heq, Equiv.symm_apply_apply]
        · simp [toTerm] at htc
      map_fact_iff := fun {a} ha ↦ by
        constructor
        · intro haI
          exact ⟨a, haI, haI, rfl⟩
        · rintro ⟨a', ha'I, ha'I', hmap⟩
          rcases a with ⟨pa, fa⟩
          rcases a' with ⟨pa', fa'⟩
          have hp : pa' = pa := (congrArg RelAtom.pred hmap).symm
          dsimp only at ha ha'I' hmap
          subst hp
          have hargs :
              (fun i ↦ toTerm ⟨fa' i, I.mem_domain_of_mem_facts ha'I' i⟩) =
                fun i ↦ (eEquiv ⟨fa i, ha i⟩).1 := by
            exact (eq_of_heq (RelAtom.ext_iff.mp hmap).2).symm
          have hfa : fa' = fa := funext fun i ↦ by
            have hi := congrFun hargs i
            have hi' : toTerm ⟨fa' i, I.mem_domain_of_mem_facts ha'I' i⟩ =
                toTerm ⟨fa i, ha i⟩ := hi
            exact congrArg Subtype.val (htoTerm_inj hi')
          subst hfa
          exact ha'I }
  exact ⟨J, (RelInstance.Isomorphic.isCountable_iff ⟨e⟩).mp hI, ⟨e⟩⟩

end
end PaperLib.RelModelTheory

namespace RelModelTheory
open PaperLib.RelModelTheory
universe u v w w₁ w₂
section DecidabilityFramework

/-- A fragment `F : Set Lang` has the *finite `w`-width model property* if every sentence `φ ∈ F`
admitting a countable model also admits a countable model of finite `w`-width. -/
def HasFiniteWidthModelProperty {sig : RelSignature.{u}} {C : Type v} {Lang : Type*}
    (Models : ∀ {N : Type w}, RelInstance sig C N → Lang → Prop)
    (F : Set Lang) (w : WidthMeasure.{u, v, w} sig C) : Prop :=
  ∀ φ ∈ F, (∃ (N : Type w) (I : RelInstance sig C N), I.IsCountable ∧ Models I φ) →
    ∃ (N : Type w) (J : RelInstance sig C N), J.IsCountable ∧ w J < ⊤ ∧ Models J φ

/-- Definitional unfolding of `RelModelTheory.HasFiniteWidthModelProperty`. -/
theorem hasFiniteWidthModelProperty_def {sig : RelSignature.{u}} {C : Type v} {Lang : Type*}
    (Models : ∀ {N : Type w}, RelInstance sig C N → Lang → Prop)
    (F : Set Lang) (w : WidthMeasure.{u, v, w} sig C) :
    HasFiniteWidthModelProperty Models F w =
      (∀ φ ∈ F, (∃ (N : Type w) (I : RelInstance sig C N), I.IsCountable ∧ Models I φ) →
        ∃ (N : Type w) (J : RelInstance sig C N), J.IsCountable ∧ w J < ⊤ ∧ Models J φ) := by rfl

/-- Characterization of `RelModelTheory.HasFiniteWidthModelProperty`. -/
@[simp, grind =]
theorem hasFiniteWidthModelProperty_iff {sig : RelSignature.{u}} {C : Type v} {Lang : Type*}
    {Models : ∀ {N : Type w}, RelInstance sig C N → Lang → Prop}
    {F : Set Lang} {w : WidthMeasure.{u, v, w} sig C} :
    HasFiniteWidthModelProperty Models F w ↔
      ∀ φ ∈ F, (∃ (N : Type w) (I : RelInstance sig C N), I.IsCountable ∧ Models I φ) →
        ∃ (N : Type w) (J : RelInstance sig C N), J.IsCountable ∧ w J < ⊤ ∧ Models J φ := Iff.rfl

/-- Monotonicity of `HasFiniteWidthModelProperty` under `WidthMeasure.Generalizes` and fragment
inclusion. -/
theorem HasFiniteWidthModelProperty.mono {sig : RelSignature.{u}} {C : Type v} {Lang : Type*}
    {Models : ∀ {N : Type w}, RelInstance sig C N → Lang → Prop}
    {w₁ w₂ : WidthMeasure.{u, v, w} sig C} {F' F : Set Lang}
    (hw : w₁.Generalizes w₂) (hF : F' ⊆ F)
    (h : HasFiniteWidthModelProperty Models F w₂) :
    HasFiniteWidthModelProperty Models F' w₁ := by
  intro φ hφ hex
  obtain ⟨N, J, hJc, hw₂J, hmod⟩ := h φ (hF hφ) hex
  exact ⟨N, J, hJc, hw.isFiniteWidth hJc hw₂J, hmod⟩

/-- A width measure `w` is *friendly* for `(Models, F)` if the set of pairs `(n, Ξ) : ℕ × Lang`
with `Ξ ∈ F` admitting a countable model `I : RelInstance sig C ℕ` of width `w I ≤ n` is
recursively enumerable (`REPred`). -/
def WidthMeasure.IsFriendly {sig : RelSignature.{u}} {C : Type v}
    (w : WidthMeasure.{u, v, 0} sig C) {Lang : Type*} [Primcodable Lang]
    (Models : RelInstance sig C ℕ → Lang → Prop) (F : Set Lang) : Prop :=
  REPred fun p : ℕ × Lang ↦
    p.2 ∈ F ∧ ∃ I : RelInstance sig C ℕ, I.IsCountable ∧ w I ≤ (p.1 : ℕ∞) ∧ Models I p.2

/-- Definitional unfolding of `WidthMeasure.IsFriendly`. -/
theorem WidthMeasure.isFriendly_def {sig : RelSignature.{u}} {C : Type v}
    (w : WidthMeasure.{u, v, 0} sig C) {Lang : Type*} [Primcodable Lang]
    (Models : RelInstance sig C ℕ → Lang → Prop) (F : Set Lang) :
    w.IsFriendly Models F =
      REPred fun p : ℕ × Lang ↦
        p.2 ∈ F ∧ ∃ I : RelInstance sig C ℕ, I.IsCountable ∧ w I ≤ (p.1 : ℕ∞) ∧ Models I p.2 := by
  rfl

/-- Characterization of `WidthMeasure.IsFriendly`. -/
@[simp, grind =]
theorem WidthMeasure.isFriendly_iff {sig : RelSignature.{u}} {C : Type v}
    {w : WidthMeasure.{u, v, 0} sig C} {Lang : Type*} [Primcodable Lang]
    {Models : RelInstance sig C ℕ → Lang → Prop} {F : Set Lang} :
    w.IsFriendly Models F ↔
      REPred fun p : ℕ × Lang ↦
        p.2 ∈ F ∧ ∃ I : RelInstance sig C ℕ,
          I.IsCountable ∧ w I ≤ (p.1 : ℕ∞) ∧ Models I p.2 := Iff.rfl

private lemma rePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a ↦ p a ∧ q a := by
  rw [rePred_iff_exists_primrec₂_bool] at hp hq ⊢
  obtain ⟨f, hf, hfp⟩ := hp
  obtain ⟨g, hg, hgq⟩ := hq
  refine ⟨fun a w ↦ f a w.unpair.1 && g a w.unpair.2, ?_, fun a ↦ ?_⟩
  · exact (Primrec.and.comp
      (hf.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
      (hg.comp Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).to₂
  · simp only [Bool.and_eq_true, hfp, hgq]
    exact ⟨fun ⟨⟨w₁, h1⟩, ⟨w₂, h2⟩⟩ ↦ ⟨Nat.pair w₁ w₂, by simpa [Nat.unpair_pair] using ⟨h1, h2⟩⟩,
      fun ⟨w, h1, h2⟩ ↦ ⟨⟨w.unpair.1, h1⟩, ⟨w.unpair.2, h2⟩⟩⟩

private lemma rePred_exists_nat {α : Type*} [Primcodable α] {p : ℕ × α → Prop}
    (hp : REPred p) : REPred fun a ↦ ∃ n : ℕ, p (n, a) := by
  rw [rePred_iff_exists_primrec₂_bool] at hp ⊢
  obtain ⟨f, hf, hfp⟩ := hp
  refine ⟨fun a w ↦ f (w.unpair.1, a) w.unpair.2, ?_, fun a ↦ ?_⟩
  · exact (hf.comp
      ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair Primrec.fst)
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).to₂
  · constructor
    · rintro ⟨n, hn⟩
      obtain ⟨k, hk⟩ := (hfp (n, a)).mp hn
      exact ⟨Nat.pair n k, by simpa [Nat.unpair_pair] using hk⟩
    · rintro ⟨w, hw⟩
      exact ⟨w.unpair.1, (hfp (w.unpair.1, a)).mpr ⟨w.unpair.2, hw⟩⟩

/-- Any friendly width measure makes finite-width countable satisfiability on `F` recursively
enumerable. -/
theorem WidthMeasure.IsFriendly.rePred_satisfiable_finite_width
    {sig : RelSignature.{u}} {C : Type v} {w : WidthMeasure.{u, v, 0} sig C}
    {Lang : Type*} [Primcodable Lang] {Models : RelInstance sig C ℕ → Lang → Prop}
    {F : Set Lang} (hw : w.IsFriendly Models F) :
    REPred fun φ : Lang ↦
      φ ∈ F ∧ ∃ I : RelInstance sig C ℕ, I.IsCountable ∧ w I < ⊤ ∧ Models I φ := by
  refine (rePred_exists_nat hw).of_eq fun φ ↦ ?_
  constructor
  · rintro ⟨n, hF, I, hIc, hle, hmod⟩
    exact ⟨hF, I, hIc, hle.trans_lt (ENat.natCast_lt_top n), hmod⟩
  · rintro ⟨hF, I, hIc, hlt, hmod⟩
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    exact ⟨n, hF, I, hIc, hn ▸ le_rfl, hmod⟩

/-- Restriction of a friendly width measure to a computable subfragment `F' ⊆ F` remains
friendly. -/
theorem WidthMeasure.IsFriendly.mono {sig : RelSignature.{u}} {C : Type v}
    {w : WidthMeasure.{u, v, 0} sig C} {Lang : Type*} [Primcodable Lang]
    {Models : RelInstance sig C ℕ → Lang → Prop} {F' F : Set Lang}
    (hF' : ComputablePred fun φ : Lang ↦ φ ∈ F') (hsub : F' ⊆ F)
    (hw : w.IsFriendly Models F) : w.IsFriendly Models F' := by
  have hre_sub : REPred fun p : ℕ × Lang ↦ p.2 ∈ F' := hF'.to_re.comp Computable.snd
  refine (rePred_and hre_sub hw).of_eq fun p ↦ ?_
  constructor
  · rintro ⟨hp', _, hrest⟩
    exact ⟨hp', hrest⟩
  · rintro ⟨hp', hrest⟩
    exact ⟨hp', hsub hp', hrest⟩

/-- Fragment `(Q, ModelsQ)` is *effectively expressible in* `(L, ModelsL)` if there exists a
computable translation `tr : LangQ → LangL` mapping `Q` into `L` and preserving satisfaction on
every countable instance. -/
def IsEffectivelyExpressibleIn {sig : RelSignature.{u}} {C : Type v}
    {LangQ LangL : Type*} [Primcodable LangQ] [Primcodable LangL]
    (ModelsQ : ∀ {N : Type w}, RelInstance sig C N → LangQ → Prop)
    (ModelsL : ∀ {N : Type w}, RelInstance sig C N → LangL → Prop)
    (Q : Set LangQ) (L : Set LangL) : Prop :=
  ∃ tr : LangQ → LangL, Computable tr ∧
    (∀ q ∈ Q, tr q ∈ L) ∧
    (∀ q ∈ Q, ∀ {N : Type w} (I : RelInstance sig C N), I.IsCountable →
      (ModelsQ I q ↔ ModelsL I (tr q)))

/-- Definitional unfolding of `RelModelTheory.IsEffectivelyExpressibleIn`. -/
theorem isEffectivelyExpressibleIn_def {sig : RelSignature.{u}} {C : Type v}
    {LangQ LangL : Type*} [Primcodable LangQ] [Primcodable LangL]
    (ModelsQ : ∀ {N : Type w}, RelInstance sig C N → LangQ → Prop)
    (ModelsL : ∀ {N : Type w}, RelInstance sig C N → LangL → Prop)
    (Q : Set LangQ) (L : Set LangL) :
    IsEffectivelyExpressibleIn ModelsQ ModelsL Q L =
      (∃ tr : LangQ → LangL, Computable tr ∧
        (∀ q ∈ Q, tr q ∈ L) ∧
        (∀ q ∈ Q, ∀ {N : Type w} (I : RelInstance sig C N), I.IsCountable →
          (ModelsQ I q ↔ ModelsL I (tr q)))) := by rfl

/-- Characterization of `RelModelTheory.IsEffectivelyExpressibleIn`. -/
@[simp, grind =]
theorem isEffectivelyExpressibleIn_iff {sig : RelSignature.{u}} {C : Type v}
    {LangQ LangL : Type*} [Primcodable LangQ] [Primcodable LangL]
    {ModelsQ : ∀ {N : Type w}, RelInstance sig C N → LangQ → Prop}
    {ModelsL : ∀ {N : Type w}, RelInstance sig C N → LangL → Prop}
    {Q : Set LangQ} {L : Set LangL} :
    IsEffectivelyExpressibleIn ModelsQ ModelsL Q L ↔
      ∃ tr : LangQ → LangL, Computable tr ∧
        (∀ q ∈ Q, tr q ∈ L) ∧
        (∀ q ∈ Q, ∀ {N : Type w} (I : RelInstance sig C N), I.IsCountable →
          (ModelsQ I q ↔ ModelsL I (tr q))) := Iff.rfl

/-- Effective expressibility is reflexive. -/
theorem IsEffectivelyExpressibleIn.refl {sig : RelSignature.{u}} {C : Type v}
    {Lang : Type*} [Primcodable Lang]
    (Models : ∀ {N : Type w}, RelInstance sig C N → Lang → Prop) (Q : Set Lang) :
    IsEffectivelyExpressibleIn Models Models Q Q :=
  ⟨id, Computable.id, fun _ hq ↦ hq, fun _ _ _ _ _ ↦ Iff.rfl⟩

/-- Effective expressibility is transitive. -/
theorem IsEffectivelyExpressibleIn.trans {sig : RelSignature.{u}} {C : Type v}
    {Lang₁ Lang₂ Lang₃ : Type*} [Primcodable Lang₁] [Primcodable Lang₂] [Primcodable Lang₃]
    {M₁ : ∀ {N : Type w}, RelInstance sig C N → Lang₁ → Prop}
    {M₂ : ∀ {N : Type w}, RelInstance sig C N → Lang₂ → Prop}
    {M₃ : ∀ {N : Type w}, RelInstance sig C N → Lang₃ → Prop}
    {Q₁ : Set Lang₁} {Q₂ : Set Lang₂} {Q₃ : Set Lang₃}
    (h₁₂ : IsEffectivelyExpressibleIn M₁ M₂ Q₁ Q₂)
    (h₂₃ : IsEffectivelyExpressibleIn M₂ M₃ Q₂ Q₃) :
    IsEffectivelyExpressibleIn M₁ M₃ Q₁ Q₃ := by
  rcases h₁₂ with ⟨tr₁, htr₁, hmem₁, heq₁⟩
  rcases h₂₃ with ⟨tr₂, htr₂, hmem₂, heq₂⟩
  refine ⟨tr₂ ∘ tr₁, htr₂.comp htr₁, fun q hq ↦ hmem₂ _ (hmem₁ q hq), fun q hq N I hI ↦ ?_⟩
  exact (heq₁ q hq I hI).trans (heq₂ (tr₁ q) (hmem₁ q hq) I hI)

/-- Friendliness transfers backward along effective expressibility for computable fragments. -/
theorem IsEffectivelyExpressibleIn.isFriendly_transfer {sig : RelSignature.{u}} {C : Type v}
    {LangQ LangL : Type*} [Primcodable LangQ] [Primcodable LangL]
    {ModelsQ : ∀ {N : Type}, RelInstance sig C N → LangQ → Prop}
    {ModelsL : ∀ {N : Type}, RelInstance sig C N → LangL → Prop}
    {Q : Set LangQ} {L : Set LangL} {w : WidthMeasure.{u, v, 0} sig C}
    (hQ : ComputablePred fun q : LangQ ↦ q ∈ Q)
    (hexpr : IsEffectivelyExpressibleIn ModelsQ ModelsL Q L)
    (hL : w.IsFriendly (fun I ↦ ModelsL I) L) :
    w.IsFriendly (fun I ↦ ModelsQ I) Q := by
  rcases hexpr with ⟨tr, htr, hmem, heq⟩
  have hcomp : REPred fun p : ℕ × LangQ ↦
      tr p.2 ∈ L ∧ ∃ I : RelInstance sig C ℕ,
        I.IsCountable ∧ w I ≤ (p.1 : ℕ∞) ∧ ModelsL I (tr p.2) :=
    hL.comp (Computable.fst.pair (htr.comp Computable.snd))
  have hq_re : REPred fun p : ℕ × LangQ ↦ p.2 ∈ Q := hQ.to_re.comp Computable.snd
  refine (rePred_and hq_re hcomp).of_eq fun p ↦ ?_
  constructor
  · rintro ⟨hpQ, _, I, hIc, hle, hmodL⟩
    exact ⟨hpQ, I, hIc, hle, (heq p.2 hpQ I hIc).mpr hmodL⟩
  · rintro ⟨hpQ, I, hIc, hle, hmodQ⟩
    exact ⟨hpQ, hmem p.2 hpQ, I, hIc, hle, (heq p.2 hpQ I hIc).mp hmodQ⟩

/-- A pair `(F, Q)` is *`w`-width-controllable* if whenever `Φ ∈ F` and `q ∈ Q` admit a countable
countermodel `I` (satisfying `Φ` and falsifying `q`), there exists a countable countermodel `J` of
finite `w`-width (`w J < ⊤`). -/
def IsWidthControllable {sig : RelSignature.{u}} {C : Type v}
    {LangF LangQ : Type*}
    (ModelsF : ∀ {N : Type w}, RelInstance sig C N → LangF → Prop)
    (ModelsQ : ∀ {N : Type w}, RelInstance sig C N → LangQ → Prop)
    (w : WidthMeasure.{u, v, w} sig C) (F : Set LangF) (Q : Set LangQ) : Prop :=
  ∀ Φ ∈ F, ∀ q ∈ Q,
    (∃ (N : Type w) (I : RelInstance sig C N), I.IsCountable ∧ ModelsF I Φ ∧ ¬ ModelsQ I q) →
      ∃ (N : Type w) (J : RelInstance sig C N),
        J.IsCountable ∧ w J < ⊤ ∧ ModelsF J Φ ∧ ¬ ModelsQ J q

/-- Definitional unfolding of `RelModelTheory.IsWidthControllable`. -/
theorem isWidthControllable_def {sig : RelSignature.{u}} {C : Type v}
    {LangF LangQ : Type*}
    (ModelsF : ∀ {N : Type w}, RelInstance sig C N → LangF → Prop)
    (ModelsQ : ∀ {N : Type w}, RelInstance sig C N → LangQ → Prop)
    (w : WidthMeasure.{u, v, w} sig C) (F : Set LangF) (Q : Set LangQ) :
    IsWidthControllable ModelsF ModelsQ w F Q =
      (∀ Φ ∈ F, ∀ q ∈ Q,
        (∃ (N : Type w) (I : RelInstance sig C N), I.IsCountable ∧ ModelsF I Φ ∧ ¬ ModelsQ I q) →
          ∃ (N : Type w) (J : RelInstance sig C N),
            J.IsCountable ∧ w J < ⊤ ∧ ModelsF J Φ ∧ ¬ ModelsQ J q) := by rfl

/-- Characterization of `RelModelTheory.IsWidthControllable`. -/
@[simp, grind =]
theorem isWidthControllable_iff {sig : RelSignature.{u}} {C : Type v}
    {LangF LangQ : Type*}
    {ModelsF : ∀ {N : Type w}, RelInstance sig C N → LangF → Prop}
    {ModelsQ : ∀ {N : Type w}, RelInstance sig C N → LangQ → Prop}
    {w : WidthMeasure.{u, v, w} sig C} {F : Set LangF} {Q : Set LangQ} :
    IsWidthControllable ModelsF ModelsQ w F Q ↔
      ∀ Φ ∈ F, ∀ q ∈ Q,
        (∃ (N : Type w) (I : RelInstance sig C N), I.IsCountable ∧ ModelsF I Φ ∧ ¬ ModelsQ I q) →
          ∃ (N : Type w) (J : RelInstance sig C N),
            J.IsCountable ∧ w J < ⊤ ∧ ModelsF J Φ ∧ ¬ ModelsQ J q := Iff.rfl

/-- Monotonicity of `IsWidthControllable` under width generalization and fragment inclusion. -/
theorem IsWidthControllable.mono {sig : RelSignature.{u}} {C : Type v}
    {LangF LangQ : Type*}
    {ModelsF : ∀ {N : Type w}, RelInstance sig C N → LangF → Prop}
    {ModelsQ : ∀ {N : Type w}, RelInstance sig C N → LangQ → Prop}
    {w₁ w₂ : WidthMeasure.{u, v, w} sig C} {F' F : Set LangF} {Q' Q : Set LangQ}
    (hw : w₁.Generalizes w₂) (hF : F' ⊆ F) (hQ : Q' ⊆ Q)
    (h : IsWidthControllable ModelsF ModelsQ w₂ F Q) :
    IsWidthControllable ModelsF ModelsQ w₁ F' Q' := by
  intro Φ hΦ q hq hex
  obtain ⟨N, J, hJc, hw₂J, hmodF, hnmodQ⟩ := h Φ (hF hΦ) q (hQ hq) hex
  exact ⟨N, J, hJc, hw.isFiniteWidth hJc hw₂J, hmodF, hnmodQ⟩

end DecidabilityFramework

/-! ### 4. Homomorphism-Closed Queries and Universal Model Sets -/

section UniversalModels

/-- A query `q` is *homomorphism-closed* under `Models` if satisfaction transfers forward along
every instance homomorphism `I → J`. -/
def IsHomClosed {sig : RelSignature.{u}} {C : Type v} {Q : Type*}
    (Models : ∀ {N : Type w}, RelInstance sig C N → Q → Prop) (q : Q) : Prop :=
  ∀ {N₁ N₂ : Type w} {I : RelInstance sig C N₁} {J : RelInstance sig C N₂},
    Models I q → Nonempty (I.Hom J) → Models J q

/-- Definitional unfolding of `RelModelTheory.IsHomClosed`. -/
theorem isHomClosed_def {sig : RelSignature.{u}} {C : Type v} {Q : Type*}
    (Models : ∀ {N : Type w}, RelInstance sig C N → Q → Prop) (q : Q) :
    IsHomClosed Models q =
      (∀ {N₁ N₂ : Type w} {I : RelInstance sig C N₁} {J : RelInstance sig C N₂},
        Models I q → Nonempty (I.Hom J) → Models J q) := by rfl

/-- Characterization of `RelModelTheory.IsHomClosed`. -/
@[simp, grind =]
theorem isHomClosed_iff {sig : RelSignature.{u}} {C : Type v} {Q : Type*}
    {Models : ∀ {N : Type w}, RelInstance sig C N → Q → Prop} {q : Q} :
    IsHomClosed Models q ↔
      ∀ {N₁ N₂ : Type w} {I : RelInstance sig C N₁} {J : RelInstance sig C N₂},
        Models I q → Nonempty (I.Hom J) → Models J q := Iff.rfl

/-- A set of instances `U` is a *universal model set* for `Φ` under `Models` if every `I ∈ U`
satisfies `Φ` and every model `J` of `Φ` admits a homomorphism from some `I ∈ U`. -/
def IsUniversalModelSet {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    (Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop)
    (Φ : F) {N₀ : Type w} (U : Set (RelInstance sig C N₀)) : Prop :=
  (∀ I ∈ U, Models I Φ) ∧
    ∀ {N : Type w} (J : RelInstance sig C N), Models J Φ → ∃ I ∈ U, Nonempty (I.Hom J)

/-- Definitional unfolding of `RelModelTheory.IsUniversalModelSet`. -/
theorem isUniversalModelSet_def {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    (Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop)
    (Φ : F) {N₀ : Type w} (U : Set (RelInstance sig C N₀)) :
    IsUniversalModelSet Models Φ U =
      ((∀ I ∈ U, Models I Φ) ∧
        ∀ {N : Type w} (J : RelInstance sig C N), Models J Φ → ∃ I ∈ U, Nonempty (I.Hom J)) := by
  rfl

/-- Characterization of `RelModelTheory.IsUniversalModelSet`. -/
@[simp, grind =]
theorem isUniversalModelSet_iff {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    {Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop}
    {Φ : F} {N₀ : Type w} {U : Set (RelInstance sig C N₀)} :
    IsUniversalModelSet Models Φ U ↔
      (∀ I ∈ U, Models I Φ) ∧
        ∀ {N : Type w} (J : RelInstance sig C N), Models J Φ → ∃ I ∈ U, Nonempty (I.Hom J) :=
  Iff.rfl

/-- A set of instances `U` is a *finitely universal model set* for `Φ` under `Models` if every
`I ∈ U` satisfies `Φ` and for every model `J` of `Φ`, some `I ∈ U` embeds every finite
subinstance `I' ⊆ I` homomorphically into `J`. -/
def IsFinitelyUniversalModelSet {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    (Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop)
    (Φ : F) {N₀ : Type w} (U : Set (RelInstance sig C N₀)) : Prop :=
  (∀ I ∈ U, Models I Φ) ∧
    ∀ {N : Type w} (J : RelInstance sig C N), Models J Φ →
      ∃ I ∈ U, ∀ I' : RelInstance sig C N₀, I' ⊆ I → I'.IsFinite → Nonempty (I'.Hom J)

/-- Definitional unfolding of `RelModelTheory.IsFinitelyUniversalModelSet`. -/
theorem isFinitelyUniversalModelSet_def {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    (Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop)
    (Φ : F) {N₀ : Type w} (U : Set (RelInstance sig C N₀)) :
    IsFinitelyUniversalModelSet Models Φ U =
      ((∀ I ∈ U, Models I Φ) ∧
        ∀ {N : Type w} (J : RelInstance sig C N), Models J Φ →
          ∃ I ∈ U, ∀ I' : RelInstance sig C N₀, I' ⊆ I → I'.IsFinite → Nonempty (I'.Hom J)) := by
  rfl

/-- Characterization of `RelModelTheory.IsFinitelyUniversalModelSet`. -/
@[simp, grind =]
theorem isFinitelyUniversalModelSet_iff {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    {Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop}
    {Φ : F} {N₀ : Type w} {U : Set (RelInstance sig C N₀)} :
    IsFinitelyUniversalModelSet Models Φ U ↔
      (∀ I ∈ U, Models I Φ) ∧
        ∀ {N : Type w} (J : RelInstance sig C N), Models J Φ →
          ∃ I ∈ U, ∀ I' : RelInstance sig C N₀, I' ⊆ I → I'.IsFinite → Nonempty (I'.Hom J) :=
  Iff.rfl

/-- An instance `I` is a *universal model* for `Φ` under `Models` if it satisfies `Φ` and admits a
homomorphism into every model `J` of `Φ`. -/
def IsUniversalModel {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    (Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop)
    (Φ : F) {N₀ : Type w} (I : RelInstance sig C N₀) : Prop :=
  Models I Φ ∧ ∀ {N : Type w} (J : RelInstance sig C N), Models J Φ → Nonempty (I.Hom J)

/-- Definitional unfolding of `RelModelTheory.IsUniversalModel`. -/
theorem isUniversalModel_def {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    (Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop)
    (Φ : F) {N₀ : Type w} (I : RelInstance sig C N₀) :
    IsUniversalModel Models Φ I =
      (Models I Φ ∧ ∀ {N : Type w} (J : RelInstance sig C N), Models J Φ → Nonempty (I.Hom J)) := by
  rfl

/-- Characterization of `RelModelTheory.IsUniversalModel`. -/
@[simp, grind =]
theorem isUniversalModel_iff {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    {Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop}
    {Φ : F} {N₀ : Type w} {I : RelInstance sig C N₀} :
    IsUniversalModel Models Φ I ↔
      Models I Φ ∧ ∀ {N : Type w} (J : RelInstance sig C N), Models J Φ → Nonempty (I.Hom J) :=
  Iff.rfl

/-- `I` is a universal model iff `{I}` is a universal model set. -/
theorem isUniversalModel_iff_isUniversalModelSet_singleton
    {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    {Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop}
    {Φ : F} {N₀ : Type w} {I : RelInstance sig C N₀} :
    IsUniversalModel Models Φ I ↔ IsUniversalModelSet Models Φ ({I} : Set _) := by
  simp [isUniversalModel_iff, isUniversalModelSet_iff]

/-- An instance `I` is a *finitely universal model* for `Φ` under `Models` if it satisfies `Φ` and
every finite subinstance `I' ⊆ I` admits a homomorphism into every model `J` of `Φ`. -/
def IsFinitelyUniversalModel {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    (Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop)
    (Φ : F) {N₀ : Type w} (I : RelInstance sig C N₀) : Prop :=
  Models I Φ ∧
    ∀ {N : Type w} (J : RelInstance sig C N), Models J Φ →
      ∀ I' : RelInstance sig C N₀, I' ⊆ I → I'.IsFinite → Nonempty (I'.Hom J)

/-- Definitional unfolding of `RelModelTheory.IsFinitelyUniversalModel`. -/
theorem isFinitelyUniversalModel_def {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    (Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop)
    (Φ : F) {N₀ : Type w} (I : RelInstance sig C N₀) :
    IsFinitelyUniversalModel Models Φ I =
      (Models I Φ ∧
        ∀ {N : Type w} (J : RelInstance sig C N), Models J Φ →
          ∀ I' : RelInstance sig C N₀, I' ⊆ I → I'.IsFinite → Nonempty (I'.Hom J)) := by rfl

/-- Characterization of `RelModelTheory.IsFinitelyUniversalModel`. -/
@[simp, grind =]
theorem isFinitelyUniversalModel_iff {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    {Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop}
    {Φ : F} {N₀ : Type w} {I : RelInstance sig C N₀} :
    IsFinitelyUniversalModel Models Φ I ↔
      Models I Φ ∧
        ∀ {N : Type w} (J : RelInstance sig C N), Models J Φ →
          ∀ I' : RelInstance sig C N₀, I' ⊆ I → I'.IsFinite → Nonempty (I'.Hom J) :=
  Iff.rfl

/-- Every universal model set is a finitely universal model set. -/
theorem IsUniversalModelSet.isFinitelyUniversalModelSet
    {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    {Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop}
    {Φ : F} {N₀ : Type w} {U : Set (RelInstance sig C N₀)}
    (hU : IsUniversalModelSet Models Φ U) :
    IsFinitelyUniversalModelSet Models Φ U := by
  refine ⟨hU.1, fun J hJ ↦ ?_⟩
  obtain ⟨I, hIU, ⟨h⟩⟩ := hU.2 J hJ
  exact ⟨I, hIU, fun I' hsub _ ↦ ⟨h.comp (RelInstance.Hom.ofSubset hsub)⟩⟩

/-- Every universal model is a finitely universal model. -/
theorem IsUniversalModel.isFinitelyUniversalModel
    {sig : RelSignature.{u}} {C : Type v} {F : Type*}
    {Models : ∀ {N : Type w}, RelInstance sig C N → F → Prop}
    {Φ : F} {N₀ : Type w} {I : RelInstance sig C N₀}
    (hI : IsUniversalModel Models Φ I) :
    IsFinitelyUniversalModel Models Φ I := by
  refine ⟨hI.1, fun J hJ I' hsub _ ↦ ?_⟩
  obtain ⟨h⟩ := hI.2 J hJ
  exact ⟨h.comp (RelInstance.Hom.ofSubset hsub)⟩

/-- For a homomorphism-closed query `q`, entailment from `Φ` across all models reduces to
satisfaction on a universal model set `U` for `Φ`. -/
theorem IsUniversalModelSet.models_iff_forall
    {sig : RelSignature.{u}} {C : Type v} {F Q : Type*}
    {ModelsF : ∀ {N : Type w}, RelInstance sig C N → F → Prop}
    {ModelsQ : ∀ {N : Type w}, RelInstance sig C N → Q → Prop}
    {Φ : F} {N₀ : Type w} {U : Set (RelInstance sig C N₀)}
    (hU : IsUniversalModelSet ModelsF Φ U) {q : Q} (hq : IsHomClosed ModelsQ q) :
    (∀ {N : Type w} (J : RelInstance sig C N), ModelsF J Φ → ModelsQ J q) ↔
      (∀ I ∈ U, ModelsQ I q) := by
  constructor
  · intro hall I hI
    exact hall I (hU.1 I hI)
  · intro hall N J hJ
    obtain ⟨I, hIU, hhom⟩ := hU.2 J hJ
    exact hq (hall I hIU) hhom

/-- If every `Φ ∈ F` admits a universal model set of countable finite-`w`-width instances and
every query `q ∈ Q` is homomorphism-closed, then `(F, Q)` is `w`-width-controllable. -/
theorem IsWidthControllable.of_universalModelSet
    {sig : RelSignature.{u}} {C : Type v} {LangF LangQ : Type*}
    {ModelsF : ∀ {N : Type w}, RelInstance sig C N → LangF → Prop}
    {ModelsQ : ∀ {N : Type w}, RelInstance sig C N → LangQ → Prop}
    {w : WidthMeasure.{u, v, w} sig C} {F : Set LangF} {Q : Set LangQ}
    (hU : ∀ Φ ∈ F, ∃ (N₀ : Type w) (U : Set (RelInstance sig C N₀)),
      IsUniversalModelSet ModelsF Φ U ∧ ∀ I ∈ U, I.IsCountable ∧ w I < ⊤)
    (hQ : ∀ q ∈ Q, IsHomClosed ModelsQ q) :
    IsWidthControllable ModelsF ModelsQ w F Q := by
  intro Φ hΦ q hq ⟨N, J, _, hJF, hnJQ⟩
  obtain ⟨N₀, U, hUM, hfin⟩ := hU Φ hΦ
  obtain ⟨I, hIU, hhom⟩ := hUM.2 J hJF
  obtain ⟨hIc, hwI⟩ := hfin I hIU
  refine ⟨N₀, I, hIc, hwI, hUM.1 I hIU, fun hIQ ↦ hnJQ (hQ q hq hIQ hhom)⟩

/-- Non-vacuity witnesses for `IsHomClosed` and `IsUniversalModel`: ground-atom existence is
homomorphism-closed, its negation is not, and `∅` is a universal model for the trivial
predicate. -/
theorem exists_isHomClosed_and_not :
    IsHomClosed.{0, 0, 0, 0}
        (fun (I : RelInstance chainSig Empty _) (_ : Unit) ↦
          ∃ a ∈ I.facts, a.pred = ()) () ∧
      ¬ IsHomClosed.{0, 0, 0, 0}
        (fun (I : RelInstance chainSig Empty _) (_ : Unit) ↦
          ¬ ∃ a ∈ I.facts, a.pred = ()) () ∧
      IsUniversalModel.{0, 0, 0}
        (fun (_ : RelInstance chainSig Empty _) (_ : Unit) ↦ True) ()
        (∅ : RelInstance chainSig Empty Empty) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro N₁ N₂ I J ⟨a, ha, _⟩ ⟨h⟩
    exact ⟨h.mapAtom a ha, h.mapAtom_mem ha, rfl⟩
  · intro hc
    have hbot : ¬ ∃ a ∈ (∅ : RelInstance chainSig Empty Empty).facts, a.pred = () := by simp
    have hhom : Nonempty ((∅ : RelInstance chainSig Empty Empty).Hom chainInstance) :=
      ⟨RelInstance.Hom.ofTotal (fun t ↦ Sum.elim Empty.elim Empty.elim t)
        (fun h ↦ h.elim) (fun c _ ↦ c.elim) (fun h ↦ h.elim)⟩
    have hch := hc hbot hhom
    exact hch ⟨⟨(), ![Sum.inr 0, Sum.inr 1]⟩, ⟨0, rfl⟩, rfl⟩
  · refine ⟨trivial, fun J _ ↦ ⟨RelInstance.Hom.ofTotal (fun t ↦ Sum.elim Empty.elim Empty.elim t)
        (fun h ↦ h.elim) (fun c _ ↦ c.elim) (fun h ↦ h.elim)⟩⟩

end UniversalModels

end RelModelTheory
