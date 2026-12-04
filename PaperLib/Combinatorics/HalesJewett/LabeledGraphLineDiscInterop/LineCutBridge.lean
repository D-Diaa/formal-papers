/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Discrepancy.ColoringDiscrepancy
public import PaperLib.Combinatorics.HalesJewett.CombinatorialLines.GallaiWitt
public import TauCeti.Combinatorics.DenseGraphLimits.Representability.LabeledGraph
public import TauCeti.Combinatorics.Hypergraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Density

import PaperLib.Combinatorics.Ramsey.CombinatorialSubspace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Labeled Graph Vertex-Splitting, Combinatorial Line Hypergraphs, and Coloring Discrepancy

This module establishes an interoperability bridge connecting `k`-labeled graphs
(`TauCeti.DenseGraphLimits.LabeledGraph`), finite uniform hypergraphs
(`TauCeti.UniformHypergraph`), Shelah's quantitative Hales–Jewett theorem
(`PaperLib.DiscreteGeometry.PackingHalesJewett.halesJewett_shelah_bound`), and multi-color
discrepancy (`Discrepancy.colorDiscrepancy`, `Discrepancy.relColorDiscrepancy`) under standard
Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.HalesJewett.LabeledGraphLineDiscInterop.labeledVertexFinset`,
  `PaperLib.Combinatorics.HalesJewett.LabeledGraphLineDiscInterop.unlabeledVertexFinset`,
  `PaperLib.Combinatorics.HalesJewett.LabeledGraphLineDiscInterop.sumEquivImage`: vertex splitting
  and split-coordinate transport on `k`-labeled graphs.
- `PaperLib.Combinatorics.HalesJewett.LabeledGraphLineDiscInterop.lineFinset`,
  `combinatorialLineUniformHypergraph`, `activeLineUniformHypergraph`,
  `unlabeledActiveLineHypergraph`, `partitionedLineHypergraph`: finite uniform hypergraphs of
  combinatorial lines and their active-coordinate, unlabeled-active, and partition-localized
  subhypergraphs.

## Main results

- `labeledGraph_sumEquiv_inducedCut_simp`, `labeledGraph_interedges_disjSum_eq`,
  `labeledGraph_glue_interedges_unlabeled_eq_zero`: induced cut transport, four-block
  decompositions, and gluing cross-cut vanishing for labeled graphs.
- `colorDiscrepancy_lineFinset_of_isMono`, `combinatorialCube_colorDiscrepancy_lower`,
  `activeCube_colorDiscrepancy_lower`, `unlabeledCube_colorDiscrepancy_lower`,
  `odd_alphabet_line_colorDiscrepancy_ge_half`: quantitative Hales–Jewett coloring-discrepancy
  lower bounds and odd-alphabet parity barriers on combinatorial line hypergraphs.

## References

- A. W. Hales and R. I. Jewett, *Regularity and positional games*, Trans. Amer. Math. Soc.
  **106** (1963), 222–229, DOI `10.1090/S0002-9947-1963-0143712-1`.
- S. Shelah, *Primitive recursive bounds for van der Waerden numbers*, J. Amer. Math. Soc.
  **1** (1988), no. 3, 683–697, DOI `10.1090/S0894-0347-1988-0929498-X`.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, 2nd ed., Wiley, 2000,
  DOI `10.1002/0471722154`.
- L. Lovász, *Large Networks and Graph Limits*, Amer. Math. Soc. Colloq. Publ., vol. 60,
  AMS, 2012, DOI `10.1090/coll/060`.
-/

namespace PaperLib.Combinatorics.HalesJewett.LabeledGraphLineDiscInterop

open Finset
open TauCeti.DenseGraphLimits

/-! ### Section 1: `LabeledGraph` Vertex Splitting and Induced Cut Transport -/

section LabeledGraphCutTransport

/-- The finset of labeled vertices of a `k`-labeled graph `G`. -/
public def labeledVertexFinset {k : ℕ} (G : LabeledGraph k) : Finset (Fin G.n) :=
  Finset.univ.map ⟨G.label, G.label_injective⟩

/-- Membership characterization for `labeledVertexFinset`. -/
@[grind =]
public theorem mem_labeledVertexFinset_iff {k : ℕ} (G : LabeledGraph k) (v : Fin G.n) :
    v ∈ labeledVertexFinset G ↔ ∃ i : Fin k, G.label i = v := by
  simp [labeledVertexFinset]

/-- The labeled vertex set of a `k`-labeled graph has cardinality `k`. -/
@[simp]
public theorem card_labeledVertexFinset {k : ℕ} (G : LabeledGraph k) :
    #(labeledVertexFinset G) = k := by
  simp [labeledVertexFinset]

/-- Every label vertex belongs to `labeledVertexFinset G`. -/
public theorem label_mem_labeledVertexFinset {k : ℕ} (G : LabeledGraph k) (i : Fin k) :
    G.label i ∈ labeledVertexFinset G :=
  (mem_labeledVertexFinset_iff G (G.label i)).2 ⟨i, rfl⟩

/-- The finset of unlabeled vertices of a `k`-labeled graph `G`. -/
public def unlabeledVertexFinset {k : ℕ} (G : LabeledGraph k) : Finset (Fin G.n) :=
  (Finset.univ : Finset G.Unlabeled).map ⟨Subtype.val, Subtype.coe_injective⟩

/-- Membership characterization for `unlabeledVertexFinset`. -/
@[grind =]
public theorem mem_unlabeledVertexFinset_iff {k : ℕ} (G : LabeledGraph k) (v : Fin G.n) :
    v ∈ unlabeledVertexFinset G ↔ ∀ i : Fin k, G.label i ≠ v := by
  simp [unlabeledVertexFinset]

/-- The unlabeled vertex set of a `k`-labeled graph has cardinality `G.n - k`. -/
@[simp]
public theorem card_unlabeledVertexFinset {k : ℕ} (G : LabeledGraph k) :
    #(unlabeledVertexFinset G) = G.n - k := by
  simp [unlabeledVertexFinset, G.card_unlabeled]

/-- The labeled and unlabeled vertex sets of a `k`-labeled graph are disjoint. -/
public theorem disjoint_labeledVertexFinset_unlabeledVertexFinset {k : ℕ} (G : LabeledGraph k) :
    Disjoint (labeledVertexFinset G) (unlabeledVertexFinset G) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨i, rfl⟩ := (mem_labeledVertexFinset_iff G v).1 hv₁
  exact (mem_unlabeledVertexFinset_iff G (G.label i)).1 hv₂ i rfl

/-- The labeled and unlabeled vertex sets cover all vertices of `G`. -/
public theorem union_labeledVertexFinset_unlabeledVertexFinset {k : ℕ} (G : LabeledGraph k) :
    labeledVertexFinset G ∪ unlabeledVertexFinset G = Finset.univ := by
  ext v
  simp only [mem_union, mem_labeledVertexFinset_iff, mem_unlabeledVertexFinset_iff, mem_univ,
    iff_true]
  by_cases h : ∃ i : Fin k, G.label i = v
  · exact Or.inl h
  · exact Or.inr fun i hi ↦ h ⟨i, hi⟩

/-- Transport a finset in split coordinates `Fin k ⊕ G.Unlabeled` to `Fin G.n` along
`G.labelSumUnlabeledEquiv`. -/
public noncomputable def sumEquivImage {k : ℕ} (G : LabeledGraph k)
    (A : Finset (Fin k ⊕ G.Unlabeled)) : Finset (Fin G.n) :=
  A.map G.labelSumUnlabeledEquiv.toEmbedding

/-- Membership characterization for `sumEquivImage`. -/
@[simp, grind =]
public theorem mem_sumEquivImage_iff {k : ℕ} (G : LabeledGraph k)
    (A : Finset (Fin k ⊕ G.Unlabeled)) (v : Fin G.n) :
    v ∈ sumEquivImage G A ↔ G.labelSumUnlabeledEquiv.symm v ∈ A := by
  simp only [sumEquivImage, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa using hs
  · intro hs
    exact ⟨G.labelSumUnlabeledEquiv.symm v, hs, by simp⟩

/-- `sumEquivImage` preserves cardinality. -/
@[simp]
public theorem card_sumEquivImage {k : ℕ} (G : LabeledGraph k)
    (A : Finset (Fin k ⊕ G.Unlabeled)) :
    #(sumEquivImage G A) = #A := by
  simp [sumEquivImage]

/-- `sumEquivImage` maps the empty finset to the empty finset. -/
@[simp]
public theorem sumEquivImage_empty {k : ℕ} (G : LabeledGraph k) :
    sumEquivImage G ∅ = ∅ := by
  simp [sumEquivImage]

/-- `sumEquivImage` maps the full split coordinate space onto all vertices of `G`. -/
@[simp]
public theorem sumEquivImage_univ {k : ℕ} (G : LabeledGraph k) :
    sumEquivImage G Finset.univ = Finset.univ := by
  ext v
  simp

/-- `sumEquivImage` splits a `Finset.disjSum` into the union of labeled and unlabeled images. -/
@[simp]
public theorem sumEquivImage_disjSum {k : ℕ} (G : LabeledGraph k)
    (S : Finset (Fin k)) (T : Finset G.Unlabeled) :
    sumEquivImage G (S.disjSum T) =
      S.map ⟨G.label, G.label_injective⟩ ∪ T.map ⟨Subtype.val, Subtype.coe_injective⟩ := by
  ext v
  simp only [mem_sumEquivImage_iff, Finset.mem_union, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  cases h : G.labelSumUnlabeledEquiv.symm v with
  | inl i =>
    have hv : v = G.label i := by
      have := congrArg G.labelSumUnlabeledEquiv h
      simpa using this
    subst hv
    simp only [Finset.inl_mem_disjSum, G.label_injective.eq_iff, exists_eq_right]
    constructor
    · exact Or.inl
    · rintro (hi | ⟨u, _, hu⟩)
      · exact hi
      · exact False.elim (u.2 i hu.symm)
  | inr u =>
    have hv : v = u.1 := by
      have := congrArg G.labelSumUnlabeledEquiv h
      simpa using this
    subst hv
    simp only [Finset.inr_mem_disjSum, Subtype.coe_inj, exists_eq_right]
    constructor
    · exact Or.inr
    · rintro (⟨i, _, hi⟩ | hu)
      · exact False.elim (u.2 i hi)
      · exact hu

/-- Any finset of labeled vertices is disjoint from any finset of unlabeled vertices. -/
public theorem disjoint_labelMap_unlabeledMap {k : ℕ} (G : LabeledGraph k)
    (S : Finset (Fin k)) (T : Finset G.Unlabeled) :
    Disjoint (S.map ⟨G.label, G.label_injective⟩)
      (T.map ⟨Subtype.val, Subtype.coe_injective⟩) := by
  refine (disjoint_labeledVertexFinset_unlabeledVertexFinset G).mono ?_ ?_
  · intro v hv
    rw [Finset.mem_map] at hv
    obtain ⟨i, _, rfl⟩ := hv
    exact label_mem_labeledVertexFinset G i
  · intro v hv
    rw [Finset.mem_map] at hv
    obtain ⟨u, _, rfl⟩ := hv
    exact (mem_unlabeledVertexFinset_iff G u.1).2 u.2

private theorem card_interedges_map_equiv {V W : Type*}
    (H : SimpleGraph V) [DecidableRel H.Adj] (e : W ≃ V)
    [DecidableRel (H.comap e).Adj] (A B : Finset W) :
    #(H.interedges (A.map e.toEmbedding) (B.map e.toEmbedding)) =
      #((H.comap e).interedges A B) := by
  have hEq :
      H.interedges (A.map e.toEmbedding) (B.map e.toEmbedding) =
        ((H.comap e).interedges A B).map (e.prodCongr e).toEmbedding := by
    ext ⟨u, v⟩
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_map, Equiv.toEmbedding_apply,
      Equiv.prodCongr_apply, SimpleGraph.comap_adj]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hadj⟩
      exact ⟨(a, b), ⟨ha, hb, hadj⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hadj⟩, hpair⟩
      have hpair' : e a = u ∧ e b = v := Prod.mk.inj hpair
      rcases hpair' with ⟨rfl, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hadj⟩
  rw [hEq, Finset.card_map]

/-- Transporting two vertex sets of a `k`-labeled graph along `G.labelSumUnlabeledEquiv`
preserves the induced inter-edge cut count against the pulled-back graph. -/
public theorem labeledGraph_sumEquiv_inducedCut_simp {k : ℕ}
    (G : LabeledGraph k) [DecidableRel G.graph.Adj]
    (A B : Finset (Fin k ⊕ G.Unlabeled)) :
    #(G.graph.interedges (A.map G.labelSumUnlabeledEquiv.toEmbedding)
        (B.map G.labelSumUnlabeledEquiv.toEmbedding)) =
      #((G.graph.comap G.labelSumUnlabeledEquiv).interedges A B) :=
  card_interedges_map_equiv G.graph G.labelSumUnlabeledEquiv A B

/-- Induced cut transport phrased via `sumEquivImage`. -/
public theorem labeledGraph_sumEquivImage_interedges {k : ℕ}
    (G : LabeledGraph k) [DecidableRel G.graph.Adj]
    (A B : Finset (Fin k ⊕ G.Unlabeled)) :
    #(G.graph.interedges (sumEquivImage G A) (sumEquivImage G B)) =
      #((G.graph.comap G.labelSumUnlabeledEquiv).interedges A B) :=
  labeledGraph_sumEquiv_inducedCut_simp G A B

private theorem card_interedges_union_left {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {A₁ A₂ B : Finset V} (h : Disjoint A₁ A₂) :
    #(H.interedges (A₁ ∪ A₂) B) = #(H.interedges A₁ B) + #(H.interedges A₂ B) := by
  have hEq : H.interedges (A₁ ∪ A₂) B = H.interedges A₁ B ∪ H.interedges A₂ B := by
    ext ⟨u, v⟩
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_union]
    tauto
  have hDisj : Disjoint (H.interedges A₁ B) (H.interedges A₂ B) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h₁ h₂
    exact Finset.disjoint_left.1 h
      ((H.mem_interedges_iff).1 h₁).1 ((H.mem_interedges_iff).1 h₂).1
  rw [hEq, Finset.card_union_of_disjoint hDisj]

private theorem card_interedges_union_right {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {A B₁ B₂ : Finset V} (h : Disjoint B₁ B₂) :
    #(H.interedges A (B₁ ∪ B₂)) = #(H.interedges A B₁) + #(H.interedges A B₂) := by
  have hEq : H.interedges A (B₁ ∪ B₂) = H.interedges A B₁ ∪ H.interedges A B₂ := by
    ext ⟨u, v⟩
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_union]
    tauto
  have hDisj : Disjoint (H.interedges A B₁) (H.interedges A B₂) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h₁ h₂
    exact Finset.disjoint_left.1 h
      ((H.mem_interedges_iff).1 h₁).2.1 ((H.mem_interedges_iff).1 h₂).2.1
  rw [hEq, Finset.card_union_of_disjoint hDisj]

/-- Four-block decomposition of the induced cut between two `disjSum`-split vertex sets
into label–label, label–unlabeled, unlabeled–label, and unlabeled–unlabeled cuts. -/
public theorem labeledGraph_interedges_disjSum_eq {k : ℕ}
    (G : LabeledGraph k) [DecidableRel G.graph.Adj]
    (S₁ S₂ : Finset (Fin k)) (T₁ T₂ : Finset G.Unlabeled) :
    #(G.graph.interedges (sumEquivImage G (S₁.disjSum T₁))
        (sumEquivImage G (S₂.disjSum T₂))) =
      #(G.graph.interedges (S₁.map ⟨G.label, G.label_injective⟩)
          (S₂.map ⟨G.label, G.label_injective⟩)) +
        #(G.graph.interedges (S₁.map ⟨G.label, G.label_injective⟩)
            (T₂.map ⟨Subtype.val, Subtype.coe_injective⟩)) +
        #(G.graph.interedges (T₁.map ⟨Subtype.val, Subtype.coe_injective⟩)
            (S₂.map ⟨G.label, G.label_injective⟩)) +
        #(G.graph.interedges (T₁.map ⟨Subtype.val, Subtype.coe_injective⟩)
            (T₂.map ⟨Subtype.val, Subtype.coe_injective⟩)) := by
  rw [sumEquivImage_disjSum, sumEquivImage_disjSum,
    card_interedges_union_left G.graph (disjoint_labelMap_unlabeledMap G S₁ T₁),
    card_interedges_union_right G.graph (disjoint_labelMap_unlabeledMap G S₂ T₂),
    card_interedges_union_right G.graph (disjoint_labelMap_unlabeledMap G S₂ T₂)]
  ring

/-- In the gluing `G₁.glue G₂`, there are no edges between any subset of unlabeled vertices of `G₁`
and any subset of unlabeled vertices of `G₂`. -/
public theorem labeledGraph_glue_interedges_unlabeled_eq_zero {k : ℕ}
    (G₁ G₂ : LabeledGraph k) [DecidableRel (G₁.glue G₂).graph.Adj]
    (T₁ : Finset G₁.Unlabeled) (T₂ : Finset G₂.Unlabeled) :
    #((G₁.glue G₂).graph.interedges
        ((T₁.map ⟨Subtype.val, Subtype.coe_injective⟩).map (G₁.glueInl G₂))
        ((T₂.map ⟨Subtype.val, Subtype.coe_injective⟩).map (G₁.glueInr G₂))) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨u, v⟩ huv
  rw [SimpleGraph.mem_interedges_iff] at huv
  rcases huv with ⟨hu, hv, hadj⟩
  rw [Finset.mem_map] at hu hv
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  rw [Finset.mem_map] at ha hb
  obtain ⟨a', _, rfl⟩ := ha
  obtain ⟨b', _, rfl⟩ := hb
  exact G₁.not_glue_adj_of_unlabeled G₂ a'.2 b'.2 hadj

/-- Full-set specialization of `labeledGraph_glue_interedges_unlabeled_eq_zero`. -/
public theorem labeledGraph_glue_interedges_unlabeledVertexFinset_eq_zero {k : ℕ}
    (G₁ G₂ : LabeledGraph k) [DecidableRel (G₁.glue G₂).graph.Adj] :
    #((G₁.glue G₂).graph.interedges
        ((unlabeledVertexFinset G₁).map (G₁.glueInl G₂))
        ((unlabeledVertexFinset G₂).map (G₁.glueInr G₂))) = 0 := by
  simpa [unlabeledVertexFinset] using
    labeledGraph_glue_interedges_unlabeled_eq_zero G₁ G₂ Finset.univ Finset.univ

end LabeledGraphCutTransport

/-! ### Section 2: Combinatorial Lines, Uniform Hypergraphs, and Restricted Line Hypergraphs -/

section CombinatorialLineHypergraphs

/-- Every combinatorial line is injective as a map `α → (ι → α)` by evaluating at an active
coordinate. -/
public theorem line_injective {α ι : Type*} (l : Combinatorics.Line α ι) :
    Function.Injective l := by
  intro a b hab
  obtain ⟨i, hi⟩ := l.proper
  have h := congrFun hab i
  rwa [l.apply_none a i hi, l.apply_none b i hi] at h

/-- The finset of points in `ι → α` traced by a combinatorial line `l`. -/
public def lineFinset {α ι : Type*} [Fintype α] [DecidableEq (ι → α)]
    (l : Combinatorics.Line α ι) : Finset (ι → α) :=
  Finset.univ.image l

/-- Membership characterization for `lineFinset`. -/
@[grind =]
public theorem mem_lineFinset_iff {α ι : Type*} [Fintype α] [DecidableEq (ι → α)]
    (l : Combinatorics.Line α ι) (x : ι → α) :
    x ∈ lineFinset l ↔ ∃ a : α, l a = x := by
  simp [lineFinset]

/-- Every combinatorial line over a finite alphabet `α` has cardinality `Fintype.card α`. -/
@[simp]
public theorem card_lineFinset {α ι : Type*} [Fintype α] [DecidableEq (ι → α)]
    (l : Combinatorics.Line α ι) :
    #(lineFinset l) = Fintype.card α := by
  rw [lineFinset, Finset.card_image_of_injective _ (line_injective l), Finset.card_univ]

/-- Over a nonempty finite alphabet, every combinatorial line finset is nonempty. -/
public theorem lineFinset_nonempty {α ι : Type*}
    [Fintype α] [DecidableEq (ι → α)] [Nonempty α]
    (l : Combinatorics.Line α ι) :
    (lineFinset l).Nonempty := by
  rw [lineFinset]
  exact Finset.univ_nonempty.image l

/-- Coercing `lineFinset l` to a set yields `Set.range l`. -/
public theorem coe_lineFinset {α ι : Type*} [Fintype α] [DecidableEq (ι → α)]
    (l : Combinatorics.Line α ι) :
    (lineFinset l : Set (ι → α)) = Set.range l := by
  ext x
  simp [mem_lineFinset_iff]

/-- The underlying set of `lineFinset l` satisfies `Combinatorics.IsCombinatorialLine`. -/
public theorem isCombinatorialLine_coe_lineFinset {α ι : Type*}
    [Fintype α] [DecidableEq (ι → α)]
    (l : Combinatorics.Line α ι) :
    Combinatorics.IsCombinatorialLine (lineFinset l : Set (ι → α)) := by
  rw [coe_lineFinset]
  exact Combinatorics.isCombinatorialLine_iff_exists_range_line.2 ⟨l, rfl⟩

/-- Reindexing a combinatorial line transforms `lineFinset` by coordinate and alphabet transport. -/
public theorem lineFinset_reindex {α α' ι ι' : Type*}
    [Fintype α] [Fintype α'] [DecidableEq (ι → α)] [DecidableEq (ι' → α')]
    (l : Combinatorics.Line α ι) (eα : α ≃ α') (eι : ι ≃ ι') :
    lineFinset (PaperLib.DiscreteGeometry.PackingHalesJewett.CombinatorialLine.reindex l eα eι) =
      (lineFinset l).image (fun x ↦ eα ∘ x ∘ eι.symm) := by
  ext y
  simp only [mem_lineFinset_iff, Finset.mem_image]
  constructor
  · rintro ⟨a', rfl⟩
    refine ⟨l (eα.symm a'), ⟨eα.symm a', rfl⟩, ?_⟩
    ext i'
    exact (PaperLib.DiscreteGeometry.PackingHalesJewett.CombinatorialLine.reindex_apply
      l eα eι a' i').symm
  · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
    refine ⟨eα a, ?_⟩
    ext i'
    have h := PaperLib.DiscreteGeometry.PackingHalesJewett.CombinatorialLine.reindex_apply
      l eα eι (eα a) i'
    simpa using h

private theorem evalIdxFun_eq_line {α ι : Type*} (l : Combinatorics.Line α ι) (a : α) :
    (fun i ↦ (l.idxFun i).getD a) = l a := by
  ext i
  cases h : l.idxFun i with
  | none => simp [h]
  | some b => simp [h]

private theorem lineFinset_eq_image_getD {α ι : Type*}
    [Fintype α] [DecidableEq (ι → α)] (l : Combinatorics.Line α ι) :
    lineFinset l = Finset.univ.image (fun a i ↦ (l.idxFun i).getD a) := by
  ext x
  simp only [mem_lineFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr fun a ↦ by rw [evalIdxFun_eq_line l a]

private theorem card_image_getD {α ι : Type*}
    [Fintype α] [DecidableEq (ι → α)] {f : ι → Option α} (hf : ∃ i, f i = none) :
    #(Finset.univ.image (fun a i ↦ (f i).getD a)) = Fintype.card α := by
  let l : Combinatorics.Line α ι := ⟨f, hf⟩
  have h := card_lineFinset l
  rwa [lineFinset_eq_image_getD l] at h

/-- The `Fintype.card α`-uniform hypergraph on `ι → α` whose edges are all combinatorial
lines over alphabet `α` in coordinate space `ι`. -/
public def combinatorialLineUniformHypergraph (α ι : Type*)
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] :
    TauCeti.UniformHypergraph (Fintype.card α) (ι → α) where
  edges :=
    ((Finset.univ : Finset (ι → Option α)).filter (fun f ↦ ∃ i, f i = none)).image
      (fun f ↦ Finset.univ.image (fun a i ↦ (f i).getD a))
  edge_card e he := by
    rw [Finset.mem_image] at he
    obtain ⟨f, hf, rfl⟩ := he
    rw [Finset.mem_filter] at hf
    exact card_image_getD hf.2

/-- Membership characterization for edges of `combinatorialLineUniformHypergraph`. -/
@[grind =]
public theorem mem_combinatorialLineUniformHypergraph_edges_iff {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] (e : Finset (ι → α)) :
    e ∈ (combinatorialLineUniformHypergraph α ι).edges ↔
      ∃ l : Combinatorics.Line α ι, lineFinset l = e := by
  simp only [combinatorialLineUniformHypergraph, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, lineFinset_eq_image_getD ⟨f, hf⟩⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l.idxFun, l.proper, (lineFinset_eq_image_getD l).symm⟩

/-- Every combinatorial line finset is an edge of `combinatorialLineUniformHypergraph`. -/
public theorem lineFinset_mem_combinatorialLineUniformHypergraph_edges {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] (l : Combinatorics.Line α ι) :
    lineFinset l ∈ (combinatorialLineUniformHypergraph α ι).edges :=
  (mem_combinatorialLineUniformHypergraph_edges_iff (lineFinset l)).2 ⟨l, rfl⟩

/-- The underlying `Hypergraph` edge set of `combinatorialLineUniformHypergraph` consists
precisely of the combinatorial lines in `ι → α`. -/
public theorem toHypergraph_combinatorialLineUniformHypergraph_edges (α ι : Type*)
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] :
    (combinatorialLineUniformHypergraph α ι).toHypergraph.edgeSet =
      {E : Set (ι → α) | Combinatorics.IsCombinatorialLine E} := by
  ext E
  rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet]
  simp only [Set.mem_ofPred_eq, mem_combinatorialLineUniformHypergraph_edges_iff]
  constructor
  · rintro ⟨e, ⟨l, rfl⟩, rfl⟩
    exact isCombinatorialLine_coe_lineFinset l
  · intro hE
    obtain ⟨l, rfl⟩ := Combinatorics.isCombinatorialLine_iff_exists_range_line.1 hE
    exact ⟨lineFinset l, ⟨l, rfl⟩, coe_lineFinset l⟩

/-- Over a nonempty coordinate index type, `combinatorialLineUniformHypergraph` has at least
one edge. -/
public theorem combinatorialLineUniformHypergraph_nonempty (α ι : Type*)
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (combinatorialLineUniformHypergraph α ι).edges.Nonempty := by
  let l : Combinatorics.Line α ι :=
    ⟨fun _ ↦ none, ⟨Classical.arbitrary ι, rfl⟩⟩
  exact ⟨lineFinset l, lineFinset_mem_combinatorialLineUniformHypergraph_edges l⟩

/-- The `Fintype.card α`-uniform hypergraph of combinatorial lines in `ι → α` whose active
coordinates all lie in a subset `S : Finset ι`. -/
public def activeLineUniformHypergraph (α : Type*) {ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    TauCeti.UniformHypergraph (Fintype.card α) (ι → α) where
  edges :=
    ((Finset.univ : Finset (ι → Option α)).filter
      (fun f ↦ (∃ i, f i = none) ∧ ∀ i, f i = none → i ∈ S)).image
      (fun f ↦ Finset.univ.image (fun a i ↦ (f i).getD a))
  edge_card e he := by
    rw [Finset.mem_image] at he
    obtain ⟨f, hf, rfl⟩ := he
    rw [Finset.mem_filter] at hf
    exact card_image_getD hf.2.1

/-- Membership characterization for edges of `activeLineUniformHypergraph`. -/
@[grind =]
public theorem mem_activeLineUniformHypergraph_edges_iff (α : Type*) {ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (e : Finset (ι → α)) :
    e ∈ (activeLineUniformHypergraph α S).edges ↔
      ∃ l : Combinatorics.Line α ι,
        (∀ i, l.idxFun i = none → i ∈ S) ∧ lineFinset l = e := by
  simp only [activeLineUniformHypergraph, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, ⟨hf, hS⟩, rfl⟩
    exact ⟨⟨f, hf⟩, hS, lineFinset_eq_image_getD ⟨f, hf⟩⟩
  · rintro ⟨l, hS, rfl⟩
    exact ⟨l.idxFun, ⟨l.proper, hS⟩, (lineFinset_eq_image_getD l).symm⟩

/-- Every edge of `activeLineUniformHypergraph α S` is an edge of
`combinatorialLineUniformHypergraph α ι`. -/
public theorem activeLineUniformHypergraph_edges_subset (α : Type*) {ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    (activeLineUniformHypergraph α S).edges ⊆
      (combinatorialLineUniformHypergraph α ι).edges := by
  intro e he
  obtain ⟨l, _, rfl⟩ := (mem_activeLineUniformHypergraph_edges_iff α S e).1 he
  exact lineFinset_mem_combinatorialLineUniformHypergraph_edges l

/-- Monotonicity of `activeLineUniformHypergraph` in the allowed active-coordinate finset. -/
public theorem activeLineUniformHypergraph_mono (α : Type*) {ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} (hST : S ⊆ T) :
    (activeLineUniformHypergraph α S).edges ⊆ (activeLineUniformHypergraph α T).edges := by
  intro e he
  obtain ⟨l, hS, rfl⟩ := (mem_activeLineUniformHypergraph_edges_iff α S e).1 he
  exact (mem_activeLineUniformHypergraph_edges_iff α T (lineFinset l)).2
    ⟨l, fun i hi ↦ hST (hS i hi), rfl⟩

/-- Whenever `S` and `α` are nonempty, `activeLineUniformHypergraph α S` has at least one edge. -/
public theorem activeLineUniformHypergraph_nonempty (α : Type*) {ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Nonempty α]
    {S : Finset ι} (hS : S.Nonempty) :
    (activeLineUniformHypergraph α S).edges.Nonempty := by
  obtain ⟨i₀, hi₀⟩ := hS
  let a₀ : α := Classical.arbitrary α
  let l : Combinatorics.Line α ι :=
    { idxFun := fun i ↦ if i = i₀ then none else some a₀
      proper := ⟨i₀, by simp⟩ }
  refine ⟨lineFinset l,
    (mem_activeLineUniformHypergraph_edges_iff α S (lineFinset l)).2 ⟨l, ?_, rfl⟩⟩
  intro i hi
  have hiEq : i = i₀ := by
    by_contra hne
    simp [l, hne] at hi
  subst hiEq
  exact hi₀

/-- Restricting active coordinates to `Finset.univ` recovers
`combinatorialLineUniformHypergraph`. -/
@[simp]
public theorem activeLineUniformHypergraph_univ_edges (α ι : Type*)
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] :
    (activeLineUniformHypergraph α (Finset.univ : Finset ι)).edges =
      (combinatorialLineUniformHypergraph α ι).edges := by
  refine Finset.Subset.antisymm (activeLineUniformHypergraph_edges_subset α Finset.univ) ?_
  intro e he
  obtain ⟨l, rfl⟩ := (mem_combinatorialLineUniformHypergraph_edges_iff e).1 he
  exact (mem_activeLineUniformHypergraph_edges_iff α Finset.univ (lineFinset l)).2
    ⟨l, fun i _ ↦ Finset.mem_univ i, rfl⟩

/-- Restricting active coordinates to `∅` produces an empty hypergraph. -/
@[simp]
public theorem activeLineUniformHypergraph_empty_edges (α ι : Type*)
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] :
    (activeLineUniformHypergraph α (∅ : Finset ι)).edges = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨l, h0, _⟩ := (mem_activeLineUniformHypergraph_edges_iff α ∅ e).1 he
  obtain ⟨i, hi⟩ := l.proper
  exact Finset.notMem_empty i (h0 i hi)

/-- The uniform hypergraph of combinatorial lines in `Fin G.n → α` whose active coordinates
all lie in the unlabeled vertices of a `k`-labeled graph `G`. -/
public abbrev unlabeledActiveLineHypergraph {k : ℕ} (G : LabeledGraph k) (α : Type*)
    [Fintype α] [DecidableEq α] :
    TauCeti.UniformHypergraph (Fintype.card α) (Fin G.n → α) :=
  activeLineUniformHypergraph α (unlabeledVertexFinset G)

/-- Membership characterization for edges of `unlabeledActiveLineHypergraph`. -/
@[grind =]
public theorem mem_unlabeledActiveLineHypergraph_edges_iff {k : ℕ} (G : LabeledGraph k)
    {α : Type*} [Fintype α] [DecidableEq α] (e : Finset (Fin G.n → α)) :
    e ∈ (unlabeledActiveLineHypergraph G α).edges ↔
      ∃ l : Combinatorics.Line α (Fin G.n),
        (∀ j : Fin k, l.idxFun (G.label j) ≠ none) ∧ lineFinset l = e := by
  rw [unlabeledActiveLineHypergraph, mem_activeLineUniformHypergraph_edges_iff]
  constructor
  · rintro ⟨l, hU, rfl⟩
    refine ⟨l, fun j hj ↦ ?_, rfl⟩
    exact (mem_unlabeledVertexFinset_iff G (G.label j)).1 (hU (G.label j) hj) j rfl
  · rintro ⟨l, hlab, rfl⟩
    refine ⟨l, fun v hv ↦ (mem_unlabeledVertexFinset_iff G v).2 fun j hjeq ↦ ?_, rfl⟩
    subst hjeq
    exact hlab j hv

/-- Whenever `G` has at least one unlabeled vertex and `α` is nonempty,
`unlabeledActiveLineHypergraph G α` has at least one edge. -/
public theorem unlabeledActiveLineHypergraph_nonempty {k : ℕ} (G : LabeledGraph k) (α : Type*)
    [Fintype α] [DecidableEq α] [Nonempty α] (hk : k < G.n) :
    (unlabeledActiveLineHypergraph G α).edges.Nonempty := by
  have hne : (unlabeledVertexFinset G).Nonempty := by
    rw [← Finset.card_pos, card_unlabeledVertexFinset]
    omega
  exact activeLineUniformHypergraph_nonempty α hne

/-- The uniform hypergraph of combinatorial lines whose active coordinate set is contained in
a single part of a finite partition `P` of `Finset.univ : Finset ι`. -/
public def partitionedLineHypergraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (Finset.univ : Finset ι)) (α : Type*)
    [Fintype α] [DecidableEq α] :
    TauCeti.UniformHypergraph (Fintype.card α) (ι → α) where
  edges :=
    ((Finset.univ : Finset (ι → Option α)).filter
      (fun f ↦ (∃ i, f i = none) ∧ ∃ C ∈ P.parts, ∀ i, f i = none → i ∈ C)).image
      (fun f ↦ Finset.univ.image (fun a i ↦ (f i).getD a))
  edge_card e he := by
    rw [Finset.mem_image] at he
    obtain ⟨f, hf, rfl⟩ := he
    rw [Finset.mem_filter] at hf
    exact card_image_getD hf.2.1

/-- Membership characterization for edges of `partitionedLineHypergraph`. -/
@[grind =]
public theorem mem_partitionedLineHypergraph_edges_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (Finset.univ : Finset ι)) {α : Type*}
    [Fintype α] [DecidableEq α] (e : Finset (ι → α)) :
    e ∈ (partitionedLineHypergraph P α).edges ↔
      ∃ l : Combinatorics.Line α ι,
        (∃ C ∈ P.parts, ∀ i, l.idxFun i = none → i ∈ C) ∧ lineFinset l = e := by
  simp only [partitionedLineHypergraph, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, ⟨hf, hP⟩, rfl⟩
    exact ⟨⟨f, hf⟩, hP, lineFinset_eq_image_getD ⟨f, hf⟩⟩
  · rintro ⟨l, hP, rfl⟩
    exact ⟨l.idxFun, ⟨l.proper, hP⟩, (lineFinset_eq_image_getD l).symm⟩

/-- The edge set of `partitionedLineHypergraph P α` is the union of the active-restricted line
hypergraphs over the parts of `P`. -/
public theorem partitionedLineHypergraph_edges_eq_biUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (Finset.univ : Finset ι)) (α : Type*)
    [Fintype α] [DecidableEq α] :
    (partitionedLineHypergraph P α).edges =
      P.parts.biUnion fun C ↦ (activeLineUniformHypergraph α C).edges := by
  ext e
  simp only [mem_partitionedLineHypergraph_edges_iff, Finset.mem_biUnion,
    mem_activeLineUniformHypergraph_edges_iff]
  constructor
  · rintro ⟨l, ⟨C, hC, hsub⟩, rfl⟩
    exact ⟨C, hC, l, hsub, rfl⟩
  · rintro ⟨C, hC, l, hsub, rfl⟩
    exact ⟨l, ⟨C, hC, hsub⟩, rfl⟩

/-- Every edge of `partitionedLineHypergraph P α` is an edge of
`combinatorialLineUniformHypergraph α ι`. -/
public theorem partitionedLineHypergraph_edges_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (Finset.univ : Finset ι)) (α : Type*)
    [Fintype α] [DecidableEq α] :
    (partitionedLineHypergraph P α).edges ⊆ (combinatorialLineUniformHypergraph α ι).edges := by
  intro e he
  obtain ⟨l, _, rfl⟩ := (mem_partitionedLineHypergraph_edges_iff P e).1 he
  exact lineFinset_mem_combinatorialLineUniformHypergraph_edges l

/-- Whenever `α` and `ι` are nonempty, `partitionedLineHypergraph P α` has at least one edge
(supported on a single coordinate inside its partition block). -/
public theorem partitionedLineHypergraph_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (Finset.univ : Finset ι)) (α : Type*)
    [Fintype α] [DecidableEq α] [Nonempty α] [Nonempty ι] :
    (partitionedLineHypergraph P α).edges.Nonempty := by
  let i₀ : ι := Classical.arbitrary ι
  rw [partitionedLineHypergraph_edges_eq_biUnion]
  obtain ⟨e, he⟩ := activeLineUniformHypergraph_nonempty α ⟨i₀, (P.mem_part_self).2 (mem_univ i₀)⟩
  exact ⟨e, Finset.mem_biUnion.2 ⟨P.part i₀, (P.part_mem).2 (mem_univ i₀), he⟩⟩

/-- For the trivial one-block partition `⊤`, `partitionedLineHypergraph ⊤ α` has the same edges
as `combinatorialLineUniformHypergraph α ι`. -/
public theorem partitionedLineHypergraph_top_edges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty ι] :
    (partitionedLineHypergraph (⊤ : Finpartition (Finset.univ : Finset ι)) α).edges =
      (combinatorialLineUniformHypergraph α ι).edges := by
  rw [partitionedLineHypergraph_edges_eq_biUnion,
    Finpartition.parts_top (Finset.univ_nonempty.ne_empty), Finset.singleton_biUnion,
    activeLineUniformHypergraph_univ_edges]

end CombinatorialLineHypergraphs

/-! ### Section 3: Coloring Discrepancy on Combinatorial Cubes -/

section CombinatorialCubeColorDiscrepancy

/-- Coloring discrepancy on `lineFinset l` equals coloring discrepancy of `c ∘ l` on `univ`. -/
public theorem colorDiscrepancy_lineFinset_eq {α ι κ : Type*}
    [Fintype α] [DecidableEq (ι → α)] [Fintype κ] [DecidableEq κ]
    (c : (ι → α) → κ) (l : Combinatorics.Line α ι) :
    Discrepancy.colorDiscrepancy c (lineFinset l) =
      Discrepancy.colorDiscrepancy (c ∘ l) Finset.univ := by
  rw [lineFinset]
  exact Discrepancy.colorDiscrepancy_image_of_injOn c (line_injective l).injOn

/-- Relative coloring discrepancy on `lineFinset l` equals relative coloring discrepancy of
`c ∘ l` on `univ`. -/
public theorem relColorDiscrepancy_lineFinset_eq {α ι κ : Type*}
    [Fintype α] [DecidableEq (ι → α)] [Fintype κ] [DecidableEq κ]
    (c : (ι → α) → κ) (l : Combinatorics.Line α ι) :
    Discrepancy.relColorDiscrepancy c (lineFinset l) =
      Discrepancy.relColorDiscrepancy (c ∘ l) Finset.univ := by
  rw [lineFinset]
  exact Discrepancy.relColorDiscrepancy_image_of_injOn c (line_injective l).injOn

/-- A monochromatic combinatorial line `l` under a `κ`-coloring `c` attains exact coloring
discrepancy `|α| * (1 - 1 / |κ|)`. -/
public theorem colorDiscrepancy_lineFinset_of_isMono {α ι κ : Type*}
    [Fintype α] [DecidableEq (ι → α)] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {c : (ι → α) → κ} {l : Combinatorics.Line α ι} (hl : l.IsMono c) :
    Discrepancy.colorDiscrepancy c (lineFinset l) =
      (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card κ : ℝ)) := by
  obtain ⟨k₀, hk₀⟩ := hl
  rw [colorDiscrepancy_lineFinset_eq, Discrepancy.colorDiscrepancy_eq_sup']
  have hκpos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hκone : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card κ)
  have hαnonneg : (0 : ℝ) ≤ (Fintype.card α : ℝ) := by positivity
  have hval_k₀ :
      |((Finset.univ.filter (fun a : α ↦ (c ∘ l) a = k₀)).card : ℝ) -
          ((Finset.univ : Finset α).card : ℝ) / (Fintype.card κ : ℝ)| =
        (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card κ : ℝ)) := by
    have hfilt : (Finset.univ.filter (fun a : α ↦ (c ∘ l) a = k₀)) = Finset.univ := by
      ext a
      simp [Function.comp, hk₀ a]
    rw [hfilt, Finset.card_univ]
    have hsub : (Fintype.card α : ℝ) - (Fintype.card α : ℝ) / (Fintype.card κ : ℝ) =
        (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card κ : ℝ)) := by
      ring
    rw [hsub, abs_of_nonneg]
    have hdiv : 1 / (Fintype.card κ : ℝ) ≤ 1 := by
      rw [div_le_one hκpos]
      exact hκone
    exact mul_nonneg hαnonneg (sub_nonneg.2 hdiv)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    by_cases hk : k = k₀
    · subst hk
      exact le_of_eq hval_k₀
    · have hfilt : (Finset.univ.filter (fun a : α ↦ (c ∘ l) a = k)) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          Function.comp]
        rw [hk₀ a]
        exact Ne.symm hk
      rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, Finset.card_univ,
        abs_of_nonneg (div_nonneg hαnonneg (le_of_lt hκpos))]
      have hcard2 : 2 ≤ Fintype.card κ := by
        exact Fintype.one_lt_card_iff.2 ⟨k, k₀, hk⟩
      have hcard2R : (2 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hcard2
      have hfrac : 1 / (Fintype.card κ : ℝ) ≤ 1 - 1 / (Fintype.card κ : ℝ) := by
        have h2 : 2 / (Fintype.card κ : ℝ) ≤ 1 := by
          rw [div_le_one hκpos]
          exact hcard2R
        have hsplit : (2 : ℝ) / (Fintype.card κ : ℝ) =
            1 / (Fintype.card κ : ℝ) + 1 / (Fintype.card κ : ℝ) := by
          ring
        linarith
      calc
        (Fintype.card α : ℝ) / (Fintype.card κ : ℝ)
            = (Fintype.card α : ℝ) * (1 / (Fintype.card κ : ℝ)) := by ring
        _ ≤ (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card κ : ℝ)) :=
          mul_le_mul_of_nonneg_left hfrac hαnonneg
  · calc
      (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card κ : ℝ))
          = |((Finset.univ.filter (fun a : α ↦ (c ∘ l) a = k₀)).card : ℝ) -
              ((Finset.univ : Finset α).card : ℝ) / (Fintype.card κ : ℝ)| := hval_k₀.symm
      _ ≤ Finset.univ.sup' Finset.univ_nonempty fun k : κ ↦
            |((Finset.univ.filter (fun a : α ↦ (c ∘ l) a = k)).card : ℝ) -
              ((Finset.univ : Finset α).card : ℝ) / (Fintype.card κ : ℝ)| :=
        Finset.le_sup' (f := fun k : κ ↦
          |((Finset.univ.filter (fun a : α ↦ (c ∘ l) a = k)).card : ℝ) -
            ((Finset.univ : Finset α).card : ℝ) / (Fintype.card κ : ℝ)|)
          (Finset.mem_univ k₀)

/-- Over a nonempty finite alphabet, a monochromatic combinatorial line attains relative
coloring discrepancy `1 - 1 / |κ|`. -/
public theorem relColorDiscrepancy_lineFinset_of_isMono {α ι κ : Type*}
    [Fintype α] [DecidableEq (ι → α)] [Nonempty α] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {c : (ι → α) → κ} {l : Combinatorics.Line α ι} (hl : l.IsMono c) :
    Discrepancy.relColorDiscrepancy c (lineFinset l) = 1 - 1 / (Fintype.card κ : ℝ) := by
  rw [Discrepancy.relColorDiscrepancy_def, colorDiscrepancy_lineFinset_of_isMono hl,
    card_lineFinset]
  have hαne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp [hαne]

/-- Quantitative Hales–Jewett coloring-discrepancy lower bound on combinatorial cubes:
whenever `N ≥ shelahBound |α| |κ|`, every `κ`-coloring of `Fin N → α` admits a monochromatic
combinatorial line edge `e` in `combinatorialLineUniformHypergraph α (Fin N)` with
`colorDiscrepancy c e ≥ |α| * (1 - 1 / |κ|)`. -/
public theorem combinatorialCube_colorDiscrepancy_lower
    {α κ : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {N : ℕ}
    (hN : PaperLib.DiscreteGeometry.PackingHalesJewett.shelahBound
      (Fintype.card α) (Fintype.card κ) ≤ N)
    (c : (Fin N → α) → κ) :
    ∃ e ∈ (combinatorialLineUniformHypergraph α (Fin N)).edges,
      ∃ l : Combinatorics.Line α (Fin N),
        lineFinset l = e ∧ l.IsMono c ∧
        (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card κ : ℝ)) ≤
          Discrepancy.colorDiscrepancy c e := by
  classical
  let t : ℕ := Fintype.card α
  let r : ℕ := Fintype.card κ
  let M : ℕ := PaperLib.DiscreteGeometry.PackingHalesJewett.shelahBound t r
  let eα : α ≃ Fin t := Fintype.equivFin α
  let eκ : κ ≃ Fin r := Fintype.equivFin κ
  let a₀ : α := Classical.arbitrary α
  let pad : (Fin M → Fin t) → (Fin N → α) :=
    fun x i ↦ if hi : i.val < M then eα.symm (x ⟨i.val, hi⟩) else a₀
  obtain ⟨l₀, hl₀⟩ :=
    PaperLib.DiscreteGeometry.PackingHalesJewett.halesJewett_shelah_bound t r
      (fun x ↦ eκ (c (pad x)))
  let l : Combinatorics.Line α (Fin N) :=
    { idxFun := fun i ↦ if hi : i.val < M then (l₀.idxFun ⟨i.val, hi⟩).map eα.symm else some a₀
      proper := by
        obtain ⟨j, hj⟩ := l₀.proper
        refine ⟨Fin.castLE hN j, ?_⟩
        have hlt : j.val < M := j.isLt
        simp [hlt, hj] }
  have hl_apply : ∀ a : α, l a = pad (l₀ (eα a)) := by
    intro a
    ext i
    by_cases hi : i.val < M
    · have hl₀_i : l₀ (eα a) ⟨i.val, hi⟩ = (l₀.idxFun ⟨i.val, hi⟩).getD (eα a) :=
        (congrFun (evalIdxFun_eq_line l₀ (eα a)) ⟨i.val, hi⟩).symm
      have hl_i : l a i = (l.idxFun i).getD a :=
        (congrFun (evalIdxFun_eq_line l a) i).symm
      rw [hl_i]
      simp only [l, pad, hi, ↓reduceDIte, hl₀_i]
      cases hopt : l₀.idxFun ⟨i.val, hi⟩ with
      | none => simp
      | some b => simp
    · have hl_i : l a i = (l.idxFun i).getD a :=
        (congrFun (evalIdxFun_eq_line l a) i).symm
      rw [hl_i]
      simp [l, pad, hi]
  have hmono : l.IsMono c := by
    obtain ⟨col, hcol⟩ := hl₀
    refine ⟨eκ.symm col, fun a ↦ ?_⟩
    rw [hl_apply a]
    exact eκ.injective (by simpa using hcol (eα a))
  refine ⟨lineFinset l, lineFinset_mem_combinatorialLineUniformHypergraph_edges l, l, rfl, hmono,
    ?_⟩
  rw [colorDiscrepancy_lineFinset_of_isMono hmono]

/-- Quantitative Hales–Jewett coloring-discrepancy lower bound restricted to active coordinates in
an arbitrary finset `S : Finset ι`: whenever `#S ≥ shelahBound |α| |κ|`, every `κ`-coloring of
`ι → α` admits a monochromatic line in `activeLineUniformHypergraph α S` attaining
`colorDiscrepancy ≥ |α| * (1 - 1 / |κ|)`. -/
public theorem activeCube_colorDiscrepancy_lower
    {α ι κ : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    (S : Finset ι)
    (hS : PaperLib.DiscreteGeometry.PackingHalesJewett.shelahBound
      (Fintype.card α) (Fintype.card κ) ≤ #S)
    (c : (ι → α) → κ) :
    ∃ e ∈ (activeLineUniformHypergraph α S).edges,
      ∃ l : Combinatorics.Line α ι,
        (∀ i, l.idxFun i = none → i ∈ S) ∧ lineFinset l = e ∧ l.IsMono c ∧
        (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card κ : ℝ)) ≤
          Discrepancy.colorDiscrepancy c e := by
  classical
  let N : ℕ := #S
  let eS : S ≃ Fin N := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let a₀ : α := Classical.arbitrary α
  let extWord : (Fin N → α) → (ι → α) := fun x i ↦
    if hi : i ∈ S then x (eS ⟨i, hi⟩) else a₀
  obtain ⟨_, _, l₀, _, hl₀, _⟩ :=
    combinatorialCube_colorDiscrepancy_lower (α := α) (κ := κ) (N := N) hS
      (fun x ↦ c (extWord x))
  let l : Combinatorics.Line α ι :=
    { idxFun := fun i ↦ if hi : i ∈ S then l₀.idxFun (eS ⟨i, hi⟩) else some a₀
      proper := by
        obtain ⟨j, hj⟩ := l₀.proper
        refine ⟨(eS.symm j).1, ?_⟩
        simp [(eS.symm j).2, hj] }
  have hact : ∀ i, l.idxFun i = none → i ∈ S := by
    intro i hi
    by_contra hnot
    simp [l, hnot] at hi
  have hl_apply : ∀ a : α, l a = extWord (l₀ a) := by
    intro a
    ext i
    have hl_i : l a i = (l.idxFun i).getD a :=
      (congrFun (evalIdxFun_eq_line l a) i).symm
    rw [hl_i]
    by_cases hi : i ∈ S
    · simp only [l, extWord, hi, ↓reduceDIte]
      exact congrFun (evalIdxFun_eq_line l₀ a) (eS ⟨i, hi⟩)
    · simp [l, extWord, hi]
  have hmono : l.IsMono c := by
    obtain ⟨col, hcol⟩ := hl₀
    exact ⟨col, fun a ↦ by rw [hl_apply a]; exact hcol a⟩
  refine ⟨lineFinset l,
    (mem_activeLineUniformHypergraph_edges_iff α S (lineFinset l)).2 ⟨l, hact, rfl⟩,
    l, hact, rfl, hmono, ?_⟩
  rw [colorDiscrepancy_lineFinset_of_isMono hmono]

/-- Labeled-graph specialization of `activeCube_colorDiscrepancy_lower`:
whenever a `k`-labeled graph `G` has at least `shelahBound |α| |κ|` unlabeled vertices, every
`κ`-coloring of `Fin G.n → α` admits a monochromatic line in `unlabeledActiveLineHypergraph G α`
attaining `colorDiscrepancy ≥ |α| * (1 - 1 / |κ|)`. -/
public theorem unlabeledCube_colorDiscrepancy_lower
    {k : ℕ} (G : LabeledGraph k)
    {α κ : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (hG : PaperLib.DiscreteGeometry.PackingHalesJewett.shelahBound
      (Fintype.card α) (Fintype.card κ) ≤ G.n - k)
    (c : (Fin G.n → α) → κ) :
    ∃ e ∈ (unlabeledActiveLineHypergraph G α).edges,
      ∃ l : Combinatorics.Line α (Fin G.n),
        (∀ j : Fin k, l.idxFun (G.label j) ≠ none) ∧ lineFinset l = e ∧ l.IsMono c ∧
        (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card κ : ℝ)) ≤
          Discrepancy.colorDiscrepancy c e := by
  have hS : PaperLib.DiscreteGeometry.PackingHalesJewett.shelahBound
      (Fintype.card α) (Fintype.card κ) ≤ #(unlabeledVertexFinset G) := by
    simpa [card_unlabeledVertexFinset] using hG
  obtain ⟨e, he, l, hact, hle, hmono, hdisc⟩ :=
    activeCube_colorDiscrepancy_lower (unlabeledVertexFinset G) hS c
  refine ⟨e, he, l, fun j hj ↦ ?_, hle, hmono, hdisc⟩
  exact (mem_unlabeledVertexFinset_iff G (G.label j)).1 (hact (G.label j) hj) j rfl

/-- Any `±1` sign vector summed over a finset of odd cardinality has absolute value at least `1`. -/
public theorem odd_card_abs_sum_isSignVector_ge_one {α : Type*}
    {f : α → ℝ} (hf : Discrepancy.IsSignVector f)
    {A : Finset α} (hodd : Odd #A) :
    (1 : ℝ) ≤ |∑ x ∈ A, f x| := by
  classical
  let P : Finset α := A.filter fun x ↦ f x = 1
  have hsum_split :
      ∑ x ∈ A, f x = (∑ x ∈ P, f x) + ∑ x ∈ A.filter (fun x ↦ ¬ f x = 1), f x := by
    simpa [P] using (Finset.sum_filter_add_sum_filter_not A (fun x ↦ f x = 1) f).symm
  have hP : ∑ x ∈ P, f x = (#P : ℝ) := by
    calc
      ∑ x ∈ P, f x = ∑ _x ∈ P, (1 : ℝ) := Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.1 hx).2
      _ = (#P : ℝ) := by simp
  have hQ : ∑ x ∈ A.filter (fun x ↦ ¬ f x = 1), f x =
      -((#(A.filter (fun x ↦ ¬ f x = 1)) : ℝ)) := by
    calc
      ∑ x ∈ A.filter (fun x ↦ ¬ f x = 1), f x
          = ∑ _x ∈ A.filter (fun x ↦ ¬ f x = 1), (-1 : ℝ) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hne : f x ≠ 1 := (Finset.mem_filter.1 hx).2
            rcases hf x with h1 | hm1
            · exact False.elim (hne h1)
            · exact hm1
      _ = -((#(A.filter (fun x ↦ ¬ f x = 1)) : ℝ)) := by simp
  have hcard : #P + #(A.filter (fun x ↦ ¬ f x = 1)) = #A :=
    Finset.card_filter_add_card_filter_not (s := A) (p := fun x ↦ f x = 1)
  have hsum_int : ∑ x ∈ A, f x = ((2 * (#P : ℤ) - (#A : ℤ) : ℤ) : ℝ) := by
    have hcardR : (#P : ℝ) + (#(A.filter (fun x ↦ ¬ f x = 1)) : ℝ) = (#A : ℝ) := by
      exact_mod_cast hcard
    rw [hsum_split, hP, hQ]
    push_cast
    linarith
  have hne : (2 * (#P : ℤ) - (#A : ℤ)) ≠ 0 := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have habs_int : (1 : ℤ) ≤ |2 * (#P : ℤ) - (#A : ℤ)| := Int.one_le_abs hne
  rw [hsum_int, ← Int.cast_abs]
  exact_mod_cast habs_int

/-- Every Boolean two-coloring of an odd-cardinality finset has coloring discrepancy at least
`1 / 2`. -/
public theorem odd_card_colorDiscrepancy_bool_ge_half {α : Type*}
    (c : α → Bool) {A : Finset α} (hodd : Odd #A) :
    (1 / 2 : ℝ) ≤ Discrepancy.colorDiscrepancy c A := by
  rw [Discrepancy.colorDiscrepancy_bool_eq_half_abs_sum]
  have hsign : Discrepancy.IsSignVector (Discrepancy.signVecOfBool c) :=
    Discrepancy.isSignVector_signVecOfBool c
  have hge := odd_card_abs_sum_isSignVector_ge_one hsign hodd
  linarith

/-- Parity discrepancy barrier for combinatorial lines: whenever `|α|` is odd, every
combinatorial line edge `e` in `combinatorialLineUniformHypergraph α ι` and every Boolean
two-coloring `c` satisfy `colorDiscrepancy c e ≥ 1 / 2`. -/
public theorem odd_alphabet_line_colorDiscrepancy_ge_half {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (hodd : Odd (Fintype.card α))
    {e : Finset (ι → α)} (he : e ∈ (combinatorialLineUniformHypergraph α ι).edges)
    (c : (ι → α) → Bool) :
    (1 / 2 : ℝ) ≤ Discrepancy.colorDiscrepancy c e := by
  have hcard : #e = Fintype.card α := (combinatorialLineUniformHypergraph α ι).edge_card e he
  exact odd_card_colorDiscrepancy_bool_ge_half c (hcard.symm ▸ hodd)

/-- Concrete non-vacuity and sharpness witness on the `1`-labeled triangle `K₃` over `Fin 3`:
1. The induced cut transport `labeledGraph_sumEquiv_inducedCut_simp` evaluates to `2` between
   the unique label `{0}` and the two unlabeled vertices `{1, 2}`.
2. Over the odd alphabet `Fin 3`, there is an unlabeled-active combinatorial line `e₃` whose
   Boolean coloring discrepancy is at least `1 / 2` for every two-coloring and equals `1 / 2`
   for an explicit near-balanced two-coloring.
3. Over the even alphabet `Fin 2`, there is an unlabeled-active combinatorial line `e₂` and a
   balanced two-coloring achieving `colorDiscrepancy = 0`, showing that the odd-alphabet parity
   hypothesis cannot be dropped. -/
private theorem labeledLine_colorDiscrepancy_witness :
    ∃ (G : LabeledGraph 1) (_ : DecidableRel G.graph.Adj),
      G.n = 3 ∧
      #(G.graph.interedges
          (({Sum.inl 0} : Finset (Fin 1 ⊕ G.Unlabeled)).map
            G.labelSumUnlabeledEquiv.toEmbedding)
          (((Finset.univ : Finset G.Unlabeled).map
            ⟨Sum.inr, Sum.inr_injective⟩).map
            G.labelSumUnlabeledEquiv.toEmbedding)) = 2 ∧
      (∃ e₃ ∈ (unlabeledActiveLineHypergraph G (Fin 3)).edges,
        (∀ c : (Fin G.n → Fin 3) → Bool, (1 / 2 : ℝ) ≤ Discrepancy.colorDiscrepancy c e₃) ∧
        ∃ c₃ : (Fin G.n → Fin 3) → Bool, Discrepancy.colorDiscrepancy c₃ e₃ = 1 / 2) ∧
      (∃ e₂ ∈ (unlabeledActiveLineHypergraph G (Fin 2)).edges,
        ∃ c₂ : (Fin G.n → Fin 2) → Bool, Discrepancy.colorDiscrepancy c₂ e₂ = 0) := by
  let G : LabeledGraph 1 :=
    { n := 3
      graph := ⊤
      label := fun _ ↦ (0 : Fin 3)
      label_injective := fun i j _ ↦ Subsingleton.elim i j }
  refine ⟨G, inferInstance, rfl, ?_, ?_, ?_⟩
  · rw [labeledGraph_sumEquiv_inducedCut_simp G]
    have hcard :
        #((G.graph.comap G.labelSumUnlabeledEquiv).interedges
            ({Sum.inl 0} : Finset (Fin 1 ⊕ G.Unlabeled))
            ((Finset.univ : Finset G.Unlabeled).map ⟨Sum.inr, Sum.inr_injective⟩)) =
          Fintype.card G.Unlabeled := by
      have hEq :
          (G.graph.comap G.labelSumUnlabeledEquiv).interedges
              ({Sum.inl 0} : Finset (Fin 1 ⊕ G.Unlabeled))
              ((Finset.univ : Finset G.Unlabeled).map ⟨Sum.inr, Sum.inr_injective⟩) =
            (Finset.univ : Finset G.Unlabeled).map
              ⟨fun u ↦ (Sum.inl 0, Sum.inr u),
                fun _ _ h ↦ Sum.inr.inj (Prod.mk.inj h).2⟩ := by
        ext ⟨s, t⟩
        simp only [SimpleGraph.mem_interedges_iff, Finset.mem_singleton, Finset.mem_map,
          Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, SimpleGraph.comap_adj]
        constructor
        · rintro ⟨rfl, ⟨u, rfl⟩, _⟩
          exact ⟨u, rfl⟩
        · rintro ⟨u, hpair⟩
          have hpair' : Sum.inl (0 : Fin 1) = s ∧ Sum.inr u = t := Prod.mk.inj hpair
          rcases hpair' with ⟨rfl, rfl⟩
          refine ⟨rfl, ⟨u, rfl⟩, ?_⟩
          simp only [G.labelSumUnlabeledEquiv_inl, G.labelSumUnlabeledEquiv_inr, G,
            SimpleGraph.top_adj]
          exact u.2 0
      rw [hEq, Finset.card_map, Finset.card_univ]
    rw [hcard, G.card_unlabeled]
    norm_num [G]
  · let l₃ : Combinatorics.Line (Fin 3) (Fin 3) :=
      { idxFun := fun i ↦ if i = (1 : Fin 3) then none else some (0 : Fin 3)
        proper := ⟨(1 : Fin 3), by simp⟩ }
    have hlab₃ : ∀ j : Fin 1, l₃.idxFun (G.label j) ≠ none := by
      intro j
      fin_cases j
      have hne : (0 : Fin 3) ≠ 1 := by decide
      simp [l₃, G, hne]
    have he₃ : lineFinset l₃ ∈ (unlabeledActiveLineHypergraph G (Fin 3)).edges :=
      (mem_unlabeledActiveLineHypergraph_edges_iff G (lineFinset l₃)).2 ⟨l₃, hlab₃, rfl⟩
    refine ⟨lineFinset l₃, he₃, ?_, ?_⟩
    · intro c
      have hodd : Odd (Fintype.card (Fin 3)) := ⟨1, by norm_num⟩
      exact odd_alphabet_line_colorDiscrepancy_ge_half hodd
        (activeLineUniformHypergraph_edges_subset (Fin 3) (unlabeledVertexFinset G) he₃) c
    · let c₃ : (Fin 3 → Fin 3) → Bool := fun x ↦ decide (x 1 = 0)
      refine ⟨c₃, ?_⟩
      rw [colorDiscrepancy_lineFinset_eq, Discrepancy.colorDiscrepancy_bool_eq_half_abs_sum]
      have hsum :
          ∑ a : Fin 3, Discrepancy.signVecOfBool (c₃ ∘ l₃) a = -1 := by
        rw [Fin.sum_univ_three]
        have h0 : c₃ (l₃ 0) = true := by simp [c₃, l₃]
        have h1 : c₃ (l₃ 1) = false := by simp [c₃, l₃]
        have h2 : c₃ (l₃ 2) = false := by simp [c₃, l₃]
        simp only [Function.comp_apply, Discrepancy.signVecOfBool_def, h0, h1, h2]
        norm_num
      rw [hsum]
      norm_num
  · let l₂ : Combinatorics.Line (Fin 2) (Fin 3) :=
      { idxFun := fun i ↦ if i = (1 : Fin 3) then none else some (0 : Fin 2)
        proper := ⟨(1 : Fin 3), by simp⟩ }
    have hlab₂ : ∀ j : Fin 1, l₂.idxFun (G.label j) ≠ none := by
      intro j
      fin_cases j
      have hne : (0 : Fin 3) ≠ 1 := by decide
      simp [l₂, G, hne]
    have he₂ : lineFinset l₂ ∈ (unlabeledActiveLineHypergraph G (Fin 2)).edges :=
      (mem_unlabeledActiveLineHypergraph_edges_iff G (lineFinset l₂)).2 ⟨l₂, hlab₂, rfl⟩
    let c₂ : (Fin 3 → Fin 2) → Bool := fun x ↦ decide (x 1 = 0)
    refine ⟨lineFinset l₂, he₂, c₂, ?_⟩
    rw [colorDiscrepancy_lineFinset_eq, Discrepancy.colorDiscrepancy_bool_eq_half_abs_sum]
    have hsum :
        ∑ a : Fin 2, Discrepancy.signVecOfBool (c₂ ∘ l₂) a = 0 := by
      rw [Fin.sum_univ_two]
      have h0 : c₂ (l₂ 0) = true := by simp [c₂, l₂]
      have h1 : c₂ (l₂ 1) = false := by simp [c₂, l₂]
      simp only [Function.comp_apply, Discrepancy.signVecOfBool_def, h0, h1]
      norm_num
    rw [hsum]
    norm_num

end CombinatorialCubeColorDiscrepancy

end PaperLib.Combinatorics.HalesJewett.LabeledGraphLineDiscInterop
