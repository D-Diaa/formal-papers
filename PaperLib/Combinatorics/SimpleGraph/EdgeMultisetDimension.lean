/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric

/-!
# Edge Multiset Dimension of Simple Graphs

This module develops edge distance multisets, edge distance histograms, edge-multiset
generators, and the edge multiset dimension $\mathrm{edim}_{\mathrm m}(G) \in \mathbb{N}
\cup \{\infty\}$ on canonical `Mathlib` `SimpleGraph` carriers under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Edge distance multisets and histograms**: `PaperLib.SimpleGraph.edgeEDistMultiset`,
   `PaperLib.SimpleGraph.edgeDistMultiset`, and `PaperLib.SimpleGraph.edgeDistHistogram`, with
   empty/singleton/cardinality/membership/multiplicity API lemmas, connectedness cast bridges,
   histogram equivalence characterizations, and graph-isomorphism transport.
2. **Edge-multiset generators and dimension**: `PaperLib.SimpleGraph.IsEdgeMultisetGenerator`
   (requiring a nonempty finite vertex subset `S : Finset V` whose edge distance multisets are
   pairwise distinct on `G.edgeSet`) and `PaperLib.SimpleGraph.edgeMultisetDim : ℕ∞`, together with
   connected `dist` and histogram characterizations, edge-metric domination
   (`IsEdgeMultisetGenerator.isEdgeMetricGenerator` and `edgeMetricDim_le_edgeMultisetDim`),
   infimum upper/lower bounds, `edgeMultisetDim = 1` when `[Nonempty V] [Subsingleton G.edgeSet]`,
   and graph-isomorphism invariance.
3. **Concrete realization and nonexistence witnesses**:
   `PaperLib.SimpleGraph.edgeMultisetDim_starGraph_fin_three`
   ($\mathrm{edim}_{\mathrm m}(K_{1,2}) = 1$) and
   `PaperLib.SimpleGraph.edgeMultisetDim_starGraph_fin_four`
   ($\mathrm{edim}_{\mathrm m}(K_{1,3}) = \infty$).

## Main definitions

* `PaperLib.SimpleGraph.edgeEDistMultiset`, `PaperLib.SimpleGraph.edgeDistMultiset`,
  `PaperLib.SimpleGraph.edgeDistHistogram`.
* `PaperLib.SimpleGraph.IsEdgeMultisetGenerator`, `PaperLib.SimpleGraph.edgeMultisetDim`.

## Main results

* `PaperLib.SimpleGraph.mem_edgeEDistMultiset`,
  `PaperLib.SimpleGraph.mem_edgeDistMultiset`,
  `PaperLib.SimpleGraph.Connected.coe_edgeDistMultiset_eq_edgeEDistMultiset`,
  `PaperLib.SimpleGraph.edgeDistMultiset_eq_iff_histogram`,
  `PaperLib.SimpleGraph.Iso.edgeEDistMultiset_map`,
  `PaperLib.SimpleGraph.Iso.edgeDistMultiset_map`,
  `PaperLib.SimpleGraph.Iso.edgeDistHistogram_map`.
* `PaperLib.SimpleGraph.Connected.isEdgeMultisetGenerator_iff_dist`,
  `PaperLib.SimpleGraph.Connected.isEdgeMultisetGenerator_iff_histogram`.
* `PaperLib.SimpleGraph.IsEdgeMultisetGenerator.isEdgeMetricGenerator`,
  `PaperLib.SimpleGraph.edgeMultisetDim_le_of_isEdgeMultisetGenerator`,
  `PaperLib.SimpleGraph.edgeMetricDim_le_edgeMultisetDim`,
  `PaperLib.SimpleGraph.edgeMultisetDim_eq_top_iff`,
  `PaperLib.SimpleGraph.edgeMultisetDim_lt_top_iff`,
  `PaperLib.SimpleGraph.edgeMultisetDim_eq_one_of_subsingleton_edgeSet`.
* `PaperLib.SimpleGraph.Iso.isEdgeMultisetGenerator_iff`,
  `PaperLib.SimpleGraph.Iso.edgeMultisetDim_eq`.
* `PaperLib.SimpleGraph.edgeMultisetDim_starGraph_fin_three`,
  `PaperLib.SimpleGraph.edgeMultisetDim_starGraph_fin_four`.

## References

* A. Kelenc, N. Tratnik, and I. G. Yero, *Uniquely identifying the edges of a graph: The edge
  metric dimension*, Discrete Appl. Math. 251 (2018), 204--220 (`doi:10.1016/j.dam.2018.05.052`).
* R. Gil-Pons, Y. Ramírez-Cruz, R. Trujillo-Rasua, and I. G. Yero, *Distance-based vertex
  identification in graphs: The outer multiset dimension*, Appl. Math. Comput. 363 (2019),
  124612 (`doi:10.1016/j.amc.2019.124612`).
* R. Alfarisi, Y. Lin, J. Ryan, D. Dafik, and I. H. Agustin, *A note on multiset dimension and
  local multiset dimension of graphs*, Stat. Optim. Inf. Comput. 8 (2020), 890--901
  (`doi:10.19139/soic-2310-5070-727`).
* G. Chartrand, L. Lesniak, and P. Zhang, *Graphs & Digraphs*, CRC Press, 2015
  (`doi:10.1201/b19731`).
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, 1998
  (`doi:10.1007/978-1-4612-0619-4`).

## Tags

simple graph, edge multiset dimension, edge distance multiset, histogram, resolving set
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Edge distance multisets and histograms -/

section EdgeMultisetRepr

variable {V W : Type*}

/-- The multiset of extended vertex--edge distances `{|G.edgeEDist s e : s ∈ S|}` from a finite
landmark set `S : Finset V` to an unordered vertex pair `e : Sym2 V`. -/
@[expose] noncomputable def edgeEDistMultiset (G : SimpleGraph V) (S : Finset V)
    (e : Sym2 V) : Multiset ℕ∞ :=
  S.val.map fun s ↦ G.edgeEDist s e

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeEDistMultiset`. -/
theorem edgeEDistMultiset_def (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) :
    edgeEDistMultiset G S e = S.val.map fun s ↦ G.edgeEDist s e := rfl

/-- Evaluation of `PaperLib.SimpleGraph.edgeEDistMultiset` on a pair `s(u, w)`. -/
@[simp, grind =] theorem edgeEDistMultiset_mk (G : SimpleGraph V) (S : Finset V) (u w : V) :
    edgeEDistMultiset G S s(u, w) = S.val.map fun s ↦ min (G.edist s u) (G.edist s w) := rfl

/-- Evaluation of `PaperLib.SimpleGraph.edgeEDistMultiset` on the empty finset. -/
@[simp, grind =] theorem edgeEDistMultiset_empty (G : SimpleGraph V) (e : Sym2 V) :
    edgeEDistMultiset G ∅ e = 0 := rfl

/-- Evaluation of `PaperLib.SimpleGraph.edgeEDistMultiset` on a singleton `{s}`. -/
@[simp, grind =] theorem edgeEDistMultiset_singleton (G : SimpleGraph V) (s : V) (e : Sym2 V) :
    edgeEDistMultiset G {s} e = {G.edgeEDist s e} := rfl

/-- Cardinality of `PaperLib.SimpleGraph.edgeEDistMultiset` equals `S.card`. -/
@[simp, grind =] theorem card_edgeEDistMultiset (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) :
    (edgeEDistMultiset G S e).card = S.card := by
  simp [edgeEDistMultiset_def]

/-- Membership characterization for `PaperLib.SimpleGraph.edgeEDistMultiset`. -/
@[grind =] theorem mem_edgeEDistMultiset {G : SimpleGraph V} {S : Finset V} {e : Sym2 V}
    {d : ℕ∞} : d ∈ edgeEDistMultiset G S e ↔ ∃ s ∈ S, G.edgeEDist s e = d := by
  simp [edgeEDistMultiset_def]

/-- The multiset of natural-number vertex--edge distances `{|G.edgeDist s e : s ∈ S|}` from a
finite landmark set `S : Finset V` to an unordered vertex pair `e : Sym2 V`. -/
@[expose] noncomputable def edgeDistMultiset (G : SimpleGraph V) (S : Finset V)
    (e : Sym2 V) : Multiset ℕ :=
  S.val.map fun s ↦ G.edgeDist s e

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeDistMultiset`. -/
theorem edgeDistMultiset_def (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) :
    edgeDistMultiset G S e = S.val.map fun s ↦ G.edgeDist s e := rfl

/-- Evaluation of `PaperLib.SimpleGraph.edgeDistMultiset` on a pair `s(u, w)`. -/
@[simp, grind =] theorem edgeDistMultiset_mk (G : SimpleGraph V) (S : Finset V) (u w : V) :
    edgeDistMultiset G S s(u, w) = S.val.map fun s ↦ min (G.dist s u) (G.dist s w) := rfl

/-- Evaluation of `PaperLib.SimpleGraph.edgeDistMultiset` on the empty finset. -/
@[simp, grind =] theorem edgeDistMultiset_empty (G : SimpleGraph V) (e : Sym2 V) :
    edgeDistMultiset G ∅ e = 0 := rfl

/-- Evaluation of `PaperLib.SimpleGraph.edgeDistMultiset` on a singleton `{s}`. -/
@[simp, grind =] theorem edgeDistMultiset_singleton (G : SimpleGraph V) (s : V) (e : Sym2 V) :
    edgeDistMultiset G {s} e = {G.edgeDist s e} := rfl

/-- Cardinality of `PaperLib.SimpleGraph.edgeDistMultiset` equals `S.card`. -/
@[simp, grind =] theorem card_edgeDistMultiset (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) :
    (edgeDistMultiset G S e).card = S.card := by
  simp [edgeDistMultiset_def]

/-- Membership characterization for `PaperLib.SimpleGraph.edgeDistMultiset`. -/
@[grind =] theorem mem_edgeDistMultiset {G : SimpleGraph V} {S : Finset V} {e : Sym2 V}
    {r : ℕ} : r ∈ edgeDistMultiset G S e ↔ ∃ s ∈ S, G.edgeDist s e = r := by
  simp [edgeDistMultiset_def]

/-- The distance histogram count `#{s ∈ S | G.edgeDist s e = r}` for a finite landmark set `S`,
an unordered vertex pair `e`, and a distance level `r : ℕ`. -/
@[expose] noncomputable def edgeDistHistogram (G : SimpleGraph V) (S : Finset V) (e : Sym2 V)
    (r : ℕ) : ℕ :=
  (S.val.filter fun s ↦ G.edgeDist s e = r).card

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeDistHistogram`. -/
theorem edgeDistHistogram_def (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) (r : ℕ) :
    edgeDistHistogram G S e r = (S.val.filter fun s ↦ G.edgeDist s e = r).card := rfl

/-- Evaluation of `PaperLib.SimpleGraph.edgeDistHistogram` on a pair `s(u, w)`. -/
@[simp, grind =] theorem edgeDistHistogram_mk (G : SimpleGraph V) (S : Finset V) (u w : V)
    (r : ℕ) :
    edgeDistHistogram G S s(u, w) r =
      (S.val.filter fun s ↦ min (G.dist s u) (G.dist s w) = r).card := rfl

/-- Evaluation of `PaperLib.SimpleGraph.edgeDistHistogram` on the empty finset. -/
@[simp, grind =] theorem edgeDistHistogram_empty (G : SimpleGraph V) (e : Sym2 V) (r : ℕ) :
    edgeDistHistogram G ∅ e r = 0 := rfl

/-- Multiplicity of `r : ℕ` in `edgeDistMultiset G S e` equals `edgeDistHistogram G S e r`. -/
theorem count_edgeDistMultiset (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) (r : ℕ) :
    (edgeDistMultiset G S e).count r = edgeDistHistogram G S e r := by
  rw [edgeDistMultiset_def, edgeDistHistogram_def, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- On a connected graph, mapping `Nat.cast` over `edgeDistMultiset G S e` yields
`edgeEDistMultiset G S e`. -/
theorem Connected.coe_edgeDistMultiset_eq_edgeEDistMultiset {G : SimpleGraph V}
    (hconn : G.Connected) (S : Finset V) (e : Sym2 V) :
    (edgeDistMultiset G S e).map (Nat.cast : ℕ → ℕ∞) = edgeEDistMultiset G S e := by
  simp only [edgeDistMultiset_def, edgeEDistMultiset_def, Multiset.map_map, Function.comp_def,
    hconn.coe_edgeDist_eq_edgeEDist]

/-- Two unordered pairs have equal `edgeDistMultiset` with respect to `S` if and only if their
`edgeDistHistogram` functions agree at every `r : ℕ`. -/
theorem edgeDistMultiset_eq_iff_histogram {G : SimpleGraph V}
    (S : Finset V) (e₁ e₂ : Sym2 V) :
    edgeDistMultiset G S e₁ = edgeDistMultiset G S e₂ ↔
      ∀ r : ℕ, edgeDistHistogram G S e₁ r = edgeDistHistogram G S e₂ r := by
  simp only [Multiset.ext, count_edgeDistMultiset]

/-- Graph isomorphisms preserve `edgeEDistMultiset` along `Finset.map`. -/
theorem Iso.edgeEDistMultiset_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (S : Finset V) (e : Sym2 V) :
    edgeEDistMultiset H (S.map f.toEquiv.toEmbedding) (e.map f) = edgeEDistMultiset G S e := by
  simp [edgeEDistMultiset_def]

/-- Graph isomorphisms preserve `edgeDistMultiset` along `Finset.map`. -/
theorem Iso.edgeDistMultiset_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (S : Finset V) (e : Sym2 V) :
    edgeDistMultiset H (S.map f.toEquiv.toEmbedding) (e.map f) = edgeDistMultiset G S e := by
  simp [edgeDistMultiset_def]

/-- Graph isomorphisms preserve `edgeDistHistogram` along `Finset.map`. -/
theorem Iso.edgeDistHistogram_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (S : Finset V) (e : Sym2 V) (r : ℕ) :
    edgeDistHistogram H (S.map f.toEquiv.toEmbedding) (e.map f) r =
      edgeDistHistogram G S e r := by
  rw [← count_edgeDistMultiset, Iso.edgeDistMultiset_map f S e, count_edgeDistMultiset]

end EdgeMultisetRepr

/-! ### Edge-multiset generators and edge multiset dimension -/

section EdgeMultisetDim

variable {V W : Type*}

/-- A finite vertex subset `S : Finset V` is an *edge-multiset generator* (or *edge-multiset
resolving set*) of `G` if `S` is nonempty and every pair of distinct edges `e₁ ≠ e₂` in
`G.edgeSet` receives distinct multisets of extended distances to `S`. -/
@[expose] def IsEdgeMultisetGenerator (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
    edgeEDistMultiset G S e₁.1 ≠ edgeEDistMultiset G S e₂.1

/-- Definitional expansion of `PaperLib.SimpleGraph.IsEdgeMultisetGenerator`. -/
theorem isEdgeMultisetGenerator_def (G : SimpleGraph V) (S : Finset V) :
    IsEdgeMultisetGenerator G S ↔
      S.Nonempty ∧ ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
        edgeEDistMultiset G S e₁.1 ≠ edgeEDistMultiset G S e₂.1 :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsEdgeMultisetGenerator`. -/
@[grind =] theorem isEdgeMultisetGenerator_iff (G : SimpleGraph V) (S : Finset V) :
    IsEdgeMultisetGenerator G S ↔
      S.Nonempty ∧ ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
        edgeEDistMultiset G S e₁.1 ≠ edgeEDistMultiset G S e₂.1 :=
  Iff.rfl

/-- An edge-multiset generator is nonempty. -/
theorem IsEdgeMultisetGenerator.nonempty {G : SimpleGraph V} {S : Finset V}
    (hS : IsEdgeMultisetGenerator G S) : S.Nonempty := hS.1

/-- The *edge multiset dimension* `edgeMultisetDim G : ℕ∞` of a simple graph `G`, defined as the
infimum in `ℕ∞` of cardinalities of finite edge-multiset generators of `G` (equal to `⊤` when no
such generator exists). -/
@[expose] noncomputable def edgeMultisetDim (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (S : Finset V) (_ : IsEdgeMultisetGenerator G S), (S.card : ℕ∞)

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeMultisetDim`. -/
theorem edgeMultisetDim_def (G : SimpleGraph V) :
    edgeMultisetDim G = ⨅ (S : Finset V) (_ : IsEdgeMultisetGenerator G S), (S.card : ℕ∞) :=
  rfl

/-- On a connected graph, `IsEdgeMultisetGenerator` can be checked with natural-number
`edgeDistMultiset`. -/
theorem Connected.isEdgeMultisetGenerator_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (S : Finset V) :
    IsEdgeMultisetGenerator G S ↔
      S.Nonempty ∧ ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
        edgeDistMultiset G S e₁.1 ≠ edgeDistMultiset G S e₂.1 := by
  refine and_congr_right fun _ ↦ forall₃_congr fun e₁ e₂ _ ↦ ?_
  rw [← coe_edgeDistMultiset_eq_edgeEDistMultiset hconn S e₁.1,
    ← coe_edgeDistMultiset_eq_edgeEDistMultiset hconn S e₂.1,
    (Multiset.map_injective Nat.cast_injective).ne_iff]

/-- On a connected graph, `S` is an edge-multiset generator if and only if `S` is nonempty and
distinguishes distinct edges by their `edgeDistHistogram`. -/
theorem Connected.isEdgeMultisetGenerator_iff_histogram {G : SimpleGraph V} (hconn : G.Connected)
    (S : Finset V) :
    IsEdgeMultisetGenerator G S ↔
      S.Nonempty ∧ ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
        edgeDistHistogram G S e₁.1 ≠ edgeDistHistogram G S e₂.1 := by
  rw [Connected.isEdgeMultisetGenerator_iff_dist hconn]
  refine and_congr_right fun _ ↦ forall₃_congr fun e₁ e₂ _ ↦ ?_
  rw [ne_eq, edgeDistMultiset_eq_iff_histogram, Function.ne_iff]
  push Not
  rfl

/-- Every edge-multiset generator is in particular an edge metric generator. -/
theorem IsEdgeMultisetGenerator.isEdgeMetricGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : IsEdgeMultisetGenerator G S) : G.IsEdgeMetricGenerator (S : Set V) := by
  intro e₁ e₂ he
  by_contra hnot
  push Not at hnot
  apply hS.2 he
  simp only [edgeEDistMultiset_def]
  exact Multiset.map_congr rfl fun s hs ↦ hnot s (Finset.mem_coe.mpr (Finset.mem_def.mpr hs))

/-- Any finite edge-multiset generator `S` yields `edgeMultisetDim G ≤ S.card`. -/
theorem edgeMultisetDim_le_of_isEdgeMultisetGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : IsEdgeMultisetGenerator G S) : edgeMultisetDim G ≤ S.card :=
  iInf₂_le S hS

/-- The edge metric dimension of a graph is at most its edge multiset dimension. -/
theorem edgeMetricDim_le_edgeMultisetDim (G : SimpleGraph V) :
    (G.edgeMetricDim : ℕ∞) ≤ edgeMultisetDim G := by
  refine le_iInf₂ fun S hS ↦ ?_
  exact Nat.cast_le.mpr (edgeMetricDim_le_of_isEdgeMetricGenerator hS.isEdgeMetricGenerator)

/-- `edgeMultisetDim G = ⊤` if and only if `G` admits no finite edge-multiset generator. -/
theorem edgeMultisetDim_eq_top_iff (G : SimpleGraph V) :
    edgeMultisetDim G = ⊤ ↔ ∀ S : Finset V, ¬ IsEdgeMultisetGenerator G S := by
  simp only [edgeMultisetDim_def, iInf_eq_top, ENat.natCast_ne_top, imp_false]

/-- `edgeMultisetDim G < ⊤` if and only if `G` admits at least one finite edge-multiset
generator. -/
theorem edgeMultisetDim_lt_top_iff (G : SimpleGraph V) :
    edgeMultisetDim G < ⊤ ↔ ∃ S : Finset V, IsEdgeMultisetGenerator G S := by
  rw [lt_top_iff_ne_top, ne_eq, edgeMultisetDim_eq_top_iff]
  push Not
  rfl

/-- A nonempty graph with at most one edge has edge multiset dimension equal to `1`. -/
theorem edgeMultisetDim_eq_one_of_subsingleton_edgeSet (G : SimpleGraph V)
    [Nonempty V] [Subsingleton G.edgeSet] : edgeMultisetDim G = 1 := by
  apply le_antisymm
  · obtain ⟨v⟩ := ‹Nonempty V›
    have hgen : IsEdgeMultisetGenerator G {v} :=
      ⟨Finset.singleton_nonempty v, fun e₁ e₂ hne ↦ (hne (Subsingleton.elim e₁ e₂)).elim⟩
    simpa using edgeMultisetDim_le_of_isEdgeMultisetGenerator hgen
  · refine le_iInf₂ fun S hS ↦ ?_
    exact Nat.one_le_cast.mpr (Finset.card_pos.mpr hS.1)

/-- Graph isomorphisms preserve edge-multiset generators along `Finset.map`. -/
theorem Iso.isEdgeMultisetGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (S : Finset V) :
    IsEdgeMultisetGenerator H (S.map f.toEquiv.toEmbedding) ↔ IsEdgeMultisetGenerator G S := by
  refine and_congr (by simp) ⟨fun h e₁ e₂ he ↦ ?_, fun h e₁ e₂ he ↦ ?_⟩
  · have hne : f.mapEdgeSet e₁ ≠ f.mapEdgeSet e₂ := f.mapEdgeSet.injective.ne he
    have hdiff := h hne
    simpa [Iso.mapEdgeSet, edgeEDistMultiset_map f] using hdiff
  · have hne : f.mapEdgeSet.symm e₁ ≠ f.mapEdgeSet.symm e₂ := f.mapEdgeSet.symm.injective.ne he
    have hdiff := h hne
    have h1 : (f.mapEdgeSet.symm e₁).1.map f = e₁.1 :=
      congrArg Subtype.val (f.mapEdgeSet.apply_symm_apply e₁)
    have h2 : (f.mapEdgeSet.symm e₂).1.map f = e₂.1 :=
      congrArg Subtype.val (f.mapEdgeSet.apply_symm_apply e₂)
    rw [← edgeEDistMultiset_map f, ← edgeEDistMultiset_map f, h1, h2] at hdiff
    exact hdiff

/-- Graph isomorphisms preserve `edgeMultisetDim`. -/
theorem Iso.edgeMultisetDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    edgeMultisetDim G = edgeMultisetDim H := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun T hT ↦ ?_
    let S : Finset V := T.map f.symm.toEquiv.toEmbedding
    have hS : IsEdgeMultisetGenerator G S := (isEdgeMultisetGenerator_iff f.symm T).mpr hT
    simpa [S] using edgeMultisetDim_le_of_isEdgeMultisetGenerator hS
  · refine le_iInf₂ fun S hS ↦ ?_
    let T : Finset W := S.map f.toEquiv.toEmbedding
    have hT : IsEdgeMultisetGenerator H T := (isEdgeMultisetGenerator_iff f S).mpr hS
    simpa [T] using edgeMultisetDim_le_of_isEdgeMultisetGenerator hT

end EdgeMultisetDim

/-! ### Concrete realization and nonexistence witnesses -/

section Witnesses

private lemma exists_ne_eq_mk_starGraph {V : Type*} {r : V} (e : (starGraph r).edgeSet) :
    ∃ a : V, a ≠ r ∧ e.1 = s(r, a) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, starGraph_adj] at hs
    rcases hs.2 with rfl | rfl
    · exact ⟨v, hs.1.symm, rfl⟩
    · exact ⟨u, hs.1, Sym2.eq_swap⟩

private lemma edgeDist_starGraph_leaf {V : Type*} [DecidableEq V] {r w a : V}
    (hw : w ≠ r) (ha : a ≠ r) :
    (starGraph r).edgeDist w s(r, a) = if w = a then 0 else 1 := by
  rw [edgeDist_mk, dist_eq_one_iff_adj.mpr (starGraph_center_adj' hw.symm)]
  by_cases hwa : w = a
  · subst hwa; simp
  · have hle : (starGraph r).dist w a ≤ 2 :=
      dist_le (Walk.cons (starGraph_center_adj' hw.symm)
        (Walk.cons (starGraph_center_adj ha.symm) .nil))
    have hlt : 1 < (starGraph r).dist w a :=
      (connected_starGraph r).one_lt_dist_of_ne_of_not_adj hwa (by simp [starGraph_adj, hw, ha])
    have hd : (starGraph r).dist w a = 2 := by omega
    simp [hwa, hd]

private lemma finset_map_swap_eq {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (h : a ∈ S ↔ b ∈ S) : S.map (Equiv.swap a b).toEmbedding = S := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases hya : y = a
    · subst hya; simpa using h.mp hy
    · by_cases hyb : y = b
      · subst hyb; simpa using h.mpr hy
      · rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
  · intro hx
    refine ⟨Equiv.swap a b x, ?_, Equiv.swap_apply_self a b x⟩
    by_cases hxa : x = a
    · subst hxa; simpa using h.mp hx
    · by_cases hxb : x = b
      · subst hxb; simpa using h.mpr hx
      · rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb]

private def starGraphSwapIso {V : Type*} [DecidableEq V] {r a b : V}
    (ha : a ≠ r) (hb : b ≠ r) : starGraph r ≃g starGraph r where
  toEquiv := Equiv.swap a b
  map_rel_iff' := by
    intro u v
    have hfix : ∀ x : V, Equiv.swap a b x = r ↔ x = r := fun x ↦ by
      have hr : Equiv.swap a b r = r := Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm
      rw [← hr, (Equiv.swap a b).injective.eq_iff, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    simp [starGraph_adj, hfix]

/-- **Realization witness**: the path $P_3 = K_{1,2}$ (`starGraph (0 : Fin 3)`) has edge multiset
dimension `1`, resolved by the single leaf `{1}`. -/
theorem edgeMultisetDim_starGraph_fin_three :
    edgeMultisetDim (starGraph (0 : Fin 3)) = 1 := by
  apply le_antisymm
  · have hgen : IsEdgeMultisetGenerator (starGraph (0 : Fin 3)) ({1} : Finset (Fin 3)) := by
      rw [Connected.isEdgeMultisetGenerator_iff_dist (connected_starGraph 0)]
      refine ⟨Finset.singleton_nonempty 1, fun e₁ e₂ hne ↦ ?_⟩
      obtain ⟨a, ha, he₁⟩ := exists_ne_eq_mk_starGraph e₁
      obtain ⟨b, hb, he₂⟩ := exists_ne_eq_mk_starGraph e₂
      have hab : a ≠ b := fun h ↦ hne (Subtype.ext (by simp [he₁, he₂, h]))
      simp only [edgeDistMultiset_singleton, he₁, he₂,
        edgeDist_starGraph_leaf (by decide : (1 : Fin 3) ≠ 0) ha,
        edgeDist_starGraph_leaf (by decide : (1 : Fin 3) ≠ 0) hb, ne_eq,
        Multiset.singleton_inj]
      fin_cases a <;> fin_cases b <;> simp_all
    simpa using edgeMultisetDim_le_of_isEdgeMultisetGenerator hgen
  · refine le_iInf₂ fun S hS ↦ Nat.one_le_cast.mpr (Finset.card_pos.mpr hS.1)

/-- **Nonexistence witness**: the claw $K_{1,3}$ (`starGraph (0 : Fin 4)`) has no finite
edge-multiset generator, so its edge multiset dimension equals `⊤` ($\infty$). -/
theorem edgeMultisetDim_starGraph_fin_four :
    edgeMultisetDim (starGraph (0 : Fin 4)) = ⊤ := by
  rw [edgeMultisetDim_eq_top_iff]
  intro S hS
  rw [Connected.isEdgeMultisetGenerator_iff_dist (connected_starGraph 0)] at hS
  have hex : ∃ a b : Fin 4, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ (a ∈ S ↔ b ∈ S) := by
    by_cases h1 : (1 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S <;>
      by_cases h3 : (3 : Fin 4) ∈ S
    · exact ⟨1, 2, by decide, by decide, by decide, by simp [h1, h2]⟩
    · exact ⟨1, 2, by decide, by decide, by decide, by simp [h1, h2]⟩
    · exact ⟨1, 3, by decide, by decide, by decide, by simp [h1, h3]⟩
    · exact ⟨2, 3, by decide, by decide, by decide, by simp [h2, h3]⟩
    · exact ⟨2, 3, by decide, by decide, by decide, by simp [h2, h3]⟩
    · exact ⟨1, 3, by decide, by decide, by decide, by simp [h1, h3]⟩
    · exact ⟨1, 2, by decide, by decide, by decide, by simp [h1, h2]⟩
    · exact ⟨1, 2, by decide, by decide, by decide, by simp [h1, h2]⟩
  obtain ⟨a, b, ha, hb, hab, hmem⟩ := hex
  let ea : (starGraph (0 : Fin 4)).edgeSet := ⟨s(0, a), starGraph_center_adj ha.symm⟩
  let eb : (starGraph (0 : Fin 4)).edgeSet := ⟨s(0, b), starGraph_center_adj hb.symm⟩
  have hene : ea ≠ eb := fun h ↦ hab (by
    have hval := congrArg Subtype.val h
    simp only [ea, eb, Sym2.eq_iff] at hval
    rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact (hb h1.symm).elim)
  apply hS.2 hene
  let φ : starGraph (0 : Fin 4) ≃g starGraph (0 : Fin 4) := starGraphSwapIso ha hb
  have hS_map : S.map φ.toEquiv.toEmbedding = S := by
    simpa [φ, starGraphSwapIso] using finset_map_swap_eq hmem
  have he_map : ea.1.map φ = eb.1 := by
    simp [ea, eb, φ, starGraphSwapIso, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
  calc
    edgeDistMultiset (starGraph (0 : Fin 4)) S ea.1
      = edgeDistMultiset (starGraph (0 : Fin 4)) (S.map φ.toEquiv.toEmbedding) (ea.1.map φ) :=
        (Iso.edgeDistMultiset_map φ S ea.1).symm
    _ = edgeDistMultiset (starGraph (0 : Fin 4)) S eb.1 := by rw [hS_map, he_map]

end Witnesses

end PaperLib.SimpleGraph
