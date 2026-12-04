module

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.ModEq

import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FinCases

/-!
# Modular Edge Colorings and the Mod-$k$ Chromatic Index

This module develops modular edge colorings of simple graphs (`SimpleGraph V`), `$0_k$-graphs`
(graphs whose vertex degrees are all divisible by `k`), and the mod-$k$ chromatic index
`SimpleGraph.modChromaticIndex`, built on `SimpleGraph.EdgeLabeling`,
`PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring`, and
`PaperLib.Combinatorics.EdgeColoring.Vizing`:

1. **`$0_k$-graphs` (`SimpleGraph.IsZeroModGraph`)**: graphs in which every vertex has finite
   neighborhood cardinality divisible by `k`, with degree, congruence, isomorphism, and disjoint
   union API.
2. **Modular edge colorings (`SimpleGraph.EdgeLabeling.IsModularEdgeColoring`)**: edge labelings
   `C : G.EdgeLabeling K` in which every positive monochromatic degree in `C.labelGraph c` is
   congruent to `1 [MOD k]`, together with proper-coloring and injective-labeling bridges,
   relabeling and isomorphism invariance, and the fundamental congruence
   `G.degree v ≡ C.colorDegree v [MOD k]`.
3. **Modular colorability and mod-$k$ chromatic index (`SimpleGraph.IsModularColorable`,
   `SimpleGraph.modChromaticIndex`)**: the `ℕ∞`-valued infimum of palette sizes of `k`-modular
   edge colorings, with monotonicity, threshold characterizations, finiteness on finite graphs
   (`modChromaticIndex G k ≤ G.edgeSet.ncard`), Vizing/line-graph upper bound
   `G.modChromaticIndex k ≤ G.lineGraph.chromaticNumber`, and the local lower bound
   `(k : ℕ∞) ≤ G.modChromaticIndex k` for nonempty `$0_k$-graphs`.
4. **Vertex-partition degree-sum identities**: relating vertex-part degree sums in a finite
   graph to the bipartite cut `G.between X Y` and induced subgraphs `G.induce X`, `G.induce Y`.
5. **`[Nontrivial]` separation witnesses**: exact evaluation
   `(⊤ : SimpleGraph (Fin 3)).modChromaticIndex 2 = 3` on the `$0_2$-graph` $K_3$ and
   `(starGraph (0 : Fin 4)).modChromaticIndex 2 = 1 < 3` on $K_{1,3}$.

## Main declarations

- `SimpleGraph.IsZeroModGraph`, `SimpleGraph.isZeroModGraph_iff`,
  `SimpleGraph.isZeroModGraph_iff_forall_degree`, `SimpleGraph.Iso.isZeroModGraph_iff`,
  `SimpleGraph.IsZeroModGraph.sup_of_disjoint`
- `SimpleGraph.EdgeLabeling.IsModularEdgeColoring`,
  `SimpleGraph.EdgeLabeling.isModularEdgeColoring_iff`,
  `SimpleGraph.EdgeLabeling.isModularEdgeColoring_iff_forall_degree`,
  `SimpleGraph.IsProperEdgeColoring.isModularEdgeColoring`,
  `SimpleGraph.EdgeLabeling.sum_ncard_neighborSet_labelGraph_eq_degree`,
  `SimpleGraph.EdgeLabeling.sum_degree_labelGraph_eq_degree`,
  `SimpleGraph.EdgeLabeling.IsModularEdgeColoring.degree_modEq_colorDegree`,
  `SimpleGraph.EdgeLabeling.IsModularEdgeColoring.le_colorDegree_of_isZeroModGraph`
- `SimpleGraph.IsModularColorable`, `SimpleGraph.IsModularColorable.mono`,
  `SimpleGraph.isModularColorable_zero_iff`, `SimpleGraph.isModularColorable_ncard_edgeSet`,
  `SimpleGraph.modChromaticIndex`, `SimpleGraph.modChromaticIndex_le_iff_isModularColorable`,
  `SimpleGraph.modChromaticIndex_eq_zero_iff`, `SimpleGraph.modChromaticIndex_ne_top_of_finite`,
  `SimpleGraph.modChromaticIndex_le_chromaticNumber_lineGraph`,
  `SimpleGraph.le_modChromaticIndex_of_isZeroModGraph`
- `SimpleGraph.sum_degree_eq_card_edgeFinset_between_add_two_mul_induce`,
  `SimpleGraph.sum_degree_sub_sum_degree_eq_two_mul_induce`
- `SimpleGraph.isZeroModGraph_top_fin_three_two`,
  `SimpleGraph.not_isModularColorable_top_fin_three_two_two`,
  `SimpleGraph.modChromaticIndex_top_fin_three_two`,
  `SimpleGraph.modChromaticIndex_starGraph_fin_four_two`
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Zero-Mod-$k$ Graphs -/

section ZeroModGraph

variable {V W : Type*} {G : SimpleGraph V} {k : ℕ}

/-- A simple graph `G` is a **`$0_k$-graph`** (`IsZeroModGraph G k`) if every vertex has a finite
neighborhood whose cardinality is divisible by `k`. -/
def IsZeroModGraph (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v : V, (G.neighborSet v).Finite ∧ k ∣ (G.neighborSet v).ncard

/-- Definitional expansion of `SimpleGraph.IsZeroModGraph`. -/
lemma isZeroModGraph_def (G : SimpleGraph V) (k : ℕ) :
    G.IsZeroModGraph k = ∀ v : V, (G.neighborSet v).Finite ∧ k ∣ (G.neighborSet v).ncard :=
  rfl

/-- Logical characterization of `SimpleGraph.IsZeroModGraph`. -/
@[grind =]
theorem isZeroModGraph_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsZeroModGraph k ↔ ∀ v : V, (G.neighborSet v).Finite ∧ k ∣ (G.neighborSet v).ncard :=
  Iff.rfl

/-- For a locally finite graph, `G.IsZeroModGraph k` iff `k ∣ G.degree v` at every vertex. -/
theorem isZeroModGraph_iff_forall_degree [G.LocallyFinite] :
    G.IsZeroModGraph k ↔ ∀ v : V, k ∣ G.degree v := by
  refine forall_congr' fun v ↦ ?_
  simp [Set.toFinite, SimpleGraph.ncard_neighborSet]

/-- For a locally finite graph, `G.IsZeroModGraph k` iff `G.degree v ≡ 0 [MOD k]` for all `v`. -/
theorem isZeroModGraph_iff_forall_modEq_zero [G.LocallyFinite] :
    G.IsZeroModGraph k ↔ ∀ v : V, G.degree v ≡ 0 [MOD k] := by
  rw [isZeroModGraph_iff_forall_degree]
  exact forall_congr' fun _ ↦ Nat.modEq_zero_iff_dvd.symm

/-- Every vertex degree in a locally finite `$0_k$-graph` is divisible by `k`. -/
theorem IsZeroModGraph.degree_dvd [G.LocallyFinite] (h : G.IsZeroModGraph k) (v : V) :
    k ∣ G.degree v :=
  (isZeroModGraph_iff_forall_degree.mp h) v

/-- Every vertex degree in a locally finite `$0_k$-graph` satisfies `G.degree v ≡ 0 [MOD k]`. -/
theorem IsZeroModGraph.modEq_zero [G.LocallyFinite] (h : G.IsZeroModGraph k) (v : V) :
    G.degree v ≡ 0 [MOD k] :=
  Nat.modEq_zero_iff_dvd.mpr (h.degree_dvd v)

/-- The edgeless graph `⊥` is a `$0_k$-graph` for every `k : ℕ`. -/
@[simp]
theorem isZeroModGraph_bot (V : Type*) (k : ℕ) : (⊥ : SimpleGraph V).IsZeroModGraph k := by
  intro v
  simp

/-- Every locally finite graph is a `$0_1$-graph`. -/
@[simp]
theorem isZeroModGraph_one (G : SimpleGraph V) [G.LocallyFinite] : G.IsZeroModGraph 1 :=
  isZeroModGraph_iff_forall_degree.mpr fun _ ↦ one_dvd _

/-- Graph isomorphisms preserve and reflect `IsZeroModGraph`. -/
theorem Iso.isZeroModGraph_iff {G' : SimpleGraph W} (e : G ≃g G') (k : ℕ) :
    G.IsZeroModGraph k ↔ G'.IsZeroModGraph k := by
  have himg : ∀ v : V, e '' G.neighborSet v = G'.neighborSet (e v) := by
    intro v
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact e.map_rel_iff.mpr hu
    · intro hw
      refine ⟨e.symm w, e.map_rel_iff.mp ?_, e.apply_symm_apply w⟩
      simpa using hw
  constructor
  · intro h w
    obtain ⟨v, rfl⟩ := e.surjective w
    obtain ⟨hfin, hdvd⟩ := h v
    refine ⟨(himg v) ▸ hfin.image e, ?_⟩
    rw [← himg v, Set.ncard_image_of_injective _ e.injective]
    exact hdvd
  · intro h v
    obtain ⟨hfin, hdvd⟩ := h (e v)
    rw [← himg v] at hfin hdvd
    exact ⟨Set.Finite.of_finite_image hfin e.injective.injOn,
      by rwa [Set.ncard_image_of_injective _ e.injective] at hdvd⟩

/-- The edge-disjoint union of two `$0_k$-graphs` is a `$0_k$-graph`. -/
theorem IsZeroModGraph.sup_of_disjoint {G₁ G₂ : SimpleGraph V} (hdisj : Disjoint G₁ G₂)
    (h₁ : G₁.IsZeroModGraph k) (h₂ : G₂.IsZeroModGraph k) :
    (G₁ ⊔ G₂).IsZeroModGraph k := by
  intro v
  have hdisj_v : Disjoint (G₁.neighborSet v) (G₂.neighborSet v) := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    have hinf : (G₁ ⊓ G₂).Adj v w := ⟨hw1, hw2⟩
    rw [disjoint_iff.mp hdisj] at hinf
    exact hinf
  have hunion : (G₁ ⊔ G₂).neighborSet v = G₁.neighborSet v ∪ G₂.neighborSet v := by
    ext w
    simp [mem_neighborSet]
  rw [hunion, Set.ncard_union_eq hdisj_v (h₁ v).1 (h₂ v).1]
  exact ⟨(h₁ v).1.union (h₂ v).1, Nat.dvd_add (h₁ v).2 (h₂ v).2⟩

end ZeroModGraph

/-! ### 2. Modular Edge Colorings and Color-Degree Congruence -/

namespace EdgeLabeling

section ModularEdgeColoring

variable {V W K K' : Type*} {G : SimpleGraph V} {k : ℕ}

/-- An edge labeling `C : G.EdgeLabeling K` is a **`k`-modular edge coloring** if every vertex
has finite color degree in each monochromatic subgraph `C.labelGraph c`, and every positive
monochromatic degree is congruent to `1` modulo `k`. -/
def IsModularEdgeColoring (C : G.EdgeLabeling K) (k : ℕ) : Prop :=
  ∀ (c : K) (v : V), ((C.labelGraph c).neighborSet v).Finite ∧
    (0 < ((C.labelGraph c).neighborSet v).ncard →
      ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k])

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsModularEdgeColoring`. -/
lemma isModularEdgeColoring_def (C : G.EdgeLabeling K) (k : ℕ) :
    C.IsModularEdgeColoring k =
      (∀ (c : K) (v : V), ((C.labelGraph c).neighborSet v).Finite ∧
        (0 < ((C.labelGraph c).neighborSet v).ncard →
          ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k])) :=
  rfl

/-- Logical characterization of `SimpleGraph.EdgeLabeling.IsModularEdgeColoring`. -/
@[grind =]
theorem isModularEdgeColoring_iff {C : G.EdgeLabeling K} {k : ℕ} :
    C.IsModularEdgeColoring k ↔
      ∀ (c : K) (v : V), ((C.labelGraph c).neighborSet v).Finite ∧
        (0 < ((C.labelGraph c).neighborSet v).ncard →
          ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k]) :=
  Iff.rfl

/-- In a `k`-modular edge coloring, every positive monochromatic degree `(C.labelGraph c).degree v`
is congruent to `1` modulo `k`. -/
theorem IsModularEdgeColoring.degree_modEq_one {C : G.EdgeLabeling K} {k : ℕ}
    (hC : C.IsModularEdgeColoring k) (c : K) (v : V) [Fintype ((C.labelGraph c).neighborSet v)]
    (hpos : 0 < (C.labelGraph c).degree v) : (C.labelGraph c).degree v ≡ 1 [MOD k] := by
  have h := (hC c v).2
  rw [SimpleGraph.ncard_neighborSet] at h
  exact h hpos

/-- On a finite graph with decidable adjacency and palette equality, `C.IsModularEdgeColoring k`
iff every positive monochromatic degree `(C.labelGraph c).degree v` satisfies `≡ 1 [MOD k]`. -/
theorem isModularEdgeColoring_iff_forall_degree [Fintype V] [DecidableRel G.Adj] [DecidableEq K]
    {C : G.EdgeLabeling K} {k : ℕ} :
    C.IsModularEdgeColoring k ↔
      ∀ (c : K) (v : V), 0 < (C.labelGraph c).degree v →
        (C.labelGraph c).degree v ≡ 1 [MOD k] := by
  refine ⟨fun hC c v ↦ hC.degree_modEq_one c v, fun h c v ↦ ?_⟩
  refine ⟨Set.toFinite _, ?_⟩
  rw [SimpleGraph.ncard_neighborSet]
  exact h c v

/-- Every edge labeling of the edgeless graph `⊥` is a `k`-modular edge coloring. -/
@[simp]
theorem isModularEdgeColoring_bot (C : (⊥ : SimpleGraph V).EdgeLabeling K) (k : ℕ) :
    C.IsModularEdgeColoring k := by
  intro c v
  have hemp : (C.labelGraph c).neighborSet v = ∅ := by
    ext u
    simp [EdgeLabeling.labelGraph_adj]
  simp [hemp]

/-- Every edge labeling on a locally finite graph is `1`-modular. -/
theorem isModularEdgeColoring_one (C : G.EdgeLabeling K) [G.LocallyFinite] :
    C.IsModularEdgeColoring 1 := by
  intro c v
  exact ⟨(Set.toFinite (G.neighborSet v)).subset (SimpleGraph.neighborSet_mono C.labelGraph_le v),
    fun _ ↦ Nat.modEq_one⟩

/-- Post-composing a `k`-modular edge coloring with an injective color map yields a `k`-modular
edge coloring. -/
theorem IsModularEdgeColoring.compRight_of_injective {C : G.EdgeLabeling K} {k : ℕ}
    (hC : C.IsModularEdgeColoring k) {f : K → K'} (hf : Function.Injective f) :
    (C.compRight f).IsModularEdgeColoring k := by
  intro c' v
  by_cases hc : ∃ c : K, f c = c'
  · obtain ⟨c, rfl⟩ := hc
    have hgraph : (C.compRight f).labelGraph (f c) = C.labelGraph c := by
      ext x y
      simp [EdgeLabeling.labelGraph_adj, hf.eq_iff]
    rw [hgraph]
    exact hC c v
  · have hemp : ((C.compRight f).labelGraph c').neighborSet v = ∅ := by
      ext u
      simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, compRight_apply,
        Set.mem_empty_iff_false, iff_false, not_exists]
      intro h hadj
      exact hc ⟨C ⟨s(v, u), h⟩, hadj⟩
    simp [hemp]

/-- Post-composing with an injective color map preserves and reflects `IsModularEdgeColoring`. -/
@[simp]
theorem isModularEdgeColoring_compRight_iff_of_injective {C : G.EdgeLabeling K} {k : ℕ}
    {f : K → K'} (hf : Function.Injective f) :
    (C.compRight f).IsModularEdgeColoring k ↔ C.IsModularEdgeColoring k := by
  refine ⟨fun h c v ↦ ?_, fun h ↦ h.compRight_of_injective hf⟩
  have hgraph : (C.compRight f).labelGraph (f c) = C.labelGraph c := by
    ext x y
    simp [EdgeLabeling.labelGraph_adj, hf.eq_iff]
  simpa [hgraph] using h (f c) v

private lemma labelGraph_pullback_neighborSet_eq_image {G' : SimpleGraph W}
    (e : G ≃g G') (C : G'.EdgeLabeling K) (c : K) (v : V) :
    e '' ((C.pullback e.toHom).labelGraph c).neighborSet v =
      (C.labelGraph c).neighborSet (e v) := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_neighborSet, EdgeLabeling.labelGraph_adj] at hu ⊢
    obtain ⟨huv, hcol⟩ := hu
    exact ⟨e.map_rel_iff.mpr huv, hcol⟩
  · intro hw
    rw [mem_neighborSet, EdgeLabeling.labelGraph_adj] at hw
    obtain ⟨hw', hcol⟩ := hw
    have huv : G.Adj v (e.symm w) := e.map_rel_iff.mp (by simpa using hw')
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [mem_neighborSet, EdgeLabeling.labelGraph_adj]
    refine ⟨huv, ?_⟩
    change C ⟨s(e v, e (e.symm w)), e.map_rel_iff.mpr huv⟩ = c
    simpa [e.apply_symm_apply w] using hcol

/-- Graph isomorphisms preserve and reflect `IsModularEdgeColoring` under pullback. -/
theorem Iso.isModularEdgeColoring_pullback_iff {G' : SimpleGraph W} (e : G ≃g G')
    (C : G'.EdgeLabeling K) (k : ℕ) :
    (C.pullback e.toHom).IsModularEdgeColoring k ↔ C.IsModularEdgeColoring k := by
  constructor
  · intro h c w
    obtain ⟨v, rfl⟩ := e.surjective w
    obtain ⟨hfin, hmod⟩ := h c v
    have himg := labelGraph_pullback_neighborSet_eq_image e C c v
    refine ⟨himg ▸ hfin.image e, ?_⟩
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
    exact hmod
  · intro h c v
    obtain ⟨hfin, hmod⟩ := h c (e v)
    have himg := labelGraph_pullback_neighborSet_eq_image e C c v
    rw [← himg] at hfin hmod
    exact ⟨Set.Finite.of_finite_image hfin e.injective.injOn,
      by rwa [Set.ncard_image_of_injective _ e.injective] at hmod⟩

/-- Every proper edge coloring is a `k`-modular edge coloring for every `k : ℕ`. -/
theorem _root_.SimpleGraph.IsProperEdgeColoring.isModularEdgeColoring {C : G.EdgeLabeling K}
    (hC : G.IsProperEdgeColoring C) (k : ℕ) : C.IsModularEdgeColoring k := by
  intro c v
  have hsub : ((C.labelGraph c).neighborSet v).Subsingleton := by
    intro w₁ hw₁ w₂ hw₂
    rw [mem_neighborSet, EdgeLabeling.labelGraph_adj] at hw₁ hw₂
    exact (isProperEdgeColoring_iff_forall_adj.mp hC) v w₁ w₂ hw₁.1 hw₂.1
      (hw₁.2.trans hw₂.2.symm)
  have : Finite ↑((C.labelGraph c).neighborSet v) := hsub.finite.to_subtype
  refine ⟨hsub.finite, fun hpos ↦ ?_⟩
  have hle : ((C.labelGraph c).neighborSet v).ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr hsub
  have h1 : ((C.labelGraph c).neighborSet v).ncard = 1 := by omega
  simp [h1, Nat.ModEq.refl]

/-- Any injective edge labeling is a `k`-modular edge coloring for every `k : ℕ`. -/
theorem isModularEdgeColoring_of_injective {C : G.EdgeLabeling K}
    (hC : Function.Injective C) (k : ℕ) : C.IsModularEdgeColoring k := by
  have hprop : G.IsProperEdgeColoring C := by
    intro e₁ e₂ hadj heq
    exact hadj.ne (hC heq)
  exact hprop.isModularEdgeColoring k

end ModularEdgeColoring

section Congruence

variable {V K : Type*} {G : SimpleGraph V}

/-- The monochromatic neighborhoods `(C.labelGraph c).neighborSet v` partition `G.neighborSet v`. -/
lemma iUnion_neighborSet_labelGraph (C : G.EdgeLabeling K) (v : V) :
    (⋃ c : K, (C.labelGraph c).neighborSet v) = G.neighborSet v := by
  ext u
  simp only [Set.mem_iUnion, mem_neighborSet, EdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨C ⟨s(v, u), h⟩, h, rfl⟩⟩

/-- Distinct colors yield disjoint monochromatic neighborhoods at every vertex. -/
lemma pairwiseDisjoint_neighborSet_labelGraph (C : G.EdgeLabeling K) (v : V) :
    Pairwise fun c₁ c₂ : K ↦
      Disjoint ((C.labelGraph c₁).neighborSet v) ((C.labelGraph c₂).neighborSet v) := by
  intro c₁ c₂ hne
  rw [Set.disjoint_left]
  intro u h1 h2
  rw [mem_neighborSet, EdgeLabeling.labelGraph_adj] at h1 h2
  exact hne (h1.2.symm.trans h2.2)

private lemma sum_ncard_neighborSet_incidentColorSet_eq_degree [G.LocallyFinite]
    (C : G.EdgeLabeling K) (v : V) :
    ∑ c ∈ (C.finite_incidentColorSet v).toFinset, ((C.labelGraph c).neighborSet v).ncard =
      G.degree v := by
  classical
  let S : Finset K := (C.finite_incidentColorSet v).toFinset
  have hfin : ∀ c : K, ((C.labelGraph c).neighborSet v).Finite := fun c ↦
    (Set.toFinite (G.neighborSet v)).subset (SimpleGraph.neighborSet_mono C.labelGraph_le v)
  have hsub : ∀ c : K, ((C.labelGraph c).neighborSet v).ncard =
      ((hfin c).toFinset : Finset V).card := fun c ↦ by
    rw [← Set.ncard_coe_finset, (hfin c).coe_toFinset]
  have hpart : G.neighborFinset v = S.biUnion fun c ↦ (hfin c).toFinset := by
    ext u
    simp only [mem_neighborFinset, Finset.mem_biUnion, Set.Finite.mem_toFinset,
      mem_neighborSet, EdgeLabeling.labelGraph_adj, S]
    constructor
    · intro huv
      exact ⟨C.get v u huv, C.mem_incidentColorSet_of_adj huv, huv, rfl⟩
    · rintro ⟨_, _, huv, _⟩
      exact huv
  have hdisj : (S : Set K).PairwiseDisjoint fun c ↦ (hfin c).toFinset := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u h1 h2
    rw [Set.Finite.mem_toFinset] at h1 h2
    exact (Set.disjoint_left.mp (C.pairwiseDisjoint_neighborSet_labelGraph v hne)) h1 h2
  calc ∑ c ∈ S, ((C.labelGraph c).neighborSet v).ncard
      = ∑ c ∈ S, ((hfin c).toFinset : Finset V).card := Finset.sum_congr rfl fun c _ ↦ hsub c
    _ = (S.biUnion fun c ↦ (hfin c).toFinset).card := (Finset.card_biUnion hdisj).symm
    _ = (G.neighborFinset v).card := by rw [← hpart]
    _ = G.degree v := G.card_neighborFinset_eq_degree v

/-- In a locally finite graph with a finite color palette, the sum of monochromatic neighborhood
cardinalities at `v` equals `G.degree v`. -/
theorem sum_ncard_neighborSet_labelGraph_eq_degree [G.LocallyFinite] [Fintype K]
    (C : G.EdgeLabeling K) (v : V) :
    ∑ c : K, ((C.labelGraph c).neighborSet v).ncard = G.degree v := by
  classical
  let S : Finset K := (C.finite_incidentColorSet v).toFinset
  have hzero : ∀ c ∈ Finset.univ, c ∉ S → ((C.labelGraph c).neighborSet v).ncard = 0 := by
    intro c _ hcS
    rw [Set.Finite.mem_toFinset, EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj,
      not_exists] at hcS
    have hemp : (C.labelGraph c).neighborSet v = ∅ := by
      ext u
      simp [hcS u]
    simp [hemp]
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  exact C.sum_ncard_neighborSet_incidentColorSet_eq_degree v

/-- Decidable-degree form of `EdgeLabeling.sum_ncard_neighborSet_labelGraph_eq_degree`. -/
theorem sum_degree_labelGraph_eq_degree [Fintype V] [DecidableRel G.Adj] [Fintype K] [DecidableEq K]
    (C : G.EdgeLabeling K) (v : V) :
    ∑ c : K, (C.labelGraph c).degree v = G.degree v := by
  simpa [SimpleGraph.ncard_neighborSet] using C.sum_ncard_neighborSet_labelGraph_eq_degree v

private lemma sum_modEq_card_of_forall_modEq {ι : Type*} (s : Finset ι) {f : ι → ℕ} {k : ℕ}
    (hf : ∀ x ∈ s, f x ≡ 1 [MOD k]) : ∑ x ∈ s, f x ≡ s.card [MOD k] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_comm s.card 1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- **Color-degree congruence**: in a `k`-modular edge coloring of a locally finite graph, the
graph degree of every vertex `v` is congruent modulo `k` to the number `C.colorDegree v` of
colors appearing at `v`. -/
theorem IsModularEdgeColoring.degree_modEq_colorDegree [G.LocallyFinite]
    {C : G.EdgeLabeling K} {k : ℕ} (hC : C.IsModularEdgeColoring k) (v : V) :
    G.degree v ≡ C.colorDegree v [MOD k] := by
  rw [← C.sum_ncard_neighborSet_incidentColorSet_eq_degree v]
  let S : Finset K := (C.finite_incidentColorSet v).toFinset
  have hmod : ∑ c ∈ S, ((C.labelGraph c).neighborSet v).ncard ≡ S.card [MOD k] := by
    refine sum_modEq_card_of_forall_modEq S fun c hc ↦ ?_
    have hc_inc : c ∈ C.incidentColorSet v := (C.finite_incidentColorSet v).mem_toFinset.mp hc
    obtain ⟨u, hu⟩ := EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj.mp hc_inc
    exact (hC c v).2 ((Set.ncard_pos (hC c v).1).mpr ⟨u, hu⟩)
  have hS_card : S.card = C.colorDegree v := by
    rw [EdgeLabeling.colorDegree_def, ← Set.ncard_coe_finset S,
      (C.finite_incidentColorSet v).coe_toFinset]
  rwa [hS_card] at hmod

/-- In a `k`-modular edge coloring of a locally finite `$0_k$-graph`, `k` divides `C.colorDegree v`
at every vertex `v`. -/
theorem IsModularEdgeColoring.dvd_colorDegree_of_isZeroModGraph [G.LocallyFinite]
    {C : G.EdgeLabeling K} {k : ℕ} (hC : C.IsModularEdgeColoring k) (hG : G.IsZeroModGraph k)
    (v : V) : k ∣ C.colorDegree v :=
  Nat.modEq_zero_iff_dvd.mp ((hC.degree_modEq_colorDegree v).symm.trans (hG.modEq_zero v))

/-- In a `k`-modular edge coloring (`0 < k`) of a locally finite `$0_k$-graph`, every nonisolated
vertex sees at least `k` distinct colors (`k ≤ C.colorDegree v`). -/
theorem IsModularEdgeColoring.le_colorDegree_of_isZeroModGraph [G.LocallyFinite]
    {C : G.EdgeLabeling K} {k : ℕ} (hC : C.IsModularEdgeColoring k) (hG : G.IsZeroModGraph k)
    {v : V} (hv : 0 < G.degree v) : k ≤ C.colorDegree v := by
  have hdvd : k ∣ C.colorDegree v := hC.dvd_colorDegree_of_isZeroModGraph hG v
  have hpos : 0 < C.colorDegree v := by
    have hne : (G.neighborSet v).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h0 : G.degree v = 0 := by rw [← SimpleGraph.ncard_neighborSet, hemp, Set.ncard_empty]
      omega
    obtain ⟨u, hu⟩ := hne
    exact (Set.ncard_pos (C.finite_incidentColorSet v)).mpr ⟨_, C.mem_incidentColorSet_of_adj hu⟩
  exact Nat.le_of_dvd hpos hdvd

end Congruence

end EdgeLabeling

/-! ### 3. Modular Colorability and the Mod-$k$ Chromatic Index -/

section ModChromaticIndex

variable {V W : Type*} {G : SimpleGraph V} {k : ℕ}

/-- A simple graph `G` is **`(k, q)`-modularly edge-colorable** if it admits a `k`-modular edge
coloring with palette `Fin q`. -/
def IsModularColorable (G : SimpleGraph V) (k q : ℕ) : Prop :=
  ∃ C : G.EdgeLabeling (Fin q), C.IsModularEdgeColoring k

/-- Definitional expansion of `SimpleGraph.IsModularColorable`. -/
lemma isModularColorable_def (G : SimpleGraph V) (k q : ℕ) :
    G.IsModularColorable k q = ∃ C : G.EdgeLabeling (Fin q), C.IsModularEdgeColoring k :=
  rfl

/-- Logical characterization of `SimpleGraph.IsModularColorable`. -/
@[grind =]
theorem isModularColorable_iff {G : SimpleGraph V} {k q : ℕ} :
    G.IsModularColorable k q ↔ ∃ C : G.EdgeLabeling (Fin q), C.IsModularEdgeColoring k :=
  Iff.rfl

/-- Increasing the color budget preserves `IsModularColorable`. -/
theorem IsModularColorable.mono {q q' : ℕ} (hqq' : q ≤ q') (h : G.IsModularColorable k q) :
    G.IsModularColorable k q' :=
  let ⟨C, hC⟩ := h
  ⟨C.compRight (Fin.castLE hqq'), hC.compRight_of_injective (Fin.castLE_injective hqq')⟩

/-- Any `k`-modular edge coloring with a finite palette `K` yields `(k, Fintype.card K)`-modular
colorability. -/
theorem EdgeLabeling.IsModularEdgeColoring.isModularColorable {K : Type*} [Fintype K]
    {C : G.EdgeLabeling K} (hC : C.IsModularEdgeColoring k) :
    G.IsModularColorable k (Fintype.card K) :=
  ⟨C.compRight (Fintype.equivFin K), hC.compRight_of_injective (Fintype.equivFin K).injective⟩

/-- A graph is `(k, 0)`-modularly colorable if and only if it is edgeless (`G = ⊥`). -/
@[simp]
theorem isModularColorable_zero_iff : G.IsModularColorable k 0 ↔ G = ⊥ := by
  refine ⟨fun ⟨C, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · ext u v
    simp only [bot_adj, iff_false]
    intro huv
    exact Fin.elim0 (C ⟨s(u, v), huv⟩)
  · subst h
    have hempty : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun e ↦ by simpa using e.2⟩
    exact ⟨fun e ↦ isEmptyElim e, EdgeLabeling.isModularEdgeColoring_bot _ k⟩

/-- Every proper edge coloring with `Fin q` induces `(k, q)`-modular colorability. -/
theorem isModularColorable_of_isProperEdgeColoring {q : ℕ} {C : G.EdgeLabeling (Fin q)}
    (hC : G.IsProperEdgeColoring C) (k : ℕ) : G.IsModularColorable k q :=
  ⟨C, hC.isModularEdgeColoring k⟩

/-- Every proper `q`-edge-colorable graph (`G.lineGraph.Colorable q`) is `(k, q)`-modularly
colorable for every `k : ℕ`. -/
theorem _root_.SimpleGraph.Colorable.isModularColorable {q : ℕ} (h : G.lineGraph.Colorable q)
    (k : ℕ) : G.IsModularColorable k q := by
  obtain ⟨C, hC⟩ := (colorable_lineGraph_iff_exists_isProperEdgeColoring (G := G) (k := q)).mp h
  exact ⟨C, hC.isModularEdgeColoring k⟩

/-- Any finite graph is `(k, G.edgeSet.ncard)`-modularly colorable (by assigning distinct colors to
all edges). -/
theorem isModularColorable_ncard_edgeSet [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.IsModularColorable k G.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have heq : Fintype.card G.edgeSet = G.edgeSet.ncard := by
    rw [card_edgeSet, ← coe_edgeFinset, Set.ncard_coe_finset]
  let e : G.edgeSet ≃ Fin G.edgeSet.ncard := Fintype.equivFinOfCardEq heq
  exact ⟨(e : G.edgeSet → Fin G.edgeSet.ncard),
    EdgeLabeling.isModularEdgeColoring_of_injective e.injective k⟩

/-- Graph isomorphisms preserve `IsModularColorable`. -/
theorem Iso.isModularColorable_iff {G' : SimpleGraph W} (e : G ≃g G') (k q : ℕ) :
    G.IsModularColorable k q ↔ G'.IsModularColorable k q :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C.pullback e.symm.toHom,
    (EdgeLabeling.Iso.isModularEdgeColoring_pullback_iff e.symm C k).mpr hC⟩,
   fun ⟨C', hC'⟩ ↦ ⟨C'.pullback e.toHom,
    (EdgeLabeling.Iso.isModularEdgeColoring_pullback_iff e C' k).mpr hC'⟩⟩

/-- The **mod-$k$ chromatic index** $\chi_k'(G) \in \mathbb{N} \cup \{\infty\}$ of a simple graph
`G`, defined as the infimum of all `q : ℕ` such that `G` admits a `k`-modular edge coloring with
`q` colors. -/
noncomputable def modChromaticIndex (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  ⨅ q ∈ Set.ofPred (G.IsModularColorable k), (q : ℕ∞)

/-- Definitional expansion of `SimpleGraph.modChromaticIndex`. -/
lemma modChromaticIndex_def (G : SimpleGraph V) (k : ℕ) :
    G.modChromaticIndex k = ⨅ q ∈ Set.ofPred (G.IsModularColorable k), (q : ℕ∞) :=
  rfl

/-- Characterization of `G.modChromaticIndex k = sInf {q | G.IsModularColorable k q}` whenever `G`
is `(k, q)`-modularly colorable for some `q`. -/
theorem IsModularColorable.modChromaticIndex_eq_sInf {q : ℕ} (hq : G.IsModularColorable k q) :
    G.modChromaticIndex k = sInf {n : ℕ | G.IsModularColorable k n} := by
  rw [ENat.natCast_sInf ⟨q, hq⟩, modChromaticIndex]

/-- A `(k, q)`-modularly colorable graph satisfies `G.modChromaticIndex k ≤ q`. -/
theorem IsModularColorable.modChromaticIndex_le {q : ℕ} (hq : G.IsModularColorable k q) :
    G.modChromaticIndex k ≤ q := by
  rw [hq.modChromaticIndex_eq_sInf]
  exact Nat.cast_le.mpr (Nat.sInf_le hq)

/-- `G.modChromaticIndex k` is finite iff `G` is `(k, q)`-modularly colorable for some `q`. -/
theorem modChromaticIndex_ne_top_iff_exists :
    G.modChromaticIndex k ≠ ⊤ ↔ ∃ q : ℕ, G.IsModularColorable k q := by
  simp [modChromaticIndex]

/-- Lower-bound characterization of `SimpleGraph.modChromaticIndex`. -/
theorem le_modChromaticIndex_iff {m : ℕ} :
    (m : ℕ∞) ≤ G.modChromaticIndex k ↔ ∀ q : ℕ, G.IsModularColorable k q → m ≤ q := by
  simp [modChromaticIndex]

/-- Upper-bound threshold characterization: `G.modChromaticIndex k ≤ q` iff
`G.IsModularColorable k q`. -/
theorem modChromaticIndex_le_iff_isModularColorable {q : ℕ} :
    G.modChromaticIndex k ≤ q ↔ G.IsModularColorable k q := by
  refine ⟨fun h ↦ ?_, IsModularColorable.modChromaticIndex_le⟩
  have hne : G.modChromaticIndex k ≠ ⊤ := (h.trans_lt (ENat.natCast_lt_top q)).ne
  obtain ⟨m, hm⟩ := modChromaticIndex_ne_top_iff_exists.mp hne
  rw [hm.modChromaticIndex_eq_sInf, Nat.cast_le] at h
  have hmem : G.IsModularColorable k (sInf {n : ℕ | G.IsModularColorable k n}) :=
    Nat.sInf_mem (⟨m, hm⟩ : {n : ℕ | G.IsModularColorable k n}.Nonempty)
  exact hmem.mono h

/-- `G.modChromaticIndex k = q + 1` iff `G` is `(k, q + 1)`-modularly colorable and not
`(k, q)`-modularly colorable. -/
theorem modChromaticIndex_eq_add_one_iff {q : ℕ} :
    G.modChromaticIndex k = q + 1 ↔
      G.IsModularColorable k (q + 1) ∧ ¬ G.IsModularColorable k q := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top q), ← not_le,
    modChromaticIndex_le_iff_isModularColorable, ← Nat.cast_add_one,
    modChromaticIndex_le_iff_isModularColorable]

/-- `G.modChromaticIndex k = 0` iff `G = ⊥`. -/
@[simp]
theorem modChromaticIndex_eq_zero_iff : G.modChromaticIndex k = 0 ↔ G = ⊥ := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, modChromaticIndex_le_iff_isModularColorable,
    isModularColorable_zero_iff]

/-- The edgeless graph has mod-$k$ chromatic index `0`. -/
@[simp]
theorem modChromaticIndex_bot (V : Type*) (k : ℕ) : (⊥ : SimpleGraph V).modChromaticIndex k = 0 :=
  modChromaticIndex_eq_zero_iff.mpr rfl

/-- On any finite graph, `G.modChromaticIndex k ≤ G.edgeSet.ncard`. -/
theorem modChromaticIndex_le_ncard_edgeSet [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.modChromaticIndex k ≤ G.edgeSet.ncard :=
  (G.isModularColorable_ncard_edgeSet k).modChromaticIndex_le

/-- On any finite graph, `G.modChromaticIndex k ≠ ⊤`. -/
theorem modChromaticIndex_ne_top_of_finite [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.modChromaticIndex k ≠ ⊤ :=
  ((G.modChromaticIndex_le_ncard_edgeSet k).trans_lt (ENat.natCast_lt_top _)).ne

/-- On a finite graph, casting `(G.modChromaticIndex k).toNat` back to `ℕ∞` recovers
`G.modChromaticIndex k` without truncation loss. -/
@[simp]
theorem coe_toNat_modChromaticIndex [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ((G.modChromaticIndex k).toNat : ℕ∞) = G.modChromaticIndex k :=
  ENat.natCast_toNat (G.modChromaticIndex_ne_top_of_finite k)

/-- Every finite graph admits an optimal `k`-modular edge coloring using
`(G.modChromaticIndex k).toNat` colors. -/
theorem exists_isModularEdgeColoring_toNat [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.IsModularColorable k (G.modChromaticIndex k).toNat := by
  rw [← modChromaticIndex_le_iff_isModularColorable, G.coe_toNat_modChromaticIndex k]

/-- The mod-$k$ chromatic index is bounded above by the ordinary chromatic index
`G.lineGraph.chromaticNumber`. -/
theorem modChromaticIndex_le_chromaticNumber_lineGraph (G : SimpleGraph V) (k : ℕ) :
    G.modChromaticIndex k ≤ G.lineGraph.chromaticNumber := by
  by_cases htop : G.lineGraph.chromaticNumber = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨q, hq⟩ := chromaticNumber_ne_top_iff_exists.mp htop
    have hq_le : G.lineGraph.chromaticNumber = sInf {n : ℕ | G.lineGraph.Colorable n} :=
      hq.chromaticNumber_eq_sInf
    have hmem : G.lineGraph.Colorable (sInf {n : ℕ | G.lineGraph.Colorable n}) :=
      Nat.sInf_mem (⟨q, hq⟩ : {n : ℕ | G.lineGraph.Colorable n}.Nonempty)
    have hmod : G.IsModularColorable k (sInf {n : ℕ | G.lineGraph.Colorable n}) :=
      hmem.isModularColorable k
    rw [hq_le]
    exact hmod.modChromaticIndex_le

/-- Graph isomorphisms preserve `modChromaticIndex`. -/
theorem Iso.modChromaticIndex_eq {G' : SimpleGraph W} (e : G ≃g G') (k : ℕ) :
    G.modChromaticIndex k = G'.modChromaticIndex k := by
  refine le_antisymm ?_ ?_
  · rw [modChromaticIndex_def]
    refine le_iInf₂ fun q hq ↦ ?_
    exact ((e.isModularColorable_iff k q).mpr hq).modChromaticIndex_le
  · rw [modChromaticIndex_def]
    refine le_iInf₂ fun q hq ↦ ?_
    exact ((e.isModularColorable_iff k q).mp hq).modChromaticIndex_le

/-- **Natural lower bound for `$0_k$-graphs`**: any nonempty finite `$0_k$-graph` (`G ≠ ⊥`)
satisfies `(k : ℕ∞) ≤ G.modChromaticIndex k`. -/
theorem le_modChromaticIndex_of_isZeroModGraph [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsZeroModGraph k) (hne : G ≠ ⊥) :
    (k : ℕ∞) ≤ G.modChromaticIndex k := by
  classical
  have := Fintype.ofFinite V
  rw [le_modChromaticIndex_iff]
  intro q ⟨C, hC⟩
  have hedge : ∃ v w : V, G.Adj v w := by
    by_contra hno
    apply hne
    ext v w
    simpa only [bot_adj, iff_false] using fun h ↦ hno ⟨v, w, h⟩
  obtain ⟨v, w, hvw⟩ := hedge
  have hdeg : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨w, hvw⟩
  calc k ≤ C.colorDegree v := hC.le_colorDegree_of_isZeroModGraph hG hdeg
    _ ≤ Fintype.card (Fin q) := C.colorDegree_le_card v
    _ = q := Fintype.card_fin q

/-- Natural-number form of `SimpleGraph.le_modChromaticIndex_of_isZeroModGraph` for finite
graphs. -/
theorem le_toNat_modChromaticIndex_of_isZeroModGraph [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsZeroModGraph k) (hne : G ≠ ⊥) :
    k ≤ (G.modChromaticIndex k).toNat := by
  rw [← Nat.cast_le (α := ℕ∞), G.coe_toNat_modChromaticIndex k]
  exact le_modChromaticIndex_of_isZeroModGraph hG hne

end ModChromaticIndex

/-! ### 4. Vertex-Partition Degree-Sum Identities -/

section PartitionDegreeSum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Vertex-partition degree-sum identity**: in a finite graph `H` with vertex bipartition
`X ⊔ Y = Finset.univ`, the degree sum over `X` equals the number of edges crossing between `X`
and `Y` plus twice the number of edges inside `H.induce (X : Set V)`. -/
theorem sum_degree_eq_card_edgeFinset_between_add_two_mul_induce (H : SimpleGraph V)
    [DecidableRel H.Adj] (X Y : Finset V) (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) :
    ∑ v ∈ X, H.degree v =
      #(H.between (X : Set V) (Y : Set V)).edgeFinset +
        2 * #(H.induce (X : Set V)).edgeFinset := by
  classical
  have hdeg_split : ∀ v ∈ X,
      H.degree v =
        (H.between (X : Set V) (Y : Set V)).degree v +
          if hv : v ∈ X then (H.induce (X : Set V)).degree ⟨v, hv⟩ else 0 := by
    intro v hvX
    have hvnotY : v ∉ Y := Finset.disjoint_left.mp hdisj hvX
    have heq_btw : (H.between (X : Set V) (Y : Set V)).neighborFinset v =
        H.neighborFinset v ∩ Y := by
      ext w
      simp only [mem_neighborFinset, between_adj, Finset.mem_inter, Finset.mem_coe]
      constructor
      · rintro ⟨hadj, ⟨_, hwY⟩ | ⟨hvY, _⟩⟩
        · exact ⟨hadj, hwY⟩
        · exact absurd hvY hvnotY
      · rintro ⟨hadj, hwY⟩
        exact ⟨hadj, Or.inl ⟨hvX, hwY⟩⟩
    have heq_ind :
        #(H.neighborFinset v ∩ X) = (H.induce (X : Set V)).degree ⟨v, hvX⟩ := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_inter.mp hw).2⟩) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_inter, mem_neighborFinset] at hw
        simpa [mem_neighborFinset] using hw.1
      · intro w₁ _ w₂ _ h
        exact congrArg Subtype.val h
      · rintro ⟨w, hwX⟩ hw
        rw [mem_neighborFinset] at hw
        exact ⟨w, Finset.mem_inter.mpr ⟨(mem_neighborFinset H v w).mpr hw, hwX⟩, rfl⟩
    have hpart : H.neighborFinset v = (H.neighborFinset v ∩ Y) ∪ (H.neighborFinset v ∩ X) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter]
      have hw_mem : w ∈ X ∨ w ∈ Y := by
        simpa [huniv] using Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ w)
      tauto
    have hdisj_v : Disjoint (H.neighborFinset v ∩ Y) (H.neighborFinset v ∩ X) :=
      Finset.disjoint_left.mpr fun w h1 h2 ↦
        Finset.disjoint_right.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    rw [← card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj_v,
      ← heq_btw, card_neighborFinset_eq_degree, heq_ind]
    simp [hvX]
  calc ∑ v ∈ X, H.degree v
      = ∑ v ∈ X, ((H.between (X : Set V) (Y : Set V)).degree v +
          if hv : v ∈ X then (H.induce (X : Set V)).degree ⟨v, hv⟩ else 0) :=
          Finset.sum_congr rfl fun v hv ↦ hdeg_split v hv
    _ = ∑ v ∈ X, (H.between (X : Set V) (Y : Set V)).degree v +
          ∑ v ∈ X, (if hv : v ∈ X then (H.induce (X : Set V)).degree ⟨v, hv⟩ else 0) :=
        Finset.sum_add_distrib
    _ = #(H.between (X : Set V) (Y : Set V)).edgeFinset +
          2 * #(H.induce (X : Set V)).edgeFinset := by
        congr 1
        · exact isBipartiteWith_sum_degrees_eq_card_edges
            (between_isBipartiteWith (Finset.disjoint_coe.mpr hdisj))
        · rw [← (H.induce (X : Set V)).sum_degrees_eq_twice_card_edges]
          symm
          refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ x.2)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
            (fun x _ ↦ by simp)

/-- **Difference of part degree sums**: in a finite graph `H` with vertex partition
`X ⊔ Y = Finset.univ`, the difference of degree sums over `X` and `Y` equals twice the difference
of induced edge counts `e(H[X]) - e(H[Y])`. -/
theorem sum_degree_sub_sum_degree_eq_two_mul_induce (H : SimpleGraph V) [DecidableRel H.Adj]
    (X Y : Finset V) (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) :
    (∑ v ∈ X, (H.degree v : ℤ)) - ∑ v ∈ Y, (H.degree v : ℤ) =
      2 * ((#(H.induce (X : Set V)).edgeFinset : ℤ) -
        #(H.induce (Y : Set V)).edgeFinset) := by
  have hX := sum_degree_eq_card_edgeFinset_between_add_two_mul_induce H X Y hdisj huniv
  have hY := sum_degree_eq_card_edgeFinset_between_add_two_mul_induce H Y X hdisj.symm
    (Finset.union_comm X Y ▸ huniv)
  have hbtw : (H.between (Y : Set V) (X : Set V)).edgeFinset =
      (H.between (X : Set V) (Y : Set V)).edgeFinset := by
    simp [between_comm]
  have hX_z : ∑ v ∈ X, (H.degree v : ℤ) =
      #(H.between (X : Set V) (Y : Set V)).edgeFinset +
        2 * #(H.induce (X : Set V)).edgeFinset := by
    exact_mod_cast hX
  have hY_z : ∑ v ∈ Y, (H.degree v : ℤ) =
      #(H.between (X : Set V) (Y : Set V)).edgeFinset +
        2 * #(H.induce (Y : Set V)).edgeFinset := by
    rw [← hbtw]
    exact_mod_cast hY
  linarith

end PartitionDegreeSum

/-! ### 5. Nontrivial Separation Witnesses -/

section Witnesses

/-- The complete graph $K_3$ on `Fin 3` is a `$0_2$-graph`. -/
theorem isZeroModGraph_top_fin_three_two : (⊤ : SimpleGraph (Fin 3)).IsZeroModGraph 2 := by
  rw [isZeroModGraph_iff_forall_degree]
  intro v
  fin_cases v <;> decide

/-- $K_3$ admits no `2`-modular edge coloring with `2` colors
(`¬ IsModularColorable (⊤ : SimpleGraph (Fin 3)) 2 2`). -/
theorem not_isModularColorable_top_fin_three_two_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsModularColorable 2 2 := by
  rintro ⟨C, hC⟩
  have hno2 : ∀ (c : Fin 2) (v : Fin 3), (C.labelGraph c).degree v ≠ 2 := by
    intro c v hdeg
    have hmod : (C.labelGraph c).degree v ≡ 1 [MOD 2] := hC.degree_modEq_one c v (by omega)
    rw [hdeg] at hmod
    exact absurd hmod (by decide)
  have hdeg_le : ∀ (c : Fin 2) (v : Fin 3), (C.labelGraph c).degree v ≤ 2 := by
    intro c v
    have hsub : (C.labelGraph c).neighborFinset v ⊆
        (⊤ : SimpleGraph (Fin 3)).neighborFinset v := fun w hw ↦ by
      rw [mem_neighborFinset] at hw ⊢
      exact C.labelGraph_le hw
    have hle := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
    have htop : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by fin_cases v <;> decide
    omega
  have hadj01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have hadj02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  have hadj12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  let c01 := C.get 0 1 hadj01
  let c02 := C.get 0 2 hadj02
  let c12 := C.get 1 2 hadj12
  have hpigeon : c01 = c02 ∨ c01 = c12 ∨ c02 = c12 := by omega
  rcases hpigeon with h | h | h
  · have hge : 2 ≤ (C.labelGraph c01).degree 0 := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.one_lt_card.mpr ⟨1, ?_, 2, ?_, by decide⟩
      · rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj]
        exact ⟨hadj01, rfl⟩
      · rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj]
        exact ⟨hadj02, h.symm⟩
    exact hno2 c01 0 (Nat.le_antisymm (hdeg_le c01 0) hge)
  · have hge : 2 ≤ (C.labelGraph c01).degree 1 := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.one_lt_card.mpr ⟨0, ?_, 2, ?_, by decide⟩
      · rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj]
        refine ⟨hadj01.symm, ?_⟩
        change C.get 1 0 hadj01.symm = c01
        exact C.get_comm 0 1 hadj01.symm
      · rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj]
        exact ⟨hadj12, h.symm⟩
    exact hno2 c01 1 (Nat.le_antisymm (hdeg_le c01 1) hge)
  · have hge : 2 ≤ (C.labelGraph c02).degree 2 := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.one_lt_card.mpr ⟨0, ?_, 1, ?_, by decide⟩
      · rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj]
        refine ⟨hadj02.symm, ?_⟩
        change C.get 2 0 hadj02.symm = c02
        exact C.get_comm 0 2 hadj02.symm
      · rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj]
        refine ⟨hadj12.symm, ?_⟩
        change C.get 2 1 hadj12.symm = c02
        exact (C.get_comm 1 2 hadj12.symm).trans h.symm
    exact hno2 c02 2 (Nat.le_antisymm (hdeg_le c02 2) hge)

/-- Exact evaluation `(⊤ : SimpleGraph (Fin 3)).modChromaticIndex 2 = 3`, showing that even on
the smallest nontrivial `$0_2$-graph` $K_3$ the mod-$2$ chromatic index strictly exceeds `2`. -/
theorem modChromaticIndex_top_fin_three_two :
    (⊤ : SimpleGraph (Fin 3)).modChromaticIndex 2 = 3 := by
  change (⊤ : SimpleGraph (Fin 3)).modChromaticIndex 2 = (2 : ℕ) + 1
  rw [modChromaticIndex_eq_add_one_iff]
  refine ⟨?_, not_isModularColorable_top_fin_three_two_two⟩
  have hcard : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
    decide
  have hcol := (⊤ : SimpleGraph (Fin 3)).isModularColorable_ncard_edgeSet 2
  rwa [hcard] at hcol

/-- On the $4$-vertex star $K_{1,3}$ (`starGraph (0 : Fin 4)`), every vertex has odd degree (`3` at
`0` and `1` at the leaves), so a single color suffices:
`modChromaticIndex (starGraph (0 : Fin 4)) 2 = 1`. -/
theorem modChromaticIndex_starGraph_fin_four_two :
    (starGraph (0 : Fin 4)).modChromaticIndex 2 = 1 := by
  change (starGraph (0 : Fin 4)).modChromaticIndex 2 = (0 : ℕ) + 1
  rw [modChromaticIndex_eq_add_one_iff]
  let C : (starGraph (0 : Fin 4)).EdgeLabeling (Fin 1) := fun _ ↦ 0
  refine ⟨⟨C, ?_⟩, ?_⟩
  · rw [EdgeLabeling.isModularEdgeColoring_iff_forall_degree]
    intro c v _
    have hgraph : C.labelGraph c = starGraph (0 : Fin 4) := by
      ext x y
      rw [EdgeLabeling.labelGraph_adj]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Subsingleton.elim _ _⟩⟩
    have hdeg : (C.labelGraph c).degree v = (starGraph (0 : Fin 4)).degree v := by
      simp only [← SimpleGraph.ncard_neighborSet, hgraph]
    rw [hdeg]
    fin_cases v <;> decide
  · rw [isModularColorable_zero_iff]
    intro hbot
    have hadj : (starGraph (0 : Fin 4)).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj

end Witnesses

end SimpleGraph
