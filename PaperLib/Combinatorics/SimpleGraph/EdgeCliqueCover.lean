module

public import PaperLib.Combinatorics.SimpleGraph.CliqueCover
public import Mathlib.Data.Nat.Find

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Vertex and Edge Clique Covers of Simple Graphs

Foundational theory (under standard Lean axioms) of vertex clique covers, edge clique covers,
complement chromatic duality, disconnected-partition / disjoint-sum / connected-component
additivity, and strict mutual separation witnesses on canonical `SimpleGraph` carriers:

1. **Vertex clique covers (`def:ecc_vertex_cover`, `prop:ecc_vertex_disjointification`)**:
   `PaperLib.SimpleGraph.IsVertexCliqueCover`, isomorphism transport, greedy disjointification
   (`PaperLib.SimpleGraph.isCliqueCoverable_iff_exists_isVertexCliqueCover_fin`), and
   finite-family covers
   (`PaperLib.SimpleGraph.isCliqueCoverable_iff_exists_finset_isVertexCliqueCover`).
2. **Vertex clique cover number and duality (`thm:ecc_vertex_duality_and_bounds`,
   `thm:ecc_vertex_sum_and_components`)**: `PaperLib.SimpleGraph.vertexCliqueCoverNum` on
   `[Finite V]`, attainment, duality with `Gᶜ.chromaticNumber` and `G.cliqueCoverNumber`, values
   on `⊥` and `⊤`, pigeonhole clique-number bounds, and disconnected-partition / sum / component
   additivity.
3. **Edge clique covers and edge clique cover number (`def:ecc_edge_cover`,
   `prop:ecc_edge_coverable_api`, `thm:ecc_edge_bounds`, `thm:ecc_edge_sum_and_components`)**:
   `PaperLib.SimpleGraph.IsEdgeCliqueCover`, `PaperLib.SimpleGraph.IsEdgeCliqueCoverable`, `Fin k`
   equivalence, `PaperLib.SimpleGraph.edgeCliqueCoverNum`, `edgeCliqueCoverNum G = 0 ↔ G = ⊥`,
   values on `⊤`, `edgeCliqueCoverNum G ≤ G.edgeFinset.card`,
   `PaperLib.SimpleGraph.card_le_edgeCliqueCoverNum_of_pairwise_not_isClique`, and sum / component
   additivity.
4. **Separation witnesses (`thm:ecc_separation_witnesses`)**: `diamondGraph` (`2 = 2`),
   `cycleGraph 4` (`2 < 4`), and `cycleGraph 3 ⊕g ⊥` (`1 < 2`).

## Main declarations

- `PaperLib.SimpleGraph.IsVertexCliqueCover`,
  `PaperLib.SimpleGraph.isCliqueCoverable_iff_exists_isVertexCliqueCover_fin`,
  `PaperLib.SimpleGraph.isCliqueCoverable_iff_exists_finset_isVertexCliqueCover`
- `PaperLib.SimpleGraph.vertexCliqueCoverNum`,
  `PaperLib.SimpleGraph.exists_finset_card_eq_vertexCliqueCoverNum`,
  `PaperLib.SimpleGraph.vertexCliqueCoverNum_le_iff`,
  `PaperLib.SimpleGraph.coe_vertexCliqueCoverNum_eq_chromaticNumber_compl`,
  `PaperLib.SimpleGraph.coe_vertexCliqueCoverNum_eq_cliqueCoverNumber`,
  `PaperLib.SimpleGraph.vertexCliqueCoverNum_eq_toNat_chromaticNumber_compl`,
  `PaperLib.SimpleGraph.natCard_le_vertexCliqueCoverNum_mul_cliqueNum`,
  `PaperLib.SimpleGraph.div_le_vertexCliqueCoverNum_of_cliqueNum_le`,
  `PaperLib.SimpleGraph.vertexCliqueCoverNum_sum`,
  `PaperLib.SimpleGraph.vertexCliqueCoverNum_eq_sum_connectedComponent_equiv`
- `PaperLib.SimpleGraph.IsEdgeCliqueCover`, `PaperLib.SimpleGraph.IsEdgeCliqueCoverable`,
  `PaperLib.SimpleGraph.isEdgeCliqueCoverable_iff_exists_fin`,
  `PaperLib.SimpleGraph.edgeCliqueCoverNum`,
  `PaperLib.SimpleGraph.exists_finset_card_eq_edgeCliqueCoverNum`,
  `PaperLib.SimpleGraph.edgeCliqueCoverNum_le_iff`,
  `PaperLib.SimpleGraph.le_edgeCliqueCoverNum_iff`,
  `PaperLib.SimpleGraph.edgeCliqueCoverNum_eq_zero_iff`,
  `PaperLib.SimpleGraph.edgeCliqueCoverNum_le_card_edgeFinset`,
  `PaperLib.SimpleGraph.card_le_edgeCliqueCoverNum_of_pairwise_not_isClique`,
  `PaperLib.SimpleGraph.edgeCliqueCoverNum_sum`,
  `PaperLib.SimpleGraph.edgeCliqueCoverNum_eq_sum_connectedComponent_equiv`
- `PaperLib.SimpleGraph.vertexCliqueCoverNum_diamondGraph`,
  `PaperLib.SimpleGraph.edgeCliqueCoverNum_diamondGraph`,
  `PaperLib.SimpleGraph.vertexCliqueCoverNum_cycleGraph_four`,
  `PaperLib.SimpleGraph.edgeCliqueCoverNum_cycleGraph_four`,
  `PaperLib.SimpleGraph.vertexCliqueCoverNum_lt_edgeCliqueCoverNum_cycleGraph_four`,
  `PaperLib.SimpleGraph.vertexCliqueCoverNum_cycleGraph_three_sum_bot`,
  `PaperLib.SimpleGraph.edgeCliqueCoverNum_cycleGraph_three_sum_bot`,
  `PaperLib.SimpleGraph.edgeCliqueCoverNum_lt_vertexCliqueCoverNum_cycleGraph_three_sum_bot`
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Vertex Clique Covers and Greedy Disjointification -/

section VertexCliqueCover

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A family `C : Set (Set V)` of vertex subsets is a **vertex clique cover** of `G` if every
member `K ∈ C` is a clique of `G` and `⋃₀ C = Set.univ`. -/
@[expose] def IsVertexCliqueCover (G : SimpleGraph V) (C : Set (Set V)) : Prop :=
  (∀ K ∈ C, G.IsClique K) ∧ ⋃₀ C = Set.univ

/-- Definitional expansion of `PaperLib.SimpleGraph.IsVertexCliqueCover`. -/
lemma isVertexCliqueCover_def (G : SimpleGraph V) (C : Set (Set V)) :
    IsVertexCliqueCover G C = ((∀ K ∈ C, G.IsClique K) ∧ ⋃₀ C = Set.univ) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsVertexCliqueCover`. -/
@[grind =]
theorem isVertexCliqueCover_iff {C : Set (Set V)} :
    IsVertexCliqueCover G C ↔ (∀ K ∈ C, G.IsClique K) ∧ ⋃₀ C = Set.univ := Iff.rfl

/-- Every set in a vertex clique cover of `G` is a clique of `G`. -/
theorem IsVertexCliqueCover.isClique {C : Set (Set V)} (hC : IsVertexCliqueCover G C)
    {K : Set V} (hK : K ∈ C) : G.IsClique K := hC.1 K hK

/-- The union of all cliques in a vertex clique cover of `G` equals `Set.univ`. -/
theorem IsVertexCliqueCover.sUnion_eq_univ {C : Set (Set V)} (hC : IsVertexCliqueCover G C) :
    ⋃₀ C = Set.univ := hC.2

private lemma isClique_image_iso (e : G ≃g H) {K : Set V} :
    H.IsClique (e '' K) ↔ G.IsClique K := by
  refine ⟨fun h u hu v hv hne ↦ e.map_adj_iff.mp (h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (e.injective.ne hne)),
    ?_⟩
  rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
  exact e.map_adj_iff.mpr (h hu hv fun huv ↦ hne (congrArg e huv))

/-- Pushing a family of vertex subsets along a graph isomorphism preserves and reflects
`PaperLib.SimpleGraph.IsVertexCliqueCover`. -/
theorem Iso.isVertexCliqueCover_image_iff (e : G ≃g H) {C : Set (Set V)} :
    IsVertexCliqueCover H ((Set.image e) '' C) ↔ IsVertexCliqueCover G C := by
  simp only [isVertexCliqueCover_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, isClique_image_iso]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext v
    rcases Set.mem_sUnion.mp (h ▸ Set.mem_univ (e v)) with ⟨_, ⟨K, hKC, rfl⟩, u, huK, huv⟩
    exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_sUnion.mpr ⟨K, hKC, e.injective huv ▸ huK⟩⟩
  · ext w
    rcases Set.mem_sUnion.mp (h ▸ Set.mem_univ (e.symm w)) with ⟨K, hKC, hvK⟩
    exact ⟨fun _ ↦ trivial,
      fun _ ↦ Set.mem_sUnion.mpr ⟨e '' K, ⟨K, hKC, rfl⟩, e.symm w, hvK, e.apply_symm_apply w⟩⟩

/-- Equivalence between `k`-clique-coverability of `G` and existence of an indexed family
`f : Fin k → Set V` of (possibly overlapping) cliques of `G` covering `Set.univ`, proved by
shrinking `f i` to the pairwise disjoint cliques `f i \ ⋃ j < i, f j`. -/
theorem isCliqueCoverable_iff_exists_isVertexCliqueCover_fin {k : ℕ} :
    IsCliqueCoverable G k ↔
      ∃ f : Fin k → Set V, (∀ i, G.IsClique (f i)) ∧ (⋃ i, f i) = Set.univ := by
  rw [isCliqueCoverable_iff_exists_isCliquePartition]
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨P, (isCliquePartition_iff G P).mp hP |>.1,
    (isCliquePartition_iff G P).mp hP |>.2.2⟩, ?_⟩
  rintro ⟨f, hcl, huniv⟩; classical
  let P : Fin k → Set V := fun i ↦ f i \ ⋃ j < i, f j
  refine ⟨P, (isCliquePartition_iff G P).mpr ⟨fun i ↦ (hcl i).subset Set.sdiff_subset,
    fun i j hij ↦ Set.disjoint_left.mpr fun v hvi hvj ↦ ?_, ?_⟩⟩
  · rcases hij.lt_or_gt with hlt | hgt
    · exact hvj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hvi.1⟩)
    · exact hvi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hvj.1⟩)
  · ext v
    obtain ⟨i, hi⟩ : ∃ i : Fin k, v ∈ f i := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ v)
    let S : Finset (Fin k) := Finset.univ.filter fun j ↦ v ∈ f j
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr
      ⟨S.min' hSne, (Finset.mem_filter.mp (S.min'_mem hSne)).2, ?_⟩⟩
    rw [Set.mem_iUnion₂]; rintro ⟨j, hjlt, hvj⟩
    exact not_le_of_gt hjlt (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩))

private noncomputable def finFamilyOfFinset (C : Finset (Set V)) (k : ℕ) : Fin k → Set V :=
  let e : Fin C.card ≃ (C : Set (Set V)) := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  fun i ↦ if hi : i.val < C.card then (e ⟨i.val, hi⟩).1 else ∅

private lemma isClique_finFamilyOfFinset {C : Finset (Set V)} {k : ℕ}
    (hcl : ∀ K ∈ (C : Set (Set V)), G.IsClique K) (i : Fin k) :
    G.IsClique (finFamilyOfFinset C k i) := by
  dsimp only [finFamilyOfFinset]; split_ifs with hi
  · exact hcl _ ((Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm ⟨i.val, hi⟩).2
  · exact isClique_empty

private lemma exists_finFamilyOfFinset_eq_of_mem {C : Finset (Set V)} {k : ℕ}
    (hcard : C.card ≤ k) {K : Set V} (hKC : K ∈ (C : Set (Set V))) :
    ∃ i : Fin k, finFamilyOfFinset C k i = K := by
  let e : Fin C.card ≃ (C : Set (Set V)) := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let j : Fin C.card := e.symm ⟨K, hKC⟩
  refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard⟩, ?_⟩
  simp only [finFamilyOfFinset, j.isLt, dite_true]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨K, hKC⟩)

/-- A simple graph `G` is `k`-clique-coverable if and only if it admits a finite vertex clique
cover `C : Finset (Set V)` of cardinality at most `k`. -/
theorem isCliqueCoverable_iff_exists_finset_isVertexCliqueCover {k : ℕ} :
    IsCliqueCoverable G k ↔
      ∃ C : Finset (Set V), C.card ≤ k ∧ IsVertexCliqueCover G (C : Set (Set V)) := by
  rw [isCliqueCoverable_iff_exists_isVertexCliqueCover_fin]; classical
  refine ⟨fun ⟨f, hcl, huniv⟩ ↦ ⟨Finset.univ.image f, Finset.card_image_le.trans (by simp), ?_, ?_⟩,
    fun ⟨C, hcard, hcl, huniv⟩ ↦ ⟨finFamilyOfFinset C k, isClique_finFamilyOfFinset hcl, ?_⟩⟩
  · intro K hK; rcases Finset.mem_image.mp hK with ⟨i, -, rfl⟩; exact hcl i
  · ext v; simp [Set.sUnion_range, huniv]
  · ext v
    rcases Set.mem_sUnion.mp (huniv ▸ Set.mem_univ v) with ⟨K, hKC, hvK⟩
    obtain ⟨i, hi⟩ := exists_finFamilyOfFinset_eq_of_mem hcard hKC
    exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨i, hi ▸ hvK⟩⟩

end VertexCliqueCover

/-! ### 2. Finite Vertex Clique Cover Number and Complement Chromatic Duality -/

section VertexCliqueCoverNum

/-- On any finite vertex type `V`, the set of cardinalities of finite vertex clique covers of `G`
is nonempty (witnessed by singleton cliques). -/
theorem nonempty_setOf_isVertexCliqueCover {V : Type*} [Finite V] (G : SimpleGraph V) :
    {k : ℕ | ∃ C : Finset (Set V), C.card = k ∧
      IsVertexCliqueCover G (C : Set (Set V))}.Nonempty := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let C : Finset (Set V) := Finset.univ.image fun v : V ↦ ({v} : Set V)
  refine ⟨C.card, C, rfl, fun K hK ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hK with ⟨v, -, rfl⟩; exact G.isClique_singleton v
  · ext v
    refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_sUnion.mpr ⟨{v}, ?_, Set.mem_singleton v⟩⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ v))

/-- The **vertex clique cover number** `θ_v(G) : ℕ` of a simple graph `G` on a finite vertex type
`V`, defined intrinsically as the minimum cardinality of a finite vertex clique cover of `G`. -/
noncomputable def vertexCliqueCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ := by
  classical exact Nat.find (nonempty_setOf_isVertexCliqueCover G)

/-- `sInf` characterization of `PaperLib.SimpleGraph.vertexCliqueCoverNum`. -/
lemma vertexCliqueCoverNum_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    vertexCliqueCoverNum G = sInf {k : ℕ | ∃ C : Finset (Set V),
      C.card = k ∧ IsVertexCliqueCover G (C : Set (Set V))} := by
  classical exact (Nat.sInf_def (nonempty_setOf_isVertexCliqueCover G)).symm

/-- Every simple graph on a finite vertex type admits a finite vertex clique cover of exact
cardinality `vertexCliqueCoverNum G`. -/
theorem exists_finset_card_eq_vertexCliqueCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ C : Finset (Set V), C.card = vertexCliqueCoverNum G ∧
      IsVertexCliqueCover G (C : Set (Set V)) := by
  rw [vertexCliqueCoverNum_def]
  exact Nat.sInf_mem (nonempty_setOf_isVertexCliqueCover G)

/-- Every finite simple graph `G` is `(vertexCliqueCoverNum G)`-clique-coverable. -/
theorem isCliqueCoverable_vertexCliqueCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsCliqueCoverable G (vertexCliqueCoverNum G) :=
  let ⟨C, hcard, hC⟩ := exists_finset_card_eq_vertexCliqueCoverNum G
  isCliqueCoverable_iff_exists_finset_isVertexCliqueCover.mpr ⟨C, hcard.le, hC⟩

/-- On a finite vertex type, `vertexCliqueCoverNum G ≤ k` iff `G` is `k`-clique-coverable. -/
theorem vertexCliqueCoverNum_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    vertexCliqueCoverNum G ≤ k ↔ IsCliqueCoverable G k := by
  refine ⟨fun h ↦ (isCliqueCoverable_vertexCliqueCoverNum G).mono h, fun h ↦ ?_⟩
  obtain ⟨C, hcard, hC⟩ := isCliqueCoverable_iff_exists_finset_isVertexCliqueCover.mp h
  have hmem : C.card ∈ {m : ℕ | ∃ D : Finset (Set V), D.card = m ∧
      IsVertexCliqueCover G (D : Set (Set V))} := ⟨C, rfl, hC⟩
  rw [vertexCliqueCoverNum_def]
  exact (Nat.sInf_le hmem).trans hcard

/-- Dual lower-bound characterization of `PaperLib.SimpleGraph.vertexCliqueCoverNum`:
`k ≤ vertexCliqueCoverNum G` iff `k ≤ m` for every `m` such that `G.IsCliqueCoverable m`. -/
theorem le_vertexCliqueCoverNum_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ vertexCliqueCoverNum G ↔ ∀ m, IsCliqueCoverable G m → k ≤ m :=
  ⟨fun hk _ hm ↦ hk.trans (vertexCliqueCoverNum_le_iff.mpr hm),
    fun h ↦ h _ (isCliqueCoverable_vertexCliqueCoverNum G)⟩

/-- **Complement Chromatic Duality (`θ_v(G) = χ(Gᶜ)`)**: on a finite vertex type, casting
`vertexCliqueCoverNum G` to `ℕ∞` recovers the chromatic number of the complement `Gᶜ`. -/
theorem coe_vertexCliqueCoverNum_eq_chromaticNumber_compl {V : Type*} [Finite V]
    (G : SimpleGraph V) : (vertexCliqueCoverNum G : ℕ∞) = Gᶜ.chromaticNumber := by
  have hne : Gᶜ.chromaticNumber ≠ ⊤ := cliqueCoverNumber_ne_top_of_finite G
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn, Nat.cast_inj]
  refine le_antisymm ?_ ?_
  · rw [vertexCliqueCoverNum_le_iff, isCliqueCoverable_iff, ← chromaticNumber_le_iff_colorable,
      ← hn]
  · have hcol : Gᶜ.Colorable (vertexCliqueCoverNum G) := isCliqueCoverable_vertexCliqueCoverNum G
    exact Nat.cast_le.mp (hn ▸ hcol.chromaticNumber_le)

/-- On a finite vertex type, `(vertexCliqueCoverNum G : ℕ∞)` agrees with `G.cliqueCoverNumber`. -/
theorem coe_vertexCliqueCoverNum_eq_cliqueCoverNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    (vertexCliqueCoverNum G : ℕ∞) = cliqueCoverNumber G :=
  coe_vertexCliqueCoverNum_eq_chromaticNumber_compl G

/-- On a finite vertex type, `vertexCliqueCoverNum G` equals `Gᶜ.chromaticNumber.toNat`. -/
theorem vertexCliqueCoverNum_eq_toNat_chromaticNumber_compl {V : Type*} [Finite V]
    (G : SimpleGraph V) : vertexCliqueCoverNum G = Gᶜ.chromaticNumber.toNat := by
  rw [← coe_vertexCliqueCoverNum_eq_chromaticNumber_compl G, ENat.toNat_natCast]

/-- On a finite vertex type, the independence number is at most `vertexCliqueCoverNum G`. -/
theorem indepNum_le_vertexCliqueCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.indepNum ≤ vertexCliqueCoverNum G :=
  (isCliqueCoverable_vertexCliqueCoverNum G).indepNum_le

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.vertexCliqueCoverNum`. -/
theorem Iso.vertexCliqueCoverNum_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    vertexCliqueCoverNum G = vertexCliqueCoverNum H :=
  le_antisymm
    (vertexCliqueCoverNum_le_iff.mpr ((Iso.isCliqueCoverable_iff e).mpr
      (isCliqueCoverable_vertexCliqueCoverNum H)))
    (vertexCliqueCoverNum_le_iff.mpr ((Iso.isCliqueCoverable_iff e).mp
      (isCliqueCoverable_vertexCliqueCoverNum G)))

/-- On a finite vertex type `V`, the edgeless graph `⊥` has vertex clique cover number
`Nat.card V`. -/
@[simp]
theorem vertexCliqueCoverNum_bot {V : Type*} [Finite V] :
    vertexCliqueCoverNum (⊥ : SimpleGraph V) = Nat.card V := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [vertexCliqueCoverNum_eq_toNat_chromaticNumber_compl, compl_bot, chromaticNumber_top,
    ENat.toNat_natCast, Nat.card_eq_fintype_card]

/-- On any nonempty finite vertex type `V`, the complete graph `⊤` has vertex clique cover number
`1`. -/
theorem vertexCliqueCoverNum_top_of_nonempty {V : Type*} [Finite V] [Nonempty V] :
    vertexCliqueCoverNum (⊤ : SimpleGraph V) = 1 := by
  rw [vertexCliqueCoverNum_eq_toNat_chromaticNumber_compl, compl_top, chromaticNumber_bot,
    ENat.toNat_one]

/-- On any nontrivial finite vertex type `V`, the complete graph `⊤` has vertex clique cover number
`1`. -/
theorem vertexCliqueCoverNum_top_of_nontrivial {V : Type*} [Finite V] [Nontrivial V] :
    vertexCliqueCoverNum (⊤ : SimpleGraph V) = 1 :=
  vertexCliqueCoverNum_top_of_nonempty

/-- On an empty vertex type `V`, the complete graph `⊤` has vertex clique cover number `0`. -/
theorem vertexCliqueCoverNum_top_of_isEmpty {V : Type*} [IsEmpty V] :
    vertexCliqueCoverNum (⊤ : SimpleGraph V) = 0 := by
  rw [vertexCliqueCoverNum_eq_toNat_chromaticNumber_compl, compl_top,
    chromaticNumber_eq_zero_iff.mpr ‹IsEmpty V›, ENat.toNat_zero]

/-- **Clique-Number Pigeonhole Bound**: on any finite vertex type `V`,
`Nat.card V ≤ vertexCliqueCoverNum G * G.cliqueNum`. -/
theorem natCard_le_vertexCliqueCoverNum_mul_cliqueNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card V ≤ vertexCliqueCoverNum G * G.cliqueNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨C, hCcard, hC⟩ := exists_finset_card_eq_vertexCliqueCoverNum G
  have hsub : (Finset.univ : Finset V) ⊆ C.biUnion fun K ↦ K.toFinset := fun v _ ↦ by
    rcases Set.mem_sUnion.mp (hC.sUnion_eq_univ ▸ Set.mem_univ v) with ⟨K, hKC, hvK⟩
    exact Finset.mem_biUnion.mpr ⟨K, hKC, Set.mem_toFinset.mpr hvK⟩
  calc Nat.card V = (Finset.univ : Finset V).card := by
          rw [Nat.card_eq_fintype_card, Finset.card_univ]
    _ ≤ (C.biUnion fun K ↦ K.toFinset).card := Finset.card_le_card hsub
    _ ≤ ∑ K ∈ C, K.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ C, G.cliqueNum := Finset.sum_le_sum fun K hKC ↦
          (by simpa using hC.isClique hKC : G.IsClique (K.toFinset : Set V)).card_le_cliqueNum
    _ = vertexCliqueCoverNum G * G.cliqueNum := by simp [hCcard]

/-- Ceiling-form clique-number lower bound: if `0 < m` and `G.cliqueNum ≤ m`, then
`(Nat.card V + m - 1) / m ≤ vertexCliqueCoverNum G`. -/
theorem div_le_vertexCliqueCoverNum_of_cliqueNum_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {m : ℕ} (hm : 0 < m) (hcl : G.cliqueNum ≤ m) :
    (Nat.card V + m - 1) / m ≤ vertexCliqueCoverNum G := by
  have hmul : Nat.card V ≤ vertexCliqueCoverNum G * m :=
    (natCard_le_vertexCliqueCoverNum_mul_cliqueNum G).trans (Nat.mul_le_mul_left _ hcl)
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.succ_mul]; omega))

end VertexCliqueCoverNum

/-! ### 3. Shared Disconnected-Partition Machinery and Vertex Additivity -/

section DisconnectedPartitionHelpers

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma sum_le_card_of_inter_nonempty_family {α : Type*} [Fintype α]
    (C : Finset (Set V)) (hcl : ∀ K ∈ (C : Set (Set V)), G.IsClique K)
    {P : α → Set V} (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hnadj : ∀ ⦃i j : α⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ P i → ∀ ⦃v : V⦄, v ∈ P j → ¬ G.Adj u v)
    {Cpos : α → Finset (Set V)} (hCpos : ∀ i K, K ∈ Cpos i ↔ K ∈ C ∧ (K ∩ P i).Nonempty)
    {f : α → ℕ} (hle : ∀ i, f i ≤ (Cpos i).card) :
    ∑ i : α, f i ≤ C.card := by
  classical
  have hpair : ∀ i ∈ (Finset.univ : Finset α), ∀ j ∈ (Finset.univ : Finset α), i ≠ j →
      Disjoint (Cpos i) (Cpos j) := fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun K hKi hKj ↦ by
    obtain ⟨hKC, u, huK, huP⟩ := (hCpos i K).mp hKi
    obtain ⟨-, v, hvK, hvP⟩ := (hCpos j K).mp hKj
    by_cases huv : u = v
    · exact Set.disjoint_left.mp (hdisj hij) huP (huv ▸ hvP)
    · exact hnadj hij huP hvP (hcl K hKC huK hvK huv)
  have hsub : Finset.univ.biUnion Cpos ⊆ C := fun K hK ↦ by
    rcases Finset.mem_biUnion.mp hK with ⟨i, -, hKi⟩; exact ((hCpos i K).mp hKi).1
  calc ∑ i : α, f i ≤ ∑ i : α, (Cpos i).card := Finset.sum_le_sum fun i _ ↦ hle i
    _ = (Finset.univ.biUnion Cpos).card := (Finset.card_biUnion hpair).symm
    _ ≤ C.card := Finset.card_le_card hsub

private lemma isClique_image_val {S : Set V} {K : Set S} (hK : (G.induce S).IsClique K) :
    G.IsClique (Subtype.val '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  exact hK hx hy fun hxy ↦ hne (congrArg Subtype.val hxy)

private lemma isClique_preimage_val {S : Set V} {K : Set V} (hK : G.IsClique K) :
    (G.induce S).IsClique (Subtype.val ⁻¹' K) :=
  fun _ hx _ hy hne ↦ hK hx hy (Subtype.coe_ne_coe.mpr hne)

private def induceRangeSumInlIso (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).induce (Set.range (Sum.inl : V → V ⊕ W)) ≃g G where
  toFun | ⟨.inl u, _⟩ => u | ⟨.inr _, h⟩ => False.elim (by rcases h with ⟨_, h⟩; cases h)
  invFun u := ⟨.inl u, u, rfl⟩
  left_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => False.elim (by rcases h with ⟨_, h⟩; cases h)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨u₁ | _, h₁⟩ ⟨u₂ | _, h₂⟩
    · exact (@sum_adj_inl V W G H u₁ u₂).symm
    · rcases h₂ with ⟨_, h₂⟩; cases h₂
    · rcases h₁ with ⟨_, h₁⟩; cases h₁
    · rcases h₁ with ⟨_, h₁⟩; cases h₁

private def induceRangeSumInrIso (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).induce (Set.range (Sum.inr : W → V ⊕ W)) ≃g H where
  toFun | ⟨.inr w, _⟩ => w | ⟨.inl _, h⟩ => False.elim (by rcases h with ⟨_, h⟩; cases h)
  invFun w := ⟨.inr w, w, rfl⟩
  left_inv | ⟨.inr _, _⟩ => rfl | ⟨.inl _, h⟩ => False.elim (by rcases h with ⟨_, h⟩; cases h)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨_ | w₁, h₁⟩ ⟨_ | w₂, h₂⟩
    · rcases h₁ with ⟨_, h₁⟩; cases h₁
    · rcases h₁ with ⟨_, h₁⟩; cases h₁
    · rcases h₂ with ⟨_, h₂⟩; cases h₂
    · exact (@sum_adj_inr V W G H w₁ w₂).symm

private def sumRangePart (V W : Type*) : Bool → Set (V ⊕ W)
  | false => Set.range Sum.inl
  | true => Set.range Sum.inr

private lemma pairwise_disjoint_sumRangePart :
    Pairwise fun b₁ b₂ ↦ Disjoint (sumRangePart V W b₁) (sumRangePart V W b₂) := by
  intro b₁ b₂ hne; cases b₁ <;> cases b₂
  · exact (hne rfl).elim
  · rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  · rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  · exact (hne rfl).elim

private lemma iUnion_sumRangePart : (⋃ b, sumRangePart V W b) = Set.univ := by
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ?_⟩
  cases x with | inl u => exact ⟨false, u, rfl⟩ | inr w => exact ⟨true, w, rfl⟩

private lemma not_adj_sumRangePart :
    ∀ ⦃b₁ b₂ : Bool⦄, b₁ ≠ b₂ → ∀ ⦃x : V ⊕ W⦄, x ∈ sumRangePart V W b₁ →
      ∀ ⦃y : V ⊕ W⦄, y ∈ sumRangePart V W b₂ → ¬ (G ⊕g H).Adj x y := by
  intro b₁ b₂ hne x hx y hy; cases b₁ <;> cases b₂
  · exact (hne rfl).elim
  · rcases hx with ⟨_, rfl⟩; rcases hy with ⟨_, rfl⟩; exact not_adj_sum_inl_inr _ _
  · rcases hx with ⟨_, rfl⟩; rcases hy with ⟨_, rfl⟩; exact fun h ↦ not_adj_sum_inl_inr _ _ h.symm
  · exact (hne rfl).elim

private lemma pairwise_disjoint_connectedComponent_supp {α : Type*}
    (e : α ≃ G.ConnectedComponent) :
    Pairwise fun i j ↦ Disjoint (e i).supp (e j).supp := fun i j hij ↦
  Set.disjoint_left.mpr fun v hvi hvj ↦ hij (e.injective
    ((((e i).mem_supp_iff v).mp hvi).symm.trans (((e j).mem_supp_iff v).mp hvj)))

private lemma iUnion_connectedComponent_supp {α : Type*} (e : α ≃ G.ConnectedComponent) :
    (⋃ i, (e i).supp) = Set.univ := by
  ext v
  refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨e.symm (G.connectedComponentMk v), ?_⟩⟩
  rw [e.apply_symm_apply, ConnectedComponent.mem_supp_iff]

private lemma not_adj_connectedComponent_supp {α : Type*} (e : α ≃ G.ConnectedComponent) :
    ∀ ⦃i j : α⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ (e i).supp → ∀ ⦃v : V⦄, v ∈ (e j).supp → ¬ G.Adj u v :=
  fun _ _ hij u hu v hv hadj ↦ hij (e.injective ((((e _).mem_supp_iff u).mp hu).symm.trans
    ((ConnectedComponent.eq.mpr hadj.reachable).trans (((e _).mem_supp_iff v).mp hv))))

end DisconnectedPartitionHelpers

section VertexAdditivity

/-- Disconnected-partition additivity of `PaperLib.SimpleGraph.vertexCliqueCoverNum`: if `(P i)`
partitions a finite vertex type `V` with no edges between distinct parts, then
`vertexCliqueCoverNum G = ∑ i, vertexCliqueCoverNum (G.induce (P i))`. -/
theorem vertexCliqueCoverNum_eq_sum_of_disjoint_union_univ {V α : Type*} [Finite V] [Fintype α]
    {G : SimpleGraph V} {P : α → Set V}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (huniv : (⋃ i, P i) = Set.univ)
    (hnadj : ∀ ⦃i j : α⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ P i → ∀ ⦃v : V⦄, v ∈ P j → ¬ G.Adj u v) :
    vertexCliqueCoverNum G = ∑ i : α, vertexCliqueCoverNum (G.induce (P i)) := by
  classical
  refine le_antisymm ?_ ?_
  · choose Ci hCi_card hCi using fun i : α ↦
      exists_finset_card_eq_vertexCliqueCoverNum (G.induce (P i))
    let C : Finset (Set V) := Finset.univ.biUnion fun i ↦ (Ci i).image (Set.image Subtype.val)
    have hC : IsVertexCliqueCover G (C : Set (Set V)) := by
      refine ⟨fun L hL ↦ ?_, ?_⟩
      · rcases Finset.mem_biUnion.mp hL with ⟨i, -, hLi⟩
        rcases Finset.mem_image.mp hLi with ⟨K, hK, rfl⟩
        exact isClique_image_val ((hCi i).isClique hK)
      · ext v
        obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ v)
        rcases Set.mem_sUnion.mp ((hCi i).sUnion_eq_univ ▸ Set.mem_univ (⟨v, hvi⟩ : P i)) with
          ⟨K, hK, hvK⟩
        refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_sUnion.mpr
          ⟨Subtype.val '' K, ?_, ⟨v, hvi⟩, hvK, rfl⟩⟩
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hK⟩)
    calc vertexCliqueCoverNum G ≤ C.card := vertexCliqueCoverNum_le_iff.mpr
            (isCliqueCoverable_iff_exists_finset_isVertexCliqueCover.mpr ⟨C, le_rfl, hC⟩)
      _ ≤ ∑ i : α, ((Ci i).image (Set.image Subtype.val)).card := Finset.card_biUnion_le
      _ ≤ ∑ i : α, (Ci i).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = ∑ i : α, vertexCliqueCoverNum (G.induce (P i)) := by simp [hCi_card]
  · obtain ⟨C, hCcard, hC⟩ := exists_finset_card_eq_vertexCliqueCoverNum G
    let Cpos : α → Finset (Set V) := fun i ↦ C.filter fun K ↦ (K ∩ P i).Nonempty
    rw [← hCcard]
    refine sum_le_card_of_inter_nonempty_family C hC.1 hdisj hnadj
      (fun i K ↦ Finset.mem_filter) fun i ↦ ?_
    let Di : Finset (Set (P i)) := (Cpos i).image fun K ↦ Subtype.val ⁻¹' K
    have hDi : IsVertexCliqueCover (G.induce (P i)) (Di : Set (Set (P i))) := by
      refine ⟨fun L hL ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hL with ⟨K, hKi, rfl⟩
        exact isClique_preimage_val (hC.isClique (Finset.mem_filter.mp hKi).1)
      · ext ⟨v, hvP⟩
        rcases Set.mem_sUnion.mp (hC.sUnion_eq_univ ▸ Set.mem_univ v) with ⟨K, hKC, hvK⟩
        have hKi : K ∈ Cpos i := Finset.mem_filter.mpr ⟨hKC, v, hvK, hvP⟩
        exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_sUnion.mpr
          ⟨Subtype.val ⁻¹' K, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hKi), hvK⟩⟩
    exact (vertexCliqueCoverNum_le_iff.mpr
      (isCliqueCoverable_iff_exists_finset_isVertexCliqueCover.mpr ⟨Di, le_rfl, hDi⟩)).trans
      Finset.card_image_le

/-- Binary disjoint-sum additivity of `PaperLib.SimpleGraph.vertexCliqueCoverNum`:
`vertexCliqueCoverNum (G ⊕g H) = vertexCliqueCoverNum G + vertexCliqueCoverNum H`. -/
theorem vertexCliqueCoverNum_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    vertexCliqueCoverNum (G ⊕g H) = vertexCliqueCoverNum G + vertexCliqueCoverNum H := by
  rw [vertexCliqueCoverNum_eq_sum_of_disjoint_union_univ pairwise_disjoint_sumRangePart
    iUnion_sumRangePart not_adj_sumRangePart, Fintype.sum_bool, add_comm]
  exact congrArg₂ (· + ·) (Iso.vertexCliqueCoverNum_eq (induceRangeSumInlIso G H))
    (Iso.vertexCliqueCoverNum_eq (induceRangeSumInrIso G H))

/-- Connected-component additivity of `PaperLib.SimpleGraph.vertexCliqueCoverNum` indexed by any
finite equivalence `e : α ≃ G.ConnectedComponent`. -/
theorem vertexCliqueCoverNum_eq_sum_connectedComponent_equiv {V α : Type*} [Finite V] [Fintype α]
    (G : SimpleGraph V) (e : α ≃ G.ConnectedComponent) :
    vertexCliqueCoverNum G = ∑ i : α, vertexCliqueCoverNum (G.induce (e i).supp) :=
  vertexCliqueCoverNum_eq_sum_of_disjoint_union_univ
    (pairwise_disjoint_connectedComponent_supp e) (iUnion_connectedComponent_supp e)
    (not_adj_connectedComponent_supp e)

end VertexAdditivity

/-! ### 4. Edge Clique Covers and Edge Clique Coverability -/

section EdgeCliqueCover

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A family `C : Set (Set V)` of vertex subsets is an **edge clique cover** of `G` if every
member `K ∈ C` is a clique of `G` and every adjacent pair `G.Adj u v` is contained in some
`K ∈ C`. -/
@[expose] def IsEdgeCliqueCover (G : SimpleGraph V) (C : Set (Set V)) : Prop :=
  (∀ K ∈ C, G.IsClique K) ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∃ K ∈ C, u ∈ K ∧ v ∈ K

/-- Definitional expansion of `PaperLib.SimpleGraph.IsEdgeCliqueCover`. -/
lemma isEdgeCliqueCover_def (G : SimpleGraph V) (C : Set (Set V)) :
    IsEdgeCliqueCover G C =
      ((∀ K ∈ C, G.IsClique K) ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∃ K ∈ C, u ∈ K ∧ v ∈ K) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsEdgeCliqueCover`. -/
@[grind =]
theorem isEdgeCliqueCover_iff {C : Set (Set V)} :
    IsEdgeCliqueCover G C ↔
      (∀ K ∈ C, G.IsClique K) ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∃ K ∈ C, u ∈ K ∧ v ∈ K := Iff.rfl

/-- Every set in an edge clique cover of `G` is a clique of `G`. -/
theorem IsEdgeCliqueCover.isClique {C : Set (Set V)} (hC : IsEdgeCliqueCover G C)
    {K : Set V} (hK : K ∈ C) : G.IsClique K := hC.1 K hK

/-- Every edge `G.Adj u v` is covered by some clique `K ∈ C` in an edge clique cover. -/
theorem IsEdgeCliqueCover.exists_mem_of_adj {C : Set (Set V)} (hC : IsEdgeCliqueCover G C)
    {u v : V} (hadj : G.Adj u v) : ∃ K ∈ C, u ∈ K ∧ v ∈ K := hC.2 hadj

/-- The empty family `∅` is an edge clique cover of `G` if and only if `G = ⊥`. -/
theorem isEdgeCliqueCover_empty_iff : IsEdgeCliqueCover G ∅ ↔ G = ⊥ := by
  simp only [isEdgeCliqueCover_iff, Set.mem_empty_iff_false, false_and, exists_false,
    IsEmpty.forall_iff, implies_true, true_and, eq_bot_iff]; rfl

/-- Pushing a family of vertex subsets along a graph isomorphism preserves and reflects
`PaperLib.SimpleGraph.IsEdgeCliqueCover`. -/
theorem Iso.isEdgeCliqueCover_image_iff (e : G ≃g H) {C : Set (Set V)} :
    IsEdgeCliqueCover H ((Set.image e) '' C) ↔ IsEdgeCliqueCover G C := by
  simp only [isEdgeCliqueCover_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, isClique_image_iso]
  refine and_congr_right' ⟨fun h u v hadj ↦ ?_, fun h x y hadj ↦ ?_⟩
  · obtain ⟨_, ⟨K, hKC, rfl⟩, ⟨u', hu', huEq⟩, ⟨v', hv', hvEq⟩⟩ := h (e.map_adj_iff.mpr hadj)
    exact ⟨K, hKC, e.injective huEq ▸ hu', e.injective hvEq ▸ hv'⟩
  · obtain ⟨K, hKC, hx, hy⟩ := h (e.symm.map_adj_iff.mpr hadj)
    exact ⟨e '' K, ⟨K, hKC, rfl⟩, ⟨_, hx, e.apply_symm_apply x⟩, ⟨_, hy, e.apply_symm_apply y⟩⟩

/-- A simple graph `G` is **`k`-edge-clique-coverable** if there exists a finite family
`C : Finset (Set V)` of cardinality at most `k` that is an edge clique cover of `G`. -/
@[expose] def IsEdgeCliqueCoverable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ C : Finset (Set V), C.card ≤ k ∧ IsEdgeCliqueCover G (C : Set (Set V))

/-- Definitional expansion of `PaperLib.SimpleGraph.IsEdgeCliqueCoverable`. -/
lemma isEdgeCliqueCoverable_def (G : SimpleGraph V) (k : ℕ) :
    IsEdgeCliqueCoverable G k =
      ∃ C : Finset (Set V), C.card ≤ k ∧ IsEdgeCliqueCover G (C : Set (Set V)) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsEdgeCliqueCoverable`. -/
@[grind =]
theorem isEdgeCliqueCoverable_iff {k : ℕ} :
    IsEdgeCliqueCoverable G k ↔
      ∃ C : Finset (Set V), C.card ≤ k ∧ IsEdgeCliqueCover G (C : Set (Set V)) := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsEdgeCliqueCoverable` via an indexed family
`f : Fin k → Set V` of cliques covering every edge of `G`. -/
theorem isEdgeCliqueCoverable_iff_exists_fin {k : ℕ} :
    IsEdgeCliqueCoverable G k ↔
      ∃ f : Fin k → Set V, (∀ i, G.IsClique (f i)) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → ∃ i, u ∈ f i ∧ v ∈ f i := by
  classical
  refine ⟨fun ⟨C, hcard, hcl, hadj⟩ ↦
    ⟨finFamilyOfFinset C k, isClique_finFamilyOfFinset hcl, fun u v huv ↦ ?_⟩,
    fun ⟨f, hcl, hadj⟩ ↦
      ⟨Finset.univ.image f, Finset.card_image_le.trans (by simp), ?_, fun u v huv ↦ ?_⟩⟩
  · obtain ⟨K, hKC, huK, hvK⟩ := hadj huv
    obtain ⟨i, hi⟩ := exists_finFamilyOfFinset_eq_of_mem hcard hKC
    exact ⟨i, hi ▸ huK, hi ▸ hvK⟩
  · intro K hK; rcases Finset.mem_image.mp hK with ⟨i, -, rfl⟩; exact hcl i
  · obtain ⟨i, hui, hvi⟩ := hadj huv
    exact ⟨f i, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i)), hui, hvi⟩

/-- Edge clique coverability is upward monotone in the number of cliques. -/
theorem IsEdgeCliqueCoverable.mono {k l : ℕ} (h : IsEdgeCliqueCoverable G k) (hkl : k ≤ l) :
    IsEdgeCliqueCoverable G l :=
  let ⟨C, hcard, hC⟩ := h; ⟨C, hcard.trans hkl, hC⟩

private lemma Iso.isEdgeCliqueCoverable (e : G ≃g H) {k : ℕ} (h : IsEdgeCliqueCoverable G k) :
    IsEdgeCliqueCoverable H k := by
  classical
  obtain ⟨C, hcard, hC⟩ := h
  refine ⟨C.image (Set.image e), Finset.card_image_le.trans hcard, ?_⟩
  rwa [Finset.coe_image, Iso.isEdgeCliqueCover_image_iff e]

/-- Graph isomorphisms preserve and reflect `k`-edge-clique-coverability. -/
theorem Iso.isEdgeCliqueCoverable_iff (e : G ≃g H) {k : ℕ} :
    IsEdgeCliqueCoverable G k ↔ IsEdgeCliqueCoverable H k :=
  ⟨Iso.isEdgeCliqueCoverable e, Iso.isEdgeCliqueCoverable e.symm⟩

/-- A simple graph is `0`-edge-clique-coverable if and only if `G = ⊥`. -/
theorem isEdgeCliqueCoverable_zero_iff : IsEdgeCliqueCoverable G 0 ↔ G = ⊥ := by
  rw [isEdgeCliqueCoverable_iff]
  refine ⟨fun ⟨C, hcard, hC⟩ ↦ ?_, fun hG ↦ ⟨∅, le_rfl, ?_⟩⟩
  · rw [Nat.le_zero, Finset.card_eq_zero] at hcard; subst hcard
    rwa [Finset.coe_empty, isEdgeCliqueCover_empty_iff] at hC
  · rwa [Finset.coe_empty, isEdgeCliqueCover_empty_iff]

end EdgeCliqueCover

/-! ### 5. Finite Edge Clique Cover Number, Bounds, and Additivity -/

section EdgeCliqueCoverNum

private lemma isEdgeCliqueCoverable_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsEdgeCliqueCoverable G G.edgeFinset.card := by
  classical
  let C : Finset (Set V) := G.edgeFinset.image fun e : Sym2 V ↦ {w : V | w ∈ e}
  refine ⟨C, Finset.card_image_le, fun K hK ↦ ?_, fun u v hadj ↦ ?_⟩
  · rcases Finset.mem_image.mp hK with ⟨e, he, rfl⟩
    induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := G.mem_edgeFinset.mp he
      have hpair : {w : V | w ∈ s(a, b)} = ({a, b} : Set V) := by ext w; simp [Sym2.mem_iff]
      rw [hpair, isClique_pair]; exact fun _ ↦ hab
  · refine ⟨{w : V | w ∈ s(u, v)}, Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (G.mem_edgeFinset.mpr hadj)), ?_, ?_⟩ <;> simp

/-- On any finite vertex type `V`, the set of `k : ℕ` for which `IsEdgeCliqueCoverable G k` holds
is nonempty (witnessed by single-edge cliques). -/
theorem nonempty_setOf_isEdgeCliqueCoverable {V : Type*} [Finite V] (G : SimpleGraph V) :
    {k : ℕ | IsEdgeCliqueCoverable G k}.Nonempty := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨G.edgeFinset.card, isEdgeCliqueCoverable_card_edgeFinset G⟩

/-- The **edge clique cover number** `θ_E(G) : ℕ` of a simple graph `G` on a finite vertex type
`V`, defined as the minimum `k : ℕ` such that `IsEdgeCliqueCoverable G k`. -/
noncomputable def edgeCliqueCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ := by
  classical exact Nat.find (nonempty_setOf_isEdgeCliqueCoverable G)

/-- `sInf` characterization of `PaperLib.SimpleGraph.edgeCliqueCoverNum`. -/
lemma edgeCliqueCoverNum_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    edgeCliqueCoverNum G = sInf {k : ℕ | IsEdgeCliqueCoverable G k} := by
  classical exact (Nat.sInf_def (nonempty_setOf_isEdgeCliqueCoverable G)).symm

/-- Every finite simple graph `G` is `(edgeCliqueCoverNum G)`-edge-clique-coverable. -/
theorem isEdgeCliqueCoverable_edgeCliqueCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsEdgeCliqueCoverable G (edgeCliqueCoverNum G) := by
  rw [edgeCliqueCoverNum_def]
  exact Nat.sInf_mem (nonempty_setOf_isEdgeCliqueCoverable G)

/-- Every finite simple graph `G` admits a finite edge clique cover of exact cardinality
`edgeCliqueCoverNum G`. -/
theorem exists_finset_card_eq_edgeCliqueCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ C : Finset (Set V), C.card = edgeCliqueCoverNum G ∧
      IsEdgeCliqueCover G (C : Set (Set V)) := by
  obtain ⟨C, hle, hC⟩ := isEdgeCliqueCoverable_edgeCliqueCoverNum G
  rw [edgeCliqueCoverNum_def] at hle ⊢
  exact ⟨C, le_antisymm hle (Nat.sInf_le (s := {k : ℕ | IsEdgeCliqueCoverable G k})
    ⟨C, le_rfl, hC⟩), hC⟩

/-- On a finite vertex type, `edgeCliqueCoverNum G ≤ k` iff `IsEdgeCliqueCoverable G k`. -/
theorem edgeCliqueCoverNum_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    edgeCliqueCoverNum G ≤ k ↔ IsEdgeCliqueCoverable G k :=
  ⟨fun h ↦ (isEdgeCliqueCoverable_edgeCliqueCoverNum G).mono h,
    fun h ↦ by rw [edgeCliqueCoverNum_def]; exact Nat.sInf_le h⟩

/-- Dual lower-bound characterization of `PaperLib.SimpleGraph.edgeCliqueCoverNum`:
`k ≤ edgeCliqueCoverNum G` iff `k ≤ m` for every `m` such that `IsEdgeCliqueCoverable G m`. -/
theorem le_edgeCliqueCoverNum_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ edgeCliqueCoverNum G ↔ ∀ m, IsEdgeCliqueCoverable G m → k ≤ m :=
  ⟨fun hk _ hm ↦ hk.trans (edgeCliqueCoverNum_le_iff.mpr hm),
    fun h ↦ h _ (isEdgeCliqueCoverable_edgeCliqueCoverNum G)⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.edgeCliqueCoverNum`. -/
theorem Iso.edgeCliqueCoverNum_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    edgeCliqueCoverNum G = edgeCliqueCoverNum H := by
  rw [edgeCliqueCoverNum_def, edgeCliqueCoverNum_def]
  exact congrArg sInf (Set.ext fun _ ↦ Iso.isEdgeCliqueCoverable_iff e)

/-- On a finite vertex type, `edgeCliqueCoverNum G = 0` if and only if `G = ⊥`. -/
@[simp]
theorem edgeCliqueCoverNum_eq_zero_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    edgeCliqueCoverNum G = 0 ↔ G = ⊥ := by
  rw [← Nat.le_zero, edgeCliqueCoverNum_le_iff, isEdgeCliqueCoverable_zero_iff]

/-- The edgeless graph `⊥` on any finite vertex type has edge clique cover number `0`. -/
@[simp]
theorem edgeCliqueCoverNum_bot {V : Type*} [Finite V] :
    edgeCliqueCoverNum (⊥ : SimpleGraph V) = 0 :=
  edgeCliqueCoverNum_eq_zero_iff.mpr rfl

/-- On any nontrivial finite vertex type `V`, the complete graph `⊤` has edge clique cover number
`1`. -/
theorem edgeCliqueCoverNum_top_of_nontrivial {V : Type*} [Finite V] [Nontrivial V] :
    edgeCliqueCoverNum (⊤ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [edgeCliqueCoverNum_le_iff]
    refine ⟨{Set.univ}, by simp, fun K hK ↦ ?_, fun _ _ _ ↦ ⟨Set.univ, by simp, trivial, trivial⟩⟩
    rw [Finset.mem_coe, Finset.mem_singleton] at hK; subst hK; exact isClique_univ.mpr rfl
  · obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hne : (⊤ : SimpleGraph V) ≠ ⊥ := fun h ↦ by
      have hadj : (⊤ : SimpleGraph V).Adj u v := huv; rw [h] at hadj; exact hadj
    have h0 := mt edgeCliqueCoverNum_eq_zero_iff.mp hne; omega

/-- On any subsingleton vertex type `V`, the complete graph `⊤` has edge clique cover number `0`. -/
theorem edgeCliqueCoverNum_top_of_subsingleton {V : Type*} [Subsingleton V] :
    edgeCliqueCoverNum (⊤ : SimpleGraph V) = 0 := by
  rw [edgeCliqueCoverNum_eq_zero_iff]; ext u v; simp [Subsingleton.elim u v]

/-- **Single-Edge Upper Bound**: on a `Fintype` vertex set `V` with decidable adjacency,
`edgeCliqueCoverNum G ≤ G.edgeFinset.card`. -/
theorem edgeCliqueCoverNum_le_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    edgeCliqueCoverNum G ≤ G.edgeFinset.card :=
  edgeCliqueCoverNum_le_iff.mpr (isEdgeCliqueCoverable_card_edgeFinset G)

/-- **Pairwise Clique-Incompatible Edge Family Lower Bound**: if `(u i, v i)` is a finite family of
edges of `G` such that `{u i, v i, u j, v j}` is not a clique of `G` whenever `i ≠ j`, then
`Fintype.card ι ≤ edgeCliqueCoverNum G`. -/
theorem card_le_edgeCliqueCoverNum_of_pairwise_not_isClique {V : Type*} [Finite V]
    {G : SimpleGraph V} {ι : Type*} [Fintype ι] {u v : ι → V}
    (hadj : ∀ i, G.Adj (u i) (v i))
    (hinc : ∀ i j, i ≠ j → ¬ G.IsClique ({u i, v i, u j, v j} : Set V)) :
    Fintype.card ι ≤ edgeCliqueCoverNum G := by
  classical
  obtain ⟨C, hCcard, hC⟩ := exists_finset_card_eq_edgeCliqueCoverNum G
  have hex (i : ι) : ∃ K : (C : Set (Set V)), u i ∈ K.1 ∧ v i ∈ K.1 := by
    obtain ⟨K, hKC, hui, hvi⟩ := hC.exists_mem_of_adj (hadj i); exact ⟨⟨K, hKC⟩, hui, hvi⟩
  choose g hgu hgv using hex
  have hinj : Function.Injective g := fun i j hij ↦ by_contra fun hne ↦ by
    have hKeq : (g i).1 = (g j).1 := congrArg Subtype.val hij
    have hsub : ({u i, v i, u j, v j} : Set V) ⊆ (g i).1 := by
      rintro x (rfl | rfl | rfl | rfl); exacts [hgu i, hgv i, hKeq ▸ hgu j, hKeq ▸ hgv j]
    exact hinc i j hne ((hC.isClique (g i).2).subset hsub)
  calc Fintype.card ι ≤ Fintype.card (C : Set (Set V)) := Fintype.card_le_of_injective g hinj
    _ = C.card := Fintype.card_coe C
    _ = edgeCliqueCoverNum G := hCcard

/-- Disconnected-partition additivity of `PaperLib.SimpleGraph.edgeCliqueCoverNum`: if `(P i)`
partitions a finite vertex type `V` with no edges between distinct parts, then
`edgeCliqueCoverNum G = ∑ i, edgeCliqueCoverNum (G.induce (P i))`. -/
theorem edgeCliqueCoverNum_eq_sum_of_disjoint_union_univ {V α : Type*} [Finite V] [Fintype α]
    {G : SimpleGraph V} {P : α → Set V}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (huniv : (⋃ i, P i) = Set.univ)
    (hnadj : ∀ ⦃i j : α⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ P i → ∀ ⦃v : V⦄, v ∈ P j → ¬ G.Adj u v) :
    edgeCliqueCoverNum G = ∑ i : α, edgeCliqueCoverNum (G.induce (P i)) := by
  classical
  refine le_antisymm ?_ ?_
  · choose Ci hCi_card hCi using fun i : α ↦
      exists_finset_card_eq_edgeCliqueCoverNum (G.induce (P i))
    let C : Finset (Set V) := Finset.univ.biUnion fun i ↦ (Ci i).image (Set.image Subtype.val)
    have hC : IsEdgeCliqueCover G (C : Set (Set V)) := by
      refine ⟨fun L hL ↦ ?_, fun u v hadj ↦ ?_⟩
      · rcases Finset.mem_biUnion.mp hL with ⟨i, -, hLi⟩
        rcases Finset.mem_image.mp hLi with ⟨K, hK, rfl⟩
        exact isClique_image_val ((hCi i).isClique hK)
      · obtain ⟨i, hui⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ u)
        obtain ⟨j, hvj⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ v)
        obtain rfl : i = j := by_contra fun hij ↦ hnadj hij hui hvj hadj
        obtain ⟨K, hK, huK, hvK⟩ :=
          (hCi i).exists_mem_of_adj (u := ⟨u, hui⟩) (v := ⟨v, hvj⟩) hadj
        refine ⟨Subtype.val '' K, ?_, ⟨⟨u, hui⟩, huK, rfl⟩, ⟨⟨v, hvj⟩, hvK, rfl⟩⟩
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hK⟩)
    calc edgeCliqueCoverNum G ≤ C.card := edgeCliqueCoverNum_le_iff.mpr ⟨C, le_rfl, hC⟩
      _ ≤ ∑ i : α, ((Ci i).image (Set.image Subtype.val)).card := Finset.card_biUnion_le
      _ ≤ ∑ i : α, (Ci i).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = ∑ i : α, edgeCliqueCoverNum (G.induce (P i)) := by simp [hCi_card]
  · obtain ⟨C, hCcard, hC⟩ := exists_finset_card_eq_edgeCliqueCoverNum G
    let Cpos : α → Finset (Set V) := fun i ↦ C.filter fun K ↦ (K ∩ P i).Nonempty
    rw [← hCcard]
    refine sum_le_card_of_inter_nonempty_family C hC.1 hdisj hnadj
      (fun i K ↦ Finset.mem_filter) fun i ↦ ?_
    let Di : Finset (Set (P i)) := (Cpos i).image fun K ↦ Subtype.val ⁻¹' K
    have hDi : IsEdgeCliqueCover (G.induce (P i)) (Di : Set (Set (P i))) := by
      refine ⟨fun L hL ↦ ?_, fun x y hadj ↦ ?_⟩
      · rcases Finset.mem_image.mp hL with ⟨K, hKi, rfl⟩
        exact isClique_preimage_val (hC.isClique (Finset.mem_filter.mp hKi).1)
      · obtain ⟨K, hKC, hxK, hyK⟩ := hC.exists_mem_of_adj hadj
        have hKi : K ∈ Cpos i := Finset.mem_filter.mpr ⟨hKC, x.1, hxK, x.2⟩
        exact ⟨Subtype.val ⁻¹' K, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hKi), hxK, hyK⟩
    exact (edgeCliqueCoverNum_le_iff.mpr ⟨Di, le_rfl, hDi⟩).trans Finset.card_image_le

/-- Binary disjoint-sum additivity of `PaperLib.SimpleGraph.edgeCliqueCoverNum`:
`edgeCliqueCoverNum (G ⊕g H) = edgeCliqueCoverNum G + edgeCliqueCoverNum H`. -/
theorem edgeCliqueCoverNum_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    edgeCliqueCoverNum (G ⊕g H) = edgeCliqueCoverNum G + edgeCliqueCoverNum H := by
  rw [edgeCliqueCoverNum_eq_sum_of_disjoint_union_univ pairwise_disjoint_sumRangePart
    iUnion_sumRangePart not_adj_sumRangePart, Fintype.sum_bool, add_comm]
  exact congrArg₂ (· + ·) (Iso.edgeCliqueCoverNum_eq (induceRangeSumInlIso G H))
    (Iso.edgeCliqueCoverNum_eq (induceRangeSumInrIso G H))

/-- Connected-component additivity of `PaperLib.SimpleGraph.edgeCliqueCoverNum` indexed by any
finite equivalence `e : α ≃ G.ConnectedComponent`. -/
theorem edgeCliqueCoverNum_eq_sum_connectedComponent_equiv {V α : Type*} [Finite V] [Fintype α]
    (G : SimpleGraph V) (e : α ≃ G.ConnectedComponent) :
    edgeCliqueCoverNum G = ∑ i : α, edgeCliqueCoverNum (G.induce (e i).supp) :=
  edgeCliqueCoverNum_eq_sum_of_disjoint_union_univ
    (pairwise_disjoint_connectedComponent_supp e) (iUnion_connectedComponent_supp e)
    (not_adj_connectedComponent_supp e)

end EdgeCliqueCoverNum

/-! ### 6. Domain-Authentic Benchmarks and Mutual Separation Witnesses -/

section Witnesses

private lemma isClique_diamondGraph_left :
    diamondGraph.IsClique ({0, 1, 2} : Set (Fin 4)) := by
  intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all

private lemma isClique_diamondGraph_right :
    diamondGraph.IsClique ({1, 2, 3} : Set (Fin 4)) := by
  intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all

/-- On the `4`-vertex `diamondGraph`, the vertex clique cover number equals `2`. -/
theorem vertexCliqueCoverNum_diamondGraph : vertexCliqueCoverNum diamondGraph = 2 := by
  refine le_antisymm ?_ ?_
  · rw [vertexCliqueCoverNum_le_iff, isCliqueCoverable_iff_exists_isVertexCliqueCover_fin]
    let f : Fin 2 → Set (Fin 4) := ![{0, 1, 2}, {1, 2, 3}]
    refine ⟨f, fun i ↦ ?_, ?_⟩
    · fin_cases i; exacts [isClique_diamondGraph_left, isClique_diamondGraph_right]
    · ext v; fin_cases v <;> simp [f, Set.mem_iUnion, Fin.exists_fin_two]
  · simpa using div_le_vertexCliqueCoverNum_of_cliqueNum_le (G := diamondGraph) (m := 3)
      (by decide) cliqueNum_diamondGraph.le

/-- On the `4`-vertex `diamondGraph`, the edge clique cover number equals `2` (attained by the two
overlapping triangles `{0, 1, 2}` and `{1, 2, 3}`). -/
theorem edgeCliqueCoverNum_diamondGraph : edgeCliqueCoverNum diamondGraph = 2 := by
  refine le_antisymm ?_ ?_
  · rw [edgeCliqueCoverNum_le_iff, isEdgeCliqueCoverable_iff_exists_fin]
    let f : Fin 2 → Set (Fin 4) := ![{0, 1, 2}, {1, 2, 3}]
    refine ⟨f, fun i ↦ ?_, fun u v hadj ↦ ?_⟩
    · fin_cases i; exacts [isClique_diamondGraph_left, isClique_diamondGraph_right]
    · fin_cases u <;> fin_cases v <;> simp_all [f, Fin.exists_fin_two]
  · let u : Fin 2 → Fin 4 := ![0, 3]
    let v : Fin 2 → Fin 4 := ![1, 1]
    simpa using card_le_edgeCliqueCoverNum_of_pairwise_not_isClique (G := diamondGraph)
      (u := u) (v := v) (fun i ↦ by fin_cases i <;> decide) fun i j hij hcl ↦ by
        have h0 : (0 : Fin 4) ∈ ({u i, v i, u j, v j} : Set (Fin 4)) := by
          fin_cases i <;> fin_cases j <;> simp_all [u, v]
        have h3 : (3 : Fin 4) ∈ ({u i, v i, u j, v j} : Set (Fin 4)) := by
          fin_cases i <;> fin_cases j <;> simp_all [u, v]
        exact not_adj_diamondGraph_zero_three (hcl h0 h3 (by decide))

/-- On `diamondGraph`, the vertex and edge clique cover numbers coincide (`2 = 2`). -/
theorem vertexCliqueCoverNum_eq_edgeCliqueCoverNum_diamondGraph :
    vertexCliqueCoverNum diamondGraph = edgeCliqueCoverNum diamondGraph := by
  rw [vertexCliqueCoverNum_diamondGraph, edgeCliqueCoverNum_diamondGraph]

/-- On the `4`-cycle `cycleGraph 4`, the vertex clique cover number equals `2`. -/
theorem vertexCliqueCoverNum_cycleGraph_four : vertexCliqueCoverNum (cycleGraph 4) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [vertexCliqueCoverNum_le_iff, isCliqueCoverable_iff_exists_isVertexCliqueCover_fin]
    let f : Fin 2 → Set (Fin 4) := ![{0, 1}, {2, 3}]
    refine ⟨f, fun i ↦ ?_, ?_⟩
    · fin_cases i
      exacts [isClique_pair.mpr fun _ ↦ by decide, isClique_pair.mpr fun _ ↦ by decide]
    · ext v; fin_cases v <;> simp [f, Set.mem_iUnion, Fin.exists_fin_two]
  · have hcl : (cycleGraph 4).cliqueNum = 2 := cliqueNum_cycleGraph_of_four_le le_rfl
    simpa using div_le_vertexCliqueCoverNum_of_cliqueNum_le (G := cycleGraph 4) (m := 2)
      (by decide) hcl.le

/-- On the `4`-cycle `cycleGraph 4`, the edge clique cover number equals `4`. -/
theorem edgeCliqueCoverNum_cycleGraph_four : edgeCliqueCoverNum (cycleGraph 4) = 4 := by
  refine le_antisymm ?_ ?_
  · have hedges : (cycleGraph 4).edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by
      ext e; refine Sym2.ind (fun u v ↦ ?_) e
      rw [mem_edgeFinset]; fin_cases u <;> fin_cases v <;> decide
    have hcard : (cycleGraph 4).edgeFinset.card = 4 := by rw [hedges]; decide
    exact edgeCliqueCoverNum_le_card_edgeFinset.trans_eq hcard
  · simpa using card_le_edgeCliqueCoverNum_of_pairwise_not_isClique (G := cycleGraph 4)
      (u := fun i : Fin 4 ↦ i) (v := fun i : Fin 4 ↦ i + 1)
      (fun i ↦ TauCeti.cycleGraph_adj_add_one (by decide) i) fun i j hij hcl ↦ by
        have hnadj (x : Fin 4) : x ≠ x + 2 ∧ ¬ (cycleGraph 4).Adj x (x + 2) := by
          fin_cases x <;> decide
        have htri : j = i + 2 ∨ j + 1 = i + 2 ∨ i + 1 = j + 2 := by
          revert hij; fin_cases i <;> fin_cases j <;> decide
        rcases htri with h | h | h
        · exact (hnadj i).2 (h ▸ hcl (by simp) (by simp) (h ▸ (hnadj i).1))
        · exact (hnadj i).2 (h ▸ hcl (by simp) (by simp) (h ▸ (hnadj i).1))
        · exact (hnadj j).2 (h ▸ hcl (by simp) (by simp) (h ▸ (hnadj j).1))

/-- Strict separation `θ_v < θ_E` on `cycleGraph 4` (`2 < 4`). -/
theorem vertexCliqueCoverNum_lt_edgeCliqueCoverNum_cycleGraph_four :
    vertexCliqueCoverNum (cycleGraph 4) < edgeCliqueCoverNum (cycleGraph 4) := by
  rw [vertexCliqueCoverNum_cycleGraph_four, edgeCliqueCoverNum_cycleGraph_four]; decide

/-- On `cycleGraph 3 ⊕g ⊥` (`Fin 3 ⊕ Fin 1`, a triangle plus an isolated vertex), the vertex clique
cover number equals `2`. -/
theorem vertexCliqueCoverNum_cycleGraph_three_sum_bot :
    vertexCliqueCoverNum (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))) = 2 := by
  rw [vertexCliqueCoverNum_sum, cycleGraph_three_eq_top, vertexCliqueCoverNum_top_of_nontrivial,
    vertexCliqueCoverNum_bot]; simp

/-- On `cycleGraph 3 ⊕g ⊥` (`Fin 3 ⊕ Fin 1`, a triangle plus an isolated vertex), the edge clique
cover number equals `1`. -/
theorem edgeCliqueCoverNum_cycleGraph_three_sum_bot :
    edgeCliqueCoverNum (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))) = 1 := by
  rw [edgeCliqueCoverNum_sum, cycleGraph_three_eq_top, edgeCliqueCoverNum_top_of_nontrivial,
    edgeCliqueCoverNum_bot]

/-- Strict separation `θ_E < θ_v` on `cycleGraph 3 ⊕g ⊥` (`1 < 2`) when an isolated vertex is
present. -/
theorem edgeCliqueCoverNum_lt_vertexCliqueCoverNum_cycleGraph_three_sum_bot :
    edgeCliqueCoverNum (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))) <
      vertexCliqueCoverNum (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  rw [edgeCliqueCoverNum_cycleGraph_three_sum_bot, vertexCliqueCoverNum_cycleGraph_three_sum_bot]
  decide

end Witnesses

end PaperLib.SimpleGraph
