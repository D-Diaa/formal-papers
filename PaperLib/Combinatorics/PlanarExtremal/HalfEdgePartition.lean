module

public import PaperLib.Combinatorics.PlanarExtremal.KPlaneDrawing
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces

import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import TauCeti.Topology.ConnectedComponents

/-!
# Oriented Half-Edges and Face Partition Relative to a Planar Subgraph

This module defines oriented half-edges of `G \ H` (`SimpleGraph.halfEdgeSet`), guarded nearest
crossing parameters (`SimpleGraph.firstCrossingParam`), open half-edge arcs
(`SimpleGraph.openHalfEdgeArc`), and face-localized half-edge sets (`SimpleGraph.halfEdgeSetInFace`)
for topological drawings in `ℂ`.

Under standard Lean axioms, it proves:
- the total half-edge count `2 * (|E(G)| - |E(H)|)`;
- strict positivity and maximality strict upper bounds `(0, 1]` / `(0, 1)` for
  `firstCrossingParam`;
- connectedness and planar-drawing complement containment of each `openHalfEdgeArc`;
- unique face membership (`existsUnique_mem_halfEdgeSetInFace`) and face-sum partition
  `∑ f, (halfEdgeSetInFace G H hHG γ f).ncard = 2 * (|E(G)| - |E(H)|)`.

## Main declarations

- `SimpleGraph.halfEdgeSet`, `SimpleGraph.halfEdgeSet_def`, `SimpleGraph.mem_halfEdgeSet_iff`,
  `SimpleGraph.ncard_halfEdgeSet`.
- `SimpleGraph.firstCrossingParam`, `SimpleGraph.firstCrossingParam_def`,
  `SimpleGraph.firstCrossingParam_mem_Ioc`,
  `SimpleGraph.firstCrossingParam_mem_Ioo_of_isMaxPlanarDrawingSubgraph`,
  `SimpleGraph.firstCrossingParam_le_one`.
- `SimpleGraph.openHalfEdgeArc`, `SimpleGraph.openHalfEdgeArc_def`,
  `SimpleGraph.openHalfEdgeArc_subset_image_Ioo`, `SimpleGraph.openHalfEdgeArc_subset_range`,
  `SimpleGraph.isConnected_openHalfEdgeArc`,
  `SimpleGraph.openHalfEdgeArc_subset_compl_planarDrawingSet`.
- `SimpleGraph.halfEdgeSetInFace`, `SimpleGraph.halfEdgeSetInFace_def`,
  `SimpleGraph.mem_halfEdgeSetInFace_iff`, `SimpleGraph.halfEdgeSetInFace_subset_halfEdgeSet`,
  `SimpleGraph.existsUnique_mem_halfEdgeSetInFace`, `SimpleGraph.sum_ncard_halfEdgeSetInFace_eq`.
-/

public section

namespace SimpleGraph

open Complex Function Set Topology
open scoped unitInterval

section HalfEdges

variable {V : Type*}

/-- The set of oriented **half-edges** `(u, v)` of `G \ H`, representing the half of each edge
`s(u, v) ∈ E(G) \ E(H)` emanating from vertex `u`. -/
def halfEdgeSet (G H : SimpleGraph V) : Set (V × V) :=
  {p : V × V | G.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2}

/-- Definitional expansion of `SimpleGraph.halfEdgeSet`. -/
theorem halfEdgeSet_def (G H : SimpleGraph V) :
    halfEdgeSet G H = {p : V × V | G.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2} := by
  rfl

/-- Membership characterization for `SimpleGraph.halfEdgeSet`. -/
@[simp, grind =]
theorem mem_halfEdgeSet_iff {G H : SimpleGraph V} {p : V × V} :
    p ∈ halfEdgeSet G H ↔ G.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2 := by
  rfl

/-- For `H ≤ G` on a finite vertex set, the total number of oriented half-edges of `G \ H`
equals `2 * (G.edgeSet.ncard - H.edgeSet.ncard)`. -/
theorem ncard_halfEdgeSet [Finite V] {G H : SimpleGraph V} (hHG : H ≤ G) :
    (halfEdgeSet G H).ncard = 2 * (G.edgeSet.ncard - H.edgeSet.ncard) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset (V × V) := (Set.toFinite (halfEdgeSet G H)).toFinset
  let E : Finset (Sym2 V) := (Set.toFinite (G.edgeSet \ H.edgeSet)).toFinset
  have hS_card : (halfEdgeSet G H).ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hE_card : (G.edgeSet \ H.edgeSet).ncard = E.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hdiff : (G.edgeSet \ H.edgeSet).ncard = G.edgeSet.ncard - H.edgeSet.ncard :=
    Set.ncard_sdiff (edgeSet_mono hHG) (Set.toFinite H.edgeSet)
  rw [hS_card, ← hdiff, hE_card]
  have hmaps : ∀ p ∈ S, s(p.1, p.2) ∈ E := by
    intro ⟨u, v⟩ hp
    rw [Set.Finite.mem_toFinset] at hp ⊢
    exact hp
  have hfiber : ∀ e ∈ E, (S.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := he.1
    have huv_notH : ¬ H.Adj u v := he.2
    have hset : S.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_halfEdgeSet_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff, S]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨huv, huv_notH⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨huv.symm, fun h ↦ huv_notH h.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair]
    intro hEq
    exact huv.ne (congrArg Prod.fst hEq)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : V × V ↦ s(p.1, p.2)) hmaps
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The real parameter set in `(0, 1)` where the edge arc `γ huv` meets the open interior of
some edge of `H ≤ G`. -/
private def crossingParams {G : SimpleGraph V} (H : SimpleGraph V) (hHG : H ≤ G) {ν : V → ℂ}
    (γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)) {u v : V} (huv : G.Adj u v) :
    Set ℝ :=
  {t : ℝ | ∃ ht : t ∈ Ioo (0 : ℝ) 1,
    γ huv ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ ∈
      ⋃ (a : V) (b : V) (hab : H.Adj a b), γ (hHG hab) '' Ioo (0 : I) 1}

/-- The guarded parameter `t* ∈ (0, 1]` of the first interior crossing of `γ huv` with `H`: if
`γ huv` crosses some open edge interior of `H`, it equals the infimum of such crossing
parameters in `(0, 1)`; otherwise it equals `1` (preventing Mathlib's `sInf ∅ = 0` default). -/
noncomputable def firstCrossingParam {G : SimpleGraph V} (H : SimpleGraph V) (hHG : H ≤ G)
    {ν : V → ℂ} (γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)) {u v : V}
    (huv : G.Adj u v) : ℝ := by
  classical
  exact if {t : ℝ | ∃ ht : t ∈ Ioo (0 : ℝ) 1,
      γ huv ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ ∈
        ⋃ (a : V) (b : V) (hab : H.Adj a b), γ (hHG hab) '' Ioo (0 : I) 1}.Nonempty
    then sInf {t : ℝ | ∃ ht : t ∈ Ioo (0 : ℝ) 1,
      γ huv ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ ∈
        ⋃ (a : V) (b : V) (hab : H.Adj a b), γ (hHG hab) '' Ioo (0 : I) 1}
    else 1

/-- Definitional expansion of `SimpleGraph.firstCrossingParam`. -/
theorem firstCrossingParam_def {G : SimpleGraph V} (H : SimpleGraph V) (hHG : H ≤ G)
    {ν : V → ℂ} (γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)) {u v : V}
    (huv : G.Adj u v) :
    firstCrossingParam H hHG γ huv = by
      classical
      exact if {t : ℝ | ∃ ht : t ∈ Ioo (0 : ℝ) 1,
          γ huv ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ ∈
            ⋃ (a : V) (b : V) (hab : H.Adj a b), γ (hHG hab) '' Ioo (0 : I) 1}.Nonempty
        then sInf {t : ℝ | ∃ ht : t ∈ Ioo (0 : ℝ) 1,
          γ huv ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ ∈
            ⋃ (a : V) (b : V) (hab : H.Adj a b), γ (hHG hab) '' Ioo (0 : I) 1}
        else 1 := by
  rfl

/-- The open half-edge arc of `γ huv` starting from `ν u` up to its first crossing with `H`
(`firstCrossingParam H hHG γ huv`). -/
noncomputable def openHalfEdgeArc {G : SimpleGraph V} (H : SimpleGraph V) (hHG : H ≤ G)
    {ν : V → ℂ} (γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)) {u v : V}
    (huv : G.Adj u v) : Set ℂ :=
  (fun t : ℝ ↦ if ht : t ∈ Icc (0 : ℝ) 1 then γ huv ⟨t, ht⟩ else ν u) ''
    Ioo 0 (firstCrossingParam H hHG γ huv)

/-- Definitional expansion of `SimpleGraph.openHalfEdgeArc`. -/
theorem openHalfEdgeArc_def {G : SimpleGraph V} (H : SimpleGraph V) (hHG : H ≤ G) {ν : V → ℂ}
    (γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)) {u v : V} (huv : G.Adj u v) :
    openHalfEdgeArc H hHG γ huv =
      (fun t : ℝ ↦ if ht : t ∈ Icc (0 : ℝ) 1 then γ huv ⟨t, ht⟩ else ν u) ''
        Ioo 0 (firstCrossingParam H hHG γ huv) := by
  rfl

private lemma finite_crossingParams [Finite V] {G H : SimpleGraph V} (hHG : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} (hD : G.IsSimpleDrawing ν γ)
    {u v : V} (huv : G.Adj u v) (huv_notH : ¬ H.Adj u v) :
    (crossingParams H hHG γ huv).Finite := by
  let Z : Set ℂ := ⋃ (a : V) (b : V) (hab : H.Adj a b),
    (γ huv '' Ioo (0 : I) 1) ∩ (γ (hHG hab) '' Ioo (0 : I) 1)
  have hZ_fin : Z.Finite := by
    refine Set.finite_iUnion fun a ↦ Set.finite_iUnion fun b ↦ Set.finite_iUnion fun hab ↦ ?_
    have hne : s(u, v) ≠ s(a, b) := by
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv_notH hab
      · exact huv_notH hab.symm
    exact (isSimpleDrawing_iff.mp hD).2.1 huv (hHG hab) hne
  let f : ℝ → ℂ := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then γ huv ⟨t, ht⟩ else ν u
  have hmaps : MapsTo f (crossingParams H hHG γ huv) Z := by
    rintro t ⟨ht, hmem⟩
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    dsimp only [f, Z]
    simp only [htIcc, ↓reduceDIte, mem_iUnion] at hmem ⊢
    obtain ⟨a, b, hab, hz⟩ := hmem
    exact ⟨a, b, hab, ⟨⟨t, htIcc⟩, ⟨ht.1, ht.2⟩, rfl⟩, hz⟩
  have hinj : InjOn f (crossingParams H hHG γ huv) := by
    rintro t₁ ⟨ht₁, _⟩ t₂ ⟨ht₂, _⟩ hEq
    have h1 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1.le, ht₁.2.le⟩
    have h2 : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₂.1.le, ht₂.2.le⟩
    dsimp only [f] at hEq
    simp only [h1, h2, ↓reduceDIte] at hEq
    exact congrArg Subtype.val (hD.isGoodDrawing.injective_arc huv hEq)
  exact Set.Finite.of_finite_image (hZ_fin.subset (Set.image_subset_iff.mpr hmaps)) hinj

/-- In a finite simple drawing, every edge of `G \ H` has guarded first crossing parameter in
`(0, 1]`. -/
theorem firstCrossingParam_mem_Ioc [Finite V] {G H : SimpleGraph V} (hHG : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} (hD : G.IsSimpleDrawing ν γ)
    {u v : V} (huv : G.Adj u v) (huv_notH : ¬ H.Adj u v) :
    firstCrossingParam H hHG γ huv ∈ Ioc (0 : ℝ) 1 := by
  classical
  rw [firstCrossingParam_def]
  change (if (crossingParams H hHG γ huv).Nonempty
    then sInf (crossingParams H hHG γ huv) else 1) ∈ Ioc (0 : ℝ) 1
  split_ifs with hne
  · have hfin := finite_crossingParams hHG hD huv huv_notH
    have hmem : sInf (crossingParams H hHG γ huv) ∈ crossingParams H hHG γ huv :=
      hfin.isClosed.csInf_mem hne ⟨0, fun _ h ↦ h.1.1.le⟩
    exact ⟨hmem.1.1, hmem.1.2.le⟩
  · exact ⟨zero_lt_one, le_rfl⟩

/-- When `H` is a maximum planar drawing subgraph of a finite simple drawing `(G, ν, γ)`, every
edge of `G \ H` crosses `H` strictly before `t = 1`, so `firstCrossingParam ∈ (0, 1)`. -/
theorem firstCrossingParam_mem_Ioo_of_isMaxPlanarDrawingSubgraph [Finite V]
    {G H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)}
    (hD : G.IsSimpleDrawing ν γ) (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ)
    {u v : V} (huv : G.Adj u v) (huv_notH : ¬ H.Adj u v) :
    firstCrossingParam H hMax.le γ huv ∈ Ioo (0 : ℝ) 1 := by
  classical
  obtain ⟨f, hfH, hcross⟩ :=
    hMax.exists_edgePairCrosses_of_mem_sdiff hD.isGoodDrawing (e := s(u, v)) ⟨huv, huv_notH⟩
  induction f using Sym2.ind with | _ a b =>
  have hab : H.Adj a b := hfH
  obtain ⟨_, z, ⟨⟨t, ht⟩, htIoo, rfl⟩, hz2⟩ :=
    (hD.isGoodDrawing.edgePairCrosses_mk_iff huv (hMax.le hab)).mp hcross
  have hne : (crossingParams H hMax.le γ huv).Nonempty := by
    refine ⟨t, ⟨htIoo.1, htIoo.2⟩,
      mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hab, ?_⟩⟩⟩⟩
    exact hz2
  have hfin := finite_crossingParams hMax.le hD huv huv_notH
  have hmem : sInf (crossingParams H hMax.le γ huv) ∈ crossingParams H hMax.le γ huv :=
    hfin.isClosed.csInf_mem hne ⟨0, fun _ h ↦ h.1.1.le⟩
  rw [firstCrossingParam_def]
  change (if (crossingParams H hMax.le γ huv).Nonempty
    then sInf (crossingParams H hMax.le γ huv) else 1) ∈ Ioo (0 : ℝ) 1
  simp only [hne, ↓reduceIte]
  exact hmem.1

/-- `firstCrossingParam` is always at most `1`. -/
theorem firstCrossingParam_le_one {G : SimpleGraph V} (H : SimpleGraph V) (hHG : H ≤ G)
    {ν : V → ℂ} (γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)) {u v : V}
    (huv : G.Adj u v) : firstCrossingParam H hHG γ huv ≤ 1 := by
  classical
  rw [firstCrossingParam_def]
  change (if (crossingParams H hHG γ huv).Nonempty
    then sInf (crossingParams H hHG γ huv) else 1) ≤ 1
  split_ifs with hne
  · obtain ⟨t, ht⟩ := hne
    have hmem : t ∈ crossingParams H hHG γ huv := ht
    exact (csInf_le (⟨0, fun _ h ↦ h.1.1.le⟩ : BddBelow (crossingParams H hHG γ huv)) hmem).trans
      hmem.1.2.le
  · exact le_rfl

/-- Every open half-edge arc is contained in the open interior `γ huv '' Set.Ioo 0 1`. -/
theorem openHalfEdgeArc_subset_image_Ioo {G : SimpleGraph V} (H : SimpleGraph V) (hHG : H ≤ G)
    {ν : V → ℂ} (γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)) {u v : V}
    (huv : G.Adj u v) :
    openHalfEdgeArc H hHG γ huv ⊆ γ huv '' Ioo (0 : I) 1 := by
  rw [openHalfEdgeArc_def]
  rintro z ⟨t, ⟨ht0, ht_lt⟩, rfl⟩
  have ht1 : t < 1 := lt_of_lt_of_le ht_lt (firstCrossingParam_le_one H hHG γ huv)
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  simp only [htIcc, ↓reduceDIte]
  exact ⟨⟨t, htIcc⟩, ⟨ht0, ht1⟩, rfl⟩

/-- Every open half-edge arc is contained in the closed edge trace `Set.range (γ huv)`. -/
theorem openHalfEdgeArc_subset_range {G : SimpleGraph V} (H : SimpleGraph V) (hHG : H ≤ G)
    {ν : V → ℂ} (γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)) {u v : V}
    (huv : G.Adj u v) :
    openHalfEdgeArc H hHG γ huv ⊆ range (γ huv) :=
  (openHalfEdgeArc_subset_image_Ioo H hHG γ huv).trans (image_subset_range _ _)

/-- In a finite simple drawing, every half-edge arc of `G \ H` is connected and nonempty. -/
theorem isConnected_openHalfEdgeArc [Finite V] {G H : SimpleGraph V} (hHG : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} (hD : G.IsSimpleDrawing ν γ)
    {u v : V} (huv : G.Adj u v) (huv_notH : ¬ H.Adj u v) :
    IsConnected (openHalfEdgeArc H hHG γ huv) := by
  have ht_pos : 0 < firstCrossingParam H hHG γ huv :=
    (firstCrossingParam_mem_Ioc hHG hD huv huv_notH).1
  have ht_le : firstCrossingParam H hHG γ huv ≤ 1 :=
    firstCrossingParam_le_one H hHG γ huv
  rw [openHalfEdgeArc_def]
  have hsub : Ioo 0 (firstCrossingParam H hHG γ huv) ⊆ Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨ht.1.le, (lt_of_lt_of_le ht.2 ht_le).le⟩
  have hcont : ContinuousOn
      (fun t : ℝ ↦ if ht : t ∈ Icc (0 : ℝ) 1 then γ huv ⟨t, ht⟩ else ν u)
      (Ioo 0 (firstCrossingParam H hHG γ huv)) := by
    have hcont' : ContinuousOn (fun t : ℝ ↦ γ huv (Set.projIcc (0 : ℝ) 1 zero_le_one t))
        (Ioo 0 (firstCrossingParam H hHG γ huv)) :=
      ((γ huv).continuous.comp continuous_projIcc).continuousOn
    refine hcont'.congr fun t ht ↦ ?_
    have htIcc : t ∈ Icc (0 : ℝ) 1 := hsub ht
    simp only [htIcc, ↓reduceDIte]
    congr 1
    exact (Set.projIcc_of_mem zero_le_one htIcc).symm
  exact (isConnected_Ioo ht_pos).image _ hcont

/-- In a simple drawing, every open half-edge arc of `G` lies in the complement of
the planar drawing trace `planarDrawingSet H ν γH`. -/
theorem openHalfEdgeArc_subset_compl_planarDrawingSet {G H : SimpleGraph V}
    (hHG : H ≤ G) {ν : V → ℂ} {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)}
    (hD : G.IsSimpleDrawing ν γ) {u v : V} (huv : G.Adj u v) :
    openHalfEdgeArc H hHG γ huv ⊆ (planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ := by
  classical
  rw [openHalfEdgeArc_def]
  rintro z ⟨t, ⟨ht0, ht_lt⟩, rfl⟩ hzD
  have ht1 : t < 1 := lt_of_lt_of_le ht_lt (firstCrossingParam_le_one H hHG γ huv)
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  simp only [htIcc, ↓reduceDIte] at hzD
  have hioo : γ huv ⟨t, htIcc⟩ ∈ γ huv '' Ioo (0 : I) 1 := ⟨⟨t, htIcc⟩, ⟨ht0, ht1⟩, rfl⟩
  rw [mem_planarDrawingSet_iff] at hzD
  rcases hzD with ⟨w, hw⟩ | ⟨a, b, hab, hz_ab⟩
  · exact hD.isGoodDrawing.vertex_notMem_image_Ioo huv w (hw ▸ hioo)
  · by_cases hza : γ huv ⟨t, htIcc⟩ = ν a
    · exact hD.isGoodDrawing.vertex_notMem_image_Ioo huv a (hza ▸ hioo)
    · by_cases hzb : γ huv ⟨t, htIcc⟩ = ν b
      · exact hD.isGoodDrawing.vertex_notMem_image_Ioo huv b (hzb ▸ hioo)
      · have hz_ab_ioo : γ huv ⟨t, htIcc⟩ ∈ γ (hHG hab) '' Ioo (0 : I) 1 := by
          rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
            (hD.isGoodDrawing.injective_arc (hHG hab))]
          exact ⟨hz_ab, fun hm ↦ hm.elim hza hzb⟩
        have ht_mem : t ∈ crossingParams H hHG γ huv :=
          ⟨⟨ht0, ht1⟩, mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hab, hz_ab_ioo⟩⟩⟩⟩
        have hne : (crossingParams H hHG γ huv).Nonempty := ⟨t, ht_mem⟩
        have hle : firstCrossingParam H hHG γ huv ≤ t := by
          rw [firstCrossingParam_def]
          change (if (crossingParams H hHG γ huv).Nonempty
            then sInf (crossingParams H hHG γ huv) else 1) ≤ t
          simp only [hne, ↓reduceIte]
          exact csInf_le ⟨0, fun s hs ↦ hs.1.1.le⟩ ht_mem
        linarith

/-- The set of oriented half-edges `(u, v)` of `G \ H` whose open half-edge arc lies inside
the face `f` of `H`. -/
def halfEdgeSetInFace (G H : SimpleGraph V) (hHG : H ≤ G) {ν : V → ℂ}
    (γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b))
    (f : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ) :
    Set (V × V) :=
  {p : V × V | ∃ huv : G.Adj p.1 p.2, ¬ H.Adj p.1 p.2 ∧
    openHalfEdgeArc H hHG γ huv ⊆ faceSet (planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h))) f}

/-- Definitional expansion of `SimpleGraph.halfEdgeSetInFace`. -/
theorem halfEdgeSetInFace_def (G H : SimpleGraph V) (hHG : H ≤ G) {ν : V → ℂ}
    (γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b))
    (f : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ) :
    halfEdgeSetInFace G H hHG γ f =
      {p : V × V | ∃ huv : G.Adj p.1 p.2, ¬ H.Adj p.1 p.2 ∧
        openHalfEdgeArc H hHG γ huv ⊆
          faceSet (planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h))) f} := by
  rfl

/-- Membership characterization for `SimpleGraph.halfEdgeSetInFace`. -/
@[simp, grind =]
theorem mem_halfEdgeSetInFace_iff {G H : SimpleGraph V} {hHG : H ≤ G} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)}
    {f : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ}
    {p : V × V} :
    p ∈ halfEdgeSetInFace G H hHG γ f ↔
      ∃ huv : G.Adj p.1 p.2, ¬ H.Adj p.1 p.2 ∧
        openHalfEdgeArc H hHG γ huv ⊆
          faceSet (planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h))) f := by
  rfl

/-- Every half-edge in a face `f` belongs to `halfEdgeSet G H`. -/
theorem halfEdgeSetInFace_subset_halfEdgeSet {G H : SimpleGraph V} (hHG : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)}
    (f : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ) :
    halfEdgeSetInFace G H hHG γ f ⊆ halfEdgeSet G H := by
  rintro p hp
  obtain ⟨huv, huv_notH, _⟩ := mem_halfEdgeSetInFace_iff.mp hp
  exact mem_halfEdgeSet_iff.mpr ⟨huv, huv_notH⟩

/-- In a finite simple drawing, every half-edge `p ∈ halfEdgeSet G H` belongs to
`halfEdgeSetInFace G H hHG γ f` for a unique face `f` of `H`. -/
theorem existsUnique_mem_halfEdgeSetInFace [Finite V] {G H : SimpleGraph V} (hHG : H ≤ G)
    {ν : V → ℂ} {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)}
    (hD : G.IsSimpleDrawing ν γ) {p : V × V} (hp : p ∈ halfEdgeSet G H) :
    ∃! f : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ,
      p ∈ halfEdgeSetInFace G H hHG γ f := by
  obtain ⟨huv, huv_notH⟩ := mem_halfEdgeSet_iff.mp hp
  have hconn := isConnected_openHalfEdgeArc hHG hD huv huv_notH
  have hsub := openHalfEdgeArc_subset_compl_planarDrawingSet hHG hD huv
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  have hz₀c : z₀ ∈ (planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ := hsub hz₀
  let f₀ : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ :=
    ConnectedComponents.mk ⟨z₀, hz₀c⟩
  refine ⟨f₀, mem_halfEdgeSetInFace_iff.mpr ⟨huv, huv_notH, ?_⟩, fun f hf ↦ ?_⟩
  · rw [faceSet_mk hz₀c]
    exact hconn.isPreconnected.subset_connectedComponentIn hz₀ hsub
  · obtain ⟨_, _, hsub_f⟩ := mem_halfEdgeSetInFace_iff.mp hf
    obtain ⟨x, hx, rfl, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
    have hz₀_f : z₀ ∈ connectedComponentIn (planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ x :=
      hfeq ▸ hsub_f hz₀
    exact faceSet_injective (by
      rw [hfeq, faceSet_mk hz₀c]
      exact connectedComponentIn_eq hz₀_f)

/-- Summing the number of half-edges across all faces of `H` recovers the total half-edge count
`2 * (G.edgeSet.ncard - H.edgeSet.ncard)`. -/
theorem sum_ncard_halfEdgeSetInFace_eq [Finite V] {G H : SimpleGraph V} (hHG : H ≤ G)
    {ν : V → ℂ} {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)}
    (hD : G.IsSimpleDrawing ν γ)
    [Fintype (ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ)] :
    ∑ f : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ,
        (halfEdgeSetInFace G H hHG γ f).ncard =
      2 * (G.edgeSet.ncard - H.edgeSet.ncard) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [← ncard_halfEdgeSet hHG]
  let S : Finset (V × V) := (Set.toFinite (halfEdgeSet G H)).toFinset
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hchoose : ∀ p : V × V, p ∈ halfEdgeSet G H →
      ∃! f : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ,
        p ∈ halfEdgeSetInFace G H hHG γ f :=
    fun p hp ↦ existsUnique_mem_halfEdgeSetInFace hHG hD hp
  let φ : V × V →
      Option (ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ) :=
    fun p ↦ if hp : p ∈ halfEdgeSet G H then some (hchoose p hp).choose else none
  have hmaps : ∀ p ∈ S, φ p ∈ (Finset.univ.image some) := by
    intro p hp
    have hp' : p ∈ halfEdgeSet G H := (Set.Finite.mem_toFinset _).mp hp
    simp only [φ, hp', ↓reduceDIte]
    exact Finset.mem_image_of_mem some (Finset.mem_univ _)
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 1
  ext p
  simp only [Set.Finite.mem_toFinset, Finset.mem_filter, S, φ]
  constructor
  · intro hp
    have hpH : p ∈ halfEdgeSet G H := halfEdgeSetInFace_subset_halfEdgeSet hHG f hp
    refine ⟨hpH, ?_⟩
    simp only [hpH, ↓reduceDIte]
    congr 1
    exact ((hchoose p hpH).choose_spec.2 f hp).symm
  · rintro ⟨hpH, hEq⟩
    simp only [hpH, ↓reduceDIte] at hEq
    have hfEq := Option.some.inj hEq
    rw [← hfEq]
    exact (hchoose p hpH).choose_spec.1

end HalfEdges

end SimpleGraph
