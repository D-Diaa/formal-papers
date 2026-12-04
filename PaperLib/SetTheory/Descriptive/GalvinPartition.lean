/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Descriptive.CantorEngelking
public import PaperLib.SetTheory.Descriptive.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.Algebra.Module.PerfectSpace
import TauCeti.SetTheory.Descriptive.PerfectSet
import TauCeti.Topology.Baire.Mycielski
import TauCeti.Topology.Constructions.Pi
import TauCeti.Topology.MetricSpace.Polish.Pi
import TauCeti.Topology.Perfect

/-!
# Galvin's Partition Theorem for Pairs and Borel Graph Dichotomy

This module formalizes Galvin's partition theorem for symmetric relations with the property of
Baire on nonempty perfect completely metrizable spaces, its specializations to Borel simple graphs
and uncountable analytic and Borel subsets of Polish spaces, and sharpness counterexamples:

1. **Galvin's partition theorem for pairs**
   (`Descriptive.exists_cantor_injection_homogeneous_of_baireMeasurableSet`):
   for every symmetric Baire-measurable relation `G ⊆ X × X` on a nonempty perfect completely
   metrizable space `X`, there exists a continuous injection `f : (ℕ → Bool) → X` whose distinct
   pairs either all lie in `G` or all lie outside `G`.
2. **Borel simple graphs on Polish spaces and uncountable analytic/Borel sets**:
   pullback of Borel graphs (`SimpleGraph.IsBorelGraph.comap`), Cantor injections and Cantor
   sets forming cliques or independent sets on nonempty perfect Polish Borel spaces, and
   homogeneous Cantor or perfect subsets of uncountable analytic and Borel sets in arbitrary
   Polish Borel spaces.
3. **Examples and sharpness counterexamples**:
   the Borel first-coordinate agreement graph `Descriptive.firstCoordEqGraph` on `ℕ → Bool`,
   the countably infinite Borel obstruction `Descriptive.countableThresholdSet` showing the
   necessity of uncountability, and Sierpiński's 1933 well-ordering coloring on `ℝ` and
   `ℕ → Bool` (`Descriptive.sierpinskiRealGraph`, `Descriptive.sierpinskiCantorGraph`) showing that
   the property of Baire cannot be dropped.

## Main definitions

- `Descriptive.firstCoordEqGraph`: first-coordinate agreement graph on `ℕ → Bool`.
- `Descriptive.countableThresholdSet`: countably infinite Borel threshold set in `ℕ → Bool`.
- `Descriptive.sierpinskiRealGraph`: Sierpiński's 1933 well-ordering graph on `ℝ`.
- `Descriptive.cantorToReal`: canonical continuous embedding `ℕ → Bool → ℝ` onto the ternary
  Cantor set.
- `Descriptive.sierpinskiCantorGraph`: pullback of `Descriptive.sierpinskiRealGraph` to
  `ℕ → Bool`.

## Main results

- `Descriptive.exists_cantor_injection_homogeneous_of_baireMeasurableSet`: Galvin's partition
  theorem for symmetric Baire-measurable relations on nonempty perfect completely metrizable
  spaces.
- `SimpleGraph.IsBorelGraph.comap`,
  `SimpleGraph.IsBorelGraph.exists_cantor_injection_isClique_or_isIndepSet`,
  `SimpleGraph.IsBorelGraph.exists_isCantorSet_isClique_or_isIndepSet`,
  `SimpleGraph.IsBorelGraph.exists_isCantorSet_subset_isClique_or_isIndepSet_of_analyticSet`,
  `SimpleGraph.IsBorelGraph.exists_isCantorSet_subset_isClique_or_isIndepSet_of_measurableSet`,
  `SimpleGraph.IsBorelGraph.exists_nonempty_perfect_subset_isClique_or_isIndepSet_of_measurableSet`:
  Borel simple graph clique/independent-set dichotomies on Polish, analytic, and Borel sets.
- `Descriptive.isBorelGraph_firstCoordEqGraph`,
  `Descriptive.exists_cantor_clique_firstCoordEqGraph`,
  `Descriptive.isCantorSet_and_isClique_zero_firstCoordEqGraph`,
  `Descriptive.encard_le_two_of_isIndepSet_firstCoordEqGraph`,
  `Descriptive.not_exists_isCantorSet_isIndepSet_firstCoordEqGraph`: positive and negative
  properties of `Descriptive.firstCoordEqGraph`.
- `Descriptive.not_exists_isCantorSet_subset_of_countable`,
  `Descriptive.countable_countableThresholdSet`, `Descriptive.infinite_countableThresholdSet`,
  `Descriptive.measurableSet_countableThresholdSet`,
  `Descriptive.countableThresholdSet_sharpness_witness`: sharpness of uncountability.
- `Descriptive.countable_of_isClique_sierpinskiRealGraph`,
  `Descriptive.countable_of_isIndepSet_sierpinskiRealGraph`,
  `Descriptive.not_exists_uncountable_homogeneous_sierpinskiRealGraph`,
  `Descriptive.not_exists_cantor_injection_homogeneous_sierpinskiRealGraph`,
  `Descriptive.not_baireMeasurableSet_sierpinskiRealGraph`,
  `Descriptive.not_isBorelGraph_sierpinskiRealGraph`,
  `Descriptive.countable_of_isClique_sierpinskiCantorGraph`,
  `Descriptive.countable_of_isIndepSet_sierpinskiCantorGraph`,
  `Descriptive.not_exists_uncountable_homogeneous_sierpinskiCantorGraph`,
  `Descriptive.not_exists_isCantorSet_homogeneous_sierpinskiCantorGraph`,
  `Descriptive.not_baireMeasurableSet_sierpinskiCantorGraph`,
  `Descriptive.not_isBorelGraph_sierpinskiCantorGraph`: sharpness of the Baire property via
  Sierpiński's coloring.

## References

- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, New York, 1995, Theorem 19.7, `doi:10.1007/978-1-4612-4190-4`,
  `ISBN 0-387-94374-9`.
- S. Todorcevic, *Introduction to Ramsey Spaces*, Annals of Mathematics Studies, vol. 174,
  Princeton University Press, 2010, `doi:10.1515/9781400835409`.

## Tags

descriptive set theory, Galvin's partition theorem, Borel simple graph, Baire property,
analytic set, Cantor set
-/

public section

open CantorScheme Filter Function Set TopologicalSpace Topology
open scoped Cardinal ENNReal

namespace Descriptive

section GalvinPartitionTheorem

private lemma isOpen_perfectSpace {X : Type*} [TopologicalSpace X] [PerfectSpace X]
    {U : Set X} (hU : IsOpen U) : PerfectSpace U := by
  refine perfectSpace_iff_forall_not_isolated.mpr fun ⟨x, hx⟩ ↦ neBot_iff.mpr fun hbot ↦ ?_
  have hopen_pt : IsOpen ({⟨x, hx⟩} : Set U) :=
    (isOpen_singleton_iff_punctured_nhds _).mpr hbot
  have hopen_X : IsOpen ({x} : Set X) := by
    simpa using hU.isOpenMap_subtype_val _ hopen_pt
  exact (PerfectSpace.not_isolated x).ne ((isOpen_singleton_iff_punctured_nhds x).mp hopen_X)

private lemma galvin_split_step {X : Type*} [MetricSpace X] [PerfectSpace X]
    {G : Set (X × X)} (hG_baire : BaireMeasurableSet G)
    (hnonmeagre : ∀ U : Set X, IsOpen U → U.Nonempty →
      ¬ IsMeagre (Prod.map (Subtype.val : U → X) (Subtype.val : U → X) ⁻¹' G))
    {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (B : Bool → Set X) (D : ℕ → Set (X × X)),
      (∀ b, IsOpen (B b) ∧ (B b).Nonempty ∧ closure (B b) ⊆ U ∧ Metric.ediam (B b) ≤ ε) ∧
      Disjoint (B false) (B true) ∧
      (∀ m, IsOpen (D m) ∧ Dense (D m)) ∧
      (B false ×ˢ B true) ∩ ⋂ m, D m ⊆ G := by
  -- Step 1: Approximate `φ ⁻¹' G` by a nonempty open rectangle `U₀ ×ˢ U₁` up to a meagre error.
  let φ : U × U → X × X := Prod.map Subtype.val Subtype.val
  have hφ_cont : Continuous φ := continuous_subtype_val.prodMap continuous_subtype_val
  have hφ_open : IsOpenMap φ := hU.isOpenMap_subtype_val.prodMap hU.isOpenMap_subtype_val
  have hφ_ind : Topology.IsInducing φ :=
    (hU.isOpenEmbedding_subtypeVal.isEmbedding.prodMap
      hU.isOpenEmbedding_subtypeVal.isEmbedding).isInducing
  obtain ⟨V, hVo, hGV⟩ := (hG_baire.preimage hφ_cont hφ_open).residualEq_isOpen
  have hVne : V.Nonempty := by
    by_contra hVe
    rw [not_nonempty_iff_eq_empty] at hVe
    subst hVe
    refine hnonmeagre U hU hUne ?_
    exact Filter.mem_of_superset (Filter.eventuallyEqSet_iff.mp hGV) fun p hp ↦ by simpa using hp
  obtain ⟨⟨u₀, u₁⟩, huV⟩ := hVne
  obtain ⟨W₀, W₁, hW₀o, hW₁o, hu₀W, hu₁W, hWsub⟩ := isOpen_prod_iff.mp hVo u₀ u₁ huV
  let U₀ : Set X := Subtype.val '' W₀
  let U₁ : Set X := Subtype.val '' W₁
  have hU₀o : IsOpen U₀ := hU.isOpenMap_subtype_val _ hW₀o
  have hU₁o : IsOpen U₁ := hU.isOpenMap_subtype_val _ hW₁o
  have hU₀sub : U₀ ⊆ U := Subtype.coe_image_subset U W₀
  have hU₁sub : U₁ ⊆ U := Subtype.coe_image_subset U W₁
  have hM_sub : IsMeagre ((W₀ ×ˢ W₁) \ (φ ⁻¹' G)) := by
    have hres : {p : U × U | p ∈ φ ⁻¹' G ↔ p ∈ V} ∈ residual (U × U) :=
      Filter.eventuallyEqSet_iff.mp hGV
    refine Filter.mem_of_superset hres fun p hp hmem ↦ ?_
    exact hmem.2 (hp.mpr (hWsub hmem.1))
  have hM : IsMeagre ((U₀ ×ˢ U₁) \ G) := by
    have himg : φ '' ((W₀ ×ˢ W₁) \ (φ ⁻¹' G)) = (U₀ ×ˢ U₁) \ G := by
      ext ⟨x, y⟩
      simp only [mem_image, Set.mem_sdiff, mem_prod, mem_preimage, φ, Prod.map_apply,
        Prod.mk.injEq, U₀, U₁, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨⟨ha, hb⟩, habG⟩, rfl, rfl⟩
        exact ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, habG⟩
      · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, habG⟩
        exact ⟨a, b, ⟨⟨ha, hb⟩, habG⟩, rfl, rfl⟩
    rw [← himg]
    exact hφ_ind.isMeagre_image hM_sub
  -- Step 2: Cover `(U₀ ×ˢ U₁) \ G` by countably many nowhere dense closed sets via `D m`.
  obtain ⟨T, hTo, hTd, hTc, hT⟩ := mem_residual_iff.mp hM
  obtain ⟨D, hD⟩ := (hTc.insert univ).exists_eq_range (insert_nonempty _ _)
  have hDT (m : ℕ) : D m = univ ∨ D m ∈ T := by
    rw [← mem_insert_iff, hD]
    exact mem_range_self m
  have hDo : ∀ m, IsOpen (D m) := fun m ↦ (hDT m).elim (fun h ↦ h ▸ isOpen_univ) (hTo _)
  have hDd : ∀ m, Dense (D m) := fun m ↦ (hDT m).elim (fun h ↦ h ▸ dense_univ) (hTd _)
  have hDG : (U₀ ×ˢ U₁) ∩ ⋂ m, D m ⊆ G := by
    rintro ⟨x, y⟩ ⟨hxyU, hxyD⟩
    by_contra hxyG
    refine hT (fun s hs ↦ ?_) ⟨hxyU, hxyG⟩
    obtain ⟨m, rfl⟩ : s ∈ range D := hD ▸ mem_insert_of_mem _ hs
    exact mem_iInter.mp hxyD m
  -- Step 3: Shrink `U₀` and `U₁` around distinct points into disjoint balls of diameter `≤ ε`.
  have hx₀ : u₀.1 ∈ U₀ := ⟨u₀, hu₀W, rfl⟩
  have hy₁ : u₁.1 ∈ U₁ := ⟨u₁, hu₁W, rfl⟩
  obtain ⟨x₁, hx₁, hxne⟩ : ∃ x₁ ∈ U₁, x₁ ≠ u₀.1 := by
    by_cases h : u₁.1 = u₀.1
    · have hmem : U₁ \ {u₀.1} ∈ 𝓝[≠] u₀.1 :=
        sdiff_mem_nhdsWithin_compl (hU₁o.mem_nhds (h ▸ hy₁)) {u₀.1}
      obtain ⟨x₁, hx₁, hne⟩ := (PerfectSpace.not_isolated u₀.1).nonempty_of_mem hmem
      exact ⟨x₁, hx₁, hne⟩
    · exact ⟨u₁.1, hy₁, h⟩
  have hsmall (z : X) {W : Set X} (hWo : IsOpen W) (hz : z ∈ W) (r : ℝ≥0∞) (hr : 0 < r) :
      ∃ B : Set X, IsOpen B ∧ z ∈ B ∧ closure B ⊆ W ∧ B ⊆ Metric.eball z r := by
    obtain ⟨t, ht, htc, htW⟩ := exists_mem_nhds_isClosed_subset (hWo.mem_nhds hz)
    refine ⟨interior t ∩ Metric.eball z r, isOpen_interior.inter Metric.isOpen_eball,
      ⟨mem_interior_iff_mem_nhds.mpr ht, Metric.mem_eball_self hr⟩,
      (htc.closure_subset_iff.mpr (inter_subset_left.trans interior_subset)).trans htW,
      inter_subset_right⟩
  have hd : 0 < edist u₀.1 x₁ := edist_pos.mpr hxne.symm
  let r : ℝ≥0∞ := min (edist u₀.1 x₁ / 2) (ε / 2)
  have hr : 0 < r := lt_min (ENNReal.half_pos hd.ne') (ENNReal.half_pos hε.ne')
  obtain ⟨B₀, hB₀o, hx₀B, hB₀cl, hB₀r⟩ := hsmall u₀.1 hU₀o hx₀ r hr
  obtain ⟨B₁, hB₁o, hx₁B, hB₁cl, hB₁r⟩ := hsmall x₁ hU₁o hx₁ r hr
  have h2r : 2 * r ≤ ε :=
    calc 2 * r ≤ 2 * (ε / 2) := by gcongr; exact min_le_right _ _
      _ = ε := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hdiam {z : X} {B : Set X} (hB : B ⊆ Metric.eball z r) : Metric.ediam B ≤ ε :=
    ((Metric.ediam_mono hB).trans Metric.ediam_eball_le).trans h2r
  refine ⟨fun b ↦ cond b B₁ B₀, D, fun b ↦ ?_, ?_, fun m ↦ ⟨hDo m, hDd m⟩, ?_⟩
  · cases b
    · exact ⟨hB₀o, ⟨u₀.1, hx₀B⟩, hB₀cl.trans hU₀sub, hdiam hB₀r⟩
    · exact ⟨hB₁o, ⟨x₁, hx₁B⟩, hB₁cl.trans hU₁sub, hdiam hB₁r⟩
  · refine (Metric.eball_disjoint ?_).mono hB₀r hB₁r
    exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans (ENNReal.add_halves _).le
  · refine Subset.trans ?_ hDG
    refine inter_subset_inter_left _ (prod_mono ?_ ?_)
    · exact subset_closure.trans hB₀cl
    · exact subset_closure.trans hB₁cl

private def GalvinGood {X : Type*} [TopologicalSpace X] (j : ℕ)
    (S : List Bool → Set X) (D : List Bool → ℕ → Set (X × X)) : Prop :=
  (∀ l : List Bool, l.length = j → IsOpen (S l) ∧ (S l).Nonempty) ∧
  (∀ l' : List Bool, l'.length < j → ∀ m : ℕ, IsOpen (D l' m) ∧ Dense (D l' m))

private abbrev GalvinState (X : Type*) [TopologicalSpace X] (j : ℕ) :=
  {p : (List Bool → Set X) × (List Bool → ℕ → Set (X × X)) // GalvinGood j p.1 p.2}

private lemma galvin_step {X : Type*} [MetricSpace X] [PerfectSpace X]
    {G : Set (X × X)} (hG_baire : BaireMeasurableSet G)
    (hnonmeagre : ∀ U : Set X, IsOpen U → U.Nonempty →
      ¬ IsMeagre (Prod.map (Subtype.val : U → X) (Subtype.val : U → X) ⁻¹' G))
    {j : ℕ} (st : GalvinState X j) :
    ∃ st' : GalvinState X (j + 1),
      (∀ l' : List Bool, l'.length < j → ∀ m : ℕ, st'.1.2 l' m = st.1.2 l' m) ∧
      (∀ (l : List Bool) (b : Bool), l.length = j → closure (st'.1.1 (b :: l)) ⊆ st.1.1 l) ∧
      (∀ (l : List Bool) (b : Bool), l.length = j →
        Metric.ediam (st'.1.1 (b :: l)) ≤ ((j : ℝ≥0∞) + 1)⁻¹) ∧
      (∀ l : List Bool, l.length = j → Disjoint (st'.1.1 (false :: l)) (st'.1.1 (true :: l))) ∧
      (∀ l : List Bool, l.length = j →
        (st'.1.1 (false :: l) ×ˢ st'.1.1 (true :: l)) ∩ ⋂ m, st'.1.2 l m ⊆ G) ∧
      (∀ l' : List Bool, l'.length ≤ j → ∀ m ≤ j, ∀ w₀ w₁ : List Bool,
        w₀.length = j + 1 → w₁.length = j + 1 → w₀ ≠ w₁ →
        st'.1.1 w₀ ×ˢ st'.1.1 w₁ ⊆ st'.1.2 l' m) := by
  classical
  -- Step 1: Split each length-`j` open piece into disjoint children and dense open error sets.
  choose! W D_new hW hWdisj hD_new hDG using
    fun (l : List Bool) (hl : l.length = j) ↦
      galvin_split_step hG_baire hnonmeagre (st.2.1 l hl).1 (st.2.1 l hl).2
        (ε := ((j : ℝ≥0∞) + 1)⁻¹) (by simp)
  let D' : List Bool → ℕ → Set (X × X) := fun l' m ↦
    if l'.length = j then D_new l' m else st.1.2 l' m
  have hD'_lt {l' : List Bool} (hl' : l'.length < j) (m : ℕ) : D' l' m = st.1.2 l' m := by
    simp [D', hl'.ne]
  have hD'_eq {l' : List Bool} (hl' : l'.length = j) (m : ℕ) : D' l' m = D_new l' m := by
    simp [D', hl']
  have hD'_good {l' : List Bool} (hl' : l'.length ≤ j) (m : ℕ) :
      IsOpen (D' l' m) ∧ Dense (D' l' m) := by
    rcases lt_or_eq_of_le hl' with hlt | heq
    · rw [hD'_lt hlt]
      exact st.2.2 l' hlt m
    · rw [hD'_eq heq]
      exact hD_new l' heq m
  -- Step 2: Shrink all `(j + 1)`-level pieces together so distinct pairs avoid error complements.
  let I := {l : List Bool // l.length = j + 1}
  have hIfin : Finite I := (List.finite_length_eq Bool (j + 1)).to_subtype
  let J := {l' : List Bool // l'.length ≤ j}
  have hJset : {l' : List Bool | l'.length ≤ j}.Finite := by
    have heq : {l' : List Bool | l'.length ≤ j} =
        ⋃ k ∈ Set.Iic j, {l' : List Bool | l'.length = k} := by
      ext l'
      simp
    rw [heq]
    exact (finite_le_nat j).biUnion fun k _ ↦ List.finite_length_eq Bool k
  have hJfin : Finite J := hJset.to_subtype
  let C := J × Fin (j + 1)
  have hCfin : Finite C := inferInstance
  let e : (Fin 2 → X) ≃ₜ X × X := Homeomorph.finTwoArrow
  let U : C → Set (Fin 2 → X) := fun c ↦ e ⁻¹' D' c.1.1 c.2
  have hUo : ∀ c : C, IsOpen (U c) := fun c ↦ (hD'_good c.1.2 c.2).1.preimage e.continuous
  have hUd : ∀ c : C, Dense (U c) := fun c ↦
    (hD'_good c.1.2 c.2).2.preimage e.isOpenMap
  have hlen (l : I) : l.1.tail.length = j := by simp [l.2]
  obtain ⟨W', hW'o, hW'ne, hW'W, hW'⟩ := TauCeti.exists_forall_univ_pi_subset
    (V := fun l : I ↦ W l.1.tail l.1.headI) (fun l ↦ (hW _ (hlen l) _).1)
    (fun l ↦ (hW _ (hlen l) _).2.1) (κ := fun _ : C ↦ Fin 2)
    (U := U) hUo hUd
  let S' : List Bool → Set X := fun l ↦ if h : l.length = j + 1 then W' ⟨l, h⟩ else ∅
  have hS' (l : List Bool) (h : l.length = j + 1) : S' l = W' ⟨l, h⟩ := by simp [S', h]
  have hS'W (l : List Bool) (b : Bool) (hl : l.length = j) : S' (b :: l) ⊆ W l b := by
    rw [hS' _ (by simp [hl])]
    exact hW'W _
  let st' : GalvinState X (j + 1) :=
    ⟨(S', D'),
      ⟨fun l hl ↦ ⟨by dsimp; rw [hS' l hl]; exact hW'o _, by dsimp; rw [hS' l hl]; exact hW'ne _⟩,
       fun l' hl' m ↦ hD'_good (Nat.lt_succ_iff.mp hl') m⟩⟩
  refine ⟨st', fun l' hl' m ↦ hD'_lt hl' m, ?_, ?_, ?_, ?_, ?_⟩
  · intro l b hl
    exact (closure_mono (hS'W l b hl)).trans (hW l hl b).2.2.1
  · intro l b hl
    exact (Metric.ediam_mono (hS'W l b hl)).trans (hW l hl b).2.2.2
  · intro l hl
    exact (hWdisj l hl).mono (hS'W l false hl) (hS'W l true hl)
  · intro l hl
    have hD_iInter : (⋂ m, D' l m) = ⋂ m, D_new l m := by
      ext p
      simp [hD'_eq hl]
    change (S' (false :: l) ×ˢ S' (true :: l)) ∩ ⋂ m, D' l m ⊆ G
    rw [hD_iInter]
    exact Subset.trans (inter_subset_inter_left _ (prod_mono (hS'W l false hl) (hS'W l true hl)))
      (hDG l hl)
  · intro l' hl' m hm w₀ w₁ hw₀ hw₁ hne ⟨x₀, x₁⟩ ⟨hx₀, hx₁⟩
    let t : Fin 2 → I := ![⟨w₀, hw₀⟩, ⟨w₁, hw₁⟩]
    have ht : Injective t := by
      intro i₁ i₂ hii'
      fin_cases i₁ <;> fin_cases i₂
      · rfl
      · exact False.elim (hne (congrArg Subtype.val hii'))
      · exact False.elim (hne (congrArg Subtype.val hii').symm)
      · rfl
    change x₀ ∈ S' w₀ at hx₀
    change x₁ ∈ S' w₁ at hx₁
    have hpi : e.symm (x₀, x₁) ∈ univ.pi fun k ↦ W' (t k) := by
      intro k _
      fin_cases k
      · simpa [e, t, hS' w₀ hw₀] using hx₀
      · simpa [e, t, hS' w₁ hw₁] using hx₁
    have hmemU := hW' (⟨l', hl'⟩, ⟨m, Nat.lt_succ_of_le hm⟩) t ht hpi
    simpa [U, e] using hmemU

private lemma exists_cantor_injection_homogeneous_case2 {X : Type*}
    [MetricSpace X] [CompleteSpace X] [PerfectSpace X] [Nonempty X] {G : Set (X × X)}
    (hG_symm : ∀ ⦃x y : X⦄, (x, y) ∈ G → (y, x) ∈ G) (hG_baire : BaireMeasurableSet G)
    (hnonmeagre : ∀ U : Set X, IsOpen U → U.Nonempty →
      ¬ IsMeagre (Prod.map (Subtype.val : U → X) (Subtype.val : U → X) ⁻¹' G)) :
    ∃ f : (ℕ → Bool) → X, Continuous f ∧ Injective f ∧
      ∀ a b : ℕ → Bool, a ≠ b → (f a, f b) ∈ G := by
  -- Step 1: Iterate `galvin_step` to build a nested Cantor scheme `A` and error sequence `D`.
  let root : GalvinState X 0 :=
    ⟨(fun _ ↦ univ, fun _ _ ↦ univ),
      ⟨fun _ _ ↦ ⟨isOpen_univ, univ_nonempty⟩, fun _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩⟩
  let next (j : ℕ) (st : GalvinState X j) : GalvinState X (j + 1) :=
    (galvin_step hG_baire hnonmeagre st).choose
  let lvl : ∀ j : ℕ, GalvinState X j := fun j ↦ Nat.rec root next j
  have hlvl_succ (j : ℕ) : lvl (j + 1) = next j (lvl j) := rfl
  have hspec (j : ℕ) := (galvin_step hG_baire hnonmeagre (lvl j)).choose_spec
  let A : List Bool → Set X := fun l ↦ (lvl l.length).1.1 l
  have hAne (l : List Bool) : (A l).Nonempty := ((lvl l.length).2.1 l rfl).2
  have hAcons (b : Bool) (l : List Bool) :
      A (b :: l) = (next l.length (lvl l.length)).1.1 (b :: l) := rfl
  -- Step 2: Extract the continuous injective induced map `f : (ℕ → Bool) → X`.
  have hanti : ClosureAntitone A := fun l b ↦ by
    rw [hAcons]
    exact (hspec l.length).2.1 l b rfl
  have hdiam : VanishingDiam A := fun x ↦ by
    have hle (l : List Bool) : Metric.ediam (A l) ≤ (l.length : ℝ≥0∞)⁻¹ := by
      cases l with
      | nil => simp
      | cons b l =>
        rw [hAcons, List.length_cons, Nat.cast_succ]
        exact (hspec l.length).2.2.1 l b rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ bot_le) fun n ↦ ?_
    simpa [PiNat.res_length] using hle (PiNat.res x n)
  have hdisj : CantorScheme.Disjoint A := by
    rintro l (_ | _) (_ | _) hab <;> try contradiction
    · change Disjoint ((next l.length (lvl l.length)).1.1 (false :: l))
        ((next l.length (lvl l.length)).1.1 (true :: l))
      exact (hspec l.length).2.2.2.1 l rfl
    · change Disjoint ((next l.length (lvl l.length)).1.1 (true :: l))
        ((next l.length (lvl l.length)).1.1 (false :: l))
      exact ((hspec l.length).2.2.2.1 l rfl).symm
  have hdom (x : ℕ → Bool) : x ∈ (inducedMap A).1 := by
    rw [hanti.map_of_vanishingDiam hdiam hAne]
    exact mem_univ x
  let f : (ℕ → Bool) → X := fun x ↦ (inducedMap A).2 ⟨x, hdom x⟩
  have hf_cont : Continuous f := hdiam.map_continuous.comp (by fun_prop)
  have hf_inj : Injective f := fun x y hxy ↦ by simpa using hdisj.map_injective hxy
  have hf_mem (x : ℕ → Bool) (n : ℕ) : f x ∈ A (PiNat.res x n) := map_mem ⟨x, hdom x⟩ n
  -- Step 3: Verify `(f a, f b) ∈ G` for `a ≠ b` at their first differing bit using symmetry.
  have hD_stable (l : List Bool) (m : ℕ) :
      ∀ k ≥ l.length + 1, (lvl k).1.2 l m = (lvl (l.length + 1)).1.2 l m := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [hlvl_succ, (hspec k).1 l (by omega) m, ih]
  have hf_dir : ∀ a b : ℕ → Bool, a ≠ b →
      a (PiNat.firstDiff a b) = false → b (PiNat.firstDiff a b) = true → (f a, f b) ∈ G := by
    intro a b hab ha0 hb1
    set i := PiNat.firstDiff a b
    let l := PiNat.res a i
    have hl_len : l.length = i := PiNat.res_length a i
    have hl_b : PiNat.res b i = l := PiNat.res_eq_res.mpr fun k hk ↦
      (PiNat.apply_eq_of_lt_firstDiff hk).symm
    have hfa : f a ∈ (next i (lvl i)).1.1 (false :: l) := by
      have h := hf_mem a (i + 1)
      rwa [PiNat.res_succ, ha0, hAcons, hl_len] at h
    have hfb : f b ∈ (next i (lvl i)).1.1 (true :: l) := by
      have h := hf_mem b (i + 1)
      rwa [PiNat.res_succ, hb1, hl_b, hAcons, hl_len] at h
    refine (hspec i).2.2.2.2.1 l hl_len ⟨⟨hfa, hfb⟩, mem_iInter.mpr fun m ↦ ?_⟩
    let j := max i m
    let w₀ := PiNat.res a (j + 1)
    let w₁ := PiNat.res b (j + 1)
    have hw₀ : w₀.length = j + 1 := PiNat.res_length a (j + 1)
    have hw₁ : w₁.length = j + 1 := PiNat.res_length b (j + 1)
    have hwne : w₀ ≠ w₁ := fun hweq ↦
      PiNat.apply_firstDiff_ne hab (PiNat.res_eq_res.mp hweq (by omega))
    have hfa_j : f a ∈ (galvin_step hG_baire hnonmeagre (lvl j)).choose.1.1 w₀ := by
      have h := hf_mem a (j + 1)
      change f a ∈ (lvl (PiNat.res a (j + 1)).length).1.1 w₀ at h
      rw [PiNat.res_length] at h
      exact h
    have hfb_j : f b ∈ (galvin_step hG_baire hnonmeagre (lvl j)).choose.1.1 w₁ := by
      have h := hf_mem b (j + 1)
      change f b ∈ (lvl (PiNat.res b (j + 1)).length).1.1 w₁ at h
      rw [PiNat.res_length] at h
      exact h
    have hmem_j := (hspec j).2.2.2.2.2 l (by omega) m (le_max_right i m) w₀ w₁ hw₀ hw₁ hwne
      (Set.mk_mem_prod hfa_j hfb_j)
    change (f a, f b) ∈ (lvl (j + 1)).1.2 l m at hmem_j
    change (f a, f b) ∈ (lvl (i + 1)).1.2 l m
    rwa [← hl_len, ← hD_stable l m (j + 1) (by omega)]
  refine ⟨f, hf_cont, hf_inj, fun a b hab ↦ ?_⟩
  have hne := PiNat.apply_firstDiff_ne hab
  cases ha : a (PiNat.firstDiff a b) <;> cases hb : b (PiNat.firstDiff a b)
  · exact False.elim (hne (ha.trans hb.symm))
  · exact hf_dir a b hab ha hb
  · exact hG_symm (hf_dir b a hab.symm (by simpa [PiNat.firstDiff_comm] using hb)
      (by simpa [PiNat.firstDiff_comm] using ha))
  · exact False.elim (hne (ha.trans hb.symm))

/-- **Galvin's partition theorem for pairs**: let `X` be a nonempty perfect completely metrizable
space and let `G ⊆ X × X` be a symmetric set with the property of Baire (`BaireMeasurableSet G`).
Then there exists a continuous injection `f : (ℕ → Bool) → X` whose range is homogeneous for `G`,
meaning either `(f a, f b) ∈ G` for all `a ≠ b` or `(f a, f b) ∉ G` for all `a ≠ b`. -/
theorem exists_cantor_injection_homogeneous_of_baireMeasurableSet
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X]
    [PerfectSpace X] [Nonempty X] {G : Set (X × X)}
    (hG_symm : ∀ ⦃x y : X⦄, (x, y) ∈ G → (y, x) ∈ G)
    (hG_baire : BaireMeasurableSet G) :
    ∃ f : (ℕ → Bool) → X, Continuous f ∧ Injective f ∧
      ((∀ a b : ℕ → Bool, a ≠ b → (f a, f b) ∈ G) ∨
        (∀ a b : ℕ → Bool, a ≠ b → (f a, f b) ∉ G)) := by
  by_cases hmeagre : ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      IsMeagre (Prod.map (Subtype.val : U → X) (Subtype.val : U → X) ⁻¹' G)
  · obtain ⟨U, hU, hUne, hMU⟩ := hmeagre
    have : TopologicalSpace.IsCompletelyMetrizableSpace U := hU.isCompletelyMetrizableSpace
    have : PerfectSpace U := isOpen_perfectSpace hU
    have : Nonempty U := hUne.to_subtype
    obtain ⟨g, hg_cont, hg_inj, hg_miss⟩ := TauCeti.mycielski_prod hMU
    refine ⟨Subtype.val ∘ g, continuous_subtype_val.comp hg_cont,
      Subtype.val_injective.comp hg_inj, Or.inr fun a b hab hmem ↦ ?_⟩
    exact hg_miss a b hab hmem
  · push Not at hmeagre
    let := TopologicalSpace.upgradeIsCompletelyMetrizable X
    obtain ⟨f, hf_cont, hf_inj, hf_in⟩ :=
      exists_cantor_injection_homogeneous_case2 hG_symm hG_baire hmeagre
    exact ⟨f, hf_cont, hf_inj, Or.inl hf_in⟩

end GalvinPartitionTheorem

end Descriptive

namespace SimpleGraph

section BorelGraphGalvin

open Descriptive

private lemma isCantorSet_range_of_continuous_injective {X : Type*} [TopologicalSpace X]
    [T2Space X] {f : (ℕ → Bool) → X} (hf : Continuous f) (hinj : Injective f) :
    IsCantorSet (Set.range f) := by
  let hemb : IsClosedEmbedding f := hf.isClosedEmbedding hinj
  exact isCantorSet_of_homeomorph_cantorSpace ⟨hemb.isEmbedding.toHomeomorph.symm⟩

private lemma isClique_or_isIndepSet_range {X Y : Type*} {G : SimpleGraph Y} {f : X → Y}
    (hf : (∀ a b, a ≠ b → G.Adj (f a) (f b)) ∨ (∀ a b, a ≠ b → ¬ G.Adj (f a) (f b))) :
    G.IsClique (Set.range f) ∨ G.IsIndepSet (Set.range f) := by
  rcases hf with hcl | hind
  · exact Or.inl fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ hab ↦ by
      subst ha hb
      exact hcl a b fun heq ↦ hab (congrArg f heq)
  · exact Or.inr fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ hab ↦ by
      subst ha hb
      exact hind a b fun heq ↦ hab (congrArg f heq)

/-- Pulling back a Borel simple graph along a measurable map yields a Borel simple graph. -/
theorem IsBorelGraph.comap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {G : SimpleGraph Y} (hG : G.IsBorelGraph) {f : X → Y} (hf : Measurable f) :
    (G.comap f).IsBorelGraph := by
  rw [SimpleGraph.isBorelGraph_iff]
  change MeasurableSet (Prod.map f f ⁻¹' {p : Y × Y | G.Adj p.1 p.2})
  exact hG.measurableSet_adj.preimage (hf.prodMap hf)

/-- **Galvin's partition theorem for Borel simple graphs (injection form)**: every Borel simple
graph on a nonempty perfect Polish Borel space admits a continuous injection of Cantor space
`ℕ → Bool` whose range is either a clique or an independent set. -/
theorem IsBorelGraph.exists_cantor_injection_isClique_or_isIndepSet {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [PerfectSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {G : SimpleGraph X} (hG : G.IsBorelGraph) :
    ∃ f : (ℕ → Bool) → X, Continuous f ∧ Injective f ∧
      (G.IsClique (Set.range f) ∨ G.IsIndepSet (Set.range f)) := by
  let R : Set (X × X) := {p : X × X | G.Adj p.1 p.2}
  have hsymm : ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, x) ∈ R := fun _ _ h ↦ h.symm
  have hbaire : BaireMeasurableSet R := hG.measurableSet_adj.baireMeasurableSet
  obtain ⟨f, hf_cont, hf_inj, hf_hom⟩ :=
    exists_cantor_injection_homogeneous_of_baireMeasurableSet hsymm hbaire
  exact ⟨f, hf_cont, hf_inj, isClique_or_isIndepSet_range hf_hom⟩

/-- **Galvin's partition theorem for Borel simple graphs (Cantor set form)**: every Borel simple
graph on a nonempty perfect Polish Borel space admits a Cantor subset (`Descriptive.IsCantorSet`)
that is either a clique or an independent set. -/
theorem IsBorelGraph.exists_isCantorSet_isClique_or_isIndepSet {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [PerfectSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {G : SimpleGraph X} (hG : G.IsBorelGraph) :
    ∃ C : Set X, IsCantorSet C ∧ (G.IsClique C ∨ G.IsIndepSet C) := by
  obtain ⟨f, hf_cont, hf_inj, hhom⟩ := hG.exists_cantor_injection_isClique_or_isIndepSet
  exact ⟨Set.range f, isCantorSet_range_of_continuous_injective hf_cont hf_inj, hhom⟩

/-- **Galvin's partition theorem on uncountable analytic subsets of Polish spaces**: every
uncountable analytic subset `A` of a Polish Borel space equipped with a Borel simple graph `G`
contains a Cantor subset `C ⊆ A` (`Descriptive.IsCantorSet C`) that is either a `G`-clique or a
`G`-independent set. -/
theorem IsBorelGraph.exists_isCantorSet_subset_isClique_or_isIndepSet_of_analyticSet
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : SimpleGraph X} (hG : G.IsBorelGraph) {A : Set X}
    (hA : MeasureTheory.AnalyticSet A) (hunc : ¬ A.Countable) :
    ∃ C : Set X, C ⊆ A ∧ IsCantorSet C ∧ (G.IsClique C ∨ G.IsIndepSet C) := by
  obtain ⟨g, hgA, hg_cont, hg_inj⟩ := hA.exists_nat_bool_injection_of_not_countable hunc
  have hG' : (G.comap g).IsBorelGraph := hG.comap hg_cont.measurable
  obtain ⟨f, hf_cont, hf_inj, hhom⟩ := hG'.exists_cantor_injection_isClique_or_isIndepSet
  refine ⟨Set.range (g ∘ f), (Set.range_comp_subset_range f g).trans hgA,
    isCantorSet_range_of_continuous_injective (hg_cont.comp hf_cont) (hg_inj.comp hf_inj), ?_⟩
  rcases hhom with hcl | hind
  · exact Or.inl fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ hab ↦ by
      subst ha hb
      exact hcl ⟨a, rfl⟩ ⟨b, rfl⟩ fun heq ↦ hab (congrArg g heq)
  · exact Or.inr fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ hab ↦ by
      subst ha hb
      exact hind ⟨a, rfl⟩ ⟨b, rfl⟩ fun heq ↦ hab (congrArg g heq)

/-- **Galvin's partition theorem on uncountable Borel subsets of Polish spaces**: every uncountable
Borel subset `A` of a Polish Borel space equipped with a Borel simple graph `G` contains a Cantor
subset `C ⊆ A` (`Descriptive.IsCantorSet C`) that is either a `G`-clique or a `G`-independent set.
-/
theorem IsBorelGraph.exists_isCantorSet_subset_isClique_or_isIndepSet_of_measurableSet
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : SimpleGraph X} (hG : G.IsBorelGraph) {A : Set X}
    (hA : MeasurableSet A) (hunc : ¬ A.Countable) :
    ∃ C : Set X, C ⊆ A ∧ IsCantorSet C ∧ (G.IsClique C ∨ G.IsIndepSet C) :=
  hG.exists_isCantorSet_subset_isClique_or_isIndepSet_of_analyticSet hA.analyticSet hunc

/-- **Galvin's partition theorem on uncountable Borel subsets (perfect set form)**: every
uncountable Borel subset `A` of a Polish Borel space equipped with a Borel simple graph `G`
contains a nonempty perfect subset `P ⊆ A` that is either a `G`-clique or a `G`-independent set. -/
theorem IsBorelGraph.exists_nonempty_perfect_subset_isClique_or_isIndepSet_of_measurableSet
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : SimpleGraph X} (hG : G.IsBorelGraph) {A : Set X}
    (hA : MeasurableSet A) (hunc : ¬ A.Countable) :
    ∃ P : Set X, P ⊆ A ∧ P.Nonempty ∧ Perfect P ∧ (G.IsClique P ∨ G.IsIndepSet P) := by
  obtain ⟨C, hCA, hC, hhom⟩ :=
    hG.exists_isCantorSet_subset_isClique_or_isIndepSet_of_measurableSet hA hunc
  exact ⟨C, hCA, hC.nonempty, hC.perfect, hhom⟩

end BorelGraphGalvin

end SimpleGraph

namespace Descriptive

section WitnessesAndSharpness

/-- First-coordinate agreement graph on Cantor space `ℕ → Bool`: two distinct sequences are
adjacent if and only if they agree at coordinate `0`. -/
@[expose] def firstCoordEqGraph : SimpleGraph (ℕ → Bool) where
  Adj x y := x ≠ y ∧ x 0 = y 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma firstCoordEqGraph_def (x y : ℕ → Bool) :
    firstCoordEqGraph.Adj x y = (x ≠ y ∧ x 0 = y 0) := rfl

@[simp, grind =]
lemma firstCoordEqGraph_adj {x y : ℕ → Bool} :
    firstCoordEqGraph.Adj x y ↔ x ≠ y ∧ x 0 = y 0 := Iff.rfl

/-- `Descriptive.firstCoordEqGraph` is a Borel simple graph on Cantor space `ℕ → Bool`. -/
theorem isBorelGraph_firstCoordEqGraph : firstCoordEqGraph.IsBorelGraph := by
  rw [SimpleGraph.isBorelGraph_iff]
  have heq : {p : (ℕ → Bool) × (ℕ → Bool) | firstCoordEqGraph.Adj p.1 p.2} =
      {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = p.2}ᶜ ∩
        {p : (ℕ → Bool) × (ℕ → Bool) | p.1 0 = p.2 0} := by
    ext p
    simp [firstCoordEqGraph_adj]
  rw [heq]
  refine (measurableSet_eq_fun measurable_fst measurable_snd).compl.inter ?_
  exact measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
    ((measurable_pi_apply 0).comp measurable_snd)

private lemma isCantorSet_and_isClique_wordCylinder_false :
    IsCantorSet (PiNat.wordCylinder [false]) ∧
      firstCoordEqGraph.IsClique (PiNat.wordCylinder [false]) := by
  refine ⟨?_, ?_⟩
  · rw [← PiNat.range_prependWord]
    exact isCantorSet_of_homeomorph_cantorSpace
      ⟨(PiNat.isClosedEmbedding_prependWord [false]).isEmbedding.toHomeomorph.symm⟩
  · intro x hx y hy hxy
    rw [PiNat.mem_wordCylinder_iff] at hx hy
    exact ⟨hxy, (hx 0 (by simp)).trans (hy 0 (by simp)).symm⟩

/-- `Descriptive.firstCoordEqGraph` admits an explicit Cantor clique, namely the cylinder
`PiNat.wordCylinder [false]`. -/
theorem exists_cantor_clique_firstCoordEqGraph :
    ∃ C : Set (ℕ → Bool), IsCantorSet C ∧ firstCoordEqGraph.IsClique C :=
  ⟨PiNat.wordCylinder [false], isCantorSet_and_isClique_wordCylinder_false⟩

/-- Explicit Cantor clique `{x : ℕ → Bool | x 0 = false}` for
`Descriptive.firstCoordEqGraph`. -/
theorem isCantorSet_and_isClique_zero_firstCoordEqGraph :
    IsCantorSet {x : ℕ → Bool | x 0 = false} ∧
      firstCoordEqGraph.IsClique {x : ℕ → Bool | x 0 = false} := by
  have heq : {x : ℕ → Bool | x 0 = false} = PiNat.wordCylinder [false] := by
    ext x
    simp [PiNat.mem_wordCylinder_iff]
  rw [heq]
  exact isCantorSet_and_isClique_wordCylinder_false

/-- Every independent set of `Descriptive.firstCoordEqGraph` has cardinality at most `2`. -/
theorem encard_le_two_of_isIndepSet_firstCoordEqGraph {S : Set (ℕ → Bool)}
    (hS : firstCoordEqGraph.IsIndepSet S) : S.encard ≤ 2 := by
  have hinj : InjOn (fun x : ℕ → Bool ↦ x 0) S := by
    intro x hx y hy h0
    by_contra hxy
    exact hS hx hy hxy ⟨hxy, h0⟩
  calc S.encard ≤ (Set.univ : Set Bool).encard :=
        Set.encard_le_encard_of_injOn (fun _ _ ↦ Set.mem_univ _) hinj
    _ = 2 := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]; simp

/-- Every independent set of `Descriptive.firstCoordEqGraph` has at most two points, so no Cantor
set is an independent set for `Descriptive.firstCoordEqGraph`. -/
theorem not_exists_isCantorSet_isIndepSet_firstCoordEqGraph :
    ¬ ∃ C : Set (ℕ → Bool), IsCantorSet C ∧ firstCoordEqGraph.IsIndepSet C := by
  rintro ⟨C, hC, hInd⟩
  have hfin : C.Finite :=
    Set.finite_of_encard_le_coe (encard_le_two_of_isIndepSet_firstCoordEqGraph hInd)
  exact hC.not_countable hfin.countable

/-- Countably infinite Borel subset of `ℕ → Bool` consisting of indicator sequences of initial
segments `{m | m < n}`. -/
@[expose] def countableThresholdSet : Set (ℕ → Bool) :=
  Set.range fun n : ℕ ↦ fun m : ℕ ↦ decide (m < n)

lemma countableThresholdSet_def :
    countableThresholdSet = Set.range fun n : ℕ ↦ fun m : ℕ ↦ decide (m < n) := rfl

lemma mem_countableThresholdSet_iff {x : ℕ → Bool} :
    x ∈ countableThresholdSet ↔ ∃ n : ℕ, (fun m : ℕ ↦ decide (m < n)) = x :=
  Iff.rfl

/-- `Descriptive.countableThresholdSet` is countable. -/
theorem countable_countableThresholdSet : countableThresholdSet.Countable :=
  Set.countable_range _

/-- `Descriptive.countableThresholdSet` is infinite. -/
theorem infinite_countableThresholdSet : countableThresholdSet.Infinite := by
  have hinj : Injective (fun n : ℕ ↦ fun m : ℕ ↦ decide (m < n)) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := congrFun hab a
      simp [h] at this
    · have := congrFun hab b
      simp [h] at this
  exact Set.infinite_range_of_injective hinj

/-- `Descriptive.countableThresholdSet` is Borel measurable. -/
theorem measurableSet_countableThresholdSet : MeasurableSet countableThresholdSet :=
  countable_countableThresholdSet.measurableSet

/-- Sharpness for uncountability: no countable subset of a Hausdorff space can contain a Cantor
set, regardless of the graph. -/
theorem not_exists_isCantorSet_subset_of_countable {X : Type*} [TopologicalSpace X] [T2Space X]
    (G : SimpleGraph X) {A : Set X} (hA : A.Countable) :
    ¬ ∃ C : Set X, C ⊆ A ∧ IsCantorSet C ∧ (G.IsClique C ∨ G.IsIndepSet C) := by
  rintro ⟨C, hCA, hC, -⟩
  exact hC.not_countable (hA.mono hCA)

/-- `Descriptive.countableThresholdSet` is an infinite countable Borel subset of `ℕ → Bool` that
contains no Cantor clique or independent set for any simple graph. -/
theorem countableThresholdSet_sharpness_witness :
    countableThresholdSet.Infinite ∧ countableThresholdSet.Countable ∧
      MeasurableSet countableThresholdSet ∧
      ∀ G : SimpleGraph (ℕ → Bool),
        ¬ ∃ C : Set (ℕ → Bool), C ⊆ countableThresholdSet ∧ IsCantorSet C ∧
          (G.IsClique C ∨ G.IsIndepSet C) :=
  ⟨infinite_countableThresholdSet, countable_countableThresholdSet,
    measurableSet_countableThresholdSet,
    fun G ↦ not_exists_isCantorSet_subset_of_countable G countable_countableThresholdSet⟩

private lemma countable_of_isWellOrder_strictMono_real {W : Type*} {r : W → W → Prop}
    (hr : IsWellOrder W r) {f : W → ℝ} (hf : ∀ a b : W, r a b → f a < f b) : Countable W := by
  classical
  -- Step 1: Separate the non-maximal elements `M` from the at-most-singleton maximum `Mᶜ`.
  let M : Set W := {a : W | ∃ b : W, r a b}
  have hM_sub : (Mᶜ : Set W).Subsingleton := by
    intro a ha b hb
    rcases trichotomous_of r a b with h | rfl | h
    · exact False.elim (ha ⟨b, h⟩)
    · rfl
    · exact False.elim (hb ⟨a, h⟩)
  -- Step 2: Inject `M` into `ℚ` by picking a rational in `(f a, f (s a))`.
  have hsucc (a : M) : ∃ b : W, r a.1 b ∧ ∀ c : W, r a.1 c → ¬ r c b :=
    hr.wf.has_min {b : W | r a.1 b} a.2
  choose s hs_gt hs_min using hsucc
  have hrat (a : M) : ∃ q : ℚ, f a.1 < (q : ℝ) ∧ (q : ℝ) < f (s a) :=
    exists_rat_btwn (hf a.1 (s a) (hs_gt a))
  choose q hq_left hq_right using hrat
  have hq_inj : Injective q := by
    intro a₁ a₂ hq
    by_contra hne
    have hlt_ord : ∀ x y : M, r x.1 y.1 → (q x : ℝ) < q y := by
      intro x y hxy
      have hnot : ¬ r y.1 (s x) := hs_min x y.1 hxy
      have hle : f (s x) ≤ f y.1 := by
        rcases trichotomous_of r (s x) y.1 with h | heq | h
        · exact (hf _ _ h).le
        · rw [heq]
        · exact False.elim (hnot h)
      exact (hq_right x).trans (hle.trans_lt (hq_left y))
    rcases trichotomous_of r a₁.1 a₂.1 with h | heq | h
    · exact (hlt_ord a₁ a₂ h).ne (congrArg Rat.cast hq)
    · exact hne (Subtype.ext heq)
    · exact (hlt_ord a₂ a₁ h).ne (congrArg Rat.cast hq.symm)
  have hM_cnt : M.Countable := countable_coe_iff.mp hq_inj.countable
  have hMc_cnt : (Mᶜ : Set W).Countable := hM_sub.countable
  have huniv : (univ : Set W) = M ∪ Mᶜ := (union_compl_self M).symm
  rw [← countable_univ_iff, huniv]
  exact hM_cnt.union hMc_cnt

/-- **Sierpiński's 1933 graph on `ℝ`**: two real numbers are adjacent when the usual real order `<`
and a fixed well-ordering `WellOrderingRel` disagree on them. -/
@[expose] noncomputable def sierpinskiRealGraph : SimpleGraph ℝ where
  Adj x y := (x < y ∧ WellOrderingRel y x) ∨ (y < x ∧ WellOrderingRel x y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl x hlt⟩

lemma sierpinskiRealGraph_def (x y : ℝ) :
    sierpinskiRealGraph.Adj x y =
      ((x < y ∧ WellOrderingRel y x) ∨ (y < x ∧ WellOrderingRel x y)) := rfl

@[simp, grind =]
lemma sierpinskiRealGraph_adj {x y : ℝ} :
    sierpinskiRealGraph.Adj x y ↔
      (x < y ∧ WellOrderingRel y x) ∨ (y < x ∧ WellOrderingRel x y) := Iff.rfl

/-- Every clique of `Descriptive.sierpinskiRealGraph` is countable. -/
theorem countable_of_isClique_sierpinskiRealGraph {S : Set ℝ}
    (hS : sierpinskiRealGraph.IsClique S) : S.Countable := by
  let r : S → S → Prop := fun a b ↦ WellOrderingRel a.1 b.1
  have hr : IsWellOrder S r :=
    (RelEmbedding.preimage ⟨Subtype.val, Subtype.val_injective⟩ WellOrderingRel).isWellOrder
  have hf : ∀ a b : S, r a b → -(a.1) < -(b.1) := by
    intro a b hab
    have hne : a.1 ≠ b.1 := fun h ↦ irrefl_of r a (by rwa [← Subtype.ext h] at hab)
    have hadj := hS a.2 b.2 hne
    rw [sierpinskiRealGraph_adj] at hadj
    rcases hadj with ⟨_, hba⟩ | ⟨hlt, _⟩
    · exact False.elim (asymm_of WellOrderingRel hab hba)
    · exact neg_lt_neg hlt
  exact countable_coe_iff.mp (countable_of_isWellOrder_strictMono_real hr hf)

/-- Every independent set of `Descriptive.sierpinskiRealGraph` is countable. -/
theorem countable_of_isIndepSet_sierpinskiRealGraph {S : Set ℝ}
    (hS : sierpinskiRealGraph.IsIndepSet S) : S.Countable := by
  let r : S → S → Prop := fun a b ↦ WellOrderingRel a.1 b.1
  have hr : IsWellOrder S r :=
    (RelEmbedding.preimage ⟨Subtype.val, Subtype.val_injective⟩ WellOrderingRel).isWellOrder
  have hf : ∀ a b : S, r a b → a.1 < b.1 := by
    intro a b hab
    have hne : a.1 ≠ b.1 := fun h ↦ irrefl_of r a (by rwa [← Subtype.ext h] at hab)
    have hnadj := hS a.2 b.2 hne
    dsimp only at hnadj
    rw [sierpinskiRealGraph_adj] at hnadj
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact hlt
    · exact False.elim (hne heq)
    · exact False.elim (hnadj (Or.inr ⟨hgt, hab⟩))
  exact countable_coe_iff.mp (countable_of_isWellOrder_strictMono_real hr hf)

/-- `Descriptive.sierpinskiRealGraph` has no uncountable clique or independent set. -/
theorem not_exists_uncountable_homogeneous_sierpinskiRealGraph :
    ¬ ∃ S : Set ℝ, ¬ S.Countable ∧
      (sierpinskiRealGraph.IsClique S ∨ sierpinskiRealGraph.IsIndepSet S) := by
  rintro ⟨S, hunc, hcl | hind⟩
  · exact hunc (countable_of_isClique_sierpinskiRealGraph hcl)
  · exact hunc (countable_of_isIndepSet_sierpinskiRealGraph hind)

/-- No continuous injection `f : (ℕ → Bool) → ℝ` is homogeneous for
`Descriptive.sierpinskiRealGraph`. -/
theorem not_exists_cantor_injection_homogeneous_sierpinskiRealGraph :
    ¬ ∃ f : (ℕ → Bool) → ℝ, Continuous f ∧ Injective f ∧
      ((∀ a b : ℕ → Bool, a ≠ b → sierpinskiRealGraph.Adj (f a) (f b)) ∨
        (∀ a b : ℕ → Bool, a ≠ b → ¬ sierpinskiRealGraph.Adj (f a) (f b))) := by
  rintro ⟨f, hf_cont, hf_inj, hhom⟩
  have hunc : ¬ (Set.range f).Countable :=
    (SimpleGraph.isCantorSet_range_of_continuous_injective hf_cont hf_inj).not_countable
  exact not_exists_uncountable_homogeneous_sierpinskiRealGraph
    ⟨Set.range f, hunc, SimpleGraph.isClique_or_isIndepSet_range hhom⟩

/-- The adjacency set of `Descriptive.sierpinskiRealGraph` does not have the property of Baire in
`ℝ × ℝ`. -/
theorem not_baireMeasurableSet_sierpinskiRealGraph :
    ¬ BaireMeasurableSet {p : ℝ × ℝ | sierpinskiRealGraph.Adj p.1 p.2} := by
  intro hbm
  obtain ⟨f, hf_cont, hf_inj, hhom⟩ :=
    exists_cantor_injection_homogeneous_of_baireMeasurableSet
      (G := {p : ℝ × ℝ | sierpinskiRealGraph.Adj p.1 p.2})
      (fun _ _ (h : sierpinskiRealGraph.Adj _ _) ↦ h.symm) hbm
  exact not_exists_cantor_injection_homogeneous_sierpinskiRealGraph ⟨f, hf_cont, hf_inj, hhom⟩

/-- `Descriptive.sierpinskiRealGraph` is not a Borel simple graph on `ℝ`. -/
theorem not_isBorelGraph_sierpinskiRealGraph : ¬ sierpinskiRealGraph.IsBorelGraph :=
  fun h ↦ not_baireMeasurableSet_sierpinskiRealGraph h.measurableSet_adj.baireMeasurableSet

/-- Canonical continuous embedding of Cantor space `ℕ → Bool` onto the ternary Cantor set in `ℝ`.
-/
@[expose] noncomputable def cantorToReal (α : ℕ → Bool) : ℝ :=
  (cantorSetHomeomorphNatToBool.symm α : ℝ)

lemma cantorToReal_def (α : ℕ → Bool) :
    cantorToReal α = (cantorSetHomeomorphNatToBool.symm α : ℝ) := rfl

/-- Continuity of `Descriptive.cantorToReal`. -/
theorem continuous_cantorToReal : Continuous cantorToReal :=
  continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous

/-- Injectivity of `Descriptive.cantorToReal`. -/
theorem injective_cantorToReal : Injective cantorToReal :=
  Subtype.val_injective.comp cantorSetHomeomorphNatToBool.symm.injective

/-- **Sierpiński's 1933 graph pulled back to Cantor space `ℕ → Bool`** along the ternary Cantor
embedding `Descriptive.cantorToReal`. -/
@[expose] noncomputable def sierpinskiCantorGraph : SimpleGraph (ℕ → Bool) :=
  sierpinskiRealGraph.comap cantorToReal

lemma sierpinskiCantorGraph_def :
    sierpinskiCantorGraph = sierpinskiRealGraph.comap cantorToReal := rfl

@[simp, grind =]
lemma sierpinskiCantorGraph_adj {α β : ℕ → Bool} :
    sierpinskiCantorGraph.Adj α β ↔
      sierpinskiRealGraph.Adj (cantorToReal α) (cantorToReal β) := Iff.rfl

/-- Every clique of `Descriptive.sierpinskiCantorGraph` is countable. -/
theorem countable_of_isClique_sierpinskiCantorGraph {S : Set (ℕ → Bool)}
    (hS : sierpinskiCantorGraph.IsClique S) : S.Countable := by
  have himg : sierpinskiRealGraph.IsClique (cantorToReal '' S) := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne
    exact hS hα hβ (fun h ↦ hne (congrArg cantorToReal h))
  exact ((countable_of_isClique_sierpinskiRealGraph himg).preimage
    injective_cantorToReal).mono (subset_preimage_image cantorToReal S)

/-- Every independent set of `Descriptive.sierpinskiCantorGraph` is countable. -/
theorem countable_of_isIndepSet_sierpinskiCantorGraph {S : Set (ℕ → Bool)}
    (hS : sierpinskiCantorGraph.IsIndepSet S) : S.Countable := by
  have himg : sierpinskiRealGraph.IsIndepSet (cantorToReal '' S) := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne
    exact hS hα hβ (fun h ↦ hne (congrArg cantorToReal h))
  exact ((countable_of_isIndepSet_sierpinskiRealGraph himg).preimage
    injective_cantorToReal).mono (subset_preimage_image cantorToReal S)

/-- `Descriptive.sierpinskiCantorGraph` on `ℕ → Bool` has no uncountable clique or independent set.
-/
theorem not_exists_uncountable_homogeneous_sierpinskiCantorGraph :
    ¬ ∃ S : Set (ℕ → Bool), ¬ S.Countable ∧
      (sierpinskiCantorGraph.IsClique S ∨ sierpinskiCantorGraph.IsIndepSet S) := by
  rintro ⟨S, hunc, hcl | hind⟩
  · exact hunc (countable_of_isClique_sierpinskiCantorGraph hcl)
  · exact hunc (countable_of_isIndepSet_sierpinskiCantorGraph hind)

/-- Sharpness for Baire measurability on Cantor space `ℕ → Bool`:
`Descriptive.sierpinskiCantorGraph` admits no Cantor clique and no Cantor independent set. -/
theorem not_exists_isCantorSet_homogeneous_sierpinskiCantorGraph :
    ¬ ∃ C : Set (ℕ → Bool), IsCantorSet C ∧
      (sierpinskiCantorGraph.IsClique C ∨ sierpinskiCantorGraph.IsIndepSet C) := by
  rintro ⟨C, hC, hhom⟩
  exact not_exists_uncountable_homogeneous_sierpinskiCantorGraph ⟨C, hC.not_countable, hhom⟩

/-- The adjacency set of `Descriptive.sierpinskiCantorGraph` does not have the property of Baire on
`(ℕ → Bool) × (ℕ → Bool)`. -/
theorem not_baireMeasurableSet_sierpinskiCantorGraph :
    ¬ BaireMeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | sierpinskiCantorGraph.Adj p.1 p.2} := by
  intro hbm
  obtain ⟨f, hf_cont, hf_inj, hhom⟩ :=
    exists_cantor_injection_homogeneous_of_baireMeasurableSet
      (G := {p : (ℕ → Bool) × (ℕ → Bool) | sierpinskiCantorGraph.Adj p.1 p.2})
      (fun _ _ (h : sierpinskiCantorGraph.Adj _ _) ↦ h.symm) hbm
  exact not_exists_isCantorSet_homogeneous_sierpinskiCantorGraph
    ⟨Set.range f, SimpleGraph.isCantorSet_range_of_continuous_injective hf_cont hf_inj,
      SimpleGraph.isClique_or_isIndepSet_range hhom⟩

/-- `Descriptive.sierpinskiCantorGraph` is not a Borel simple graph on `ℕ → Bool`. -/
theorem not_isBorelGraph_sierpinskiCantorGraph : ¬ sierpinskiCantorGraph.IsBorelGraph :=
  fun h ↦ not_baireMeasurableSet_sierpinskiCantorGraph h.measurableSet_adj.baireMeasurableSet

end WitnessesAndSharpness

end Descriptive
