/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.Topology.Cardinal.Defs
public import Mathlib.Topology.UnitInterval

import PaperLib.Topology.Cardinal.ProductWeightCellularity
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.WithTopology

/-!
# Baire Category Theorem for Compact Suslin Spaces under Martin's Axiom

This module develops the Baire category theorem for compact Hausdorff spaces satisfying the Suslin
property (`TopologicalSpace.HasSuslinProperty`, i.e., countable cellularity $c(X) \le \aleph_0$)
under Martin's Axiom `Cardinal.MartinsAxiom κ` (`MA(κ)`) and full Martin's Axiom
`Cardinal.MartinsAxiomFull` (`MA`), formalized unconditionally under standard Lean axioms:

1. **Dense-open intersections and nowhere-dense unions under `MA(κ)`**:
   For any compact Hausdorff space `X : Type u` with `TopologicalSpace.HasSuslinProperty X`, any
   cardinal `κ : Cardinal.{u}` satisfying `Cardinal.MartinsAxiom κ`, and any index family
   `ι : Type u` with `#ι ≤ κ`, every `ι`-indexed family of dense open subsets of `X` has dense
   intersection (and nonempty intersection when `[Nonempty X]`), and no `ι`-indexed family of
   nowhere dense subsets covers `X`—in fact, the union of their closures has empty interior and
   differs from `Set.univ` when `[Nonempty X]`. The forcing proof works on the poset of nonempty
   open refinements `V` with `closure V ⊆ W` inside an arbitrary nonempty open set `W`, establishing
   the countable chain condition from `HasSuslinProperty X` and downward density of
   `{V | closure V ⊆ U}` from regularity of compact Hausdorff spaces.
2. **Closed-interior, set-family, `MA(ℵ₁)`, and `MA` specializations**:
   Convenient variants for closed sets with empty interior, `Set (Set X)` families (`sInter` /
   `sUnion`), uncountable `MA(ℵ₁)` specializations, and `< 𝔠` consequences of
   `Cardinal.MartinsAxiomFull`.
3. **Concrete `[Nontrivial]` positive witnesses and sharpness counterexamples**:
   Positive witnesses on the unit interval `unitInterval` and Cantor space `ℕ → Bool`, paired with
   sharpness counterexamples showing that (a) `IsNowhereDense` cannot be weakened to proper closed
   subsets on `unitInterval`, (b) the `#ι ≤ κ` bound cannot be pushed to `𝔠` on `unitInterval` or
   `ℕ → Bool`, and (c) `TopologicalSpace.HasSuslinProperty` cannot be dropped—exhibiting both
   an uncountable discrete one-point compactification failing `HasSuslinProperty` and a universe-
   polymorphic compact Hausdorff space `ℕ → OnePoint (WithTopology I ⊥)` failing
   `HasSuslinProperty` that is unconditionally covered by `ℵ₁` closed nowhere dense sets (whose
   complements are `ℵ₁` dense open sets with empty intersection).

## Main results

- `PaperLib.Cardinal.MartinsAxiom.dense_iInter_of_isOpen_of_compactSpace_hasSuslinProperty`,
  `PaperLib.Cardinal.MartinsAxiom.nonempty_iInter_of_isOpen_of_compactSpace_hasSuslinProperty`,
  `PaperLib.Cardinal.MartinsAxiom.interior_iUnion_eq_empty_of_compactSpace_of_isNowhereDense`,
  `PaperLib.Cardinal.MartinsAxiom.exists_forall_notMem_closure_of_compactSpace_of_isNowhereDense`,
  `PaperLib.Cardinal.MartinsAxiom.iUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isClosed`,
  and their closure-union, `Set.sInter`, and `Set.sUnion` counterparts: Baire category theorem
  for compact Hausdorff Suslin spaces under `MA(κ)`.
- `PaperLib.Cardinal.MartinsAxiom.dense_iInter_of_isOpen_of_compactSpace_aleph_one`,
  `PaperLib.Cardinal.MartinsAxiom.nonempty_iInter_of_isOpen_of_compactSpace_aleph_one`,
  `PaperLib.Cardinal.MartinsAxiom.iUnion_ne_univ_of_compactSpace_of_isNowhereDense_aleph_one`,
  `PaperLib.Cardinal.MartinsAxiom.iUnion_ne_univ_of_compactSpace_of_isClosed_aleph_one`, and the
  closure-union form: uncountable `MA(ℵ₁)` specializations.
- `PaperLib.Cardinal.MartinsAxiomFull.dense_iInter_of_isOpen_of_compactSpace_hasSuslinProperty`,
  `PaperLib.Cardinal.MartinsAxiomFull.nonempty_iInter_of_isOpen_of_compactSpace_hasSuslinProperty`,
  `PaperLib.Cardinal.MartinsAxiomFull.iUnion_closure_ne_univ_of_compactSpace_of_isNowhereDense`,
  `PaperLib.Cardinal.MartinsAxiomFull.iUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isClosed`,
  and the nowhere-dense form: `< 𝔠` Baire category theorems under full Martin's Axiom `MA`.
- `PaperLib.TopologicalSpace.hasSuslinProperty_unitInterval`,
  `PaperLib.TopologicalSpace.hasSuslinProperty_cantorSpace`,
  `PaperLib.TopologicalSpace.iUnion_ne_univ_unitInterval_of_martinsAxiom`,
  `PaperLib.TopologicalSpace.dense_iInter_cantorSpace_of_martinsAxiom_aleph_one`:
  `[Nontrivial]` positive witnesses on `[0, 1]` and `ℕ → Bool`.
- `PaperLib.TopologicalSpace.exists_proper_closed_iUnion_eq_univ_unitInterval`,
  `PaperLib.TopologicalSpace.exists_closed_isNowhereDense_iUnion_eq_univ_continuum_unitInterval`,
  `PaperLib.TopologicalSpace.exists_closed_isNowhereDense_iUnion_eq_univ_continuum_cantorSpace`,
  `PaperLib.TopologicalSpace.exists_nontrivial_compact_t2_not_hasSuslinProperty_onePoint`, and
  the `ℵ₁`-covered countable-power counterexample: sharpness for nowhere density, the `< 𝔠`
  cardinality bound, and the Suslin property.

## References

* D. A. Martin and R. M. Solovay, *Internal Cohen extensions*, *Annals of Mathematical Logic*
  2 (1970), no. 2, 143–178, doi:10.1016/0003-4843(70)90009-4.
* T. Jech, *Set Theory* (3rd Millennium ed., 2003), Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, doi:10.1007/3-540-44761-x, ISBN 978-3-540-44085-7.
* T. Bartoszyński and H. I. Judah, *Set Theory: On the Structure of the Real Line* (1995),
  A K Peters, Wellesley, MA.
* R. Engelking, *General Topology* (2nd ed., 1989), Sigma Series in Pure Mathematics 6,
  Heldermann Verlag, Berlin, ISBN 3-88538-006-4, MR1039321.

## Tags

Baire category theorem, Martin's axiom, Suslin property, countable chain condition,
compact Hausdorff space
-/

public section

open Set TopologicalSpace
open scoped Cardinal Topology

universe u

namespace PaperLib

namespace Cardinal

open _root_.Cardinal

section ForcingPoset

/-- Forcing conditions for a nonempty open set `W ⊆ X`: nonempty open subsets `V` of `X` whose
closure satisfies `closure V ⊆ W`, ordered by inclusion. -/
private structure OpenRefinement {X : Type u} [TopologicalSpace X] (W : Set X) where
  carrier : Set X
  isOpen : IsOpen carrier
  nonempty : carrier.Nonempty
  closure_subset : closure carrier ⊆ W

private instance instPreorderOpenRefinement {X : Type u} [TopologicalSpace X] (W : Set X) :
    Preorder (OpenRefinement W) where
  le V₁ V₂ := V₁.carrier ⊆ V₂.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂

private lemma openRefinement_compatible_iff {X : Type u} [TopologicalSpace X] {W : Set X}
    {V₁ V₂ : OpenRefinement W} :
    Order.Compatible V₁ V₂ ↔ (V₁.carrier ∩ V₂.carrier).Nonempty := by
  rw [Order.compatible_iff]
  refine ⟨fun ⟨V, hV₁, hV₂⟩ ↦ V.nonempty.mono (subset_inter hV₁ hV₂), fun hne ↦ ?_⟩
  refine ⟨⟨V₁.carrier ∩ V₂.carrier, V₁.isOpen.inter V₂.isOpen, hne,
    (closure_mono inter_subset_left).trans V₁.closure_subset⟩,
    inter_subset_left, inter_subset_right⟩

private lemma openRefinement_ccc {X : Type u} [TopologicalSpace X]
    (hccc : TopologicalSpace.HasSuslinProperty X) (W : Set X) :
    Order.HasCountableChainCondition (OpenRefinement W) := by
  refine Order.hasCountableChainCondition_iff.mpr fun A hA ↦ ?_
  have hcell : TopologicalSpace.IsCellularFamily (OpenRefinement.carrier '' A) := by
    refine TopologicalSpace.isCellularFamily_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨V, -, rfl⟩
      exact ⟨V.isOpen, V.nonempty⟩
    · rintro _ ⟨V₁, hV₁, rfl⟩ _ ⟨V₂, hV₂, rfl⟩ hne
      have hVne : V₁ ≠ V₂ := fun heq ↦ hne (congrArg OpenRefinement.carrier heq)
      have hincompat : ¬ Order.Compatible V₁ V₂ :=
        Order.incompatible_iff.mp ((Order.isForcingAntichain_iff.mp hA) hV₁ hV₂ hVne)
      rw [openRefinement_compatible_iff, not_nonempty_iff_eq_empty] at hincompat
      exact Set.disjoint_iff_inter_eq_empty.mpr hincompat
  have hinj : Set.InjOn OpenRefinement.carrier A := by
    intro V₁ hV₁ V₂ hV₂ heq
    by_contra hne
    have hincompat : ¬ Order.Compatible V₁ V₂ :=
      Order.incompatible_iff.mp ((Order.isForcingAntichain_iff.mp hA) hV₁ hV₂ hne)
    rw [openRefinement_compatible_iff, heq, inter_self] at hincompat
    exact hincompat V₂.nonempty
  have hcard : #A ≤ aleph0 := by
    calc
      #A = #(OpenRefinement.carrier '' A) :=
        (mk_image_eq_of_injOn OpenRefinement.carrier A hinj).symm
      _ ≤ TopologicalSpace.cellularity X :=
        TopologicalSpace.card_le_cellularity_of_isCellularFamily hcell
      _ ≤ aleph0 := TopologicalSpace.hasSuslinProperty_iff.mp hccc
  exact le_aleph0_iff_set_countable.mp hcard

private lemma openRefinement_nonempty_of_regular {X : Type u} [TopologicalSpace X] [RegularSpace X]
    {W : Set X} (hW : IsOpen W) (hWne : W.Nonempty) :
    Nonempty (OpenRefinement W) := by
  obtain ⟨x, hxW⟩ := hWne
  obtain ⟨V, ⟨hxV, hVo⟩, hclW⟩ := (hasBasis_opens_closure x).mem_iff.mp (hW.mem_nhds hxW)
  exact ⟨⟨V, hVo, ⟨x, hxV⟩, hclW⟩⟩

private lemma openRefinement_isDenseSet_of_isOpen_dense {X : Type u} [TopologicalSpace X]
    [RegularSpace X] (W : Set X) {U : Set X} (hUo : IsOpen U) (hUd : Dense U) :
    Order.IsDenseSet {V : OpenRefinement W | closure V.carrier ⊆ U} := by
  rw [Order.isDenseSet_iff]
  intro V
  obtain ⟨y, hyV, hyU⟩ := hUd.inter_open_nonempty V.carrier V.isOpen V.nonempty
  have hVU_nhds : V.carrier ∩ U ∈ 𝓝 y := (V.isOpen.inter hUo).mem_nhds ⟨hyV, hyU⟩
  obtain ⟨O, ⟨hyO, hOo⟩, hclO⟩ := (hasBasis_opens_closure y).mem_iff.mp hVU_nhds
  refine ⟨⟨O, hOo, ⟨y, hyO⟩, hclO.trans (inter_subset_left.trans subset_closure |>.trans
    V.closure_subset)⟩, hclO.trans inter_subset_right, ?_⟩
  exact subset_closure.trans (hclO.trans inter_subset_left)

end ForcingPoset

section MainTheorems

/-- **Baire Category Theorem for Compact Suslin Spaces under `MA(κ)` (Dense-Open Form)**:
assuming `Cardinal.MartinsAxiom κ`, in any compact Hausdorff space `X : Type u` satisfying
`TopologicalSpace.HasSuslinProperty X`, the intersection of any family `U : ι → Set X` of dense
open subsets with `#ι ≤ κ` is dense in `X`. -/
theorem MartinsAxiom.dense_iInter_of_isOpen_of_compactSpace_hasSuslinProperty
    {κ : Cardinal.{u}} (hma : MartinsAxiom κ)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι ≤ κ) {U : ι → Set X}
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) :
    Dense (⋂ i, U i) := by
  rw [dense_iff_inter_open]
  intro W hWo hWne
  -- Step 1: build the nonempty ccc forcing poset `OpenRefinement W`.
  have : Nonempty (OpenRefinement W) := openRefinement_nonempty_of_regular hWo hWne
  have hPccc : Order.HasCountableChainCondition (OpenRefinement W) := openRefinement_ccc hccc W
  let D : ι → Set (OpenRefinement W) := fun i ↦ {V : OpenRefinement W | closure V.carrier ⊆ U i}
  let 𝒟 : Set (Set (OpenRefinement W)) := Set.range D
  have h𝒟_dense : ∀ S ∈ 𝒟, Order.IsDenseSet S := by
    rintro S ⟨i, rfl⟩
    exact openRefinement_isDenseSet_of_isOpen_dense W (ho i) (hd i)
  have h𝒟_card : #𝒟 ≤ κ := mk_range_le.trans hι
  -- Step 2: obtain a `𝒟`-generic filter `G` via `MA(κ)`.
  obtain ⟨G, hG⟩ := (martinsAxiom_iff.mp hma) (OpenRefinement W) hPccc 𝒟 h𝒟_dense h𝒟_card
  -- Step 3: apply compactness to the directed family `{closure V | V ∈ G}`.
  let ℱ : Set (Set X) :=
    (fun V : OpenRefinement W ↦ closure V.carrier) '' (G : Set (OpenRefinement W))
  have hℱ_closed : ∀ F ∈ ℱ, IsClosed F := by
    rintro F ⟨V, -, rfl⟩
    exact isClosed_closure
  have hℱ_fin_cov : ∀ S : Finset (Set X), (S : Set (Set X)) ⊆ ℱ →
      ∃ V ∈ G, closure V.carrier ⊆ ⋂ F ∈ S, F := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨V₀, hV₀⟩ := G.nonempty
      exact ⟨V₀, hV₀, by simp⟩
    | @insert F T _ ih =>
      intro hsub
      obtain ⟨V₁, hV₁G, hV₁sub⟩ :=
        ih ((Finset.coe_subset.mpr (Finset.subset_insert F T)).trans hsub)
      obtain ⟨V₂, hV₂G, rfl⟩ := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self F T))
      obtain ⟨V, hVG, hVV₁, hVV₂⟩ := G.directed V₁ hV₁G V₂ hV₂G
      refine ⟨V, hVG, subset_iInter₂ fun S hS ↦ ?_⟩
      rcases Finset.mem_insert.mp hS with rfl | hST
      · exact closure_mono hVV₂
      · exact (closure_mono hVV₁).trans (hV₁sub.trans (iInter₂_subset S hST))
  have hℱ_fin : ∀ t ⊆ ℱ, t.Finite → (⋂₀ t).Nonempty := by
    intro t htℱ htfin
    have hsub : (htfin.toFinset : Set (Set X)) ⊆ ℱ := htfin.coe_toFinset.symm ▸ htℱ
    obtain ⟨V, -, hVsub⟩ := hℱ_fin_cov htfin.toFinset hsub
    refine V.nonempty.closure.mono (hVsub.trans ?_)
    intro x hx F hFt
    exact (mem_iInter₂.mp hx) F (htfin.mem_toFinset.mpr hFt)
  -- Step 4: extract a point `x ∈ W ∩ ⋂ i, U i`.
  obtain ⟨x, hxℱ⟩ := CompactSpace.nonempty_sInter hℱ_closed hℱ_fin
  obtain ⟨V₀, hV₀G⟩ := G.nonempty
  have hxW : x ∈ W := V₀.closure_subset (mem_sInter.mp hxℱ _ (mem_image_of_mem _ hV₀G))
  have hxi : ∀ i, x ∈ U i := fun i ↦ by
    obtain ⟨V, hVD, hVG⟩ := Order.PFilter.isGeneric_iff.mp hG (D i) (mem_range_self i)
    exact hVD (mem_sInter.mp hxℱ _ (mem_image_of_mem _ hVG))
  exact ⟨x, mem_inter hxW (mem_iInter.mpr hxi)⟩

/-- **Baire Category Theorem for Compact Suslin Spaces under `MA(κ)` (Nonempty Intersection)**:
assuming `Cardinal.MartinsAxiom κ`, in any nonempty compact Hausdorff space `X : Type u` with
`TopologicalSpace.HasSuslinProperty X`, any family `U : ι → Set X` of dense open subsets with
`#ι ≤ κ` has nonempty intersection. -/
theorem MartinsAxiom.nonempty_iInter_of_isOpen_of_compactSpace_hasSuslinProperty
    {κ : Cardinal.{u}} (hma : MartinsAxiom κ)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι ≤ κ) {U : ι → Set X}
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) :
    (⋂ i, U i).Nonempty :=
  (MartinsAxiom.dense_iInter_of_isOpen_of_compactSpace_hasSuslinProperty
    hma hccc hι ho hd).nonempty

/-- **Baire Category Theorem for Compact Suslin Spaces under `MA(κ)` (Empty-Interior Closure)**:
assuming `Cardinal.MartinsAxiom κ`, in any compact Hausdorff space `X : Type u` satisfying
`TopologicalSpace.HasSuslinProperty X`, the union of closures of any family `F : ι → Set X` of
nowhere dense subsets with `#ι ≤ κ` has empty interior. -/
theorem MartinsAxiom.interior_iUnion_closure_eq_empty_of_compactSpace_of_isNowhereDense
    {κ : Cardinal.{u}} (hma : MartinsAxiom κ)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι ≤ κ) {F : ι → Set X} (hF : ∀ i, IsNowhereDense (F i)) :
    interior (⋃ i, closure (F i)) = ∅ := by
  have hcomp : ∀ i, IsOpen (closure (F i))ᶜ ∧ Dense (closure (F i))ᶜ := fun i ↦
    isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure, (hF i).closure⟩
  have hdense : Dense (⋂ i, (closure (F i))ᶜ) :=
    MartinsAxiom.dense_iInter_of_isOpen_of_compactSpace_hasSuslinProperty hma hccc hι
      (fun i ↦ (hcomp i).1) (fun i ↦ (hcomp i).2)
  rw [← compl_iUnion] at hdense
  exact interior_eq_empty_iff_dense_compl.mpr hdense

/-- **Baire Category Theorem for Compact Suslin Spaces under `MA(κ)` (Empty-Interior Union)**:
assuming `Cardinal.MartinsAxiom κ`, in any compact Hausdorff space `X : Type u` satisfying
`TopologicalSpace.HasSuslinProperty X`, the union of any family `F : ι → Set X` of nowhere dense
subsets with `#ι ≤ κ` has empty interior. -/
theorem MartinsAxiom.interior_iUnion_eq_empty_of_compactSpace_of_isNowhereDense
    {κ : Cardinal.{u}} (hma : MartinsAxiom κ)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι ≤ κ) {F : ι → Set X} (hF : ∀ i, IsNowhereDense (F i)) :
    interior (⋃ i, F i) = ∅ := by
  refine eq_empty_of_subset_empty ?_
  rw [← MartinsAxiom.interior_iUnion_closure_eq_empty_of_compactSpace_of_isNowhereDense
    hma hccc hι hF]
  exact interior_mono (iUnion_mono fun _ ↦ subset_closure)

/-- **Baire Category Theorem for Compact Suslin Spaces under `MA(κ)` (Pointwise Closure Form)**:
assuming `Cardinal.MartinsAxiom κ`, in any nonempty compact Hausdorff space `X : Type u` with
`TopologicalSpace.HasSuslinProperty X`, for any family `F : ι → Set X` of nowhere dense subsets
with `#ι ≤ κ`, there exists a point `x : X` avoiding the closure `closure (F i)` for all `i`. -/
theorem MartinsAxiom.exists_forall_notMem_closure_of_compactSpace_of_isNowhereDense
    {κ : Cardinal.{u}} (hma : MartinsAxiom κ)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι ≤ κ) {F : ι → Set X} (hF : ∀ i, IsNowhereDense (F i)) :
    ∃ x : X, ∀ i, x ∉ closure (F i) := by
  have hcomp : ∀ i, IsOpen (closure (F i))ᶜ ∧ Dense (closure (F i))ᶜ := fun i ↦
    isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure, (hF i).closure⟩
  obtain ⟨x, hx⟩ := MartinsAxiom.nonempty_iInter_of_isOpen_of_compactSpace_hasSuslinProperty
    hma hccc hι (fun i ↦ (hcomp i).1) (fun i ↦ (hcomp i).2)
  exact ⟨x, mem_iInter.mp hx⟩

/-- **Baire Category Theorem for Compact Suslin Spaces under `MA(κ)` (Closure Union Form)**:
assuming `Cardinal.MartinsAxiom κ`, in any nonempty compact Hausdorff space `X : Type u` with
`TopologicalSpace.HasSuslinProperty X`, the union of the closures of any family `F : ι → Set X` of
nowhere dense subsets with `#ι ≤ κ` cannot equal `Set.univ`. -/
theorem MartinsAxiom.iUnion_closure_ne_univ_of_compactSpace_hasSuslinProperty_of_isNowhereDense
    {κ : Cardinal.{u}} (hma : MartinsAxiom κ)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι ≤ κ) {F : ι → Set X} (hF : ∀ i, IsNowhereDense (F i)) :
    ⋃ i, closure (F i) ≠ Set.univ := by
  obtain ⟨x, hx⟩ :=
    MartinsAxiom.exists_forall_notMem_closure_of_compactSpace_of_isNowhereDense hma hccc hι hF
  exact ne_univ_iff_exists_notMem _ |>.mpr ⟨x, by simpa using hx⟩

/-- **Baire Category Theorem for Compact Suslin Spaces under `MA(κ)` (Nowhere-Dense Union Form)**:
assuming `Cardinal.MartinsAxiom κ`, in any nonempty compact Hausdorff space `X : Type u` with
`TopologicalSpace.HasSuslinProperty X`, no family `F : ι → Set X` of nowhere dense subsets with
`#ι ≤ κ` covers `X`. -/
theorem MartinsAxiom.iUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isNowhereDense
    {κ : Cardinal.{u}} (hma : MartinsAxiom κ)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι ≤ κ) {F : ι → Set X} (hF : ∀ i, IsNowhereDense (F i)) :
    ⋃ i, F i ≠ Set.univ := by
  obtain ⟨x, hx⟩ :=
    MartinsAxiom.exists_forall_notMem_closure_of_compactSpace_of_isNowhereDense hma hccc hι hF
  exact ne_univ_iff_exists_notMem _ |>.mpr ⟨x, fun hmem ↦ by
    rcases mem_iUnion.mp hmem with ⟨i, hxi⟩
    exact hx i (subset_closure hxi)⟩

/-- **Baire Category Theorem for Compact Suslin Spaces under `MA(κ)` (Closed Empty-Interior Form)**:
assuming `Cardinal.MartinsAxiom κ`, in any nonempty compact Hausdorff space `X : Type u` with
`TopologicalSpace.HasSuslinProperty X`, no family `F : ι → Set X` of closed sets with empty
interior and `#ι ≤ κ` covers `X`. -/
theorem MartinsAxiom.iUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isClosed
    {κ : Cardinal.{u}} (hma : MartinsAxiom κ)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι ≤ κ) {F : ι → Set X}
    (hc : ∀ i, IsClosed (F i)) (hint : ∀ i, interior (F i) = ∅) :
    ⋃ i, F i ≠ Set.univ :=
  MartinsAxiom.iUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isNowhereDense hma hccc hι
    fun i ↦ (hc i).isNowhereDense_iff.mpr (hint i)

/-- Set-family (`Set.sInter`) dense-open formulation of the Baire category theorem for compact
Hausdorff Suslin spaces under `MA(κ)`. -/
theorem MartinsAxiom.dense_sInter_of_isOpen_of_compactSpace_hasSuslinProperty
    {κ : Cardinal.{u}} (hma : MartinsAxiom κ)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ℱ : Set (Set X)} (hℱ : #ℱ ≤ κ)
    (ho : ∀ U ∈ ℱ, IsOpen U) (hd : ∀ U ∈ ℱ, Dense U) :
    Dense (⋂₀ ℱ) := by
  rw [sInter_eq_iInter]
  exact MartinsAxiom.dense_iInter_of_isOpen_of_compactSpace_hasSuslinProperty hma hccc hℱ
    (fun U ↦ ho U.1 U.2) (fun U ↦ hd U.1 U.2)

/-- Set-family (`Set.sUnion`) nowhere-dense formulation of the Baire category theorem for compact
Hausdorff Suslin spaces under `MA(κ)`. -/
theorem MartinsAxiom.sUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isNowhereDense
    {κ : Cardinal.{u}} (hma : MartinsAxiom κ)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ℱ : Set (Set X)} (hℱ : #ℱ ≤ κ) (hF : ∀ F ∈ ℱ, IsNowhereDense F) :
    ⋃₀ ℱ ≠ Set.univ := by
  rw [sUnion_eq_iUnion]
  exact MartinsAxiom.iUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isNowhereDense hma hccc hℱ
    fun F ↦ hF F.1 F.2

end MainTheorems

section Specializations

/-- `MA(ℵ₁)` dense-open intersection theorem for compact Hausdorff spaces with the Suslin
property and families of cardinality at most `ℵ₁`. -/
theorem MartinsAxiom.dense_iInter_of_isOpen_of_compactSpace_aleph_one
    (hma : MartinsAxiom (aleph 1 : Cardinal.{u}))
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι ≤ aleph 1) {U : ι → Set X}
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) :
    Dense (⋂ i, U i) :=
  MartinsAxiom.dense_iInter_of_isOpen_of_compactSpace_hasSuslinProperty hma hccc hι ho hd

/-- `MA(ℵ₁)` nonempty dense-open intersection theorem for nonempty compact Hausdorff spaces with
the Suslin property and families of cardinality at most `ℵ₁`. -/
theorem MartinsAxiom.nonempty_iInter_of_isOpen_of_compactSpace_aleph_one
    (hma : MartinsAxiom (aleph 1 : Cardinal.{u}))
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι ≤ aleph 1) {U : ι → Set X}
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) :
    (⋂ i, U i).Nonempty :=
  MartinsAxiom.nonempty_iInter_of_isOpen_of_compactSpace_hasSuslinProperty hma hccc hι ho hd

/-- `MA(ℵ₁)` closure-union Baire theorem for nonempty compact Hausdorff spaces with the Suslin
property and `ℵ₁`-bounded families of nowhere dense sets. -/
theorem MartinsAxiom.iUnion_closure_ne_univ_of_compactSpace_of_isNowhereDense_aleph_one
    (hma : MartinsAxiom (aleph 1 : Cardinal.{u}))
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι ≤ aleph 1) {F : ι → Set X}
    (hF : ∀ i, IsNowhereDense (F i)) :
    ⋃ i, closure (F i) ≠ Set.univ :=
  MartinsAxiom.iUnion_closure_ne_univ_of_compactSpace_hasSuslinProperty_of_isNowhereDense
    hma hccc hι hF

/-- `MA(ℵ₁)` nowhere-dense union Baire theorem for nonempty compact Hausdorff spaces with the
Suslin property and `ℵ₁`-bounded families of nowhere dense sets. -/
theorem MartinsAxiom.iUnion_ne_univ_of_compactSpace_of_isNowhereDense_aleph_one
    (hma : MartinsAxiom (aleph 1 : Cardinal.{u}))
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι ≤ aleph 1) {F : ι → Set X}
    (hF : ∀ i, IsNowhereDense (F i)) :
    ⋃ i, F i ≠ Set.univ :=
  MartinsAxiom.iUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isNowhereDense hma hccc hι hF

/-- `MA(ℵ₁)` closed empty-interior union Baire theorem for nonempty compact Hausdorff spaces with
the Suslin property and `ℵ₁`-bounded families. -/
theorem MartinsAxiom.iUnion_ne_univ_of_compactSpace_of_isClosed_aleph_one
    (hma : MartinsAxiom (aleph 1 : Cardinal.{u}))
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι ≤ aleph 1) {F : ι → Set X}
    (hc : ∀ i, IsClosed (F i)) (hint : ∀ i, interior (F i) = ∅) :
    ⋃ i, F i ≠ Set.univ :=
  MartinsAxiom.iUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isClosed hma hccc hι hc hint

/-- Under full Martin's Axiom `MA`, the intersection of fewer than `𝔠` dense open subsets of a
compact Hausdorff Suslin space is dense. -/
theorem MartinsAxiomFull.dense_iInter_of_isOpen_of_compactSpace_hasSuslinProperty
    (hma : MartinsAxiomFull.{u})
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι < continuum) {U : ι → Set X}
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) :
    Dense (⋂ i, U i) :=
  MartinsAxiom.dense_iInter_of_isOpen_of_compactSpace_hasSuslinProperty
    (martinsAxiomFull_iff.mp hma (#ι) hι) hccc le_rfl ho hd

/-- Under full Martin's Axiom `MA`, the intersection of fewer than `𝔠` dense open subsets of a
nonempty compact Hausdorff Suslin space is nonempty. -/
theorem MartinsAxiomFull.nonempty_iInter_of_isOpen_of_compactSpace_hasSuslinProperty
    (hma : MartinsAxiomFull.{u})
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι < continuum) {U : ι → Set X}
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) :
    (⋂ i, U i).Nonempty :=
  MartinsAxiom.nonempty_iInter_of_isOpen_of_compactSpace_hasSuslinProperty
    (martinsAxiomFull_iff.mp hma (#ι) hι) hccc le_rfl ho hd

/-- Under full Martin's Axiom `MA`, the union of closures of fewer than `𝔠` nowhere dense subsets
of a nonempty compact Hausdorff Suslin space is a proper subset of `X`. -/
theorem MartinsAxiomFull.iUnion_closure_ne_univ_of_compactSpace_of_isNowhereDense
    (hma : MartinsAxiomFull.{u})
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι < continuum) {F : ι → Set X}
    (hF : ∀ i, IsNowhereDense (F i)) :
    ⋃ i, closure (F i) ≠ Set.univ :=
  MartinsAxiom.iUnion_closure_ne_univ_of_compactSpace_hasSuslinProperty_of_isNowhereDense
    (martinsAxiomFull_iff.mp hma (#ι) hι) hccc le_rfl hF

/-- Under full Martin's Axiom `MA`, no family of fewer than `𝔠` nowhere dense subsets covers a
nonempty compact Hausdorff Suslin space. -/
theorem MartinsAxiomFull.iUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isNowhereDense
    (hma : MartinsAxiomFull.{u})
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι < continuum) {F : ι → Set X}
    (hF : ∀ i, IsNowhereDense (F i)) :
    ⋃ i, F i ≠ Set.univ :=
  MartinsAxiom.iUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isNowhereDense
    (martinsAxiomFull_iff.mp hma (#ι) hι) hccc le_rfl hF

/-- Under full Martin's Axiom `MA`, no family of fewer than `𝔠` closed subsets with empty interior
covers a nonempty compact Hausdorff Suslin space. -/
theorem MartinsAxiomFull.iUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isClosed
    (hma : MartinsAxiomFull.{u})
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hccc : TopologicalSpace.HasSuslinProperty X)
    {ι : Type u} (hι : #ι < continuum) {F : ι → Set X}
    (hc : ∀ i, IsClosed (F i)) (hint : ∀ i, interior (F i) = ∅) :
    ⋃ i, F i ≠ Set.univ :=
  MartinsAxiom.iUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isClosed
    (martinsAxiomFull_iff.mp hma (#ι) hι) hccc le_rfl hc hint

end Specializations

end Cardinal

namespace TopologicalSpace

open _root_.Cardinal _root_.TopologicalSpace

section WitnessesAndSharpness

/-- Positive structural witness: the closed unit interval `unitInterval` satisfies
`TopologicalSpace.HasSuslinProperty`. -/
theorem hasSuslinProperty_unitInterval : HasSuslinProperty unitInterval :=
  HasSuslinProperty.of_secondCountableTopology unitInterval

/-- Positive structural witness: the Cantor space `ℕ → Bool` satisfies
`TopologicalSpace.HasSuslinProperty`. -/
theorem hasSuslinProperty_cantorSpace : HasSuslinProperty (ℕ → Bool) :=
  HasSuslinProperty.of_secondCountableTopology (ℕ → Bool)

/-- Positive `[Nontrivial]` Baire witness on `unitInterval`: under `Cardinal.MartinsAxiom κ`, no
family of at most `κ` nowhere dense subsets covers `[0, 1]`. -/
theorem iUnion_ne_univ_unitInterval_of_martinsAxiom
    {κ : Cardinal.{0}} (hma : MartinsAxiom κ)
    {ι : Type} (hι : #ι ≤ κ) {F : ι → Set unitInterval}
    (hF : ∀ i, IsNowhereDense (F i)) :
    ⋃ i, F i ≠ Set.univ :=
  PaperLib.Cardinal.MartinsAxiom.iUnion_ne_univ_of_compactSpace_hasSuslinProperty_of_isNowhereDense
    hma hasSuslinProperty_unitInterval hι hF

/-- Positive `[Nontrivial]` Baire witness on Cantor space `ℕ → Bool`: under `MA(ℵ₁)`, every
`ℵ₁`-bounded family of dense open subsets of `ℕ → Bool` has dense and nonempty intersection. -/
theorem dense_iInter_cantorSpace_of_martinsAxiom_aleph_one
    (hma : MartinsAxiom (aleph 1 : Cardinal.{0}))
    {ι : Type} (hι : #ι ≤ aleph 1) {U : ι → Set (ℕ → Bool)}
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) :
    Dense (⋂ i, U i) ∧ (⋂ i, U i).Nonempty :=
  ⟨PaperLib.Cardinal.MartinsAxiom.dense_iInter_of_isOpen_of_compactSpace_aleph_one
      hma hasSuslinProperty_cantorSpace hι ho hd,
    PaperLib.Cardinal.MartinsAxiom.nonempty_iInter_of_isOpen_of_compactSpace_aleph_one
      hma hasSuslinProperty_cantorSpace hι ho hd⟩

/-- Sharpness for `IsNowhereDense` on `unitInterval`: dropping the empty-interior requirement allows
even a two-element family of proper closed subsets to cover `[0, 1]`. -/
theorem exists_proper_closed_iUnion_eq_univ_unitInterval :
    ∃ F : Bool → Set unitInterval,
      (∀ b, IsClosed (F b)) ∧ (∀ b, F b ≠ Set.univ) ∧ ⋃ b, F b = Set.univ := by
  let F : Bool → Set unitInterval := fun b ↦
    if b then {x : unitInterval | (x : ℝ) ≤ 1 / 2} else {x : unitInterval | 1 / 2 ≤ (x : ℝ)}
  refine ⟨F, fun b ↦ ?_, fun b heq ↦ ?_, ?_⟩
  · cases b
    · exact isClosed_le continuous_const continuous_subtype_val
    · exact isClosed_le continuous_subtype_val continuous_const
  · cases b
    · have h0 : (0 : unitInterval) ∈ F false := heq ▸ mem_univ _
      dsimp only [F] at h0
      norm_num at h0
    · have h1 : (1 : unitInterval) ∈ F true := heq ▸ mem_univ _
      dsimp only [F] at h1
      norm_num at h1
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases le_total (x : ℝ) (1 / 2) with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩

private lemma isNowhereDense_singleton_of_connectedSpace {Y : Type*} [TopologicalSpace Y]
    [ConnectedSpace Y] [Nontrivial Y] [T1Space Y] (y : Y) :
    IsNowhereDense ({y} : Set Y) := by
  rw [isClosed_singleton.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro z hz
  have hzy : z = y := mem_singleton_iff.mp (interior_subset hz)
  subst hzy
  have hclopen : IsClopen ({z} : Set Y) := ⟨isClosed_singleton, by
    have hint : interior ({z} : Set Y) = {z} :=
      Subset.antisymm interior_subset (singleton_subset_iff.mpr hz)
    rw [← hint]
    exact isOpen_interior⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exact singleton_ne_empty z hemp
  · obtain ⟨w, hw⟩ := exists_ne z
    have hmem : w ∈ ({z} : Set Y) := huniv.symm ▸ mem_univ w
    exact hw (mem_singleton_iff.mp hmem)

/-- Sharpness for the cardinality bound `#ι ≤ κ` on `unitInterval`: although `unitInterval` is a
nontrivial compact Hausdorff space satisfying `TopologicalSpace.HasSuslinProperty`, it is covered by
a continuum-sized family (`#ι = 𝔠`) of closed nowhere dense singletons. -/
theorem exists_closed_isNowhereDense_iUnion_eq_univ_continuum_unitInterval :
    ∃ (ι : Type) (F : ι → Set unitInterval),
      #ι = continuum ∧ (∀ i, IsClosed (F i)) ∧
        (∀ i, IsNowhereDense (F i)) ∧ ⋃ i, F i = Set.univ := by
  refine ⟨unitInterval, fun x ↦ ({x} : Set unitInterval), mk_unitInterval,
    fun _ ↦ isClosed_singleton, fun x ↦ isNowhereDense_singleton_of_connectedSpace x, ?_⟩
  ext x
  simp only [mem_iUnion, mem_singleton_iff, mem_univ, iff_true]
  exact ⟨x, rfl⟩

/-- Sharpness for the cardinality bound `#ι ≤ κ` on Cantor space `ℕ → Bool`: although `ℕ → Bool`
is a nontrivial compact Hausdorff space satisfying `TopologicalSpace.HasSuslinProperty`, it is
covered by a continuum-sized family (`#ι = 𝔠`) of closed nowhere dense singletons. -/
theorem exists_closed_isNowhereDense_iUnion_eq_univ_continuum_cantorSpace :
    ∃ (ι : Type) (F : ι → Set (ℕ → Bool)),
      #ι = continuum ∧ (∀ i, IsClosed (F i)) ∧
        (∀ i, IsNowhereDense (F i)) ∧ ⋃ i, F i = Set.univ := by
  have hcard : #(ℕ → Bool) = continuum := by
    simp only [mk_pi, prod_const, lift_uzero, mk_bool, mk_nat, two_power_aleph0]
  refine ⟨ℕ → Bool, fun f ↦ ({f} : Set (ℕ → Bool)), hcard, fun _ ↦ isClosed_singleton,
    fun f ↦ ?_, ?_⟩
  · rw [isClosed_singleton.isNowhereDense_iff, eq_empty_iff_forall_notMem]
    intro g hg
    have hgf : g = f := mem_singleton_iff.mp (interior_subset hg)
    subst hgf
    obtain ⟨S, U, hU, hsub⟩ := isOpen_pi_iff.mp isOpen_interior g hg
    let m : ℕ := S.sup id + 1
    let g' : ℕ → Bool := fun n ↦ if n = m then !(g n) else g n
    have hg'_mem : g' ∈ {h : ℕ → Bool | ∀ n ∈ S, h n ∈ U n} := by
      intro n hn
      have hnm : n ≠ m := Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
      simpa [g', hnm] using (hU n hn).2
    have hg'_eq : g' = g := mem_singleton_iff.mp (interior_subset (hsub hg'_mem))
    have hm_eq : g' m = g m := congrFun hg'_eq m
    simp only [g', ↓reduceIte] at hm_eq
    exact Bool.not_ne_self (g m) hm_eq
  · ext f
    simp only [mem_iUnion, mem_singleton_iff, mem_univ, iff_true]
    exact ⟨f, rfl⟩

private lemma discreteTopology_withTopology_bot (α : Type u) :
    DiscreteTopology (WithTopology α (⊥ : TopologicalSpace α)) := by
  let : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  refine ⟨_root_.TopologicalSpace.ext (funext fun s ↦ propext ?_)⟩
  rw [WithTopology.topology_eq_induced, isOpen_induced_iff]
  refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨WithTopology.ofTopology '' s, isOpen_discrete _, ?_⟩⟩
  ext y
  simp [(WithTopology.ofTopology_injective _).mem_set_image]

private lemma weaklyLocallyCompactSpace_discrete (α : Type u) [TopologicalSpace α]
    [DiscreteTopology α] : WeaklyLocallyCompactSpace α :=
  ⟨fun x ↦ ⟨{x}, isCompact_singleton, mem_nhds_discrete.mpr rfl⟩⟩

private lemma not_hasSuslinProperty_onePoint_discrete (α : Type u) [TopologicalSpace α]
    [DiscreteTopology α] (hunc : aleph0 < #α) :
    ¬ HasSuslinProperty (OnePoint α) := by
  intro hccc
  have hcell :
      IsCellularFamily (Set.range fun a : α ↦ ({(a : OnePoint α)} : Set (OnePoint α))) :=
    isCellularFamily_singletons_onePoint
  have hle : #α ≤ cellularity (OnePoint α) := by
    have hinj : Function.Injective (fun a : α ↦ ({(a : OnePoint α)} : Set (OnePoint α))) :=
      fun _ _ h ↦ OnePoint.coe_injective (singleton_eq_singleton_iff.mp h)
    calc
      #α = #(Set.range fun a : α ↦ ({(a : OnePoint α)} : Set (OnePoint α))) :=
        (mk_range_eq _ hinj).symm
      _ ≤ cellularity (OnePoint α) := card_le_cellularity_of_isCellularFamily hcell
  exact not_le_of_gt hunc (hle.trans (hasSuslinProperty_iff.mp hccc))

/-- Sharpness witness for `TopologicalSpace.HasSuslinProperty` via one-point compactification:
in every universe `u`, there exists a nonempty nontrivial compact Hausdorff space failing
`HasSuslinProperty`. -/
theorem exists_nontrivial_compact_t2_not_hasSuslinProperty_onePoint :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      Nonempty X ∧ Nontrivial X ∧ CompactSpace X ∧ T2Space X ∧
        ¬ HasSuslinProperty X := by
  let I := (aleph 1 : Cardinal.{u}).ord.ToType
  let D := WithTopology I (⊥ : TopologicalSpace I)
  have : DiscreteTopology D := discreteTopology_withTopology_bot I
  have : WeaklyLocallyCompactSpace D := weaklyLocallyCompactSpace_discrete D
  have : T2Space (OnePoint D) := inferInstance
  have hIcard : #I = aleph 1 := mk_ord_toType (aleph 1 : Cardinal.{u})
  have hDunc : aleph0 < #D := by
    have heq : #D = #I := mk_congr (WithTopology.equiv I (⊥ : TopologicalSpace I))
    rw [heq, hIcard]
    exact aleph0_lt_aleph_one
  let d₀ : D := WithTopology.toTopology (⊥ : TopologicalSpace I)
    (Ordinal.ToType.mk ⟨0, Set.mem_Iio.mpr (by
      rw [lt_ord, Ordinal.card_zero]; exact aleph_pos 1)⟩)
  have hnt : Nontrivial (OnePoint D) :=
    ⟨⟨(d₀ : OnePoint D), OnePoint.infty, OnePoint.coe_ne_infty d₀⟩⟩
  exact ⟨OnePoint D, inferInstance, inferInstance, hnt, inferInstance, inferInstance,
    not_hasSuslinProperty_onePoint_discrete D hDunc⟩

/-- Sharpness for `TopologicalSpace.HasSuslinProperty` in the Baire category theorem: in every
universe `u`, there exists a nonempty nontrivial compact Hausdorff space `X : Type u` failing
`HasSuslinProperty X` that is unconditionally covered by an `ℵ₁`-indexed family of closed nowhere
dense subsets (and admits an `ℵ₁`-indexed family of dense open subsets with empty intersection). -/
theorem exists_nontrivial_compact_t2_not_hasSuslinProperty_covered_by_aleph_one :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      Nonempty X ∧ Nontrivial X ∧ CompactSpace X ∧ T2Space X ∧
        ¬ HasSuslinProperty X ∧
        (∃ (ι : Type u) (F : ι → Set X),
          #ι = aleph 1 ∧ (∀ i, IsClosed (F i)) ∧
            (∀ i, IsNowhereDense (F i)) ∧ ⋃ i, F i = Set.univ) ∧
        (∃ (ι : Type u) (U : ι → Set X),
          #ι = aleph 1 ∧ (∀ i, IsOpen (U i)) ∧
            (∀ i, Dense (U i)) ∧ ⋂ i, U i = ∅) := by
  let I := (aleph 1 : Cardinal.{u}).ord.ToType
  let D := WithTopology I (⊥ : TopologicalSpace I)
  have : DiscreteTopology D := discreteTopology_withTopology_bot I
  have : WeaklyLocallyCompactSpace D := weaklyLocallyCompactSpace_discrete D
  have : T2Space (OnePoint D) := inferInstance
  have hIcard : #I = aleph 1 := mk_ord_toType (aleph 1 : Cardinal.{u})
  have hIunc : ¬ Countable I := fun hcnt ↦
    not_le_of_gt aleph0_lt_aleph_one (hIcard ▸ mk_le_aleph0_iff.mpr hcnt)
  have hDunc : aleph0 < #D := by
    have heq : #D = #I := mk_congr (WithTopology.equiv I (⊥ : TopologicalSpace I))
    rw [heq, hIcard]
    exact aleph0_lt_aleph_one
  let d₀ : D := WithTopology.toTopology (⊥ : TopologicalSpace I)
    (Ordinal.ToType.mk ⟨0, Set.mem_Iio.mpr (by
      rw [lt_ord, Ordinal.card_zero]; exact aleph_pos 1)⟩)
  let X := ℕ → OnePoint D
  have hnt : Nontrivial X := ⟨⟨fun _ ↦ (d₀ : OnePoint D), fun _ ↦ OnePoint.infty, fun h ↦
    OnePoint.coe_ne_infty d₀ (congrFun h 0)⟩⟩
  have hnotccc : ¬ HasSuslinProperty X := by
    intro hccc
    have hYccc : HasSuslinProperty (OnePoint D) :=
      hccc.of_continuous_surjective (continuous_apply 0) fun y ↦ ⟨fun _ ↦ y, rfl⟩
    exact not_hasSuslinProperty_onePoint_discrete D hDunc hYccc
  let F : I → Set X := fun i ↦
    {f : X | ∀ n : ℕ, f n ≠ ((WithTopology.toTopology (⊥ : TopologicalSpace I) i : D) : OnePoint D)}
  have hFclosed : ∀ i, IsClosed (F i) := fun i ↦ by
    have heq : F i = ⋂ n : ℕ, (fun f : X ↦ f n) ⁻¹'
        ({((WithTopology.toTopology (⊥ : TopologicalSpace I) i : D) : OnePoint D)}ᶜ) := by
      ext f
      simp [F]
    rw [heq]
    refine isClosed_iInter fun n ↦ IsClosed.preimage (continuous_apply n) ?_
    rw [isClosed_compl_iff, ← image_singleton, OnePoint.isOpen_image_coe]
    exact isOpen_discrete _
  have hFnd : ∀ i, IsNowhereDense (F i) := fun i ↦ by
    rw [(hFclosed i).isNowhereDense_iff, eq_empty_iff_forall_notMem]
    intro g hg
    obtain ⟨S, U, hU, hsub⟩ := isOpen_pi_iff.mp isOpen_interior g hg
    let m : ℕ := S.sup id + 1
    let di : OnePoint D := ((WithTopology.toTopology (⊥ : TopologicalSpace I) i : D) : OnePoint D)
    let f : X := fun n ↦ if n = m then di else g n
    have hf_mem : f ∈ {h : X | ∀ n ∈ S, h n ∈ U n} := by
      intro n hn
      have hnm : n ≠ m := Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
      simpa [f, hnm] using (hU n hn).2
    have hf_Fi : f ∈ F i := interior_subset (hsub hf_mem)
    have hm_ne : f m ≠ di := hf_Fi m
    simp only [f, ↓reduceIte] at hm_ne
    exact hm_ne rfl
  have hFcov : ⋃ i, F i = Set.univ := by
    ext f
    simp only [mem_iUnion, mem_univ, iff_true]
    by_contra hnot
    simp only [not_exists, F, mem_ofPred_eq, not_forall, not_ne_iff] at hnot
    let emb : I → Set.range f := fun i ↦
      ⟨((WithTopology.toTopology (⊥ : TopologicalSpace I) i : D) : OnePoint D), by
        obtain ⟨n, hn⟩ := hnot i
        exact ⟨n, hn⟩⟩
    have hemb_inj : Function.Injective emb := fun i₁ i₂ h ↦ by
      have hval : ((WithTopology.toTopology (⊥ : TopologicalSpace I) i₁ : D) : OnePoint D) =
          ((WithTopology.toTopology (⊥ : TopologicalSpace I) i₂ : D) : OnePoint D) :=
        congrArg Subtype.val h
      exact congrArg WithTopology.ofTopology (OnePoint.coe_injective hval)
    have : Countable (Set.range f) := Set.countable_range f |>.to_subtype
    exact hIunc (Function.Injective.countable hemb_inj)
  let U : I → Set X := fun i ↦ (F i)ᶜ
  have hUcomp : ∀ i, IsOpen (U i) ∧ Dense (U i) := fun i ↦
    isClosed_isNowhereDense_iff_compl.mp ⟨hFclosed i, hFnd i⟩
  have hUint : ⋂ i, U i = ∅ := by
    rw [← compl_iUnion, hFcov, compl_univ]
  exact ⟨X, inferInstance, inferInstance, hnt, inferInstance, inferInstance, hnotccc,
    ⟨I, F, hIcard, hFclosed, hFnd, hFcov⟩,
    ⟨I, U, hIcard, fun i ↦ (hUcomp i).1, fun i ↦ (hUcomp i).2, hUint⟩⟩

end WitnessesAndSharpness

end TopologicalSpace

end PaperLib

end
