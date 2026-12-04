/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Duality.ReducedAlexander
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Topology.TietzeExtension
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.DirectedUnion
public import TauCeti.AlgebraicTopology.Singular.JordanBrouwer
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Neighborhood-to-Compact-Support Cohomology Isomorphism for Closed Embedded Submanifolds

For a closed subset `F ⊆ E` of a finite-dimensional real normed space `E` homeomorphic to an open
subset `Ω ⊆ ℝᵏ` (`k < dim_ℝ E`), this module constructs the canonical natural restriction morphism
from relative neighborhood cohomology in `SphereComp E` to compactly supported cohomology of open
subsets `W ⊆ Ω`, and proves that it is an isomorphism in every degree for every open `W ⊆ Ω` via a
four-step bootstrap (Euclidean boxes, Mayer–Vietoris five lemma, finite unions of boxes, and
directed unions).

## Main declarations

* `AlgebraicTopology.submanifoldImage`, `AlgebraicTopology.compactifySubmanifoldMap`,
  `AlgebraicTopology.nbhdToCompactSupportMap`,
  `AlgebraicTopology.nbhdCohomologyRes_comp_nbhdToCompactSupportMap`.
* `AlgebraicTopology.isIso_nbhdCohomologyRes_of_excision`,
  `AlgebraicTopology.isZero_compactSupportCohomology_of_gt`,
  `AlgebraicTopology.closedCompactify_union`, `AlgebraicTopology.closedCompactify_inter`.
* `AlgebraicTopology.isIso_nbhdToCompactSupportMap`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology

namespace AlgebraicTopology

/-! ### 1. Canonical Neighborhood-to-Compact-Support Restriction Map -/

section SubmanifoldImage

variable {E : Type 0} [TopologicalSpace E] {k : ℕ}
variable {F : Set E} {Ω : Set (EuclideanSpace ℝ (Fin k))}

/-- The image of a subset `W ⊆ Ω` in `E` under a homeomorphism `e : ↥Ω ≃ₜ ↥F`. -/
def submanifoldImage (e : ↥Ω ≃ₜ ↥F) (W : Set (EuclideanSpace ℝ (Fin k))) : Set E :=
  (Subtype.val : ↥F → E) '' (e '' ((Subtype.val : ↥Ω → EuclideanSpace ℝ (Fin k)) ⁻¹' W))

lemma submanifoldImage_def (e : ↥Ω ≃ₜ ↥F) (W : Set (EuclideanSpace ℝ (Fin k))) :
    submanifoldImage e W = (Subtype.val : ↥F → E) ''
      (e '' ((Subtype.val : ↥Ω → EuclideanSpace ℝ (Fin k)) ⁻¹' W)) := rfl

@[simp, grind =]
lemma mem_submanifoldImage (e : ↥Ω ≃ₜ ↥F) (W : Set (EuclideanSpace ℝ (Fin k))) (y : E) :
    y ∈ submanifoldImage e W ↔ ∃ h : y ∈ F, (e.symm ⟨y, h⟩ : EuclideanSpace ℝ (Fin k)) ∈ W :=
  ⟨by rintro ⟨⟨y', hy'⟩, ⟨x, hxW, hxe⟩, rfl⟩
      exact ⟨hy', by rwa [show e.symm ⟨y', hy'⟩ = x by rw [← hxe, e.symm_apply_apply]]⟩,
   fun ⟨hy, hW⟩ ↦ ⟨⟨y, hy⟩, ⟨e.symm ⟨y, hy⟩, hW, e.apply_symm_apply _⟩, rfl⟩⟩

lemma submanifoldImage_subset (e : ↥Ω ≃ₜ ↥F) (W : Set (EuclideanSpace ℝ (Fin k))) :
    submanifoldImage e W ⊆ F := fun _ h ↦ ((mem_submanifoldImage e W _).1 h).1

lemma submanifoldImage_mono (e : ↥Ω ≃ₜ ↥F) {W₁ W₂ : Set (EuclideanSpace ℝ (Fin k))}
    (h : W₁ ⊆ W₂) : submanifoldImage e W₁ ⊆ submanifoldImage e W₂ :=
  fun _ ⟨y, ⟨x, hx, hxy⟩, hy⟩ ↦ ⟨y, ⟨x, h hx, hxy⟩, hy⟩

@[simp, grind =]
lemma submanifoldImage_self (e : ↥Ω ≃ₜ ↥F) : submanifoldImage e Ω = F := Set.ext fun y ↦ by
  rw [mem_submanifoldImage]; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, (e.symm ⟨y, h⟩).2⟩⟩

@[simp, grind =]
lemma submanifoldImage_empty (e : ↥Ω ≃ₜ ↥F) : submanifoldImage e ∅ = ∅ := by ext y; simp

lemma submanifoldImage_union (e : ↥Ω ≃ₜ ↥F) (W₁ W₂ : Set (EuclideanSpace ℝ (Fin k))) :
    submanifoldImage e (W₁ ∪ W₂) = submanifoldImage e W₁ ∪ submanifoldImage e W₂ := by
  ext y; simp only [mem_submanifoldImage, Set.mem_union]
  exact ⟨fun ⟨h, hx⟩ ↦ hx.imp (fun h1 ↦ ⟨h, h1⟩) (fun h2 ↦ ⟨h, h2⟩),
    fun h ↦ h.elim (fun ⟨hf, h1⟩ ↦ ⟨hf, Or.inl h1⟩) (fun ⟨hf, h2⟩ ↦ ⟨hf, Or.inr h2⟩)⟩

lemma submanifoldImage_inter (e : ↥Ω ≃ₜ ↥F) (W₁ W₂ : Set (EuclideanSpace ℝ (Fin k))) :
    submanifoldImage e (W₁ ∩ W₂) = submanifoldImage e W₁ ∩ submanifoldImage e W₂ := by
  ext y; simp only [mem_submanifoldImage, Set.mem_inter_iff]
  exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨⟨h, h1⟩, ⟨h, h2⟩⟩, fun ⟨⟨h, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h, h1, h2⟩⟩

lemma isClosed_sdiff_submanifoldImage (hF : IsClosed F) (e : ↥Ω ≃ₜ ↥F)
    {W : Set (EuclideanSpace ℝ (Fin k))} (hW : IsOpen W) :
    IsClosed (F \ submanifoldImage e W) := by
  convert hF.isClosedEmbedding_subtypeVal.isClosedMap _
    (e.isOpenMap _ (hW.preimage continuous_subtype_val)).isClosed_compl using 1
  ext y; simp only [Set.mem_sdiff, mem_submanifoldImage, Set.mem_image, Set.mem_compl_iff]
  exact ⟨fun ⟨hy, hnot⟩ ↦ ⟨⟨y, hy⟩, fun ⟨x, hxW, hxe⟩ ↦ hnot ⟨hy, by
      rwa [show e.symm ⟨y, hy⟩ = x by rw [← hxe, e.symm_apply_apply]]⟩, rfl⟩,
    fun ⟨⟨y', hy'⟩, hnot, h⟩ ↦ h ▸ ⟨hy', fun ⟨_, hW'⟩ ↦
      hnot ⟨e.symm ⟨y', hy'⟩, hW', e.apply_symm_apply _⟩⟩⟩

end SubmanifoldImage

section CanonicalMap

variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ} {F : Set E} {Ω : Set (EuclideanSpace ℝ (Fin k))}

/-- The continuous compactified map `SphereComp (ℝᵏ) ⟶ SphereComp E` induced by a closed embedded
open-Euclidean submanifold `e : ↥Ω ≃ₜ ↥F`, sending `stereoIncl x` (`x ∈ Ω`) to
`stereoIncl E (e ⟨x, hx⟩).1` and collapsing `closedCompactify _ Ωᶜ` to `sphereInfty E`. -/
def compactifySubmanifoldMap (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F) :
    TopCat.of (SphereComp (EuclideanSpace ℝ (Fin k))) ⟶ TopCat.of (SphereComp E) :=
  TopCat.ofHom
    ⟨fun p ↦
        let _ := Classical.dec (p ∈ Set.range (stereoOpenIncl Ω))
        if hp : p ∈ Set.range (stereoOpenIncl Ω) then
          stereoIncl E (e ((isOpenEmbedding_stereoOpenIncl hΩ).toHomeomorph.symm ⟨p, hp⟩)).1
        else sphereInfty E,
      by
        classical
        set g : SphereComp (EuclideanSpace ℝ (Fin k)) → SphereComp E := fun p ↦
          if hp : p ∈ Set.range (stereoOpenIncl Ω) then
            stereoIncl E (e ((isOpenEmbedding_stereoOpenIncl hΩ).toHomeomorph.symm ⟨p, hp⟩)).1
          else sphereInfty E
        rw [continuous_iff_continuousAt]; intro p
        by_cases hp : p ∈ Set.range (stereoOpenIncl Ω)
        · refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
            ((isOpenEmbedding_stereoOpenIncl hΩ).isOpen_range.mem_nhds hp)
          convert (stereoIncl E).hom.continuous.comp (continuous_subtype_val.comp (e.continuous.comp
            (isOpenEmbedding_stereoOpenIncl hΩ).toHomeomorph.symm.continuous)) using 1
          funext ⟨_, hq⟩; exact dite_eq_left hq
        · rw [ContinuousAt, show g p = sphereInfty E from dite_eq_right hp, tendsto_nhds]
          intro U hU hinfU
          have hsub : Uᶜ ⊆ Set.range (stereoIncl E) := by
            rw [range_stereoIncl E]; exact fun _ hq hqinf ↦ hq (hqinf ▸ hinfU)
          have hKΩ : IsCompact
              (e.symm '' ((Subtype.val : ↥F → E) ⁻¹' ((stereoIncl E) ⁻¹' Uᶜ))) :=
            (hF.isClosedEmbedding_subtypeVal.isCompact_preimage
              ((isOpenEmbedding_stereoIncl E).isEmbedding.isInducing.isCompact_preimage'
                hU.isClosed_compl.isCompact hsub)).image e.symm.continuous
          refine Filter.mem_of_superset
            ((hKΩ.image (stereoOpenIncl Ω).hom.continuous).isClosed.isOpen_compl.mem_nhds
              fun ⟨x, _, hx⟩ ↦ hp ⟨x, hx⟩) fun q hqL ↦ ?_
          change g q ∈ U
          by_cases hq : q ∈ Set.range (stereoOpenIncl Ω)
          · rw [show g q = stereoIncl E
                (e ((isOpenEmbedding_stereoOpenIncl hΩ).toHomeomorph.symm ⟨q, hq⟩)).1 from
              dite_eq_left hq]
            by_contra hnotU
            exact hqL ⟨_, ⟨e ((isOpenEmbedding_stereoOpenIncl hΩ).toHomeomorph.symm ⟨q, hq⟩),
              hnotU, e.symm_apply_apply _⟩, congrArg Subtype.val
              ((isOpenEmbedding_stereoOpenIncl hΩ).toHomeomorph.apply_symm_apply ⟨q, hq⟩)⟩
          · rw [show g q = sphereInfty E from dite_eq_right hq]; exact hinfU⟩

lemma compactifySubmanifoldMap_def (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    (p : SphereComp (EuclideanSpace ℝ (Fin k))) :
    compactifySubmanifoldMap hF hΩ e p =
      let _ := Classical.dec (p ∈ Set.range (stereoOpenIncl Ω))
      if hp : p ∈ Set.range (stereoOpenIncl Ω) then
        stereoIncl E (e ((isOpenEmbedding_stereoOpenIncl hΩ).toHomeomorph.symm ⟨p, hp⟩)).1
      else sphereInfty E := rfl

@[simp, grind =]
lemma compactifySubmanifoldMap_stereoIncl (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Ω) :
    compactifySubmanifoldMap hF hΩ e (stereoIncl _ x) = stereoIncl E (e ⟨x, hx⟩).1 := by
  have hmem : stereoIncl (EuclideanSpace ℝ (Fin k)) x ∈ Set.range (stereoOpenIncl Ω) :=
    ⟨⟨x, hx⟩, stereoOpenIncl_apply Ω ⟨x, hx⟩⟩
  rw [compactifySubmanifoldMap_def]; dsimp only; rw [dite_eq_left hmem]; congr 3
  exact (isOpenEmbedding_stereoOpenIncl hΩ).toHomeomorph.symm_apply_eq.2
    (Subtype.ext (stereoOpenIncl_apply Ω ⟨x, hx⟩).symm)

@[simp, grind =]
lemma compactifySubmanifoldMap_of_not_mem (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    {p : SphereComp (EuclideanSpace ℝ (Fin k))}
    (hp : p ∉ stereoIncl (EuclideanSpace ℝ (Fin k)) '' Ω) :
    compactifySubmanifoldMap hF hΩ e p = sphereInfty E := by
  rw [compactifySubmanifoldMap_def]; dsimp only
  exact dite_eq_right fun ⟨x, hx⟩ ↦ hp ⟨x.1, x.2, (stereoOpenIncl_apply Ω x).symm.trans hx⟩

lemma mapsTo_univ_compactifySubmanifoldMap (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F) :
    Set.MapsTo (compactifySubmanifoldMap hF hΩ e) Set.univ (closedCompactify E F) := by
  intro p _
  by_cases hp : p ∈ stereoIncl (EuclideanSpace ℝ (Fin k)) '' Ω
  · rcases hp with ⟨x, hx, rfl⟩; rw [compactifySubmanifoldMap_stereoIncl hF hΩ e hx]
    exact (mem_closedCompactify E).2 (Or.inl ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, rfl⟩)
  · rw [compactifySubmanifoldMap_of_not_mem hF hΩ e hp]; exact sphereInfty_mem_closedCompactify E F

lemma mapsTo_compl_compactifySubmanifoldMap (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    {W : Set (EuclideanSpace ℝ (Fin k))} :
    Set.MapsTo (compactifySubmanifoldMap hF hΩ e)
      (closedCompactify (EuclideanSpace ℝ (Fin k)) Wᶜ)
      (closedCompactify E (F \ submanifoldImage e W)) := by
  intro p hp
  by_cases hpΩ : p ∈ stereoIncl (EuclideanSpace ℝ (Fin k)) '' Ω
  · rcases hpΩ with ⟨x, hxΩ, rfl⟩; rw [compactifySubmanifoldMap_stereoIncl hF hΩ e hxΩ]
    have hxW : x ∉ W := by
      rcases (mem_closedCompactify _).1 hp with ⟨y, hyW, hxy⟩ | hinf
      · rwa [← (isOpenEmbedding_stereoIncl _).injective hxy]
      · exact absurd hinf (stereoIncl_ne_infty _ x)
    refine (mem_closedCompactify E).2 (Or.inl ⟨(e ⟨x, hxΩ⟩).1, ⟨(e ⟨x, hxΩ⟩).2, ?_⟩, rfl⟩)
    rw [mem_submanifoldImage]; rintro ⟨_, hx'⟩; exact hxW (by simpa using hx')
  · rw [compactifySubmanifoldMap_of_not_mem hF hΩ e hpΩ]; exact sphereInfty_mem_closedCompactify E _

/-- **Canonical neighborhood-to-compact-support restriction morphism**: for a closed embedded
open-Euclidean submanifold `e : ↥Ω ≃ₜ ↥F` and any open `W ⊆ Ω`, pullback along the compactified
map `compactifySubmanifoldMap` followed by `(compactSupportNbhdIso hW p).inv` defines a morphism
`ℋ^p(SphereComp E; F ∪ {∞}, (F \ im W) ∪ {∞}) ⟶ H^p_c(W; ℚ)`. -/
def nbhdToCompactSupportMap (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    {W : Set (EuclideanSpace ℝ (Fin k))} (hW : IsOpen W) (p : ℕ) :
    nbhdCohomology (TopCat.of (SphereComp E)) (closedCompactify E F)
        (closedCompactify E (F \ submanifoldImage e W)) p ⟶
      (TopCat.of ↥W).compactSupportCohomology ratMod ℚ ratMod p :=
  nbhdCohomologyMap (compactifySubmanifoldMap hF hΩ e)
      (mapsTo_univ_compactifySubmanifoldMap hF hΩ e)
      (mapsTo_compl_compactifySubmanifoldMap hF hΩ e) p ≫
    (compactSupportNbhdIso hW p).inv

lemma nbhdToCompactSupportMap_def (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    {W : Set (EuclideanSpace ℝ (Fin k))} (hW : IsOpen W) (p : ℕ) :
    nbhdToCompactSupportMap hF hΩ e hW p =
      nbhdCohomologyMap (compactifySubmanifoldMap hF hΩ e)
          (mapsTo_univ_compactifySubmanifoldMap hF hΩ e)
          (mapsTo_compl_compactifySubmanifoldMap hF hΩ e) p ≫
        (compactSupportNbhdIso hW p).inv := rfl

@[reassoc (attr := simp, grind =)]
lemma nbhdToCompactSupportMap_comp_compactSupportNbhdIso_hom (hF : IsClosed F) (hΩ : IsOpen Ω)
    (e : ↥Ω ≃ₜ ↥F) {W : Set (EuclideanSpace ℝ (Fin k))} (hW : IsOpen W) (p : ℕ) :
    nbhdToCompactSupportMap hF hΩ e hW p ≫ (compactSupportNbhdIso hW p).hom =
      nbhdCohomologyMap (compactifySubmanifoldMap hF hΩ e)
        (mapsTo_univ_compactifySubmanifoldMap hF hΩ e)
        (mapsTo_compl_compactifySubmanifoldMap hF hΩ e) p := by
  rw [nbhdToCompactSupportMap_def, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Naturality of `nbhdToCompactSupportMap`** under open inclusions `W₁ ⊆ W₂`. -/
@[reassoc]
theorem nbhdCohomologyRes_comp_nbhdToCompactSupportMap (hF : IsClosed F) (hΩ : IsOpen Ω)
    (e : ↥Ω ≃ₜ ↥F) {W₁ W₂ : Set (EuclideanSpace ℝ (Fin k))} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hW₁₂ : W₁ ⊆ W₂) (p : ℕ) :
    nbhdCohomologyRes (X := TopCat.of (SphereComp E)) (A := closedCompactify E F)
        (A' := closedCompactify E F) Set.Subset.rfl
        (closedCompactify_mono E (Set.sdiff_subset_sdiff_right (submanifoldImage_mono e hW₁₂))) p ≫
      nbhdToCompactSupportMap hF hΩ e hW₂ p =
      nbhdToCompactSupportMap hF hΩ e hW₁ p ≫
        TopCat.compactSupportCohomologyExtend
          (f := TopCat.ofHom (ContinuousMap.inclusion hW₁₂))
          (isOpenEmbedding_openInclusion hW₁ hW₂ hW₁₂) p := by
  rw [← cancel_mono (compactSupportNbhdIso hW₂ p).hom, Category.assoc, Category.assoc,
    nbhdToCompactSupportMap_comp_compactSupportNbhdIso_hom,
    compactSupportNbhdIso_hom_naturality hW₁ hW₂ hW₁₂ p,
    nbhdToCompactSupportMap_comp_compactSupportNbhdIso_hom_assoc,
    nbhdCohomologyRes_comp_map, nbhdCohomologyMap_comp_res]

end CanonicalMap

/-! ### 2. Top-Degree Vanishing in Euclidean Space and Box Base Case -/

section TopVanishing

variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isZero_compactSupportCohomology_of_compacts {X : TopCat.{0}} {q : ℕ}
    (hK0 : ∀ K : Compacts X, IsZero ((TopPair.ofSubset (K : Set X)ᶜ).singularCohomology
      ratMod ℚ ratMod q)) :
    IsZero (X.compactSupportCohomology ratMod ℚ ratMod q) := by
  have : Subsingleton (X.compactSupportCohomology ratMod ℚ ratMod q) := ⟨fun x y ↦ by
    obtain ⟨K, -, x', rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq x ⊥
    obtain ⟨L, hKL, y', rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq y K
    rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply q hKL x']
    exact congrArg _ ((ModuleCat.subsingleton_of_isZero (hK0 L)).elim _ y')⟩
  exact ModuleCat.isZero_of_subsingleton _

omit [FiniteDimensional ℝ E] in
/-- For an open subset `U ⊆ E` with `dim_ℝ E ≥ 1`, `H^0_c(U; ℚ) = 0`. -/
private theorem isZero_compactSupportCohomology_zero_of_pos {U : Set E} (hU : IsOpen U)
    (hn : 0 < Module.finrank ℝ E) :
    IsZero ((TopCat.of ↥U).compactSupportCohomology ratMod ℚ ratMod 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  refine isZero_compactSupportCohomology_of_compacts fun K ↦
    isZero_singularCohomology_of_isZero_rat _ 0 ?_
  let P := TopPair.ofSubset (K : Set (TopCat.of ↥U))ᶜ
  have : LocallyPathConnectedSpace P.fst := hU.locallyPathConnectedSpace
  refine IsZero.of_epi_eq_zero (P.singularHomologyπ ratMod 0)
    (TauCeti.singularHomology₀_hom_ext (X := P.fst) ratMod
      (f := P.singularHomologyπ ratMod 0) (g := 0) fun u ↦ ?_)
  rw [comp_zero]
  have hnot_sub : ¬ pathComponent u ⊆ (K : Set (TopCat.of ↥U)) := fun hsub ↦ by
    have hcomp_U := K.isCompact.of_isClosed_subset (IsClosed.pathComponent u) hsub
    have huniv : ((Subtype.val : ↥U → E) '' pathComponent u) = Set.univ :=
      IsClopen.eq_univ ⟨(hcomp_U.image continuous_subtype_val).isClosed,
        hU.isOpenEmbedding_subtypeVal.isOpenMap _ (IsOpen.pathComponent u)⟩
        ⟨u.1, u, mem_pathComponent_self u, rfl⟩
    exact not_compactSpace_iff.2 inferInstance
      (isCompact_univ_iff.1 (huniv ▸ hcomp_U.image continuous_subtype_val))
  obtain ⟨v, hv_pc, hv_notK⟩ := Set.not_subset.1 hnot_sub
  have hsec_eq : TauCeti.singularHomology₀Section (X := P.fst) ratMod u =
      TauCeti.singularHomology₀Section (X := P.fst) ratMod v := by
    rw [← cancel_mono (P.fst.singularHomology₀Iso ratMod).hom,
      TauCeti.singularHomology₀Section_singularHomology₀Iso_hom,
      TauCeti.singularHomology₀Section_singularHomology₀Iso_hom,
      show ZerothHomotopy.mk u = ZerothHomotopy.mk v from Quotient.sound hv_pc]
  rw [hsec_eq]
  exact TopPair.singularHomology₀Section_comp_singularHomologyπ P ratMod ⟨v, hv_notK⟩

/-- For any open `U ⊆ E` (`dim_ℝ E ≥ 1`) and `q ≥ dim_ℝ E`, `H^q(U; ℚ) = 0`. -/
private theorem isZero_singularCohomology_open_of_ge {U : Set E} (hU : IsOpen U)
    (hn : 0 < Module.finrank ℝ E) {q : ℕ} (hq : Module.finrank ℝ E ≤ q) :
    IsZero ((TopCat.of ↥U).singularCohomology ratMod ℚ ratMod q) := by
  have hH : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj
      (TopCat.of ↥U)) := by
    rcases eq_or_lt_of_le hq with rfl | hlt
    · have := isIso_openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) 0 _ (zero_add _)
      exact (isZero_compactSupportCohomology_zero_of_pos hU hn).of_iso
        (asIso (openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) 0 _ (zero_add _))).symm
    · exact isZero_singularHomology_of_gt (isOpenEmbedding_subtypeVal_topCat hU) hlt
  let P₀ := TopPair.ofSubset (X := TopCat.of ↥U) (∅ : Set (TopCat.of ↥U))
  have : IsEmpty P₀.snd := Set.isEmpty_coe_sort.2 rfl
  have : Mono (P₀.singularHomologyπ ratMod q) := (P₀.singularHomology_exact_space ratMod q).mono_g
    ((isZero_singularHomology_of_isEmpty_rat P₀.snd q).eq_of_src _ _)
  have : Epi (P₀.singularHomologyπ ratMod q) := by
    cases q with
    | zero => infer_instance
    | succ m =>
      exact (P₀.singularHomology_exact_relative ratMod (m + 1) m).epi_f
        ((isZero_singularHomology_of_isEmpty_rat P₀.snd m).eq_of_tgt _ _)
  have hπH : IsIso (P₀.singularHomologyπ ratMod q) := isIso_of_mono_of_epi _
  exact (isZero_singularCohomology_of_isZero_rat P₀ q
      (hH.of_iso (@asIso _ _ _ _ _ hπH).symm)).of_iso
    (@asIso _ _ _ _ (P₀.singularCohomologyπ ratMod ℚ ratMod q)
      (TopPair.isIso_singularCohomologyπ_of_isEmpty P₀ ratMod ℚ ratMod q)).symm

/-- For any subset `A ⊆ E` (`dim_ℝ E ≥ 1`) and `q ≥ dim_ℝ E`, `ℋ^q(E; A, ∅) = 0`. -/
private theorem isZero_nbhdCohomology_euclidean_empty_of_ge (A : Set E)
    (hn : 0 < Module.finrank ℝ E) {q : ℕ} (hq : Module.finrank ℝ E ≤ q) :
    IsZero (nbhdCohomology (TopCat.of E) A ∅ q) := by
  rw [IsZero.iff_id_eq_zero]; refine nbhdCohomology_hom_ext fun P ↦ ?_
  rw [Category.comp_id, comp_zero]
  let Q : OpenNhdPair (TopCat.of E) A ∅ :=
    ⟨P.U, ∅, P.isOpen_U, isOpen_empty, P.subset_U, Set.Subset.rfl, Set.empty_subset _⟩
  have hPQ : P ≤ Q := ⟨Set.Subset.rfl, Set.empty_subset _⟩
  rw [← singularCohomologyMap_comp_nbhdCohomologyι q hPQ]
  let PQ := TopPair.ofInclusion Q.V_subset_U
  have : IsEmpty PQ.snd := Set.isEmpty_coe_sort.2 rfl
  have hQ0 : IsZero (PQ.singularCohomology ratMod ℚ ratMod q) :=
    (isZero_singularCohomology_open_of_ge Q.isOpen_U hn hq).of_iso
      (@asIso _ _ _ _ (PQ.singularCohomologyπ ratMod ℚ ratMod q)
        (TopPair.isIso_singularCohomologyπ_of_isEmpty PQ ratMod ℚ ratMod q))
  rw [hQ0.eq_of_tgt (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPQ) q) 0, zero_comp]

/-- For `A ⊆ E` (`dim_ℝ E ≥ 1`) and `q ≥ dim_ℝ E`, `ℋ^q(SphereComp E; stereoIncl '' A, ∅) = 0`. -/
private theorem isZero_nbhdCohomology_stereo_empty_of_ge (A : Set E)
    (hn : 0 < Module.finrank ℝ E) {q : ℕ} (hq : Module.finrank ℝ E ≤ q) :
    IsZero (nbhdCohomology (TopCat.of (SphereComp E)) (stereoIncl E '' A) ∅ q) :=
  ((isZero_nbhdCohomology_euclidean_empty_of_ge A hn hq).of_iso (@asIso _ _ _ _ _
    (isIso_nbhdCohomologyMap_of_isOpenEmbedding (stereoIncl E) (isOpenEmbedding_stereoIncl E)
      (A := A) (B := ∅) q))).of_iso (eqToIso (by rw [Set.image_empty]))

end TopVanishing

section BoxBaseCase

variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Iso `ℋ^q(SphereComp E; stereoIncl E '' Z, ∅) ≅ H~_{dim E - q - 1}(E \ Z; ℚ)` for compact
`Z ⊆ E` and `q < dim E`. -/
private def nbhdStereoCompactIso {Z : Set E} (hZ : IsCompact Z) {q : ℕ}
    (hq : q < Module.finrank ℝ E) :
    nbhdCohomology (TopCat.of (SphereComp E)) (stereoIncl E '' Z) ∅ q ≅
      (TauCeti.reducedSingularHomologyFunctor ratMod (Module.finrank ℝ E - q - 1)).obj
        (TopCat.of ↥(Zᶜ : Set E)) :=
  have hexc := isIso_nbhdCohomologyMap_excision (hZ.image (stereoIncl E).hom.continuous).isClosed
    isClosed_empty isClosed_singleton (Set.empty_subset _)
    (fun _ ⟨⟨x, _, hx⟩, hinf⟩ ↦ stereoIncl_ne_infty E x (hx.trans hinf)) q
  have hcl : closedCompactify E (Zᶜ : Set E)ᶜ = stereoIncl E '' Z ∪ {sphereInfty E} := by
    ext p; simp [mem_closedCompactify, or_comm]
  (@asIso _ _ _ _ _ hexc).symm ≪≫
    eqToIso (congrArg₂ (nbhdCohomology _ · · q) hcl.symm (Set.empty_union _)) ≪≫
    reducedAlexanderDualityIso hZ.isClosed.isOpen_compl hq

private def sphereCompHomeoUnitSphere :
    SphereComp E ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin (Module.finrank ℝ E + 1)))) 1 :=
  (sphereCompHomeoTopCatSphere E).trans (TauCeti.diskBoundaryHomeomorph (Module.finrank ℝ E + 1))

private def homeomorphComplRange {α : Type 0} (h : α → E) :
    ↥((stereoIncl E '' Set.range h)ᶜ : Set (SphereComp E)) ≃ₜ
      ↥((Set.range (fun a ↦ sphereCompHomeoUnitSphere (E := E) (stereoIncl E (h a))))ᶜ :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin (Module.finrank ℝ E + 1)))) 1)) :=
  ((sphereCompHomeoUnitSphere (E := E)).image ((stereoIncl E '' Set.range h)ᶜ)).trans
    (Homeomorph.setCongr (by
      rw [Set.image_compl_eq (sphereCompHomeoUnitSphere (E := E)).bijective,
        ← Set.image_comp, ← Set.range_comp]; rfl))

omit [FiniteDimensional ℝ E] in
private lemma stereoCompl_union (Z : Set E) :
    ((stereoIncl E '' Z)ᶜ : Set (SphereComp E)) ∪ ({sphereInfty E} : Set (SphereComp E))ᶜ =
      Set.univ := Set.ext fun p ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
  by_cases hp : p = sphereInfty E
  · exact Or.inl fun ⟨x, _, hxp⟩ ↦ stereoIncl_ne_infty E x (hxp.trans hp)
  · exact Or.inr hp⟩

omit [FiniteDimensional ℝ E] in
private lemma stereoCompl_inter (Z : Set E) :
    ((stereoIncl E '' Z)ᶜ : Set (SphereComp E)) ∩ ({sphereInfty E} : Set (SphereComp E))ᶜ =
      stereoIncl E '' Zᶜ := by
  rw [← compl_closedCompactify E Z]; ext p; simp [mem_closedCompactify, not_or]

private lemma isZero_reducedHomology_compl_closedBall {k : ℕ}
    {h : Metric.closedBall (0 : Fin k → ℝ) 1 → E} (hc : Continuous h) (hi : Function.Injective h)
    (m : ℕ) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor ratMod m).obj
      (TopCat.of ↥((stereoIncl E '' Set.range h)ᶜ : Set (SphereComp E)))) :=
  let eS := sphereCompHomeoUnitSphere (E := E)
  (TauCeti.isZero_reducedSingularHomologyFunctor_compl_range_closedBall ratMod
    (TauCeti.isZero_reducedSingularHomologyFunctor_sphere_compl_singleton ratMod)
    (eS.continuous.comp ((stereoIncl E).hom.continuous.comp hc))
    (eS.injective.comp ((isOpenEmbedding_stereoIncl E).injective.comp hi)) m).of_iso
    ((TauCeti.reducedSingularHomologyFunctor ratMod m).mapIso
      (TopCat.isoOfHomeo (homeomorphComplRange h)))

private lemma isZero_reducedHomology_compl_sphere {k : ℕ}
    {h : Metric.sphere (0 : Fin k → ℝ) 1 → E} (hc : Continuous h) (hi : Function.Injective h)
    {m : ℕ} (hm : m + k ≠ Module.finrank ℝ E) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor ratMod m).obj
      (TopCat.of ↥((stereoIncl E '' Set.range h)ᶜ : Set (SphereComp E)))) :=
  let eS := sphereCompHomeoUnitSphere (E := E)
  (TauCeti.isZero_reducedSingularHomologyFunctor_sphere_compl_range_sphere ratMod
    (n := Module.finrank ℝ E) (by simp)
    (eS.continuous.comp ((stereoIncl E).hom.continuous.comp hc))
    (eS.injective.comp ((isOpenEmbedding_stereoIncl E).injective.comp hi))
    (by simp; omega)).of_iso
    ((TauCeti.reducedSingularHomologyFunctor ratMod _).mapIso
      (TopCat.isoOfHomeo (homeomorphComplRange h)))

private def reducedHomologyComplIsoOfAcyclic {Z : Set E} (hZ : IsCompact Z) {m : ℕ}
    (h1 : IsZero ((TauCeti.reducedSingularHomologyFunctor ratMod (m + 1)).obj
      (TopCat.of ↥((stereoIncl E '' Z)ᶜ : Set (SphereComp E)))))
    (h0 : IsZero ((TauCeti.reducedSingularHomologyFunctor ratMod m).obj
      (TopCat.of ↥((stereoIncl E '' Z)ᶜ : Set (SphereComp E))))) :
    (TauCeti.reducedSingularHomologyFunctor ratMod m).obj (TopCat.of ↥(Zᶜ : Set E)) ≅
      (TauCeti.reducedSingularHomologyFunctor ratMod (m + 1)).obj (TopCat.of (SphereComp E)) :=
  have _ : ContractibleSpace ↥(({sphereInfty E} : Set (SphereComp E))ᶜ) :=
    (stereoHomeo E).symm.contractibleSpace
  (TauCeti.reducedSingularHomologyFunctor ratMod m).mapIso
      (TopCat.isoOfHomeo ((isOpenEmbedding_stereoIncl E).isEmbedding.homeomorphImage Zᶜ)) ≪≫
    (TopCat.reducedMayerVietorisIsoOfIsZero ratMod
      (hZ.image (stereoIncl E).hom.continuous).isClosed.isOpen_compl
      isClosed_singleton.isOpen_compl (stereoCompl_inter Z) (stereoCompl_union Z) h1
      (TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace ratMod _ _) h0
      (TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace ratMod _ _)).symm ≪≫
    (TauCeti.reducedSingularHomologyFunctor ratMod (m + 1)).mapIso
      (TopCat.isoOfHomeo (Homeomorph.Set.univ _))

private lemma nbhdStereoClosedBall_isZero {k : ℕ} {h : Metric.closedBall (0 : Fin k → ℝ) 1 → E}
    (hc : Continuous h) (hi : Function.Injective h) (hn : 0 < Module.finrank ℝ E)
    {q : ℕ} (hq : q ≠ 0) :
    IsZero (nbhdCohomology (TopCat.of (SphereComp E)) (stereoIncl E '' Set.range h) ∅ q) := by
  by_cases hqn : q < Module.finrank ℝ E
  · have hZ := isCompact_range hc
    have hS0 : IsZero ((TauCeti.reducedSingularHomologyFunctor ratMod
        (Module.finrank ℝ E - q - 1 + 1)).obj (TopCat.of (SphereComp E))) :=
      (TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne ratMod (by omega)).of_iso
        ((TauCeti.reducedSingularHomologyFunctor ratMod _).mapIso
          (TopCat.isoOfHomeo (sphereCompHomeoTopCatSphere E)))
    exact (hS0.of_iso (reducedHomologyComplIsoOfAcyclic hZ
      (isZero_reducedHomology_compl_closedBall hc hi _)
      (isZero_reducedHomology_compl_closedBall hc hi _))).of_iso (nbhdStereoCompactIso hZ hqn)
  · exact isZero_nbhdCohomology_stereo_empty_of_ge _ hn (not_lt.1 hqn)

private def nbhdStereoZeroIsoOfAcyclic {Z : Set E} (hZ : IsCompact Z) (hn : 0 < Module.finrank ℝ E)
    (h1 : IsZero ((TauCeti.reducedSingularHomologyFunctor ratMod
      (Module.finrank ℝ E - 0 - 1 + 1)).obj
      (TopCat.of ↥((stereoIncl E '' Z)ᶜ : Set (SphereComp E)))))
    (h0 : IsZero ((TauCeti.reducedSingularHomologyFunctor ratMod (Module.finrank ℝ E - 0 - 1)).obj
      (TopCat.of ↥((stereoIncl E '' Z)ᶜ : Set (SphereComp E))))) :
    nbhdCohomology (TopCat.of (SphereComp E)) (stereoIncl E '' Z) ∅ 0 ≅ ratMod :=
  nbhdStereoCompactIso hZ hn ≪≫ reducedHomologyComplIsoOfAcyclic hZ h1 h0 ≪≫
    (TauCeti.reducedSingularHomologyFunctor ratMod _).mapIso
      (TopCat.isoOfHomeo (sphereCompHomeoTopCatSphere E)) ≪≫
    eqToIso (by rw [show Module.finrank ℝ E - 0 - 1 + 1 = Module.finrank ℝ E by omega]) ≪≫
    TauCeti.reducedSingularHomologyTopCatSphereIso ratMod (Module.finrank ℝ E)

private lemma nbhdStereoSphere_isZero_of_pos {k : ℕ} (hk : 1 ≤ k) (hkn : k < Module.finrank ℝ E)
    {h : Metric.sphere (0 : Fin k → ℝ) 1 → E} (hc : Continuous h) (hi : Function.Injective h)
    {q : ℕ} (hq : 0 < q) (hqk : q + 1 ≠ k) :
    IsZero (nbhdCohomology (TopCat.of (SphereComp E)) (stereoIncl E '' Set.range h) ∅ q) := by
  by_cases hqn : q < Module.finrank ℝ E
  · have hZ := isCompact_range hc; have hD := stereoCompl_inter (Set.range h)
    have _ : ContractibleSpace ↥(({sphereInfty E} : Set (SphereComp E))ᶜ) :=
      (stereoHomeo E).symm.contractibleSpace
    have hS1 : IsZero ((TauCeti.reducedSingularHomologyFunctor ratMod
        (Module.finrank ℝ E - q - 1 + 1)).obj (TopCat.of ↥(Set.univ : Set (SphereComp E)))) :=
      (TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne ratMod (by omega)).of_iso
        ((TauCeti.reducedSingularHomologyFunctor ratMod _).mapIso
          (TopCat.isoOfHomeo ((Homeomorph.Set.univ _).trans (sphereCompHomeoTopCatSphere E))))
    have hD0 : IsZero ((TauCeti.reducedSingularHomologyFunctor ratMod
        (Module.finrank ℝ E - q - 1)).obj (TopCat.of ↥(stereoIncl E '' (Set.range h)ᶜ))) := by
      rw [IsZero.iff_id_eq_zero]
      exact TopCat.eq_zero_of_comp_reducedSingularHomologyFunctor_map_inclusion ratMod
        (hZ.image (stereoIncl E).hom.continuous).isClosed.isOpen_compl
        isClosed_singleton.isOpen_compl (hD ▸ Set.inter_subset_left) (hD ▸ Set.inter_subset_right)
        hD.le (stereoCompl_union (Set.range h)) hS1 (𝟙 _)
        ((isZero_reducedHomology_compl_sphere hc hi (by omega)).eq_of_tgt _ _)
        ((TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace ratMod _ _).eq_of_tgt
          _ _)
    exact (hD0.of_iso ((TauCeti.reducedSingularHomologyFunctor ratMod _).mapIso
      (TopCat.isoOfHomeo ((isOpenEmbedding_stereoIncl E).isEmbedding.homeomorphImage _)))).of_iso
      (nbhdStereoCompactIso hZ hqn)
  · exact isZero_nbhdCohomology_stereo_empty_of_ge _ (by omega) (not_lt.1 hqn)

private def nbhdStereoSphereIsoOfGeTwo {k : ℕ} (hk : 2 ≤ k) (hkn : k < Module.finrank ℝ E)
    {h : Metric.sphere (0 : Fin k → ℝ) 1 → E} (hc : Continuous h) (hi : Function.Injective h) :
    nbhdCohomology (TopCat.of (SphereComp E)) (stereoIncl E '' Set.range h) ∅ (k - 1) ≅ ratMod :=
  have hZ := isCompact_range hc
  let eS := sphereCompHomeoUnitSphere (E := E); let m' := Module.finrank ℝ E - k - 1
  have _ : ContractibleSpace ↥(({sphereInfty E} : Set (SphereComp E))ᶜ) :=
    (stereoHomeo E).symm.contractibleSpace
  have hS : ∀ d, d ≠ Module.finrank ℝ E →
      IsZero ((TauCeti.reducedSingularHomologyFunctor ratMod d).obj (TopCat.of (SphereComp E))) :=
    fun _ hd ↦ (TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne ratMod hd).of_iso
      ((TauCeti.reducedSingularHomologyFunctor ratMod _).mapIso
        (TopCat.isoOfHomeo (sphereCompHomeoTopCatSphere E)))
  have hbij := TauCeti.bijective_singularHomologyMap_inclusion_prod_neg (k := ℚ) (n := m')
    (hZ.image (stereoIncl E).hom.continuous).isClosed.isOpen_compl isClosed_singleton.isOpen_compl
    (stereoCompl_union (Set.range h)) (hS _ (by omega)) (hS _ (by omega))
  have hB0 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) (m' + 1)).obj ratMod).obj
      (TopCat.of ↥(({sphereInfty E} : Set (SphereComp E))ᶜ))) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace ratMod _ (Nat.succ_ne_zero m'))
  have hA_bij : Function.Bijective (ContinuousMap.singularHomologyMap ℚ (m' + 1)
      (ContinuousMap.inclusion (Set.inter_subset_left (s := (stereoIncl E '' Set.range h)ᶜ)
        (t := ({sphereInfty E} : Set (SphereComp E))ᶜ)))) :=
    ⟨fun _ _ hxy ↦ hbij.1 (Prod.ext hxy (hB0.elim _ _)),
     fun y ↦ let ⟨x, hx⟩ := hbij.2 (y, 0); ⟨x, congrArg Prod.fst hx⟩⟩
  nbhdStereoCompactIso hZ (by omega) ≪≫
    eqToIso (by rw [show Module.finrank ℝ E - (k - 1) - 1 = m' + 1 by omega]) ≪≫
    (TauCeti.reducedSingularHomologySuccIso ratMod m').app _ ≪≫
    ((singularHomologyFunctor (ModuleCat.{0} ℚ) (m' + 1)).obj ratMod).mapIso
      (TopCat.isoOfHomeo (((isOpenEmbedding_stereoIncl E).isEmbedding.homeomorphImage _).trans
        (Homeomorph.setCongr (stereoCompl_inter (Set.range h)).symm))) ≪≫
    (LinearEquiv.ofBijective _ hA_bij).toModuleIso ≪≫
    ((TauCeti.reducedSingularHomologySuccIso ratMod m').app _).symm ≪≫
    (TauCeti.reducedSingularHomologyFunctor ratMod (m' + 1)).mapIso
      (TopCat.isoOfHomeo (homeomorphComplRange h)) ≪≫
    TauCeti.reducedSingularHomologySphereComplRangeSphereIso ratMod (by simp; omega)
      (eS.continuous.comp ((stereoIncl E).hom.continuous.comp hc))
      (eS.injective.comp ((isOpenEmbedding_stereoIncl E).injective.comp hi))

/-- For a nonzero linear map between 1-dimensional `ℚ`-vector spaces (`≅ ratMod`), it is an iso. -/
private lemma isIso_of_ne_zero_of_iso_ratMod {M N : ModuleCat.{0} ℚ}
    (eM : M ≅ ratMod) (eN : N ≅ ratMod) (f : M ⟶ N) (hf : f ≠ 0) : IsIso f := by
  let g : ratMod ⟶ ratMod := eM.inv ≫ f ≫ eN.hom
  have hg : g ≠ 0 := fun h ↦ hf (by simpa [g] using congrArg (fun φ ↦ eM.hom ≫ φ ≫ eN.inv) h)
  let c : ℚ := g.hom (1 : ℚ)
  have hmul : ∀ q : ℚ, (g.hom q : ℚ) = q * c := fun q ↦ by
    simpa [c, smul_eq_mul] using map_smul g.hom q (1 : ℚ)
  have hc : c ≠ 0 := fun h1 ↦ hg (ModuleCat.hom_ext (LinearMap.ext fun q ↦ by
    change (g.hom q : ℚ) = 0; rw [hmul, h1, mul_zero]))
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective g).2
    ⟨fun x y hxy ↦ mul_right_cancel₀ (M₀ := ℚ) hc ((hmul x).symm.trans (hxy.trans (hmul y))),
     fun y ↦ ⟨c⁻¹ * (y : ℚ), by change (g.hom (c⁻¹ * (y : ℚ)) : ℚ) = y; rw [hmul]; field_simp [hc]⟩⟩
  rw [show f = eM.hom ≫ g ≫ eN.inv by simp [g]]; infer_instance

/-- For any nonempty subset `A` of a space `X` and `A ⊆ A'`, the restriction
`ℋ^0(X; A', ∅) ⟶ ℋ^0(X; A, ∅)` is nonzero (witnessed by pulling back to a point `a ∈ A`). -/
private lemma nbhdCohomologyRes_zero_ne_zero {X : TopCat.{0}} {A A' : Set X}
    (hAA' : A ⊆ A') (hAne : A.Nonempty) :
    nbhdCohomologyRes (X := X) (A := A) (B := ∅) (A' := A') (B' := ∅)
      hAA' Set.Subset.rfl 0 ≠ 0 := by
  obtain ⟨a, ha⟩ := hAne; let pt : TopCat.{0} := TopCat.of PUnit
  let i : pt ⟶ X := TopCat.ofHom (ContinuousMap.const pt a)
  have hiA' : Set.MapsTo i Set.univ A' := fun _ _ ↦ hAA' ha
  intro h0
  have hpt0 : nbhdCohomologyMap (B := (∅ : Set pt)) (B' := (∅ : Set X))
      i hiA' (Set.mapsTo_empty _ _) 0 = 0 := by
    rw [← nbhdCohomologyRes_comp_map hAA' Set.Subset.rfl i (fun _ _ ↦ ha) (Set.mapsTo_empty _ _) 0,
      h0, zero_comp]
  let Ptop : OpenNhdPair X A' ∅ :=
    ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, Set.subset_univ _, Set.Subset.rfl, Set.empty_subset _⟩
  let Pcom := Ptop.comap i hiA' (Set.mapsTo_empty _ _)
  have : IsIso (nbhdCohomologyι 0 Pcom) := by
    rw [show Pcom = ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, Set.Subset.rfl, Set.Subset.rfl,
        Set.empty_subset _⟩ from OpenNhdPair.ext rfl rfl,
      ← nbhdCohomologyIsoOfIsOpen_hom (X := pt) isOpen_univ isOpen_empty (Set.empty_subset _) 0]
    infer_instance
  have hMap0 : TopPair.singularCohomologyMap (Ptop.comapPair i hiA' (Set.mapsTo_empty _ _)) 0 = 0 :=
    (cancel_mono (nbhdCohomologyι 0 Pcom)).1
      (by rw [← nbhdCohomologyι_map, hpt0, comp_zero, zero_comp])
  have : IsEmpty (TopPair.ofInclusion Ptop.V_subset_U).snd := Set.isEmpty_coe_sort.2 rfl
  have : IsEmpty (TopPair.ofInclusion Pcom.V_subset_U).snd := Set.isEmpty_coe_sort.2 rfl
  have := TopPair.isIso_singularCohomologyπ_of_isEmpty (TopPair.ofInclusion Ptop.V_subset_U)
    ratMod ℚ ratMod 0
  have hnat := TopPair.singularCohomologyπ_naturality (R := ratMod) (k := ℚ) (M := ratMod)
    (Ptop.comapPair i hiA' (Set.mapsTo_empty _ _)) 0
  rw [hMap0, zero_comp] at hnat
  have hFst0 := (cancel_epi ((TopPair.ofInclusion Ptop.V_subset_U).singularCohomologyπ
    ratMod ℚ ratMod 0)).1 (hnat.trans comp_zero.symm)
  let UQ := TopCat.of ↥Pcom.U
  let fstHom : UQ ⟶ TopCat.of ↥Ptop.U :=
    TopPair.Hom.fst (Ptop.comapPair i hiA' (Set.mapsTo_empty _ _))
  let c : TopCat.of ↥Ptop.U ⟶ UQ := TopCat.ofHom ⟨fun _ ↦ ⟨PUnit.unit, trivial⟩, continuous_const⟩
  have hid0 : 𝟙 (UQ.singularCohomology ratMod ℚ ratMod 0) = 0 := by
    have h := congrArg (fun f ↦ TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      f 0) (show fstHom ≫ c = 𝟙 UQ by ext ⟨⟨⟩, _⟩)
    rw [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_id,
      show TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) fstHom 0 = 0 from
        hFst0, comp_zero] at h
    exact h.symm
  have _ : Subsingleton (pt.singularCohomology ratMod ℚ ratMod 0) :=
    ModuleCat.subsingleton_of_isZero (IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 hid0)
      ((TauCeti.singularCohomologyFunctor ratMod ℚ ratMod 0).mapIso
        (TopCat.isoOfHomeo ((Homeomorph.Set.univ pt).symm.trans
          (Homeomorph.setCongr rfl))).op).symm)
  have hrat : Subsingleton (ModuleCat.of ℚ (ratMod ⟶ ratMod)) :=
    (TauCeti.singularCohomologyPointZeroIso ratMod ℚ ratMod pt).toLinearEquiv.symm.subsingleton
  exact one_ne_zero (α := ℚ) (congrArg (fun φ : ratMod ⟶ ratMod ↦ φ (1 : ℚ)) (hrat.elim (𝟙 _) 0))

/-- Excision for neighborhood cohomology with explicit union equalities. -/
lemma isIso_nbhdCohomologyRes_of_excision {X : TopCat.{0}} [NormalSpace X]
    {A B C A' B' : Set X} (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (hBA : B ⊆ A) (hAC : A ∩ C ⊆ B) (hA' : A ∪ C = A') (hB' : B ∪ C = B') (q : ℕ) :
    IsIso (nbhdCohomologyRes (X := X) (A := A) (B := B) (A' := A') (B' := B')
      (hA' ▸ Set.subset_union_left) (hB' ▸ Set.subset_union_left) q) := by
  subst hA'; subst hB'; exact isIso_nbhdCohomologyMap_excision hA hB hC hBA hAC q

/-- The closed compactification of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
lemma closedCompactify_univ {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    closedCompactify F Set.univ = Set.univ := Set.ext fun p ↦
  ⟨fun _ ↦ trivial, fun _ ↦ by
    by_cases hp : p = sphereInfty F
    · exact (mem_closedCompactify F).2 (Or.inr hp)
    · obtain ⟨x, rfl⟩ : p ∈ Set.range (stereoIncl F) := by rw [range_stereoIncl]; exact hp
      exact (mem_closedCompactify F).2 (Or.inl ⟨x, trivial, rfl⟩)⟩

private lemma isIso_nbhdCohomologyRes_excision_stereo
    {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A D B S : Set F} {A' B' : Set (SphereComp F)} (hD : IsCompact D) (hAB : IsClosed (A \ B))
    (hDA : D ⊆ A) (hBD : A ∩ B ⊆ D) (hS : D \ B = S) (hA' : closedCompactify F A = A')
    (hB' : closedCompactify F (A \ B) = B') (hsubA : stereoIncl F '' D ⊆ A')
    (hsubB : stereoIncl F '' S ⊆ B') (q : ℕ) :
    IsIso (nbhdCohomologyRes (X := TopCat.of (SphereComp F)) hsubA hsubB q) := by
  subst hS; subst hA'; subst hB'
  have hS_comp : IsCompact (D \ B) :=
    (show D \ B = D ∩ (A \ B) from Set.ext fun x ↦
      ⟨fun ⟨hxD, hxB⟩ ↦ ⟨hxD, hDA hxD, hxB⟩, fun ⟨hxD, _, hxB⟩ ↦ ⟨hxD, hxB⟩⟩) ▸
      hD.inter_right hAB
  have hU : stereoIncl F '' D ∪ closedCompactify F (A \ B) = closedCompactify F A := by
    ext p; simp only [Set.mem_union, mem_closedCompactify, Set.mem_image, Set.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rintro (⟨x, hxD, rfl⟩ | ⟨x, ⟨hxA, _⟩, rfl⟩ | rfl)
      · exact Or.inl ⟨x, hDA hxD, rfl⟩
      · exact Or.inl ⟨x, hxA, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨x, hxA, rfl⟩ | rfl)
      · by_cases hxB : x ∈ B
        · exact Or.inl ⟨x, hBD ⟨hxA, hxB⟩, rfl⟩
        · exact Or.inr (Or.inl ⟨x, ⟨hxA, hxB⟩, rfl⟩)
      · exact Or.inr (Or.inr rfl)
  have hSub : stereoIncl F '' (D \ B) ∪ closedCompactify F (A \ B) = closedCompactify F (A \ B) :=
    Set.union_eq_right.2 fun _ ⟨x, ⟨hxD, hxB⟩, hx⟩ ↦
      hx ▸ (mem_closedCompactify F).2 (Or.inl ⟨x, ⟨hDA hxD, hxB⟩, rfl⟩)
  have hInt : stereoIncl F '' D ∩ closedCompactify F (A \ B) ⊆ stereoIncl F '' (D \ B) := by
    rintro _ ⟨⟨x, hxD, rfl⟩, hC⟩
    rcases (mem_closedCompactify F).1 hC with ⟨x', ⟨_, hx'B⟩, hxx'⟩ | hinf
    · exact ⟨x, ⟨hxD, (isOpenEmbedding_stereoIncl F).injective hxx' ▸ hx'B⟩, rfl⟩
    · exact absurd hinf (stereoIncl_ne_infty F x)
  exact isIso_nbhdCohomologyRes_of_excision (hD.image (stereoIncl F).hom.continuous).isClosed
    (hS_comp.image (stereoIncl F).hom.continuous).isClosed (isClosed_closedCompactify F hAB)
    (Set.image_mono Set.sdiff_subset) hInt hU hSub q

private lemma isIso_nbhdCohomologyMap_of_eq {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A₁ A₂ B₁ B₂ : Set X} {A₁' A₂' B₁' B₂' : Set Y}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hA' : A₁' = A₂') (hB' : B₁' = B₂')
    (hfA₁ : Set.MapsTo f A₁ A₁') (hfB₁ : Set.MapsTo f B₁ B₁')
    (hfA₂ : Set.MapsTo f A₂ A₂') (hfB₂ : Set.MapsTo f B₂ B₂') (q : ℕ)
    (h : IsIso (nbhdCohomologyMap f hfA₁ hfB₁ q)) :
    IsIso (nbhdCohomologyMap f hfA₂ hfB₂ q) := by
  subst hA; subst hB; subst hA'; subst hB'; exact h

/-- For an open subset `U ⊆ EuclideanSpace ℝ (Fin k)` and `q > k`, `H^q_c(U; ℚ) = 0`. -/
theorem isZero_compactSupportCohomology_of_gt {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U) {q : ℕ} (hq : k < q) :
    IsZero ((TopCat.of ↥U).compactSupportCohomology ratMod ℚ ratMod q) := by
  by_cases hk : k = 0
  · subst hk; have : Finite ↥U := Finite.of_subsingleton
    have hZ : IsZero ((TopCat.of ↥U).singularCohomology ratMod ℚ ratMod q) := by
      by_cases hUne : U.Nonempty
      · have : Unique ↥U := uniqueOfSubsingleton hUne.to_subtype.some
        exact TauCeti.isZero_singularCohomology_point ratMod ℚ ratMod (TopCat.of ↥U) (by omega)
      · have : IsEmpty ↥U := Set.isEmpty_coe_sort.2 (Set.not_nonempty_iff_eq_empty.1 hUne)
        exact TauCeti.isZero_singularCohomology_of_isEmpty ratMod ℚ ratMod (TopCat.of ↥U) q
    exact hZ.of_iso (TopCat.compactSupportCohomologyIsoOfCompactSpace (X := TopCat.of ↥U)
      (R := ratMod) (k := ℚ) (M := ratMod) q)
  · have hkpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by simp; omega
    refine isZero_compactSupportCohomology_of_compacts fun K ↦ ?_
    let P := TopPair.ofSubset (K : Set (TopCat.of ↥U))ᶜ
    have h1 := isZero_singularCohomology_open_of_ge hU hkpos (q := q) (by simp; omega)
    let V : Set (EuclideanSpace ℝ (Fin k)) := U \ ((Subtype.val : ↥U → _) '' (K : Set ↥U))
    let eV : ↥(Kᶜ : Set (TopCat.of ↥U)) ≃ₜ ↥V :=
      { toFun := fun y ↦ ⟨y.1.1, y.1.2, fun ⟨z, hzK, hzeq⟩ ↦ y.2 (Subtype.ext hzeq ▸ hzK)⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, fun hxK ↦ x.2.2 ⟨⟨x.1, x.2.1⟩, hxK, rfl⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have h2 : IsZero (P.snd.singularCohomology ratMod ℚ ratMod (q - 1)) :=
      (isZero_singularCohomology_open_of_ge
        (hU.sdiff (K.isCompact.image continuous_subtype_val).isClosed) hkpos
        (by simp; omega)).of_iso ((TauCeti.singularCohomologyFunctor ratMod ℚ ratMod (q - 1)).mapIso
          (TopCat.isoOfHomeo eV).op).symm
    have : Mono (P.singularCohomologyπ ratMod ℚ ratMod q) :=
      (P.singularCohomology_exact_relative ratMod ℚ ratMod (q - 1) q (by omega)).mono_g
        (h2.eq_of_src _ _)
    exact IsZero.of_mono_eq_zero (P.singularCohomologyπ ratMod ℚ ratMod q) (h1.eq_of_tgt _ _)

private def openBox {k : ℕ} (a b : Fin k → ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ i, a i < x i ∧ x i < b i}

private def closedBox {k : ℕ} (a b : Fin k → ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

private lemma isOpen_openBox {k : ℕ} (a b : Fin k → ℝ) : IsOpen (openBox a b) := by
  rw [show openBox a b = ⋂ i : Fin k, (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) ⁻¹'
      Set.Ioo (a i) (b i) by ext x; simp [openBox, Set.mem_Ioo]]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i)

private lemma openBox_subset_closedBox {k : ℕ} (a b : Fin k → ℝ) :
    openBox a b ⊆ closedBox a b := fun _ hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩

private lemma openBox_inter {k : ℕ} (a₁ b₁ a₂ b₂ : Fin k → ℝ) :
    openBox a₁ b₁ ∩ openBox a₂ b₂ =
      openBox (fun i ↦ max (a₁ i) (a₂ i)) (fun i ↦ min (b₁ i) (b₂ i)) := by
  ext x; simp only [Set.mem_inter_iff, openBox, Set.mem_ofPred_eq, max_lt_iff, lt_min_iff]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨⟨(h1 i).1, (h2 i).1⟩, (h1 i).2, (h2 i).2⟩,
    fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩⟩

private lemma closedBox_inter_subset_right {k : ℕ} (a₁ b₁ a₂ b₂ : Fin k → ℝ) :
    closedBox (fun i ↦ max (a₁ i) (a₂ i)) (fun i ↦ min (b₁ i) (b₂ i)) ⊆ closedBox a₂ b₂ :=
  fun _ hx i ↦ ⟨(le_max_right _ _).trans (hx i).1, (hx i).2.trans (min_le_right _ _)⟩

private lemma convex_openBox {k : ℕ} (a b : Fin k → ℝ) : Convex ℝ (openBox a b) :=
  fun u hx v hy r s hr hs hrs i ↦ by
    have ⟨h1, h2⟩ := hx i; have ⟨h3, h4⟩ := hy i
    change a i < (r • u + s • v) i ∧ (r • u + s • v) i < b i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have ha : r * a i + s * a i = a i := by linear_combination a i * hrs
    have hb : r * b i + s * b i = b i := by linear_combination b i * hrs
    rcases eq_or_lt_of_le hr with rfl | hr'
    · rw [zero_add] at hrs; subst hrs; simp [h3, h4]
    · exact ⟨by linarith [mul_pos hr' (sub_pos.2 h1), mul_nonneg hs (sub_nonneg.2 h3.le)],
        by linarith [mul_pos hr' (sub_pos.2 h2), mul_nonneg hs (sub_nonneg.2 h4.le)]⟩

private lemma nonempty_openBox {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    (openBox a b).Nonempty :=
  ⟨WithLp.toLp 2 (fun i ↦ (a i + b i) / 2), fun i ↦ by
    change a i < (a i + b i) / 2 ∧ (a i + b i) / 2 < b i; constructor <;> linarith [hab i]⟩

/-- Affine homeomorphism `closedBall (0 : Fin k → ℝ) 1 ≃ₜ closedBox a b`. -/
private def closedBoxHomeoClosedBall {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    Metric.closedBall (0 : Fin k → ℝ) 1 ≃ₜ closedBox a b where
  toFun t := ⟨WithLp.toLp 2 (fun i ↦ (a i + b i) / 2 + (b i - a i) / 2 * t.1 i), fun i ↦ by
    have h1 : ‖t.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.1 t.2
    have ⟨hlo, hhi⟩ := abs_le.1
      ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm t.1 i).trans h1))
    change a i ≤ _ ∧ _ ≤ b i; constructor <;> nlinarith [hab i]⟩
  invFun x := ⟨fun i ↦ (2 * x.1 i - (a i + b i)) / (b i - a i), by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs, abs_le]
    have hpos : 0 < b i - a i := sub_pos.2 (hab i); have ⟨h1, h2⟩ := x.2 i
    exact ⟨(le_div_iff₀ hpos).2 (by linarith), (div_le_iff₀ hpos).2 (by linarith)⟩⟩
  left_inv t := Subtype.ext (funext fun i ↦ by
    have hne : b i - a i ≠ 0 := sub_ne_zero.2 (hab i).ne'
    change (2 * ((a i + b i) / 2 + (b i - a i) / 2 * t.1 i) - (a i + b i)) / (b i - a i) = t.1 i
    field_simp [hne]; ring)
  right_inv x := Subtype.ext (by
    ext i; have hne : b i - a i ≠ 0 := sub_ne_zero.2 (hab i).ne'
    change (a i + b i) / 2 + (b i - a i) / 2 * ((2 * x.1 i - (a i + b i)) / (b i - a i)) = x.1 i
    field_simp [hne]; ring)
  continuous_toFun := ((PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp (continuous_pi fun i ↦
    continuous_const.add (continuous_const.mul ((continuous_apply i).comp
      continuous_subtype_val)))).subtype_mk _
  continuous_invFun := (continuous_pi fun i ↦
    ((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).comp
      continuous_subtype_val)).sub continuous_const).div_const _).subtype_mk _

private lemma closedBoxHomeoClosedBall_mem_openBox_iff {k : ℕ} {a b : Fin k → ℝ}
    (hab : ∀ i, a i < b i) (t : Metric.closedBall (0 : Fin k → ℝ) 1) :
    (closedBoxHomeoClosedBall hab t).1 ∈ openBox a b ↔ t.1 ∈ Metric.ball (0 : Fin k → ℝ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_lt]; have hpos : 0 < b i - a i := sub_pos.2 (hab i)
  change (a i < (a i + b i) / 2 + (b i - a i) / 2 * t.1 i ∧
      (a i + b i) / 2 + (b i - a i) / 2 * t.1 i < b i) ↔ (-1 < t.1 i ∧ t.1 i < 1)
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩

private lemma isCompact_closedBox {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    IsCompact (closedBox a b) := by
  rw [show closedBox a b = Set.range (fun t ↦ (closedBoxHomeoClosedBall hab t).1) from
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨(closedBoxHomeoClosedBall hab).symm ⟨x, hx⟩, by simp⟩,
      fun ⟨t, ht⟩ ↦ ht ▸ (closedBoxHomeoClosedBall hab t).2⟩]
  exact isCompact_range (continuous_subtype_val.comp (closedBoxHomeoClosedBall hab).continuous)

/-- For a continuous injection `h : closedBall (0 : Fin k → ℝ) 1 → E` (`k < dim E`), with
`D = stereoIncl '' range h` and `S = stereoIncl '' (h '' sphere)`, `ℋ^q(SphereComp E; D, S)`
vanishes for `q ≠ k` and is isomorphic to `ratMod` for `q = k`. -/
private theorem nbhdStereoBox_cohomology {k : ℕ} (hkn : k < Module.finrank ℝ E)
    {h : Metric.closedBall (0 : Fin k → ℝ) 1 → E} (hc : Continuous h) (hi : Function.Injective h) :
    (∀ q, q ≠ k → IsZero (nbhdCohomology (TopCat.of (SphereComp E))
      (stereoIncl E '' Set.range h)
      (stereoIncl E '' Set.range (fun s : Metric.sphere (0 : Fin k → ℝ) 1 ↦
        h ⟨s.1, Metric.sphere_subset_closedBall s.2⟩)) q)) ∧
    Nonempty (nbhdCohomology (TopCat.of (SphereComp E))
      (stereoIncl E '' Set.range h)
      (stereoIncl E '' Set.range (fun s : Metric.sphere (0 : Fin k → ℝ) 1 ↦
        h ⟨s.1, Metric.sphere_subset_closedBall s.2⟩)) k ≅ ratMod) := by
  let X := TopCat.of (SphereComp E)
  set D : Set X := stereoIncl E '' Set.range h
  let hS : Metric.sphere (0 : Fin k → ℝ) 1 → E :=
    fun s ↦ h ⟨s.1, Metric.sphere_subset_closedBall s.2⟩
  set S : Set X := stereoIncl E '' Set.range hS
  have hcS : Continuous hS := hc.comp (continuous_subtype_val.subtype_mk _)
  have hiS : Function.Injective hS := fun _ _ hs ↦
    Subtype.ext (congrArg (Subtype.val : Metric.closedBall (0 : Fin k → ℝ) 1 → _) (hi hs))
  have hSD : S ⊆ D := Set.image_mono (Set.range_subset_iff.2 fun s ↦
    ⟨⟨s.1, Metric.sphere_subset_closedBall s.2⟩, rfl⟩)
  have hD_pos : ∀ q, q ≠ 0 → IsZero (nbhdCohomology X D ∅ q) :=
    fun q hq ↦ nbhdStereoClosedBall_isZero hc hi (by omega) hq
  have eD0 : nbhdCohomology X D ∅ 0 ≅ ratMod := nbhdStereoZeroIsoOfAcyclic (isCompact_range hc)
    (by omega) (isZero_reducedHomology_compl_closedBall hc hi _)
    (isZero_reducedHomology_compl_closedBall hc hi _)
  have hzero_triple : ∀ q, 1 ≤ q → IsZero (nbhdCohomology X S ∅ (q - 1)) →
      IsZero (nbhdCohomology X D ∅ q) → IsZero (nbhdCohomology X D S q) := fun q hq hS0 hD0 ↦ by
    have : Mono (nbhdCohomologyRes (X := X) (A := D) (A' := D) Set.Subset.rfl
        (Set.empty_subset S) q) :=
      (nbhdTriple_exact_outer (X := X) hSD (Set.empty_subset S) (q - 1) q (by omega)).mono_g
        (hS0.eq_of_src _ _)
    exact IsZero.of_mono_eq_zero (nbhdCohomologyRes (X := X) (A := D) (A' := D) Set.Subset.rfl
      (Set.empty_subset S) q) (hD0.eq_of_tgt _ _)
  have hDS0_of_mono : Mono (nbhdCohomologyRes (X := X) (B := ∅) (B' := ∅) hSD Set.Subset.rfl 0) →
      IsZero (nbhdCohomology X D S 0) := fun _ ↦ by
    have := mono_nbhdTriple_zero (X := X) hSD (Set.empty_subset S)
    exact IsZero.of_mono_eq_zero _ ((cancel_mono (nbhdCohomologyRes (X := X) (B := ∅) (B' := ∅)
      hSD Set.Subset.rfl 0)).1 ((nbhdTriple_res_comp (X := X) hSD (Set.empty_subset S) 0).trans
        zero_comp.symm))
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := Nat.lt_one_iff.1 hk0
    have hS_empty : S = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, ⟨s, _⟩, _⟩ ↦
      zero_ne_one (α := ℝ) (by simpa [Subsingleton.elim s.1 0] using Metric.mem_sphere.1 s.2)
    rw [hS_empty]; exact ⟨fun q hq ↦ hD_pos q hq, ⟨eD0⟩⟩
  · let sNeg : Metric.sphere (0 : Fin 1 → ℝ) 1 := ⟨fun _ ↦ -1, by
      rw [Metric.mem_sphere, dist_zero_right, pi_norm_const]; norm_num⟩
    let sPos : Metric.sphere (0 : Fin 1 → ℝ) 1 := ⟨fun _ ↦ 1, by
      rw [Metric.mem_sphere, dist_zero_right, pi_norm_const]; norm_num⟩
    have hRes0_ne := nbhdCohomologyRes_zero_ne_zero (X := X) hSD
      ⟨stereoIncl E (hS sPos), ⟨hS sPos, ⟨sPos, rfl⟩, rfl⟩⟩
    have hRes0_mono :
        Mono (nbhdCohomologyRes (X := X) (B := ∅) (B' := ∅) hSD Set.Subset.rfl 0) := by
      rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
      intro x hx; by_contra hx0; apply hRes0_ne
      let x' : ℚ := (eD0.hom x : ℚ)
      have hx' : x' ≠ 0 := fun h0 ↦
        hx0 (by simpa using congrArg eD0.inv (show eD0.hom x = 0 from h0))
      apply ModuleCat.hom_ext; ext y
      have hy : y = ((eD0.hom y : ℚ) * x'⁻¹) • x := by
        apply (ModuleCat.mono_iff_injective eD0.hom).1 inferInstance
        rw [map_smul]; let y' : ℚ := eD0.hom y; change y' = (y' * x'⁻¹) * x'; field_simp [hx']
      rw [hy, map_smul, hx, smul_zero]; rfl
    have hS_eq : S = {stereoIncl E (hS sNeg)} ∪ {stereoIncl E (hS sPos)} := by
      ext p; simp only [S, Set.mem_image, Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
      refine ⟨?_, fun hp ↦ hp.elim (fun h ↦ ⟨hS sNeg, ⟨sNeg, rfl⟩, h.symm⟩)
        (fun h ↦ ⟨hS sPos, ⟨sPos, rfl⟩, h.symm⟩)⟩
      rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      have hs : |s.1 0| = 1 := by
        have h1 : ‖s.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.1 s.2
        rw [show s.1 = fun _ ↦ s.1 0 from funext fun i ↦ by fin_cases i; rfl, pi_norm_const,
          Real.norm_eq_abs] at h1; exact h1
      rcases eq_or_eq_neg_of_abs_eq hs with h1 | h1
      · right; congr 2; ext i; fin_cases i; exact h1
      · left; congr 2; ext i; fin_cases i; exact h1
    have hS_disj : ({stereoIncl E (hS sNeg)} : Set X) ∩ {stereoIncl E (hS sPos)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ ↦ by
        have hs : sNeg = sPos := hiS ((isOpenEmbedding_stereoIncl E).injective (h1.symm.trans h2))
        linarith [congrArg (fun s : Metric.sphere (0 : Fin 1 → ℝ) 1 ↦ s.1 0) hs]
    have ePt : ∀ x : E, nbhdCohomology X {stereoIncl E x} ∅ 0 ≅ ratMod := fun x ↦
      have hr : stereoIncl E '' Set.range (fun _ : Metric.closedBall (0 : Fin 0 → ℝ) 1 ↦ x) =
          {stereoIncl E x} := Set.ext fun p ↦
        ⟨fun ⟨_, ⟨_, rfl⟩, h⟩ ↦ h.symm, fun h ↦ ⟨x, ⟨⟨0, by simp⟩, rfl⟩, h.symm⟩⟩
      eqToIso (by rw [hr]) ≪≫ nbhdStereoZeroIsoOfAcyclic (isCompact_range continuous_const)
        (by omega)
        (isZero_reducedHomology_compl_closedBall (k := 0) continuous_const
          (fun _ _ _ ↦ Subsingleton.elim _ _) _)
        (isZero_reducedHomology_compl_closedBall (k := 0) continuous_const
          (fun _ _ _ ↦ Subsingleton.elim _ _) _)
    have hS0_iso : nbhdCohomology X S ∅ 0 ≅ ratMod ⊞ ratMod := by
      let m := nbhdMVToBiprod (X := X) (A₁ := {stereoIncl E (hS sNeg)})
        (A₂ := {stereoIncl E (hS sPos)}) (B₁ := ∅) (B₂ := ∅) 0
      have hZ0 : IsZero (nbhdCohomology X ({stereoIncl E (hS sNeg)} ∩ {stereoIncl E (hS sPos)})
          (∅ ∩ ∅) 0) := by rw [hS_disj, Set.inter_self]; exact isZero_nbhdCohomology_self _ ∅ 0
      have : Epi m := (nbhdMV_exact₂ isClosed_singleton isClosed_singleton isClosed_empty
        isClosed_empty (Set.empty_subset _) (Set.empty_subset _) 0).epi_f (hZ0.eq_of_tgt _ _)
      have : Mono m := mono_nbhdMVToBiprod_zero; have := isIso_of_mono_of_epi m
      exact eqToIso (congrArg₂ (nbhdCohomology X · · 0) hS_eq (Set.union_self ∅).symm) ≪≫
        asIso m ≪≫ biprod.mapIso (ePt (hS sNeg)) (ePt (hS sPos))
    have hDS1 : Nonempty (nbhdCohomology X D S 1 ≅ ratMod) := by
      let f := (nbhdCohomologyRes (X := X) (B := ∅) (B' := ∅) hSD Set.Subset.rfl 0).hom
      let g := (nbhdTripleδ (X := X) (A := D) (B := S) (C := ∅) 0 1 rfl).hom
      let eS0 := (hS0_iso ≪≫ ModuleCat.biprodIsoProd ratMod ratMod).toLinearEquiv
      have hg_surj : Function.Surjective g := (ModuleCat.epi_iff_surjective _).1
        ((nbhdTriple_exact_outer (X := X) hSD (Set.empty_subset S) 0 1 rfl).epi_f
          ((hD_pos 1 one_ne_zero).eq_of_tgt _ _))
      have hker : LinearMap.ker g = LinearMap.range f := Submodule.ext fun y ↦
        ⟨fun hy ↦ (ShortComplex.moduleCat_exact_iff _).1
            (nbhdTriple_exact_inner (X := X) hSD (Set.empty_subset S) 0 1 rfl) y hy,
          fun ⟨x, hx⟩ ↦ hx ▸ ConcreteCategory.congr_hom (comp_nbhdTripleδ (X := X) hSD 0 1 rfl) x⟩
      have := eS0.symm.finiteDimensional; have := eD0.toLinearEquiv.symm.finiteDimensional
      have := Module.Finite.of_surjective g hg_surj
      have hfin1 : Module.finrank ℚ (nbhdCohomology X D S 1) = 1 := by
        have h1 := LinearMap.finrank_range_add_finrank_ker g
        rw [LinearMap.range_eq_top.2 hg_surj, finrank_top, hker,
          LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective _).1 hRes0_mono),
          eD0.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ),
          show Module.finrank ℚ (nbhdCohomology X S ∅ 0) = 2 by
            rw [eS0.finrank_eq, Module.finrank_prod]
            exact congrArg₂ (· + ·) (Module.finrank_self ℚ) (Module.finrank_self ℚ)] at h1
        omega
      exact ⟨(LinearEquiv.ofFinrankEq _ ℚ (hfin1.trans (Module.finrank_self ℚ).symm)).toModuleIso⟩
    refine ⟨fun q hq ↦ ?_, hDS1⟩
    rcases q with _ | _ | q'
    · exact hDS0_of_mono hRes0_mono
    · exact absurd rfl hq
    · exact hzero_triple (q' + 2) (by omega)
        (nbhdStereoSphere_isZero_of_pos le_rfl hkn hcS hiS (Nat.succ_pos q') (by omega))
        (hD_pos (q' + 2) (by omega))
  · let s0 : Metric.sphere (0 : Fin k → ℝ) 1 := ⟨fun i ↦ if i.1 = 0 then 1 else 0, by
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
      exact_mod_cast le_antisymm (Finset.sup_le fun i _ ↦ by split_ifs <;> simp)
        (le_trans (by simp) (Finset.le_sup (f := fun i : Fin k ↦
          ‖(if i.1 = 0 then (1 : ℝ) else 0)‖₊) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))))⟩
    have hRes0_iso : IsIso (nbhdCohomologyRes (X := X) hSD Set.Subset.rfl 0) :=
      isIso_of_ne_zero_of_iso_ratMod eD0 (nbhdStereoZeroIsoOfAcyclic (isCompact_range hcS)
        (by omega) (isZero_reducedHomology_compl_sphere hcS hiS (by omega))
        (isZero_reducedHomology_compl_sphere hcS hiS (by omega))) _
        (nbhdCohomologyRes_zero_ne_zero (X := X) hSD ⟨_, ⟨hS s0, ⟨s0, rfl⟩, rfl⟩⟩)
    have hk1 : k - 1 + 1 = k := by omega
    have := isIso_nbhdTripleδ_of_isZero (X := X) hSD (Set.empty_subset S) (k - 1) k
      (hD_pos (k - 1) (by omega)) (hD_pos k (by omega)) hk1
    refine ⟨fun q hq ↦ ?_, ⟨(asIso (nbhdTripleδ (X := X) (A := D) (B := S) (C := ∅)
        (k - 1) k hk1)).symm ≪≫ nbhdStereoSphereIsoOfGeTwo hk2 hkn hcS hiS⟩⟩
    rcases q with _ | _ | q'
    · exact hDS0_of_mono inferInstance
    · have : Mono (nbhdCohomologyRes (X := X) (A := D) (A' := D) Set.Subset.rfl
          (Set.empty_subset S) 1) :=
        (nbhdTriple_exact_outer (X := X) hSD (Set.empty_subset S) 0 1 rfl).mono_g
          ((cancel_epi (nbhdCohomologyRes (X := X) hSD Set.Subset.rfl 0)).1
            ((comp_nbhdTripleδ (X := X) hSD 0 1 rfl).trans comp_zero.symm))
      exact IsZero.of_mono_eq_zero (nbhdCohomologyRes (X := X) (A := D) (A' := D) Set.Subset.rfl
        (Set.empty_subset S) 1) ((hD_pos 1 one_ne_zero).eq_of_tgt _ _)
    · exact hzero_triple (q' + 2) (by omega)
        (nbhdStereoSphere_isZero_of_pos (by omega) hkn hcS hiS (Nat.succ_pos q') (by omega))
        (hD_pos (q' + 2) (by omega))

/-- **Step 1 (Box Base Case)**: `nbhdToCompactSupportMap` is an isomorphism in every degree for
any open box `openBox a b` whose closure `closedBox a b` is contained in `Ω`. -/
private theorem isIso_nbhdToCompactSupportMap_of_box {k : ℕ} {F : Set E}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    (hkn : k < Module.finrank ℝ E) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (hcl : closedBox a b ⊆ Ω) (q : ℕ) :
    IsIso (nbhdToCompactSupportMap hF hΩ e (isOpen_openBox a b) q) := by
  let B := openBox a b; let D₀ := closedBox a b; let S₀ := D₀ \ B
  let D := submanifoldImage e D₀; let S := submanifoldImage e S₀
  have hD₀_comp := isCompact_closedBox hab
  have hS₀_comp : IsCompact S₀ := hD₀_comp.diff (isOpen_openBox a b)
  let cB := closedBoxHomeoClosedBall hab
  let hD : Metric.closedBall (0 : Fin k → ℝ) 1 → E := fun t ↦ (e ⟨(cB t).1, hcl (cB t).2⟩).1
  have hcD : Continuous hD := continuous_subtype_val.comp
    (e.continuous.comp ((continuous_subtype_val.comp cB.continuous).subtype_mk _))
  have hiD : Function.Injective hD := fun _ _ h ↦ cB.injective (Subtype.ext
    (congrArg (Subtype.val : ↥Ω → EuclideanSpace ℝ (Fin k)) (e.injective (Subtype.ext h))))
  have hhD_inv : ∀ y (hy : y ∈ F) (hyD : (e.symm ⟨y, hy⟩).1 ∈ D₀),
      hD (cB.symm ⟨(e.symm ⟨y, hy⟩).1, hyD⟩) = y := fun y hy hyD ↦ by
    have hsub : (⟨(cB (cB.symm ⟨(e.symm ⟨y, hy⟩).1, hyD⟩)).1, hcl (cB _).2⟩ : ↥Ω) =
        e.symm ⟨y, hy⟩ := Subtype.ext (congrArg (Subtype.val : ↥D₀ → _) (cB.apply_symm_apply _))
    change (e ⟨(cB _).1, _⟩).1 = y; rw [hsub, e.apply_symm_apply]
  have hrangeD : Set.range hD = D := Set.ext fun y ↦ by
    rw [mem_submanifoldImage]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ ⟨(e _).2, by rw [e.symm_apply_apply]; exact (cB t).2⟩,
      fun ⟨hy, hyD⟩ ↦ ⟨cB.symm ⟨(e.symm ⟨y, hy⟩).1, hyD⟩, hhD_inv y hy hyD⟩⟩
  have hrangeS : Set.range (fun s : Metric.sphere (0 : Fin k → ℝ) 1 ↦
      hD ⟨s.1, Metric.sphere_subset_closedBall s.2⟩) = S := Set.ext fun y ↦ by
    rw [mem_submanifoldImage]
    refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ ⟨(e _).2, by
      rw [e.symm_apply_apply]
      exact ⟨(cB _).2, fun hB ↦ absurd
        (Metric.mem_ball.1 ((closedBoxHomeoClosedBall_mem_openBox_iff hab _).1 hB))
        (not_lt.2 (Metric.mem_sphere.1 s.2).ge)⟩⟩, fun ⟨hy, hyD, hyB⟩ ↦ ?_⟩
    let t := cB.symm ⟨(e.symm ⟨y, hy⟩).1, hyD⟩
    have ht : (cB t).1 = (e.symm ⟨y, hy⟩).1 := congrArg Subtype.val (cB.apply_symm_apply _)
    have hts : t.1 ∈ Metric.sphere (0 : Fin k → ℝ) 1 := Metric.mem_sphere.2 (le_antisymm
      (Metric.mem_closedBall.1 t.2) (not_lt.1 fun hlt ↦
        hyB (ht ▸ (closedBoxHomeoClosedBall_mem_openBox_iff hab t).2 hlt)))
    exact ⟨⟨t.1, hts⟩, hhD_inv y hy hyD⟩
  have hD_comp : IsCompact D := hrangeD ▸ isCompact_range hcD
  have hS_eq : D \ submanifoldImage e B = S := Set.ext fun y ↦ by
    simp only [D, S, S₀, Set.mem_sdiff, mem_submanifoldImage]
    exact ⟨fun ⟨⟨hy, hyD⟩, hnot⟩ ↦ ⟨hy, hyD, fun hB ↦ hnot ⟨hy, hB⟩⟩,
      fun ⟨hy, hyD, hyB⟩ ↦ ⟨⟨hy, hyD⟩, fun ⟨_, hB⟩ ↦ hyB hB⟩⟩
  have hsubE_D : stereoIncl E '' D ⊆ closedCompactify E F := fun _ ⟨y, hy, h⟩ ↦
    h ▸ (mem_closedCompactify E).2 (Or.inl ⟨y, submanifoldImage_subset e D₀ hy, rfl⟩)
  have hsubE_S : stereoIncl E '' S ⊆ closedCompactify E (F \ submanifoldImage e B) :=
    fun _ ⟨y, hy, h⟩ ↦ by
      rw [← hS_eq] at hy; exact h ▸ (mem_closedCompactify E).2
        (Or.inl ⟨y, ⟨submanifoldImage_subset e D₀ hy.1, hy.2⟩, rfl⟩)
  have hIsoExcE := isIso_nbhdCohomologyRes_excision_stereo hD_comp
    (isClosed_sdiff_submanifoldImage hF e (isOpen_openBox a b)) (submanifoldImage_subset e D₀)
    (Set.inter_subset_right.trans (submanifoldImage_mono e (openBox_subset_closedBox a b)))
    hS_eq rfl rfl hsubE_D hsubE_S q
  have hsub₀_S : stereoIncl (EuclideanSpace ℝ (Fin k)) '' S₀ ⊆ closedCompactify _ Bᶜ :=
    fun _ ⟨x, ⟨_, hxB⟩, h⟩ ↦ h ▸ (mem_closedCompactify _).2 (Or.inl ⟨x, hxB, rfl⟩)
  have hIsoExc₀ := isIso_nbhdCohomologyRes_excision_stereo (A := Set.univ) (B := B) hD₀_comp
    ((Set.compl_eq_univ_sdiff B).symm ▸ (isOpen_openBox a b).isClosed_compl) (Set.subset_univ _)
    (Set.inter_subset_right.trans (openBox_subset_closedBox a b)) rfl closedCompactify_univ
    (by rw [← Set.compl_eq_univ_sdiff]) (Set.subset_univ _) hsub₀_S q
  have hMaps : ∀ {T : Set (EuclideanSpace ℝ (Fin k))}, T ⊆ Ω →
      Set.MapsTo (compactifySubmanifoldMap hF hΩ e) (stereoIncl _ '' T)
        (stereoIncl E '' submanifoldImage e T) := fun hT _ ⟨x, hxT, hx⟩ ↦ by
    subst hx; rw [compactifySubmanifoldMap_stereoIncl hF hΩ e (hT hxT)]
    exact ⟨(e ⟨x, hT hxT⟩).1, (mem_submanifoldImage e _ _).2
      ⟨(e ⟨x, hT hxT⟩).2, by rw [e.symm_apply_apply]; exact hxT⟩, rfl⟩
  have hMapsD := hMaps hcl
  have hMapsS := hMaps (T := S₀) (Set.sdiff_subset.trans hcl)
  rw [nbhdToCompactSupportMap_def]
  suffices hMapIso : IsIso (nbhdCohomologyMap (compactifySubmanifoldMap hF hΩ e) hMapsD hMapsS q) by
    let φ := nbhdCohomologyMap (compactifySubmanifoldMap hF hΩ e)
      (mapsTo_univ_compactifySubmanifoldMap hF hΩ e)
      (mapsTo_compl_compactifySubmanifoldMap hF hΩ e (W := B)) q
    let r₀ := nbhdCohomologyRes (Set.subset_univ (stereoIncl _ '' D₀)) hsub₀_S q
    have : IsIso (φ ≫ r₀) := by
      rw [show φ ≫ r₀ = nbhdCohomologyRes hsubE_D hsubE_S q ≫
        nbhdCohomologyMap (compactifySubmanifoldMap hF hΩ e) hMapsD hMapsS q by
        rw [nbhdCohomologyMap_comp_res, nbhdCohomologyRes_comp_map]]
      exact IsIso.comp_isIso
    have := IsIso.of_isIso_comp_right φ r₀; exact IsIso.comp_isIso
  have ⟨hE_zero, ⟨eEk⟩⟩ := nbhdStereoBox_cohomology hkn hcD hiD
  have hE_zero' : ∀ q', q' ≠ k → IsZero (nbhdCohomology (TopCat.of (SphereComp E))
      (stereoIncl E '' D) (stereoIncl E '' S) q') := by simpa [hrangeD, hrangeS] using hE_zero
  have eEk' : nbhdCohomology (TopCat.of (SphereComp E))
      (stereoIncl E '' D) (stereoIncl E '' S) k ≅ ratMod := by simpa [hrangeD, hrangeS] using eEk
  have : ContractibleSpace ↥B := (convex_openBox a b).contractibleSpace (nonempty_openBox hab)
  rcases eq_or_ne q k with rfl | hqk
  · have : PathConnectedSpace (TopCat.of ↥B) := inferInstance
    let eTgt_rat : nbhdCohomology (TopCat.of (SphereComp (EuclideanSpace ℝ (Fin q))))
        (stereoIncl _ '' D₀) (stereoIncl _ '' S₀) q ≅ ratMod :=
      (@asIso _ _ _ _ _ hIsoExc₀).symm ≪≫ (compactSupportNbhdIso (isOpen_openBox a b) q).symm ≪≫
        @asIso _ _ _ _ (openDualityMap (isOpenEmbedding_subtypeVal_topCat (isOpen_openBox a b))
          q 0 (by simp)) (isIso_openDualityMap
          (isOpenEmbedding_subtypeVal_topCat (isOpen_openBox a b)) q 0 (by simp)) ≪≫
        asIso ((TopCat.of ↥B).singularHomology₀ε ratMod)
    refine isIso_of_ne_zero_of_iso_ratMod eEk' eTgt_rat _ ?_
    let f₀ : TopCat.of ↥Ω ⟶ TopCat.of E :=
      TopCat.ofHom ⟨fun x ↦ (e x).1, continuous_subtype_val.comp e.continuous⟩
    let D₀' : Set (TopCat.of ↥Ω) := (Subtype.val : ↥Ω → _) ⁻¹' D₀
    let S₀' : Set (TopCat.of ↥Ω) := (Subtype.val : ↥Ω → _) ⁻¹' S₀
    have hcomp' : ∀ {T}, IsCompact T → T ⊆ Ω → IsCompact ((Subtype.val : ↥Ω → _) ⁻¹' T) :=
      fun hT hTΩ ↦ hΩ.isOpenEmbedding_subtypeVal.isEmbedding.isInducing.isCompact_preimage' hT
        (by simpa [Subtype.range_coe] using hTΩ)
    have hf₀_maps : ∀ T, Set.MapsTo f₀ ((Subtype.val : ↥Ω → _) ⁻¹' T) (submanifoldImage e T) :=
      fun T x hx ↦ (mem_submanifoldImage e T _).2
        ⟨(e x).2, by change (e.symm (e x)).1 ∈ T; rw [e.symm_apply_apply]; exact hx⟩
    have hf₀D := hf₀_maps D₀; have hf₀S := hf₀_maps S₀
    choose g_coord hg_coord using fun i : Fin q ↦ ContinuousMap.exists_restrict_eq hD_comp.isClosed
      ⟨fun y : ↥D ↦ (e.symm ⟨y.1, submanifoldImage_subset e D₀ y.2⟩).1 i,
        (PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) i).comp (continuous_subtype_val.comp
          (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)))⟩
    let g : TopCat.of E ⟶ TopCat.of (EuclideanSpace ℝ (Fin q)) :=
      TopCat.ofHom ⟨fun y ↦ WithLp.toLp 2 (fun i ↦ g_coord i y),
        (PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).comp
          (continuous_pi fun i ↦ (g_coord i).continuous)⟩
    have hg_on_D : ∀ y : E, ∀ hy : y ∈ D,
        g y = (e.symm ⟨y, submanifoldImage_subset e D₀ hy⟩).1 := fun y hy ↦ by
      ext i; exact congrArg (fun φ : C(↥D, ℝ) ↦ φ ⟨y, hy⟩) (hg_coord i)
    have hgD : Set.MapsTo g D D₀ := fun y hy ↦ by
      rw [hg_on_D y hy]; exact ((mem_submanifoldImage e D₀ y).1 hy).2
    have hgS : Set.MapsTo g S S₀ := fun y hy ↦ by
      rw [hg_on_D y (submanifoldImage_mono e Set.sdiff_subset hy)]
      exact ((mem_submanifoldImage e S₀ y).1 hy).2
    let jΩ : TopCat.of ↥Ω ⟶ TopCat.of (EuclideanSpace ℝ (Fin q)) :=
      TopCat.ofHom (ContinuousMap.subtypeVal Ω)
    have hjΩD : Set.MapsTo jΩ D₀' D₀ := fun _ h ↦ h
    have hjΩS : Set.MapsTo jΩ S₀' S₀ := fun _ h ↦ h
    let H : (f₀ ≫ g).hom.Homotopy jΩ.hom :=
      { toFun := fun p ↦ (1 - (p.1 : ℝ)) • g (f₀ p.2) + (p.1 : ℝ) • p.2.1
        continuous_toFun := by fun_prop
        map_zero_left := fun _ ↦ by simp
        map_one_left := fun _ ↦ by simp [jΩ] }
    have hHfix : ∀ (t : unitInterval) (x : ↥Ω), x ∈ D₀' → H (t, x) = x.1 := fun t x hx ↦ by
      have hgx : g (f₀ x) = x.1 := by rw [hg_on_D (f₀ x) (hf₀D hx)]; simp [f₀]
      change (1 - (t : ℝ)) • g (f₀ x) + (t : ℝ) • x.1 = x.1
      rw [hgx, ← add_smul, sub_add_cancel, one_smul]
    have hhom : nbhdCohomologyMap g hgD hgS q ≫ nbhdCohomologyMap f₀ hf₀D hf₀S q =
        nbhdCohomologyMap jΩ hjΩD hjΩS q := by
      rw [nbhdCohomologyMap_comp]
      exact nbhdCohomologyMap_eq_of_homotopy (hcomp' hD₀_comp hcl)
        (hcomp' hS₀_comp (Set.sdiff_subset.trans hcl)) H
        (fun t x hx ↦ by dsimp only; rw [hHfix t x hx]; exact hx)
        (fun t x hx ↦ by dsimp only; rw [hHfix t x hx.1]; exact hx) q
    have hjΩ_im : ∀ {T : Set (EuclideanSpace ℝ (Fin q))}, T ⊆ Ω →
        jΩ '' ((Subtype.val : ↥Ω → _) ⁻¹' T) = T := fun hT ↦ Set.ext fun x ↦
      ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hT hx⟩, hx, rfl⟩⟩
    have hjΩ_iso := isIso_nbhdCohomologyMap_of_eq jΩ rfl rfl (hjΩ_im hcl)
      (hjΩ_im (T := S₀) (Set.sdiff_subset.trans hcl)) _ _ hjΩD hjΩS q
      (isIso_nbhdCohomologyMap_of_isOpenEmbedding jΩ (isOpenEmbedding_subtypeVal_topCat hΩ) q)
    have hstE_iso := isIso_nbhdCohomologyMap_of_isOpenEmbedding (stereoIncl E)
      (isOpenEmbedding_stereoIncl E) (A := D) (B := S) q
    have hstΩ_im : ∀ {T : Set (EuclideanSpace ℝ (Fin q))}, T ⊆ Ω →
        stereoOpenIncl Ω '' ((Subtype.val : ↥Ω → _) ⁻¹' T) = stereoIncl _ '' T := fun hT ↦
      Set.ext fun p ↦ ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.1, hx, (stereoOpenIncl_apply Ω x).symm⟩,
        fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hT hx⟩, hx, (stereoOpenIncl_apply Ω ⟨x, hT hx⟩).trans h⟩⟩
    have hstΩ_maps : ∀ T, Set.MapsTo (stereoOpenIncl Ω) ((Subtype.val : ↥Ω → _) ⁻¹' T)
        (stereoIncl _ '' T) := fun _ x hx ↦ ⟨x.1, hx, (stereoOpenIncl_apply Ω x).symm⟩
    have hstΩ_iso := isIso_nbhdCohomologyMap_of_eq (stereoOpenIncl Ω) rfl rfl (hstΩ_im hcl)
      (hstΩ_im (T := S₀) (Set.sdiff_subset.trans hcl)) _ _ (hstΩ_maps D₀) (hstΩ_maps S₀) q
      (isIso_nbhdCohomologyMap_of_isOpenEmbedding (stereoOpenIncl Ω)
        (isOpenEmbedding_stereoOpenIncl hΩ) q)
    have hsq : nbhdCohomologyMap (stereoIncl E) (Set.mapsTo_image _ D) (Set.mapsTo_image _ S) q ≫
          nbhdCohomologyMap f₀ hf₀D hf₀S q =
        nbhdCohomologyMap (compactifySubmanifoldMap hF hΩ e) hMapsD hMapsS q ≫
          nbhdCohomologyMap (stereoOpenIncl Ω) (hstΩ_maps D₀) (hstΩ_maps S₀) q := by
      rw [nbhdCohomologyMap_comp, nbhdCohomologyMap_comp]
      refine nbhdCohomologyMap_congr (TopCat.ext fun x ↦ ?_) _ _ _ _ q
      change stereoIncl E (e x).1 = compactifySubmanifoldMap hF hΩ e (stereoOpenIncl Ω x)
      rw [stereoOpenIncl_apply, compactifySubmanifoldMap_stereoIncl hF hΩ e x.2]
    intro hzero; rw [hzero, zero_comp] at hsq
    rw [(cancel_epi (nbhdCohomologyMap (stereoIncl E) (Set.mapsTo_image _ D)
      (Set.mapsTo_image _ S) q)).1 (hsq.trans comp_zero.symm), comp_zero] at hhom
    exact one_ne_zero (α := ℚ) ((ModuleCat.subsingleton_of_isZero
      (((IsZero.of_epi_eq_zero (nbhdCohomologyMap jΩ hjΩD hjΩS q) hhom.symm).of_iso
        (@asIso _ _ _ _ _ hstΩ_iso)).of_iso eTgt_rat.symm)).elim (1 : ℚ) 0)
  · have hZtgt_cs : IsZero ((TopCat.of ↥B).compactSupportCohomology ratMod ℚ ratMod q) := by
      rcases lt_or_gt_of_ne hqk with hlt | hgt
      · exact (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace ratMod (TopCat.of ↥B)
          (by omega)).of_iso (@asIso _ _ _ _ _ (isIso_openDualityMap
            (isOpenEmbedding_subtypeVal_topCat (isOpen_openBox a b)) q (k - q) (by simp; omega)))
      · exact isZero_compactSupportCohomology_of_gt (isOpen_openBox a b) hgt
    exact ⟨0, (hE_zero' q hqk).eq_of_src _ _, (hZtgt_cs.of_iso ((@asIso _ _ _ _ _ hIsoExc₀).symm ≪≫
      (compactSupportNbhdIso (isOpen_openBox a b) q).symm)).eq_of_src _ _⟩

end BoxBaseCase

/-! ### 3. Four-Step Bootstrap: Mayer–Vietoris, Finite Box Unions, and Directed Unions -/

section Bootstrap

variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isIso_nbhdToCompactSupportMap_iff {k : ℕ} {F : Set E}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    {W : Set (EuclideanSpace ℝ (Fin k))} (hW : IsOpen W) (q : ℕ) :
    IsIso (nbhdToCompactSupportMap hF hΩ e hW q) ↔
      IsIso (nbhdCohomologyMap (compactifySubmanifoldMap hF hΩ e)
        (mapsTo_univ_compactifySubmanifoldMap hF hΩ e)
        (mapsTo_compl_compactifySubmanifoldMap hF hΩ e (W := W)) q) := by
  rw [nbhdToCompactSupportMap_def]
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_right _ (compactSupportNbhdIso hW q).inv,
    fun _ ↦ IsIso.comp_isIso⟩

private lemma isIso_nbhdToCompactSupportMap_congr {k : ℕ} {F : Set E}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    {W₁ W₂ : Set (EuclideanSpace ℝ (Fin k))} (h : W₁ = W₂) (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (q : ℕ) (hiso : IsIso (nbhdToCompactSupportMap hF hΩ e hW₁ q)) :
    IsIso (nbhdToCompactSupportMap hF hΩ e hW₂ q) := by subst h; exact hiso

private lemma isIso_nbhdToCompactSupportMap_empty {k : ℕ} {F : Set E}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    (q : ℕ) : IsIso (nbhdToCompactSupportMap hF hΩ e isOpen_empty q) := by
  rw [isIso_nbhdToCompactSupportMap_iff]
  have hZ1 : IsZero (nbhdCohomology (TopCat.of (SphereComp E)) (closedCompactify E F)
      (closedCompactify E (F \ submanifoldImage e ∅)) q) := by
    rw [submanifoldImage_empty, Set.sdiff_empty]; exact isZero_nbhdCohomology_self _ _ q
  have hZ2 : IsZero (nbhdCohomology (TopCat.of (SphereComp (EuclideanSpace ℝ (Fin k)))) Set.univ
      (closedCompactify _ (∅ : Set _)ᶜ) q) := by
    rw [Set.compl_empty, closedCompactify_univ]; exact isZero_nbhdCohomology_self _ _ q
  exact ⟨0, hZ1.eq_of_src _ _, hZ2.eq_of_src _ _⟩

/-- `closedCompactify` commutes with binary union. -/
lemma closedCompactify_union {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S₁ S₂ : Set F) :
    closedCompactify F S₁ ∪ closedCompactify F S₂ = closedCompactify F (S₁ ∪ S₂) := by
  ext p; simp only [Set.mem_union, mem_closedCompactify]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.imp (fun ⟨x, hx, he⟩ ↦ ⟨x, Or.inl hx, he⟩) id)
      (fun h2 ↦ h2.imp (fun ⟨x, hx, he⟩ ↦ ⟨x, Or.inr hx, he⟩) id),
    fun h ↦ h.elim (fun ⟨x, hx, he⟩ ↦ hx.imp (fun h1 ↦ Or.inl ⟨x, h1, he⟩)
      (fun h2 ↦ Or.inl ⟨x, h2, he⟩)) (fun hi ↦ Or.inl (Or.inr hi))⟩

/-- `closedCompactify` commutes with binary intersection. -/
lemma closedCompactify_inter {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S₁ S₂ : Set F) :
    closedCompactify F S₁ ∩ closedCompactify F S₂ = closedCompactify F (S₁ ∩ S₂) := by
  ext p; simp only [Set.mem_inter_iff, mem_closedCompactify]
  refine ⟨?_, fun h ↦ h.elim (fun ⟨x, hx, he⟩ ↦ ⟨Or.inl ⟨x, hx.1, he⟩, Or.inl ⟨x, hx.2, he⟩⟩)
    (fun hi ↦ ⟨Or.inr hi, Or.inr hi⟩)⟩
  rintro ⟨⟨x₁, hx₁, rfl⟩ | hinf, ⟨x₂, hx₂, heq⟩ | hinf₂⟩
  · exact Or.inl ⟨x₁, ⟨hx₁, (isOpenEmbedding_stereoIncl F).injective heq ▸ hx₂⟩, rfl⟩
  · exact absurd hinf₂ (stereoIncl_ne_infty F x₁)
  · exact absurd (heq.trans hinf) (stereoIncl_ne_infty F x₂)
  · exact Or.inr hinf

/-- **Step 2 (Mayer–Vietoris Five Lemma)**: `nbhdToCompactSupportMap` is closed under binary
open unions. -/
private theorem isIso_nbhdToCompactSupportMap_union {k : ℕ} {F : Set E}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    {W₁ W₂ : Set (EuclideanSpace ℝ (Fin k))} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (h1 : ∀ q, IsIso (nbhdToCompactSupportMap hF hΩ e hW₁ q))
    (h2 : ∀ q, IsIso (nbhdToCompactSupportMap hF hΩ e hW₂ q))
    (h12 : ∀ q, IsIso (nbhdToCompactSupportMap hF hΩ e (hW₁.inter hW₂) q)) (q : ℕ) :
    IsIso (nbhdToCompactSupportMap hF hΩ e (hW₁.union hW₂) q) := by
  rw [isIso_nbhdToCompactSupportMap_iff]
  let Y := TopCat.of (SphereComp E); let X := TopCat.of (SphereComp (EuclideanSpace ℝ (Fin k)))
  let f : X ⟶ Y := compactifySubmanifoldMap hF hΩ e
  let A' : Set Y := closedCompactify E F; let A : Set X := Set.univ
  let B₁' : Set Y := closedCompactify E (F \ submanifoldImage e W₁)
  let B₂' : Set Y := closedCompactify E (F \ submanifoldImage e W₂)
  let B₁ : Set X := closedCompactify _ W₁ᶜ; let B₂ : Set X := closedCompactify _ W₂ᶜ
  have hB'u : B₁' ∪ B₂' = closedCompactify E (F \ submanifoldImage e (W₁ ∩ W₂)) := by
    rw [closedCompactify_union, submanifoldImage_inter, ← Set.sdiff_inter]
  have hB'i : B₁' ∩ B₂' = closedCompactify E (F \ submanifoldImage e (W₁ ∪ W₂)) := by
    rw [closedCompactify_inter, submanifoldImage_union]; congr 1
    ext y; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union, not_or]; tauto
  have hBu : B₁ ∪ B₂ = closedCompactify _ (W₁ ∩ W₂)ᶜ :=
    (closedCompactify_union _ _).trans (by rw [← Set.compl_inter])
  have hBi : B₁ ∩ B₂ = closedCompactify _ (W₁ ∪ W₂)ᶜ :=
    (closedCompactify_inter _ _).trans (by rw [← Set.compl_union])
  have hA'_cl := isClosed_closedCompactify E hF
  have hB₁'_cl := isClosed_closedCompactify E (isClosed_sdiff_submanifoldImage hF e hW₁)
  have hB₂'_cl := isClosed_closedCompactify E (isClosed_sdiff_submanifoldImage hF e hW₂)
  have hB₁_cl := isClosed_closedCompactify _ hW₁.isClosed_compl
  have hB₂_cl := isClosed_closedCompactify _ hW₂.isClosed_compl
  have hB₁'A' : B₁' ⊆ A' := closedCompactify_mono E Set.sdiff_subset
  have hB₂'A' : B₂' ⊆ A' := closedCompactify_mono E Set.sdiff_subset
  have hmfA : Set.MapsTo f A A' := mapsTo_univ_compactifySubmanifoldMap hF hΩ e
  have hmfB₁ : Set.MapsTo f B₁ B₁' := mapsTo_compl_compactifySubmanifoldMap hF hΩ e
  have hmfB₂ : Set.MapsTo f B₂ B₂' := mapsTo_compl_compactifySubmanifoldMap hF hΩ e
  have hIsoU : ∀ m, IsIso (nbhdCohomologyMap f (hmfA.union_union hmfA)
      (hmfB₁.union_union hmfB₂) m) := fun m ↦
    isIso_nbhdCohomologyMap_of_eq f (Set.union_self A).symm hBu.symm (Set.union_self A').symm
      hB'u.symm _ _ _ _ m ((isIso_nbhdToCompactSupportMap_iff hF hΩ e (hW₁.inter hW₂) m).1 (h12 m))
  have hIsoBip : ∀ m, IsIso (biprod.map (nbhdCohomologyMap f hmfA hmfB₁ m)
      (nbhdCohomologyMap f hmfA hmfB₂ m)) := fun m ↦ by
    have := (isIso_nbhdToCompactSupportMap_iff hF hΩ e hW₁ m).1 (h1 m)
    have := (isIso_nbhdToCompactSupportMap_iff hF hΩ e hW₂ m).1 (h2 m)
    exact (biprod.mapIso (asIso _) (asIso _)).isIso_hom
  let i₁ := nbhdCohomologyMap f (hmfA.union_union hmfA) (hmfB₁.union_union hmfB₂) q
  let i₂ := biprod.map (nbhdCohomologyMap f hmfA hmfB₁ q) (nbhdCohomologyMap f hmfA hmfB₂ q)
  let i₃ := nbhdCohomologyMap f (hmfA.inter_inter hmfA) (hmfB₁.inter_inter hmfB₂) q
  let i₄ := nbhdCohomologyMap f (hmfA.union_union hmfA) (hmfB₁.union_union hmfB₂) (q + 1)
  let i₅ := biprod.map (nbhdCohomologyMap f hmfA hmfB₁ (q + 1))
    (nbhdCohomologyMap f hmfA hmfB₂ (q + 1))
  have ex := fun {S : ShortComplex (ModuleCat.{0} ℚ)} (h : S.Exact) ↦
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 h
  have hcu : IsClosed A := isClosed_univ; have hB₁u : B₁ ⊆ A := Set.subset_univ _
  have hB₂u : B₂ ⊆ A := Set.subset_univ _
  have hBij : Function.Bijective i₃.hom :=
    LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (nbhdMVToBiprod (X := Y) (A₁ := A') (A₂ := A') (B₁ := B₁') (B₂ := B₂') q).hom
      (nbhdMVFromBiprod (X := Y) (A₁ := A') (A₂ := A') (B₁ := B₁') (B₂ := B₂') q).hom
      (nbhdMVδ (X := Y) hA'_cl hA'_cl hB₁'_cl hB₂'_cl hB₁'A' hB₂'A' q (q + 1) rfl).hom
      (nbhdMVToBiprod (X := Y) (A₁ := A') (A₂ := A') (B₁ := B₁') (B₂ := B₂') (q + 1)).hom
      (nbhdMVToBiprod (X := X) (A₁ := A) (A₂ := A) (B₁ := B₁) (B₂ := B₂) q).hom
      (nbhdMVFromBiprod (X := X) (A₁ := A) (A₂ := A) (B₁ := B₁) (B₂ := B₂) q).hom
      (nbhdMVδ (X := X) hcu hcu hB₁_cl hB₂_cl hB₁u hB₂u q (q + 1) rfl).hom
      (nbhdMVToBiprod (X := X) (A₁ := A) (A₂ := A) (B₁ := B₁) (B₂ := B₂) (q + 1)).hom
      i₁.hom i₂.hom i₃.hom i₄.hom i₅.hom
      (congrArg ModuleCat.Hom.hom (nbhdMVToBiprod_naturality f hmfA hmfA hmfB₁ hmfB₂ q).symm)
      (congrArg ModuleCat.Hom.hom (nbhdMVFromBiprod_naturality f hmfA hmfA hmfB₁ hmfB₂ q).symm)
      (congrArg ModuleCat.Hom.hom (nbhdMVδ_naturality hcu hcu hB₁_cl hB₂_cl hB₁u hB₂u
        hA'_cl hA'_cl hB₁'_cl hB₂'_cl hB₁'A' hB₂'A' f hmfA hmfA hmfB₁ hmfB₂ q (q + 1) rfl).symm)
      (congrArg ModuleCat.Hom.hom (nbhdMVToBiprod_naturality f hmfA hmfA hmfB₁ hmfB₂ (q + 1)).symm)
      (ex (nbhdMV_exact₂ hA'_cl hA'_cl hB₁'_cl hB₂'_cl hB₁'A' hB₂'A' q))
      (ex (nbhdMV_exact₃ hA'_cl hA'_cl hB₁'_cl hB₂'_cl hB₁'A' hB₂'A' q (q + 1) rfl))
      (ex (nbhdMV_exact₁ hA'_cl hA'_cl hB₁'_cl hB₂'_cl hB₁'A' hB₂'A' q (q + 1) rfl))
      (ex (nbhdMV_exact₂ hcu hcu hB₁_cl hB₂_cl hB₁u hB₂u q))
      (ex (nbhdMV_exact₃ hcu hcu hB₁_cl hB₂_cl hB₁u hB₂u q (q + 1) rfl))
      (ex (nbhdMV_exact₁ hcu hcu hB₁_cl hB₂_cl hB₁u hB₂u q (q + 1) rfl))
      ((ConcreteCategory.isIso_iff_bijective i₁).1 (hIsoU q)).2
      ((ConcreteCategory.isIso_iff_bijective i₂).1 (hIsoBip q))
      ((ConcreteCategory.isIso_iff_bijective i₄).1 (hIsoU (q + 1)))
      ((ConcreteCategory.isIso_iff_bijective i₅).1 (hIsoBip (q + 1))).1
  exact isIso_nbhdCohomologyMap_of_eq f (Set.inter_self A) hBi (Set.inter_self A') hB'i
    _ _ _ _ q ((ConcreteCategory.isIso_iff_bijective i₃).2 hBij)

/-- **Step 3 (Finite Unions of Boxes)**: `nbhdToCompactSupportMap` is an isomorphism in all degrees
for any finite union of open boxes whose closures lie in `Ω`. -/
private theorem isIso_nbhdToCompactSupportMap_biUnion_finset {k : ℕ} {F : Set E}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    (hkn : k < Module.finrank ℝ E) {ι : Type*} (s : Finset ι)
    (a b : ι → Fin k → ℝ) (hcl : ∀ i ∈ s, closedBox (a i) (b i) ⊆ Ω) (q : ℕ) :
    IsIso (nbhdToCompactSupportMap hF hΩ e
      (isOpen_biUnion fun i _ ↦ isOpen_openBox (a i) (b i)) (W := ⋃ i ∈ s, openBox (a i) (b i))
      q) := by
  classical
  induction s using Finset.induction_on generalizing a b q with
  | empty =>
    exact isIso_nbhdToCompactSupportMap_congr hF hΩ e (by simp) isOpen_empty _ q
      (isIso_nbhdToCompactSupportMap_empty hF hΩ e q)
  | @insert j s hj ih =>
    have hcl_s : ∀ i ∈ s, closedBox (a i) (b i) ⊆ Ω := fun i hi ↦
      hcl i (Finset.mem_insert_of_mem hi)
    have hW₁_iso : ∀ m, IsIso (nbhdToCompactSupportMap hF hΩ e (isOpen_openBox (a j) (b j)) m) :=
      fun m ↦ by
        by_cases hab : ∀ l, a j l < b j l
        · exact isIso_nbhdToCompactSupportMap_of_box hF hΩ e hkn hab
            (hcl j (Finset.mem_insert_self j s)) m
        · push Not at hab; obtain ⟨l, hl⟩ := hab
          exact isIso_nbhdToCompactSupportMap_congr hF hΩ e
            (Set.eq_empty_of_forall_notMem fun _ hx ↦ not_lt.2 hl ((hx l).1.trans (hx l).2)).symm
            isOpen_empty _ m (isIso_nbhdToCompactSupportMap_empty hF hΩ e m)
    have hW₁₂_eq : (⋃ i ∈ s, openBox (fun l ↦ max (a j l) (a i l))
        (fun l ↦ min (b j l) (b i l))) = openBox (a j) (b j) ∩ (⋃ i ∈ s, openBox (a i) (b i)) := by
      rw [Set.inter_iUnion₂]
      exact (Set.iUnion₂_congr fun i _ ↦ openBox_inter (a j) (b j) (a i) (b i)).symm
    exact isIso_nbhdToCompactSupportMap_congr hF hΩ e (by ext x; simp) _ _ q
      (isIso_nbhdToCompactSupportMap_union hF hΩ e (isOpen_openBox (a j) (b j))
        (isOpen_biUnion fun i _ ↦ isOpen_openBox (a i) (b i)) hW₁_iso (fun m ↦ ih a b hcl_s m)
        (fun m ↦ isIso_nbhdToCompactSupportMap_congr hF hΩ e hW₁₂_eq _ _ m
          (ih _ _ (fun i hi ↦ (closedBox_inter_subset_right _ _ _ _).trans (hcl_s i hi)) m)) q)

private lemma exists_subset_of_iInter_antitone {X : Type 0} [TopologicalSpace X] [CompactSpace X]
    {B : ℕ → Set X} (hB_cl : ∀ n, IsClosed (B n)) (hB_anti : Antitone B)
    {V : Set X} (hV_open : IsOpen V) (hsub : (⋂ n, B n) ⊆ V) : ∃ n : ℕ, B n ⊆ V := by
  obtain ⟨s, hs⟩ := hV_open.isClosed_compl.isCompact.elim_finite_subcover (fun n ↦ (B n)ᶜ)
    (fun n ↦ (hB_cl n).isOpen_compl)
    (by rw [← Set.compl_iInter]; exact Set.compl_subset_compl.2 hsub)
  exact ⟨s.sup id, Set.compl_subset_compl.1 (hs.trans (Set.iUnion₂_subset fun n hn ↦
    Set.compl_subset_compl.2 (hB_anti (Finset.le_sup (f := id) hn))))⟩

private theorem isIso_nbhdCohomologyMap_of_iInter_antitone {X Y : TopCat.{0}}
    [CompactSpace X] [CompactSpace Y] (f : X ⟶ Y)
    {A : Set X} {A' : Set Y} (hfA : Set.MapsTo f A A')
    {B : ℕ → Set X} (hB_cl : ∀ n, IsClosed (B n)) (hB_anti : Antitone B)
    {B' : ℕ → Set Y} (hB'_cl : ∀ n, IsClosed (B' n)) (hB'_anti : Antitone B')
    (hfB : ∀ n, Set.MapsTo f (B n) (B' n))
    {B_lim : Set X} (hBlim : (⋂ n, B n) = B_lim) {B'_lim : Set Y} (hB'lim : (⋂ n, B' n) = B'_lim)
    (hfBlim : Set.MapsTo f B_lim B'_lim) (q : ℕ)
    (hiso : ∀ n, IsIso (nbhdCohomologyMap f hfA (hfB n) q)) :
    IsIso (nbhdCohomologyMap f hfA hfBlim q) := by
  have hB_sub : ∀ n, B_lim ⊆ B n := fun n ↦ hBlim ▸ Set.iInter_subset B n
  have hB'_sub : ∀ n, B'_lim ⊆ B' n := fun n ↦ hB'lim ▸ Set.iInter_subset B' n
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨Q, -, β, rfl⟩ := exists_nbhdCohomologyι_eq y (⊥ : OpenNhdPair Y A' B'_lim)
    obtain ⟨n₁, hn₁⟩ := exists_subset_of_iInter_antitone hB'_cl hB'_anti Q.isOpen_V
      (hB'lim.symm ▸ Q.subset_V)
    rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_map, ConcreteCategory.comp_apply,
      nbhdCohomologyι_eq_zero_iff] at hy
    obtain ⟨P, hPle, hP0⟩ := hy
    obtain ⟨n₂, hn₂⟩ := exists_subset_of_iInter_antitone hB_cl hB_anti P.isOpen_V
      (hBlim.symm ▸ P.subset_V)
    let N := max n₁ n₂
    let QN : OpenNhdPair Y A' (B' N) := ⟨Q.U, Q.V, Q.isOpen_U, Q.isOpen_V, Q.subset_U,
      (hB'_anti (le_max_left n₁ n₂)).trans hn₁, Q.V_subset_U⟩
    let PN : OpenNhdPair X A (B N) := ⟨P.U, P.V, P.isOpen_U, P.isOpen_V, P.subset_U,
      (hB_anti (le_max_right n₁ n₂)).trans hn₂, P.V_subset_U⟩
    have hPleN : QN.comap f hfA (hfB N) ≤ PN := hPle
    have hQN_map0 : nbhdCohomologyMap f hfA (hfB N) q (nbhdCohomologyι q QN β) = 0 := by
      rw [← ConcreteCategory.comp_apply, nbhdCohomologyι_map, ConcreteCategory.comp_apply,
        nbhdCohomologyι_eq_zero_iff]
      have hincl : OpenNhdPair.inclMap hPleN = OpenNhdPair.inclMap hPle :=
        topPair_ofInclusion_hom_ext fun x ↦
          (OpenNhdPair.inclMap_fst_apply hPleN x).trans (OpenNhdPair.inclMap_fst_apply hPle x).symm
      have hcomap : QN.comapPair f hfA (hfB N) = Q.comapPair f hfA hfBlim :=
        topPair_ofInclusion_hom_ext fun x ↦ (OpenNhdPair.comapPair_fst_apply f hfA (hfB N) QN
          x).trans (OpenNhdPair.comapPair_fst_apply f hfA hfBlim Q x).symm
      exact ⟨PN, hPleN, by rw [hincl, hcomap]; exact hP0⟩
    have hQN0 : nbhdCohomologyι q QN β = 0 :=
      ((ConcreteCategory.isIso_iff_bijective _).1 (hiso N)).1 (hQN_map0.trans (map_zero _).symm)
    rw [← ConcreteCategory.congr_hom (nbhdCohomologyι_res Set.Subset.rfl (hB'_sub N) q QN) β,
      ConcreteCategory.comp_apply, hQN0, map_zero]
  · obtain ⟨P, -, α, rfl⟩ := exists_nbhdCohomologyι_eq x (⊥ : OpenNhdPair X A B_lim)
    obtain ⟨n, hn⟩ := exists_subset_of_iInter_antitone hB_cl hB_anti P.isOpen_V
      (hBlim.symm ▸ P.subset_V)
    let Pn : OpenNhdPair X A (B n) :=
      ⟨P.U, P.V, P.isOpen_U, P.isOpen_V, P.subset_U, hn, P.V_subset_U⟩
    obtain ⟨y, hy⟩ :=
      ((ConcreteCategory.isIso_iff_bijective _).1 (hiso n)).2 (nbhdCohomologyι q Pn α)
    refine ⟨nbhdCohomologyRes (X := Y) Set.Subset.rfl (hB'_sub n) q y, ?_⟩
    rw [← ConcreteCategory.comp_apply, nbhdCohomologyRes_comp_map,
      ← nbhdCohomologyMap_comp_res f hfA (hfB n) Set.Subset.rfl (hB_sub n) q,
      ConcreteCategory.comp_apply, hy]
    exact ConcreteCategory.congr_hom (nbhdCohomologyι_res Set.Subset.rfl (hB_sub n) q Pn) α

private lemma closedCompactify_iInter {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (S : ι → Set F) :
    (⋂ i, closedCompactify F (S i)) = closedCompactify F (⋂ i, S i) := by
  ext p; simp only [Set.mem_iInter, mem_closedCompactify]
  refine ⟨fun hp ↦ ?_, fun hp i ↦ hp.imp (fun ⟨x, hx, h⟩ ↦ ⟨x, Set.mem_iInter.1 hx i, h⟩) id⟩
  by_cases hinf : p = sphereInfty F
  · exact Or.inr hinf
  · obtain ⟨x, rfl⟩ : p ∈ Set.range (stereoIncl F) := by rw [range_stereoIncl]; exact hinf
    exact Or.inl ⟨x, Set.mem_iInter.2 fun i ↦ (hp i).elim
      (fun ⟨_, hy, hyx⟩ ↦ (isOpenEmbedding_stereoIncl F).injective hyx ▸ hy)
      (fun hinf' ↦ absurd hinf' hinf), rfl⟩

/-- **Step 4 (Full Neighborhood-to-Compact-Support Isomorphism)**: for any closed `F ⊆ E`
homeomorphic to an open `Ω ⊆ ℝᵏ` (`k < dim_ℝ E`), any open `W ⊆ Ω`, and any degree `q : ℕ`,
`nbhdToCompactSupportMap` is an isomorphism. -/
theorem isIso_nbhdToCompactSupportMap {k : ℕ} {F : Set E}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    (hkn : k < Module.finrank ℝ E) {W : Set (EuclideanSpace ℝ (Fin k))} (hW : IsOpen W)
    (hWΩ : W ⊆ Ω) (q : ℕ) : IsIso (nbhdToCompactSupportMap hF hΩ e hW q) := by
  let R : Set ((Fin k → ℚ) × (Fin k → ℚ)) :=
    {p | closedBox (fun i ↦ (p.1 i : ℝ)) (fun i ↦ (p.2 i : ℝ)) ⊆ W}
  have hcov : ∀ x ∈ W, ∃ p ∈ R, x ∈ openBox (fun i ↦ (p.1 i : ℝ)) (fun i ↦ (p.2 i : ℝ)) := by
    intro x hx; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW x hx
    let δ : ℝ := ε / (k + 1 : ℝ); have hδ : 0 < δ := div_pos hε (by positivity)
    choose a b hab using (show ∀ i : Fin k, ∃ a b : ℚ,
        x i - δ < a ∧ (a : ℝ) < x i ∧ x i < b ∧ (b : ℝ) < x i + δ from fun i ↦ by
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self (x i) hδ)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right (x i) hδ)
      exact ⟨a, b, ha1, ha2, hb1, hb2⟩)
    refine ⟨(a, b), fun y hy ↦ hball ?_, fun i ↦ ⟨(hab i).2.1, (hab i).2.2.1⟩⟩
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hε]
    have hsum : ∑ i : Fin k, dist (y i) (x i) ^ 2 ≤ (k : ℝ) * δ ^ 2 :=
      (Finset.sum_le_sum (g := fun _ ↦ δ ^ 2) fun i _ ↦ by
        rw [Real.dist_eq, sq_abs]; exact sq_le_sq.2 (by
          rw [abs_of_nonneg hδ.le]
          exact abs_le.2 ⟨by linarith [(hy i).1, (hab i).1],
            by linarith [(hy i).2, (hab i).2.2.2]⟩)).trans (by simp)
    refine hsum.trans_lt ?_
    have hk1 : (k : ℝ) < ((k : ℝ) + 1) ^ 2 := by nlinarith
    calc (k : ℝ) * (ε / ((k : ℝ) + 1)) ^ 2 = ((k : ℝ) / ((k : ℝ) + 1) ^ 2) * ε ^ 2 := by
          rw [div_pow]; ring
      _ < 1 * ε ^ 2 := by gcongr; rwa [div_lt_one (by positivity)]
      _ = ε ^ 2 := one_mul _
  by_cases hRne : R.Nonempty
  · obtain ⟨g, hg⟩ := (Set.to_countable R).exists_eq_range hRne
    let U : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun n ↦
      ⋃ m ∈ Finset.range (n + 1), openBox (fun i ↦ ((g m).1 i : ℝ)) (fun i ↦ ((g m).2 i : ℝ))
    have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_biUnion fun _ _ ↦ isOpen_openBox _ _
    have hU_mono : Monotone U := fun _ _ hle x hx ↦ by
      simp only [U, Set.mem_iUnion, Finset.mem_range] at hx ⊢
      rcases hx with ⟨m, hm, hxm⟩; exact ⟨m, by omega, hxm⟩
    have hU_union : (⋃ n, U n) = W := Set.ext fun x ↦
      ⟨fun hx ↦ by
          rcases Set.mem_iUnion.1 hx with ⟨n, hxn⟩
          simp only [U, Set.mem_iUnion, Finset.mem_range] at hxn
          rcases hxn with ⟨m, -, hxm⟩
          exact (hg ▸ Set.mem_range_self m : g m ∈ R) (openBox_subset_closedBox _ _ hxm),
       fun hx ↦ by
          obtain ⟨p, hpR, hxp⟩ := hcov x hx; obtain ⟨m, rfl⟩ : p ∈ Set.range g := hg.symm ▸ hpR
          exact Set.mem_iUnion.2 ⟨m, Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 (by omega), hxp⟩⟩⟩
    rw [isIso_nbhdToCompactSupportMap_iff]
    refine isIso_nbhdCohomologyMap_of_iInter_antitone (compactifySubmanifoldMap hF hΩ e)
      (mapsTo_univ_compactifySubmanifoldMap hF hΩ e)
      (B := fun n ↦ closedCompactify _ (U n)ᶜ)
      (fun n ↦ isClosed_closedCompactify _ (hU_open n).isClosed_compl)
      (fun _ _ h ↦ closedCompactify_mono _ (Set.compl_subset_compl.2 (hU_mono h)))
      (B' := fun n ↦ closedCompactify E (F \ submanifoldImage e (U n)))
      (fun n ↦ isClosed_closedCompactify E (isClosed_sdiff_submanifoldImage hF e (hU_open n)))
      (fun _ _ h ↦ closedCompactify_mono E (Set.sdiff_subset_sdiff_right
        (submanifoldImage_mono e (hU_mono h))))
      (fun n ↦ mapsTo_compl_compactifySubmanifoldMap hF hΩ e) (B_lim := closedCompactify _ Wᶜ)
      (by rw [closedCompactify_iInter, ← Set.compl_iUnion, hU_union])
      (B'_lim := closedCompactify E (F \ submanifoldImage e W))
      (by
        rw [closedCompactify_iInter]; congr 1; ext y
        simp only [Set.mem_iInter, Set.mem_sdiff, mem_submanifoldImage, ← hU_union, Set.mem_iUnion]
        exact ⟨fun h ↦ ⟨(h 0).1, fun ⟨hyF, n, hyn⟩ ↦ (h n).2 ⟨hyF, hyn⟩⟩,
          fun ⟨hyF, hno⟩ n ↦ ⟨hyF, fun ⟨_, hyn⟩ ↦ hno ⟨hyF, n, hyn⟩⟩⟩)
      (mapsTo_compl_compactifySubmanifoldMap hF hΩ e) q fun n ↦
        (isIso_nbhdToCompactSupportMap_iff hF hΩ e (hU_open n) q).1
          (isIso_nbhdToCompactSupportMap_biUnion_finset hF hΩ e hkn (Finset.range (n + 1))
            (fun m i ↦ ((g m).1 i : ℝ)) (fun m i ↦ ((g m).2 i : ℝ))
            (fun m _ ↦ (hg ▸ Set.mem_range_self m : g m ∈ R).trans hWΩ) q)
  · have hW_empty : W = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
      let ⟨p, hpR, _⟩ := hcov x hx; hRne ⟨p, hpR⟩
    subst hW_empty; exact isIso_nbhdToCompactSupportMap_empty hF hΩ e q

end Bootstrap

end AlgebraicTopology
