/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ProperModel
public import TauCeti.AlgebraicGeometry.Compactification.Basic

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.NagataPatching.BlowupGluing
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.NagataPatching.Patching
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.SpreadOut.BaseChange
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.SpreadOut.Existence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.SpreadOut.Tensor
import TauCeti.AlgebraicGeometry.Compactification.Immersion
import TauCeti.AlgebraicGeometry.Compactification.Refinement
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity

/-!
# Existence and Common Refinements of Proper Flat Models over `Spec K°`

Combines Noetherian Nagata compactification (`NagataPatching`), spreading out (`SpreadOut`),
TauCeti's compactification closure/refinement machinery, and Bezout flatness (`SchematicDensity`)
to establish existence and common refinements of proper flat models of proper `K`-varieties over
`Spec K°`.

## Main declarations

- `AlgebraicGeometry.isProperFlatModelOver_of_denseCompactification`: any dense compactification of
  `X ↘ Spec K ≫ specValuationSubringMap K` for a proper `K`-scheme `X` is a proper flat model of
  `X` over `Spec K°`.
- `AlgebraicGeometry.exists_isProperFlatModelOver`: every proper variety `X` over a nontrivially
  valued ultrametric field `K` admits a proper flat model `(𝒳, j)` over `Spec K°`.
- `AlgebraicGeometry.exists_commonRefinement_model`: any two proper flat models of `X` over
  `Spec K°` are dominated by a third proper flat model.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace
open TauCeti

namespace AlgebraicGeometry

section NagataModel

/-- Any dense compactification of `(X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K`
for a proper `K`-scheme `X` over a nontrivially valued ultrametric field `K` yields a proper flat
model of `X` over `Spec K°`. -/
theorem isProperFlatModelOver_of_denseCompactification (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))]
    (C : DenseCompactification
      ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)) :
    @IsProperFlatModelOver K _ _ X _ C.obj.Xbar ⟨C.obj.p⟩ C.obj.j := by
  let _ : C.obj.Xbar.Over (Spec (.of (NormedField.valuationSubring K))) := ⟨C.obj.p⟩
  have hprop : IsProper (C.obj.Xbar ↘ Spec (.of (NormedField.valuationSubring K))) :=
    inferInstanceAs (IsProper C.obj.p)
  have hopen_val : IsOpenImmersion (NormedField.specValuationSubringMap K) :=
    isOpenImmersion_specValuationSubringMap K
  have hflat_comp : Flat (C.obj.j ≫ C.obj.p) := by
    rw [C.obj.obj.ι_π]
    infer_instance
  have hdom : IsSchemeTheoreticallyDominant C.obj.j :=
    (denseCompactificationProperty_iff _ _).mp C.property
  have hflat : Flat (C.obj.Xbar ↘ Spec (.of (NormedField.valuationSubring K))) :=
    Scheme.Hom.flat_of_isSchemeTheoreticallyDominant_of_flat_comp C.obj.j C.obj.p
  have hpb : IsPullback C.obj.j (X ↘ Spec (.of K))
      C.obj.p (NormedField.specValuationSubringMap K) := by
    let α : X ⟶ pullback C.obj.p (NormedField.specValuationSubringMap K) :=
      pullback.lift C.obj.j (X ↘ Spec (.of K)) C.obj.obj.ι_π
    have hα_fst : α ≫ pullback.fst C.obj.p (NormedField.specValuationSubringMap K) = C.obj.j :=
      pullback.lift_fst _ _ _
    have hα_snd : α ≫ pullback.snd C.obj.p (NormedField.specValuationSubringMap K) =
        (X ↘ Spec (.of K)) :=
      pullback.lift_snd _ _ _
    have hα_open : IsOpenImmersion α := by
      have : IsOpenImmersion (α ≫ pullback.fst C.obj.p (NormedField.specValuationSubringMap K)) :=
        by rw [hα_fst]; infer_instance
      exact IsOpenImmersion.of_comp α (pullback.fst C.obj.p (NormedField.specValuationSubringMap K))
    have hα_prop : IsProper α := by
      have : IsProper (α ≫ pullback.snd C.obj.p (NormedField.specValuationSubringMap K)) := by
        rw [hα_snd]; infer_instance
      exact IsProper.of_comp α (pullback.snd C.obj.p (NormedField.specValuationSubringMap K))
    have hα_closed : IsClosed (Set.range α.base) := by
      simpa only [Set.image_univ] using α.isClosedMap Set.univ isClosed_univ
    have hα_dense : DenseRange α.base := by
      rw [DenseRange, dense_iff_inter_open]
      intro U hU hUne
      have hfst_open : IsOpenImmersion (pullback.fst C.obj.p
          (NormedField.specValuationSubringMap K)) := inferInstance
      have hV_open : IsOpen ((pullback.fst C.obj.p
          (NormedField.specValuationSubringMap K)).base '' U) :=
        hfst_open.base_open.isOpenMap U hU
      have hV_ne : ((pullback.fst C.obj.p
          (NormedField.specValuationSubringMap K)).base '' U).Nonempty := hUne.image _
      have hj_dense : DenseRange C.obj.j.base :=
        (inferInstance : IsDominant C.obj.j).denseRange
      obtain ⟨y, ⟨u, huU, hfu⟩, ⟨x, hxj⟩⟩ :=
        dense_iff_inter_open.mp hj_dense _ hV_open hV_ne
      refine ⟨u, huU, x, ?_⟩
      apply hfst_open.base_open.injective
      change (pullback.fst C.obj.p (NormedField.specValuationSubringMap K)) (α x) =
        (pullback.fst C.obj.p (NormedField.specValuationSubringMap K)) u
      rw [← Scheme.Hom.comp_apply, hα_fst]
      exact hxj.trans hfu.symm
    have hα_surj : Function.Surjective α.base := by
      have hrange : Set.range α.base = Set.univ := by
        rw [← hα_closed.closure_eq, hα_dense.closure_eq]
      intro y
      have hy : y ∈ Set.range α.base := hrange.symm ▸ Set.mem_univ y
      exact hy
    have hα_epi : Epi α.base := (TopCat.epi_iff_surjective α.base).mpr hα_surj
    have _ : IsIso α := IsOpenImmersion.isIso α
    exact (IsPullback.of_hasPullback C.obj.p (NormedField.specValuationSubringMap K)).of_iso
      (asIso α).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [α]) (by simp [α]) (by simp) (by simp)
  exact (isProperFlatModelOver_iff K X C.obj.Xbar C.obj.j).mpr ⟨hprop, hflat, hpb⟩

/-- **Existence of proper flat models**: every proper variety `X` over a nontrivially valued
ultrametric field `K` admits a proper flat model `(𝒳, j)` over `Spec K°`. -/
theorem exists_isProperFlatModelOver (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [hX : X.IsProperVarietyOver K] :
    ∃ (𝒳 : Scheme.{u}) (_ : 𝒳.Over (Spec (.of (NormedField.valuationSubring K))))
      (j : X ⟶ 𝒳), IsProperFlatModelOver K X 𝒳 j := by
  have _ : IsIntegral X := hX.toIsVarietyOver.toIsIntegral
  have _ : IsProper (X ↘ Spec (.of K)) := hX.toIsProper
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  obtain ⟨R₀, hR₀_noeth, X₀, hX₀_int, hX₀_comp, f₀, hf₀_sep, hf₀_lft, g, hpb⟩ :=
    exists_noetherian_spreadOut K X
  have _ : IsLocallyNoetherian (Spec (.of R₀)) := isLocallyNoetherian_Spec.mpr hR₀_noeth
  obtain ⟨C₀⟩ :=
    NonarchimedeanMongeAmpere.exists_denseCompactification_of_isIntegral_of_isNoetherian f₀
  let eX : X ≅ pullback f₀ (Spec.map (CommRingCat.ofHom R₀.subtype)) :=
    hpb.isoPullback
  have heX_snd : eX.hom ≫ pullback.snd f₀ (Spec.map (CommRingCat.ofHom R₀.subtype)) =
      (X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K :=
    hpb.isoPullback_hom_snd
  obtain ⟨C⟩ := nonempty_denseCompactification_of_isImmersion_pullback
    (Spec.map (CommRingCat.ofHom R₀.subtype)) ⟨C₀.obj⟩ eX.hom heX_snd
  let _ : C.obj.Xbar.Over (Spec (.of (NormedField.valuationSubring K))) := ⟨C.obj.p⟩
  exact ⟨C.obj.Xbar, inferInstance, C.obj.j,
    isProperFlatModelOver_of_denseCompactification K X C⟩

/-- Any two proper flat models `(𝒳₁, j₁)` and `(𝒳₂, j₂)` of a `K`-scheme `X` over a nontrivially
valued ultrametric field `K` are dominated by a common proper flat model `(𝒳₃, j₃)` over
`Spec K°`, with compatible `Spec K°`-morphisms `π₁ : 𝒳₃ ⟶ 𝒳₁` and `π₂ : 𝒳₃ ⟶ 𝒳₂`. -/
theorem exists_commonRefinement_model (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {𝒳₁ 𝒳₂ : Scheme.{u}}
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₂ (Spec (.of (NormedField.valuationSubring K)))]
    {j₁ : X ⟶ 𝒳₁} {j₂ : X ⟶ 𝒳₂}
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒳₂ : IsProperFlatModelOver K X 𝒳₂ j₂) :
    ∃ (𝒳₃ : Scheme.{u}) (_ : 𝒳₃.Over (Spec (.of (NormedField.valuationSubring K))))
      (j₃ : X ⟶ 𝒳₃) (_ : IsProperFlatModelOver K X 𝒳₃ j₃)
      (π₁ : 𝒳₃ ⟶ 𝒳₁) (π₂ : 𝒳₃ ⟶ 𝒳₂),
      j₃ ≫ π₁ = j₁ ∧ j₃ ≫ π₂ = j₂ ∧
      π₁ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
        (𝒳₃ ↘ Spec (.of (NormedField.valuationSubring K))) ∧
      π₂ ≫ (𝒳₂ ↘ Spec (.of (NormedField.valuationSubring K))) =
        (𝒳₃ ↘ Spec (.of (NormedField.valuationSubring K))) := by
  have _ : IsProper (X ↘ Spec (.of K)) := h𝒳₁.isProper_over
  have _ : IsProper (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳₁.isProper_model
  have _ : IsProper (𝒳₂ ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳₂.isProper_model
  have _ : IsOpenImmersion (NormedField.specValuationSubringMap K) :=
    isOpenImmersion_specValuationSubringMap K
  have _ : QuasiCompact (NormedField.specValuationSubringMap K) := inferInstance
  have _ : IsOpenImmersion j₁ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback h𝒳₁.isPullback.flip inferInstance
  have _ : IsOpenImmersion j₂ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback h𝒳₂.isPullback.flip inferInstance
  have _ : QuasiCompact j₁ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback h𝒳₁.isPullback.flip inferInstance
  have _ : QuasiCompact j₂ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback h𝒳₂.isPullback.flip inferInstance
  let C₁ : Compactification ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K) :=
    Compactification.ofHom j₁ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))
      h𝒳₁.isPullback.w
  let C₂ : Compactification ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K) :=
    Compactification.ofHom j₂ (𝒳₂ ↘ Spec (.of (NormedField.valuationSubring K)))
      h𝒳₂.isPullback.w
  let E := Compactification.commonRefinement C₁ C₂
  let _ : E.obj.Xbar.Over (Spec (.of (NormedField.valuationSubring K))) := ⟨E.obj.p⟩
  have hE : IsProperFlatModelOver K X E.obj.Xbar E.obj.j :=
    isProperFlatModelOver_of_denseCompactification K X E
  let π₁ : E.obj.Xbar ⟶ 𝒳₁ := (Compactification.commonRefinementFst C₁ C₂).hom.h
  let π₂ : E.obj.Xbar ⟶ 𝒳₂ := (Compactification.commonRefinementSnd C₁ C₂).hom.h
  exact ⟨E.obj.Xbar, inferInstance, E.obj.j, hE, π₁, π₂,
    (Compactification.commonRefinementFst C₁ C₂).hom.ι_h,
    (Compactification.commonRefinementSnd C₁ C₂).hom.ι_h,
    (Compactification.commonRefinementFst C₁ C₂).hom.h_π,
    (Compactification.commonRefinementSnd C₁ C₂).hom.h_π⟩

end NagataModel

end AlgebraicGeometry
