module

public import PaperLib.AlgebraicGeometry.Blowup.StrictTransform.Basic
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MarkedIdeal

import PaperLib.AlgebraicGeometry.Blowup.StrictTransform.Separation
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Strict Transform Along Open-Restricted Morphisms and Blowups

This module introduces `AlgebraicGeometry.Scheme.IdealSheafData.strictTransformOfOpen π U I`, the
scheme-theoretic strict transform of a quasi-coherent ideal sheaf `I` along a morphism `π : Z' ⟶ Z`
relative to an open subscheme `U : Z.Opens`, defined as the schematic closure of the restriction of
`I` to `π ⁻¹ᵁ U`, and proves its single-blowup coincidence with `C.strictTransform I`, composition
laws, radical commutation, and commutation with open immersions.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.strictTransformOfOpen`: schematic closure of
  `I.comap ((π ⁻¹ᵁ U).ι ≫ π)` inside `Z'`.
* `AlgebraicGeometry.Scheme.IdealSheafData.strictTransformOfOpen_blowup`: for any blowup center
  `C`, `I.strictTransformOfOpen C.blowupToBase C.support.compl = C.strictTransform I`.
* `AlgebraicGeometry.Scheme.IdealSheafData.strictTransformOfOpen_comp`,
  `AlgebraicGeometry.Scheme.IdealSheafData.strictTransformOfOpen_comp_of_le_of_isIso`: composition
  laws for `strictTransformOfOpen`.
* `AlgebraicGeometry.Scheme.IdealSheafData.strictTransform_radical_eq`,
  `AlgebraicGeometry.Scheme.IdealSheafData.strictTransformOfOpen_radical_eq`: radical commutation
  for blowup strict transforms and open-restricted strict transforms.
* `AlgebraicGeometry.Scheme.IdealSheafData.comap_strictTransformOfOpen`,
  `AlgebraicGeometry.Scheme.IdealSheafData.comap_blowupMap_strictTransform`,
  `AlgebraicGeometry.Scheme.IdealSheafData.comap_strictTransform_preimage`: commutation of strict
  transforms with open immersions.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

section StrictTransformOfOpen

variable {Z Z' Z'' W : Scheme.{u}}

/-- The strict transform ideal sheaf of `I : Z.IdealSheafData` along a morphism `π : Z' ⟶ Z`
relative to an open subscheme `U : Z.Opens`, defined as the schematic closure of the restriction
of `I` to `π ⁻¹ᵁ U`. -/
noncomputable def strictTransformOfOpen (π : Z' ⟶ Z) (U : Z.Opens)
    (I : Z.IdealSheafData) : Z'.IdealSheafData :=
  ((I.comap ((π ⁻¹ᵁ U).ι ≫ π)).subschemeι ≫ (π ⁻¹ᵁ U).ι).ker

/-- Definitional unfolding of `strictTransformOfOpen`. -/
theorem strictTransformOfOpen_def (π : Z' ⟶ Z) (U : Z.Opens) (I : Z.IdealSheafData) :
    I.strictTransformOfOpen π U =
      ((I.comap ((π ⁻¹ᵁ U).ι ≫ π)).subschemeι ≫ (π ⁻¹ᵁ U).ι).ker :=
  rfl

/-- Characterization of `strictTransformOfOpen` via `IdealSheafData.map`. -/
theorem strictTransformOfOpen_eq_map (π : Z' ⟶ Z) (U : Z.Opens) (I : Z.IdealSheafData) :
    I.strictTransformOfOpen π U = (I.comap ((π ⁻¹ᵁ U).ι ≫ π)).map (π ⁻¹ᵁ U).ι :=
  rfl

/-- Characterization of `strictTransformOfOpen` as `((I.comap π).comap j).map j` where
`j = (π ⁻¹ᵁ U).ι`. -/
theorem strictTransformOfOpen_eq_map_comap (π : Z' ⟶ Z) (U : Z.Opens) (I : Z.IdealSheafData) :
    I.strictTransformOfOpen π U = ((I.comap π).comap (π ⁻¹ᵁ U).ι).map (π ⁻¹ᵁ U).ι := by
  rw [strictTransformOfOpen_eq_map, comap_comp]

/-- Monotonicity of `strictTransformOfOpen` in the ideal sheaf `I`. -/
theorem strictTransformOfOpen_mono (π : Z' ⟶ Z) (U : Z.Opens) {I J : Z.IdealSheafData}
    (h : I ≤ J) : I.strictTransformOfOpen π U ≤ J.strictTransformOfOpen π U :=
  map_mono _ (comap_mono _ h)

/-- The strict transform of the unit ideal sheaf `⊤` is `⊤`. -/
@[simp, grind =]
theorem strictTransformOfOpen_top (π : Z' ⟶ Z) (U : Z.Opens) :
    (⊤ : Z.IdealSheafData).strictTransformOfOpen π U = ⊤ := by
  rw [strictTransformOfOpen_eq_map, comap_top, map_top]

/-- When `(π ⁻¹ᵁ U).ι` is scheme-theoretically dominant, the strict transform of `⊥` is `⊥`. -/
theorem strictTransformOfOpen_bot_of_isSchemeTheoreticallyDominant (π : Z' ⟶ Z) (U : Z.Opens)
    [IsSchemeTheoreticallyDominant (π ⁻¹ᵁ U).ι] :
    (⊥ : Z.IdealSheafData).strictTransformOfOpen π U = ⊥ := by
  rw [strictTransformOfOpen_eq_map, comap_bot, map_bot, Scheme.Hom.ker_eq_bot]

private lemma comap_iso_eq_map_inv {A B : Scheme.{u}} (K : B.IdealSheafData) (e : A ≅ B) :
    K.comap e.hom = K.map e.inv := by
  calc
    K.comap e.hom = ((K.map e.inv).comap e.inv).comap e.hom := by
      rw [comap_map_of_isClosedImmersion]
    _ = (K.map e.inv).comap (e.hom ≫ e.inv) := by rw [comap_comp]
    _ = K.map e.inv := by simp

private lemma map_comap_iso_hom {A A' B B' : Scheme.{u}} (L : A.IdealSheafData) (i₁ : A ⟶ B)
    (eA : A' ≅ A) (eB : B' ≅ B) (i₂ : A' ⟶ B') (hsq : i₂ ≫ eB.hom = eA.hom ≫ i₁) :
    (L.map i₁).comap eB.hom = (L.comap eA.hom).map i₂ := by
  rw [comap_iso_eq_map_inv, comap_iso_eq_map_inv, ← map_comp, ← map_comp]
  have heq : i₁ ≫ eB.inv = eA.inv ≫ i₂ := by
    rw [Iso.comp_inv_eq, Category.assoc, hsq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [heq]

/-- Along `𝟙 Z` over `⊤`, `strictTransformOfOpen` is the identity on ideal sheaves. -/
@[simp, grind =]
theorem strictTransformOfOpen_id_top (I : Z.IdealSheafData) :
    I.strictTransformOfOpen (𝟙 Z) ⊤ = I := by
  have htop : (𝟙 Z ⁻¹ᵁ (⊤ : Z.Opens)).ι.opensRange = ⊤ := Opens.ext (by simp)
  have : IsIso (𝟙 Z ⁻¹ᵁ (⊤ : Z.Opens)).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ htop
  rw [strictTransformOfOpen_eq_map, Category.comp_id]
  let j := (𝟙 Z ⁻¹ᵁ (⊤ : Z.Opens)).ι
  change (I.comap (asIso j).hom).map (asIso j).hom = I
  rw [comap_iso_eq_map_inv, ← map_comp]
  simp [j]

/-- Restricting `I.strictTransformOfOpen π U` back to `π ⁻¹ᵁ U` recovers
`I.comap ((π ⁻¹ᵁ U).ι ≫ π)` whenever `(π ⁻¹ᵁ U).ι` is quasi-compact. -/
@[simp, grind =]
theorem comap_strictTransformOfOpen_preimage (π : Z' ⟶ Z) (U : Z.Opens)
    [QuasiCompact (π ⁻¹ᵁ U).ι] (I : Z.IdealSheafData) :
    (I.strictTransformOfOpen π U).comap (π ⁻¹ᵁ U).ι = I.comap ((π ⁻¹ᵁ U).ι ≫ π) :=
  comap_map_of_isOpenImmersion _ _

/-- **Single blowup coincidence**: for any blowup center `C : Z.IdealSheafData`,
`I.strictTransformOfOpen C.blowupToBase C.support.compl = C.strictTransform I`. -/
@[simp, grind =]
theorem strictTransformOfOpen_blowup (C I : Z.IdealSheafData) :
    I.strictTransformOfOpen C.blowupToBase C.support.compl = C.strictTransform I := by
  have hU : C.blowupToBase ⁻¹ᵁ C.support.compl = C.exceptionalIdealSheaf.support.compl :=
    (C.compl_support_comap C.blowupToBase).symm
  rw [strictTransformOfOpen_eq_map_comap, hU, strictTransform_def,
    ← map_comap_compl_ι_eq_saturation]

/-- **Composition law for `strictTransformOfOpen`**: for any `π₂ : Z'' ⟶ Z'`, `π₁ : Z' ⟶ Z`, and
`U : Z.Opens` with `QuasiCompact (π₁ ⁻¹ᵁ U).ι`,
`(I.strictTransformOfOpen π₁ U).strictTransformOfOpen π₂ (π₁ ⁻¹ᵁ U)` equals
`I.strictTransformOfOpen (π₂ ≫ π₁) U`. -/
theorem strictTransformOfOpen_comp (π₂ : Z'' ⟶ Z') (π₁ : Z' ⟶ Z) (U : Z.Opens)
    [QuasiCompact (π₁ ⁻¹ᵁ U).ι] (I : Z.IdealSheafData) :
    (I.strictTransformOfOpen π₁ U).strictTransformOfOpen π₂ (π₁ ⁻¹ᵁ U) =
      I.strictTransformOfOpen (π₂ ≫ π₁) U := by
  let V₁ : Z'.Opens := π₁ ⁻¹ᵁ U
  let V₂ : Z''.Opens := π₂ ⁻¹ᵁ V₁
  let V₁₂ : Z''.Opens := (π₂ ≫ π₁) ⁻¹ᵁ U
  have hV : V₂ = V₁₂ := (Scheme.Hom.comp_preimage π₂ π₁ U).symm
  let e : V₂.toScheme ≅ V₁₂.toScheme := Z''.isoOfEq hV
  have heι : e.hom ≫ V₁₂.ι = V₂.ι := Scheme.isoOfEq_hom_ι _ hV
  have hcomp : V₂.ι ≫ π₂ = (π₂ ∣_ V₁) ≫ V₁.ι := (morphismRestrict_ι π₂ V₁).symm
  change (((I.comap (V₁.ι ≫ π₁)).map V₁.ι).comap (V₂.ι ≫ π₂)).map V₂.ι =
    (I.comap (V₁₂.ι ≫ π₂ ≫ π₁)).map V₁₂.ι
  rw [hcomp, comap_comp, comap_map_of_isOpenImmersion, ← comap_comp, ← Category.assoc, ← hcomp,
    Category.assoc]
  have hmap : ((I.comap (V₁₂.ι ≫ π₂ ≫ π₁)).comap e.hom).map (e.hom ≫ V₁₂.ι) =
      (I.comap (V₁₂.ι ≫ π₂ ≫ π₁)).map V₁₂.ι := by
    rw [map_comp, comap_iso_eq_map_inv, ← map_comp (I.comap (V₁₂.ι ≫ π₂ ≫ π₁)) e.inv e.hom,
      Iso.inv_hom_id, map_id]
  rw [heι] at hmap
  rw [← hmap, ← comap_comp, ← Category.assoc e.hom V₁₂.ι, heι]

private noncomputable def isoOfMorphismRestrictIsIso (π₂ : Z'' ⟶ Z') (π₁ : Z' ⟶ Z)
    {U : Z.Opens} {V : Z'.Opens} (hUV : π₁ ⁻¹ᵁ U ≤ V) [IsIso (π₂ ∣_ V)] :
    ((π₂ ≫ π₁) ⁻¹ᵁ U).toScheme ≅ (π₁ ⁻¹ᵁ U).toScheme := by
  let V₁ : Z'.Opens := π₁ ⁻¹ᵁ U
  let V₂ : Z''.Opens := (π₂ ≫ π₁) ⁻¹ᵁ U
  let W : Z''.Opens := π₂ ⁻¹ᵁ V
  have hW : V₂ ≤ W := by
    change (π₂ ≫ π₁) ⁻¹ᵁ U ≤ π₂ ⁻¹ᵁ V
    rw [Scheme.Hom.comp_preimage]
    exact π₂.preimage_mono hUV
  let ι₁ : V₁.toScheme ⟶ V.toScheme := Z'.homOfLE hUV
  let ι₂ : V₂.toScheme ⟶ W.toScheme := Z''.homOfLE hW
  have hι₁ : ι₁ ≫ V.ι = V₁.ι := Z'.homOfLE_ι hUV
  have hι₂ : ι₂ ≫ W.ι = V₂.ι := Z''.homOfLE_ι hW
  let r : V₂.toScheme ⟶ V₁.toScheme :=
    (Z''.isoOfEq (Scheme.Hom.comp_preimage π₂ π₁ U)).hom ≫ (π₂ ∣_ V₁)
  have hr_comp : r ≫ ι₁ = ι₂ ≫ (π₂ ∣_ V) := by
    rw [← cancel_mono V.ι]
    calc
      (r ≫ ι₁) ≫ V.ι = ((Z''.isoOfEq (Scheme.Hom.comp_preimage π₂ π₁ U)).hom ≫
          ((π₂ ∣_ V₁) ≫ V₁.ι)) := by
        simp only [r, Category.assoc, hι₁]
      _ = (Z''.isoOfEq (Scheme.Hom.comp_preimage π₂ π₁ U)).hom ≫
          ((π₂ ⁻¹ᵁ V₁).ι ≫ π₂) := by
        rw [morphismRestrict_ι]
      _ = V₂.ι ≫ π₂ := by rw [← Category.assoc, Scheme.isoOfEq_hom_ι]
      _ = ι₂ ≫ W.ι ≫ π₂ := by rw [← Category.assoc, hι₂]
      _ = (ι₂ ≫ (π₂ ∣_ V)) ≫ V.ι := by rw [← morphismRestrict_ι, Category.assoc]
  have hs_sub : Set.range (ι₁ ≫ inv (π₂ ∣_ V) ≫ W.ι) ⊆ Set.range V₂.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change (ι₁ ≫ (inv (π₂ ∣_ V) ≫ (W.ι ≫ π₂)) ≫ π₁) x ∈ U
    rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc, ← Category.assoc, hι₁]
    exact x.2
  let s : V₁.toScheme ⟶ V₂.toScheme :=
    IsOpenImmersion.lift V₂.ι (ι₁ ≫ inv (π₂ ∣_ V) ≫ W.ι) hs_sub
  have hs_fac : s ≫ V₂.ι = ι₁ ≫ inv (π₂ ∣_ V) ≫ W.ι := IsOpenImmersion.lift_fac _ _ _
  refine ⟨r, s, ?_, ?_⟩
  · rw [← cancel_mono V₂.ι, Category.assoc, hs_fac, ← Category.assoc, hr_comp, Category.assoc,
      IsIso.hom_inv_id_assoc, hι₂, Category.id_comp]
  · rw [← cancel_mono V₁.ι, Category.assoc]
    have hr_V₁ : r ≫ V₁.ι = V₂.ι ≫ π₂ := by
      dsimp only [r]
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]
    rw [hr_V₁, ← Category.assoc, hs_fac, Category.assoc,
      show (inv (π₂ ∣_ V) ≫ W.ι) ≫ π₂ = V.ι by
        rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc],
      hι₁, Category.id_comp]

private lemma isoOfMorphismRestrictIsIso_hom_ι (π₂ : Z'' ⟶ Z') (π₁ : Z' ⟶ Z)
    {U : Z.Opens} {V : Z'.Opens} (hUV : π₁ ⁻¹ᵁ U ≤ V) [IsIso (π₂ ∣_ V)] :
    (isoOfMorphismRestrictIsIso π₂ π₁ hUV).hom ≫ (π₁ ⁻¹ᵁ U).ι =
      ((π₂ ≫ π₁) ⁻¹ᵁ U).ι ≫ π₂ := by
  dsimp only [isoOfMorphismRestrictIsIso]
  rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]

private lemma isoOfMorphismRestrictIsIso_hom_homOfLE (π₂ : Z'' ⟶ Z') (π₁ : Z' ⟶ Z)
    {U : Z.Opens} {V : Z'.Opens} (hUV : π₁ ⁻¹ᵁ U ≤ V) [IsIso (π₂ ∣_ V)] :
    (isoOfMorphismRestrictIsIso π₂ π₁ hUV).hom ≫ Z'.homOfLE hUV =
      Z''.homOfLE (by rw [Scheme.Hom.comp_preimage]; exact π₂.preimage_mono hUV) ≫
        (π₂ ∣_ V) := by
  rw [← cancel_mono V.ι, Category.assoc, Z'.homOfLE_ι, isoOfMorphismRestrictIsIso_hom_ι,
    Category.assoc, morphismRestrict_ι, ← Category.assoc, Z''.homOfLE_ι]

/-- **Generalized composition law for `strictTransformOfOpen`**: if `π₁ ⁻¹ᵁ U ≤ V`,
`QuasiCompact V.ι`, and `IsIso (π₂ ∣_ V)`, then
`(I.strictTransformOfOpen π₁ U).strictTransformOfOpen π₂ V = I.strictTransformOfOpen (π₂ ≫ π₁) U`.
-/
theorem strictTransformOfOpen_comp_of_le_of_isIso (π₂ : Z'' ⟶ Z') (π₁ : Z' ⟶ Z) {U : Z.Opens}
    {V : Z'.Opens} (hUV : π₁ ⁻¹ᵁ U ≤ V) [QuasiCompact V.ι] [IsIso (π₂ ∣_ V)]
    (I : Z.IdealSheafData) :
    (I.strictTransformOfOpen π₁ U).strictTransformOfOpen π₂ V =
      I.strictTransformOfOpen (π₂ ≫ π₁) U := by
  let V₁ : Z'.Opens := π₁ ⁻¹ᵁ U
  let V₂ : Z''.Opens := (π₂ ≫ π₁) ⁻¹ᵁ U
  let W : Z''.Opens := π₂ ⁻¹ᵁ V
  let ι₁ : V₁.toScheme ⟶ V.toScheme := Z'.homOfLE hUV
  have hW : V₂ ≤ W := by
    change (π₂ ≫ π₁) ⁻¹ᵁ U ≤ π₂ ⁻¹ᵁ V
    rw [Scheme.Hom.comp_preimage]
    exact π₂.preimage_mono hUV
  let ι₂ : V₂.toScheme ⟶ W.toScheme := Z''.homOfLE hW
  let e := isoOfMorphismRestrictIsIso π₂ π₁ hUV
  change (((I.comap (V₁.ι ≫ π₁)).map V₁.ι).comap (W.ι ≫ π₂)).map W.ι =
    (I.comap (V₂.ι ≫ π₂ ≫ π₁)).map V₂.ι
  have hW_eq : W.ι ≫ π₂ = (π₂ ∣_ V) ≫ V.ι := (morphismRestrict_ι π₂ V).symm
  rw [hW_eq, comap_comp]
  have h1 : (I.comap (V₁.ι ≫ π₁)).map V₁.ι = ((I.comap (V₁.ι ≫ π₁)).map ι₁).map V.ι := by
    rw [← map_comp, Z'.homOfLE_ι]
  rw [h1, comap_map_of_isOpenImmersion]
  have h2 : ((I.comap (V₁.ι ≫ π₁)).map ι₁).comap (π₂ ∣_ V) =
      ((I.comap (V₁.ι ≫ π₁)).comap e.hom).map ι₂ :=
    map_comap_iso_hom _ ι₁ e (asIso (π₂ ∣_ V)) ι₂
      (isoOfMorphismRestrictIsIso_hom_homOfLE π₂ π₁ hUV).symm
  rw [h2, ← comap_comp, ← map_comp, Z''.homOfLE_ι]
  have hcomp_eq : e.hom ≫ V₁.ι ≫ π₁ = V₂.ι ≫ π₂ ≫ π₁ := by
    rw [← Category.assoc, isoOfMorphismRestrictIsIso_hom_ι, Category.assoc]
  rw [hcomp_eq]

private lemma ideal_radical_mono {A : Scheme.{u}} {J₁ J₂ : A.IdealSheafData} (h : J₁ ≤ J₂) :
    J₁.radical ≤ J₂.radical := fun U ↦ Ideal.radical_mono (h U)

private lemma saturation_mono_left {A : Scheme.{u}} {J₁ J₂ : A.IdealSheafData}
    (E : A.IdealSheafData) (h : J₁ ≤ J₂) : J₁.saturation E ≤ J₂.saturation E := by
  rw [saturation_def, saturation_def]
  exact iSup_mono fun n ↦ colon_mono_left h (E ^ n)

private lemma comap_radical_le_radical_comap {A B : Scheme.{u}} (J : B.IdealSheafData)
    (f : A ⟶ B) : J.radical.comap f ≤ (J.comap f).radical := by
  rw [← le_map_iff_comap_le, ← J.vanishingIdeal_support]
  refine vanishingIdeal_le_ker_of_range_subset (((J.comap f).radical).subschemeι ≫ f) ?_
  rintro _ ⟨x, rfl⟩
  have hx : ((J.comap f).radical).subschemeι x ∈ (J.comap f).support := by
    rw [← support_radical]
    exact (((J.comap f).radical).range_subschemeι).le ⟨x, rfl⟩
  rw [Scheme.Hom.comp_apply]
  rw [support_comap] at hx
  exact hx

private lemma comap_radical_of_isIso {A B : Scheme.{u}} (J : B.IdealSheafData) (f : A ⟶ B)
    [IsIso f] : J.radical.comap f = (J.comap f).radical := by
  refine le_antisymm (comap_radical_le_radical_comap J f) ?_
  have hle : (J.comap f).radical.comap (inv f) ≤ ((J.comap f).comap (inv f)).radical :=
    comap_radical_le_radical_comap (J.comap f) (inv f)
  rw [← comap_comp, IsIso.inv_hom_id, comap_id] at hle
  simpa only [← comap_comp, IsIso.hom_inv_id, comap_id] using comap_mono f hle

private lemma radical_colon_eq_radical {A : Scheme.{u}} {J E : A.IdealSheafData}
    [E.sheaf.IsFiniteType] (hJE : J.colon E = J) : J.radical.colon E = J.radical := by
  have hpow (m : ℕ) : J.colon (E ^ m) = J := by
    induction m with
    | zero => rw [pow_zero, one_eq_top, colon_top]
    | succ m ih => rw [pow_succ, colon_mul, ih, hJE]
  refine le_antisymm (fun U r hr ↦ ?_) (le_colon_self J.radical E)
  rw [ideal_colon_of_isFiniteType_sheaf] at hr
  have hmul : Ideal.span {r} * E.ideal U ≤ (J.ideal U).radical := by
    rw [Ideal.mul_le]
    intro a ha b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [mul_assoc, mul_left_comm]
    exact Ideal.mul_mem_left _ c (Submodule.mem_colon.mp hr b hb)
  have hfg : (Ideal.span {r} * E.ideal U).FG :=
    (Submodule.fg_span_singleton r).mul (fg_ideal_of_isFiniteType_sheaf E U)
  obtain ⟨M, hM⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hmul hfg
  have hrM : r ^ M ∈ (J.colon (E ^ M)).ideal U := by
    have hcolon : Ideal.span {r ^ M} * E.ideal U ^ M ≤ J.ideal U := by
      rwa [← Ideal.span_singleton_pow, ← mul_pow]
    have hle : r ^ M ∈ (J.ideal U).colon ((E.ideal U ^ M : Ideal Γ(A, U)) : Set Γ(A, U)) :=
      Submodule.mem_colon.mpr fun e he ↦ hcolon (Ideal.mul_mem_mul
        (Ideal.mem_span_singleton_self _) he)
    have : (E ^ M).sheaf.IsFiniteType := isFiniteType_sheaf_pow E M
    rwa [ideal_colon_of_isFiniteType_sheaf, ideal_pow, Pi.pow_apply]
  rw [hpow M] at hrM
  exact ⟨M, hrM⟩

/-- **Radical commutation for blowup strict transforms**: for every blowup center `C` and ideal
sheaf `I` on `Z`, `C.strictTransform I.radical = (C.strictTransform I).radical`. -/
@[simp, grind =]
theorem strictTransform_radical_eq (C I : Z.IdealSheafData) :
    C.strictTransform I.radical = (C.strictTransform I).radical := by
  let E := C.exceptionalIdealSheaf
  have hrad_str : (C.strictTransform I.radical).radical = C.strictTransform I.radical := by
    rw [← strictTransformOfOpen_blowup]
    let U : Z.Opens := C.support.compl
    let j := (C.blowupToBase ⁻¹ᵁ U).ι
    have hj : j ≫ C.blowupToBase = (C.blowupToBase ∣_ U) ≫ U.ι :=
      (morphismRestrict_ι C.blowupToBase U).symm
    have hL : I.radical.comap (j ≫ C.blowupToBase) = (I.comap (j ≫ C.blowupToBase)).radical := by
      rw [hj, comap_comp, comap_comp, comap_radical_of_isOpenImmersion, comap_radical_of_isIso]
    rw [strictTransformOfOpen_eq_map, hL]
    let L := I.comap (j ≫ C.blowupToBase)
    refine le_antisymm ?_ (le_radical _)
    rw [← vanishingIdeal_support]
    refine vanishingIdeal_le_ker_of_range_subset ((L.radical).subschemeι ≫ j) ?_
    exact Hom.range_subset_ker_support _
  refine le_antisymm ?_ ?_
  · have hle1 : I.radical.comap C.blowupToBase ≤ (C.strictTransform I).radical :=
      (comap_radical_le_radical_comap I C.blowupToBase).trans
        (ideal_radical_mono (C.totalTransform_le_strictTransform I))
    have hsat : ((C.strictTransform I).radical).saturation E = (C.strictTransform I).radical := by
      have hpow (n : ℕ) : ((C.strictTransform I).radical).colon (E ^ n) =
          (C.strictTransform I).radical := by
        induction n with
        | zero => rw [pow_zero, one_eq_top, colon_top]
        | succ n ih =>
          rw [pow_succ, colon_mul, ih]
          exact radical_colon_eq_radical (C.strictTransform_colon_exceptionalIdealSheaf I)
      rw [saturation_def]
      simp_rw [hpow]
      exact iSup_const
    exact (saturation_mono_left E hle1).trans_eq hsat
  · rw [← hrad_str]
    exact ideal_radical_mono (saturation_mono_left E (comap_mono _ (le_radical I)))

/-- **Radical commutation for `strictTransformOfOpen`**: whenever `π ∣_ U` is an isomorphism and
`(π ⁻¹ᵁ U).ι` is quasi-compact,
`I.radical.strictTransformOfOpen π U = (I.strictTransformOfOpen π U).radical`. -/
theorem strictTransformOfOpen_radical_eq (π : Z' ⟶ Z) (U : Z.Opens) [IsIso (π ∣_ U)]
    [QuasiCompact (π ⁻¹ᵁ U).ι] (I : Z.IdealSheafData) :
    I.radical.strictTransformOfOpen π U = (I.strictTransformOfOpen π U).radical := by
  let j := (π ⁻¹ᵁ U).ι
  have hj : j ≫ π = (π ∣_ U) ≫ U.ι := (morphismRestrict_ι π U).symm
  rw [strictTransformOfOpen_eq_map, strictTransformOfOpen_eq_map]
  have hL : I.radical.comap (j ≫ π) = (I.comap (j ≫ π)).radical := by
    rw [hj, comap_comp, comap_comp, comap_radical_of_isOpenImmersion, comap_radical_of_isIso]
  rw [hL, ← vanishingIdeal_support, ← vanishingIdeal_support, map_vanishingIdeal, support_map]

private noncomputable def subschemeIsoOfEq {A : Scheme.{u}} {K L : A.IdealSheafData}
    (h : K = L) : K.subscheme ≅ L.subscheme :=
  eqToIso (congrArg IdealSheafData.subscheme h)

private lemma subschemeIsoOfEq_hom_subschemeι {A : Scheme.{u}} {K L : A.IdealSheafData}
    (h : K = L) : (subschemeIsoOfEq h).hom ≫ L.subschemeι = K.subschemeι := by
  subst h; simp [subschemeIsoOfEq]

/-- **Open-immersion commutation for `strictTransformOfOpen`**: pulling back
`I.strictTransformOfOpen π U` along `(π ⁻¹ᵁ W).ι` equals
`(I.comap W.ι).strictTransformOfOpen (π ∣_ W) (W.ι ⁻¹ᵁ U)` whenever `(π ⁻¹ᵁ U).ι` is
quasi-compact. -/
theorem comap_strictTransformOfOpen (π : Z' ⟶ Z) (U W : Z.Opens)
    [QuasiCompact (π ⁻¹ᵁ U).ι] (I : Z.IdealSheafData) :
    (I.strictTransformOfOpen π U).comap (π ⁻¹ᵁ W).ι =
      (I.comap W.ι).strictTransformOfOpen (π ∣_ W) (W.ι ⁻¹ᵁ U) := by
  let V_U : Z'.Opens := π ⁻¹ᵁ U
  let V_W : Z'.Opens := π ⁻¹ᵁ W
  let V_WU : V_W.toScheme.Opens := (π ∣_ W) ⁻¹ᵁ (W.ι ⁻¹ᵁ U)
  have hpre : V_W.ι ⁻¹ᵁ V_U = V_WU := by
    ext x
    change (V_W.ι ≫ π) x ∈ U ↔ ((π ∣_ W) ≫ W.ι) x ∈ U
    rw [morphismRestrict_ι]
  let e : V_WU.toScheme ≅ (V_W.ι ⁻¹ᵁ V_U).toScheme := V_W.toScheme.isoOfEq hpre.symm
  let ι_U : V_WU.toScheme ⟶ V_U.toScheme := e.hom ≫ (V_W.ι ∣_ V_U)
  have hpb_open : IsPullback V_WU.ι ι_U V_W.ι V_U.ι := by
    have hpb0 : IsPullback (V_W.ι ⁻¹ᵁ V_U).ι (V_W.ι ∣_ V_U) V_W.ι V_U.ι :=
      (isPullback_morphismRestrict V_W.ι V_U).flip
    have htop : IsPullback V_WU.ι e.hom (𝟙 V_W.toScheme) (V_W.ι ⁻¹ᵁ V_U).ι :=
      IsPullback.of_vert_isIso ⟨by simp [e]⟩
    exact (htop.paste_vert hpb0).flip.flip
  have hcomp_base : V_WU.ι ≫ (π ∣_ W) ≫ W.ι = ι_U ≫ V_U.ι ≫ π := by
    rw [morphismRestrict_ι, ← Category.assoc, hpb_open.w, Category.assoc]
  let K := I.comap (V_U.ι ≫ π)
  let K' := (I.comap W.ι).comap (V_WU.ι ≫ (π ∣_ W))
  have hK' : K' = K.comap ι_U := by
    dsimp only [K', K]
    rw [← comap_comp, ← comap_comp, Category.assoc, hcomp_base]
  have hpb_sub : IsPullback K'.subschemeι
      ((subschemeIsoOfEq hK').hom ≫ (K.comapIso ι_U).hom ≫ pullback.snd ι_U K.subschemeι)
      ι_U K.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _
      (by rw [← subschemeIsoOfEq_hom_subschemeι hK']; simp [Category.assoc])
      (by rw [ker_subschemeι, hK', ker_subschemeι])
  have hpb_all := hpb_sub.paste_horiz hpb_open
  have : QuasiCompact (K.subschemeι ≫ V_U.ι) := inferInstance
  exact (ker_eq_comap_of_isPullback_of_isOpenImmersion V_W.ι hpb_all).symm

/-- **Open-immersion commutation for blowup strict transforms**: pulling back `C.strictTransform I`
along `C.blowupMap j` (for any open immersion `j : W ⟶ Z`) equals
`(C.comap j).strictTransform (I.comap j)`. -/
theorem comap_blowupMap_strictTransform (C I : Z.IdealSheafData) (j : W ⟶ Z) [IsOpenImmersion j] :
    (C.strictTransform I).comap (C.blowupMap j) = (C.comap j).strictTransform (I.comap j) := by
  rw [strictTransform_eq_iSup_controlledTransform, strictTransform_eq_iSup_controlledTransform,
    (map_gc (C.blowupMap j)).l_iSup]
  refine iSup_congr fun b ↦ ?_
  have h := MarkedIdeal.comap_markedTransform_blowupMap ⟨I, b⟩ C j
  exact congrArg MarkedIdeal.ideal h

/-- Pullback of `C.strictTransform I` to the open preimage `(C.blowupToBase ⁻¹ᵁ W).toScheme`
is identified via `C.blowupMap W.ι` with `(C.comap W.ι).strictTransform (I.comap W.ι)`. -/
theorem comap_strictTransform_preimage (C I : Z.IdealSheafData) (W : Z.Opens) :
    ((C.strictTransform I).comap (C.blowupToBase ⁻¹ᵁ W).ι).comap
        ((C.blowupMap W.ι).isoOpensRange.hom ≫
          (C.blowup.isoOfEq (by rw [C.opensRange_blowupMap, Scheme.Opens.opensRange_ι])).hom) =
      (C.comap W.ι).strictTransform (I.comap W.ι) := by
  rw [← comap_comp]
  have hcomp :
      ((C.blowupMap W.ι).isoOpensRange.hom ≫
        (C.blowup.isoOfEq (by rw [C.opensRange_blowupMap, Scheme.Opens.opensRange_ι])).hom) ≫
        (C.blowupToBase ⁻¹ᵁ W).ι = C.blowupMap W.ι := by
    rw [Category.assoc, Scheme.isoOfEq_hom_ι, Scheme.Hom.isoOpensRange_hom_ι]
  rw [hcomp, comap_blowupMap_strictTransform]

end StrictTransformOfOpen

end AlgebraicGeometry.Scheme.IdealSheafData
