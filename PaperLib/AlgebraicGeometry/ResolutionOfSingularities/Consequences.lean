module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Hironaka
public import TauCeti.AlgebraicGeometry.Compactification.Basic

import PaperLib.AlgebraicGeometry.Compactification.Boundary
import PaperLib.AlgebraicGeometry.Compactification.Existence
import PaperLib.Meta.Megatheorem

/-!
# Birational and Compactification Consequences of Hironaka's Resolution Theorems

This module derives geometric `@[megatheorem_corollary]` consequences of Hironaka's
characteristic-zero strong resolution and log resolution theorems
(`PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Hironaka`):

1. **Elimination of indeterminacy**
   (`AlgebraicGeometry.exists_eliminationOfIndeterminacy_of_charZero`): any `k`-morphism
   `p : U ⟶ Z` defined on a dense open subscheme `U ⊆ X` into a proper `k`-scheme `Z` resolves
   through a desingularization `π : Y ⟶ X` with smooth source `Y` and a `k`-morphism `ψ : Y ⟶ Z`
   agreeing with `p` over `π ⁻¹ᵁ U`, while restricting to an isomorphism over every open subscheme
   `V ≤ U` contained in `X.regularLocus`.
2. **Common smooth birational roofs**
   (`AlgebraicGeometry.exists_smooth_birationalRoof_of_charZero`): any `k`-isomorphism
   `e : U₁ ≅ U₂` between dense open subschemes of proper `k`-schemes `X₁, X₂` (with `X₁` reduced)
   is dominated by a proper smooth `k`-scheme `Y` via desingularizations `π₁ : Y ⟶ X₁` and
   `π₂ : Y ⟶ X₂` satisfying `π₁ ⁻¹ᵁ U₁ = π₂ ⁻¹ᵁ U₂` and agreeing with `e` there.
3. **Smooth proper compactifications with simple normal crossings boundary**
   (`AlgebraicGeometry.exists_smooth_compactification_sncBoundary_of_denseCompactification`,
   `AlgebraicGeometry.exists_smooth_compactification_sncBoundary_of_isQuasiAffine`): every smooth
   `k`-scheme admitting a schematically dense compactification—and unconditionally every smooth
   quasi-affine `k`-scheme—embeds as a dense quasi-compact open subscheme `j : X ⟶ Y` of a proper
   smooth `k`-scheme `Y` whose boundary `(Set.range j)ᶜ` is cut out by a simple normal crossings
   divisor `D` on `Y` over `k`.

## Main declarations

* `AlgebraicGeometry.exists_eliminationOfIndeterminacy_of_charZero`: elimination of indeterminacy
  for rational maps from reduced separated finite-type `k`-schemes into proper `k`-schemes in
  characteristic zero.
* `AlgebraicGeometry.exists_smooth_birationalRoof_of_charZero`: existence of a common proper smooth
  birational roof dominating an isomorphism of dense open subschemes of proper `k`-schemes in
  characteristic zero.
* `AlgebraicGeometry.exists_smooth_compactification_sncBoundary_of_denseCompactification`: upgrading
  any schematically dense compactification of a smooth `k`-scheme in characteristic zero to a proper
  smooth compactification with simple normal crossings boundary.
* `AlgebraicGeometry.exists_smooth_compactification_sncBoundary_of_isQuasiAffine`: unconditional
  existence of a proper smooth compactification with simple normal crossings boundary for every
  smooth quasi-affine `k`-scheme in characteristic zero.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

/-! ### 1. Elimination of Indeterminacy and Common Smooth Birational Roofs -/

section BirationalConsequences

/-- Every morphism out of an open subscheme of a quasi-compact, locally of finite type scheme over
a field `k` is quasi-compact. -/
theorem quasiCompact_of_opens_of_field (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (U : X.Opens) (f : U.toScheme ⟶ Y) :
    QuasiCompact f := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsNoetherian X := ⟨⟩
  have : NoetherianSpace U.toScheme :=
    (noetherianSpace_set_iff (U : Set X)).mpr fun t _ ↦ NoetherianSpace.isCompact t
  exact quasiCompact_of_noetherianSpace_source f

/-- For a separated morphism `q : P ⟶ X`, an open subscheme `U ⊆ X`, and a quasi-compact morphism
`γ : A ⟶ P` whose composition with `q` identifies `A` with `U` via `e : A ≅ U.toScheme`, the
factorization `γ.toImage` identifies `A` with the preimage `(γ.imageι ≫ q) ⁻¹ᵁ U` over `U`. -/
theorem exists_iso_preimage_imageι_comp {P X A : Scheme.{u}} (q : P ⟶ X) [IsSeparated q]
    (U : X.Opens) (γ : A ⟶ P) [QuasiCompact γ] (e : A ≅ U.toScheme) (hγq : γ ≫ q = e.hom ≫ U.ι) :
    let f : γ.image ⟶ X := γ.imageι ≫ q
    ∃ h : A ≅ (f ⁻¹ᵁ U).toScheme,
      h.hom ≫ (f ⁻¹ᵁ U).ι = γ.toImage ∧ h.hom ≫ (f ∣_ U) = e.hom := by
  intro f
  let W : P.Opens := q ⁻¹ᵁ U
  have hrange : Set.range γ ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨a, rfl⟩
    change (γ ≫ q) a ∈ U
    rw [hγq]
    exact (e.hom a).2
  let γW : A ⟶ W.toScheme := IsOpenImmersion.lift W.ι γ hrange
  have hγW : γW ≫ W.ι = γ := IsOpenImmersion.lift_fac W.ι γ hrange
  have hγW_q : γW ≫ (q ∣_ U) = e.hom := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hγW, hγq]
  have : IsSeparated (q ∣_ U) :=
    MorphismProperty.of_isPullback (P := @IsSeparated) (isPullback_morphismRestrict q U).flip
      inferInstance
  have : IsClosedImmersion (γW ≫ (q ∣_ U)) := hγW_q.symm ▸ inferInstance
  have : IsClosedImmersion γW := IsClosedImmersion.of_comp γW (q ∣_ U)
  have hpb_W : IsPullback γW (𝟙 A) W.ι γ :=
    IsPullback.of_vert_isIso_mono (fst := γW) (snd := 𝟙 A) ⟨by simp [hγW]⟩
  have hker : γ.imageι.ker.comap W.ι = γW.ker := by
    rw [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι,
      ← Scheme.IdealSheafData.ker_eq_comap_of_isPullback_of_isOpenImmersion W.ι hpb_W]
  have hpb_img : IsPullback γW γ.toImage W.ι γ.imageι :=
    isPullback_of_isClosedImmersion γW γ.imageι γ.toImage W.ι (by rw [hγW, γ.toImage_imageι]) hker
  have hpre : γ.imageι ⁻¹ᵁ W = f ⁻¹ᵁ U := rfl
  let h : A ≅ (f ⁻¹ᵁ U).toScheme :=
    hpb_img.isoIsPullback _ _ (isPullback_morphismRestrict γ.imageι W) ≪≫ γ.image.isoOfEq hpre
  have h_ι : h.hom ≫ (f ⁻¹ᵁ U).ι = γ.toImage := by
    dsimp only [h]
    rw [Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι, IsPullback.isoIsPullback_hom_snd]
  have h_res : h.hom ≫ (f ∣_ U) = e.hom := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, h_ι]
    dsimp only [f]
    rw [← Category.assoc, γ.toImage_imageι, hγq]
  exact ⟨h, h_ι, h_res⟩

/-- Under the hypotheses of `exists_iso_preimage_imageι_comp`, the projection `f := γ.imageι ≫ q`
restricts to an isomorphism over `U`, and its preimage `f ⁻¹ᵁ U` equals the dense subset
`Set.range γ.toImage` of `γ.image`. -/
theorem isIso_morphismRestrict_and_range_of_iso {P X A : Scheme.{u}} (q : P ⟶ X)
    [IsSeparated q] (U : X.Opens) (γ : A ⟶ P) [QuasiCompact γ] (e : A ≅ U.toScheme)
    (hγq : γ ≫ q = e.hom ≫ U.ι) :
    let f : γ.image ⟶ X := γ.imageι ≫ q
    IsIso (f ∣_ U) ∧ (f ⁻¹ᵁ U : Set γ.image) = Set.range γ.toImage ∧
      Dense (f ⁻¹ᵁ U : Set γ.image) := by
  intro f
  obtain ⟨h, h_ι, h_res⟩ := exists_iso_preimage_imageι_comp q U γ e hγq
  have hiso : IsIso (f ∣_ U) := by
    have hcomp : IsIso (h.hom ≫ (f ∣_ U)) := h_res.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_left h.hom (f ∣_ U)
  have hrange : (f ⁻¹ᵁ U : Set γ.image) = Set.range γ.toImage := by
    have hsurj : Function.Surjective h.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.forgetToTop.map h.hom)).2
    have hcomp : Set.range (h.hom ≫ (f ⁻¹ᵁ U).ι) = Set.range (f ⁻¹ᵁ U).ι := by
      change Set.range ((f ⁻¹ᵁ U).ι ∘ h.hom) = _
      rw [Set.range_comp, hsurj.range_eq, Set.image_univ]
    rw [← Scheme.Opens.range_ι (f ⁻¹ᵁ U), ← hcomp, h_ι]
  have hdense : Dense (f ⁻¹ᵁ U : Set γ.image) := by
    rw [hrange]
    exact γ.toImage.denseRange
  exact ⟨hiso, hrange, hdense⟩

/-- If `f : Y ⟶ X` restricts to an isomorphism over an open subscheme `V` contained in
`X.regularLocus`, then the preimage `f ⁻¹ᵁ V` is contained in `Y.regularLocus`. -/
theorem preimage_subset_regularLocus_of_isIso_morphismRestrict {Y X : Scheme.{u}}
    (f : Y ⟶ X) (V : X.Opens) [IsIso (f ∣_ V)] (hV : (V : Set X) ⊆ X.regularLocus) :
    (f ⁻¹ᵁ V : Set Y) ⊆ Y.regularLocus := by
  intro y hy
  have hreg_x : IsRegularLocalRing (X.presheaf.stalk (f y)) := Scheme.mem_regularLocus.mp (hV hy)
  have hreg_pre : IsRegularLocalRing ((f ⁻¹ᵁ V).toScheme.presheaf.stalk ⟨y, hy⟩) := by
    have hst := isRegularLocalRing_stalk_iff_of_isOpenImmersion ((f ∣_ V) ≫ V.ι) ⟨y, hy⟩
    rw [morphismRestrict_ι] at hst
    exact hst.mp hreg_x
  have hstY := (isRegularLocalRing_stalk_iff_of_isOpenImmersion (f ⁻¹ᵁ V).ι ⟨y, hy⟩).mpr hreg_pre
  rw [Scheme.Opens.ι_apply] at hstY
  exact Scheme.mem_regularLocus.mpr hstY

/-- **Elimination of Indeterminacy in Characteristic Zero**: given a reduced, separated scheme `X`
of finite type over a field `k` of characteristic zero, a proper `k`-scheme `Z`, a dense open
subscheme `U ⊆ X`, and a `k`-morphism `p : U ⟶ Z`, there exist a smooth `k`-scheme `Y`, a
desingularization `π : Y ⟶ X` over `k`, and a `k`-morphism `ψ : Y ⟶ Z` agreeing with `p` over
`π ⁻¹ᵁ U` such that `π` restricts to an isomorphism over every open subscheme `V ≤ U` contained in
`X.regularLocus`. -/
@[megatheorem_corollary]
theorem exists_eliminationOfIndeterminacy_of_charZero (k : Type u) [Field k] [CharZero k]
    {X Z : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))] [IsReduced X]
    [IsSeparated (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsProper (Z ↘ Spec (.of k))]
    (U : X.Opens) (hU : Dense (U : Set X)) (p : U.toScheme ⟶ Z) [p.IsOver (Spec (.of k))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (π : Y ⟶ X) (_ : π.IsOver (Spec (.of k)))
      (ψ : Y ⟶ Z) (_ : ψ.IsOver (Spec (.of k))),
      IsDesingularization π ∧ Smooth (Y ↘ Spec (.of k)) ∧
        (π ⁻¹ᵁ U).ι ≫ ψ = (π ∣_ U) ≫ p ∧
        ∀ V : X.Opens, V ≤ U → (V : Set X) ⊆ X.regularLocus → IsIso (π ∣_ V) := by
  let P : Scheme.{u} := pullback (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))
  let γ : U.toScheme ⟶ P :=
    pullback.lift U.ι p (by rw [CategoryTheory.comp_over, CategoryTheory.comp_over])
  have : QuasiCompact γ := quasiCompact_of_opens_of_field k U γ
  have : IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  have : IsReduced γ.image := Scheme.Hom.isReduced_image γ
  let pr₁ : γ.image ⟶ X := γ.imageι ≫ pullback.fst (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))
  let pr₂ : γ.image ⟶ Z := γ.imageι ≫ pullback.snd (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))
  have : IsProper pr₁ := inferInstance
  let _ : γ.image.Over (Spec (.of k)) := ⟨pr₁ ≫ (X ↘ Spec (.of k))⟩
  have : pr₁.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : pr₂.IsOver (Spec (.of k)) := ⟨by
    change pr₂ ≫ (Z ↘ Spec (.of k)) = pr₁ ≫ (X ↘ Spec (.of k))
    dsimp only [pr₁, pr₂]
    rw [Category.assoc, Category.assoc, pullback.condition]⟩
  have : IsSeparated (γ.image ↘ Spec (.of k)) := by
    change IsSeparated (pr₁ ≫ (X ↘ Spec (.of k))); infer_instance
  have : QuasiCompact (γ.image ↘ Spec (.of k)) := by
    change QuasiCompact (pr₁ ≫ (X ↘ Spec (.of k))); infer_instance
  have : LocallyOfFiniteType (γ.image ↘ Spec (.of k)) := by
    change LocallyOfFiniteType (pr₁ ≫ (X ↘ Spec (.of k))); infer_instance
  have hγ_fst : γ ≫ pullback.fst (X ↘ Spec (.of k)) (Z ↘ Spec (.of k)) =
      (Iso.refl U.toScheme).hom ≫ U.ι := by
    simp [γ]
  obtain ⟨h₁, h₁_ι, h₁_res⟩ :=
    exists_iso_preimage_imageι_comp (pullback.fst (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))) U γ
      (Iso.refl U.toScheme) hγ_fst
  obtain ⟨hpr₁_iso, -, hpr₁_dense⟩ :=
    isIso_morphismRestrict_and_range_of_iso (pullback.fst (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))) U γ
      (Iso.refl U.toScheme) hγ_fst
  have : IsModification pr₁ :=
    { exists_isIso_morphismRestrict := ⟨U, hU, hpr₁_dense, hpr₁_iso⟩ }
  have hpr_eq : (pr₁ ⁻¹ᵁ U).ι ≫ pr₂ = (pr₁ ∣_ U) ≫ p := by
    dsimp only [pr₁, pr₂]
    rw [← cancel_epi h₁.hom, ← Category.assoc, h₁_ι, ← Category.assoc, γ.toImage_imageι,
      pullback.lift_snd, ← Category.assoc, h₁_res, Iso.refl_hom, Category.id_comp]
  obtain ⟨Y, _, g, _, hg_str, hY_sm⟩ := exists_smooth_isStrongResolution_of_charZero k γ.image
  let π : Y ⟶ X := g ≫ pr₁
  let ψ : Y ⟶ Z := g ≫ pr₂
  have hπψ : (π ⁻¹ᵁ U).ι ≫ ψ = (π ∣_ U) ≫ p := by
    change (g ⁻¹ᵁ (pr₁ ⁻¹ᵁ U)).ι ≫ (g ≫ pr₂) = ((g ≫ pr₁) ∣_ U) ≫ p
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc, hpr_eq, ← Category.assoc,
      ← morphismRestrict_comp]
    rfl
  refine ⟨Y, inferInstance, π, inferInstance, ψ, inferInstance, IsDesingularization.comp g pr₁,
    hY_sm, hπψ, fun V hVU hVreg ↦ ?_⟩
  have hpr₁V : IsIso (pr₁ ∣_ V) :=
    pr₁.le_maxIsoOpen_iff.mp (hVU.trans (pr₁.le_maxIsoOpen_iff.mpr hpr₁_iso))
  have hreg_pre : (pr₁ ⁻¹ᵁ V : Set γ.image) ⊆ γ.image.regularLocus :=
    preimage_subset_regularLocus_of_isIso_morphismRestrict pr₁ V hVreg
  have hgV : IsIso (g ∣_ pr₁ ⁻¹ᵁ V) :=
    IsStrongResolution.isIso_morphismRestrict_of_subset_regularLocus (pr₁ ⁻¹ᵁ V) hreg_pre
  change IsIso ((g ≫ pr₁) ∣_ V)
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' hgV hpr₁V

/-- **Common Smooth Birational Roof in Characteristic Zero**: given proper `k`-schemes `X₁` and
`X₂` over a field `k` of characteristic zero (with `X₁` reduced) and a `k`-isomorphism
`e : U₁ ≅ U₂` between dense open subschemes `U₁ ⊆ X₁` and `U₂ ⊆ X₂`, there exist a proper smooth
`k`-scheme `Y` and desingularizations `π₁ : Y ⟶ X₁` and `π₂ : Y ⟶ X₂` over `k` satisfying
`π₁ ⁻¹ᵁ U₁ = π₂ ⁻¹ᵁ U₂` and `(π₁ ⁻¹ᵁ U₁).ι ≫ π₂ = (π₁ ∣_ U₁) ≫ e.hom ≫ U₂.ι`. -/
@[megatheorem_corollary]
theorem exists_smooth_birationalRoof_of_charZero (k : Type u) [Field k] [CharZero k]
    {X₁ X₂ : Scheme.{u}} [Scheme.Over X₁ (Spec (.of k))] [Scheme.Over X₂ (Spec (.of k))]
    [IsReduced X₁]
    [IsProper (X₁ ↘ Spec (.of k))] [IsProper (X₂ ↘ Spec (.of k))]
    (U₁ : X₁.Opens) (U₂ : X₂.Opens) (hU₁ : Dense (U₁ : Set X₁)) (hU₂ : Dense (U₂ : Set X₂))
    (e : U₁.toScheme ≅ U₂.toScheme) [e.hom.IsOver (Spec (.of k))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (π₁ : Y ⟶ X₁) (_ : π₁.IsOver (Spec (.of k)))
      (π₂ : Y ⟶ X₂) (_ : π₂.IsOver (Spec (.of k))),
      IsDesingularization π₁ ∧ IsDesingularization π₂ ∧
        Smooth (Y ↘ Spec (.of k)) ∧ IsProper (Y ↘ Spec (.of k)) ∧
        π₁ ⁻¹ᵁ U₁ = π₂ ⁻¹ᵁ U₂ ∧
        (π₁ ⁻¹ᵁ U₁).ι ≫ π₂ = (π₁ ∣_ U₁) ≫ e.hom ≫ U₂.ι := by
  let P : Scheme.{u} := pullback (X₁ ↘ Spec (.of k)) (X₂ ↘ Spec (.of k))
  let γ : U₁.toScheme ⟶ P := pullback.lift U₁.ι (e.hom ≫ U₂.ι) (by
    rw [Category.assoc, CategoryTheory.comp_over, CategoryTheory.comp_over,
      CategoryTheory.comp_over])
  have : QuasiCompact γ := quasiCompact_of_opens_of_field k U₁ γ
  have : IsReduced U₁.toScheme := isReduced_of_isOpenImmersion U₁.ι
  have : IsReduced γ.image := Scheme.Hom.isReduced_image γ
  let pr₁ : γ.image ⟶ X₁ := γ.imageι ≫ pullback.fst (X₁ ↘ Spec (.of k)) (X₂ ↘ Spec (.of k))
  let pr₂ : γ.image ⟶ X₂ := γ.imageι ≫ pullback.snd (X₁ ↘ Spec (.of k)) (X₂ ↘ Spec (.of k))
  have : IsProper pr₁ := inferInstance
  have : IsProper pr₂ := inferInstance
  let _ : γ.image.Over (Spec (.of k)) := ⟨pr₁ ≫ (X₁ ↘ Spec (.of k))⟩
  have : pr₁.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : pr₂.IsOver (Spec (.of k)) := ⟨by
    change pr₂ ≫ (X₂ ↘ Spec (.of k)) = pr₁ ≫ (X₁ ↘ Spec (.of k))
    dsimp only [pr₁, pr₂]
    rw [Category.assoc, Category.assoc, pullback.condition]⟩
  have : IsProper (γ.image ↘ Spec (.of k)) := by
    change IsProper (pr₁ ≫ (X₁ ↘ Spec (.of k))); infer_instance
  have hγ_fst : γ ≫ pullback.fst (X₁ ↘ Spec (.of k)) (X₂ ↘ Spec (.of k)) =
      (Iso.refl U₁.toScheme).hom ≫ U₁.ι := by
    simp [γ]
  have hγ_snd : γ ≫ pullback.snd (X₁ ↘ Spec (.of k)) (X₂ ↘ Spec (.of k)) = e.hom ≫ U₂.ι := by
    simp [γ]
  obtain ⟨h₁, h₁_ι, h₁_res⟩ :=
    exists_iso_preimage_imageι_comp (pullback.fst (X₁ ↘ Spec (.of k)) (X₂ ↘ Spec (.of k))) U₁ γ
      (Iso.refl U₁.toScheme) hγ_fst
  obtain ⟨hpr₁_iso, hpr₁_range, hpr₁_dense⟩ :=
    isIso_morphismRestrict_and_range_of_iso (pullback.fst (X₁ ↘ Spec (.of k)) (X₂ ↘ Spec (.of k)))
      U₁ γ (Iso.refl U₁.toScheme) hγ_fst
  obtain ⟨hpr₂_iso, hpr₂_range, hpr₂_dense⟩ :=
    isIso_morphismRestrict_and_range_of_iso (pullback.snd (X₁ ↘ Spec (.of k)) (X₂ ↘ Spec (.of k)))
      U₂ γ e hγ_snd
  have : IsModification pr₁ :=
    { exists_isIso_morphismRestrict := ⟨U₁, hU₁, hpr₁_dense, hpr₁_iso⟩ }
  have : IsModification pr₂ :=
    { exists_isIso_morphismRestrict := ⟨U₂, hU₂, hpr₂_dense, hpr₂_iso⟩ }
  have hpre_eq : pr₁ ⁻¹ᵁ U₁ = pr₂ ⁻¹ᵁ U₂ :=
    SetLike.coe_injective (hpr₁_range.trans hpr₂_range.symm)
  have hpr_eq : (pr₁ ⁻¹ᵁ U₁).ι ≫ pr₂ = (pr₁ ∣_ U₁) ≫ e.hom ≫ U₂.ι := by
    dsimp only [pr₁, pr₂]
    rw [← cancel_epi h₁.hom, ← Category.assoc, h₁_ι, ← Category.assoc, γ.toImage_imageι,
      pullback.lift_snd, ← Category.assoc, h₁_res, Iso.refl_hom, Category.id_comp]
  obtain ⟨Y, _, g, _, hg_str, hY_sm, hY_prop⟩ :=
    exists_proper_smooth_isStrongResolution_of_charZero k γ.image
  let π₁ : Y ⟶ X₁ := g ≫ pr₁
  let π₂ : Y ⟶ X₂ := g ≫ pr₂
  have hπ_pre : π₁ ⁻¹ᵁ U₁ = π₂ ⁻¹ᵁ U₂ := by
    change g ⁻¹ᵁ (pr₁ ⁻¹ᵁ U₁) = g ⁻¹ᵁ (pr₂ ⁻¹ᵁ U₂)
    rw [hpre_eq]
  have hπ_eq : (π₁ ⁻¹ᵁ U₁).ι ≫ π₂ = (π₁ ∣_ U₁) ≫ e.hom ≫ U₂.ι := by
    change (g ⁻¹ᵁ (pr₁ ⁻¹ᵁ U₁)).ι ≫ (g ≫ pr₂) = ((g ≫ pr₁) ∣_ U₁) ≫ e.hom ≫ U₂.ι
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc, hpr_eq, ← Category.assoc,
      ← morphismRestrict_comp]
    rfl
  exact ⟨Y, inferInstance, π₁, inferInstance, π₂, inferInstance, IsDesingularization.comp g pr₁,
    IsDesingularization.comp g pr₂, hY_sm, hY_prop, hπ_pre, hπ_eq⟩

end BirationalConsequences

/-! ### 2. Smooth Proper Compactifications with Simple Normal Crossings Boundary -/

section SmoothCompactifications

/-- **Smooth Proper Compactification with Simple Normal Crossings Boundary**: given a smooth
`k`-scheme `X` over a field `k` of characteristic zero and any schematically dense compactification
`C` of `X ↘ Spec (.of k)` (whose ambient scheme is automatically reduced), there exist a proper
smooth `k`-scheme `Y`, a dense quasi-compact open immersion `j : X ⟶ Y` over `k`, and an algebraic
simple normal crossings divisor `D` on `Y` over `k` cutting out the boundary `(Set.range j)ᶜ`. -/
@[megatheorem_corollary]
theorem exists_smooth_compactification_sncBoundary_of_denseCompactification (k : Type u) [Field k]
    [CharZero k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
    (C : TauCeti.DenseCompactification (X ↘ Spec (.of k))) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (j : X ⟶ Y) (_ : j.IsOver (Spec (.of k)))
      (D : Y.IdealSheafData),
      IsProper (Y ↘ Spec (.of k)) ∧ Smooth (Y ↘ Spec (.of k)) ∧
        IsOpenImmersion j ∧ QuasiCompact j ∧ Dense (Set.range j) ∧
        D.IsNormalCrossings k ∧ (D.support : Set Y) = (Set.range j)ᶜ := by
  have hregX : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of k))
  have : IsReduced X := Scheme.isReduced_of_regularLocus_eq_univ X.regularLocus_eq_univ
  have : IsReduced C.obj.Xbar := IsSchemeTheoreticallyDominant.isReduced C.obj.j
  let Xbar : Scheme.{u} := C.obj.Xbar
  let _ : Xbar.Over (Spec (.of k)) := ⟨C.obj.p⟩
  have : IsProper (Xbar ↘ Spec (.of k)) := show IsProper C.obj.p from inferInstance
  have : IsSeparated (Xbar ↘ Spec (.of k)) := inferInstance
  have : QuasiCompact (Xbar ↘ Spec (.of k)) := inferInstance
  have : LocallyOfFiniteType (Xbar ↘ Spec (.of k)) := inferInstance
  let I : Xbar.IdealSheafData := C.obj.boundaryIdealSheaf
  have hI : Dense (I.support.compl : Set Xbar) := by
    have heq : (I.support.compl : Set Xbar) = Set.range C.obj.j := by
      change (I.support : Set Xbar)ᶜ = Set.range C.obj.j
      rw [C.obj.support_boundaryIdealSheaf, C.obj.coe_boundaryCloseds, compl_compl]
    rw [heq]
    exact C.obj.j.denseRange
  obtain ⟨Y, _, f, _, hf_log, hY_sm⟩ := exists_isLogResolution_of_charZero k Xbar I hI
  have hY_prop : IsProper (Y ↘ Spec (.of k)) := by
    rw [← CategoryTheory.comp_over (f := f)]
    infer_instance
  have hU_sub : (C.obj.j.opensRange : Set Xbar) ⊆ Xbar.regularLocus ∩ (I.support : Set Xbar)ᶜ := by
    rintro _ ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · have hst := (isRegularLocalRing_stalk_iff_of_isOpenImmersion C.obj.j x).mpr
        (hregX.isRegularLocalRing_stalk x)
      exact Scheme.mem_regularLocus.mpr hst
    · rw [C.obj.support_boundaryIdealSheaf, C.obj.coe_boundaryCloseds, compl_compl]
      exact ⟨x, rfl⟩
  have : IsIso (f ∣_ C.obj.j.opensRange) :=
    hf_log.isIso_morphismRestrict_of_subset_regularLocus_diff_support C.obj.j.opensRange hU_sub
  let j : X ⟶ Y :=
    (IsOpenImmersion.isoOfRangeEq C.obj.j C.obj.j.opensRange.ι (by simp)).hom ≫
      inv (f ∣_ C.obj.j.opensRange) ≫ (f ⁻¹ᵁ C.obj.j.opensRange).ι
  have hj_f : j ≫ f = C.obj.j := by
    dsimp only [j]
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      IsOpenImmersion.isoOfRangeEq_hom_fac]
  have : j.IsOver (Spec (.of k)) := ⟨by
    rw [← CategoryTheory.comp_over (f := f), ← Category.assoc, hj_f]
    exact C.obj.obj.ι_π⟩
  have hj_open : IsOpenImmersion j := inferInstance
  have hj_qc : QuasiCompact j := by
    have hqcU : QuasiCompact C.obj.j.opensRange.ι := by
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac C.obj.j C.obj.j.opensRange.ι (by simp)]
      infer_instance
    have hqcW : QuasiCompact (f ⁻¹ᵁ C.obj.j.opensRange).ι :=
      MorphismProperty.of_isPullback (P := @QuasiCompact)
        (isPullback_morphismRestrict f C.obj.j.opensRange) hqcU
    infer_instance
  have hrange_j : Set.range j = f ⁻¹' Set.range C.obj.j := by
    let iso : X ≅ (f ⁻¹ᵁ C.obj.j.opensRange).toScheme :=
      IsOpenImmersion.isoOfRangeEq C.obj.j C.obj.j.opensRange.ι (by simp) ≪≫
        (asIso (f ∣_ C.obj.j.opensRange)).symm
    have hfac : j = iso.hom ≫ (f ⁻¹ᵁ C.obj.j.opensRange).ι := by simp [j, iso]
    have hsurj : Function.Surjective iso.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.forgetToTop.map iso.hom)).2
    rw [hfac, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.range_eq,
      Set.image_univ, Scheme.Opens.range_ι]
    rfl
  have hdense_j : Dense (Set.range j) := by
    rw [hrange_j]
    have hU_dense : Dense (C.obj.j.opensRange : Set Xbar) := by
      change Dense (Set.range C.obj.j)
      exact C.obj.j.denseRange
    exact (IsModification.toIsBirational (f := f)).dense_preimage (W := C.obj.j.opensRange) hU_dense
  let D : Y.IdealSheafData := (I.comap f).radical
  have hD_supp : (D.support : Set Y) = (Set.range j)ᶜ := by
    dsimp only [D, I]
    rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap,
      Closeds.coe_preimage, C.obj.support_boundaryIdealSheaf, C.obj.coe_boundaryCloseds,
      Set.preimage_compl, hrange_j]
  exact ⟨Y, inferInstance, j, inferInstance, D, hY_prop, hY_sm, hj_open, hj_qc, hdense_j,
    hf_log.isNormalCrossings_radical_comap, hD_supp⟩

/-- **Smooth Proper Compactification with SNC Boundary for Quasi-Affine Varieties**: every smooth
quasi-affine `k`-scheme `X` over a field `k` of characteristic zero embeds as a dense quasi-compact
open subscheme `j : X ⟶ Y` of a proper smooth `k`-scheme `Y` whose boundary `(Set.range j)ᶜ` is cut
out by a simple normal crossings divisor `D` on `Y` over `k`. -/
@[megatheorem_corollary]
theorem exists_smooth_compactification_sncBoundary_of_isQuasiAffine (k : Type u) [Field k]
    [CharZero k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
    [X.IsQuasiAffine] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (j : X ⟶ Y) (_ : j.IsOver (Spec (.of k)))
      (D : Y.IdealSheafData),
      IsProper (Y ↘ Spec (.of k)) ∧ Smooth (Y ↘ Spec (.of k)) ∧
        IsOpenImmersion j ∧ QuasiCompact j ∧ Dense (Set.range j) ∧
        D.IsNormalCrossings k ∧ (D.support : Set Y) = (Set.range j)ᶜ := by
  obtain ⟨C, -⟩ := exists_isProjectiveOver_denseCompactification_of_isQuasiAffine (X ↘ Spec (.of k))
  exact exists_smooth_compactification_sncBoundary_of_denseCompactification k C

end SmoothCompactifications

end AlgebraicGeometry
