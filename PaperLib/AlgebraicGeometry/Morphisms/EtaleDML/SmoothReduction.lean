module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import PaperLib.AlgebraicGeometry.Endomorphism.DynamicalMordellLang

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.OpenImmersion
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.RingTheory.RegularLocalRing.Smooth
import TauCeti.RingTheory.Smooth.Field

/-!
# Reduction of the Étale Dynamical Mordell–Lang Theorem to Smooth Schemes

This module proves the Noetherian stratification reduction of Bell–Ghioca–Tucker (2010),
reducing the Dynamical Mordell–Lang property for an étale endomorphism `f : X ⟶ X` of a
finite-type `ℂ`-scheme `X` to the case where `X` is smooth over `ℂ`.

## Main results

* `PaperLib.EtaleDML.hasDMLProperty_of_smooth_case`: if every étale `ℂ`-endomorphism of a smooth
  finite-type `ℂ`-scheme satisfies `HasDMLProperty ℂ`, then every étale `ℂ`-endomorphism of a
  finite-type `ℂ`-scheme satisfies `HasDMLProperty ℂ`.

## Strategy

1. For any closed subset `Z ⊆ X` with `f ⁻¹' Z = Z`, the restriction `g : Y ⟶ Y` of `f` to
   the reduced induced closed subscheme `Y = (vanishingIdeal Z).subscheme` is étale: the pullback
   `P = pullback f ι` is smooth over the reduced scheme `Y`, hence reduced, so `pullback.fst f ι`
   factors through `ι`, giving an isomorphism `Y ≅ P` under which `g` corresponds to the base
   change `pullback.snd f ι`.
2. For any finite-type `ℂ`-scheme `Y` with an étale `ℂ`-endomorphism `g : Y ⟶ Y`, a point `y`
   lies in the smooth locus of `Y ↘ Spec ℂ` iff the local ring `𝒪_{Y, y}` is regular,
   and étale morphisms preserve and reflect regularity of stalks. Hence the smooth locus `U`
   satisfies `g ⁻¹' U = U`, and `g` restricts to an étale endomorphism `gU : U ⟶ U` of the
   smooth finite-type `ℂ`-scheme `U`.
3. By Noetherian induction on `Z : Closeds X` with `f ⁻¹' Z = Z`, any `ℂ`-point `y` of `Y`
   either lies in `U` (so its entire forward orbit stays in `U`, handled by the smooth hypothesis)
   or lies in `Uᶜ` (so its entire forward orbit stays in the strictly smaller invariant closed
   subset `Z' = ι '' Uᶜ < Z`, handled by the induction hypothesis).

## References

* J. P. Bell, D. Ghioca, and T. J. Tucker, *The dynamical Mordell-Lang problem for étale maps*,
  *Amer. J. Math.* **132** (2010), no. 6, 1655–1675, Section 3, `doi:10.1353/ajm.2010.a404144`.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

namespace PaperLib.EtaleDML

/-! ### 1. Restriction of étale endomorphisms to completely invariant closed subsets -/

private lemma iterateHom_comm {X Y : Scheme.{0}} {f : X ⟶ X} {g : Y ⟶ Y} {h : Y ⟶ X}
    (hc : g ≫ h = h ≫ f) (n : ℕ) : g.iterateHom n ≫ h = h ≫ f.iterateHom n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Scheme.Hom.iterateHom_succ, Scheme.Hom.iterateHom_succ, Category.assoc, hc,
      ← Category.assoc, ih, Category.assoc]

/-- Given an étale `ℂ`-endomorphism `f : X ⟶ X` and a closed subset `Z : Closeds X` with
`f ⁻¹' Z = Z`, `f` restricts to an étale `ℂ`-endomorphism `g` on the reduced induced closed
subscheme `Y = (vanishingIdeal Z).subscheme` satisfying `g ≫ ι = ι ≫ f`. -/
private lemma exists_etale_restrict_closed {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (f : X ⟶ X) [f.IsOver (Spec (.of ℂ))] [Etale f]
    (Z : Closeds X) (hZ : f ⁻¹' (Z : Set X) = (Z : Set X)) :
    let I := Scheme.IdealSheafData.vanishingIdeal Z
    let Y := I.subscheme
    let ι : Y ⟶ X := I.subschemeι
    ∃ g : Y ⟶ Y, g ≫ ι = ι ≫ f ∧ g.IsOver (Spec (.of ℂ)) ∧ Etale g := by
  intro I Y ι
  have hrange_ι : Set.range ι = (Z : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hker_ι : ι.ker = I := Scheme.IdealSheafData.ker_subschemeι I
  have hsub_if : Set.range (ι ≫ f) ⊆ (Z : Set X) := by
    rintro _ ⟨y, rfl⟩
    have hyZ : ι y ∈ (Z : Set X) := hrange_ι ▸ ⟨y, rfl⟩
    rw [← hZ] at hyZ
    simpa [Scheme.Hom.comp_apply] using hyZ
  have hle_if : ι.ker ≤ (ι ≫ f).ker := by
    rw [hker_ι]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset (ι ≫ f) hsub_if
  let g : Y ⟶ Y := IsClosedImmersion.lift ι (ι ≫ f) hle_if
  have hg_fac : g ≫ ι = ι ≫ f := IsClosedImmersion.lift_fac ι (ι ≫ f) hle_if
  have hg_over : g.IsOver (Spec (.of ℂ)) := by
    refine ⟨?_⟩
    have hι_over : ι ≫ (X ↘ Spec (.of ℂ)) = (Y ↘ Spec (.of ℂ)) :=
      comp_over ι (Spec (.of ℂ))
    rw [← hι_over, ← Category.assoc, hg_fac, Category.assoc, comp_over f (Spec (.of ℂ))]
  -- Show `g` is étale by identifying `Y` with the pullback `P = pullback f ι`.
  let P : Scheme.{0} := pullback f ι
  let p₁ : P ⟶ X := pullback.fst f ι
  let p₂ : P ⟶ Y := pullback.snd f ι
  have hp₂_et : Etale p₂ := inferInstance
  have hP_red : IsReduced P := p₂.isReduced_of_smooth
  have hsub_p1 : Set.range p₁ ⊆ (Z : Set X) := by
    rintro _ ⟨w, rfl⟩
    rw [← hZ, Set.mem_preimage]
    have hcond : p₁ ≫ f = p₂ ≫ ι := pullback.condition
    have hpt : f (p₁ w) = ι (p₂ w) := by
      simpa [Scheme.Hom.comp_apply] using congrArg (fun h : P ⟶ X ↦ h w) hcond
    rw [hpt, ← hrange_ι]
    exact ⟨p₂ w, rfl⟩
  have hle_p1 : ι.ker ≤ p₁.ker := by
    rw [hker_ι]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset p₁ hsub_p1
  let v : P ⟶ Y := IsClosedImmersion.lift ι p₁ hle_p1
  have hv_fac : v ≫ ι = p₁ := IsClosedImmersion.lift_fac ι p₁ hle_p1
  let u : Y ⟶ P := pullback.lift ι g hg_fac.symm
  have hu_fst : u ≫ p₁ = ι := pullback.lift_fst ι g hg_fac.symm
  have hu_snd : u ≫ p₂ = g := pullback.lift_snd ι g hg_fac.symm
  have huv : u ≫ v = 𝟙 Y := by
    rw [← cancel_mono ι, Category.assoc, hv_fac, hu_fst, Category.id_comp]
  have hvu : v ≫ u = 𝟙 P := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hu_fst, hv_fac, Category.id_comp]
    · rw [← cancel_mono ι, Category.assoc, Category.assoc, ← Category.assoc u,
        show u ≫ pullback.snd f ι = g from hu_snd, hg_fac, ← Category.assoc, hv_fac,
        pullback.condition, Category.id_comp]
  have hu_iso : IsIso u := ⟨⟨v, huv, hvu⟩⟩
  have hg_et : Etale g := by
    rw [← hu_snd]
    infer_instance
  exact ⟨g, hg_fac, hg_over, hg_et⟩

/-! ### 2. Invariance of the smooth locus under étale endomorphisms -/

/-- Over `ℂ`, a point of a scheme locally of finite type lies in the smooth locus if and only if
its local ring is regular. -/
private lemma mem_smoothLocus_iff_isRegularLocalRing {Y : Scheme.{0}} [Y.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] (y : Y) :
    y ∈ (Y ↘ Spec (.of ℂ)).smoothLocus ↔ IsRegularLocalRing (Y.presheaf.stalk y) := by
  let π : Y ⟶ Spec (.of ℂ) := Y ↘ Spec (.of ℂ)
  have : LocallyOfFinitePresentation π := inferInstance
  constructor
  · intro hy
    let U : Y.Opens := π.smoothLocus
    have : Smooth (U.ι ≫ π) := Scheme.Hom.smooth_smoothLocus_ι_comp π
    have hregU : IsRegularLocalRing (U.toScheme.presheaf.stalk ⟨y, hy⟩) :=
      TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (U.ι ≫ π) ⟨y, hy⟩
    exact (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion U.ι
      ⟨y, hy⟩).mpr hregU
  · intro hreg
    obtain ⟨W, hW, hyW, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
    rw [π.mem_smoothLocus_iff_isSmoothAt (U := ⟨W, hW⟩) hyW]
    let φ := (Scheme.ΓSpecIso (.of ℂ)).inv ≫ π.appLE ⊤ W le_top
    let _ : Algebra ℂ Γ(Y, W) := φ.hom.toAlgebra
    have : Algebra.FiniteType ℂ Γ(Y, W) := π.finiteType_ΓSpecIso_inv_comp_appLE hW
    let q := (hW.primeIdealOf ⟨y, hyW⟩).asIdeal
    let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hyW⟩
    have := hW.isLocalization_stalk ⟨y, hyW⟩
    have : IsRegularLocalRing (Localization.AtPrime q) :=
      IsRegularLocalRing.of_ringEquiv
        (IsLocalization.algEquiv q.primeCompl (Y.presheaf.stalk y)
          (Localization.AtPrime q)).toRingEquiv
    exact TauCeti.formallySmooth_of_isRegularLocalRing

/-- An étale `ℂ`-endomorphism `g : Y ⟶ Y` of a locally-of-finite-type `ℂ`-scheme preserves
and reflects membership in the smooth locus of `Y ↘ Spec ℂ`. -/
private lemma preimage_smoothLocus_eq_of_etale {Y : Scheme.{0}} [Y.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] (g : Y ⟶ Y) [Etale g] :
    g ⁻¹' ((Y ↘ Spec (.of ℂ)).smoothLocus : Set Y) =
      ((Y ↘ Spec (.of ℂ)).smoothLocus : Set Y) := by
  ext y
  rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe,
    mem_smoothLocus_iff_isRegularLocalRing (g y),
    mem_smoothLocus_iff_isRegularLocalRing y]
  exact g.isRegularLocalRing_stalk_iff_of_flat_of_formallyUnramified y

/-! ### 3. Main reduction theorem via Noetherian induction -/

/-- **Reduction of étale Dynamical Mordell–Lang to smooth schemes**: if every étale
`ℂ`-endomorphism of a smooth finite-type `ℂ`-scheme satisfies `HasDMLProperty ℂ`, then every
étale `ℂ`-endomorphism of any finite-type `ℂ`-scheme satisfies `HasDMLProperty ℂ`. -/
theorem hasDMLProperty_of_smooth_case
    (hsmooth : ∀ (U : Scheme.{0}) [U.Over (Spec (.of ℂ))]
      [LocallyOfFiniteType (U ↘ Spec (.of ℂ))] [QuasiCompact (U ↘ Spec (.of ℂ))]
      [Smooth (U ↘ Spec (.of ℂ))] (g : U ⟶ U) [g.IsOver (Spec (.of ℂ))] [Etale g],
      g.HasDMLProperty ℂ)
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [QuasiCompact (X ↘ Spec (.of ℂ))]
    (f : X ⟶ X) [f.IsOver (Spec (.of ℂ))] [Etale f] :
    f.HasDMLProperty ℂ := by
  have hX_locNoeth : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have hX_compact : CompactSpace X := by
    have : QuasiCompact (X ↘ Spec (.of ℂ)) := inferInstance
    rw [← isCompact_univ_iff]
    simpa using QuasiCompact.isCompact_preimage (f := X ↘ Spec (.of ℂ)) Set.univ
      isOpen_univ isCompact_univ
  have hX_noeth : IsNoetherian X := ⟨⟩
  have hX_noethSpace : NoetherianSpace X := inferInstance
  -- Prove by well-founded induction on `Z : Closeds X` that if `f ⁻¹' Z = Z`, then the
  -- restriction of `f` to `Y = (vanishingIdeal Z).subscheme` has `HasDMLProperty ℂ`.
  have hind : ∀ Z : Closeds X, f ⁻¹' (Z : Set X) = (Z : Set X) →
      ∀ (g : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ⟶
        (Scheme.IdealSheafData.vanishingIdeal Z).subscheme)
        [g.IsOver (Spec (.of ℂ))] [Etale g],
        g ≫ (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι =
          (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι ≫ f →
        g.HasDMLProperty ℂ := by
    intro Z
    induction Z using WellFoundedLT.induction with
    | ind Z ih =>
      intro hZ g _ _ hg_fac
      let I := Scheme.IdealSheafData.vanishingIdeal Z
      let Y := I.subscheme
      let ι : Y ⟶ X := I.subschemeι
      have hY_lft : LocallyOfFiniteType (Y ↘ Spec (.of ℂ)) := by
        have hι_over : ι ≫ (X ↘ Spec (.of ℂ)) = (Y ↘ Spec (.of ℂ)) :=
          comp_over ι (Spec (.of ℂ))
        rw [← hι_over]
        exact MorphismProperty.comp_mem _ ι (X ↘ Spec (.of ℂ)) inferInstance inferInstance
      have hY_qc : QuasiCompact (Y ↘ Spec (.of ℂ)) := by
        have hι_over : ι ≫ (X ↘ Spec (.of ℂ)) = (Y ↘ Spec (.of ℂ)) :=
          comp_over ι (Spec (.of ℂ))
        rw [← hι_over]
        exact MorphismProperty.comp_mem _ ι (X ↘ Spec (.of ℂ)) inferInstance inferInstance
      have hY_noeth : IsNoetherian Y := by
        have : IsLocallyNoetherian Y :=
          LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of ℂ))
        have : CompactSpace Y := by
          rw [← isCompact_univ_iff]
          simpa using QuasiCompact.isCompact_preimage (f := Y ↘ Spec (.of ℂ)) Set.univ
            isOpen_univ isCompact_univ
        exact ⟨⟩
      rw [Scheme.Hom.hasDMLProperty_iff_isClosed]
      intro y W hW
      let c : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
      let y₀ : Y := y.hom c
      let π : Y ⟶ Spec (.of ℂ) := Y ↘ Spec (.of ℂ)
      let U : Y.Opens := π.smoothLocus
      have hU_inv : g ⁻¹' (U : Set Y) = (U : Set Y) :=
        preimage_smoothLocus_eq_of_etale g
      by_cases hyU : y₀ ∈ (U : Set Y)
      · -- Case 1: `y₀` lies in the smooth locus `U`, so its entire orbit stays in `U`.
        have hU_over : U.ι ≫ π = (U.toScheme ↘ Spec (.of ℂ)) :=
          comp_over U.ι (Spec (.of ℂ))
        have hU_sm : Smooth (U.toScheme ↘ Spec (.of ℂ)) := by
          rw [← hU_over]
          exact Scheme.Hom.smooth_smoothLocus_ι_comp π
        have hU_lft : LocallyOfFiniteType (U.toScheme ↘ Spec (.of ℂ)) := inferInstance
        have hU_qc : QuasiCompact (U.toScheme ↘ Spec (.of ℂ)) := by
          have hcompU : IsCompact (U : Set Y) :=
            TopologicalSpace.NoetherianSpace.isCompact (U : Set Y)
          have : CompactSpace U.toScheme := by
            rw [← isCompact_univ_iff]
            exact U.ι.isOpenEmbedding.isCompact_iff.mpr (by
              rwa [Set.image_univ, Scheme.Opens.range_ι])
          infer_instance
        have hrange_Ug : Set.range (U.ι ≫ g) ⊆ Set.range U.ι := by
          rintro _ ⟨u, rfl⟩
          rw [Scheme.Opens.range_ι]
          have hu : U.ι u ∈ (U : Set Y) := u.2
          rw [← hU_inv] at hu
          simpa [Scheme.Hom.comp_apply] using hu
        let gU : U.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (U.ι ≫ g) hrange_Ug
        have hgU_fac : gU ≫ U.ι = U.ι ≫ g :=
          IsOpenImmersion.lift_fac U.ι (U.ι ≫ g) hrange_Ug
        have hgU_over : gU.IsOver (Spec (.of ℂ)) := by
          refine ⟨?_⟩
          rw [← hU_over, ← Category.assoc, hgU_fac, Category.assoc,
            comp_over g (Spec (.of ℂ))]
        have hgU_et : Etale gU := by
          have hcomp : Etale (gU ≫ U.ι) := by
            rw [hgU_fac]
            infer_instance
          exact Etale.of_comp gU U.ι
        have hrange_y : Set.range y.hom ⊆ Set.range U.ι := by
          rintro _ ⟨t, rfl⟩
          rw [Scheme.Opens.range_ι]
          have ht : t = c := Subsingleton.elim t c
          rwa [ht]
        let yU_hom : Spec (.of ℂ) ⟶ U.toScheme := IsOpenImmersion.lift U.ι y.hom hrange_y
        have hyU_fac : yU_hom ≫ U.ι = y.hom := IsOpenImmersion.lift_fac U.ι y.hom hrange_y
        let yU : (U.toScheme ↘ Spec (.of ℂ)).RationalPoint ℂ :=
          ⟨yU_hom, by
            rw [← hU_over, ← Category.assoc, hyU_fac]
            exact y.property⟩
        have hDML_U := (Scheme.Hom.hasDMLProperty_iff_isClosed ℂ gU).mp
          (hsmooth U.toScheme gU) yU (U.ι ⁻¹' W) (hW.preimage U.ι.continuous)
        have hset : {n : ℕ | g.iterateHom n y₀ ∈ W} =
            {n : ℕ | gU.iterateHom n (yU.hom c) ∈ U.ι ⁻¹' W} := by
          ext n
          simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          have hcomm := iterateHom_comm hgU_fac n
          have hpt : U.ι (gU.iterateHom n (yU.hom c)) = g.iterateHom n y₀ := by
            have h1 := congrArg (fun h : Spec (.of ℂ) ⟶ Y ↦ h c)
              (show (yU.hom ≫ gU.iterateHom n) ≫ U.ι = y.hom ≫ g.iterateHom n by
                rw [Category.assoc, hcomm, ← Category.assoc]
                exact congrArg (· ≫ g.iterateHom n) hyU_fac)
            simpa [Scheme.Hom.comp_apply, y₀] using h1
          rw [hpt]
        rwa [hset]
      · -- Case 2: `y₀ ∉ U`, so its orbit stays in `Z' = ι '' Uᶜ < Z`.
        have hrange_ι : Set.range ι = (Z : Set X) := by
          rw [Scheme.IdealSheafData.range_subschemeι,
            Scheme.IdealSheafData.coe_support_vanishingIdeal]
        let Z' : Closeds X :=
          ⟨ι '' (U : Set Y)ᶜ, ι.isClosedEmbedding.isClosedMap _ U.isOpen.isClosed_compl⟩
        have hZ'_le : Z' ≤ Z := by
          intro x hx
          rcases hx with ⟨w, -, rfl⟩
          change ι w ∈ (Z : Set X)
          rw [← hrange_ι]
          exact ⟨w, rfl⟩
        have hZ'_lt : Z' < Z := by
          refine lt_of_le_of_ne hZ'_le ?_
          intro heq
          have : Nonempty Y := ⟨y₀⟩
          have hdense : Dense (U : Set Y) := π.dense_smoothLocus_of_perfectField
          obtain ⟨u, hu⟩ := hdense.nonempty
          have hmem : ι u ∈ (Z' : Set X) := by
            rw [heq, ← hrange_ι]
            exact ⟨u, rfl⟩
          rcases hmem with ⟨w, hw, hwu⟩
          have heq_uw : w = u := ι.isClosedEmbedding.injective hwu
          exact hw (heq_uw ▸ hu)
        have hZ'_inv : f ⁻¹' (Z' : Set X) = (Z' : Set X) := by
          ext x
          constructor
          · intro hx
            have hfxZ : f x ∈ (Z : Set X) := hZ'_le hx
            have hxZ : x ∈ (Z : Set X) := by rwa [← hZ]
            obtain ⟨w, rfl⟩ : x ∈ Set.range ι := hrange_ι.symm ▸ hxZ
            rcases hx with ⟨w', hw', hww'⟩
            have hgf : ι (g w) = f (ι w) := by
              simpa [Scheme.Hom.comp_apply] using congrArg (fun h : Y ⟶ X ↦ h w) hg_fac
            have heq_w : w' = g w := ι.isClosedEmbedding.injective (hww'.trans hgf.symm)
            have hgw_not : g w ∉ (U : Set Y) := heq_w ▸ hw'
            have hw_not : w ∉ (U : Set Y) := by
              intro hwU
              rw [← hU_inv] at hwU
              exact hgw_not hwU
            exact ⟨w, hw_not, rfl⟩
          · rintro ⟨w, hw, rfl⟩
            have hgw_not : g w ∉ (U : Set Y) := by
              intro hgwU
              have : w ∈ g ⁻¹' (U : Set Y) := hgwU
              rw [hU_inv] at this
              exact hw this
            have hgf : f (ι w) = ι (g w) := by
              simpa [Scheme.Hom.comp_apply] using congrArg (fun h : Y ⟶ X ↦ h w) hg_fac.symm
            rw [Set.mem_preimage, hgf]
            exact ⟨g w, hgw_not, rfl⟩
        obtain ⟨g', hg'_fac, hg'_over, hg'_et⟩ := exists_etale_restrict_closed f Z' hZ'_inv
        have hDML_Z' := ih Z' hZ'_lt hZ'_inv g' hg'_fac
        let I' := Scheme.IdealSheafData.vanishingIdeal Z'
        let Y' := I'.subscheme
        let ι' : Y' ⟶ X := I'.subschemeι
        have hrange_y' : Set.range (y.hom ≫ ι) ⊆ (Z' : Set X) := by
          rintro _ ⟨t, rfl⟩
          have ht : t = c := Subsingleton.elim t c
          rw [ht, Scheme.Hom.comp_apply]
          exact ⟨y₀, hyU, rfl⟩
        have hle_y' : ι'.ker ≤ (y.hom ≫ ι).ker := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset (y.hom ≫ ι) hrange_y'
        let y'_hom : Spec (.of ℂ) ⟶ Y' := IsClosedImmersion.lift ι' (y.hom ≫ ι) hle_y'
        have hy'_fac : y'_hom ≫ ι' = y.hom ≫ ι :=
          IsClosedImmersion.lift_fac ι' (y.hom ≫ ι) hle_y'
        let y' : (Y' ↘ Spec (.of ℂ)).RationalPoint ℂ :=
          ⟨y'_hom, by
            have hι'_over : ι' ≫ (X ↘ Spec (.of ℂ)) = (Y' ↘ Spec (.of ℂ)) :=
              comp_over ι' (Spec (.of ℂ))
            have hι_over : ι ≫ (X ↘ Spec (.of ℂ)) = (Y ↘ Spec (.of ℂ)) :=
              comp_over ι (Spec (.of ℂ))
            rw [← hι'_over, ← Category.assoc, hy'_fac, Category.assoc, hι_over]
            exact y.property⟩
        have hW'_closed : IsClosed (ι' ⁻¹' (ι '' W)) :=
          (ι.isClosedEmbedding.isClosedMap W hW).preimage ι'.continuous
        have hDML_res := (Scheme.Hom.hasDMLProperty_iff_isClosed ℂ g').mp
          hDML_Z' y' (ι' ⁻¹' (ι '' W)) hW'_closed
        have hset : {n : ℕ | g.iterateHom n y₀ ∈ W} =
            {n : ℕ | g'.iterateHom n (y'.hom c) ∈ ι' ⁻¹' (ι '' W)} := by
          ext n
          simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          have hcomm1 := iterateHom_comm hg_fac n
          have hcomm2 := iterateHom_comm hg'_fac n
          have hpt : ι' (g'.iterateHom n (y'.hom c)) = ι (g.iterateHom n y₀) := by
            have h1 := congrArg (fun h : Spec (.of ℂ) ⟶ X ↦ h c)
              (show (y'.hom ≫ g'.iterateHom n) ≫ ι' = (y.hom ≫ g.iterateHom n) ≫ ι by
                rw [Category.assoc, hcomm2, ← Category.assoc]
                have hy'eq : y'.hom ≫ ι' = y.hom ≫ ι := hy'_fac
                rw [hy'eq, Category.assoc, ← hcomm1, ← Category.assoc])
            simpa [Scheme.Hom.comp_apply, y₀] using h1
          rw [hpt]
          exact ⟨fun h ↦ ⟨_, h, rfl⟩, by
            rintro ⟨w, hw, heq⟩
            exact (ι.isClosedEmbedding.injective heq) ▸ hw⟩
        rwa [hset]
  -- Apply the induction theorem to `Z = ⊤ : Closeds X`.
  have htop_inv : f ⁻¹' ((⊤ : Closeds X) : Set X) = ((⊤ : Closeds X) : Set X) := by simp
  obtain ⟨g, hg_fac, hg_over, hg_et⟩ := exists_etale_restrict_closed f ⊤ htop_inv
  have hDML_top := hind ⊤ htop_inv g hg_fac
  let I := Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds X)
  let Y := I.subscheme
  let ι : Y ⟶ X := I.subschemeι
  rw [Scheme.Hom.hasDMLProperty_iff_isClosed]
  intro x W hW
  let c : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  have hle_x : ι.ker ≤ x.hom.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset x.hom (by simp)
  let y_hom : Spec (.of ℂ) ⟶ Y := IsClosedImmersion.lift ι x.hom hle_x
  have hy_fac : y_hom ≫ ι = x.hom := IsClosedImmersion.lift_fac ι x.hom hle_x
  let y : (Y ↘ Spec (.of ℂ)).RationalPoint ℂ :=
    ⟨y_hom, by
      have hι_over : ι ≫ (X ↘ Spec (.of ℂ)) = (Y ↘ Spec (.of ℂ)) :=
        comp_over ι (Spec (.of ℂ))
      rw [← hι_over, ← Category.assoc, hy_fac]
      exact x.property⟩
  have hDML_y := (Scheme.Hom.hasDMLProperty_iff_isClosed ℂ g).mp hDML_top y (ι ⁻¹' W)
    (hW.preimage ι.continuous)
  have hset : {n : ℕ | f.iterateHom n (x.hom c) ∈ W} =
      {n : ℕ | g.iterateHom n (y.hom c) ∈ ι ⁻¹' W} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hcomm := iterateHom_comm hg_fac n
    have hpt : ι (g.iterateHom n (y.hom c)) = f.iterateHom n (x.hom c) := by
      have h1 := congrArg (fun h : Spec (.of ℂ) ⟶ X ↦ h c)
        (show (y.hom ≫ g.iterateHom n) ≫ ι = x.hom ≫ f.iterateHom n by
          rw [Category.assoc, hcomm, ← Category.assoc]
          exact congrArg (· ≫ f.iterateHom n) hy_fac)
      simpa [Scheme.Hom.comp_apply] using h1
    rw [hpt]
  rwa [hset]

end PaperLib.EtaleDML
