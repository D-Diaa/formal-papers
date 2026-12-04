/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarGaga
public import PaperLib.AlgebraicGeometry.Cohomology.KollarLineSections
public import PaperLib.AlgebraicGeometry.Cohomology.KollarSubmanifold
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Sheaves.LocallySurjective
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.Topology.Sheaves.ClosedEmbedding

/-!
# Compactness, Flatness, Invertible-Sheaf GAGA, and Nonvanishing on Smooth Projective Varieties

This module proves the four core bridge results for smooth projective `ℂ`-schemes
`X : Scheme.{0}` of relative dimension `d` over `Spec ℂ`:

1. **Compactness, Hausdorffness, Kähler geometry, and `ℂ`-points**:
   `compactSpace_smoothAnalytification`, `t2Space_smoothAnalytification`,
   `exists_isKahler_smoothAnalytification`, and `nonempty_analytification_of_nonempty`.
2. **Stalk flatness and injectivity of `smoothAnalytificationComparison`**:
   `flat_stalkMap_smoothAnalytificationComparison` and
   `injective_stalkMap_smoothAnalytificationComparison`, deduced from the flat ambient stalk map of
   `projectiveSpaceComparison n` via `surjective_stalkMap_projectiveSubmanifoldLRSHom` and
   `ker_stalkMap_projectiveSubmanifoldLRSHom`.
3. **Closed-immersion Beck–Chevalley base change and Serre GAGA for invertible sheaves**:
   `isIso_projectiveSubmanifoldBaseChange_of_isInvertible`,
   `bijective_gagaComparison_of_isInvertible`, and
   `bijective_gagaComparison_of_isProjectiveOver_isInvertible`.
4. **Density and nonvanishing of analytified regular sections**:
   `exists_mem_analytifyGlobalSectionNpow_ne_zero`,
   `dense_nonvanishing_analytifyGlobalSectionNpow`,
   `exists_analytifyGlobalSectionNpow_ne_zero`, and `analytifyGlobalSectionNpow_ne_zero`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped ContDiff Manifold MonoidalCategory TauCeti.ComplexManifold

namespace AlgebraicGeometry.Kollar

noncomputable section

/-! ### 1. Compactness, Hausdorffness, Kähler form, and `ℂ`-points -/

section TopologyAndPoints

/-- The complex analytification `X.Analytification ℂ` of any projective `ℂ`-scheme `X` is compact.
-/
theorem compactSpace_smoothAnalytification (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [X.IsProjectiveOver ℂ] : CompactSpace (X.Analytification ℂ) := by
  obtain ⟨n, j, hjClosed, hjOver⟩ := exists_isClosedImmersion_projectiveSpace_of_isProjectiveOver X
  exact (isClosedEmbedding_projectiveSubmanifoldMap j).compactSpace

/-- The complex analytification `X.Analytification ℂ` of any projective `ℂ`-scheme `X` is
Hausdorff (`T2Space`). -/
theorem t2Space_smoothAnalytification (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [X.IsProjectiveOver ℂ] : T2Space (X.Analytification ℂ) := by
  obtain ⟨n, j, hjClosed, hjOver⟩ := exists_isClosedImmersion_projectiveSpace_of_isProjectiveOver X
  have hcl := isClosedEmbedding_projectiveSubmanifoldMap j
  exact T2Space.of_injective_continuous hcl.injective hcl.continuous

/-- Every smooth projective `ℂ`-scheme of relative dimension `d` admits a Kähler form on its
complex analytification `X.Analytification ℂ`, obtained by pulling back the Fubini–Study form along
a projective embedding. -/
theorem exists_isKahler_smoothAnalytification (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ] :
    ∃ η : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) (X.Analytification ℂ), η.IsKahler (Fin d → ℂ) := by
  obtain ⟨n, j, hjClosed, hjOver⟩ := exists_isClosedImmersion_projectiveSpace_of_isProjectiveOver X
  exact ⟨projectiveSubmanifoldKahlerForm X d j, isKahler_projectiveSubmanifoldKahlerForm X d j⟩

private lemma exists_algHom_complex_of_finiteType {R : Type} [CommRing R] [Nontrivial R]
    [Algebra ℂ R] (hft : Algebra.FiniteType ℂ R) : Nonempty (R →ₐ[ℂ] ℂ) := by
  obtain ⟨s, hs⟩ := hft
  let π : MvPolynomial s ℂ →ₐ[ℂ] R := MvPolynomial.aeval ((↑) : s → R)
  have hπ : Function.Surjective π := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, Subtype.range_coe_subtype]
    convert hs
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hsurj : Function.Surjective ((Ideal.Quotient.mk 𝔪).comp π.toRingHom) :=
    Ideal.Quotient.mk_surjective.comp hπ
  have halg : Algebra.IsAlgebraic ℂ (R ⧸ 𝔪) := by
    rw [Algebra.isAlgebraic_iff_isIntegral, ← algebraMap_isIntegral_iff]
    have hcomp : algebraMap ℂ (R ⧸ 𝔪) =
        ((Ideal.Quotient.mk 𝔪).comp π.toRingHom).comp MvPolynomial.C := by
      ext c
      change (Ideal.Quotient.mk 𝔪) (algebraMap ℂ R c) =
        (Ideal.Quotient.mk 𝔪) (MvPolynomial.aeval ((↑) : s → R) (MvPolynomial.C c))
      rw [MvPolynomial.aeval_C]
    rw [hcomp]
    exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing _ hsurj
  let φ : (R ⧸ 𝔪) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  exact ⟨φ.comp (Ideal.Quotient.mkₐ ℂ 𝔪)⟩

/-- Every nonempty projective `ℂ`-scheme has a `ℂ`-rational point in its analytification, by
Hilbert's Nullstellensatz. -/
theorem nonempty_analytification_of_nonempty (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [X.IsProjectiveOver ℂ] [Nonempty X] : Nonempty (X.Analytification ℂ) := by
  obtain ⟨n, j, hjClosed, hjOver⟩ := exists_isClosedImmersion_projectiveSpace_of_isProjectiveOver X
  obtain ⟨x⟩ := ‹Nonempty X›
  have hcov : j.base x ∈ ⨆ i : Fin (n + 1), projectiveSpaceBasicOpen ℂ n i := by
    have htop : (⨆ i : Fin (n + 1), projectiveSpaceBasicOpen ℂ n i) = ⊤ :=
      (botHomIdeal ℂ n).iSup_basicOpen_eq_top
    rw [htop]; trivial
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hcov
  let U : (projectiveSpace ℂ n).Opens := projectiveSpaceBasicOpen ℂ n i
  have hU_aff : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _
    ((botHomIdeal ℂ n).mk_X_mem_quotientGrading i) Nat.one_pos
  have _ : IsAffine U.toScheme := hU_aff
  let V : X.Opens := j ⁻¹ᵁ U
  have hV_aff : IsAffineOpen V := hU_aff.preimage j
  have _ : IsAffine V.toScheme := hV_aff
  let _ : Algebra ℂ Γ(V.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (V.toScheme ↘ Spec (.of ℂ)).appTop).hom.toAlgebra
  have hNontriv : Nontrivial Γ(V.toScheme, ⊤) := by
    have _ : IsLocalRing (V.toScheme.presheaf.stalk ⟨x, hxi⟩) := V.toScheme.isLocalRing ⟨x, hxi⟩
    exact RingHom.domain_nontrivial (V.toScheme.presheaf.germ ⊤ ⟨x, hxi⟩ trivial).hom
  let fSpec : V.toScheme ⟶ Spec (.of (MvPolynomial (Fin n) ℂ)) :=
    (j ∣_ U) ≫ (kollarChartIso n i).hom
  have hfOver : fSpec ≫ (Spec (.of (MvPolynomial (Fin n) ℂ)) ↘ Spec (.of ℂ)) =
      (V.toScheme ↘ Spec (.of ℂ)) := by
    dsimp only [fSpec]
    rw [Category.assoc, comp_over (kollarChartIso n i).hom (Spec (.of ℂ))]
    change (j ∣_ U) ≫ U.ι ≫ (projectiveSpace ℂ n ↘ Spec (.of ℂ)) = V.ι ≫ (X ↘ Spec (.of ℂ))
    rw [morphismRestrict_ι_assoc, comp_over j (Spec (.of ℂ))]
  let gHom : MvPolynomial (Fin n) ℂ →+* Γ(V.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv ≫ fSpec.appTop).hom
  have hgAlg : ∀ c : ℂ, gHom (MvPolynomial.C c) = algebraMap ℂ Γ(V.toScheme, ⊤) c := fun c ↦ by
    have hSpec : Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) =
        (Spec (.of (MvPolynomial (Fin n) ℂ)) ↘ Spec (.of ℂ)) := by rw [specOverSpec_over]
    have hcomp : CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) ≫
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv ≫ fSpec.appTop =
        (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (V.toScheme ↘ Spec (.of ℂ)).appTop := by
      calc CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) ≫
            (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv ≫ fSpec.appTop
          = (Scheme.ΓSpecIso (.of ℂ)).inv ≫
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ)))).appTop ≫
              fSpec.appTop := by
            rw [Scheme.ΓSpecIso_inv_naturality_assoc]
        _ = (Scheme.ΓSpecIso (.of ℂ)).inv ≫
              (fSpec ≫
                Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ)))).appTop := by
            rw [Scheme.Hom.comp_appTop fSpec]
        _ = (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (V.toScheme ↘ Spec (.of ℂ)).appTop := by
            rw [hSpec, hfOver]
    exact ConcreteCategory.congr_hom hcomp c
  have hgSurj : Function.Surjective gHom := by
    have h1 : Function.Surjective ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv).hom :=
      (ConcreteCategory.bijective_of_isIso _).2
    have h2 : Function.Surjective ((kollarChartIso n i).hom.appTop).hom := by
      have _ : IsIso ((kollarChartIso n i).hom.appTop) :=
        (Scheme.Γ.mapIso (kollarChartIso n i).op).isIso_hom
      exact (ConcreteCategory.bijective_of_isIso _).2
    have h3 : Function.Surjective (j ∣_ U).appTop.hom := by
      have _ : IsClosedImmersion (j ∣_ U) := inferInstance
      exact (j ∣_ U).app_surjective ⊤ (isAffineOpen_top U.toScheme)
    have hcomp : gHom = (j ∣_ U).appTop.hom.comp
        (((kollarChartIso n i).hom.appTop).hom.comp
          ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv).hom) := by
      dsimp only [gHom, fSpec]
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, CommRingCat.hom_comp]
      rfl
    rw [hcomp]
    exact h3.comp (h2.comp h1)
  have hft : Algebra.FiniteType ℂ Γ(V.toScheme, ⊤) :=
    Algebra.FiniteType.of_surjective ⟨gHom, hgAlg⟩ hgSurj
  obtain ⟨φ⟩ := exists_algHom_complex_of_finiteType hft
  exact ⟨V.ι.analytificationMap ((Scheme.Analytification.evalTopAlgHomEquiv rfl).symm φ)⟩

end TopologyAndPoints

/-! ### 2. Flatness and injectivity of `smoothAnalytificationComparison` stalks -/

section StalkFlatness

private lemma isIso_stalkSpecializes_of_eq {X : TopCat.{0}} (P : X.Presheaf CommRingCat.{0})
    {x y : X} (h : x = y) : IsIso (P.stalkSpecializes (specializes_of_eq h)) := by
  subst h; rw [TopCat.Presheaf.stalkSpecializes_refl]; infer_instance

private lemma ringHom_flat_of_quotient_square {A A' B B' : Type*}
    [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
    (φ : A →+* B) (πA : A →+* A') (πB : B →+* B') (φ' : A' →+* B')
    (hflat : φ.Flat) (hcomm : πB.comp φ = φ'.comp πA)
    (hπA : Function.Surjective πA) (hπB : Function.Surjective πB)
    (hker : RingHom.ker πB = Ideal.map φ (RingHom.ker πA)) :
    φ'.Flat := by
  let I : Ideal A := RingHom.ker πA
  let _ : Algebra A B := φ.toAlgebra
  have _ : Module.Flat A B := hflat
  have _ : Module.Flat (A ⧸ I) (B ⧸ (I • (⊤ : Submodule A B))) := Module.Flat.quotient_smul_top I
  let eA : (A ⧸ I) ≃+* A' := RingHom.quotientKerEquivOfSurjective hπA
  let _ : Algebra (A ⧸ I) B' := (φ'.comp eA.toRingHom).toAlgebra
  have hmem_iff : ∀ b : B, b ∈ (I • (⊤ : Submodule A B)) ↔ πB b = 0 := fun b ↦ by
    have hsm : I • (⊤ : Submodule A B) = (Ideal.map φ I).restrictScalars A :=
      Ideal.smul_top_eq_map I
    rw [hsm]
    change b ∈ Ideal.map φ I ↔ πB b = 0
    rw [← hker, RingHom.mem_ker]
  let fwd : (B ⧸ (I • (⊤ : Submodule A B))) →ₗ[A ⧸ I] B' :=
    { toFun := Quotient.lift πB fun b₁ b₂ h ↦ by
        have h0 : πB (b₁ - b₂) = 0 :=
          (hmem_iff (b₁ - b₂)).mp ((Submodule.quotientRel_def (I • (⊤ : Submodule A B))).mp h)
        rwa [map_sub, sub_eq_zero] at h0
      map_add' := fun x y ↦ Quotient.inductionOn₂' x y fun b₁ b₂ ↦ map_add πB b₁ b₂
      map_smul' := fun r x ↦ Quotient.inductionOn₂' r x fun a b ↦ by
        change πB (φ a * b) = φ' (eA (Ideal.Quotient.mk I a)) * πB b
        rw [map_mul]
        have ha : πB (φ a) = φ' (πA a) := RingHom.congr_fun hcomm a
        rw [ha]; rfl }
  have hfwd_bij : Function.Bijective fwd := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂' x y (fun b₁ b₂ h ↦ ?_) hxy
      exact (Submodule.Quotient.eq (I • (⊤ : Submodule A B))).mpr
        ((hmem_iff (b₁ - b₂)).mpr (by rw [map_sub]; exact sub_eq_zero.mpr h))
    · intro y
      obtain ⟨b, rfl⟩ := hπB y
      exact ⟨Submodule.Quotient.mk b, rfl⟩
  let eB : (B ⧸ (I • (⊤ : Submodule A B))) ≃ₗ[A ⧸ I] B' := LinearEquiv.ofBijective fwd hfwd_bij
  have hFlatComp : (φ'.comp eA.toRingHom).Flat := Module.Flat.of_linearEquiv eB.symm
  have heq : φ' = (φ'.comp eA.toRingHom).comp eA.symm.toRingHom := by
    ext x; change φ' x = φ' (eA (eA.symm x)); rw [eA.apply_symm_apply]
  rw [heq]
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective eA.symm.bijective) hFlatComp

/-- Every stalk map of `smoothAnalytificationComparison X d` on a smooth projective `ℂ`-scheme `X`
is a flat ring homomorphism. -/
theorem flat_stalkMap_smoothAnalytificationComparison (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    (p : X.Analytification ℂ) :
    ((smoothAnalytificationComparison X d).stalkMap p).hom.Flat := by
  obtain ⟨n, j, hjClosed, hjOver⟩ := exists_isClosedImmersion_projectiveSpace_of_isProjectiveOver X
  let q := projectiveSubmanifoldMap j p
  let jAn := projectiveSubmanifoldLRSHom X d j
  let ι₁ := smoothAnalytificationComparison X d
  let ι₂ := projectiveSpaceComparison n
  have hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom :=
    projectiveSubmanifoldLRSHom_comp_projectiveSpaceComparison X d j
  have hbase_eq : ι₂.base q = j.base p.toScheme := by
    change (cpnToAnalytification n q).toScheme = j.base p.toScheme
    rw [cpnToAnalytification_projectiveSubmanifoldMap,
      Scheme.Analytification.toScheme_analytificationMap]
  let sp := (projectiveSpace ℂ n).presheaf.stalkSpecializes (specializes_of_eq hbase_eq)
  have hsp_iso : IsIso sp := isIso_stalkSpecializes_of_eq _ hbase_eq
  let φ : (projectiveSpace ℂ n).presheaf.stalk (j.base p.toScheme) →+*
      (holomorphicLocallyRingedSpace (Fin n → ℂ)
        (TauCeti.ComplexProjectiveSpace n)).presheaf.stalk q :=
    (sp ≫ ι₂.stalkMap q).hom
  have hφ_flat : φ.Flat :=
    RingHom.Flat.comp
      (RingHom.Flat.of_bijective ((ConcreteCategory.isIso_iff_bijective sp).mp hsp_iso))
      (flat_stalkMap_projectiveSpaceComparison n q)
  have hcomm : (jAn.stalkMap p).hom.comp φ =
      (ι₁.stalkMap p).hom.comp (j.stalkMap p.toScheme).hom := by
    have hst := LocallyRingedSpace.stalkMap_congr_hom _ _ hSq.symm p
    rw [LocallyRingedSpace.stalkMap_comp, LocallyRingedSpace.stalkMap_comp] at hst
    have hsp_eq : (projectiveSpace ℂ n).presheaf.stalkSpecializes
          (specializes_of_eq (congrArg (fun f ↦ f.base p) hSq)) = sp := rfl
    rw [hsp_eq] at hst
    ext a
    exact (ConcreteCategory.congr_hom hst a).symm
  exact ringHom_flat_of_quotient_square φ (j.stalkMap p.toScheme).hom (jAn.stalkMap p).hom
    (ι₁.stalkMap p).hom hφ_flat hcomm (j.stalkMap_surjective p.toScheme)
    (surjective_stalkMap_projectiveSubmanifoldLRSHom X d j p)
    (ker_stalkMap_projectiveSubmanifoldLRSHom X d j p)

/-- Every stalk map of `smoothAnalytificationComparison X d` on a smooth projective `ℂ`-scheme `X`
is injective (since a flat local homomorphism between local rings is faithfully flat). -/
theorem injective_stalkMap_smoothAnalytificationComparison (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    (p : X.Analytification ℂ) :
    Function.Injective ((smoothAnalytificationComparison X d).stalkMap p).hom := by
  let f := ((smoothAnalytificationComparison X d).stalkMap p).hom
  let _ : Algebra (X.presheaf.stalk p.toScheme)
      ((holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ)).presheaf.stalk p) :=
    f.toAlgebra
  have _ : Module.Flat (X.presheaf.stalk p.toScheme)
      ((holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ)).presheaf.stalk p) :=
    flat_stalkMap_smoothAnalytificationComparison X d p
  have _ : IsLocalHom (algebraMap (X.presheaf.stalk p.toScheme)
      ((holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ)).presheaf.stalk p)) :=
    (smoothAnalytificationComparison X d).prop p
  have _ : Module.FaithfullyFlat (X.presheaf.stalk p.toScheme)
      ((holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ)).presheaf.stalk p) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective (X.presheaf.stalk p.toScheme)
    ((holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ)).presheaf.stalk p)

end StalkFlatness

/-! ### 3. Closed-immersion base change and Serre GAGA for invertible sheaves -/

section BaseChangeAndGAGA

private noncomputable def openInfFunctor {Z : LocallyRingedSpace.{0}}
    (V : Opens Z.toSheafedSpace) : Opens Z.toSheafedSpace ⥤ Opens Z.toSheafedSpace where
  obj W := W ⊓ V
  map f := homOfLE (inf_le_inf_right V f.le)

private noncomputable def openInfRingHom {Z : LocallyRingedSpace.{0}}
    (V : Opens Z.toSheafedSpace) :
    Z.toSheafedSpace.ringCatSheaf.obj ⟶
      (openInfFunctor V).op ⋙ Z.toSheafedSpace.ringCatSheaf.obj where
  app W := Z.toSheafedSpace.ringCatSheaf.obj.map (homOfLE (inf_le_left : W.unop ⊓ V ≤ W.unop)).op
  naturality W₁ W₂ f := by
    obtain ⟨U₁⟩ := W₁; obtain ⟨U₂⟩ := W₂
    change Z.toSheafedSpace.ringCatSheaf.obj.map f ≫
        Z.toSheafedSpace.ringCatSheaf.obj.map (homOfLE (inf_le_left : U₂ ⊓ V ≤ U₂)).op =
      Z.toSheafedSpace.ringCatSheaf.obj.map (homOfLE (inf_le_left : U₁ ⊓ V ≤ U₁)).op ≫
        Z.toSheafedSpace.ringCatSheaf.obj.map (homOfLE (inf_le_inf_right V f.unop.le)).op
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]; congr 1

private noncomputable def restrictPushforwardMod {Z : LocallyRingedSpace.{0}}
    (V : Opens Z.toSheafedSpace) (G : SheafOfModules.{0} Z.toSheafedSpace.ringCatSheaf) :
    SheafOfModules.{0} Z.toSheafedSpace.ringCatSheaf where
  val := (PresheafOfModules.pushforward (openInfRingHom V)).obj G.val
  isSheaf := by
    change TopCat.Presheaf.IsSheaf (X := Z.toSheafedSpace.carrier)
      ((PresheafOfModules.pushforward (openInfRingHom V)).obj G.val).presheaf
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    intro ι U sf hcompat
    have hG := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mp G.isSheaf
    let U' : ι → Opens Z.toSheafedSpace := fun i ↦ U i ⊓ V
    let sf' : ∀ i, G.val.presheaf.obj (op (U' i)) := sf
    have hcompat' : TopCat.Presheaf.IsCompatible (X := Z.toSheafedSpace.carrier)
        G.val.presheaf U' sf' := fun i j ↦ by
      have h : G.val.presheaf.map (homOfLE (inf_le_inf_right V inf_le_left)).op (sf' i) =
          G.val.presheaf.map (homOfLE (inf_le_inf_right V inf_le_right)).op (sf' j) := hcompat i j
      have hle : U' i ⊓ U' j = (U i ⊓ U j) ⊓ V := by
        ext x; exact ⟨fun ⟨⟨h1, hV⟩, ⟨h2, _⟩⟩ ↦ ⟨⟨h1, h2⟩, hV⟩,
          fun ⟨⟨h1, h2⟩, hV⟩ ↦ ⟨⟨h1, hV⟩, ⟨h2, hV⟩⟩⟩
      have h1 := congrArg (G.val.presheaf.map (eqToHom hle).op) h
      change (G.val.presheaf.map (homOfLE _).op ≫ G.val.presheaf.map (eqToHom hle).op) (sf' i) =
        (G.val.presheaf.map (homOfLE _).op ≫ G.val.presheaf.map (eqToHom hle).op) (sf' j) at h1
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp] at h1
      convert h1 using 2
    obtain ⟨s', hs', huniq'⟩ := hG U' sf' hcompat'
    have hsup : (⨆ i, U i) ⊓ V = ⨆ i, U' i := by ext x; simp [U', exists_and_right]
    refine ⟨G.val.presheaf.map (eqToHom hsup).op s', fun i ↦ ?_, fun t ht ↦ ?_⟩
    · change (G.val.presheaf.map (eqToHom hsup).op ≫ G.val.presheaf.map (homOfLE _).op) s' = sf' i
      rw [← CategoryTheory.Functor.map_comp]; exact hs' i
    · let t' : G.val.presheaf.obj (op ((⨆ i, U i) ⊓ V)) := t
      have ht' : G.val.presheaf.map (eqToHom hsup.symm).op t' = s' := huniq' _ fun i ↦ by
        change (G.val.presheaf.map (eqToHom hsup.symm).op ≫
            G.val.presheaf.map (homOfLE _).op) t' = sf' i
        rw [← CategoryTheory.Functor.map_comp]; exact ht i
      rw [← ht']
      change t' = (G.val.presheaf.map (eqToHom hsup.symm).op ≫
        G.val.presheaf.map (eqToHom hsup).op) t'
      rw [← CategoryTheory.Functor.map_comp]
      have hid : (eqToHom hsup.symm).op ≫ (eqToHom hsup).op = 𝟙 _ :=
        Quiver.Hom.unop_inj (Subsingleton.elim _ _)
      rw [hid, CategoryTheory.Functor.map_id]; rfl

private noncomputable def restrictPushforwardModHom {Z : LocallyRingedSpace.{0}}
    (V : Opens Z.toSheafedSpace) (G : SheafOfModules.{0} Z.toSheafedSpace.ringCatSheaf) :
    G ⟶ restrictPushforwardMod V G where
  val :=
    { app := fun W ↦ G.val.map (homOfLE (inf_le_left : W.unop ⊓ V ≤ W.unop)).op
      naturality := fun {W₁ W₂} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        change (G.val.presheaf.map f ≫ G.val.presheaf.map (homOfLE _).op) x =
          (G.val.presheaf.map (homOfLE _).op ≫ G.val.presheaf.map (homOfLE _).op) x
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]; congr 2 }

private lemma hom_eq_zero_of_restrictPushforwardMod_le {X : Scheme.{0}}
    {Z : LocallyRingedSpace.{0}} (ι : Z ⟶ X.toLocallyRingedSpace)
    (M : X.Modules) (Q : SheafOfModules.{0} Z.toSheafedSpace.ringCatSheaf) (U : X.Opens)
    (α : M ⟶ (modulePushforward ι).obj (restrictPushforwardMod ((Opens.map ι.base).obj U) Q))
    (h : ∀ W ≤ U, ∀ m : Γ(M, W), α.app W m = 0) : α = 0 := by
  let Uan : Opens Z.toSheafedSpace := (Opens.map ι.base).obj U
  refine Scheme.Modules.hom_ext _ _ fun W ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m ↦ ?_
  have hnat := PresheafOfModules.naturality_apply α.val (homOfLE (inf_le_left : W ⊓ U ≤ W)).op m
  have hnat0 : ((modulePushforward ι).obj (restrictPushforwardMod Uan Q)).val.map
      (homOfLE (inf_le_left : W ⊓ U ≤ W)).op (α.val.app (op W) m) = 0 :=
    hnat.symm.trans (h (W ⊓ U) inf_le_right _)
  have heqOpen : (Opens.map ι.base).obj (W ⊓ U) ⊓ Uan = (Opens.map ι.base).obj W ⊓ Uan := by
    ext z; exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3⟩, h3⟩⟩
  let x : Q.val.presheaf.obj (op ((Opens.map ι.base).obj W ⊓ Uan)) := α.val.app (op W) m
  have hmap : ((modulePushforward ι).obj (restrictPushforwardMod Uan Q)).val.map
        (homOfLE (inf_le_left : W ⊓ U ≤ W)).op (α.val.app (op W) m) =
      Q.val.presheaf.map (eqToHom heqOpen).op x := by
    change Q.val.presheaf.map (homOfLE _).op x = _; congr 2
  rw [hmap] at hnat0
  have h1 := congrArg (Q.val.presheaf.map (eqToHom heqOpen.symm).op) hnat0
  change (Q.val.presheaf.map (eqToHom heqOpen).op ≫ Q.val.presheaf.map (eqToHom heqOpen.symm).op) x
    = Q.val.presheaf.map (eqToHom heqOpen.symm).op 0 at h1
  rw [← CategoryTheory.Functor.map_comp, map_zero] at h1
  have hid : (eqToHom heqOpen).op ≫ (eqToHom heqOpen.symm).op = 𝟙 _ :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hid, CategoryTheory.Functor.map_id] at h1
  exact h1

private lemma subsingleton_stalk_modulePullback_of_subsingleton_le
    {X : Scheme.{0}} {Z : LocallyRingedSpace.{0}} (ι : Z ⟶ X.toLocallyRingedSpace)
    (Q : X.Modules) (U : X.Opens) (hQ : ∀ W ≤ U, Subsingleton Γ(Q, W))
    (p : Z.carrier) (hp : ι.base p ∈ U) :
    Subsingleton ↑(TopCat.Presheaf.stalk ((modulePullback ι).obj Q).val.presheaf p) := by
  let V : Opens Z.toSheafedSpace := (Opens.map ι.base).obj U
  let G := (modulePullback ι).obj Q
  let H := restrictPushforwardMod V G
  let ρ : G ⟶ H := restrictPushforwardModHom V G
  let α : Q ⟶ (modulePushforward ι).obj H :=
    (modulePullbackPushforwardAdjunction ι).homEquiv Q H ρ
  have hα : α = 0 := hom_eq_zero_of_restrictPushforwardMod_le ι Q G U α fun W hWU m ↦ by
    rw [(hQ W hWU).elim m 0, map_zero]
  have hρ : ρ = 0 := ((modulePullbackPushforwardAdjunction ι).homEquiv Q H).injective <|
    hα.trans (by rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero])
  refine ⟨fun a b ↦ ?_⟩
  suffices ∀ x : ↑(TopCat.Presheaf.stalk G.val.presheaf p), x = 0 from (this a).trans (this b).symm
  intro x
  obtain ⟨W, hpW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf x
  have hzero : TopCat.Presheaf.germ H.val.presheaf W p hpW (ρ.val.app (op W) s) =
      TopCat.Presheaf.germ H.val.presheaf W p hpW 0 := by rw [hρ]; rfl
  obtain ⟨W', hpW', i₁, _, heq⟩ := TopCat.Presheaf.germ_eq H.val.presheaf p hpW hpW _ _ hzero
  rw [map_zero] at heq
  change (G.val.presheaf.map (homOfLE _).op ≫ G.val.presheaf.map (homOfLE _).op) s = 0 at heq
  rw [← CategoryTheory.Functor.map_comp] at heq
  have hpWV : p ∈ W' ⊓ V := ⟨hpW', hp⟩
  have hleW : W' ⊓ V ≤ W := inf_le_left.trans i₁.le
  have heq' : G.val.presheaf.map (homOfLE hleW).op s = 0 := by convert heq using 2
  rw [← TopCat.Presheaf.germ_res_apply G.val.presheaf (homOfLE hleW) p hpWV s, heq', map_zero]

private lemma pullbackSections_smul {X : Scheme.{0}} {Z : LocallyRingedSpace.{0}}
    (ι : Z ⟶ X.toLocallyRingedSpace) (M : X.Modules) (U : X.Opens) (r : Γ(X, U)) (s : Γ(M, U)) :
    let r' : Z.toSheafedSpace.ringCatSheaf.obj.obj (op ((Opens.map ι.base).obj U)) :=
      ι.c.app (op U) r
    let s' : ((modulePullback ι).obj M).val.obj (op ((Opens.map ι.base).obj U)) :=
      ι.pullbackSections M U s
    ι.pullbackSections M U (r • s) = r' • s' := by
  intro r' s'
  let r0 : X.ringCatSheaf.obj.obj (op U) := r
  have h1 := (((modulePullbackPushforwardAdjunction ι).unit.app M).val.app (op U)).hom.map_smul r0 s
  let r'' : Z.toSheafedSpace.ringCatSheaf.obj.obj (op ((Opens.map ι.base).obj U)) :=
    ι.toRingCatSheafHom.hom.app (op U) r0
  have h2 : r'' = r' := by
    dsimp only [r'', r', r0]; rw [LocallyRingedSpace.Hom.toRingCatSheafHom_def]; rfl
  let t : ((modulePullback ι).obj M).val.obj (op ((Opens.map ι.base).obj U)) :=
    ((modulePullbackPushforwardAdjunction ι).unit.app M).val.app (op U) s
  have ht : t = s' := (LocallyRingedSpace.Hom.pullbackSections_apply ι M U s).symm
  have h3 : (ι.pullbackSections M U (r • s) :
        ((modulePullback ι).obj M).val.obj (op ((Opens.map ι.base).obj U))) = r'' • t :=
    (LocallyRingedSpace.Hom.pullbackSections_apply ι M U (r • s)).trans h1
  exact h3.trans (by rw [ht, h2])

private lemma pullbackSections_map {X : Scheme.{0}} {Z : LocallyRingedSpace.{0}}
    (ι : Z ⟶ X.toLocallyRingedSpace) (M : X.Modules) {U V : X.Opens} (h : V ≤ U) (s : Γ(M, U)) :
    ι.pullbackSections M V (M.presheaf.map (homOfLE h).op s) =
      ((modulePullback ι).obj M).val.presheaf.map ((Opens.map ι.base).map (homOfLE h)).op
        (ι.pullbackSections M U s) := by
  rw [LocallyRingedSpace.Hom.pullbackSections_apply, LocallyRingedSpace.Hom.pullbackSections_apply]
  exact PresheafOfModules.naturality_apply
    ((modulePullbackPushforwardAdjunction ι).unit.app M).val (homOfLE h).op s

private noncomputable def lrsStalkMap {Z : LocallyRingedSpace.{0}}
    {M N : SheafOfModules.{0} Z.toSheafedSpace.ringCatSheaf} (f : M ⟶ N) (p : Z.carrier) :
    ↑(TopCat.Presheaf.stalk M.val.presheaf p) →ₗ[Z.presheaf.stalk p]
      ↑(TopCat.Presheaf.stalk N.val.presheaf p) :=
  PresheafOfModules.stalkMapCommRing (S := Z.presheaf) p
    (f.val : (M.val : PresheafOfModules.{0} (Z.presheaf ⋙ forget₂ CommRingCat RingCat.{0})) ⟶ N.val)

private lemma lrsStalkMap_germ {Z : LocallyRingedSpace.{0}}
    {M N : SheafOfModules.{0} Z.toSheafedSpace.ringCatSheaf} (f : M ⟶ N) (p : Z.carrier)
    (W : Opens Z.toSheafedSpace.carrier) (hpW : p ∈ W) (s : M.val.obj (op W)) :
    lrsStalkMap f p (TopCat.Presheaf.germ M.val.presheaf W p hpW s) =
      TopCat.Presheaf.germ N.val.presheaf W p hpW (f.val.app (op W) s) :=
  PresheafOfModules.stalkMapCommRing_germ (S := Z.presheaf) p
    (f.val : (M.val : PresheafOfModules.{0} (Z.presheaf ⋙ forget₂ CommRingCat RingCat.{0})) ⟶ N.val)
    W hpW s

private lemma lrsStalkMap_eq_stalkFunctor {Z : LocallyRingedSpace.{0}}
    {M N : SheafOfModules.{0} Z.toSheafedSpace.ringCatSheaf} (f : M ⟶ N) (p : Z.carrier) :
    ⇑(lrsStalkMap f p) =
      ⇑((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map
        ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).map f).hom) := by
  funext x
  obtain ⟨W, hpW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf x
  exact (lrsStalkMap_germ f p W hpW s).trans
    (TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{0})
      (X := Z.toSheafedSpace.carrier) W p hpW
      ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).map f).hom s).symm

private lemma lrsGerm_smul {Z : LocallyRingedSpace.{0}}
    (M : SheafOfModules.{0} Z.toSheafedSpace.ringCatSheaf) (W : Opens Z.toSheafedSpace.carrier)
    (p : Z.carrier) (hpW : p ∈ W) (r : Z.toSheafedSpace.ringCatSheaf.obj.obj (op W))
    (m : M.val.obj (op W)) :
    TopCat.Presheaf.germ M.val.presheaf W p hpW (r • m) =
      Z.presheaf.germ W p hpW r • TopCat.Presheaf.germ M.val.presheaf W p hpW m :=
  (M.val : PresheafOfModules.{0} (Z.presheaf ⋙ forget₂ CommRingCat RingCat.{0})).germ_smul
    (R := Z.presheaf) p W hpW (r : Z.presheaf.obj (op W)) m

private noncomputable def lrsStalkLift {Z : LocallyRingedSpace.{0}}
    (M : SheafOfModules.{0} Z.toSheafedSpace.ringCatSheaf) (p : Z.carrier)
    {T : Type} [AddCommGroup T] [Module (Z.presheaf.stalk p) T]
    (f : ∀ (W : Opens Z.toSheafedSpace.carrier), p ∈ W → M.val.obj (op W) →+ T)
    (hf : ∀ {W₁ W₂ : Opens Z.toSheafedSpace.carrier} (i : W₁ ⟶ W₂) (hp : p ∈ W₁)
      (m : M.val.obj (op W₂)), f W₁ hp (M.val.map i.op m) = f W₂ (i.le hp) m)
    (hs : ∀ (W : Opens Z.toSheafedSpace.carrier) (hp : p ∈ W)
      (r : Z.toSheafedSpace.ringCatSheaf.obj.obj (op W)) (m : M.val.obj (op W)),
      f W hp (r • m) = Z.presheaf.germ W p hp r • f W hp m) :
    ↑(TopCat.Presheaf.stalk M.val.presheaf p) →ₗ[Z.presheaf.stalk p] T :=
  (M.val : PresheafOfModules.{0} (Z.presheaf ⋙ forget₂ CommRingCat RingCat.{0})).stalkLiftCommRing
    (S := Z.presheaf) p f hf hs

private lemma lrsStalkLift_germ {Z : LocallyRingedSpace.{0}}
    (M : SheafOfModules.{0} Z.toSheafedSpace.ringCatSheaf) (p : Z.carrier)
    {T : Type} [AddCommGroup T] [Module (Z.presheaf.stalk p) T]
    (f : ∀ (W : Opens Z.toSheafedSpace.carrier), p ∈ W → M.val.obj (op W) →+ T)
    (hf : ∀ {W₁ W₂ : Opens Z.toSheafedSpace.carrier} (i : W₁ ⟶ W₂) (hp : p ∈ W₁)
      (m : M.val.obj (op W₂)), f W₁ hp (M.val.map i.op m) = f W₂ (i.le hp) m)
    (hs : ∀ (W : Opens Z.toSheafedSpace.carrier) (hp : p ∈ W)
      (r : Z.toSheafedSpace.ringCatSheaf.obj.obj (op W)) (m : M.val.obj (op W)),
      f W hp (r • m) = Z.presheaf.germ W p hp r • f W hp m)
    (W : Opens Z.toSheafedSpace.carrier) (hp : p ∈ W) (m : M.val.obj (op W)) :
    lrsStalkLift M p f hf hs (TopCat.Presheaf.germ M.val.presheaf W p hp m) = f W hp m := by
  let M' : PresheafOfModules.{0} (Z.presheaf ⋙ forget₂ CommRingCat RingCat.{0}) := M.val
  exact M'.stalkLiftCommRing_germ (S := Z.presheaf) p f hf hs W hp m

private lemma pushforwardStalkIso_smul {Z₁ Z₂ : LocallyRingedSpace.{0}} (j : Z₁ ⟶ Z₂)
    (hInd : Topology.IsInducing j.base) (G : SheafOfModules.{0} Z₁.toSheafedSpace.ringCatSheaf)
    (q : Z₁.carrier) (r : Z₂.presheaf.stalk (j.base q))
    (x : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (X := Z₂.toSheafedSpace.carrier)
      ((SheafOfModules.pushforward (F := Opens.map j.base) j.toRingCatSheafHom).obj G).val.presheaf
      (j.base q))) :
    let e := (TauCeti.Topology.pushforwardStalkIso j.base hInd q).app
      ((SheafOfModules.toSheaf.{0} Z₁.toSheafedSpace.ringCatSheaf).obj G)
    let eApply : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (X := Z₂.toSheafedSpace.carrier)
        ((SheafOfModules.pushforward (F := Opens.map j.base)
          j.toRingCatSheafHom).obj G).val.presheaf (j.base q)) →
        ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (X := Z₁.toSheafedSpace.carrier)
          G.val.presheaf q) := fun y ↦ e.hom y
    eApply (r • x) = (j.stalkMap q).hom r • eApply x := by
  intro e eApply
  let PG := (SheafOfModules.pushforward (F := Opens.map j.base) j.toRingCatSheafHom).obj G
  obtain ⟨W₁, hqW₁, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq Z₂.presheaf r
  obtain ⟨W₂, hqW₂, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{0})
    (X := Z₂.toSheafedSpace.carrier) PG.val.presheaf x
  let W : Opens Z₂.toSheafedSpace.carrier := W₁ ⊓ W₂
  have hqW : j.base q ∈ W := ⟨hqW₁, hqW₂⟩
  let s' : Z₂.toSheafedSpace.ringCatSheaf.obj.obj (op W) :=
    Z₂.presheaf.map (homOfLE (inf_le_left : W ≤ W₁)).op s
  let t' : PG.val.obj (op W) := PG.val.presheaf.map (homOfLE (inf_le_right : W ≤ W₂)).op t
  have hrx : Z₂.presheaf.germ W₁ (j.base q) hqW₁ s •
        TopCat.Presheaf.germ PG.val.presheaf W₂ (j.base q) hqW₂ t =
      TopCat.Presheaf.germ PG.val.presheaf W (j.base q) hqW (s' • t') := by
    rw [← TopCat.Presheaf.germ_res_apply Z₂.presheaf (homOfLE (inf_le_left : W ≤ W₁)) _ hqW s,
      ← TopCat.Presheaf.germ_res_apply PG.val.presheaf (homOfLE (inf_le_right : W ≤ W₂)) _ hqW t]
    exact (lrsGerm_smul PG W (j.base q) hqW s' t').symm
  rw [hrx]
  have hpush : ∀ u : G.val.obj (op ((Opens.map j.base).obj W)),
      eApply (TopCat.Presheaf.germ PG.val.presheaf W (j.base q) hqW u) =
      TopCat.Presheaf.germ G.val.presheaf ((Opens.map j.base).obj W) q hqW u := fun u ↦ by
    have he : e.hom = TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} j.base G.val.presheaf q :=
      TauCeti.Topology.pushforwardStalkIso_hom_app j.base hInd q
        ((SheafOfModules.toSheaf.{0} Z₁.toSheafedSpace.ringCatSheaf).obj G)
    dsimp only [eApply]; rw [he]
    exact ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} j.base G.val.presheaf W q hqW) u
  let r1 : Z₁.toSheafedSpace.ringCatSheaf.obj.obj (op ((Opens.map j.base).obj W)) :=
    j.c.app (op W) s'
  let r2 : Z₁.toSheafedSpace.ringCatSheaf.obj.obj (op ((Opens.map j.base).obj W)) :=
    j.toRingCatSheafHom.hom.app (op W) s'
  let t'' : G.val.obj (op ((Opens.map j.base).obj W)) := t'
  have hsm : (s' • t' : G.val.obj (op ((Opens.map j.base).obj W))) = r1 • t'' := by
    have hr : r2 = r1 := by
      dsimp only [r2, r1]; rw [LocallyRingedSpace.Hom.toRingCatSheafHom_def]; rfl
    exact congrArg (· • t'') hr
  have hring : Z₁.presheaf.germ ((Opens.map j.base).obj W) q hqW r1 =
      (j.stalkMap q).hom (Z₂.presheaf.germ W₁ (j.base q) hqW₁ s) := by
    rw [← TopCat.Presheaf.germ_res_apply Z₂.presheaf (homOfLE (inf_le_left : W ≤ W₁)) _ hqW s]
    exact (LocallyRingedSpace.stalkMap_germ_apply j W q hqW s').symm
  have ht : TopCat.Presheaf.germ G.val.presheaf ((Opens.map j.base).obj W) q hqW t'' =
      eApply (TopCat.Presheaf.germ PG.val.presheaf W₂ (j.base q) hqW₂ t) :=
    (hpush t').symm.trans (congrArg eApply
      (TopCat.Presheaf.germ_res_apply PG.val.presheaf (homOfLE (inf_le_right : W ≤ W₂)) _ hqW t))
  exact (hpush (s' • t')).trans
    ((congrArg (TopCat.Presheaf.germ G.val.presheaf ((Opens.map j.base).obj W) q hqW) hsm).trans
      ((lrsGerm_smul G ((Opens.map j.base).obj W) q hqW r1 t'').trans
        (congrArg₂ (· • ·) hring ht)))

private lemma bijective_smul_germ_holomorphicBundleFormZero
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    (H : HolomorphicLineBundle E M) (p : M) (i : H.ι) (hp : p ∈ H.cover i)
    (U : Opens M) (hHU : H.cover i ≤ U)
    (b : (holomorphicBundleFormSheafZeroModule H).val.obj (op U))
    (hb : ∀ x : ↑(U ⊓ H.cover i : Opens M), ((b.1.localForm i).1.1 x) 0 = 1) :
    let Z := holomorphicLocallyRingedSpace E M
    let Ω := holomorphicBundleFormSheafZeroModule H
    let gΩ := TopCat.Presheaf.germ Ω.val.presheaf U p (hHU hp) b
    Function.Bijective (fun r : Z.presheaf.stalk p ↦ r • gΩ) := by
  intro Z Ω gΩ
  let invSec (W : Opens M) (hpW : p ∈ W) : Ω.val.obj (op W) →+ Z.presheaf.stalk p :=
    { toFun := fun α ↦ Z.presheaf.germ (W ⊓ H.cover i) p (⟨hpW, hp⟩ : p ∈ W ⊓ H.cover i)
        (holomorphicBundleFormZeroCoord H W α i)
      map_zero' := by
        have h0 : holomorphicBundleFormZeroCoord H W 0 i = 0 :=
          Subtype.ext <| funext fun x ↦ (holomorphicBundleFormZeroCoord_apply H W 0 i x).trans rfl
        exact (congrArg (Z.presheaf.germ (W ⊓ H.cover i) p (⟨hpW, hp⟩ : p ∈ W ⊓ H.cover i))
          h0).trans (map_zero _)
      map_add' := fun (α β : HolomorphicBundleForm H W 0) ↦ by
        have hadd : holomorphicBundleFormZeroCoord H W (α + β) i =
            holomorphicBundleFormZeroCoord H W α i + holomorphicBundleFormZeroCoord H W β i :=
          Subtype.ext <| funext fun x ↦ by
            change (holomorphicBundleFormZeroCoord H W (α + β) i).1 x =
              (holomorphicBundleFormZeroCoord H W α i).1 x +
                (holomorphicBundleFormZeroCoord H W β i).1 x
            rw [holomorphicBundleFormZeroCoord_apply, holomorphicBundleFormZeroCoord_apply,
              holomorphicBundleFormZeroCoord_apply]
            rfl
        exact (congrArg (Z.presheaf.germ (W ⊓ H.cover i) p (⟨hpW, hp⟩ : p ∈ W ⊓ H.cover i))
          hadd).trans (map_add _ _ _) }
  have hres : ∀ {W₁ W₂ : Opens M} (f : W₁ ⟶ W₂) (hp₁ : p ∈ W₁) (α : Ω.val.obj (op W₂)),
      invSec W₁ hp₁ (Ω.val.map f.op α) = invSec W₂ (f.le hp₁) α := fun {W₁ W₂} f hp₁ α ↦ by
    have hle : W₁ ⊓ H.cover i ≤ W₂ ⊓ H.cover i := inf_le_inf_right (H.cover i) f.le
    have hmap : holomorphicBundleFormZeroCoord H W₁ (Ω.val.map f.op α) i =
        Z.presheaf.map (homOfLE hle).op (holomorphicBundleFormZeroCoord H W₂ α i) :=
      Subtype.ext <| funext fun x ↦
        (holomorphicBundleFormZeroCoord_apply H W₁ _ i x).trans <|
          (BundleDolbeaultForm.restrict_apply f.le α.1 i x 0).trans
            (holomorphicBundleFormZeroCoord_apply H W₂ α i ⟨x.1, f.le x.2.1, x.2.2⟩).symm
    exact (congrArg (Z.presheaf.germ (W₁ ⊓ H.cover i) p (⟨hp₁, hp⟩ : p ∈ W₁ ⊓ H.cover i))
      hmap).trans (TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE hle) p
        (⟨hp₁, hp⟩ : p ∈ W₁ ⊓ H.cover i) _)
  have hsmul : ∀ (W : Opens M) (hpW : p ∈ W) (r : Z.toSheafedSpace.ringCatSheaf.obj.obj (op W))
      (α : Ω.val.obj (op W)),
      invSec W hpW (r • α) = Z.presheaf.germ W p hpW r • invSec W hpW α := fun W hpW r α ↦ by
    let r' : Z.presheaf.obj (op (W ⊓ H.cover i)) :=
      Z.presheaf.map (homOfLE (inf_le_left : W ⊓ H.cover i ≤ W)).op r
    let cα : Z.presheaf.obj (op (W ⊓ H.cover i)) := holomorphicBundleFormZeroCoord H W α i
    let rα : HolomorphicBundleForm H W 0 := smulHolomorphicBundleForm H (op W) r α
    have hmap : (holomorphicBundleFormZeroCoord H W rα i :
          Z.presheaf.obj (op (W ⊓ H.cover i))) = r' * cα :=
      Subtype.ext <| funext fun x ↦
        (holomorphicBundleFormZeroCoord_apply H W rα i x).trans <|
          (smulHolomorphicBundleForm_apply H (op W) r α i x 0).trans <|
            congrArg (r.1 ⟨x.1, x.2.1⟩ * ·) (holomorphicBundleFormZeroCoord_apply H W α i x).symm
    have hcoord_eq : invSec W hpW (r • α) =
        Z.presheaf.germ (W ⊓ H.cover i) p (⟨hpW, hp⟩ : p ∈ W ⊓ H.cover i)
          (holomorphicBundleFormZeroCoord H W rα i) := rfl
    exact hcoord_eq.trans <|
      (congrArg (Z.presheaf.germ (W ⊓ H.cover i) p (⟨hpW, hp⟩ : p ∈ W ⊓ H.cover i)) hmap).trans <|
        (map_mul _ r' cα).trans <|
          congrArg (· * _) (TopCat.Presheaf.germ_res_apply Z.presheaf
            (homOfLE (inf_le_left : W ⊓ H.cover i ≤ W)) p (⟨hpW, hp⟩ : p ∈ W ⊓ H.cover i) r)
  let ψ := lrsStalkLift Ω p invSec hres hsmul
  have hψg : ψ gΩ = 1 := by
    have hlift : ψ gΩ = invSec U (hHU hp) b := lrsStalkLift_germ Ω p invSec hres hsmul U (hHU hp) b
    rw [hlift]
    let b0 : HolomorphicBundleForm H U 0 := b
    have h1 : holomorphicBundleFormZeroCoord H U b0 i = 1 :=
      Subtype.ext <| funext fun x ↦ (holomorphicBundleFormZeroCoord_apply H U b0 i x).trans (hb x)
    exact (congrArg (Z.presheaf.germ (U ⊓ H.cover i) p (⟨hHU hp, hp⟩ : p ∈ U ⊓ H.cover i))
      h1).trans (map_one _)
  refine Function.bijective_iff_has_inverse.mpr ⟨ψ, fun r ↦ ?_, fun y ↦ ?_⟩
  · rw [ψ.map_smul, hψg, smul_eq_mul, mul_one]
  · obtain ⟨W, hpW, α, rfl⟩ := TopCat.Presheaf.exists_germ_eq Ω.val.presheaf y
    let W' : Opens M := W ⊓ H.cover i
    have hpW' : p ∈ W' := ⟨hpW, hp⟩
    have hW'U : W' ≤ U := fun _ hx ↦ hHU hx.2
    let α' : Ω.val.obj (op W') := Ω.val.presheaf.map (homOfLE (inf_le_left : W' ≤ W)).op α
    let b' : Ω.val.obj (op W') := Ω.val.presheaf.map (homOfLE hW'U).op b
    let c' : Z.toSheafedSpace.ringCatSheaf.obj.obj (op W') :=
      holomorphicBundleFormZeroCoord H W α i
    have hα' : α' = c' • b' := by
      let b0 : HolomorphicBundleForm H U 0 := b
      refine Subtype.ext <| BundleDolbeaultForm.ext fun j x v ↦ ?_
      have hv : v = 0 := funext fun k ↦ Fin.elim0 k; subst hv
      have hbj : ((b0.1.localForm j).1.1 ⟨x.1, hW'U x.2.1, x.2.2⟩) 0 = H.cocycle j i x.1 :=
        (b0.1.compat j i x.1 (hW'U x.2.1) x.2.2 x.2.1.2 0).trans <|
          (congrArg (H.cocycle j i x.1 * ·) (hb ⟨x.1, hW'U x.2.1, x.2.1.2⟩)).trans (mul_one _)
      refine (BundleDolbeaultForm.restrict_apply (inf_le_left : W' ≤ W) α.1 j x 0).trans <|
        Eq.trans ?_ <| ((smulHolomorphicBundleForm_apply H (op W') c' b' j x 0).trans <|
          congrArg₂ (· * ·) (holomorphicBundleFormZeroCoord_apply H W α i ⟨x.1, x.2.1⟩)
            ((BundleDolbeaultForm.restrict_apply hW'U b0.1 j x 0).trans hbj)).symm
      rw [mul_comm]; exact α.1.compat j i x.1 x.2.1.1 x.2.2 x.2.1.2 0
    have hgα : TopCat.Presheaf.germ Ω.val.presheaf W' p hpW' α' =
        TopCat.Presheaf.germ Ω.val.presheaf W p hpW α :=
      TopCat.Presheaf.germ_res_apply Ω.val.presheaf (homOfLE (inf_le_left : W' ≤ W)) p hpW' α
    have hgb : TopCat.Presheaf.germ Ω.val.presheaf W' p hpW' b' = gΩ :=
      TopCat.Presheaf.germ_res_apply Ω.val.presheaf (homOfLE hW'U) p hpW' b
    have hlift : ψ (TopCat.Presheaf.germ Ω.val.presheaf W p hpW α) =
        Z.presheaf.germ W' p hpW' c' :=
      lrsStalkLift_germ Ω p invSec hres hsmul W hpW α
    change ψ (TopCat.Presheaf.germ Ω.val.presheaf W p hpW α) • gΩ =
      TopCat.Presheaf.germ Ω.val.presheaf W p hpW α
    exact (congrArg (· • gΩ) hlift).trans <|
      (congrArg (Z.presheaf.germ W' p hpW' c' • ·) hgb.symm).trans <|
        (lrsGerm_smul Ω W' p hpW' c' b').symm.trans <|
          (congrArg (TopCat.Presheaf.germ Ω.val.presheaf W' p hpW') hα'.symm).trans hgα

private lemma bijective_smul_germ_pullbackSections_of_compatibleTrivialization
    {X : Scheme.{0}} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    {ι : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace}
    {F : X.Modules} {H : HolomorphicLineBundle E M}
    (T : CompatibleTrivialization ι F H) (p : M) (i : H.ι) (hp : p ∈ H.cover i) :
    let Z := holomorphicLocallyRingedSpace E M
    let hpU : p ∈ (Opens.map ι.base).obj (T.openX i) := T.mem_openX i hp
    let g := TopCat.Presheaf.germ ((modulePullback ι).obj F).val.presheaf
      ((Opens.map ι.base).obj (T.openX i)) p hpU (ι.pullbackSections F (T.openX i) (T.gen i))
    Function.Bijective (fun r : Z.presheaf.stalk p ↦ r • g) := by
  intro Z hpU g
  let Ω := holomorphicBundleFormSheafZeroModule H
  let stE := lrsStalkMap T.pullbackHom p
  have hstE_bij : Function.Bijective stE := by
    rw [lrsStalkMap_eq_stalkFunctor]
    have _ : IsIso ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).map T.pullbackHom) :=
      inferInstance
    exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  let bSec : Ω.val.obj (op ((Opens.map ι.base).obj (T.openX i))) :=
    T.toPushforwardHom.val.app (op (T.openX i)) (T.gen i)
  let gΩ := TopCat.Presheaf.germ Ω.val.presheaf ((Opens.map ι.base).obj (T.openX i)) p hpU bSec
  have he_g : stE g = gΩ := by
    refine (lrsStalkMap_germ T.pullbackHom p _ hpU _).trans ?_
    congr 1
    have hev := congrArg (fun φ ↦ φ.val.app (op (T.openX i)) (T.gen i)) T.homEquiv_pullbackHom
    rw [Adjunction.homEquiv_unit] at hev
    exact (congrArg (T.pullbackHom.val.app (op ((Opens.map ι.base).obj (T.openX i))))
      (LocallyRingedSpace.Hom.pullbackSections_apply ι F (T.openX i) (T.gen i))).trans hev
  have hcomp : (fun r : Z.presheaf.stalk p ↦ r • gΩ) =
      ⇑stE ∘ (fun r : Z.presheaf.stalk p ↦ r • g) :=
    funext fun r ↦ by simp only [Function.comp_apply, stE.map_smul, he_g]
  have hΩ : Function.Bijective (fun r : Z.presheaf.stalk p ↦ r • gΩ) :=
    bijective_smul_germ_holomorphicBundleFormZero H p i hp ((Opens.map ι.base).obj (T.openX i))
      (fun _ hx ↦ T.mem_openX i hx) bSec fun x ↦
        (T.toPushforwardHom_gen_apply i i x 0).trans (H.cocycle_self i x.1 x.2.2)
  rw [hcomp] at hΩ
  exact (Function.Bijective.of_comp_iff' hstE_bij _).mp hΩ

private lemma surjective_smul_germ_pullbackSections_pushforward_of_gen
    {X Y : Scheme.{0}} {Z₂ : LocallyRingedSpace.{0}}
    (j : X ⟶ Y) [IsClosedImmersion j] (ι₂ : Z₂ ⟶ Y.toLocallyRingedSpace)
    (F : X.Modules) (U : Y.Opens) (g : Γ((Scheme.Modules.pushforward j).obj F, U))
    (hgen : ∀ (W : Y.Opens) (hWU : W ≤ U) (m : Γ(F, j ⁻¹ᵁ W)),
      ∃ c : Γ(X, j ⁻¹ᵁ W), m = c • F.presheaf.map ((Opens.map j.base).map (homOfLE hWU)).op g)
    (q : Z₂.carrier) (hq : ι₂.base q ∈ U) :
    let jF := (Scheme.Modules.pushforward j).obj F
    let Uan : Opens Z₂.toSheafedSpace := (Opens.map ι₂.base).obj U
    let gAn := ι₂.pullbackSections jF U g
    let γ := TopCat.Presheaf.germ ((modulePullback ι₂).obj jF).val.presheaf Uan q hq gAn
    Function.Surjective (fun r : Z₂.presheaf.stalk q ↦ r • γ) := by
  intro jF Uan gAn γ
  let G := (modulePullback ι₂).obj jF
  let 𝒪' := restrictPushforwardMod Uan (SheafOfModules.unit Z₂.toSheafedSpace.ringCatSheaf)
  let G' := restrictPushforwardMod Uan G
  let μApp (W : (Opens Z₂.toSheafedSpace)ᵒᵖ) (f : 𝒪'.val.obj W) : G'.val.obj W :=
    let f' : Z₂.toSheafedSpace.ringCatSheaf.obj.obj (op (W.unop ⊓ Uan)) := f
    f' • G.val.presheaf.map (homOfLE (inf_le_right : W.unop ⊓ Uan ≤ Uan)).op gAn
  let μ : 𝒪' ⟶ G' :=
    ⟨PresheafOfModules.homMk
      { app := fun W ↦ AddCommGrpCat.ofHom
          { toFun := μApp W
            map_zero' := by
              let g0 : G.val.obj (op (W.unop ⊓ Uan)) :=
                G.val.presheaf.map (homOfLE (inf_le_right : W.unop ⊓ Uan ≤ Uan)).op gAn
              exact zero_smul (Z₂.toSheafedSpace.ringCatSheaf.obj.obj (op (W.unop ⊓ Uan))) g0
            map_add' := fun a b ↦ by
              let a' : Z₂.toSheafedSpace.ringCatSheaf.obj.obj (op (W.unop ⊓ Uan)) := a
              let b' : Z₂.toSheafedSpace.ringCatSheaf.obj.obj (op (W.unop ⊓ Uan)) := b
              let g0 : G.val.obj (op (W.unop ⊓ Uan)) :=
                G.val.presheaf.map (homOfLE (inf_le_right : W.unop ⊓ Uan ≤ Uan)).op gAn
              exact add_smul a' b' g0 }
        naturality := fun {W₁ W₂} i ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun f ↦ by
          let f' : Z₂.toSheafedSpace.ringCatSheaf.obj.obj (op (W₁.unop ⊓ Uan)) := f
          have hsm := (G.val.map (homOfLE (inf_le_inf_right Uan i.unop.le)).op).hom.map_smul f'
            (G.val.presheaf.map (homOfLE (inf_le_right : W₁.unop ⊓ Uan ≤ Uan)).op gAn)
          have hcomp : G.val.presheaf.map (homOfLE (inf_le_inf_right Uan i.unop.le)).op
              (G.val.presheaf.map (homOfLE (inf_le_right : W₁.unop ⊓ Uan ≤ Uan)).op gAn) =
              G.val.presheaf.map (homOfLE (inf_le_right : W₂.unop ⊓ Uan ≤ Uan)).op gAn := by
            rw [← ConcreteCategory.comp_apply, ← G.val.presheaf.map_comp]; rfl
          exact (hsm.trans (congrArg (_ • ·) hcomp)).symm }
      (fun W r f ↦ by
        let f' : Z₂.toSheafedSpace.ringCatSheaf.obj.obj (op (W.unop ⊓ Uan)) := f
        let r' : Z₂.toSheafedSpace.ringCatSheaf.obj.obj (op (W.unop ⊓ Uan)) :=
          Z₂.toSheafedSpace.ringCatSheaf.obj.map
            (homOfLE (inf_le_left : W.unop ⊓ Uan ≤ W.unop)).op r
        let g0 : G.val.obj (op (W.unop ⊓ Uan)) :=
          G.val.presheaf.map (homOfLE (inf_le_right : W.unop ⊓ Uan ≤ Uan)).op gAn
        change (r' * f') • g0 = r' • (f' • g0)
        exact mul_smul r' f' g0)⟩
  let Q := cokernel μ
  let π : G' ⟶ Q := cokernel.π μ
  let H := restrictPushforwardMod Uan Q
  let ρ : G ⟶ G' := restrictPushforwardModHom Uan G
  let ρ' : Q ⟶ H := restrictPushforwardModHom Uan Q
  let α : jF ⟶ (modulePushforward ι₂).obj H :=
    (modulePullbackPushforwardAdjunction ι₂).homEquiv jF H (ρ ≫ π ≫ ρ')
  have hα_aff : ∀ (W : Y.Opens), IsAffineOpen W → W ≤ U → ∀ m : Γ(jF, W), α.app W m = 0 := by
    intro W hW_aff hWU m
    obtain ⟨cX, hcX⟩ := hgen W hWU m
    obtain ⟨rY, hrY⟩ := j.app_surjective W hW_aff cX
    have hm_eq : m = rY • jF.presheaf.map (homOfLE hWU).op g :=
      hcX.trans (by rw [TauCeti.AlgebraicGeometry.pushforward_obj_smul, hrY]; rfl)
    rw [hm_eq]
    have hα_eval : α.app W (rY • jF.presheaf.map (homOfLE hWU).op g) =
        ((ρ ≫ π ≫ ρ').val.app (op ((Opens.map ι₂.base).obj W)))
          (ι₂.pullbackSections jF W (rY • jF.presheaf.map (homOfLE hWU).op g)) := by
      have h := ConcreteCategory.congr_hom
        (congrArg (fun φ : jF ⟶ (modulePushforward ι₂).obj H ↦ φ.val.app (op W))
          (Adjunction.homEquiv_unit (modulePullbackPushforwardAdjunction ι₂) jF H (ρ ≫ π ≫ ρ')))
        (rY • jF.presheaf.map (homOfLE hWU).op g)
      rw [LocallyRingedSpace.Hom.pullbackSections_apply]; exact h
    rw [hα_eval, pullbackSections_smul, pullbackSections_map]
    let rAn : Z₂.toSheafedSpace.ringCatSheaf.obj.obj (op ((Opens.map ι₂.base).obj W)) :=
      ι₂.c.app (op W) rY
    let rAn' : Z₂.toSheafedSpace.ringCatSheaf.obj.obj (op ((Opens.map ι₂.base).obj W ⊓ Uan)) :=
      Z₂.toSheafedSpace.ringCatSheaf.obj.map
        (homOfLE (inf_le_left : (Opens.map ι₂.base).obj W ⊓ Uan ≤ (Opens.map ι₂.base).obj W)).op rAn
    have hρ_eq : ρ.val.app (op ((Opens.map ι₂.base).obj W))
          (rAn • G.val.presheaf.map ((Opens.map ι₂.base).map (homOfLE hWU)).op gAn) =
        μ.val.app (op ((Opens.map ι₂.base).obj W)) rAn' := by
      have hsm := (G.val.map (homOfLE (inf_le_left :
        (Opens.map ι₂.base).obj W ⊓ Uan ≤ (Opens.map ι₂.base).obj W)).op).hom.map_smul rAn
        (G.val.presheaf.map ((Opens.map ι₂.base).map (homOfLE hWU)).op gAn)
      have hcomp : G.val.presheaf.map (homOfLE (inf_le_left :
            (Opens.map ι₂.base).obj W ⊓ Uan ≤ (Opens.map ι₂.base).obj W)).op
          (G.val.presheaf.map ((Opens.map ι₂.base).map (homOfLE hWU)).op gAn) =
          G.val.presheaf.map (homOfLE (inf_le_right :
            (Opens.map ι₂.base).obj W ⊓ Uan ≤ Uan)).op gAn := by
        rw [← ConcreteCategory.comp_apply, ← G.val.presheaf.map_comp]; rfl
      exact hsm.trans (congrArg (rAn' • ·) hcomp)
    change ρ'.val.app (op ((Opens.map ι₂.base).obj W))
      (π.val.app (op ((Opens.map ι₂.base).obj W))
        (ρ.val.app (op ((Opens.map ι₂.base).obj W))
          (rAn • G.val.presheaf.map ((Opens.map ι₂.base).map (homOfLE hWU)).op gAn))) = 0
    rw [hρ_eq]
    have h0 := ConcreteCategory.congr_hom
      (congrArg (fun φ : 𝒪' ⟶ Q ↦ φ.val.app (op ((Opens.map ι₂.base).obj W)))
        (cokernel.condition μ)) rAn'
    change ρ'.val.app _ ((μ ≫ π).val.app _ rAn') = 0
    rw [h0]; exact map_zero _
  have hα_le : ∀ W ≤ U, ∀ m : Γ(jF, W), α.app W m = 0 := fun W hWU m ↦ by
    let shH : TopCat.Sheaf AddCommGrpCat.{0} Y.toTopCat :=
      ⟨((modulePushforward ι₂).obj H).val.presheaf, ((modulePushforward ι₂).obj H).isSheaf⟩
    let idx := { V : Y.affineOpens // V.1 ≤ W }
    have hcov : W ≤ ⨆ v : idx, v.1.1 := fun x hxW ↦ by
      obtain ⟨_, ⟨V, hV_aff, rfl⟩, hxV, hVW⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
      exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV_aff⟩, hVW⟩, hxV⟩
    let s₀ : shH.obj.obj (op W) := α.app W m
    refine shH.eq_of_locally_eq' (fun v : idx ↦ v.1.1) W (fun v ↦ homOfLE v.2) hcov s₀ 0 fun v ↦ ?_
    have hnat := PresheafOfModules.naturality_apply α.val (homOfLE v.2).op m
    exact hnat.symm.trans ((hα_aff v.1.1 v.1.2 (v.2.trans hWU) _).trans (map_zero _).symm)
  have hα : α = 0 := hom_eq_zero_of_restrictPushforwardMod_le ι₂ jF Q U α hα_le
  have hcomp0 : ρ ≫ π ≫ ρ' = 0 :=
    ((modulePullbackPushforwardAdjunction ι₂).homEquiv jF H).injective <|
      hα.trans (by rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero])
  intro y
  obtain ⟨W, hqW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf y
  let W' : Opens Z₂.toSheafedSpace := W ⊓ Uan
  have hqW' : q ∈ W' := ⟨hqW, hq⟩
  let s' : G.val.obj (op W') := G.val.presheaf.map (homOfLE (inf_le_left : W' ≤ W)).op s
  have hW'_inf : W' ⊓ Uan = W' := inf_eq_left.mpr inf_le_right
  let s'' : G'.val.obj (op W') := ρ.val.app (op W') s'
  have hπs''_zero : π.val.app (op W') s'' = 0 := by
    have h0 := ConcreteCategory.congr_hom
      (congrArg (fun φ : G ⟶ H ↦ φ.val.app (op W')) hcomp0) s'
    change Q.val.presheaf.map (homOfLE (inf_le_left : W' ⊓ Uan ≤ W')).op
      (π.val.app (op W') s'') = 0 at h0
    have h1 := congrArg (Q.val.presheaf.map (eqToHom hW'_inf.symm).op) h0
    change (Q.val.presheaf.map (homOfLE _).op ≫ Q.val.presheaf.map (eqToHom hW'_inf.symm).op)
      (π.val.app (op W') s'') = Q.val.presheaf.map (eqToHom hW'_inf.symm).op 0 at h1
    rw [← CategoryTheory.Functor.map_comp, map_zero] at h1
    have hid : (homOfLE (inf_le_left : W' ⊓ Uan ≤ W')).op ≫ (eqToHom hW'_inf.symm).op = 𝟙 _ :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    rw [hid, CategoryTheory.Functor.map_id] at h1; exact h1
  let toSh₂ := SheafOfModules.toSheaf.{0} Z₂.toSheafedSpace.ringCatSheaf
  let stF := TopCat.Sheaf.forget AddCommGrpCat.{0} Z₂.toSheafedSpace ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} q
  let S := ShortComplex.mk μ π (cokernel.condition μ)
  have _ : PreservesColimitsOfShape WalkingParallelPair toSh₂ :=
    TauCeti.SheafOfModules.preservesColimitsOfShape_toSheaf WalkingParallelPair
  have hS_exact : ((S.map toSh₂).map stF).Exact :=
    (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (S.map toSh₂)).mp
      (ShortComplex.exact_of_g_is_cokernel _
        (CokernelCofork.mapIsColimit _ (cokernelIsCokernel μ) toSh₂)) q
  have hgerm_zero : ((S.map toSh₂).map stF).g
      (TopCat.Presheaf.germ G'.val.presheaf W' q hqW' s'') = 0 := by
    change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} q).map (toSh₂.map π).hom)
      (TopCat.Presheaf.germ G'.val.presheaf W' q hqW' s'') = 0
    rw [← lrsStalkMap_eq_stalkFunctor π q]
    exact (lrsStalkMap_germ π q W' hqW' s'').trans
      ((congrArg (TopCat.Presheaf.germ Q.val.presheaf W' q hqW') hπs''_zero).trans (map_zero _))
  obtain ⟨t, ht⟩ := ((ShortComplex.ab_exact_iff _).mp hS_exact) _ hgerm_zero
  obtain ⟨V, hqV, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq 𝒪'.val.presheaf t
  have ht' : TopCat.Presheaf.germ G'.val.presheaf V q hqV (μ.val.app (op V) f) =
      TopCat.Presheaf.germ G'.val.presheaf W' q hqW' s'' := by
    have hL : lrsStalkMap μ q (TopCat.Presheaf.germ 𝒪'.val.presheaf V q hqV f) =
        TopCat.Presheaf.germ G'.val.presheaf V q hqV (μ.val.app (op V) f) :=
      lrsStalkMap_germ μ q V hqV f
    rw [← hL, lrsStalkMap_eq_stalkFunctor μ q]
    exact ht
  obtain ⟨W₂, hqW₂, i₁, i₂, heq⟩ := TopCat.Presheaf.germ_eq G'.val.presheaf q hqV hqW' _ _ ht'
  let W₃ : Opens Z₂.toSheafedSpace := W₂ ⊓ Uan
  have hqW₃ : q ∈ W₃ := ⟨hqW₂, hq⟩
  have hW₃V : W₃ ≤ V ⊓ Uan := inf_le_inf_right Uan i₁.le
  have hW₃W : W₃ ≤ W := (inf_le_left.trans i₂.le).trans inf_le_left
  have hW₃U : W₃ ≤ Uan := inf_le_right
  let f' : Z₂.presheaf.obj (op (V ⊓ Uan)) := f
  let r : Z₂.presheaf.stalk q := Z₂.presheaf.germ (V ⊓ Uan) q (⟨hqV, hq⟩ : q ∈ V ⊓ Uan) f'
  refine ⟨r, ?_⟩
  let fW₃ : Z₂.toSheafedSpace.ringCatSheaf.obj.obj (op W₃) := Z₂.presheaf.map (homOfLE hW₃V).op f'
  let gW₃ : G.val.obj (op W₃) := G.val.presheaf.map (homOfLE hW₃U).op gAn
  have hLHS : r • γ = TopCat.Presheaf.germ G.val.presheaf W₃ q hqW₃ (fW₃ • gW₃) :=
    (congrArg₂ (· • ·)
      (TopCat.Presheaf.germ_res_apply Z₂.presheaf (homOfLE hW₃V) q hqW₃ f').symm
      (TopCat.Presheaf.germ_res_apply G.val.presheaf (homOfLE hW₃U) q hqW₃ gAn).symm).trans
        (lrsGerm_smul G W₃ q hqW₃ fW₃ gW₃).symm
  have hsec : fW₃ • gW₃ = G.val.presheaf.map (homOfLE hW₃W).op s := by
    have hL : G'.val.presheaf.map i₁.op (μ.val.app (op V) f) = fW₃ • gW₃ := by
      let f'' : Z₂.toSheafedSpace.ringCatSheaf.obj.obj (op (V ⊓ Uan)) := f
      have hsm := (G.val.map (homOfLE hW₃V).op).hom.map_smul f''
        (G.val.presheaf.map (homOfLE (inf_le_right : V ⊓ Uan ≤ Uan)).op gAn)
      have hcomp : G.val.presheaf.map (homOfLE hW₃V).op
          (G.val.presheaf.map (homOfLE (inf_le_right : V ⊓ Uan ≤ Uan)).op gAn) = gW₃ := by
        rw [← ConcreteCategory.comp_apply, ← G.val.presheaf.map_comp]; rfl
      exact hsm.trans (congrArg (fW₃ • ·) hcomp)
    have hR : G'.val.presheaf.map i₂.op s'' = G.val.presheaf.map (homOfLE hW₃W).op s := by
      change G.val.presheaf.map (homOfLE _).op
        (G.val.presheaf.map (homOfLE _).op (G.val.presheaf.map (homOfLE _).op s)) = _
      rw [← ConcreteCategory.comp_apply, ← G.val.presheaf.map_comp,
        ← ConcreteCategory.comp_apply, ← G.val.presheaf.map_comp]; rfl
    exact hL.symm.trans (heq.trans hR)
  exact hLHS.trans <|
    (congrArg (TopCat.Presheaf.germ G.val.presheaf W₃ q hqW₃) hsec).trans
      (TopCat.Presheaf.germ_res_apply G.val.presheaf (homOfLE hW₃W) q hqW₃ s)

private lemma ker_stalkMap_smul_germ_pushforward_eq_zero
    {X Y : Scheme.{0}} {Z₂ : LocallyRingedSpace.{0}}
    (j : X ⟶ Y) [IsClosedImmersion j] (ι₂ : Z₂ ⟶ Y.toLocallyRingedSpace)
    (F : X.Modules) (U : Y.Opens) (g : Γ((Scheme.Modules.pushforward j).obj F, U))
    (x : X) (q : Z₂.carrier) (hbase : ι₂.base q = j.base x) (hq : ι₂.base q ∈ U)
    (a : Y.presheaf.stalk (j.base x)) (ha : (j.stalkMap x).hom a = 0) :
    let jF := (Scheme.Modules.pushforward j).obj F
    let sp := Y.presheaf.stalkSpecializes (specializes_of_eq hbase)
    let γ := TopCat.Presheaf.germ ((modulePullback ι₂).obj jF).val.presheaf
      ((Opens.map ι₂.base).obj U) q hq (ι₂.pullbackSections jF U g)
    ((sp ≫ ι₂.stalkMap q).hom a) • γ = 0 := by
  intro jF sp γ
  obtain ⟨W, hxW, s, rfl⟩ := Y.presheaf.exists_germ_eq a
  have hxJW : x ∈ j ⁻¹ᵁ W := hxW
  have hger : X.presheaf.germ (j ⁻¹ᵁ W) x hxJW (j.app W s) = 0 := by
    have h0 : (j.toLRSHom.stalkMap x) (Y.presheaf.germ W (j.base x) hxW s) = 0 := ha
    rwa [LocallyRingedSpace.stalkMap_germ_apply] at h0
  obtain ⟨V, hxV, iV, _, hres0⟩ := X.presheaf.germ_eq x hxJW hxJW (j.app W s) 0
    (hger.trans (map_zero _).symm)
  rw [map_zero] at hres0
  obtain ⟨W₁, hW₁_open, hW₁_eq⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
  let W' : Y.Opens := U ⊓ W ⊓ ⟨W₁, hW₁_open⟩
  have hqW' : q ∈ (Opens.map ι₂.base).obj W' := by
    refine ⟨⟨hq, hbase.symm ▸ hxW⟩, ?_⟩
    change ι₂.base q ∈ W₁; rw [hbase]
    exact show x ∈ j.base ⁻¹' W₁ by rw [hW₁_eq]; exact hxV
  have hW'U : W' ≤ U := fun _ hy ↦ hy.1.1
  have hW'W : W' ≤ W := fun _ hy ↦ hy.1.2
  have hJW'V : j ⁻¹ᵁ W' ≤ V := fun y hy ↦ by
    have hy1 : y ∈ j.base ⁻¹' W₁ := hy.2
    rwa [hW₁_eq] at hy1
  have hj_zero : j.app W' (Y.presheaf.map (homOfLE hW'W).op s) = 0 := by
    have hnat : j.app W' (Y.presheaf.map (homOfLE hW'W).op s) =
        X.presheaf.map ((Opens.map j.base).map (homOfLE hW'W)).op (j.app W s) :=
      ConcreteCategory.congr_hom (j.naturality (homOfLE hW'W).op) s
    have hcomp : X.presheaf.map ((Opens.map j.base).map (homOfLE hW'W)).op (j.app W s) =
        X.presheaf.map (homOfLE hJW'V).op (X.presheaf.map iV.op (j.app W s)) := by
      change X.presheaf.map _ (j.app W s) =
        (X.presheaf.map iV.op ≫ X.presheaf.map (homOfLE hJW'V).op) (j.app W s)
      rw [← X.presheaf.map_comp]; rfl
    exact hnat.trans (hcomp.trans (by rw [hres0, map_zero]))
  have hsm_zero : Y.presheaf.map (homOfLE hW'W).op s • jF.presheaf.map (homOfLE hW'U).op g = 0 := by
    rw [TauCeti.AlgebraicGeometry.pushforward_obj_smul, hj_zero, zero_smul]; rfl
  let r' : Z₂.toSheafedSpace.ringCatSheaf.obj.obj (op ((Opens.map ι₂.base).obj W')) :=
    ι₂.c.app (op W') (Y.presheaf.map (homOfLE hW'W).op s)
  let m' : ((modulePullback ι₂).obj jF).val.obj (op ((Opens.map ι₂.base).obj W')) :=
    ι₂.pullbackSections jF W' (jF.presheaf.map (homOfLE hW'U).op g)
  have hpb_zero : r' • m' = 0 := by
    rw [← pullbackSections_smul ι₂ jF W', hsm_zero,
      LocallyRingedSpace.Hom.pullbackSections_apply, map_zero]; rfl
  have hsp_s : (sp ≫ ι₂.stalkMap q).hom (Y.presheaf.germ W (j.base x) hxW s) =
      Z₂.presheaf.germ ((Opens.map ι₂.base).obj W') q hqW' r' := by
    have h1 : sp (Y.presheaf.germ W (j.base x) hxW s) =
        Y.presheaf.germ W (ι₂.base q) (hbase.symm ▸ hxW) s :=
      ConcreteCategory.congr_hom (Y.presheaf.germ_stalkSpecializes hxW (specializes_of_eq hbase)) s
    have hqW'Y : ι₂.base q ∈ W' := hqW'
    change (ι₂.stalkMap q) (sp (Y.presheaf.germ W (j.base x) hxW s)) = _
    rw [h1, ← Y.presheaf.germ_res_apply (homOfLE hW'W) (ι₂.base q) hqW'Y s,
      LocallyRingedSpace.stalkMap_germ_apply]
  have hγ_res : γ = TopCat.Presheaf.germ ((modulePullback ι₂).obj jF).val.presheaf
      ((Opens.map ι₂.base).obj W') q hqW' m' := by
    dsimp only [m']
    rw [pullbackSections_map ι₂ jF hW'U g]
    exact (TopCat.Presheaf.germ_res_apply ((modulePullback ι₂).obj jF).val.presheaf
      ((Opens.map ι₂.base).map (homOfLE hW'U)) q hqW' _).symm
  rw [hsp_s, hγ_res]
  exact (lrsGerm_smul ((modulePullback ι₂).obj jF) ((Opens.map ι₂.base).obj W') q hqW' r'
    m').symm.trans <|
      (congrArg (TopCat.Presheaf.germ ((modulePullback ι₂).obj jF).val.presheaf
        ((Opens.map ι₂.base).obj W') q hqW') hpb_zero).trans (map_zero _)

private lemma isIso_of_bijective_stalks {Z : LocallyRingedSpace.{0}}
    {M N : SheafOfModules.{0} Z.toSheafedSpace.ringCatSheaf} (f : M ⟶ N)
    (hSt : ∀ p : Z.carrier, Function.Bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map
        ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).map f).hom)) :
    IsIso f := by
  let toSh := SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf
  have hMono : Mono (toSh.map f) := by
    have _ : ∀ p, Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map (toSh.map f).hom) :=
      fun p ↦ (AddCommGrpCat.mono_iff_injective _).mpr (hSt p).1
    exact TopCat.Presheaf.mono_of_stalk_mono (toSh.map f)
  have hEpi : Epi (toSh.map f) := by
    refine (TopCat.Sheaf.isLocallySurjective_iff_epi (toSh.map f)).mp ?_
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro W t p hp
    obtain ⟨x, hx⟩ := (hSt p).2 (TopCat.Presheaf.germ ((toSh.obj N).obj) W p hp t)
    obtain ⟨V, hpV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ x
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hx
    obtain ⟨W', hpW', i₁, i₂, heq⟩ := TopCat.Presheaf.germ_eq _ p hpV hp _ _ hx
    refine ⟨W', i₂.le, ⟨M.val.presheaf.map i₁.op s, ?_⟩, hpW'⟩
    exact (ConcreteCategory.congr_hom ((toSh.map f).hom.naturality i₁.op) s).trans heq
  have _ : IsIso (toSh.map f) := isIso_of_mono_of_epi _
  have _ : ∀ W, IsIso (f.val.app W) := fun W ↦ by
    have _ : IsIso ((forget₂ (ModuleCat _) AddCommGrpCat.{0}).map (f.val.app W)) :=
      Functor.map_isIso ((TopCat.Sheaf.forget _ _) ⋙ (evaluation _ _).obj W) (toSh.map f)
    exact isIso_of_reflects_iso (f.val.app W) (forget₂ (ModuleCat _) AddCommGrpCat.{0})
  let eVal := PresheafOfModules.isoMk (fun W ↦ asIso (f.val.app W))
    (fun _ _ i ↦ f.val.naturality i)
  exact (Iso.mk f ⟨eVal.inv⟩ (SheafOfModules.hom_ext eVal.hom_inv_id)
    (SheafOfModules.hom_ext eVal.inv_hom_id)).isIso_hom

/-- **Closed-immersion Beck–Chevalley base change for invertible sheaves**: for a closed immersion
`j : X ⟶ projectiveSpace ℂ n` of a smooth `ℂ`-scheme `X` of relative dimension `d` over `Spec ℂ`,
the comparison morphism `ι_{ℂP^n}^* (j_* F) ⟶ j^{an}_* (ι_X^* F)` is an isomorphism for every
invertible sheaf `F` on `X`. -/
theorem isIso_projectiveSubmanifoldBaseChange_of_isInvertible
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] [IsClosedImmersion j]
    (F : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X F] :
    IsIso (modulePullbackPushforwardComparison
      (projectiveSubmanifoldLRSHom_comp_projectiveSpaceComparison X d j) F) := by
  let ι₁ := smoothAnalytificationComparison X d
  let ι₂ := projectiveSpaceComparison n
  let jAn := projectiveSubmanifoldLRSHom X d j
  let Z₁ := holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ)
  let Z₂ := holomorphicLocallyRingedSpace (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)
  let hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom :=
    projectiveSubmanifoldLRSHom_comp_projectiveSpaceComparison X d j
  let cmp := modulePullbackPushforwardComparison hSq F
  let toSh₁ := SheafOfModules.toSheaf.{0} Z₁.toSheafedSpace.ringCatSheaf
  refine isIso_of_bijective_stalks cmp fun q ↦ ?_
  by_cases hq_mem : q ∈ Set.range jAn.base
  · obtain ⟨p, rfl⟩ := hq_mem
    let L : InvertibleSheaf X := ⟨F, inferInstance⟩
    let H := analytifyLineBundle ι₁ L
    let T := compatibleTrivialization ι₁ L
    obtain ⟨i, hp_i⟩ := H.exists_mem_cover p
    let V₀ : X.Opens := T.openX i
    have hpV₀ : p.toScheme ∈ V₀ := T.mem_openX i hp_i
    obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp V₀.isOpen
    let U : (projectiveSpace ℂ n).Opens := ⟨U₀, hU₀_open⟩
    have hJU : j ⁻¹ᵁ U = V₀ := Opens.ext hU₀_eq
    have hbase_eq : ι₂.base (jAn.base p) = j.base p.toScheme := by
      change (cpnToAnalytification n (projectiveSubmanifoldMap j p)).toScheme = j.base p.toScheme
      rw [cpnToAnalytification_projectiveSubmanifoldMap,
        Scheme.Analytification.toScheme_analytificationMap]
    have hqU : ι₂.base (jAn.base p) ∈ U := by
      rw [hbase_eq]; change p.toScheme ∈ j ⁻¹ᵁ U; rwa [hJU]
    let jF := (Scheme.Modules.pushforward j).obj F
    let gU : Γ(jF, U) := F.presheaf.map (eqToHom hJU).op (T.gen i)
    have hgen : ∀ (W : (projectiveSpace ℂ n).Opens) (hWU : W ≤ U) (m : Γ(F, j ⁻¹ᵁ W)),
        ∃ c : Γ(X, j ⁻¹ᵁ W),
          m = c • F.presheaf.map ((Opens.map j.base).map (homOfLE hWU)).op gU := fun W hWU m ↦ by
      have hle : j ⁻¹ᵁ W ≤ V₀ := (j.preimage_mono hWU).trans hJU.le
      refine ⟨T.coord i hle m, (T.eq_coord_smul i hle m).trans
        (congrArg (T.coord i hle m • ·) ?_)⟩
      dsimp only [gU]
      rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]; rfl
    let Uan : Opens Z₂.toSheafedSpace := (Opens.map ι₂.base).obj U
    let γY := TopCat.Presheaf.germ ((modulePullback ι₂).obj jF).val.presheaf Uan (jAn.base p) hqU
      (ι₂.pullbackSections jF U gU)
    let γX := TopCat.Presheaf.germ ((modulePullback ι₁).obj F).val.presheaf
      ((Opens.map ι₁.base).obj V₀) p hpV₀ (ι₁.pullbackSections F V₀ (T.gen i))
    have hInd : Topology.IsInducing jAn.base :=
      (isClosedEmbedding_projectiveSubmanifoldMap j).isInducing
    let ePf := (TauCeti.Topology.pushforwardStalkIso jAn.base hInd p).app
      (toSh₁.obj ((modulePullback ι₁).obj F))
    let ePfApply : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (X := Z₂.toSheafedSpace.carrier)
        ((SheafOfModules.pushforward (F := Opens.map jAn.base) jAn.toRingCatSheafHom).obj
          ((modulePullback ι₁).obj F)).val.presheaf (jAn.base p)) →
        ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (X := Z₁.toSheafedSpace.carrier)
          ((modulePullback ι₁).obj F).val.presheaf p) := fun y ↦ ePf.hom y
    have hePf_bij : Function.Bijective ePfApply :=
      (ConcreteCategory.isIso_iff_bijective ePf.hom).mp inferInstance
    have hγX_bij : Function.Bijective (fun s : Z₁.presheaf.stalk p ↦ s • γX) :=
      bijective_smul_germ_pullbackSections_of_compatibleTrivialization T p i hp_i
    have hγY_surj : Function.Surjective (fun r : Z₂.presheaf.stalk (jAn.base p) ↦ r • γY) :=
      surjective_smul_germ_pullbackSections_pushforward_of_gen j ι₂ F U gU hgen (jAn.base p) hqU
    have hcmp_gen : ePfApply (lrsStalkMap cmp (jAn.base p) γY) = γX := by
      have hst : lrsStalkMap cmp (jAn.base p) γY =
          TopCat.Presheaf.germ
            ((SheafOfModules.pushforward (F := Opens.map jAn.base) jAn.toRingCatSheafHom).obj
              ((modulePullback ι₁).obj F)).val.presheaf
            Uan (jAn.base p) hqU (cmp.val.app (op Uan) (ι₂.pullbackSections jF U gU)) :=
        lrsStalkMap_germ cmp (jAn.base p) Uan hqU (ι₂.pullbackSections jF U gU)
      rw [hst]
      have hcmp_sec :
          (cmp.val.app (op Uan) (ι₂.pullbackSections jF U gU) :
            ((modulePullback ι₁).obj F).val.obj (op ((Opens.map jAn.base).obj Uan))) =
          ((modulePullback ι₁).obj F).val.presheaf.map (eqToHom (eq_opensMap_comp hSq U)).op
            (ι₁.pullbackSections F (j ⁻¹ᵁ U) gU) := by
        have hev := congrArg (fun φ ↦ φ.app U gU)
          (homEquiv_modulePullbackPushforwardComparison hSq F)
        rw [Adjunction.homEquiv_unit] at hev
        simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hev
        have hL := congrArg (fun x ↦ cmp.val.app (op Uan) x)
          (LocallyRingedSpace.Hom.pullbackSections_apply ι₂ jF U gU)
        have hR := (modulePushforwardSquareIso_inv_app_val_app_apply hSq
          ((modulePullback ι₁).obj F) (op U)
          (((modulePullbackPushforwardAdjunction ι₁).unit.app F).app (j ⁻¹ᵁ U) gU)).trans
          (congrArg (((modulePullback ι₁).obj F).val.presheaf.map
              (eqToHom (eq_opensMap_comp hSq U)).op)
            (LocallyRingedSpace.Hom.pullbackSections_apply ι₁ F (j ⁻¹ᵁ U) gU).symm)
        exact hL.trans (hev.trans hR)
      have hpush : ePfApply (TopCat.Presheaf.germ
            ((SheafOfModules.pushforward (F := Opens.map jAn.base) jAn.toRingCatSheafHom).obj
              ((modulePullback ι₁).obj F)).val.presheaf
            Uan (jAn.base p) hqU (cmp.val.app (op Uan) (ι₂.pullbackSections jF U gU))) =
          TopCat.Presheaf.germ ((modulePullback ι₁).obj F).val.presheaf
            ((Opens.map jAn.base).obj Uan) p hqU
            (cmp.val.app (op Uan) (ι₂.pullbackSections jF U gU)) := by
        have he : ePf.hom = TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0}
            jAn.base ((modulePullback ι₁).obj F).val.presheaf p :=
          TauCeti.Topology.pushforwardStalkIso_hom_app jAn.base hInd p
            (toSh₁.obj ((modulePullback ι₁).obj F))
        dsimp only [ePfApply]; rw [he]
        exact ConcreteCategory.congr_hom
          (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} jAn.base
            ((modulePullback ι₁).obj F).val.presheaf Uan p hqU) _
      have hpb_eq : ι₁.pullbackSections F (j ⁻¹ᵁ U) gU =
          ((modulePullback ι₁).obj F).val.presheaf.map ((Opens.map ι₁.base).map (eqToHom hJU)).op
            (ι₁.pullbackSections F V₀ (T.gen i)) :=
        pullbackSections_map ι₁ F hJU.le (T.gen i)
      refine hpush.trans ?_
      rw [hcmp_sec, hpb_eq]
      have hpU : p ∈ (Opens.map ι₁.base).obj (j ⁻¹ᵁ U) := by
        change p.toScheme ∈ j ⁻¹ᵁ U; rwa [hJU]
      exact (TopCat.Presheaf.germ_res_apply ((modulePullback ι₁).obj F).val.presheaf
          (eqToHom (eq_opensMap_comp hSq U)) p hqU _).trans
        (TopCat.Presheaf.germ_res_apply ((modulePullback ι₁).obj F).val.presheaf
          ((Opens.map ι₁.base).map (eqToHom hJU)) p hpU _)
    have hformula : ∀ r : Z₂.presheaf.stalk (jAn.base p),
        ePfApply (lrsStalkMap cmp (jAn.base p) (r • γY)) = (jAn.stalkMap p).hom r • γX := fun r ↦ by
      rw [(lrsStalkMap cmp (jAn.base p)).map_smul]
      exact (pushforwardStalkIso_smul jAn hInd ((modulePullback ι₁).obj F) p r _).trans
        (congrArg ((jAn.stalkMap p).hom r • ·) hcmp_gen)
    rw [← lrsStalkMap_eq_stalkFunctor cmp (jAn.base p)]
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨r₁, rfl⟩ := hγY_surj x₁
      obtain ⟨r₂, rfl⟩ := hγY_surj x₂
      have h0 : lrsStalkMap cmp (jAn.base p) ((r₁ - r₂) • γY) = 0 := by
        rw [sub_smul, map_sub, hx, sub_self]
      have h1 : (jAn.stalkMap p).hom (r₁ - r₂) • γX = 0 :=
        (hformula (r₁ - r₂)).symm.trans ((congrArg ePfApply h0).trans (map_zero ePf.hom.hom))
      have hker_mem : r₁ - r₂ ∈ RingHom.ker (jAn.stalkMap p).hom :=
        hγX_bij.1 (h1.trans (zero_smul _ _).symm)
      rw [ker_stalkMap_projectiveSubmanifoldLRSHom X d j p] at hker_mem
      let ann : Ideal (Z₂.presheaf.stalk (jAn.base p)) :=
        LinearMap.ker (LinearMap.toSpanSingleton (Z₂.presheaf.stalk (jAn.base p)) _ γY)
      have hle : Ideal.map
          (((projectiveSpace ℂ n).presheaf.stalkSpecializes (specializes_of_eq hbase_eq) ≫
            ι₂.stalkMap (jAn.base p)).hom)
          (RingHom.ker (j.stalkMap p.toScheme).hom) ≤ ann :=
        Ideal.map_le_iff_le_comap.mpr fun a ha ↦
          ker_stalkMap_smul_germ_pushforward_eq_zero j ι₂ F U gU p.toScheme (jAn.base p)
            hbase_eq hqU a ha
      have hsub0 : (r₁ - r₂) • γY = 0 := hle hker_mem
      rwa [sub_smul, sub_eq_zero] at hsub0
    · obtain ⟨s, hs⟩ := hγX_bij.2 (ePfApply z)
      obtain ⟨r, hr⟩ := surjective_stalkMap_projectiveSubmanifoldLRSHom X d j p s
      exact ⟨r • γY, hePf_bij.1 ((hformula r).trans ((congrArg (· • γX) hr).trans hs))⟩
  · have hNotMem : q ∉ closure (Set.range jAn.base) := by
      have hcl : IsClosed (Set.range jAn.base) :=
        (isClosedEmbedding_projectiveSubmanifoldMap j).isClosed_range
      rwa [hcl.closure_eq]
    have hTargetSub : Subsingleton _ := AddCommGrpCat.subsingleton_of_isZero
      (TauCeti.Topology.isZero_stalk_pushforward_of_notMem_closure_range
        jAn.base (toSh₁.obj ((modulePullback ι₁).obj F)) hNotMem)
    have hqNotRange : ι₂.base q ∉ Set.range j.base := fun hmem ↦ by
      have hmemAn : cpnToAnalytification n q ∈ Set.range (j.analytificationMap (K := ℂ)) := by
        rw [j.range_analytificationMap_of_isClosedImmersion]; exact hmem
      obtain ⟨p, hp⟩ := hmemAn
      refine hq_mem ⟨p, (cpnAnalytificationHomeomorph n).injective ?_⟩
      change cpnToAnalytification n (projectiveSubmanifoldMap j p) = cpnToAnalytification n q
      rw [cpnToAnalytification_projectiveSubmanifoldMap, hp]
    let U : (projectiveSpace ℂ n).Opens :=
      ⟨(Set.range j.base)ᶜ, j.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hQ0 : ∀ W ≤ U, Subsingleton Γ((Scheme.Modules.pushforward j).obj F, W) := fun W hWU ↦ by
      have hEmpty : j ⁻¹ᵁ W = ⊥ := by ext x; exact ⟨fun hx ↦ hWU hx ⟨x, rfl⟩, False.elim⟩
      let shF : TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat := ⟨F.presheaf, F.isSheaf⟩
      exact AddCommGrpCat.subsingleton_of_isZero (shF.isTerminalOfEqEmpty hEmpty).isZero
    have hSrcSub : Subsingleton _ := subsingleton_stalk_modulePullback_of_subsingleton_le ι₂
      ((Scheme.Modules.pushforward j).obj F) U hQ0 q hqNotRange
    exact ⟨fun a b _ ↦ hSrcSub.elim a b, fun z ↦ ⟨0, hTargetSub.elim _ z⟩⟩

/-- **Serre GAGA for invertible sheaves along a projective embedding**: for a closed immersion
`j : X ⟶ projectiveSpace ℂ n` of a smooth `ℂ`-scheme `X` of relative dimension `d` over `Spec ℂ`,
assuming higher analytic cohomology of `𝒪_{ℂℙᵏ}` vanishes for `k ≤ n`, the cohomology comparison
homomorphism `gagaComparison (smoothAnalytificationComparison X d) F q` is bijective for every
invertible sheaf `F` on `X` and every degree `q : ℕ`. -/
theorem bijective_gagaComparison_of_isInvertible
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] [IsClosedImmersion j]
    (hVan : ∀ k ≤ n, ∀ r : ℕ, 0 < r →
      Subsingleton (CategoryTheory.Sheaf.H.{0}
        ((SheafOfModules.toSheaf.{0}
          (holomorphicLocallyRingedSpace (Fin k → ℂ)
            (TauCeti.ComplexProjectiveSpace k)).toSheafedSpace.ringCatSheaf).obj
          (SheafOfModules.unit
            (holomorphicLocallyRingedSpace (Fin k → ℂ)
              (TauCeti.ComplexProjectiveSpace k)).toSheafedSpace.ringCatSheaf)) r))
    (F : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X F] (q : ℕ) :
    Function.Bijective (gagaComparison (smoothAnalytificationComparison X d) F q) := by
  have _ : F.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (R := X.ringCatSheaf) (M := F)
  have _ : F.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation F
  have _ : F.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation F
  have _ : IsLocallyNoetherian (projectiveSpace ℂ n) := isLocallyNoetherian_projectiveSpace ℂ n
  have _ : ((Scheme.Modules.pushforward j).obj F).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward F j
  have _ : ((Scheme.Modules.pushforward j).obj F).IsFinitePresentation :=
    Scheme.Modules.isFinitePresentation_pushforward_of_isFinite j F
  have _ : ((Scheme.Modules.pushforward j).obj F).IsFiniteType :=
    SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _
  have _ := isIso_projectiveSubmanifoldBaseChange_of_isInvertible X d j F
  exact (bijective_gagaComparison_pushforward_iff
    (projectiveSubmanifoldLRSHom_comp_projectiveSpaceComparison X d j)
    j.isClosedEmbedding (isClosedEmbedding_projectiveSubmanifoldMap j) F q).mp
    (bijective_gagaComparison_projectiveSpace n hVan ((Scheme.Modules.pushforward j).obj F) q)

/-- **Serre GAGA for invertible sheaves on smooth projective `ℂ`-schemes**: assuming higher
analytic cohomology of `𝒪_{ℂℙᵏ}` vanishes for all `k : ℕ`, `gagaComparison` on
`smoothAnalytificationComparison X d` is bijective for every invertible sheaf `F` on `X` and every
degree `q : ℕ`. -/
theorem bijective_gagaComparison_of_isProjectiveOver_isInvertible
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    (hVan : ∀ k : ℕ, ∀ r : ℕ, 0 < r →
      Subsingleton (CategoryTheory.Sheaf.H.{0}
        ((SheafOfModules.toSheaf.{0}
          (holomorphicLocallyRingedSpace (Fin k → ℂ)
            (TauCeti.ComplexProjectiveSpace k)).toSheafedSpace.ringCatSheaf).obj
          (SheafOfModules.unit
            (holomorphicLocallyRingedSpace (Fin k → ℂ)
              (TauCeti.ComplexProjectiveSpace k)).toSheafedSpace.ringCatSheaf)) r))
    (F : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X F] (q : ℕ) :
    Function.Bijective (gagaComparison (smoothAnalytificationComparison X d) F q) := by
  obtain ⟨n, j, hjClosed, hjOver⟩ := exists_isClosedImmersion_projectiveSpace_of_isProjectiveOver X
  exact bijective_gagaComparison_of_isInvertible X d j (fun k _ ↦ hVan k) F q

end BaseChangeAndGAGA

/-! ### 4. Density and nonvanishing of analytified regular sections -/

section RegularSectionNonvanishing

private lemma exists_mem_nonvanishingLocus_of_isRegularSection
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (hs : L.IsRegularSection s)
    (p : X.Analytification ℂ) {W : Set (X.Analytification ℂ)} (hW : W ∈ 𝓝 p) :
    ∃ p' ∈ W, (smoothAnalytificationComparison X d).base p' ∈ L.obj.nonvanishingLocus s := by
  let ι := smoothAnalytificationComparison X d
  let Z := holomorphicLocallyRingedSpace (Fin d → ℂ) (X.Analytification ℂ)
  let H := analytifyLineBundle ι L
  let T := compatibleTrivialization ι L
  obtain ⟨i₀, hp₀⟩ := H.exists_mem_cover p
  let U₀ : X.Opens := T.openX i₀
  have hpU₀ : ι.base p ∈ U₀ := T.mem_openX i₀ hp₀
  let rAlg : Γ(X, U₀) := T.coord i₀ le_rfl (L.obj.presheaf.map U₀.leTop.op s)
  have hgerm_alg_ne : X.presheaf.germ U₀ (ι.base p) hpU₀ rAlg ≠ 0 := by
    intro h0
    obtain ⟨V, hpV, iV, _, hres⟩ := X.presheaf.germ_eq (ι.base p) hpU₀ hpU₀ rAlg 0
      (h0.trans (map_zero _).symm)
    rw [map_zero] at hres
    have hVU₀ : V ≤ U₀ := leOfHom iV
    have hcoord0 : T.coord i₀ hVU₀ (L.obj.presheaf.map V.leTop.op s) = 0 := by
      have hmap := T.coord_map i₀ hVU₀ le_rfl (L.obj.presheaf.map U₀.leTop.op s)
      have hres_s : L.obj.presheaf.map (homOfLE hVU₀).op (L.obj.presheaf.map U₀.leTop.op s) =
          L.obj.presheaf.map V.leTop.op s := by
        rw [← ConcreteCategory.comp_apply, ← L.obj.presheaf.map_comp]; rfl
      rw [hres_s] at hmap
      have hiV : homOfLE hVU₀ = iV := Subsingleton.elim _ _
      rw [hiV] at hmap
      exact hmap.trans hres
    have hsV0 : L.obj.presheaf.map V.leTop.op s = 0 := by
      rw [T.eq_coord_smul i₀ hVU₀ (L.obj.presheaf.map V.leTop.op s), hcoord0, zero_smul]
    have h10 : (1 : Γ(X, V)) = 0 :=
      (InvertibleSheaf.isRegularSection_iff_forall_injective_smul L s).mp hs V
        (by simp only [hsV0, smul_zero])
    have hst10 : (1 : X.presheaf.stalk (ι.base p)) = 0 := by
      have := congrArg (X.presheaf.germ V (ι.base p) hpV) h10
      simpa only [map_one, map_zero] using this
    exact one_ne_zero hst10
  let f : Z.presheaf.obj (op ((Opens.map ι.base).obj U₀)) := ι.c.app (op U₀) rAlg
  have hgerm_an_ne : Z.presheaf.germ ((Opens.map ι.base).obj U₀) p hpU₀ f ≠ 0 := fun h0 ↦ by
    have hst0 : (ι.stalkMap p).hom (X.presheaf.germ U₀ (ι.base p) hpU₀ rAlg) = 0 :=
      (LocallyRingedSpace.stalkMap_germ_apply ι U₀ p hpU₀ rAlg).trans h0
    exact hgerm_alg_ne (injective_stalkMap_smoothAnalytificationComparison X d p
      (hst0.trans (map_zero _).symm))
  obtain ⟨W₁, hW₁_sub, hW₁_open, hpW₁⟩ := mem_nhds_iff.mp hW
  let W₀ : Opens (X.Analytification ℂ) := ⟨W₁, hW₁_open⟩ ⊓ H.cover i₀
  have hpW₀ : p ∈ W₀ := ⟨hpW₁, hp₀⟩
  have hW₀U₀ : W₀ ≤ (Opens.map ι.base).obj U₀ := fun _ hx ↦ T.mem_openX i₀ hx.2
  have hex : ∃ (p' : X.Analytification ℂ) (hp' : p' ∈ W₀), f.1 ⟨p', hW₀U₀ hp'⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hf0 : Z.presheaf.map (homOfLE hW₀U₀).op f = 0 :=
      Subtype.ext <| funext fun x ↦ hall x.1 x.2
    exact hgerm_an_ne
      ((TopCat.Presheaf.germ_res_apply Z.presheaf (homOfLE hW₀U₀) p hpW₀ f).symm.trans
        (by rw [hf0, map_zero]))
  obtain ⟨p', hp'W₀, hp'_ne⟩ := hex
  refine ⟨p', hW₁_sub hp'W₀.1, (T.globalSection_sec_ne_zero_iff s i₀ ⟨p', hp'W₀.2⟩).mp ?_⟩
  rw [T.globalSection_sec s i₀ ⟨p', hp'W₀.2⟩]
  exact hp'_ne

/-- On a smooth projective `ℂ`-scheme `X`, for any invertible sheaf `L` and regular global section
`s` of `L^{⊗ m}`, every neighborhood of any point `p : X.Analytification ℂ` contains a point where
the analytified section `analytifyGlobalSectionNpow` is nonvanishing in every local chart. -/
theorem exists_mem_analytifyGlobalSectionNpow_ne_zero
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    (L : InvertibleSheaf X) (m : ℕ) (s : Γ((L.npow m).obj, ⊤))
    (hs : (L.npow m).IsRegularSection s) (p : X.Analytification ℂ)
    {W : Set (X.Analytification ℂ)} (hW : W ∈ 𝓝 p) :
    ∃ p' ∈ W, ∀ (i : ((analytifyLineBundle (smoothAnalytificationComparison X d) L).npow m).ι)
      (hi : p' ∈ ((analytifyLineBundle (smoothAnalytificationComparison X d) L).npow m).cover i),
      (analytifyGlobalSectionNpow (smoothAnalytificationComparison X d) L m s).sec i ⟨p', hi⟩ ≠
        0 := by
  obtain ⟨p', hp'W, hp'L⟩ :=
    exists_mem_nonvanishingLocus_of_isRegularSection X d (L.npow m) s hs p hW
  exact ⟨p', hp'W, fun i hi ↦ (analytifyGlobalSectionNpow_sec_ne_zero_iff
    (smoothAnalytificationComparison X d) L m s i ⟨p', hi⟩).mpr hp'L⟩

/-- The nonvanishing locus of `analytifyGlobalSectionNpow` for a regular section `s` of `L^{⊗ m}`
is dense in `X.Analytification ℂ`. -/
theorem dense_nonvanishing_analytifyGlobalSectionNpow
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    (L : InvertibleSheaf X) (m : ℕ) (s : Γ((L.npow m).obj, ⊤))
    (hs : (L.npow m).IsRegularSection s) :
    Dense { p : X.Analytification ℂ |
      ∀ (i : ((analytifyLineBundle (smoothAnalytificationComparison X d) L).npow m).ι)
        (hi : p ∈ ((analytifyLineBundle (smoothAnalytificationComparison X d) L).npow m).cover i),
        (analytifyGlobalSectionNpow (smoothAnalytificationComparison X d) L m s).sec i ⟨p, hi⟩ ≠
          0 } := by
  rw [dense_iff_inter_open]
  intro U hU ⟨p, hp⟩
  obtain ⟨p', hp'U, hp'_ne⟩ :=
    exists_mem_analytifyGlobalSectionNpow_ne_zero X d L m s hs p (hU.mem_nhds hp)
  exact ⟨p', hp'U, hp'_ne⟩

/-- On a smooth projective `ℂ`-scheme `X` with nonempty analytification, the analytification
`analytifyGlobalSectionNpow` of any regular global section `s` of `L^{⊗ m}` is nonvanishing at some
point `p : X.Analytification ℂ` (in every chart containing `p`). -/
theorem exists_analytifyGlobalSectionNpow_ne_zero
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    [Nonempty (X.Analytification ℂ)]
    (L : InvertibleSheaf X) (m : ℕ) (s : Γ((L.npow m).obj, ⊤))
    (hs : (L.npow m).IsRegularSection s) :
    ∃ p : X.Analytification ℂ,
      ∀ (i : ((analytifyLineBundle (smoothAnalytificationComparison X d) L).npow m).ι)
        (hi : p ∈ ((analytifyLineBundle (smoothAnalytificationComparison X d) L).npow m).cover i),
        (analytifyGlobalSectionNpow (smoothAnalytificationComparison X d) L m s).sec i ⟨p, hi⟩ ≠
          0 := by
  obtain ⟨p₀⟩ := ‹Nonempty (X.Analytification ℂ)›
  obtain ⟨p, -, hp⟩ :=
    exists_mem_analytifyGlobalSectionNpow_ne_zero X d L m s hs p₀ Filter.univ_mem
  exact ⟨p, hp⟩

/-- On a smooth projective `ℂ`-scheme `X` with nonempty analytification, the analytification
`analytifyGlobalSectionNpow` of any regular global section `s` of `L^{⊗ m}` is nonzero. -/
theorem analytifyGlobalSectionNpow_ne_zero
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    [Nonempty (X.Analytification ℂ)]
    (L : InvertibleSheaf X) (m : ℕ) (s : Γ((L.npow m).obj, ⊤))
    (hs : (L.npow m).IsRegularSection s) :
    analytifyGlobalSectionNpow (smoothAnalytificationComparison X d) L m s ≠ 0 := by
  intro h0
  obtain ⟨p, hp⟩ := exists_analytifyGlobalSectionNpow_ne_zero X d L m s hs
  obtain ⟨i, hi⟩ :=
    ((analytifyLineBundle (smoothAnalytificationComparison X d) L).npow m).exists_mem_cover p
  exact hp i hi (by rw [h0]; rfl)

/-- Variant of `exists_analytifyGlobalSectionNpow_ne_zero` assuming `[Nonempty X]`. -/
theorem exists_analytifyGlobalSectionNpow_ne_zero_of_nonempty
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ] [Nonempty X]
    (L : InvertibleSheaf X) (m : ℕ) (s : Γ((L.npow m).obj, ⊤))
    (hs : (L.npow m).IsRegularSection s) :
    ∃ p : X.Analytification ℂ,
      ∀ (i : ((analytifyLineBundle (smoothAnalytificationComparison X d) L).npow m).ι)
        (hi : p ∈ ((analytifyLineBundle (smoothAnalytificationComparison X d) L).npow m).cover i),
        (analytifyGlobalSectionNpow (smoothAnalytificationComparison X d) L m s).sec i ⟨p, hi⟩ ≠
          0 := by
  have _ : Nonempty (X.Analytification ℂ) := nonempty_analytification_of_nonempty X
  exact exists_analytifyGlobalSectionNpow_ne_zero X d L m s hs

/-- Variant of `analytifyGlobalSectionNpow_ne_zero` assuming `[Nonempty X]`. -/
theorem analytifyGlobalSectionNpow_ne_zero_of_nonempty
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ] [Nonempty X]
    (L : InvertibleSheaf X) (m : ℕ) (s : Γ((L.npow m).obj, ⊤))
    (hs : (L.npow m).IsRegularSection s) :
    analytifyGlobalSectionNpow (smoothAnalytificationComparison X d) L m s ≠ 0 := by
  have _ : Nonempty (X.Analytification ℂ) := nonempty_analytification_of_nonempty X
  exact analytifyGlobalSectionNpow_ne_zero X d L m s hs

/-- The nonvanishing locus of `analytifyGlobalSection` for a regular section `s` of `L` is dense in
`X.Analytification ℂ`. -/
theorem dense_nonvanishing_analytifyGlobalSection
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (hs : L.IsRegularSection s) :
    Dense { p : X.Analytification ℂ |
      ∀ (i : (analytifyLineBundle (smoothAnalytificationComparison X d) L).ι)
        (hi : p ∈ (analytifyLineBundle (smoothAnalytificationComparison X d) L).cover i),
        (analytifyGlobalSection (smoothAnalytificationComparison X d) L s).sec i ⟨p, hi⟩ ≠ 0 } := by
  rw [dense_iff_inter_open]
  intro U hU ⟨p, hp⟩
  obtain ⟨p', hp'U, hp'L⟩ :=
    exists_mem_nonvanishingLocus_of_isRegularSection X d L s hs p (hU.mem_nhds hp)
  exact ⟨p', hp'U, fun i hi ↦ (analytifyGlobalSection_sec_ne_zero_iff
    (smoothAnalytificationComparison X d) L s i ⟨p', hi⟩).mpr hp'L⟩

/-- On a smooth projective `ℂ`-scheme `X` with nonempty analytification, the analytification
`analytifyGlobalSection` of any regular global section `s` of `L` is nonzero. -/
theorem analytifyGlobalSection_ne_zero
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    [Nonempty (X.Analytification ℂ)]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (hs : L.IsRegularSection s) :
    analytifyGlobalSection (smoothAnalytificationComparison X d) L s ≠ 0 := by
  intro h0
  obtain ⟨p₀⟩ := ‹Nonempty (X.Analytification ℂ)›
  obtain ⟨p, -, hpL⟩ :=
    exists_mem_nonvanishingLocus_of_isRegularSection X d L s hs p₀ Filter.univ_mem
  obtain ⟨i, hi⟩ := (analytifyLineBundle (smoothAnalytificationComparison X d) L).exists_mem_cover p
  exact (analytifyGlobalSection_sec_ne_zero_iff
    (smoothAnalytificationComparison X d) L s i ⟨p, hi⟩).mpr hpL (by rw [h0]; rfl)

end RegularSectionNonvanishing

end

end AlgebraicGeometry.Kollar
