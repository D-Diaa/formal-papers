/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.DvrSmoothingRank
public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.CohenMacaulay
public import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
public import TauCeti.AlgebraicGeometry.Curves.Node.Normalization
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient
public import TauCeti.RingTheory.SerreCondition.Basic
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import Mathlib.RingTheory.PowerSeries.Inverse
import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveFiniteness
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.RingTheory.Flat.NonZeroDivisors
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Projective Cohomology Finiteness, Prestable Connectedness, and DVR Base Change

This module establishes general scheme-cohomological tools over Noetherian rings, fields, and
discrete valuation rings under standard Lean axioms:

1. **Cohomology finiteness on projective schemes and flatness of sections**
   (`moduleFinite_cohomology_proj`, `flat_sections_of_isFiniteLocallyFree`): over a Noetherian
   commutative ring `A`, every quasicoherent finite-type sheaf on `Proj (A[Z]/J)` has finitely
   generated `A`-cohomology in every degree `n`; over any base `Spec R`, flat structure morphism
   and finite local freeness yield `R`-flat sections on every affine open.
2. **Reducedness and geometric connectedness of prestable curves** (`isReduced_of_prestable`,
   `finrank_cohomology_zero_trivial_eq_one_of_prestable`,
   `connectedSpace_of_finrank_cohomology_zero_trivial_eq_one`,
   `geometricallyConnected_of_finrank_cohomology_zero_trivial_eq_one`).
3. **DVR Euler characteristic invariance, `H⁰` upper semicontinuity, and `H¹` vanishing transfer**
   (`powerSeriesQuotMaximalEquiv`, `dvr_twoAffine_eulerCharBelow_and_finrank_zero`,
   `subsingleton_cohomology_one_genericFiber_of_specialFiber`).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial PowerSeries Module
open scoped _root_.AlgebraicGeometry TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PaperLib.AlgebraicGeometry.BrillNoetherModuli

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.BrillNoetherModuli
open _root_.AlgebraicGeometry

universe u

/-! ### Section 1: Cohomology Finiteness on `Proj` and Flatness of Sections -/

section CohomologyFinitenessAndFlatness

private def quotientFactorGradedHom' {A : Type u} [CommRing A] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) :
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)).quotientGrading →+*ᵍ
      J.quotientGrading where
  toRingHom := Ideal.Quotient.factor bot_le
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hp

private lemma quotientFactorGradedHom'_surjective {A : Type u} [CommRing A] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) :
    Function.Surjective (quotientFactorGradedHom' J) :=
  Ideal.Quotient.factor_surjective bot_le

private def projClosedImmersion' {A : Type u} [CommRing A] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) :
    Proj J.quotientGrading ⟶ projectiveSpace A r :=
  Proj.map (quotientFactorGradedHom' J)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (quotientFactorGradedHom'_surjective J))

private instance isClosedImmersion_projClosedImmersion' {A : Type u} [CommRing A] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) :
    IsClosedImmersion (projClosedImmersion' J) :=
  Proj.isClosedImmersion_map _ _ (quotientFactorGradedHom'_surjective J)

private instance isOver_projClosedImmersion' {A : Type u} [CommRing A] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)) :
    (projClosedImmersion' J).IsOver (Spec (.of A)) where
  comp_over := by
    change Proj.map _ _ ≫ Proj.toSpecCoeff _ = Proj.toSpecCoeff _
    refine Proj.map_toSpecCoeff _ (quotientFactorGradedHom' J) _ fun a => Subtype.ext ?_
    change Ideal.Quotient.factor bot_le
        (Ideal.Quotient.mk
          (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A)).toIdeal
          (MvPolynomial.C a)) =
      Ideal.Quotient.mk J.toIdeal (MvPolynomial.C a)
    rfl

/-- Over a Noetherian commutative ring `A`, every quasicoherent finite-type sheaf `M` on
`Proj (A[Z]/J)` has finitely generated `A`-cohomology in every degree `n`. -/
theorem moduleFinite_cohomology_proj
    {A : Type u} [CommRing A] [IsNoetherianRing A] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    (M : (Proj J.quotientGrading).Modules)
    [SheafOfModules.IsQuasicoherent.{u, u, u} M]
    [SheafOfModules.IsFiniteType.{u, u, u} M] (n : ℕ) :
    Module.Finite A (Scheme.Modules.Cohomology M n) :=
  PaperLib.AlgebraicGeometry.ProperFiniteness.finite_cohomology_of_isClosedImmersion_projectiveSpace
    (projClosedImmersion' J) M n

/-- On a scheme `X` flat over `Spec R`, the sections of any finite locally free sheaf `M` over an
affine open `U` form a flat `R`-module. -/
theorem flat_sections_of_isFiniteLocallyFree
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [Flat (X ↘ Spec (.of R))]
    (M : X.Modules) (hM : Scheme.Modules.isFiniteLocallyFree X M)
    {U : X.Opens} (hU : IsAffineOpen U) :
    Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op U)) := by
  have _ : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let E : FiniteLocallyFreeSheaf X := ⟨M, hM⟩
  let E' : FiniteLocallyFreeSheaf (Spec Γ(X, U)) :=
    (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E
  have _ : Module.Projective Γ(X, U) (moduleSpecΓFunctor.obj E'.obj) :=
    (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E').2
  have _ : Module.Flat Γ(X, U) (moduleSpecΓFunctor.obj E'.obj) := inferInstance
  let eIso : M.restrict hU.fromSpec ≅ E'.obj :=
    (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app M ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec E).symm
  let eΓ : Γ(M, U) ≃ₗ[Γ(X, U)] moduleSpecΓFunctor.obj E'.obj :=
    (M.fromSpecSectionsEquiv hU).trans (moduleSpecΓFunctor.mapIso eIso).toLinearEquiv
  have _ : Module.Flat Γ(X, U) Γ(M, U) := Module.Flat.of_linearEquiv eΓ
  let _ : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have hflat_app : ((X ↘ Spec (.of R)).appLE ⊤ U le_top).hom.Flat :=
    HasRingHomProperty.appLE @Flat (X ↘ Spec (.of R)) inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
  have hflat_base : ((X.baseRingToStructurePresheaf R).app (op U)).hom.Flat := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    exact (RingHom.Flat.of_bijective (f := (Scheme.ΓSpecIso (.of R)).inv.hom)
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)).comp hflat_app
  have _ : Module.Flat R Γ(X, U) := RingHom.flat_algebraMap_iff.mp hflat_base
  let _ : Module R Γ(M, U) := Scheme.Modules.sectionsBaseModule R M U
  have _ : IsScalarTower R Γ(X, U) Γ(M, U) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.Flat.trans R Γ(X, U) Γ(M, U)

end CohomologyFinitenessAndFlatness

/-! ### Section 2: Reducedness of Prestable Curves and Geometric Connectedness -/

section PrestableReducedAndConnected

/-- Every prestable curve `X` over a field `k` is reduced (Serre's `(R₀)` + `(S₁)`). -/
theorem isReduced_of_prestable (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))] :
    IsReduced X := by
  have _ : X.IsCohenMacaulay := Scheme.IsCohenMacaulay.of_syntomic (n := 1) (X ↘ Spec (.of k))
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have hfin_sing : IsFinite ((X.singularLocus k).subschemeι ≫ (X ↘ Spec (.of k))) :=
    X.isFinite_singularLocus_subschemeι_comp hnodal
  have hsm_reg : IsRegular ((X ↘ Spec (.of k)).smoothLocus.toScheme) :=
    IsRegular.of_smooth ((X ↘ Spec (.of k)).smoothLocus.ι ≫ (X ↘ Spec (.of k)))
  refine (IsReduced.iff_of_openCover X X.affineCover).mpr fun i => ?_
  let Ui := X.affineCover.X i
  let R := Γ(Ui, ⊤)
  let f : Spec R ⟶ X := Ui.isoSpec.inv ≫ X.affineCover.f i
  suffices hred : IsReduced (Spec R) from isReduced_of_isOpenImmersion Ui.isoSpec.hom
  have _ : IsOpenImmersion f := inferInstance
  have _ : SyntomicOfRelativeDimension 1 (f ≫ (X ↘ Spec (.of k))) :=
    IsZariskiLocalAtSource.comp (P := @SyntomicOfRelativeDimension 1) inferInstance _
  have _ : (Spec R).IsCohenMacaulay :=
    Scheme.IsCohenMacaulay.of_syntomic (n := 1) (f ≫ (X ↘ Spec (.of k)))
  have _ : TauCeti.Ring.IsCohenMacaulay R := (Scheme.isCohenMacaulay_Spec_iff R).mp inferInstance
  have hS1 : Module.SatisfiesSerreS 1 R R :=
    TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp inferInstance 1
  have _ : PureRelativeDimension 1 (f ≫ (X ↘ Spec (.of k))) := inferInstance
  have hpure : IsPureDimensional 1 (PrimeSpectrum R) :=
    ((pureRelativeDimension_iff_of_field (f ≫ (X ↘ Spec (.of k)))).mp inferInstance).2
  have hmin_dim : ∀ P ∈ minimalPrimes R, ringKrullDim (R ⧸ P) = 1 :=
    TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure
  have hR0 : Ring.SatisfiesSerreR 0 R := by
    rw [Ring.satisfiesSerreR_iff]
    intro pI hpI_prime hp
    let p : PrimeSpectrum R := ⟨pI, hpI_prime⟩
    have hp_min : p.asIdeal ∈ minimalPrimes R := by
      have h0 : p.asIdeal.height = 0 := le_antisymm hp bot_le
      exact Ideal.height_eq_zero_iff.mp h0
    have hdim1 : ringKrullDim (R ⧸ p.asIdeal) = 1 := hmin_dim p.asIdeal hp_min
    have hnot_sing : f p ∉ (X.singularLocus k).support := by
      intro hsing
      let S_sing := (X.singularLocus k).subscheme
      let ι_sing : S_sing ⟶ X := (X.singularLocus k).subschemeι
      have hmem_range : f p ∈ Set.range ι_sing := by
        rwa [Scheme.IdealSheafData.range_subschemeι]
      obtain ⟨q, hq⟩ := hmem_range
      let g : S_sing ⟶ Spec (.of k) := ι_sing ≫ (X ↘ Spec (.of k))
      have _ : IsFinite g := hfin_sing
      have _ : IsAffine S_sing := isAffine_of_isAffineHom g
      have hfin_app : (g.appTop).hom.Finite := g.finite_appTop
      let φ : k →+* Γ(S_sing, ⊤) :=
        (g.appTop).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
      let _ : Algebra k Γ(S_sing, ⊤) := φ.toAlgebra
      have hφ_fin : φ.Finite :=
        hfin_app.comp (RingHom.Finite.of_surjective _
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
      have _ : Module.Finite k Γ(S_sing, ⊤) := RingHom.finite_algebraMap.mp hφ_fin
      have _ : Algebra.IsIntegral k Γ(S_sing, ⊤) := Algebra.IsIntegral.of_finite k _
      let qSpec : PrimeSpectrum Γ(S_sing, ⊤) := S_sing.isoSpec.hom q
      have hq_max : qSpec.asIdeal.IsMaximal := by
        rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
        have _ : IsDomain (Γ(S_sing, ⊤) ⧸ qSpec.asIdeal) :=
          Ideal.Quotient.isDomain qSpec.asIdeal
        have _ : Algebra.IsIntegral k (Γ(S_sing, ⊤) ⧸ qSpec.asIdeal) :=
          Algebra.IsIntegral.trans (R := k) (A := Γ(S_sing, ⊤))
            (B := Γ(S_sing, ⊤) ⧸ qSpec.asIdeal)
        exact (Algebra.IsIntegral.isField_iff_isField (R := k)
          (S := Γ(S_sing, ⊤) ⧸ qSpec.asIdeal)
          (RingHom.injective (algebraMap k _))).mp (Field.toIsField k)
      have hqSpec_cl : IsClosed ({qSpec} : Set (PrimeSpectrum Γ(S_sing, ⊤))) :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal qSpec).mpr hq_max
      have hq_cl : IsClosed ({q} : Set S_sing) := by
        have hpre : S_sing.isoSpec.hom ⁻¹' ({qSpec} : Set (PrimeSpectrum Γ(S_sing, ⊤))) = {q} := by
          ext y
          simp only [Set.mem_singleton_iff, qSpec]
          exact ⟨fun h => S_sing.isoSpec.hom.homeomorph.injective h, fun h => h ▸ rfl⟩
        rw [← hpre]
        exact hqSpec_cl.preimage S_sing.isoSpec.hom.continuous
      have hfp_cl : IsClosed ({f p} : Set X) := by
        rw [← hq, ← Set.image_singleton]
        exact ι_sing.isClosedMap {q} hq_cl
      have hp_cl : IsClosed ({p} : Set (PrimeSpectrum R)) := by
        have hpre : f ⁻¹' ({f p} : Set X) = ({p} : Set (Spec R)) := by
          ext y
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact ⟨fun h => f.isOpenEmbedding.injective h, fun h => h ▸ rfl⟩
        change IsClosed ({p} : Set (Spec R))
        rw [← hpre]
        exact hfp_cl.preimage f.continuous
      have hp_max : p.asIdeal.IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hp_cl
      have hdim0 : ringKrullDim (R ⧸ p.asIdeal) = 0 :=
        ringKrullDim_eq_zero_of_isField
          (Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mp hp_max)
      rw [hdim0] at hdim1
      exact absurd hdim1 (by decide)
    have hfp_sm : f p ∈ (X ↘ Spec (.of k)).smoothLocus := by
      rwa [X.mem_support_singularLocus_iff_notMem_smoothLocus (R := k) (f p), not_not] at hnot_sing
    have hreg_fp : IsRegularLocalRing (X.presheaf.stalk (f p)) :=
      (isRegularLocalRing_stalk_iff_of_isOpenImmersion
        (X ↘ Spec (.of k)).smoothLocus.ι ⟨f p, hfp_sm⟩).mpr (hsm_reg.isRegularLocalRing_stalk _)
    have hreg_p : IsRegularLocalRing ((Spec R).presheaf.stalk p) :=
      (isRegularLocalRing_stalk_iff_of_isOpenImmersion f p).mp hreg_fp
    exact (isRegularLocalRing_stalk_Spec_iff R p).mp hreg_p
  have _ : IsReduced R :=
    TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.mpr ⟨hR0, hS1⟩
  exact (affine_isReduced_iff R).mpr inferInstance

/-- Over an algebraically closed field `k`, a prestable curve `X` has `dim_k H⁰(X, 𝒪_X) = 1`. -/
theorem finrank_cohomology_zero_trivial_eq_one_of_prestable
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))] :
    Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 := by
  have _ : IsReduced X := isReduced_of_prestable k
  have _ : ConnectedSpace X :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X ↘ Spec (.of k))
  have hbij := X.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace k
  refine finrank_cohomology_zero_trivial_eq_one_of_surjective k ?_
  rw [funext (Scheme.Modules.baseRingToGlobalSections_apply k X)]
  exact hbij.2.comp (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective

/-- If a scheme `Y` over a field `L` satisfies `dim_L H⁰(Y, 𝒪_Y) = 1`, then `Y` is connected. -/
theorem connectedSpace_of_finrank_cohomology_zero_trivial_eq_one
    (L : Type u) [Field L] {Y : Scheme.{u}} [Y.Over (Spec (.of L))]
    (hH0 : Module.finrank L (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 0) = 1) :
    ConnectedSpace Y := by
  let M : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  have hΓ1 :
      let _ : Module L Γ(Y, ⊤) := Scheme.Modules.globalSectionsBaseModule L Y M
      Module.finrank L Γ(Y, ⊤) = 1 := by
    rw [InvertibleSheaf.trivial_obj] at hH0
    have h1 := (Scheme.Modules.finrank_cohomology_congr (X := Y) L
      (TauCeti.SheafOfModules.freePUnitIsoUnit _) 0).symm.trans hH0
    exact (Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections L M).symm.trans h1
  let _ : Module L Γ(Y, ⊤) := Scheme.Modules.globalSectionsBaseModule L Y M
  have hΓ1' : Module.finrank L Γ(Y, ⊤) = 1 := hΓ1
  have hNontriv_top : Nontrivial Γ(Y, ⊤) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.finrank L Γ(Y, ⊤) = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hNonempty : Nonempty Y := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have htop : (⊤ : Y.Opens) = ⊥ := by
      ext y; exact hemp.elim y
    have hsub : Subsingleton Γ(Y, ⊤) := htop ▸ (inferInstance : Subsingleton Γ(Y, ⊥))
    exact not_subsingleton Γ(Y, ⊤) hsub
  have hPreconn : PreconnectedSpace Y := by
    rw [preconnectedSpace_iff_clopen]
    intro S hS
    by_contra hne
    rw [not_or] at hne
    have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hne.1
    have hSc_ne : Sᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro h; exact hne.2 (Set.compl_empty_iff.mp h))
    let U : Y.Opens := ⟨S, hS.isOpen⟩
    let V : Y.Opens := ⟨Sᶜ, hS.isClosed.isOpen_compl⟩
    let W : Bool → Y.Opens := fun b => if b then U else V
    have hW_top : iSup W = ⊤ := by
      apply le_antisymm le_top
      intro y _
      rw [Opens.mem_iSup]
      by_cases hy : y ∈ S
      · exact ⟨true, hy⟩
      · exact ⟨false, hy⟩
    let sec : (b : Bool) → Γ(Y, W b) := fun b => if b then 1 else 0
    have hcompat : ∀ b₁ b₂ : Bool,
        Y.presheaf.map (homOfLE (inf_le_left : W b₁ ⊓ W b₂ ≤ W b₁)).op (sec b₁) =
        Y.presheaf.map (homOfLE (inf_le_right : W b₁ ⊓ W b₂ ≤ W b₂)).op (sec b₂) := by
      intro b₁ b₂
      cases b₁ <;> cases b₂
      · rfl
      · have hemp_inf : W false ⊓ W true = ⊥ := by
          ext y; simp [W, U, V]
        have hsub_inf : Subsingleton Γ(Y, W false ⊓ W true) :=
          hemp_inf ▸ (inferInstance : Subsingleton Γ(Y, ⊥))
        exact Subsingleton.elim _ _
      · have hemp_inf : W true ⊓ W false = ⊥ := by
          ext y; simp [W, U, V]
        have hsub_inf : Subsingleton Γ(Y, W true ⊓ W false) :=
          hemp_inf ▸ (inferInstance : Subsingleton Γ(Y, ⊥))
        exact Subsingleton.elim _ _
      · rfl
    obtain ⟨e_raw, he_res, _⟩ := Y.sheaf.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top)
      hW_top.ge sec hcompat
    let e : Γ(Y, ⊤) := e_raw
    have h1_ne : (1 : Γ(Y, ⊤)) ≠ 0 := one_ne_zero
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : Γ(Y, ⊤)) h1_ne).mp hΓ1' e
    have he_eq : e = Scheme.Modules.baseRingToGlobalSections L Y c := by
      rw [← hc]
      refine (Scheme.Modules.base_smul_globalSections L Y M c
        (show Γ(M, ⊤) from (1 : Γ(Y, ⊤)))).trans ?_
      change Scheme.Modules.baseRingToGlobalSections L Y c * (1 : Γ(Y, ⊤)) = _
      exact mul_one _
    have hc_zero : c = 0 := by
      obtain ⟨yV, hyV⟩ := hSc_ne
      have hresV : Y.presheaf.map (homOfLE le_top : V ⟶ ⊤).op e = 0 := he_res false
      have hgerm : Y.presheaf.germ ⊤ yV trivial e = 0 := by
        rw [← Y.presheaf.germ_res_apply (homOfLE le_top : V ⟶ ⊤) yV hyV e, hresV, map_zero]
      rw [he_eq] at hgerm
      let φy : L →+* Y.presheaf.stalk yV :=
        (Y.presheaf.germ ⊤ yV trivial).hom.comp (Scheme.Modules.baseRingToGlobalSections L Y)
      exact (RingHom.injective φy) (by simpa [φy] using hgerm)
    obtain ⟨yU, hyU⟩ := hS_ne
    have hresU : Y.presheaf.map (homOfLE le_top : U ⟶ ⊤).op e = 1 := he_res true
    have hgermU : Y.presheaf.germ ⊤ yU trivial e = 1 := by
      rw [← Y.presheaf.germ_res_apply (homOfLE le_top : U ⟶ ⊤) yU hyU e, hresU, map_one]
    rw [he_eq, hc_zero, map_zero, map_zero] at hgermU
    exact zero_ne_one hgermU
  exact { toPreconnectedSpace := hPreconn, toNonempty := hNonempty }

/-- A proper scheme `Y` over a field `K` with `dim_K H⁰(Y, 𝒪_Y) = 1` is geometrically connected. -/
theorem geometricallyConnected_of_finrank_cohomology_zero_trivial_eq_one
    (K : Type u) [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    [IsProper (Y ↘ Spec (.of K))]
    (hH0 : Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 0) = 1) :
    GeometricallyConnected (Y ↘ Spec (.of K)) := by
  have _ : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of K))
  have _ : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of K))
  rw [geometricallyConnected_iff]
  intro L _ f P fst snd hpb
  let _ : P.Over (Spec (.of L)) := ⟨snd⟩
  let φ : K →+* L :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom
  let _ : Algebra K L := φ.toAlgebra
  have hf_eq : f = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    have hsq := Scheme.toSpecΓ_naturality f
    have hl : (Spec (.of L)).isoSpec.hom = (Spec (.of L)).toSpecΓ := rfl
    have hk : (Spec (.of K)).isoSpec.hom = (Spec (.of K)).toSpecΓ := rfl
    rw [← hl, ← hk] at hsq
    have hf' : f = (Spec (.of L)).isoSpec.hom ≫ Spec.map f.appTop ≫
        (Spec (.of K)).isoSpec.inv := by
      rw [← Category.assoc, ← hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hf', Scheme.isoSpec_Spec_hom, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hpb' : IsPullback fst (P ↘ Spec (.of L)) (Y ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
    change IsPullback fst snd (Y ↘ Spec (.of K)) _
    simpa only [← hf_eq] using hpb
  have hP0 : Module.finrank L (Scheme.Modules.Cohomology (InvertibleSheaf.trivial P).obj 0) = 1 :=
    (finrank_cohomology_trivial_eq_of_isPullback hpb' 0).trans hH0
  exact connectedSpace_of_finrank_cohomology_zero_trivial_eq_one L hP0

end PrestableReducedAndConnected

/-! ### Section 3: DVR Cohomology Base Change, Euler Characteristic, and `H¹` Vanishing -/

section DvrCohomologyBaseChange

/-- Canonical `k⟦t⟧`-algebra equivalence `k⟦t⟧ ⧸ 𝔪 ≃ₐ[k⟦t⟧] k` induced by `constantCoeff`. -/
@[expose]
def powerSeriesQuotMaximalEquiv (k : Type u) [Field k] :
    let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    (PowerSeries k ⧸ IsLocalRing.maximalIdeal (PowerSeries k)) ≃ₐ[PowerSeries k] k := by
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  have hker : RingHom.ker (PowerSeries.constantCoeff (R := k)) =
      IsLocalRing.maximalIdeal (PowerSeries k) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have hsurj : Function.Surjective (PowerSeries.constantCoeff (R := k)) :=
    fun c => ⟨PowerSeries.C c, PowerSeries.constantCoeff_C c⟩
  refine AlgEquiv.ofRingEquiv
    (f := (Ideal.quotientEquivAlgOfEq (PowerSeries k) hker.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hsurj)) ?_
  intro f
  change PowerSeries.constantCoeff f = PowerSeries.constantCoeff f
  rfl

@[simp]
lemma powerSeriesQuotMaximalEquiv_mk {k : Type u} [Field k] (f : PowerSeries k) :
    powerSeriesQuotMaximalEquiv k (Ideal.Quotient.mk _ f) = PowerSeries.constantCoeff f := rfl

private lemma moduleFinite_of_semilinearEquiv {K₁ K₂ : Type u} [Ring K₁] [Ring K₂]
    {σ : K₁ →+* K₂} {σ' : K₂ →+* K₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module K₁ M₁] [AddCommGroup M₂] [Module K₂ M₂]
    (e : M₁ ≃ₛₗ[σ] M₂) [Module.Finite K₂ M₂] : Module.Finite K₁ M₁ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K₂) (M := M₂)
  let e' : M₂ ≃ₛₗ[σ'] M₁ := e.symm
  refine ⟨⟨s.image e', eq_top_iff.mpr fun x _ => ?_⟩⟩
  have hspan : ∀ y ∈ Submodule.span K₂ (s : Set M₂),
      e' y ∈ Submodule.span K₁ ((s.image e' : Finset M₁) : Set M₁) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [map_smulₛₗ]
      exact Submodule.smul_mem _ _ ha
  have hx := hspan (e x) (hs.symm ▸ Submodule.mem_top)
  simpa only [e', LinearEquiv.symm_apply_apply] using hx

private lemma finrank_eq_of_semilinearEquiv {K₁ K₂ : Type u} [Ring K₁] [Ring K₂]
    {σ : K₁ →+* K₂} {σ' : K₂ →+* K₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module K₁ M₁] [AddCommGroup M₂] [Module K₂ M₂]
    (e : M₁ ≃ₛₗ[σ] M₂) : Module.finrank K₁ M₁ = Module.finrank K₂ M₂ := by
  have hbij : Function.Bijective σ :=
    ⟨Function.LeftInverse.injective (fun _ =>
      RingHomInvPair.comp_apply_eq (σ := σ) (σ' := σ')),
     Function.RightInverse.surjective (fun _ =>
      RingHomInvPair.comp_apply_eq (σ := σ') (σ' := σ))⟩
  have hrk : Module.rank K₁ M₁ = Module.rank K₂ M₂ :=
    rank_eq_of_equiv_equiv σ e.toAddEquiv hbij e.map_smulₛₗ
  rw [Module.finrank, Module.finrank, hrk]

private lemma dvr_twoTerm_finrank_ker_le
    {R C0 C1 : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {t : R} (ht_irr : Irreducible t)
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    (hC0_reg : IsSMulRegular C0 t) (hC1_reg : IsSMulRegular C1 t)
    (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)]
    [Module.Finite (R ⧸ IsLocalRing.maximalIdeal R) (LinearMap.ker (redModMaximal d))] :
    Module.finrank (FractionRing R) (FractionRing R ⊗[R] LinearMap.ker d) ≤
      Module.finrank (R ⧸ IsLocalRing.maximalIdeal R) (LinearMap.ker (redModMaximal d)) := by
  let K := FractionRing R
  let κ := R ⧸ IsLocalRing.maximalIdeal R
  let H0 := LinearMap.ker d
  have hH0_rank := dvr_finrank_quot_sub_ker_eq_fractionRing (M := H0) ht_irr
  have hH0_ker_sub : Subsingleton (LinearMap.ker (LinearMap.lsmul R H0 t)) := by
    refine ⟨fun a b => ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    have ha : t • a.1.1 = 0 := congrArg Subtype.val a.2
    have hb : t • b.1.1 = 0 := congrArg Subtype.val b.2
    exact hC0_reg (ha.trans hb.symm)
  have hkill := killMaximal_of_smul_uniformizer ht_irr
    (M := LinearMap.ker (LinearMap.lsmul R H0 t)) fun x => by
      apply Subtype.ext
      exact x.2
  have hH0_ker0 :
      let _ : Module κ (LinearMap.ker (LinearMap.lsmul R H0 t)) :=
        quotMaximalModuleOfKill hkill
      Module.finrank κ (LinearMap.ker (LinearMap.lsmul R H0 t)) = 0 := by
    let _ : Module κ (LinearMap.ker (LinearMap.lsmul R H0 t)) :=
      quotMaximalModuleOfKill hkill
    exact Module.finrank_zero_of_subsingleton
  have hH0_eq :
      Module.finrank κ (H0 ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R H0))) =
        Module.finrank K (K ⊗[R] H0) := by
    dsimp only [κ, K] at hH0_rank hH0_ker0 ⊢
    rw [hH0_ker0, Nat.cast_zero, sub_zero] at hH0_rank
    exact_mod_cast hH0_rank
  let ιR : (H0 ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R H0))) →ₗ[R]
      LinearMap.ker (redModMaximal d) :=
    Submodule.liftQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R H0))
      { toFun := fun ⟨x, hx⟩ => ⟨Submodule.Quotient.mk x, by
          change Submodule.Quotient.mk (d x) = 0
          rw [LinearMap.mem_ker.mp hx]
          rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (by
        rw [maximalIdeal_smul_top_eq_range_lsmul ht_irr]
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        change Submodule.Quotient.mk (t • x) = 0
        rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht_irr]
        exact ⟨x, rfl⟩)
  let ι : (H0 ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R H0))) →ₗ[κ]
      LinearMap.ker (redModMaximal d) :=
    ιR.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have hι_inj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hmk0 : Submodule.Quotient.mk x =
        (0 : C0 ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R C0))) :=
      congrArg Subtype.val hq
    rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht_irr] at hmk0
    obtain ⟨y, hy⟩ := hmk0
    have hy' : t • y = x := hy
    have hdy : d y = 0 := hC1_reg (by
      change t • d y = t • 0
      rw [smul_zero, ← map_smul, hy']
      exact hx)
    rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht_irr]
    exact ⟨⟨y, hdy⟩, Subtype.ext hy'⟩
  rw [← hH0_eq]
  exact LinearMap.finrank_le_finrank_of_injective hι_inj

/-- **DVR two-affine Euler characteristic invariance and `H⁰` upper semicontinuity.**
On a scheme `𝒳` over a discrete valuation ring `(R, 𝔪, κ)` covered by two affine opens `U, V` with
affine intersection `U ⊓ V`, for any quasicoherent sheaf `M` with finite `R`-cohomology `H⁰, H¹`
and `R`-flat sections over `U, V, U ⊓ V`:
1. `χ_K(𝒳_K, g_K^* M) = χ_κ(𝒳₀, g₀^* M)`, and
2. `dim_K H⁰(𝒳_K, g_K^* M) ≤ dim_κ H⁰(𝒳₀, g₀^* M)`. -/
theorem dvr_twoAffine_eulerCharBelow_and_finrank_zero
    {R κ : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field κ] [Algebra R κ]
    (e_κ : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[R] κ)
    {𝒳 𝒳₀ 𝒳_K : Scheme.{u}}
    [𝒳.Over (Spec (.of R))]
    [CompactSpace 𝒳] [QuasiSeparatedSpace 𝒳]
    [𝒳₀.Over (Spec (.of κ))]
    [𝒳_K.Over (Spec (.of (FractionRing R)))]
    {g₀ : 𝒳₀ ⟶ 𝒳}
    (H₀ : IsPullback g₀ (𝒳₀ ↘ Spec (.of κ)) (𝒳 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R κ))))
    {g_K : 𝒳_K ⟶ 𝒳}
    (H_K : IsPullback g_K (𝒳_K ↘ Spec (.of (FractionRing R))) (𝒳 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))))
    (M : 𝒳.Modules) [M.IsQuasicoherent]
    {U V : 𝒳.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)
    [Module.Finite R (Scheme.Modules.Cohomology M 0)]
    [Module.Finite R (Scheme.Modules.Cohomology M 1)]
    [Module.Finite κ (Scheme.Modules.Cohomology ((Scheme.Modules.pullback g₀).obj M) 0)]
    [Module.Flat R
      (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op U))]
    [Module.Flat R
      (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op V))]
    [Module.Flat R
      (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))] :
    Scheme.Modules.eulerCharBelow (FractionRing R) 𝒳_K
        ((Scheme.Modules.pullback g_K).obj M) 2 =
      Scheme.Modules.eulerCharBelow κ 𝒳₀ ((Scheme.Modules.pullback g₀).obj M) 2 ∧
    Module.finrank (FractionRing R)
        (Scheme.Modules.Cohomology ((Scheme.Modules.pullback g_K).obj M) 0) ≤
      Module.finrank κ
        (Scheme.Modules.Cohomology ((Scheme.Modules.pullback g₀).obj M) 0) := by
  classical
  let K := FractionRing R
  let κ₀ := R ⧸ IsLocalRing.maximalIdeal R
  let _ : Field κ₀ := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  let M₀ := (Scheme.Modules.pullback g₀).obj M
  let M_K := (Scheme.Modules.pullback g_K).obj M
  -- Set up `R`-module structures on sections over `𝒳`, and `κ`-module structures on `𝒳₀`.
  let _ : ∀ W : 𝒳.Opens, Algebra R Γ(𝒳, W) := fun W =>
    ((𝒳.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let _ : ∀ W : 𝒳.Opens, Module R Γ(M, W) := fun W => Scheme.Modules.sectionsBaseModule R M W
  have _ : ∀ W : 𝒳.Opens, IsScalarTower R Γ(𝒳, W) Γ(M, W) :=
    fun _ => .of_algebraMap_smul fun _ _ => rfl
  have _ : ∀ W : 𝒳.Opens, IsScalarTower R Γ(𝒳, ⊤) Γ(M, W) :=
    Scheme.Modules.isScalarTower_sections R M
  have _ := Scheme.Modules.isScalarTower_cohomology R 𝒳 M 0
  have _ := Scheme.Modules.isScalarTower_cohomology R 𝒳 M 1
  let _ : ∀ W' : 𝒳₀.Opens, Algebra κ Γ(𝒳₀, W') := fun W' =>
    ((𝒳₀.baseRingToStructurePresheaf κ).app (op W')).hom.toAlgebra
  let _ : ∀ W' : 𝒳₀.Opens, Module κ Γ(M₀, W') := fun W' =>
    Scheme.Modules.sectionsBaseModule κ M₀ W'
  have _ : ∀ W' : 𝒳₀.Opens, IsScalarTower κ Γ(𝒳₀, W') Γ(M₀, W') :=
    fun _ => .of_algebraMap_smul fun _ _ => rfl
  have _ : ∀ W' : 𝒳₀.Opens, IsScalarTower κ Γ(𝒳₀, ⊤) Γ(M₀, W') :=
    Scheme.Modules.isScalarTower_sections κ M₀
  have _ := Scheme.Modules.isScalarTower_cohomology κ 𝒳₀ M₀ 0
  have _ := Scheme.Modules.isScalarTower_cohomology κ 𝒳₀ M₀ 1
  let _ : ∀ W' : 𝒳₀.Opens, Module R Γ(M₀, W') := fun _ =>
    Module.compHom _ (algebraMap R κ)
  have _ : ∀ W' : 𝒳₀.Opens, IsScalarTower R κ Γ(M₀, W') :=
    fun _ => .of_algebraMap_smul fun _ _ => rfl
  -- Two-term Mayer-Vietoris complex `d : C0 →ₗ[R] C1`.
  let C0 := Γ(M, U) × Γ(M, V)
  let C1 := Γ(M, U ⊓ V)
  let d : C0 →ₗ[R] C1 := (mayerVietorisSectionsDifferenceLinear M U V).restrictScalars R
  obtain ⟨t, ht_irr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have ht_nzd : t ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero ht_irr.ne_zero
  have _ : Module.Flat R Γ(M, U) := ‹_›
  have _ : Module.Flat R Γ(M, V) := ‹_›
  have _ : Module.Flat R Γ(M, U ⊓ V) := ‹_›
  have hC0_reg : IsSMulRegular C0 t := fun a b hab => by
    have hU_reg : IsSMulRegular Γ(M, U) t :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors ht_nzd
    have hV_reg : IsSMulRegular Γ(M, V) t :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors ht_nzd
    exact Prod.ext (hU_reg (congrArg Prod.fst hab)) (hV_reg (congrArg Prod.snd hab))
  have hC1_reg : IsSMulRegular C1 t :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors ht_nzd
  -- Identify `H⁰(𝒳, M) ≃ₗ[R] ker d` and `C1 ⧸ range d ≃ₗ[R] H¹(𝒳, M)`.
  let r₀ : Scheme.Modules.Cohomology M 0 →ₗ[R] C0 :=
    ((mayerVietorisSectionsRestrictionLinear M U V).comp
      (Scheme.Modules.cohomologyZeroLinearEquiv M).toLinearMap).restrictScalars R
  have hr₀_inj : Function.Injective r₀ :=
    mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv_injective M U V hUV
  have hr₀_ex : Function.Exact r₀ d :=
    exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv M U V hUV
  let eH0 : Scheme.Modules.Cohomology M 0 ≃ₗ[R] LinearMap.ker d :=
    LinearEquiv.ofBijective
      { toFun := fun x => ⟨r₀ x, LinearMap.mem_ker.mpr ((hr₀_ex (r₀ x)).mpr ⟨x, rfl⟩)⟩
        map_add' := fun a b => Subtype.ext (map_add r₀ a b)
        map_smul' := fun r a => Subtype.ext (map_smul r₀ r a) }
      ⟨fun a b h => hr₀_inj (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by
         obtain ⟨x, hx⟩ := (hr₀_ex y).mp (LinearMap.mem_ker.mp hy)
         exact ⟨x, Subtype.ext hx⟩⟩
  have hU₁ : Subsingleton (Scheme.Modules.cohomologyOn M 1 U) :=
    Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M hU 0
  have hV₁ : Subsingleton (Scheme.Modules.cohomologyOn M 1 V) :=
    Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M hV 0
  let eH1 : (C1 ⧸ LinearMap.range d) ≃ₗ[R] Scheme.Modules.Cohomology M 1 :=
    (sectionsQuotientLinearEquivCohomologyOne M U V hUV hU₁ hV₁).restrictScalars R
  have _ : Module.Finite R (LinearMap.ker d) := Module.Finite.equiv eH0
  have _ : Module.Finite R (C1 ⧸ LinearMap.range d) := Module.Finite.equiv eH1.symm
  -- Compare `K ⊗_R ker d` and `K ⊗_R (C1 / range d)` with `H⁰(𝒳_K, M_K)` and `H¹(𝒳_K, M_K)`.
  let eK0 : (K ⊗[R] LinearMap.ker d) ≃ₗ[K] Scheme.Modules.Cohomology M_K 0 :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) eH0.symm).trans
      (linearEquivTensorCohomologyZeroPullback H_K M)
  obtain ⟨eK1_raw⟩ := nonempty_linearEquiv_tensor_cohomology_one_pullback H_K M hU hV hInter hUV
  let eK1 : (K ⊗[R] (C1 ⧸ LinearMap.range d)) ≃ₗ[K] Scheme.Modules.Cohomology M_K 1 :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) eH1).trans eK1_raw
  -- Compare `redModMaximal d` with the Mayer-Vietoris difference on `𝒳₀`.
  let U₀ := g₀ ⁻¹ᵁ U
  let V₀ := g₀ ⁻¹ᵁ V
  have _ : IsAffineHom g₀ := MorphismProperty.of_isPullback H₀.flip inferInstance
  have hU₀ : IsAffineOpen U₀ := hU.preimage g₀
  have hV₀ : IsAffineOpen V₀ := hV.preimage g₀
  have hUV₀ : U₀ ⊔ V₀ = ⊤ := by simp [U₀, V₀, ← Scheme.Hom.preimage_sup, hUV]
  have hU₀₁ : Subsingleton (Scheme.Modules.cohomologyOn M₀ 1 U₀) :=
    Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M₀ hU₀ 0
  have hV₀₁ : Subsingleton (Scheme.Modules.cohomologyOn M₀ 1 V₀) :=
    Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M₀ hV₀ 0
  let eBC (W : 𝒳.Opens) (hW : IsAffineOpen W) :
      (Γ(M, W) ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R Γ(M, W)))) ≃ₗ[R]
        Γ(M₀, g₀ ⁻¹ᵁ W) :=
    (TensorProduct.quotTensorEquivQuotSMul Γ(M, W) (IsLocalRing.maximalIdeal R)).symm.trans <|
      (TensorProduct.congr e_κ.toLinearEquiv (LinearEquiv.refl R _)).trans <|
      ((g₀.isBaseChange_pullbackSections M W H₀ hW).equiv.restrictScalars R)
  have heBC_mk (W : 𝒳.Opens) (hW : IsAffineOpen W) (s : Γ(M, W)) :
      eBC W hW (Submodule.Quotient.mk s) = g₀.pullbackSections M W s := by
    change (g₀.isBaseChange_pullbackSections M W H₀ hW).equiv
      ((e_κ 1) ⊗ₜ[R] s) = _
    rw [map_one, IsBaseChange.equiv_tmul, one_smul]
    exact g₀.pullbackSectionsBaseLinear_apply M W H₀.toCommSq s
  let eProdC0 :
      (C0 ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R C0))) ≃ₗ[R]
        (Γ(M, U) ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R Γ(M, U)))) ×
          (Γ(M, V) ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R Γ(M, V)))) :=
    (TensorProduct.quotTensorEquivQuotSMul C0 (IsLocalRing.maximalIdeal R)).symm.trans <|
      (TensorProduct.prodRight R R κ₀ Γ(M, U) Γ(M, V)).trans <|
      LinearEquiv.prodCongr
        (TensorProduct.quotTensorEquivQuotSMul Γ(M, U) (IsLocalRing.maximalIdeal R))
        (TensorProduct.quotTensorEquivQuotSMul Γ(M, V) (IsLocalRing.maximalIdeal R))
  let eC0_R : (C0 ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R C0))) ≃ₗ[R]
      Γ(M₀, U₀) × Γ(M₀, V₀) :=
    eProdC0.trans (LinearEquiv.prodCongr (eBC U hU) (eBC V hV))
  let eC1_R : (C1 ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R C1))) ≃ₗ[R]
      Γ(M₀, U₀ ⊓ V₀) :=
    eBC (U ⊓ V) hInter
  have heC0_mk (a : Γ(M, U)) (b : Γ(M, V)) :
      eC0_R (Submodule.Quotient.mk (a, b)) =
        (g₀.pullbackSections M U a, g₀.pullbackSections M V b) := by
    have hp : eProdC0 (Submodule.Quotient.mk (a, b)) =
        (Submodule.Quotient.mk a, Submodule.Quotient.mk b) := by
      apply eProdC0.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      symm
      change (TensorProduct.quotTensorEquivQuotSMul C0 (IsLocalRing.maximalIdeal R))
        ((TensorProduct.prodRight R R κ₀ _ _).symm
          ((TensorProduct.quotTensorEquivQuotSMul _ _).symm (Submodule.Quotient.mk a),
           (TensorProduct.quotTensorEquivQuotSMul _ _).symm (Submodule.Quotient.mk b))) = _
      rw [TensorProduct.quotTensorEquivQuotSMul_symm_mk,
        TensorProduct.quotTensorEquivQuotSMul_symm_mk,
        TensorProduct.prodRight_symm_tmul,
        ← TensorProduct.quotTensorEquivQuotSMul_symm_mk (M := C0)
          (I := IsLocalRing.maximalIdeal R) (a, b),
        LinearEquiv.apply_symm_apply]
    change (eBC U hU (eProdC0 (Submodule.Quotient.mk (a, b))).1,
      eBC V hV (eProdC0 (Submodule.Quotient.mk (a, b))).2) = _
    rw [hp, heBC_mk U hU a, heBC_mk V hV b]
  have heC1_mk (c : C1) :
      eC1_R (Submodule.Quotient.mk c) = g₀.pullbackSections M (U ⊓ V) c :=
    heBC_mk (U ⊓ V) hInter c
  -- Upgrade `eC0_R`, `eC1_R` to `e_κ`-semilinear equivalences `≃ₛₗ[e_κ.toRingHom]`.
  let σ : κ₀ →+* κ := e_κ.toRingEquiv.toRingHom
  let σ' : κ →+* κ₀ := e_κ.symm.toRingEquiv.toRingHom
  have _ : RingHomInvPair σ σ' := ⟨RingHom.ext e_κ.left_inv, RingHom.ext e_κ.right_inv⟩
  have _ : RingHomInvPair σ' σ := ⟨RingHom.ext e_κ.right_inv, RingHom.ext e_κ.left_inv⟩
  have hσ_surj : Function.Surjective (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) :=
    Ideal.Quotient.mk_surjective
  let eC0 : (C0 ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R C0))) ≃ₛₗ[σ]
      Γ(M₀, U₀) × Γ(M₀, V₀) :=
    { toEquiv := eC0_R.toEquiv
      map_add' := eC0_R.map_add'
      map_smul' := fun c x => by
        obtain ⟨r, rfl⟩ := hσ_surj c
        rw [show σ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r) = algebraMap R κ r from
          e_κ.commutes r]
        change eC0_R (r • x) = (algebraMap R κ r) • eC0_R x
        exact eC0_R.map_smul r x }
  let eC1 : (C1 ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R C1))) ≃ₛₗ[σ]
      Γ(M₀, U₀ ⊓ V₀) :=
    { toEquiv := eC1_R.toEquiv
      map_add' := eC1_R.map_add'
      map_smul' := fun c x => by
        obtain ⟨r, rfl⟩ := hσ_surj c
        rw [show σ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r) = algebraMap R κ r from
          e_κ.commutes r]
        change eC1_R (r • x) = (algebraMap R κ r) • eC1_R x
        exact eC1_R.map_smul r x }
  let d₀ : (Γ(M₀, U₀) × Γ(M₀, V₀)) →ₗ[κ] Γ(M₀, U₀ ⊓ V₀) :=
    (mayerVietorisSectionsDifferenceLinear M₀ U₀ V₀).restrictScalars κ
  have hcomm : ∀ x, eC1 (redModMaximal d x) = d₀ (eC0 x) := by
    intro x
    obtain ⟨⟨a, b⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change eC1_R (Submodule.Quotient.mk (d (a, b))) = d₀ (eC0_R (Submodule.Quotient.mk (a, b)))
    rw [heC1_mk, heC0_mk]
    change g₀.pullbackSections M (U ⊓ V) (mayerVietorisSectionsDifferenceLinear M U V (a, b)) =
      mayerVietorisSectionsDifferenceLinear M₀ U₀ V₀
        (g₀.pullbackSections M U a, g₀.pullbackSections M V b)
    rw [mayerVietorisSectionsDifferenceLinear_apply, mayerVietorisSectionsDifferenceLinear_apply]
    exact g₀.pullbackSections_mayerVietorisSectionsDifference M U V a b
  -- Identify `ker (redModMaximal d) ≃ₛₗ[σ] H⁰(𝒳₀, M₀)` and `coker ≃ₛₗ[σ] H¹(𝒳₀, M₀)`.
  let r₀' : Scheme.Modules.Cohomology M₀ 0 →ₗ[κ] (Γ(M₀, U₀) × Γ(M₀, V₀)) :=
    ((mayerVietorisSectionsRestrictionLinear M₀ U₀ V₀).comp
      (Scheme.Modules.cohomologyZeroLinearEquiv M₀).toLinearMap).restrictScalars κ
  have hr₀'_inj : Function.Injective r₀' :=
    mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv_injective M₀ U₀ V₀ hUV₀
  have hr₀'_ex : Function.Exact r₀' d₀ :=
    exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv M₀ U₀ V₀ hUV₀
  let eKer0 : LinearMap.ker d₀ ≃ₗ[κ] Scheme.Modules.Cohomology M₀ 0 :=
    (LinearEquiv.ofBijective
      { toFun := fun x => ⟨r₀' x, LinearMap.mem_ker.mpr ((hr₀'_ex (r₀' x)).mpr ⟨x, rfl⟩)⟩
        map_add' := fun a b => Subtype.ext (map_add r₀' a b)
        map_smul' := fun r a => Subtype.ext (map_smul r₀' r a) }
      ⟨fun a b h => hr₀'_inj (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by
         obtain ⟨x, hx⟩ := (hr₀'_ex y).mp (LinearMap.mem_ker.mp hy)
         exact ⟨x, Subtype.ext hx⟩⟩).symm
  let eRedKer : LinearMap.ker (redModMaximal d) ≃ₛₗ[σ] LinearMap.ker d₀ :=
    { toFun := fun ⟨x, hx⟩ => ⟨eC0 x, by
        rw [LinearMap.mem_ker, ← hcomm, LinearMap.mem_ker.mp hx, map_zero]⟩
      invFun := fun ⟨y, hy⟩ => ⟨eC0.symm y, by
        rw [LinearMap.mem_ker]
        apply eC1.injective
        rw [map_zero, hcomm, eC0.apply_symm_apply]
        exact LinearMap.mem_ker.mp hy⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (eC0.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (eC0.apply_symm_apply y)
      map_add' := fun a b => Subtype.ext (map_add eC0 a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smulₛₗ eC0 c a.1) }
  let eSpecH0 : LinearMap.ker (redModMaximal d) ≃ₛₗ[σ] Scheme.Modules.Cohomology M₀ 0 :=
    eRedKer.trans eKer0
  let eCoker0 : (Γ(M₀, U₀ ⊓ V₀) ⧸ LinearMap.range d₀) ≃ₗ[κ] Scheme.Modules.Cohomology M₀ 1 :=
    (sectionsQuotientLinearEquivCohomologyOne M₀ U₀ V₀ hUV₀ hU₀₁ hV₀₁).restrictScalars κ
  have hrange_eq : Submodule.map eC1.toLinearMap (LinearMap.range (redModMaximal d)) =
      LinearMap.range d₀ := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨eC0 x, (hcomm x).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨redModMaximal d (eC0.symm w), ⟨eC0.symm w, rfl⟩,
        (hcomm (eC0.symm w)).trans (congrArg d₀ (eC0.apply_symm_apply w))⟩
  let eRedCoker :
      ((C1 ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R C1))) ⧸
          LinearMap.range (redModMaximal d)) ≃ₛₗ[σ]
        (Γ(M₀, U₀ ⊓ V₀) ⧸ LinearMap.range d₀) :=
    Submodule.Quotient.equiv (LinearMap.range (redModMaximal d)) (LinearMap.range d₀) eC1 hrange_eq
  let eSpecH1 :
      ((C1 ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R C1))) ⧸
          LinearMap.range (redModMaximal d)) ≃ₛₗ[σ]
        Scheme.Modules.Cohomology M₀ 1 :=
    eRedCoker.trans eCoker0
  -- Apply `dvr_twoTerm_eulerChar_eq` for part 1!
  have heuler := dvr_twoTerm_eulerChar_eq ht_irr hC0_reg hC1_reg d
  have hdim_spec0 : Module.finrank κ₀ (LinearMap.ker (redModMaximal d)) =
      Module.finrank κ (Scheme.Modules.Cohomology M₀ 0) :=
    finrank_eq_of_semilinearEquiv (σ' := σ') eSpecH0
  have hdim_spec1 :
      Module.finrank κ₀
          ((C1 ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R C1))) ⧸
            LinearMap.range (redModMaximal d)) =
        Module.finrank κ (Scheme.Modules.Cohomology M₀ 1) :=
    finrank_eq_of_semilinearEquiv (σ' := σ') eSpecH1
  have hdim_gen0 : Module.finrank K (K ⊗[R] LinearMap.ker d) =
      Module.finrank K (Scheme.Modules.Cohomology M_K 0) :=
    eK0.finrank_eq
  have hdim_gen1 : Module.finrank K (K ⊗[R] (C1 ⧸ LinearMap.range d)) =
      Module.finrank K (Scheme.Modules.Cohomology M_K 1) :=
    eK1.finrank_eq
  constructor
  · rw [Scheme.Modules.eulerCharBelow_two, Scheme.Modules.eulerCharBelow_two,
      ← hdim_gen0, ← hdim_gen1, ← hdim_spec0, ← hdim_spec1]
    exact heuler.symm
  · have _ : Module.Finite κ₀ (LinearMap.ker (redModMaximal d)) :=
      moduleFinite_of_semilinearEquiv (σ' := σ') eSpecH0
    rw [← hdim_gen0, ← hdim_spec0]
    exact dvr_twoTerm_finrank_ker_le ht_irr hC0_reg hC1_reg d

/-- **`H¹` vanishing transfers from special fiber to total space and generic fiber** on any
two-affine cover over a discrete valuation ring `(R, 𝔪, κ)`, requiring only
`Module.Finite R (H¹(𝒳, M))` (no flatness of `M` needed). -/
theorem subsingleton_cohomology_one_genericFiber_of_specialFiber
    {R κ : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field κ] [Algebra R κ]
    (e_κ : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[R] κ)
    {𝒳 𝒳₀ 𝒳_K : Scheme.{u}}
    [𝒳.Over (Spec (.of R))]
    [𝒳₀.Over (Spec (.of κ))]
    [𝒳_K.Over (Spec (.of (FractionRing R)))]
    {g₀ : 𝒳₀ ⟶ 𝒳}
    (H₀ : IsPullback g₀ (𝒳₀ ↘ Spec (.of κ)) (𝒳 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R κ))))
    {g_K : 𝒳_K ⟶ 𝒳}
    (H_K : IsPullback g_K (𝒳_K ↘ Spec (.of (FractionRing R))) (𝒳 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))))
    (M : 𝒳.Modules) [M.IsQuasicoherent]
    {U V : 𝒳.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)
    [Module.Finite R (Scheme.Modules.Cohomology M 1)]
    (h0 : Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback g₀).obj M) 1)) :
    Subsingleton (Scheme.Modules.Cohomology M 1) ∧
      Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback g_K).obj M) 1) := by
  obtain ⟨e₀⟩ := nonempty_linearEquiv_tensor_cohomology_one_pullback H₀ M hU hV hInter hUV
  have hsub_κ : Subsingleton (κ ⊗[R] Scheme.Modules.Cohomology M 1) :=
    e₀.toEquiv.subsingleton_congr.mpr h0
  let eQ : (Scheme.Modules.Cohomology M 1 ⧸
      (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Scheme.Modules.Cohomology M 1)))) ≃ₗ[R]
      (κ ⊗[R] Scheme.Modules.Cohomology M 1) :=
    (TensorProduct.quotTensorEquivQuotSMul _ (IsLocalRing.maximalIdeal R)).symm.trans
      (TensorProduct.congr e_κ.toLinearEquiv (LinearEquiv.refl R _))
  have hsub_Q : Subsingleton (Scheme.Modules.Cohomology M 1 ⧸
      (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Scheme.Modules.Cohomology M 1)))) :=
    eQ.toEquiv.subsingleton_congr.mpr hsub_κ
  have hle : (⊤ : Submodule R (Scheme.Modules.Cohomology M 1)) ≤
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Scheme.Modules.Cohomology M 1)) := by
    intro w _
    have h0' : Submodule.Quotient.mk w =
        (0 : Scheme.Modules.Cohomology M 1 ⧸
          (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Scheme.Modules.Cohomology M 1)))) :=
      Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp h0'
  have hbot : (⊤ : Submodule R (Scheme.Modules.Cohomology M 1)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R) ⊤
      (Module.Finite.fg_top (R := R)) hle (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
  have hM1 : Subsingleton (Scheme.Modules.Cohomology M 1) := ⟨fun a b => by
    have ha : a ∈ (⊥ : Submodule R _) := hbot ▸ Submodule.mem_top
    have hb : b ∈ (⊥ : Submodule R _) := hbot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at ha hb
    rw [ha, hb]⟩
  exact ⟨hM1, subsingleton_cohomology_one_pullback H_K M hU hV hInter hUV⟩

end DvrCohomologyBaseChange

end PaperLib.AlgebraicGeometry.BrillNoetherModuli
