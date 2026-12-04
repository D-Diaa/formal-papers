/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.Spectrum.Prime.Topology
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.ProjSpaceSlice

/-!
# Local Algebraic and Projective-Space Helpers for Pencil Smoothness

Commutative-algebraic criteria for smoothness and unramifiedness along fibers, affine pullback
tensor identifications, basic geometric properties of `projSpace K g` (smoothness, regularity,
integrality), dominance of finite projections from integral `g`-dimensional varieties to `ℙᵍ`,
and existence of an étale neighborhood of the origin `[1 : 0 : … : 0]` when the zero fiber is
smooth of relative dimension `0`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open HomogeneousLocalization Opposite TopologicalSpace IsLocalRing
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

section LocalCommAlgebra

/-- Local variant of `Algebra.IsSmoothAt.of_formallySmooth_fiber`: if `S` is finitely presented
over `R`, `q` is a prime of `S` lying over `p`, the fiber `κ(p) ⊗_R S` is formally smooth
over `κ(p)`, and the induced local homomorphism `R_p → S_q` is flat, then `S` is smooth over
`R` at `q`. -/
theorem isSmoothAt_of_flat_atPrime_of_formallySmooth_fiber
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] (p : Ideal R) (q : Ideal S)
    [p.IsPrime] [q.IsPrime] [q.LiesOver p]
    [Algebra.FormallySmooth p.ResidueField (p.Fiber S)]
    (hflat : @Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) _ _
      (Localization.AtPrime.algebraOfLiesOver p q).toModule) :
    Algebra.IsSmoothAt R q := by
  let Rp := Localization.AtPrime p
  let Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let Sq := Localization.AtPrime q
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  have : Module.Flat Rp Sq := hflat
  let f : Sp →ₐ[S] Sq := IsLocalization.liftAlgHom
      (M := Algebra.algebraMapSubmonoid S p.primeCompl) (f := Algebra.ofId _ _) (by
    rintro ⟨_, x, hx, rfl⟩
    have hx' : algebraMap R S x ∈ q.primeCompl := by
      simpa [q.over_def p] using hx
    simpa [IsScalarTower.algebraMap_apply R S Sq] using
      IsLocalization.map_units (M := q.primeCompl) Sq ⟨algebraMap R S x, hx'⟩)
  algebraize [f.toRingHom]
  have : IsScalarTower R Sp Sq := .to₁₃₄ _ S _ _
  have : IsScalarTower Rp Sp Sq := .of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have : IsLocalization (Algebra.algebraMapSubmonoid Sp q.primeCompl) Sq :=
    .isLocalization_of_submonoid_le _ _ (Algebra.algebraMapSubmonoid S p.primeCompl) _
      (by rintro _ ⟨x, hx, rfl⟩; simp_all [q.over_def p])
  have : Algebra.FinitePresentation Rp Sp := by
    have : Algebra.IsPushout R Rp S Sp :=
      .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
    exact .equiv (Algebra.IsPushout.equiv R Rp S Sp)
  have : Algebra.FormallySmooth (ResidueField Rp) (ResidueField Rp ⊗[Rp] Sq) := by
    let _ : Algebra S (ResidueField Rp ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    have : Algebra.FormallySmooth (ResidueField Rp)
        ((ResidueField Rp ⊗[R] S) ⊗[S] Sq) :=
      .comp _ (ResidueField Rp ⊗[R] S) _
    let e : ResidueField Rp ⊗[R] S ≃ₐ[S] S ⊗[R] ResidueField Rp :=
      { __ := Algebra.TensorProduct.comm _ _ _, commutes' _ := rfl }
    let e' : (ResidueField Rp ⊗[R] S) ⊗[S] Sq ≃ₐ[R] ResidueField Rp ⊗[Rp] Sq :=
      ((Algebra.TensorProduct.comm _ _ _).restrictScalars R).trans <|
      ((Algebra.TensorProduct.congr (.refl (R := S)) e).restrictScalars R).trans <|
      ((Algebra.TensorProduct.cancelBaseChange _ _ S _ _).restrictScalars R).trans <|
      (Algebra.TensorProduct.comm _ _ _).trans
        (Algebra.TensorProduct.equivOfCompatibleSMul ..)
    have heq : e'.toAlgHom.comp (IsScalarTower.toAlgHom R p.ResidueField _) =
        IsScalarTower.toAlgHom _ _ _ := by ext
    let e'' : (ResidueField Rp ⊗[R] S) ⊗[S] Sq ≃ₐ[ResidueField Rp]
        ResidueField Rp ⊗[Rp] Sq :=
      { __ := e', commutes' r := DFunLike.congr_fun heq r }
    exact .of_equiv e''
  have := Algebra.FormallySmooth.of_formallySmooth_residueField_tensor
    (R := Rp) (S := Sq) (P := Sp) (Algebra.algebraMapSubmonoid _ q.primeCompl)
  exact .comp R Rp Sq

/-- For a surjective ring homomorphism `φ : S →+* T` and a prime ideal `q₀` of `T` contracting
to `q`, the base change `T ⊗_S S_q` is canonically `T`-isomorphic to `T_{q₀}`. -/
noncomputable def tensorLocalizationAtPrimeEquivOfSurjective
    {S T : Type u} [CommRing S] [CommRing T] [Algebra S T]
    (hsurj : Function.Surjective (algebraMap S T))
    (q₀ : Ideal T) [q₀.IsPrime] :
    let q : Ideal S := q₀.comap (algebraMap S T)
    have : q.IsPrime := Ideal.IsPrime.comap (algebraMap S T)
    T ⊗[S] Localization.AtPrime q ≃ₐ[T] Localization.AtPrime q₀ := by
  intro q hq
  let M : Submonoid T := Algebra.algebraMapSubmonoid T q.primeCompl
  have hloc1 : IsLocalization M (T ⊗[S] Localization.AtPrime q) := by
    let _ : Algebra (Localization.AtPrime q) (T ⊗[S] Localization.AtPrime q) :=
      Algebra.TensorProduct.rightAlgebra
    have : Algebra.IsPushout S (Localization.AtPrime q) T
        (T ⊗[S] Localization.AtPrime q) :=
      Algebra.IsPushout.symm inferInstance
    exact (Algebra.isLocalization_iff_isPushout q.primeCompl
      (Localization.AtPrime q)).mpr inferInstance
  have hloc2 : IsLocalization M (Localization.AtPrime q₀) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, s, hs, rfl⟩
      have hs0 : algebraMap S T s ∈ q₀.primeCompl := hs
      exact IsLocalization.map_units (Localization.AtPrime q₀) ⟨algebraMap S T s, hs0⟩
    · intro z
      obtain ⟨⟨t, u, hu⟩, hzu⟩ := IsLocalization.surj q₀.primeCompl z
      obtain ⟨s, rfl⟩ := hsurj u
      have hs : s ∈ q.primeCompl := hu
      exact ⟨⟨t, ⟨algebraMap S T s, s, hs, rfl⟩⟩, hzu⟩
    · intro t₁ t₂ h
      obtain ⟨⟨u, hu⟩, htu⟩ := IsLocalization.exists_of_eq (M := q₀.primeCompl) h
      obtain ⟨s, rfl⟩ := hsurj u
      have hs : s ∈ q.primeCompl := hu
      exact ⟨⟨algebraMap S T s, s, hs, rfl⟩, htu⟩
  exact IsLocalization.algEquiv M (T ⊗[S] Localization.AtPrime q)
    (Localization.AtPrime q₀)

/-- If `ev : R →+* K` is a surjection onto a field `K` and `S` is a finite-type `R`-algebra
whose fiber `K ⊗_R S` is formally unramified over `K`, then `S` is unramified over `R` at
every prime lying over `ker ev`. -/
private theorem mem_unramifiedLocus_of_formallyUnramified_fiber
    {R K S : Type u} [CommRing R] [Field K] [CommRing S]
    [Algebra R K] [Algebra R S] [Algebra.FiniteType R S]
    (hsurj : Function.Surjective (algebraMap R K))
    [Algebra.FormallyUnramified K (K ⊗[R] S)]
    (q : PrimeSpectrum S)
    (hq : q.asIdeal.comap (algebraMap R S) = RingHom.ker (algebraMap R K)) :
    q ∈ Algebra.unramifiedLocus R S := by
  let _ : Algebra S (K ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  let L := q.asIdeal.ResidueField
  have hker_le : ∀ r ∈ RingHom.ker (algebraMap R K),
      ((algebraMap S L).comp (algebraMap R S)) r = 0 := by
    intro r hr
    rw [RingHom.comp_apply]
    have hrq : algebraMap R S r ∈ q.asIdeal := by
      have : r ∈ q.asIdeal.comap (algebraMap R S) := hq.symm ▸ hr
      exact this
    exact Ideal.algebraMap_residueField_eq_zero.mpr hrq
  let eRK : R ⧸ RingHom.ker (algebraMap R K) ≃+* K :=
    RingHom.quotientKerEquivOfSurjective hsurj
  let gKL : K →+* L :=
    (Ideal.Quotient.lift (RingHom.ker (algebraMap R K))
      ((algebraMap S L).comp (algebraMap R S)) hker_le).comp eRK.symm.toRingHom
  let _ : Algebra K L := gKL.toAlgebra
  have hRL : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R L r = gKL (algebraMap R K r)
    have hinv : eRK.symm (algebraMap R K r) = Ideal.Quotient.mk _ r := by
      apply eRK.injective
      rw [RingEquiv.apply_symm_apply]
      rfl
    change algebraMap R L r =
      Ideal.Quotient.lift (RingHom.ker (algebraMap R K))
        ((algebraMap S L).comp (algebraMap R S)) hker_le (eRK.symm (algebraMap R K r))
    rw [hinv, Ideal.Quotient.lift_mk, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply R S L]
  have : Subsingleton (K ⊗[R] Ω[S⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquivBase R K S (K ⊗[R] S)).subsingleton
  have : Subsingleton (L ⊗[K] (K ⊗[R] Ω[S⁄R])) := inferInstance
  have hsub2 : Subsingleton (L ⊗[R] Ω[S⁄R]) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R K K L Ω[S⁄R]).symm.subsingleton
  have hsub3 : Subsingleton (L ⊗[S] Ω[S⁄R]) := by
    have hsurj_map := _root_.TensorProduct.mapOfCompatibleSMul_surjective S R L L Ω[S⁄R]
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hsurj_map a
    obtain ⟨y, rfl⟩ := hsurj_map b
    exact congrArg _ (hsub2.elim x y)
  rw [Algebra.unramifiedLocus_eq_compl_support, Set.mem_compl_iff,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  exact not_nontrivial_iff_subsingleton.mpr hsub3

/-- Extracting the canonical ring isomorphism `K ⊗_R S ≃+* T` from an affine pullback square of
spectra, commuting with both projections. -/
noncomputable def affinePullbackTensorEquiv
    {R K S T : Type u} [CommRing R] [CommRing K] [CommRing S] [CommRing T]
    [Algebra R K] [Algebra R S] [Algebra K T] [Algebra S T]
    (hpb : IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap S T)))
      (Spec.map (CommRingCat.ofHom (algebraMap K T)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :
    { e : K ⊗[R] S ≃+* T //
      (∀ c : K, e (c ⊗ₜ[R] 1) = algebraMap K T c) ∧
      (∀ s : S, e (1 ⊗ₜ[R] s) = algebraMap S T s) } := by
  let iso_sch : Spec (.of T) ≅ Spec (.of (K ⊗[R] S)) :=
    hpb.flip.isoPullback ≪≫
      pullbackSpecIso (CommRingCat.of R) (CommRingCat.of K) (CommRingCat.of S)
  let e_op : op (CommRingCat.of T) ≅ op (CommRingCat.of (K ⊗[R] S)) :=
    Scheme.Spec.preimageIso iso_sch
  let e_cat : CommRingCat.of (K ⊗[R] S) ≅ CommRingCat.of T := e_op.unop
  have he_inv_map : Spec.map e_cat.hom = iso_sch.hom := by
    change Scheme.Spec.map e_op.hom = iso_sch.hom
    exact Scheme.Spec.map_preimage _
  let incL : K →+* K ⊗[R] S := Algebra.TensorProduct.includeLeftRingHom
  let incR : S →+* K ⊗[R] S :=
    AlgHom.toRingHom (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := S))
  have hfst : iso_sch.hom ≫ Spec.map (CommRingCat.ofHom incL) =
      Spec.map (CommRingCat.ofHom (algebraMap K T)) := by
    dsimp only [iso_sch, incL]
    rw [Iso.trans_hom, Category.assoc,
      pullbackSpecIso_hom_fst (CommRingCat.of R) (CommRingCat.of K) (CommRingCat.of S),
      IsPullback.isoPullback_hom_fst]
  have hsnd : iso_sch.hom ≫ Spec.map (CommRingCat.ofHom incR) =
      Spec.map (CommRingCat.ofHom (algebraMap S T)) := by
    dsimp only [iso_sch, incR]
    rw [Iso.trans_hom, Category.assoc]
    erw [pullbackSpecIso_hom_snd (CommRingCat.of R) (CommRingCat.of K) (CommRingCat.of S)]
    exact hpb.flip.isoPullback_hom_snd
  have hleft : e_cat.hom.hom.comp incL = algebraMap K T := by
    have hspec : Spec.map (CommRingCat.ofHom incL ≫ e_cat.hom) =
        Spec.map (CommRingCat.ofHom (algebraMap K T)) := by
      rw [Spec.map_comp, he_inv_map, hfst]
    have hcat : CommRingCat.ofHom incL ≫ e_cat.hom =
        CommRingCat.ofHom (algebraMap K T) :=
      Quiver.Hom.op_inj (Scheme.Spec.map_injective hspec)
    exact congrArg CommRingCat.Hom.hom hcat
  have hright : e_cat.hom.hom.comp incR = algebraMap S T := by
    have hspec : Spec.map (CommRingCat.ofHom incR ≫ e_cat.hom) =
        Spec.map (CommRingCat.ofHom (algebraMap S T)) := by
      rw [Spec.map_comp, he_inv_map, hsnd]
    have hcat : CommRingCat.ofHom incR ≫ e_cat.hom =
        CommRingCat.ofHom (algebraMap S T) :=
      Quiver.Hom.op_inj (Scheme.Spec.map_injective hspec)
    exact congrArg CommRingCat.Hom.hom hcat
  refine ⟨e_cat.commRingCatIsoToRingEquiv, ?_, ?_⟩
  · intro c
    exact DFunLike.congr_fun hleft c
  · intro s
    exact DFunLike.congr_fun hright s

end LocalCommAlgebra

section ProjSpaceProperties

variable {K : Type u} [Field K]

/-- Every standard chart `D₊(X_l)` of `projSpace K g` is smooth over `Spec K`. -/
private theorem smooth_projSpace_chart (g : ℕ) (l : Fin (g + 1)) :
    Smooth ((Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X l)).ι ≫
      (projSpace K g ↘ Spec (.of K))) := by
  rw [← projSpaceChartIso_hom_over K g l]
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin g) K)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  infer_instance

/-- Projective `g`-space over a field `K` is smooth over `Spec K`. -/
theorem smooth_projSpace (g : ℕ) : Smooth (projSpace K g ↘ Spec (.of K)) := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
  exact IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth)
    (fun l : Fin (g + 1) ↦ Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X l))
    (iSup_basicOpen_projSpace_eq_top K g) (smooth_projSpace_chart g)

/-- Projective `g`-space over a field `K` is regular, hence normal. -/
theorem isRegular_projSpace (g : ℕ) : IsRegular (projSpace K g) := by
  have : Smooth (projSpace K g ↘ Spec (.of K)) := smooth_projSpace g
  have : IsLocallyNoetherian (projSpace K g) :=
    LocallyOfFiniteType.isLocallyNoetherian (projSpace K g ↘ Spec (.of K))
  exact ⟨fun x ↦ isRegularLocalRing_stalk_of_smooth (projSpace K g ↘ Spec (.of K)) x⟩

/-- Projective `g`-space over a field `K` is integral. -/
theorem isIntegral_projSpace (g : ℕ) : IsIntegral (projSpace K g) := by
  have : Smooth (projSpace K g ↘ Spec (.of K)) := smooth_projSpace g
  have : IsRegular (projSpace K g) := isRegular_projSpace g
  have : IsNormalScheme (projSpace K g) := inferInstance
  have : IsReduced (projSpace K g) := inferInstance
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, inferInstance⟩
  let D0 : (projSpace K g).Opens :=
    Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (0 : Fin (g + 1)))
  have hD0_int : IsIntegral (D0 : Scheme.{u}) :=
    IsIntegral.of_isIso (projSpaceChartIso K g 0).inv
  have hD0_irr : IsIrreducible (D0 : Set (projSpace K g)) := by
    have hpre : IsIrreducible (Set.univ : Set (D0 : Scheme.{u})) :=
      IrreducibleSpace.isIrreducible_univ _
    have himg := hpre.image D0.ι D0.ι.continuous.continuousOn
    simpa [Scheme.Opens.range_ι] using himg
  have hD0_dense : Dense (D0 : Set (projSpace K g)) := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨x, hxU⟩ := hUne
    have hcov : x ∈ ⨆ l : Fin (g + 1),
        Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X l) := by
      rw [iSup_basicOpen_projSpace_eq_top K g]; trivial
    obtain ⟨l, hxl⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
    let Dl : (projSpace K g).Opens :=
      Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X l)
    have hDl_int : IsIntegral (Dl : Scheme.{u}) :=
      IsIntegral.of_isIso (projSpaceChartIso K g l).inv
    let U_l : Set (Dl : Scheme.{u}) := Dl.ι ⁻¹' U
    let D0_l : Set (Dl : Scheme.{u}) := Dl.ι ⁻¹' (D0 : Set (projSpace K g))
    have hU_l_ne : U_l.Nonempty := ⟨⟨x, hxl⟩, hxU⟩
    have hU_l_open : IsOpen U_l := hU.preimage Dl.ι.continuous
    have hD0_l_open : IsOpen D0_l := D0.isOpen.preimage Dl.ι.continuous
    have hD0_l_ne : D0_l.Nonempty := by
      by_cases hl0 : l = 0
      · subst hl0; exact ⟨⟨x, hxl⟩, hxl⟩
      · obtain ⟨j, hj⟩ : ∃ j : Fin g, l.succAbove j = 0 := by
          have : (0 : Fin (g + 1)) ∈ Set.range l.succAbove := by
            rw [Fin.range_succAbove]; exact Ne.symm hl0
          exact this
        let e := projSpaceChartIso K g l
        let f0 : MvPolynomial (Fin g) K := MvPolynomial.X j
        have hf0_ne : f0 ≠ 0 := MvPolynomial.X_ne_zero j
        let q : PrimeSpectrum (MvPolynomial (Fin g) K) := ⟨⊥, Ideal.isPrime_bot⟩
        have hq : f0 ∉ q.asIdeal := by
          change f0 ∉ (⊥ : Ideal (MvPolynomial (Fin g) K))
          rwa [Ideal.mem_bot]
        refine ⟨e.inv q, ?_⟩
        change Dl.ι (e.inv q) ∈ D0
        have hcomp : e.inv ≫ Dl.ι =
            Spec.map (CommRingCat.ofHom (projSpaceAwayEquiv K g l).toRingHom) ≫
              Proj.awayι (projSpaceGraded K g) (MvPolynomial.X l)
                (X_mem_projSpaceGraded K g l) one_pos := by
          rw [projSpaceChartIso_inv_eq, Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
        have hmem_pre : e.inv q ∈ Dl.ι ⁻¹ᵁ D0 ↔
            Spec.map (CommRingCat.ofHom (projSpaceAwayEquiv K g l).toRingHom) q ∈
              Proj.awayι (projSpaceGraded K g) (MvPolynomial.X l)
                (X_mem_projSpaceGraded K g l) one_pos ⁻¹ᵁ D0 := by
          change (e.inv ≫ Dl.ι) q ∈ D0 ↔ _
          rw [hcomp]; rfl
        rw [show Dl.ι (e.inv q) ∈ D0 ↔ e.inv q ∈ Dl.ι ⁻¹ᵁ D0 from Iff.rfl, hmem_pre,
          Proj.awayι_preimage_basicOpen _ (X_mem_projSpaceGraded K g l) one_pos
            (X_mem_projSpaceGraded K g 0) one_pos]
        change Away.isLocalizationElem (X_mem_projSpaceGraded K g l)
            (X_mem_projSpaceGraded K g 0) ∉
          (PrimeSpectrum.comap (projSpaceAwayEquiv K g l).toRingHom q).asIdeal
        rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
        have heq_f0 : projSpaceAwayEquiv K g l
            (Away.isLocalizationElem (X_mem_projSpaceGraded K g l)
              (X_mem_projSpaceGraded K g 0)) = f0 := by
          have h1 : Away.isLocalizationElem (X_mem_projSpaceGraded K g l)
              (X_mem_projSpaceGraded K g 0) = projSpaceAwayCoord K g l 0 := by
            apply HomogeneousLocalization.val_injective
            rw [projSpaceAwayCoord_def]
            simp [Away.isLocalizationElem, Away.val_mk]
          rw [h1, ← hj, ← projSpaceAwayEquiv_symm_X K g l j, AlgEquiv.apply_symm_apply]
        change projSpaceAwayEquiv K g l _ ∉ q.asIdeal
        rw [heq_f0]
        exact hq
    obtain ⟨z, -, hzU, hz0⟩ :=
      PreirreducibleSpace.isPreirreducible_univ U_l D0_l hU_l_open hD0_l_open
        (by simpa using hU_l_ne) (by simpa using hD0_l_ne)
    exact ⟨Dl.ι z, hzU, hz0⟩
  have huniv : IsIrreducible (Set.univ : Set (projSpace K g)) := by
    rw [← hD0_dense.closure_eq]
    exact hD0_irr.closure
  exact { toPreirreducibleSpace := ⟨huniv.isPreirreducible⟩
          toNonempty := ⟨huniv.nonempty.some⟩ }

/-- The origin `[1 : 0 : … : 0]` lies in the standard chart `D₊(X₀)`. -/
lemma coordPointZero_mem_basicOpen_zero (g : ℕ) (x : Spec (.of K)) :
    coordPointZero K g x ∈
      Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (0 : Fin (g + 1))) := by
  rw [coordPointZero_def]
  exact ((projSpaceChartIso K g 0).inv
    (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (0 : Fin g → K))) x)).2

/-- Dominance of a finite `K`-morphism from an integral `g`-dimensional `K`-scheme `X` to `ℙᵍ`
mapping a `K`-rational point `x₀` to `coordPointZero K g`. -/
theorem isDominant_of_isFinite_projSpace {g : ℕ} {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (ψ : X ⟶ projSpace K g) [IsFinite ψ]
    (x₀ : Spec (.of K) ⟶ X) (hx₀_over : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hx₀_ψ : x₀ ≫ ψ = coordPointZero K g)
    (hdim : topologicalKrullDim X = g) : IsDominant ψ := by
  let D0 : (projSpace K g).Opens :=
    Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (0 : Fin (g + 1)))
  let U0 := ψ ⁻¹ᵁ D0
  let R := MvPolynomial (Fin g) K
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  have hD0_aff : IsAffineOpen D0 :=
    Proj.isAffineOpen_basicOpen (projSpaceGraded K g) (MvPolynomial.X 0)
      (X_mem_projSpaceGraded K g 0) one_pos
  have hU0_aff : IsAffineOpen U0 := hD0_aff.preimage ψ
  have hx0_mem : x₀ pt ∈ U0 := by
    change ψ (x₀ pt) ∈ D0
    have : ψ (x₀ pt) = coordPointZero K g pt := by
      rw [← Scheme.Hom.comp_apply, hx₀_ψ]
    rw [this]
    exact coordPointZero_mem_basicOpen_zero g pt
  let eD0 : (D0 : Scheme.{u}) ≅ Spec (.of R) := projSpaceChartIso K g 0
  let ψ0 : Spec (.of Γ(X, U0)) ⟶ Spec (.of R) :=
    hU0_aff.isoSpec.inv ≫ (ψ ∣_ D0) ≫ eD0.hom
  let φ_cat : CommRingCat.of R ⟶ CommRingCat.of Γ(X, U0) := (Scheme.Spec.preimage ψ0).unop
  have hψ0_eq : ψ0 = Spec.map φ_cat := (Scheme.Spec.map_preimage ψ0).symm
  let φ : R →+* Γ(X, U0) := φ_cat.hom
  let _ : Algebra R Γ(X, U0) := φ.toAlgebra
  have hfin_ψ0 : IsFinite ψ0 := inferInstance
  have hfin_φ : φ.Finite := by
    rw [hψ0_eq, IsFinite.SpecMap_iff] at hfin_ψ0
    exact hfin_ψ0
  have hmod_fin : Module.Finite R Γ(X, U0) :=
    (RingHom.finite_algebraMap (A := R) (B := Γ(X, U0))).mp hfin_φ
  have hU0_dim : (g : WithBot ℕ∞) ≤ ringKrullDim Γ(X, U0) := by
    have hcl_x0 : IsClosed ({x₀ pt} : Set X) := by
      have : IsClosedImmersion x₀ :=
        isClosedImmersion_of_comp_eq_id (X ↘ Spec (.of K)) x₀ hx₀_over
      have hrange : Set.range x₀ = {x₀ pt} := by
        ext z; constructor
        · rintro ⟨w, rfl⟩; exact congrArg x₀ (Subsingleton.elim w pt)
        · rintro rfl; exact ⟨pt, rfl⟩
      rw [← hrange]
      exact this.isClosedEmbedding.isClosed_range
    have hstalk_dim : ringKrullDim (X.presheaf.stalk (x₀ pt)) = (g : WithBot ℕ∞) := by
      rw [TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
        (X ↘ Spec (.of K)) hcl_x0, hdim]
    let q0 : PrimeSpectrum Γ(X, U0) := hU0_aff.primeIdealOf ⟨x₀ pt, hx0_mem⟩
    have hstalk_iso : X.presheaf.stalk (x₀ pt) ≃+* Localization.AtPrime q0.asIdeal := by
      have hU_iso : IsIso (U0.ι.stalkMap ⟨x₀ pt, hx0_mem⟩) :=
        ((IsOpenImmersion.iff_isIso_stalkMap (f := U0.ι)).mp inferInstance).2
          ⟨x₀ pt, hx0_mem⟩
      have hSpec_iso : IsIso (hU0_aff.isoSpec.hom.stalkMap ⟨x₀ pt, hx0_mem⟩) :=
        ((IsOpenImmersion.iff_isIso_stalkMap (f := hU0_aff.isoSpec.hom)).mp inferInstance).2
          ⟨x₀ pt, hx0_mem⟩
      have hq_eq : hU0_aff.isoSpec.hom ⟨x₀ pt, hx0_mem⟩ = q0 := rfl
      let eStalk : X.presheaf.stalk (x₀ pt) ≅
          CommRingCat.of (Localization.AtPrime q0.asIdeal) :=
        (@asIso _ _ _ _ (U0.ι.stalkMap ⟨x₀ pt, hx0_mem⟩) hU_iso) ≪≫
          (@asIso _ _ _ _ (hU0_aff.isoSpec.hom.stalkMap ⟨x₀ pt, hx0_mem⟩)
            hSpec_iso).symm ≪≫
          (eqToIso (congrArg (Spec (.of Γ(X, U0))).presheaf.stalk hq_eq)) ≪≫
          (StructureSheaf.stalkIso Γ(X, U0) q0).symm.toRingEquiv.toCommRingCatIso
      exact eStalk.commRingCatIsoToRingEquiv
    have hloc_dim : ringKrullDim (Localization.AtPrime q0.asIdeal) = (g : WithBot ℕ∞) := by
      rw [← ringKrullDim_eq_of_ringEquiv hstalk_iso, hstalk_dim]
    rw [← hloc_dim, IsLocalization.AtPrime.ringKrullDim_eq_height q0.asIdeal
      (Localization.AtPrime q0.asIdeal)]
    exact Ideal.height_le_ringKrullDim_of_isPrime
  let R' := φ.range
  have hint_R' : Algebra.IsIntegral R' Γ(X, U0) := by
    refine ⟨fun x ↦ ?_⟩
    have hx : IsIntegral R x := Algebra.IsIntegral.isIntegral x
    obtain ⟨p, hp_monic, hp_eval⟩ := hx
    refine ⟨p.map φ.rangeRestrict, hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp_eval
  have hfaith : FaithfulSMul R' Γ(X, U0) :=
    (faithfulSMul_iff_algebraMap_injective R' Γ(X, U0)).mpr Subtype.val_injective
  have hdim_R' : (g : WithBot ℕ∞) ≤ ringKrullDim R' := by
    rw [← ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := R') (S := Γ(X, U0))]
    exact hU0_dim
  have hinj_res : Function.Injective φ.rangeRestrict := by
    refine RingHom.injective_of_surjective_of_natCard_le_ringKrullDim_mvPolynomial
      φ.rangeRestrict φ.rangeRestrict_surjective ?_
    simpa [Nat.card_eq_fintype_card] using hdim_R'
  have hinj_φ : Function.Injective φ := fun a b hab ↦
    hinj_res (Subtype.ext hab)
  have hdense_ψ0 : DenseRange ψ0 := by
    rw [hψ0_eq]
    exact RingHom.denseRange_comap_of_injective φ hinj_φ
  have hdense_res : DenseRange (ψ ∣_ D0) := by
    have h1 : DenseRange (ψ0 ≫ eD0.inv) :=
      (Scheme.homeoOfIso eD0.symm).surjective.denseRange.comp hdense_ψ0
        (Scheme.homeoOfIso eD0.symm).continuous
    have h2 : ψ0 ≫ eD0.inv = hU0_aff.isoSpec.inv ≫ (ψ ∣_ D0) := by
      dsimp only [ψ0]; rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h2] at h1
    refine h1.mono ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨hU0_aff.isoSpec.inv y, rfl⟩
  have hD0_dense : Dense (D0 : Set (projSpace K g)) := by
    have : IsIntegral (projSpace K g) := isIntegral_projSpace g
    exact D0.isOpen.dense ⟨coordPointZero K g pt, coordPointZero_mem_basicOpen_zero g pt⟩
  have hdense_ψ : DenseRange ψ := by
    have hcomp : DenseRange ((ψ ∣_ D0) ≫ D0.ι) := by
      rw [denseRange_iff_closure_range, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      have hsub : (D0 : Set (projSpace K g)) ⊆ closure (D0.ι '' Set.range (ψ ∣_ D0)) := by
        have hcl : D0.ι '' closure (Set.range (ψ ∣_ D0)) ⊆
            closure (D0.ι '' Set.range (ψ ∣_ D0)) :=
          image_closure_subset_closure_image D0.ι.continuous
        rw [hdense_res.closure_range, Set.image_univ, Scheme.Opens.range_ι] at hcl
        exact hcl
      have hcl2 := closure_mono hsub
      rw [hD0_dense.closure_eq, closure_closure] at hcl2
      exact Set.univ_subset_iff.mp hcl2
    refine hcomp.mono ?_
    rw [morphismRestrict_ι]
    rintro _ ⟨y, rfl⟩
    exact ⟨U0.ι y, rfl⟩
  exact ⟨hdense_ψ⟩

/-- If `ψ : X ⟶ ℙᵍ` is a finite dominant `K`-morphism from an integral `X` whose
scheme-theoretic fiber over `coordPointZero K g` is smooth of relative dimension `0`, then
there exists an open neighborhood `U₀ ⊆ ℙᵍ` of `coordPointZero K g` over which `ψ` is étale. -/
theorem exists_etale_open_of_smoothZeroFiber {g : ℕ} {X Y_pt : Scheme.{u}}
    [IsIntegral X] [Y_pt.Over (Spec (.of K))]
    (ψ : X ⟶ projSpace K g) [IsFinite ψ] [IsDominant ψ]
    (j_pt : Y_pt ⟶ X)
    [SmoothOfRelativeDimension 0 (Y_pt ↘ Spec (.of K))]
    (hpb : IsPullback j_pt (Y_pt ↘ Spec (.of K)) ψ (coordPointZero K g)) :
    ∃ U₀ : (projSpace K g).Opens,
      coordPointZero K g (IsLocalRing.closedPoint K) ∈ U₀ ∧ Etale (ψ ∣_ U₀) := by
  have : IsIntegral (projSpace K g) := isIntegral_projSpace g
  have : IsRegular (projSpace K g) := isRegular_projSpace g
  have : IsNormalScheme (projSpace K g) := inferInstance
  have : IsLocallyNoetherian (projSpace K g) := inferInstance
  let U₀ : (projSpace K g).Opens :=
    ⟨ψ.branchLocusᶜ, (Scheme.Hom.isClosed_branchLocus ψ).isOpen_compl⟩
  have hEtale_U0 : Etale (ψ ∣_ U₀) := by
    rw [Scheme.Hom.etale_morphismRestrict_iff, ← Scheme.Hom.ramificationLocus_eq_nonEtaleLocus ψ]
    refine Set.disjoint_left.mpr fun x hx hram ↦
      hx (Scheme.Hom.mem_branchLocus_iff.mpr ⟨x, hram, rfl⟩)
  refine ⟨U₀, ?_, hEtale_U0⟩
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  intro hmem_br
  obtain ⟨x, hx_ram, hx_eq⟩ := (Scheme.Hom.mem_branchLocus_iff).mp hmem_br
  let D0 : (projSpace K g).Opens :=
    Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (0 : Fin (g + 1)))
  let V0 := ψ ⁻¹ᵁ D0
  let R := MvPolynomial (Fin g) K
  let ev0 : R →+* K := MvPolynomial.eval (0 : Fin g → K)
  let _ : Algebra R K := ev0.toAlgebra
  have hsurj_ev0 : Function.Surjective (algebraMap R K) := fun c ↦
    ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩
  have hD0_aff : IsAffineOpen D0 :=
    Proj.isAffineOpen_basicOpen (projSpaceGraded K g) (MvPolynomial.X 0)
      (X_mem_projSpaceGraded K g 0) one_pos
  have hV0_aff : IsAffineOpen V0 := hD0_aff.preimage ψ
  have hx_V0 : x ∈ V0 := by
    change ψ x ∈ D0
    rw [hx_eq]
    exact coordPointZero_mem_basicOpen_zero g pt
  let S := Γ(X, V0)
  let eD0 : (D0 : Scheme.{u}) ≅ Spec (.of R) := projSpaceChartIso K g 0
  let ψ0 : Spec (.of S) ⟶ Spec (.of R) :=
    hV0_aff.isoSpec.inv ≫ (ψ ∣_ D0) ≫ eD0.hom
  let φ_cat : CommRingCat.of R ⟶ CommRingCat.of S := (Scheme.Spec.preimage ψ0).unop
  have hψ0_eq : ψ0 = Spec.map φ_cat := (Scheme.Spec.map_preimage ψ0).symm
  let _ : Algebra R S := φ_cat.hom.toAlgebra
  have hfin_ψ0 : IsFinite ψ0 := inferInstance
  have hft_S : Algebra.FiniteType R S := by
    rw [hψ0_eq, IsFinite.SpecMap_iff] at hfin_ψ0
    exact (RingHom.finiteType_algebraMap (A := R) (B := S)).mp hfin_ψ0.finiteType
  have hrange_j : Set.range j_pt ⊆ Set.range V0.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    change ψ (j_pt y) ∈ D0
    rw [← Scheme.Hom.comp_apply, hpb.w, Scheme.Hom.comp_apply]
    exact coordPointZero_mem_basicOpen_zero g _
  let j_lift : Y_pt ⟶ (V0 : Scheme.{u}) := IsOpenImmersion.lift V0.ι j_pt hrange_j
  have hj_lift : j_lift ≫ V0.ι = j_pt := IsOpenImmersion.lift_fac V0.ι j_pt hrange_j
  have hpb_V0 : IsPullback j_lift (Y_pt ↘ Spec (.of K)) (ψ ∣_ D0)
      (Spec.map (CommRingCat.ofHom ev0) ≫ eD0.inv) := by
    have hcomm : j_lift ≫ (ψ ∣_ D0) =
        (Y_pt ↘ Spec (.of K)) ≫ (Spec.map (CommRingCat.ofHom ev0) ≫ eD0.inv) := by
      rw [← cancel_mono D0.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hj_lift,
        Category.assoc, Category.assoc, ← coordPointZero_def]
      exact hpb.w
    refine IsPullback.of_right (h₁₂ := V0.ι) ?_ hcomm
      (isPullback_morphismRestrict ψ D0).flip
    rw [hj_lift, Category.assoc]
    have hcz : Spec.map (CommRingCat.ofHom ev0) ≫ eD0.inv ≫ D0.ι = coordPointZero K g :=
      (coordPointZero_def K g).symm
    rw [hcz]
    exact hpb
  have hYpt_aff : IsAffine Y_pt := by
    have haff_a0 : IsAffineHom (Spec.map (CommRingCat.ofHom ev0) ≫ eD0.inv) := by
      have : IsAffine (D0 : Scheme.{u}) := hD0_aff
      infer_instance
    have haff_j : IsAffineHom j_lift :=
      MorphismProperty.of_isPullback hpb_V0.flip haff_a0
    have : IsAffine (V0 : Scheme.{u}) := hV0_aff
    exact isAffine_of_isAffineHom j_lift
  let T := Γ(Y_pt, ⊤)
  let eT : Y_pt ≅ Spec (.of T) := Y_pt.isoSpec
  let j_spec : Spec (.of T) ⟶ Spec (.of S) := eT.inv ≫ j_lift ≫ hV0_aff.isoSpec.hom
  let p_spec : Spec (.of T) ⟶ Spec (.of K) := eT.inv ≫ (Y_pt ↘ Spec (.of K))
  let φ_ST : CommRingCat.of S ⟶ CommRingCat.of T := (Scheme.Spec.preimage j_spec).unop
  let φ_KT : CommRingCat.of K ⟶ CommRingCat.of T := (Scheme.Spec.preimage p_spec).unop
  let _ : Algebra S T := φ_ST.hom.toAlgebra
  let _ : Algebra K T := φ_KT.hom.toAlgebra
  have hj_spec_eq : j_spec = Spec.map (CommRingCat.ofHom (algebraMap S T)) :=
    (Scheme.Spec.map_preimage j_spec).symm
  have hp_spec_eq : p_spec = Spec.map (CommRingCat.ofHom (algebraMap K T)) :=
    (Scheme.Spec.map_preimage p_spec).symm
  have hpb_spec : IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap S T)))
      (Spec.map (CommRingCat.ofHom (algebraMap K T)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    rw [← hj_spec_eq, ← hp_spec_eq, show CommRingCat.ofHom (algebraMap R S) = φ_cat from rfl,
      ← hψ0_eq]
    refine hpb_V0.of_iso eT hV0_aff.isoSpec (Iso.refl _) eD0 ?_ ?_ ?_ ?_
    · dsimp only [j_spec]; simp
    · dsimp only [p_spec]; simp
    · dsimp only [ψ0]; simp
    · rw [Iso.refl_hom, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨e_tens, he_K, _⟩ := affinePullbackTensorEquiv hpb_spec
  let e_Kalg : K ⊗[R] S ≃ₐ[K] T := AlgEquiv.ofRingEquiv (f := e_tens) fun c ↦ by
    change e_tens (c ⊗ₜ[R] 1) = algebraMap K T c
    exact he_K c
  have : Etale (Y_pt ↘ Spec (.of K)) :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mpr inferInstance
  have : FormallyUnramified p_spec := inferInstance
  have hfu_T : Algebra.FormallyUnramified K T := by
    rw [hp_spec_eq, HasRingHomProperty.Spec_iff (P := @FormallyUnramified)] at this
    exact (RingHom.formallyUnramified_algebraMap (R := K) (S := T)).mp this
  have hfu_tens : Algebra.FormallyUnramified K (K ⊗[R] S) :=
    Algebra.FormallyUnramified.of_equiv e_Kalg.symm
  let q : PrimeSpectrum S := hV0_aff.primeIdealOf ⟨x, hx_V0⟩
  have hq_lies : q.asIdeal.comap (algebraMap R S) = RingHom.ker (algebraMap R K) := by
    have hψ0_q : ψ0 q = Spec.map (CommRingCat.ofHom ev0) pt := by
      have h1 : hV0_aff.isoSpec.inv q = ⟨x, hx_V0⟩ := by
        change (hV0_aff.isoSpec.hom ≫ hV0_aff.isoSpec.inv) ⟨x, hx_V0⟩ = ⟨x, hx_V0⟩
        rw [Iso.hom_inv_id]; rfl
      have h2 : (ψ ∣_ D0) ⟨x, hx_V0⟩ = eD0.inv (Spec.map (CommRingCat.ofHom ev0) pt) := by
        apply D0.ι.isOpenEmbedding.injective
        change (ψ ∣_ D0 ≫ D0.ι) ⟨x, hx_V0⟩ =
          (Spec.map (CommRingCat.ofHom ev0) ≫ eD0.inv ≫ D0.ι) pt
        rw [morphismRestrict_ι, ← coordPointZero_def]
        exact hx_eq
      change eD0.hom ((ψ ∣_ D0) (hV0_aff.isoSpec.inv q)) = _
      rw [h1, h2]
      change (eD0.inv ≫ eD0.hom) (Spec.map (CommRingCat.ofHom ev0) pt) = _
      rw [Iso.inv_hom_id]; rfl
    rw [hψ0_eq] at hψ0_q
    have hcom := congrArg PrimeSpectrum.asIdeal hψ0_q
    change (PrimeSpectrum.comap (algebraMap R S) q).asIdeal =
      (PrimeSpectrum.comap (algebraMap R K) pt).asIdeal at hcom
    have hpt_eq : pt = ⟨⊥, Ideal.isPrime_bot⟩ := Subsingleton.elim _ _
    rw [hpt_eq] at hcom
    rw [RingHom.ker_eq_comap_bot]
    simpa [PrimeSpectrum.comap_asIdeal] using hcom
  have hq_unram : q ∈ Algebra.unramifiedLocus R S :=
    mem_unramifiedLocus_of_formallyUnramified_fiber hsurj_ev0 q hq_lies
  let q_pt : Spec (.of S) := q
  have hq_not_ram :
      q_pt ∉ (Spec.map (CommRingCat.ofHom (algebraMap R S))).ramificationLocus := by
    rw [Scheme.Hom.ramificationLocus_specMap]
    change q ∉ (Algebra.unramifiedLocus R S)ᶜ
    rw [Set.mem_compl_iff, not_not]
    exact hq_unram
  have hq_not_ram_ψ0 : q_pt ∉ ψ0.ramificationLocus := by
    rw [hψ0_eq]; exact hq_not_ram
  rw [Scheme.Hom.ramificationLocus_eq_setOf_not_exists] at hq_not_ram_ψ0 hx_ram
  simp only [Set.mem_ofPred_eq, not_not] at hq_not_ram_ψ0
  obtain ⟨W, hqW, _, hW_fu⟩ := hq_not_ram_ψ0
  have : FormallyUnramified (W.ι ≫ ψ0) := hW_fu
  let ι_S : Spec (.of S) ⟶ X := hV0_aff.isoSpec.inv ≫ V0.ι
  have hx_eq_q : ι_S q_pt = x := by
    change V0.ι ((hV0_aff.isoSpec.hom ≫ hV0_aff.isoSpec.inv) ⟨x, hx_V0⟩) = x
    rw [Iso.hom_inv_id]; rfl
  let W_X : X.Opens := ι_S ''ᵁ W
  have hx_WX : x ∈ W_X := ⟨q_pt, hqW, hx_eq_q⟩
  let e_W : (W : Scheme.{u}) ≅ (W_X : Scheme.{u}) :=
    IsOpenImmersion.isoOfRangeEq (W.ι ≫ ι_S) W_X.ι (by
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        Scheme.Opens.range_ι]; rfl)
  have heW_ι : e_W.hom ≫ W_X.ι = W.ι ≫ ι_S := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hfac : W_X.ι ≫ ψ = e_W.inv ≫ (W.ι ≫ ψ0) ≫ eD0.inv ≫ D0.ι := by
    rw [Iso.eq_inv_comp]
    have h1 : ι_S ≫ ψ = ψ0 ≫ eD0.inv ≫ D0.ι := by
      dsimp only [ι_S, ψ0]
      rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, morphismRestrict_ι]
    rw [← Category.assoc e_W.hom, heW_ι, Category.assoc, h1, Category.assoc]
    dsimp only [ψ0]
    simp only [Category.assoc]
  have hWX_fu : FormallyUnramified (W_X.ι ≫ ψ) := by
    rw [hfac]
    have : Etale e_W.inv := inferInstance
    have : Etale (eD0.inv ≫ D0.ι) := inferInstance
    exact MorphismProperty.comp_mem @FormallyUnramified e_W.inv ((W.ι ≫ ψ0) ≫ eD0.inv ≫ D0.ι)
      inferInstance
      (MorphismProperty.comp_mem @FormallyUnramified (W.ι ≫ ψ0) (eD0.inv ≫ D0.ι)
        inferInstance inferInstance)
  exact hx_ram ⟨W_X, hx_WX, inferInstance, hWX_fu⟩

end ProjSpaceProperties

end TauCeti.AlgebraicGeometry.AbelianVariety
