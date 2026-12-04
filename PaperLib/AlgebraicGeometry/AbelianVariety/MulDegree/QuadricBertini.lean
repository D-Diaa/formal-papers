/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.AffineBertini
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.ProjSpaceSlice
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.RingHom.StandardSmooth
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Hypersurface

/-!
# Projective Quadric Bertini Slicing

This module carries out the global projective Bertini induction for the linear system of quadrics
vanishing at the origin `[1 : 0 : … : 0]` of `ℙ^N_K` over an algebraically closed field `K`:

1. `exists_eval_ne_zero_of_ne_zero`: over an infinite field, a nonzero multivariate polynomial
   attains a nonzero value at some point.
2. `slice_regular_and_dim_drop_at_point`: if a quadric `Q` has a `K`-derivation not mapping its
   dehomogenization into the prime ideal of a smooth point `y ∈ Y`, then the corresponding point of
   `Y ∩ V₊(Q)` is smooth and its stalk Krull dimension drops by `1`.
3. `exists_quadric_bertini_slice`: single Bertini slicing step preserving smoothness off the
   singular pullback `B'`, dropping the dimensions of `B` and `Y` by `1`, and dropping closed-point
   stalk Krull dimensions on `Y' \ B'` by `1`.
4. `exists_quadric_bertini_sequence`: `g`-step induction (`g ≥ 2`) on a normal integral projective
   `K`-variety `X` of dimension `g` centered at a regular point `x₀`, yielding `g` quadrics
   `Q₀, …, Q_{g-1}` vanishing at `[1 : 0 : … : 0]` such that `Y_curve = X ∩ V₊(Q₀, …, Q_{g-2})` is
   smooth of relative dimension `1` and contained in `X.smoothLocus`, while
   `Y_pt = X ∩ V₊(Q₀, …, Q_{g-1})` is finite and smooth of relative dimension `0`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite MvPolynomial
open HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

section LocalBertiniHelpers

variable {K : Type u} [Field K]

/-- Over an infinite field `K`, any nonzero multivariate polynomial has a nonzero evaluation. -/
lemma exists_eval_ne_zero_of_ne_zero [Infinite K] {ι : Type*}
    {G : MvPolynomial ι K} (hG : G ≠ 0) :
    ∃ t : ι → K, MvPolynomial.eval t G ≠ 0 := by
  by_contra h
  push Not at h
  apply hG
  exact MvPolynomial.funext fun t ↦ by simpa using h t

/-- If `U` is an open subset of the smooth locus of a locally finite-type `K`-scheme `Y` such that
every closed point of `Y` lying in `U` has stalk Krull dimension `d`, then `U ⟶ Spec K` is smooth
of relative dimension `d`. -/
lemma smoothOfRelativeDimension_of_open_subset_smoothLocus {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (U : Y.Opens) (hU_le : U ≤ (Y ↘ Spec (.of K)).smoothLocus) (d : ℕ)
    (hdim : ∀ y : Y, y ∈ U → IsClosed ({y} : Set Y) →
      ringKrullDim (Y.presheaf.stalk y) = (d : WithBot ℕ∞)) :
    SmoothOfRelativeDimension d (U.ι ≫ (Y ↘ Spec (.of K))) := by
  have hsm_U : Smooth (U.ι ≫ (Y ↘ Spec (.of K))) := by
    have hfac : U.ι ≫ (Y ↘ Spec (.of K)) =
        Y.homOfLE hU_le ≫ ((Y ↘ Spec (.of K)).smoothLocus.ι ≫ (Y ↘ Spec (.of K))) := by
      rw [← Category.assoc, Scheme.homOfLE_ι]
    rw [hfac]
    infer_instance
  refine (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
    (U.ι ≫ (Y ↘ Spec (.of K))) d).mpr ⟨hsm_U, fun u hu_cl ↦ ?_⟩
  have hY_jac : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (Y ↘ Spec (.of K))
  have hu_lc : IsLocallyClosed ({u.1} : Set Y) := by
    have heq : ({u.1} : Set Y) = (U : Set Y) ∩ closure ({u.1} : Set Y) := by
      ext z
      refine ⟨fun hz ↦ ⟨hz ▸ u.2, subset_closure hz⟩, fun ⟨hzU, hzcl⟩ ↦ ?_⟩
      have hpre : (⟨z, hzU⟩ : (U : Scheme.{u})) ∈ closure ({u} : Set (U : Scheme.{u})) := by
        rw [U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
        exact hzcl
      rw [hu_cl.closure_eq] at hpre
      exact congrArg Subtype.val (Set.mem_singleton_iff.mp hpre)
    rw [heq]
    exact U.isOpen.isLocallyClosed.inter isClosed_closure.isLocallyClosed
  obtain ⟨y, hy1, hy_cl⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty u.1) hu_lc
  rw [Set.mem_singleton_iff] at hy1
  have hu1_cl : IsClosed ({u.1} : Set Y) := hy1 ▸ hy_cl
  have : IsIso (U.ι.stalkMap u) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 u
  exact (ringKrullDim_eq_of_ringEquiv (asIso (U.ι.stalkMap u)).symm.commRingCatIsoToRingEquiv).trans
    (hdim u.1 u.2 hu1_cl)

/-- Around any point `y` in an open `U_sm` of `Y` where `U_sm ⟶ Spec K` is smooth of relative
dimension `d` and `y ∈ i_Y ⁻¹ᵁ D₊(X_l)`, there is a basic open `Y.basicOpen h` of `i_Y ⁻¹ᵁ D₊(X_l)`
containing `y`, contained in `U_sm`, whose ring of functions is standard smooth of relative
dimension `d` over `K`. -/
lemma exists_standardSmooth_basicOpen_of_mem_open {N : ℕ} {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (i_Y : Y ⟶ projSpace K N) [IsClosedImmersion i_Y]
    (U_sm : Y.Opens) (d : ℕ) [hUsm_d : SmoothOfRelativeDimension d (U_sm.ι ≫ (Y ↘ Spec (.of K)))]
    (l : Fin (N + 1)) {y : Y} (hy_sm : y ∈ U_sm)
    (hy_l : y ∈ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)) :
    let U_l := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)
    ∃ h : Γ(Y, U_l), y ∈ Y.basicOpen h ∧ Y.basicOpen h ≤ U_sm ∧
      RingHom.IsStandardSmoothOfRelativeDimension d
        ((Y.baseRingToStructurePresheaf K).app (op (Y.basicOpen h))).hom := by
  dsimp only
  let W_l := Proj.basicOpen (projSpaceGraded K N) (X l)
  let U_l := i_Y ⁻¹ᵁ W_l
  have hW_aff : IsAffineOpen W_l :=
    Proj.isAffineOpen_basicOpen (projSpaceGraded K N) (X l) (X_mem_projSpaceGraded K N l) one_pos
  have hUl_aff : IsAffineOpen U_l := hW_aff.preimage i_Y
  let _ : U_sm.toScheme.Over (Spec (.of K)) := ⟨U_sm.ι ≫ (Y ↘ Spec (.of K))⟩
  have _ : SmoothOfRelativeDimension d (U_sm.toScheme ↘ Spec (.of K)) := hUsm_d
  obtain ⟨V0, hyV0, hV0_sm⟩ :=
    TauCeti.AlgebraicGeometry.exists_isStandardSmoothOfRelativeDimension K d
      (X := U_sm.toScheme) (⟨y, hy_sm⟩ : U_sm.toScheme)
  let VY : Y.Opens := U_sm.ι ''ᵁ V0.1
  have hVY_aff : IsAffineOpen VY := V0.2.image_of_isOpenImmersion U_sm.ι
  have hVY_le : VY ≤ U_sm := (U_sm.ι.image_le_opensRange V0.1).trans U_sm.opensRange_ι.le
  have hyVY : y ∈ VY := ⟨⟨y, hy_sm⟩, hyV0, rfl⟩
  have hVY_sm : RingHom.IsStandardSmoothOfRelativeDimension d
      ((Y.baseRingToStructurePresheaf K).app (op VY)).hom := by
    have hcomp : ((U_sm : Scheme.{u}).baseRingToStructurePresheaf K).app (op V0.1) =
        (Y.baseRingToStructurePresheaf K).app (op VY) ≫ (U_sm.ι.appIso V0.1).hom := by
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
        Scheme.baseRingToStructurePresheaf_app_eq_appLE, Category.assoc]
      congr 1
      dsimp only [VY]
      rw [Scheme.Hom.appIso_hom']
      exact (Scheme.Hom.appLE_comp_appLE U_sm.ι (Y ↘ Spec (.of K)) ⊤
        (U_sm.ι ''ᵁ V0.1) V0.1 le_top (Scheme.Hom.preimage_image_eq _ _).ge).symm
    rw [hcomp] at hV0_sm
    exact ((RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).cancel_right_isIso
      _ _).mp hV0_sm
  obtain ⟨f, h, hfh, hyf⟩ := exists_basicOpen_le_affine_inter hVY_aff hUl_aff y ⟨hyVY, hy_l⟩
  have hyh : y ∈ Y.basicOpen h := hfh ▸ hyf
  have hh_le : Y.basicOpen h ≤ U_sm := (hfh ▸ Y.basicOpen_le f).trans hVY_le
  have hf_loc : IsLocalization.Away f Γ(Y, Y.basicOpen f) := hVY_aff.isLocalization_basicOpen f
  have hsm_f : RingHom.IsStandardSmoothOfRelativeDimension d
      ((Y.baseRingToStructurePresheaf K).app (op (Y.basicOpen f))).hom := by
    let _ : Algebra Γ(Y, VY) Γ(Y, Y.basicOpen f) :=
      (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom.toAlgebra
    have hnat : (Y.baseRingToStructurePresheaf K).app (op (Y.basicOpen f)) =
        (Y.baseRingToStructurePresheaf K).app (op VY) ≫
          Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op := by
      simpa using (Y.baseRingToStructurePresheaf K).naturality
        (homOfLE (Y.basicOpen_le f)).op
    rw [hnat, CommRingCat.hom_comp]
    exact (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway
      d).right _ f _ hVY_sm
  refine ⟨h, hyh, hh_le, ?_⟩
  rw [← hfh]
  exact hsm_f

private lemma isRegularLocalRing_atPrime_of_eq {R : Type u} [CommRing R] {p q : Ideal R}
    [p.IsPrime] [q.IsPrime] (h : p = q) (hq : IsRegularLocalRing (Localization.AtPrime q)) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  subst h; exact hq

private lemma ringKrullDim_atPrime_of_eq {R : Type u} [CommRing R] {p q : Ideal R}
    [p.IsPrime] [q.IsPrime] (h : p = q) :
    ringKrullDim (Localization.AtPrime p) = ringKrullDim (Localization.AtPrime q) := by
  subst h; rfl

private lemma notMem_maximalIdeal_sq_atPrime_of_eq {R : Type u} [CommRing R] {p q : Ideal R}
    [p.IsPrime] [q.IsPrime] (h : p = q) {f : R}
    (hf : algebraMap R (Localization.AtPrime q) f ∉
      IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2) :
    algebraMap R (Localization.AtPrime p) f ∉
      IsLocalRing.maximalIdeal (Localization.AtPrime p) ^ 2 := by
  subst h; exact hf

/-- Local regularity and Krull-dimension drop on a quadric hypersurface slice: if `y = sliceProj x`
lies in the smooth locus of `Y` and in an affine chart `U ≤ i_Y ⁻¹ᵁ D₊(X_l)` where the
dehomogenization of `Q` does not lie in `𝔪_y²` in `𝒪_{Y, y}`, then `x` lies in the smooth locus of
`Y ∩ V₊(Q)` and `dim 𝒪_{Y ∩ V₊(Q), x} + 1 = dim 𝒪_{Y, y}`. -/
lemma slice_regular_and_dim_drop_at_point [IsAlgClosed K] {N : ℕ} {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [i_Y.IsOver (Spec (.of K))]
    {Q : MvPolynomial (Fin (N + 1)) K} (hQ : Q ∈ projSpaceGraded K N 2)
    (l : Fin (N + 1)) (U : Y.Opens) (hUaff : IsAffineOpen U)
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l))
    (x : hypersurfaceSlice i_Y Q hQ) (hxU : sliceProj i_Y Q hQ x ∈ U)
    (hy_sm : sliceProj i_Y Q hQ x ∈ (Y ↘ Spec (.of K)).smoothLocus)
    (hf_not_sq : let _ : Algebra K Γ(Y, U) :=
        ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
      let φ := chartCoordAlgHom i_Y l U hUle
      let f : Γ(Y, U) := φ (TauCeti.dehomogenize l Q)
      let p := (hUaff.primeIdealOf ⟨sliceProj i_Y Q hQ x, hxU⟩).asIdeal
      algebraMap Γ(Y, U) (Localization.AtPrime p) f ∉
        IsLocalRing.maximalIdeal (Localization.AtPrime p) ^ 2) :
    x ∈ (sliceProj i_Y Q hQ ≫ (Y ↘ Spec (.of K))).smoothLocus ∧
      ringKrullDim ((hypersurfaceSlice i_Y Q hQ).presheaf.stalk x) + 1 =
        ringKrullDim (Y.presheaf.stalk (sliceProj i_Y Q hQ x)) := by
  let Y' := hypersurfaceSlice i_Y Q hQ
  let j := sliceProj i_Y Q hQ
  let _ : Y'.Over (Spec (.of K)) := ⟨j ≫ (Y ↘ Spec (.of K))⟩
  have _ : LocallyOfFiniteType (Y' ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ (Y ↘ Spec (.of K))))
  let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let φ := chartCoordAlgHom i_Y l U hUle
  let f : Γ(Y, U) := φ (TauCeti.dehomogenize l Q)
  obtain ⟨e, he⟩ := hypersurfaceSlice_chart_iso i_Y Q hQ l U hUaff hUle
  let y := j x
  let yU : (U : Scheme.{u}) := ⟨y, hxU⟩
  let xU : (j ⁻¹ᵁ U : Scheme.{u}) := ⟨x, hxU⟩
  let pY : PrimeSpectrum Γ(Y, U) := hUaff.primeIdealOf yU
  let P : PrimeSpectrum (Γ(Y, U) ⧸ Ideal.span {f}) := e.hom xU
  have hP_comap : P.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {f})) = pY.asIdeal := by
    have hspec : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) P = pY := by
      dsimp only [P, pY]
      rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
      have hres_eq : (j ∣_ U) xU = yU := by
        apply Subtype.ext
        change U.ι ((j ∣_ U) xU) = y
        rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
        rfl
      rw [hres_eq]
      rfl
    exact congrArg PrimeSpectrum.asIdeal hspec
  -- Identify `𝒪_{Y, y}` with `Localization.AtPrime pY.asIdeal` and `𝒪_{Y', x}` with `AtPrime P`.
  have hU_iso : IsIso (U.ι.stalkMap yU) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 yU
  have hSpec_iso : IsIso (hUaff.isoSpec.hom.stalkMap yU) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 yU
  let eY_stalk : Y.presheaf.stalk y ≅ CommRingCat.of (Localization.AtPrime pY.asIdeal) :=
    (@asIso _ _ _ _ (U.ι.stalkMap yU) hU_iso) ≪≫
      (@asIso _ _ _ _ (hUaff.isoSpec.hom.stalkMap yU) hSpec_iso).symm ≪≫
      (StructureSheaf.stalkIso Γ(Y, U) pY).symm.toRingEquiv.toCommRingCatIso
  have hreg_y : IsRegularLocalRing (Y.presheaf.stalk y) :=
    (mem_smoothLocus_iff_isRegularLocalRing_stalk y).mp hy_sm
  have hreg_pY : IsRegularLocalRing (Localization.AtPrime pY.asIdeal) :=
    IsRegularLocalRing.of_ringEquiv eY_stalk.commRingCatIsoToRingEquiv
  set Q_id := P.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {f}))
  set B := Localization.AtPrime Q_id
  have hreg_B : IsRegularLocalRing B := isRegularLocalRing_atPrime_of_eq hP_comap hreg_pY
  have hf_not_sq_B : algebraMap Γ(Y, U) B f ∉ IsLocalRing.maximalIdeal B ^ 2 :=
    notMem_maximalIdeal_sq_atPrime_of_eq hP_comap hf_not_sq
  have hfm : algebraMap Γ(Y, U) B f ∈ IsLocalRing.maximalIdeal B := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q_id]
    simp [Q_id, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
  have hreg_quot : IsRegularLocalRing (B ⧸ Ideal.span {algebraMap Γ(Y, U) B f}) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton hfm hf_not_sq_B
  have hspan : (Ideal.span {f}).map (algebraMap Γ(Y, U) B) =
      Ideal.span {algebraMap Γ(Y, U) B f} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hsub : Algebra.algebraMapSubmonoid (Γ(Y, U) ⧸ Ideal.span {f}) Q_id.primeCompl =
      P.asIdeal.primeCompl := by
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨fun ⟨b, hb, hba⟩ ↦ hba ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  have _ : IsLocalization P.asIdeal.primeCompl
      (B ⧸ (Ideal.span {f}).map (algebraMap Γ(Y, U) B)) := hsub ▸ inferInstance
  let e_loc : B ⧸ Ideal.span {algebraMap Γ(Y, U) B f} ≃+* Localization.AtPrime P.asIdeal :=
    (Ideal.quotientEquivAlgOfEq Γ(Y, U) hspan).toRingEquiv.symm.trans
      (IsLocalization.algEquiv P.asIdeal.primeCompl _ (Localization.AtPrime P.asIdeal)).toRingEquiv
  have hreg_P : IsRegularLocalRing (Localization.AtPrime P.asIdeal) :=
    IsRegularLocalRing.of_ringEquiv e_loc
  have hU'_iso : IsIso ((j ⁻¹ᵁ U).ι.stalkMap xU) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 xU
  have he_iso : IsIso (e.hom.stalkMap xU) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 xU
  let eY'_stalk : Y'.presheaf.stalk x ≅ CommRingCat.of (Localization.AtPrime P.asIdeal) :=
    (@asIso _ _ _ _ ((j ⁻¹ᵁ U).ι.stalkMap xU) hU'_iso) ≪≫
      (@asIso _ _ _ _ (e.hom.stalkMap xU) he_iso).symm ≪≫
      (StructureSheaf.stalkIso (Γ(Y, U) ⧸ Ideal.span {f}) P).symm.toRingEquiv.toCommRingCatIso
  have hreg_x : IsRegularLocalRing (Y'.presheaf.stalk x) :=
    IsRegularLocalRing.of_ringEquiv eY'_stalk.symm.commRingCatIsoToRingEquiv
  have hx_sm : x ∈ (Y' ↘ Spec (.of K)).smoothLocus :=
    (mem_smoothLocus_iff_isRegularLocalRing_stalk x).mpr hreg_x
  have hf_ne : algebraMap Γ(Y, U) B f ≠ 0 := fun h0 ↦ hf_not_sq_B (h0 ▸ Ideal.zero_mem _)
  have _ : IsDomain B := TauCeti.IsRegularLocalRing.isDomain
  have hf_nzd : algebraMap Γ(Y, U) B f ∈ nonZeroDivisors B :=
    mem_nonZeroDivisors_of_ne_zero hf_ne
  have hdim_drop_B :
      ringKrullDim (B ⧸ Ideal.span {algebraMap Γ(Y, U) B f}) + 1 = ringKrullDim B :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hf_nzd hfm
  have hdim_Y' : ringKrullDim (Y'.presheaf.stalk x) =
      ringKrullDim (B ⧸ Ideal.span {algebraMap Γ(Y, U) B f}) :=
    (ringKrullDim_eq_of_ringEquiv eY'_stalk.commRingCatIsoToRingEquiv).trans
      (ringKrullDim_eq_of_ringEquiv e_loc.symm)
  have hdim_Y : ringKrullDim (Y.presheaf.stalk y) = ringKrullDim B :=
    (ringKrullDim_eq_of_ringEquiv eY_stalk.commRingCatIsoToRingEquiv).trans
      (ringKrullDim_atPrime_of_eq hP_comap).symm
  refine ⟨hx_sm, ?_⟩
  rw [hdim_Y', hdim_Y]
  exact hdim_drop_B

/-- Avoiding a single point `y : Y` with `i_Y y ≠ coordPointZero K N` by a quadric in the linear
system of quadrics vanishing at `coordPointZero K N`. -/
lemma exists_quadric_avoid_point {N : ℕ} {Y : Scheme.{u}} (i_Y : Y ⟶ projSpace K N)
    (y : Y) (hy : i_Y y ≠ coordPointZero K N (IsLocalRing.closedPoint K)) :
    ∃ G : MvPolynomial (QuadricIdx N) K, G ≠ 0 ∧
      ∀ t : QuadricIdx N → K, MvPolynomial.eval t G ≠ 0 →
        (∑ r : QuadricIdx N, C (t r) * quadricMonomial K N r) ∉
          (i_Y y).asHomogeneousIdeal := by
  obtain ⟨k, hk⟩ := exists_X_succ_notMem_of_ne_coordPointZero hy
  let r₀ : QuadricIdx N := ⟨(k.succ, k.succ), fun h ↦ Fin.succ_ne_zero k (congrArg Prod.fst h)⟩
  have hr₀ : quadricMonomial K N r₀ ∉ (i_Y y).asHomogeneousIdeal.toIdeal := by
    intro hmem
    rw [quadricMonomial_def] at hmem
    rcases (i_Y y).isPrime.mem_or_mem hmem with h | h <;> exact hk h
  obtain ⟨G, hG_ne, hG⟩ :=
    exists_nonzero_linear_poly_notMem_prime (K := K) (i_Y y).asHomogeneousIdeal.toIdeal
      (quadricMonomial K N) ⟨r₀, hr₀⟩
  refine ⟨G, hG_ne, fun t ht hmem ↦ hG t ht ?_⟩
  have heq : (∑ r : QuadricIdx N, t r • quadricMonomial K N r) =
      ∑ r : QuadricIdx N, C (t r) * quadricMonomial K N r := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [heq]
  exact hmem

/-- Ideal sheaf of a hypersurface slice composed with a closed immersion `j : Y ⟶ X` on any affine
open `U ≤ i_X ⁻¹ᵁ D₊(X_l)`. -/
lemma ker_ideal_sliceProj_comp {N : ℕ} {X Y : Scheme.{u}}
    [X.Over (Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [i_X.IsOver (Spec (.of K))]
    (j : Y ⟶ X) [IsClosedImmersion j]
    {Q : MvPolynomial (Fin (N + 1)) K} (hQ : Q ∈ projSpaceGraded K N 2)
    (l : Fin (N + 1)) (U : X.affineOpens)
    (hUle : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)) :
    let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    (sliceProj (j ≫ i_X) Q hQ ≫ j).ker.ideal U =
      j.ker.ideal U ⊔
        Ideal.span {chartCoordAlgHom i_X l U.1 hUle (TauCeti.dehomogenize l Q)} := by
  dsimp only
  let _ : Y.Over (Spec (.of K)) := ⟨j ≫ (X ↘ Spec (.of K))⟩
  have _ : j.IsOver (Spec (.of K)) := ⟨rfl⟩
  let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
  let V : Y.Opens := j ⁻¹ᵁ U.1
  have hV_aff : IsAffineOpen V := U.2.preimage j
  have hV_le : V ≤ (j ≫ i_X) ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l) := by
    rw [Scheme.Hom.comp_preimage]
    exact j.preimage_mono hUle
  let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
  let fX : Γ(X, U.1) := chartCoordAlgHom i_X l U.1 hUle (TauCeti.dehomogenize l Q)
  let fY : Γ(Y, V) := chartCoordAlgHom (j ≫ i_X) l V hV_le (TauCeti.dehomogenize l Q)
  have hfY_eq : fY = (j.app U.1).hom fX := by
    dsimp only [fX, fY]
    have hring : CommRingCat.ofHom (chartCoordAlgHom (j ≫ i_X) l V hV_le).toRingHom =
        CommRingCat.ofHom (chartCoordAlgHom i_X l U.1 hUle).toRingHom ≫ j.app U.1 := by
      apply Spec.map_injective
      rw [Spec.map_comp, ← cancel_epi hV_aff.isoSpec.hom,
        SpecMap_chartCoordAlgHom (j ≫ i_X) l V hV_aff hV_le]
      have hmap : hV_aff.isoSpec.hom ≫ Spec.map (j.app U.1) =
          (j ∣_ U.1) ≫ U.2.isoSpec.hom := by
        rw [hV_aff.isoSpec_hom, U.2.isoSpec_hom]
        exact Scheme.Opens.toSpecΓ_naturality j U.1
      rw [← Category.assoc, hmap, Category.assoc, SpecMap_chartCoordAlgHom i_X l U.1 U.2 hUle,
        ← Category.assoc]
      congr 1
      rw [← cancel_mono (Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)).ι,
        Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι_assoc]
    have h1 := ConcreteCategory.congr_hom hring (TauCeti.dehomogenize l Q)
    exact h1
  let s := sliceProj (j ≫ i_X) Q hQ
  obtain ⟨e, he⟩ := hypersurfaceSlice_chart_iso (j ≫ i_X) Q hQ l V hV_aff hV_le
  -- Compute `RingHom.ker (s.app V) = Ideal.span {fY}`.
  have hs_ker : RingHom.ker (s.app V).hom = Ideal.span {fY} := by
    let qm : Γ(Y, V) ⟶ CommRingCat.of (Γ(Y, V) ⧸ Ideal.span {fY}) :=
      CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {fY}))
    have hfac : Spec.map qm =
        e.inv ≫ (s ∣_ V) ≫ hV_aff.isoSpec.hom := by
      rw [← he, Iso.inv_hom_id_assoc]
    have happs : (Spec.map qm).appTop =
        hV_aff.isoSpec.hom.appTop ≫ (s ∣_ V).appTop ≫ e.inv.appTop := by
      rw [hfac, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc]
    have hring_eq : qm =
        (Scheme.ΓSpecIso Γ(Y, V)).inv ≫ hV_aff.isoSpec.hom.appTop ≫
          (s ∣_ V).appTop ≫ e.inv.appTop ≫
          (Scheme.ΓSpecIso (.of (Γ(Y, V) ⧸ Ideal.span {fY}))).hom := by
      rw [← cancel_mono (Scheme.ΓSpecIso (.of (Γ(Y, V) ⧸ Ideal.span {fY}))).inv]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [Scheme.ΓSpecIso_inv_naturality qm, happs]
    have htop_V : (Scheme.ΓSpecIso Γ(Y, V)).inv ≫ hV_aff.isoSpec.hom.appTop =
        V.topIso.inv := by
      rw [hV_aff.isoSpec_hom, Scheme.Opens.toSpecΓ, Scheme.Hom.comp_appTop, ← Category.assoc]
      have hnat : (Scheme.ΓSpecIso Γ(Y, V)).inv ≫ (Spec.map V.topIso.inv).appTop =
          V.topIso.inv ≫ (Scheme.ΓSpecIso Γ(V, ⊤)).inv :=
        (Scheme.ΓSpecIso_inv_naturality V.topIso.inv).symm
      rw [hnat, Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
    have htop_eq : ∀ {Z : Scheme.{u}} (W : Z.Opens),
        W.topIso.inv = W.ι.appLE W ⊤ W.ι_preimage_self.ge := fun W ↦ by
      rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
      rfl
    have happLE_eq : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (_ : f = g)
        (U' : B.Opens) (W' : A.Opens) (ef : W' ≤ f ⁻¹ᵁ U') (eg : W' ≤ g ⁻¹ᵁ U'),
        f.appLE U' W' ef = g.appLE U' W' eg := by
      rintro _ _ _ _ rfl _ _ _ _
      rfl
    have hres_s : V.topIso.inv ≫ (s ∣_ V).appTop = s.app V ≫ (s ⁻¹ᵁ V).topIso.inv := by
      have h1 : (s ∣_ V).appTop = (s ∣_ V).appLE ⊤ ⊤ (Scheme.Hom.preimage_top (s ∣_ V)).ge :=
        (Scheme.Hom.appLE_eq_app (s ∣_ V)).symm
      rw [htop_eq V, htop_eq (s ⁻¹ᵁ V), h1, Scheme.Hom.app_eq_appLE]
      exact (Scheme.Hom.appLE_comp_appLE (s ∣_ V) V.ι V ⊤ ⊤ _ _).trans
        ((happLE_eq (morphismRestrict_ι s V) V ⊤ _ _).trans
          (Scheme.Hom.appLE_comp_appLE (s ⁻¹ᵁ V).ι s V (s ⁻¹ᵁ V) ⊤ _ _).symm)
    -- Directly compare kernels using the isomorphism on the codomain.
    let eAppTop : Γ(↑(s ⁻¹ᵁ V), ⊤) ≅ Γ(Spec (.of (Γ(Y, V) ⧸ Ideal.span {fY})), ⊤) :=
      { hom := e.inv.appTop
        inv := e.hom.appTop
        hom_inv_id := by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
        inv_hom_id := by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop] }
    let isoCod : Γ(hypersurfaceSlice (j ≫ i_X) Q hQ, s ⁻¹ᵁ V) ≅
        CommRingCat.of (Γ(Y, V) ⧸ Ideal.span {fY}) :=
      (s ⁻¹ᵁ V).topIso.symm ≪≫ eAppTop ≪≫
        (Scheme.ΓSpecIso (.of (Γ(Y, V) ⧸ Ideal.span {fY})))
    have hqm : qm = s.app V ≫ isoCod.hom := by
      calc qm
          = ((Scheme.ΓSpecIso Γ(Y, V)).inv ≫ hV_aff.isoSpec.hom.appTop) ≫
              (s ∣_ V).appTop ≫ e.inv.appTop ≫
              (Scheme.ΓSpecIso (.of (Γ(Y, V) ⧸ Ideal.span {fY}))).hom := by
            simpa only [Category.assoc] using hring_eq
        _ = (V.topIso.inv ≫ (s ∣_ V).appTop) ≫ e.inv.appTop ≫
              (Scheme.ΓSpecIso (.of (Γ(Y, V) ⧸ Ideal.span {fY}))).hom := by
            rw [htop_V, Category.assoc]
        _ = s.app V ≫ isoCod.hom := by
            rw [hres_s]; simp only [isoCod, eAppTop, Category.assoc, Iso.trans_hom, Iso.symm_hom]
    ext a
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    change (s.app V).hom a = 0 ↔ qm.hom a = 0
    rw [hqm, CommRingCat.hom_comp, RingHom.comp_apply]
    exact ⟨fun h ↦ by rw [h, map_zero],
      fun h ↦ (ConcreteCategory.bijective_of_isIso isoCod.hom).1 (h.trans (map_zero _).symm)⟩
  -- Combine `j.app U.1` (surjective since `j` is a closed immersion) with `s.app V`.
  have hcomp_ker : (s ≫ j).ker.ideal U = (RingHom.ker (s.app V).hom).comap (j.app U.1).hom := by
    rw [Scheme.Hom.ker_apply, Scheme.Hom.comp_app]
    ext a
    simp only [RingHom.mem_ker, Ideal.mem_comap]
    rfl
  have hj_ker : j.ker.ideal U = RingHom.ker (j.app U.1).hom :=
    Scheme.Hom.ker_apply j U
  have hj_surj : Function.Surjective (j.app U.1).hom :=
    j.app_surjective U.1 U.2
  rw [hcomp_ker, hs_ker, hfY_eq, hj_ker]
  have hspan_map : Ideal.span {(j.app U.1).hom fX} =
      (Ideal.span {fX}).map (j.app U.1).hom := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [hspan_map, Ideal.comap_map_of_surjective _ hj_surj, sup_comm, RingHom.ker_eq_comap_bot]

end LocalBertiniHelpers

section BertiniStep

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Single Bertini slicing step by a quadric vanishing at `[1 : 0 : … : 0]`. -/
theorem exists_quadric_bertini_slice {N : ℕ} {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [IsClosedImmersion i_Y] [i_Y.IsOver (Spec (.of K))]
    (x_Y : Spec (.of K) ⟶ Y) (hx_over : x_Y ≫ (Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hx_emb : x_Y ≫ i_Y = coordPointZero K N)
    (B : Set Y) (hB_cl : IsClosed B)
    (hB_sm : (((Y ↘ Spec (.of K)).smoothLocus : Set Y)ᶜ) ⊆ B)
    (hx_notB : x_Y (IsLocalRing.closedPoint K) ∉ B)
    {b m : WithBot ℕ} (hB_dim : closedSetDimLe B b)
    (hY_dim : closedSetDimLe (Set.univ : Set Y) m)
    {d : ℕ} (hd : 1 ≤ d)
    (hstalk_dim : ∀ y : Y, y ∉ B → IsClosed ({y} : Set Y) →
      ringKrullDim (Y.presheaf.stalk y) = (d : WithBot ℕ∞)) :
    ∃ (Q : MvPolynomial (Fin (N + 1)) K) (hQ : Q ∈ projSpaceGraded K N 2),
      MvPolynomial.eval (Pi.single 0 (1 : K)) Q = 0 ∧
      let Y' := hypersurfaceSlice i_Y Q hQ
      let j : Y' ⟶ Y := sliceProj i_Y Q hQ
      (∃ x' : Spec (.of K) ⟶ Y', x' ≫ j = x_Y) ∧
      (((j ≫ (Y ↘ Spec (.of K))).smoothLocus : Set Y')ᶜ ⊆ j ⁻¹' B) ∧
      closedSetDimLe (j ⁻¹' B) (dimPred b) ∧
      closedSetDimLe (Set.univ : Set Y') (dimPred m) ∧
      (∀ x' : Y', j x' ∉ B → IsClosed ({x'} : Set Y') →
        ringKrullDim (Y'.presheaf.stalk x') = ((d - 1 : ℕ) : WithBot ℕ∞)) := by
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  let U_sm : Y.Opens := ⟨Bᶜ, hB_cl.isOpen_compl⟩
  have hUsm_le : U_sm ≤ (Y ↘ Spec (.of K)).smoothLocus := fun y hy ↦ by
    by_contra hnot
    exact hy (hB_sm hnot)
  have _ : SmoothOfRelativeDimension d (U_sm.ι ≫ (Y ↘ Spec (.of K))) :=
    smoothOfRelativeDimension_of_open_subset_smoothLocus U_sm hUsm_le d hstalk_dim
  have hx_cl : IsClosed ({x_Y pt} : Set Y) := by
    have _ : IsSeparated (Y ↘ Spec (.of K)) := by
      have hfac : (Y ↘ Spec (.of K)) = i_Y ≫ (projSpace K N ↘ Spec (.of K)) :=
        (comp_over i_Y (Spec (.of K))).symm
      rw [hfac]
      infer_instance
    have _ : IsClosedImmersion x_Y :=
      isClosedImmersion_of_comp_eq_id (Y ↘ Spec (.of K)) x_Y hx_over
    have hrange : Set.range x_Y = {x_Y pt} := by
      ext z
      exact ⟨fun ⟨t, ht⟩ ↦ by rw [Subsingleton.elim t pt] at ht; exact ht.symm,
        fun hz ↦ ⟨pt, hz.symm⟩⟩
    rw [← hrange]
    exact x_Y.isClosedEmbedding.isClosed_range
  -- (1) Regularity polynomial `G₀` at the basepoint `x_Y pt` on chart `D₊(X₀)`.
  have hx_U0 : x_Y pt ∈ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X 0) := by
    change i_Y (x_Y pt) ∈ Proj.basicOpen (projSpaceGraded K N) (X 0)
    rw [Proj.mem_basicOpen, ← Scheme.Hom.comp_apply, hx_emb,
      coordPointZero_apply_mem_iff N one_pos (X_mem_projSpaceGraded K N 0)]
    simp
  obtain ⟨h0, hx_h0, hh0_le, hh0_sm⟩ :=
    exists_standardSmooth_basicOpen_of_mem_open i_Y U_sm d 0 hx_notB hx_U0
  let W0_l := Proj.basicOpen (projSpaceGraded K N) (X 0)
  let U0_l := i_Y ⁻¹ᵁ W0_l
  let V0 := Y.basicOpen h0
  have hU0_aff : IsAffineOpen U0_l :=
    (Proj.isAffineOpen_basicOpen (projSpaceGraded K N) (X 0)
      (X_mem_projSpaceGraded K N 0) one_pos).preimage i_Y
  have hV0_aff : IsAffineOpen V0 := hU0_aff.basicOpen h0
  have hV0_le : V0 ≤ U0_l := Y.basicOpen_le h0
  have hG0_ex : ∃ G0 : MvPolynomial (QuadricIdx N) K, G0 ≠ 0 ∧
      ∀ t : QuadricIdx N → K, MvPolynomial.eval t G0 ≠ 0 →
        let _ : Algebra K Γ(Y, V0) := ((Y.baseRingToStructurePresheaf K).app (op V0)).hom.toAlgebra
        let φ := chartCoordAlgHom i_Y 0 V0 hV0_le
        let Q_t := ∑ r : QuadricIdx N, C (t r) * quadricMonomial K N r
        ∃ D : Derivation K Γ(Y, V0) Γ(Y, V0),
          D (φ (TauCeti.dehomogenize 0 Q_t)) ∉ (hV0_aff.primeIdealOf ⟨x_Y pt, hx_h0⟩).asIdeal := by
    let _ : Algebra K Γ(Y, V0) := ((Y.baseRingToStructurePresheaf K).app (op V0)).hom.toAlgebra
    have _ : Algebra.IsStandardSmoothOfRelativeDimension d K Γ(Y, V0) := hh0_sm.toAlgebra
    have hspan0 := span_kaehlerDifferential_chartCoordAlgHom_basicOpen i_Y 0 h0
    obtain ⟨G0, hG0_ne, hG0⟩ := exists_nonzero_poly_quadric_regular_at_prime (K := K) (d := d)
      (by omega) (chartCoordAlgHom i_Y 0 V0 hV0_le) hspan0
      (hV0_aff.primeIdealOf ⟨x_Y pt, hx_h0⟩).asIdeal
    refine ⟨G0, hG0_ne, fun t ht ↦ ?_⟩
    dsimp only
    have hdehom : TauCeti.dehomogenize 0 (∑ r : QuadricIdx N, C (t r) * quadricMonomial K N r) =
        ∑ r : QuadricIdx N, C (t r) * TauCeti.dehomogenize 0 (quadricMonomial K N r) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by
        rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    rw [hdehom]
    exact hG0 t ht
  obtain ⟨G0, hG0_ne, hG0⟩ := hG0_ex
  -- (2) Finite open cover of `U_sm \ {x_Y pt}` with Bertini regularity polynomials.
  have hcov_pt (y : Y) (hy : y ∈ (U_sm : Set Y) \ {x_Y pt}) :
      ∃ (l : Fin (N + 1)) (h : Γ(Y, i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)))
        (G : MvPolynomial (QuadricIdx N) K),
        y ∈ Y.basicOpen h ∧ Y.basicOpen h ≤ U_sm ∧ G ≠ 0 ∧
        ∀ t : QuadricIdx N → K, MvPolynomial.eval t G ≠ 0 →
          let U_l := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)
          let V := Y.basicOpen h
          have hUl_aff : IsAffineOpen U_l :=
            (Proj.isAffineOpen_basicOpen (projSpaceGraded K N) (X l)
              (X_mem_projSpaceGraded K N l) one_pos).preimage i_Y
          let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
          let φ := chartCoordAlgHom i_Y l V (Y.basicOpen_le h)
          let Q_t := ∑ r : QuadricIdx N, C (t r) * quadricMonomial K N r
          ∀ z : V, φ (TauCeti.dehomogenize l Q_t) ∈ ((hUl_aff.basicOpen h).primeIdealOf z).asIdeal →
            algebraMap Γ(Y, V)
                (Localization.AtPrime ((hUl_aff.basicOpen h).primeIdealOf z).asIdeal)
                (φ (TauCeti.dehomogenize l Q_t)) ∉
              IsLocalRing.maximalIdeal
                (Localization.AtPrime ((hUl_aff.basicOpen h).primeIdealOf z).asIdeal) ^ 2 := by
    have hy_ne_x : y ≠ x_Y pt := hy.2
    have hiy_ne : i_Y y ≠ coordPointZero K N pt := fun heq ↦
      hy_ne_x (i_Y.isClosedEmbedding.injective (heq.trans (by rw [← hx_emb]; rfl)))
    have hcov := iSup_basicOpen_projSpace_eq_top K N
    have hiy_cov : i_Y y ∈ ⨆ l : Fin (N + 1), Proj.basicOpen (projSpaceGraded K N) (X l) := by
      rw [hcov]; trivial
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hiy_cov
    obtain ⟨h1, hy_h1, hh1_le, hh1_sm⟩ :=
      exists_standardSmooth_basicOpen_of_mem_open i_Y U_sm d l hy.1 hl
    let W_l := Proj.basicOpen (projSpaceGraded K N) (X l)
    let U_l := i_Y ⁻¹ᵁ W_l
    have hUl_aff : IsAffineOpen U_l :=
      (Proj.isAffineOpen_basicOpen (projSpaceGraded K N) (X l)
        (X_mem_projSpaceGraded K N l) one_pos).preimage i_Y
    by_cases hl0 : l = 0
    · subst hl0
      obtain ⟨k, hk⟩ := exists_X_succ_notMem_of_ne_coordPointZero hiy_ne
      let _ : Algebra K Γ(Y, U_l) := ((Y.baseRingToStructurePresheaf K).app (op U_l)).hom.toAlgebra
      let gk : Γ(Y, U_l) := chartCoordAlgHom i_Y 0 U_l le_rfl (X k)
      have hy_gk : y ∈ Y.basicOpen gk := by
        have hl_pre : y ∈ U_l := hl
        let yU : (U_l : Scheme.{u}) := ⟨y, hl_pre⟩
        let p0 : (Proj.basicOpen (projSpaceGraded K N) (X 0) : Scheme.{u}) := ⟨i_Y y, hl⟩
        rw [show y = ((⟨y, hl_pre⟩ : U_l) : Y) from rfl,
          hUl_aff.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hl_pre⟩]
        intro hmem
        have hp_img : PrimeSpectrum.comap (chartCoordAlgHom i_Y 0 U_l le_rfl).toRingHom
            (hUl_aff.primeIdealOf yU) = (projSpaceChartIso K N 0).hom p0 := by
          change Spec.map (CommRingCat.ofHom (chartCoordAlgHom i_Y 0 U_l le_rfl).toRingHom)
            (hUl_aff.isoSpec.hom yU) = _
          rw [← Scheme.Hom.comp_apply, SpecMap_chartCoordAlgHom i_Y 0 U_l hUl_aff le_rfl,
            Scheme.Hom.comp_apply]
          congr 1; apply Subtype.ext
          change W_l.ι _ = i_Y y
          rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι]; rfl
        have hXk_mem : X k ∈ ((projSpaceChartIso K N 0).hom p0).asIdeal := by
          rw [← hp_img]; exact hmem
        have hdehom_k : TauCeti.dehomogenize (R := K) 0 (X k.succ) = X k := by
          simp [TauCeti.dehomogenize_X]
        have hpt : Spec.map (CommRingCat.ofHom (projSpaceAwayEquiv K N 0).toRingHom)
            ((projSpaceChartIso K N 0).hom p0) =
            (Proj.basicOpenIsoSpec (projSpaceGraded K N) (X 0)
              (X_mem_projSpaceGraded K N 0) one_pos).hom p0 := by
          apply (Proj.basicOpenIsoSpec (projSpaceGraded K N) (X 0)
            (X_mem_projSpaceGraded K N 0) one_pos).inv.isOpenEmbedding.injective
          rw [← Scheme.Hom.comp_apply, ← projSpaceChartIso_inv_eq]
          change ((projSpaceChartIso K N 0).hom ≫ (projSpaceChartIso K N 0).inv) p0 =
            ((Proj.basicOpenIsoSpec (projSpaceGraded K N) (X 0)
              (X_mem_projSpaceGraded K N 0) one_pos).hom ≫
              (Proj.basicOpenIsoSpec (projSpaceGraded K N) (X 0)
                (X_mem_projSpaceGraded K N 0) one_pos).inv) p0
          simp
        have hmem_aw : (projSpaceAwayEquiv K N 0).symm (X k) ∈
            ((Proj.basicOpenIsoSpec (projSpaceGraded K N) (X 0)
              (X_mem_projSpaceGraded K N 0) one_pos).hom p0).asIdeal := by
          rw [← hpt]
          change (projSpaceAwayEquiv K N 0) ((projSpaceAwayEquiv K N 0).symm (X k)) ∈
            ((projSpaceChartIso K N 0).hom p0).asIdeal
          rwa [AlgEquiv.apply_symm_apply]
        have helem : (projSpaceAwayEquiv K N 0).symm (X k) =
            Away.isLocalizationElem (X_mem_projSpaceGraded K N 0)
              (X_mem_projSpaceGraded K N k.succ) := by
          apply (projSpaceAwayEquiv K N 0).injective
          rw [AlgEquiv.apply_symm_apply]
          have h1' : Away.isLocalizationElem (X_mem_projSpaceGraded K N 0)
              (X_mem_projSpaceGraded K N k.succ) =
              Away.mk (projSpaceGraded K N) (X_mem_projSpaceGraded K N 0) 1 (X k.succ)
                (by simpa using X_mem_projSpaceGraded K N k.succ) := by
            apply HomogeneousLocalization.val_injective
            simp [Away.isLocalizationElem, Away.val_mk]
          rw [h1', projSpaceAwayEquiv_mk, hdehom_k]
        rw [helem] at hmem_aw
        have hpre := Proj.awayι_preimage_basicOpen (projSpaceGraded K N)
          (X_mem_projSpaceGraded K N 0) one_pos (X_mem_projSpaceGraded K N k.succ) one_pos
        have hnot_bo : i_Y y ∉ Proj.basicOpen (projSpaceGraded K N) (X k.succ) := by
          intro hbo
          have hmem_pre : (Proj.basicOpenIsoSpec (projSpaceGraded K N) (X 0)
              (X_mem_projSpaceGraded K N 0) one_pos).hom p0 ∈
              PrimeSpectrum.basicOpen (Away.isLocalizationElem (X_mem_projSpaceGraded K N 0)
                (X_mem_projSpaceGraded K N k.succ)) := by
            rw [← hpre]
            change Proj.awayι (projSpaceGraded K N) (X 0) (X_mem_projSpaceGraded K N 0) one_pos
                ((Proj.basicOpenIsoSpec (projSpaceGraded K N) (X 0)
                  (X_mem_projSpaceGraded K N 0) one_pos).hom p0) ∈
                Proj.basicOpen (projSpaceGraded K N) (X k.succ)
            rw [← Scheme.Hom.comp_apply, ← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
            exact hbo
          exact hmem_pre hmem_aw
        exact hk (by rwa [Proj.mem_basicOpen, not_not] at hnot_bo)
      let h := h1 * gk
      let V := Y.basicOpen h
      have hy_h : y ∈ V := by
        dsimp only [V, h]; rw [Scheme.basicOpen_mul]; exact ⟨hy_h1, hy_gk⟩
      have hV_le_h1 : V ≤ Y.basicOpen h1 := by
        dsimp only [V, h]; rw [Scheme.basicOpen_mul]; exact inf_le_left
      have hV_le_sm : V ≤ U_sm := hV_le_h1.trans hh1_le
      have hV_sm :
          ((Y.baseRingToStructurePresheaf K).app (op V)).hom.IsStandardSmoothOfRelativeDimension
            d := by
        let gk1 : Γ(Y, Y.basicOpen h1) := Y.presheaf.map (homOfLE (Y.basicOpen_le h1)).op gk
        have hV_eq : V = Y.basicOpen gk1 := by
          dsimp only [V, h, gk1]
          rw [Scheme.basicOpen_res, Scheme.basicOpen_mul, inf_comm]
        have hloc_gk1 : IsLocalization.Away gk1 Γ(Y, Y.basicOpen gk1) :=
          (hUl_aff.basicOpen h1).isLocalization_basicOpen gk1
        have hsm_gk1 :
            ((Y.baseRingToStructurePresheaf K).app
              (op (Y.basicOpen gk1))).hom.IsStandardSmoothOfRelativeDimension d := by
          let _ : Algebra Γ(Y, Y.basicOpen h1) Γ(Y, Y.basicOpen gk1) :=
            (Y.presheaf.map (homOfLE (Y.basicOpen_le gk1)).op).hom.toAlgebra
          have hnat : (Y.baseRingToStructurePresheaf K).app (op (Y.basicOpen gk1)) =
              (Y.baseRingToStructurePresheaf K).app (op (Y.basicOpen h1)) ≫
                Y.presheaf.map (homOfLE (Y.basicOpen_le gk1)).op := by
            simpa using (Y.baseRingToStructurePresheaf K).naturality
              (homOfLE (Y.basicOpen_le gk1)).op
          rw [hnat, CommRingCat.hom_comp]
          have hstab :=
            RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway d
          exact hstab.right _ gk1 _ hh1_sm
        rw [hV_eq]; exact hsm_gk1
      -- On `V = Y.basicOpen (h1 * gk)`, `chartCoordAlgHom i_Y 0 V _ (X k)` is a unit.
      let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
      have _ : Algebra.IsStandardSmoothOfRelativeDimension d K Γ(Y, V) := hV_sm.toAlgebra
      have hu_k : IsUnit (chartCoordAlgHom i_Y 0 V (Y.basicOpen_le h) (X k)) := by
        have hres_k : chartCoordAlgHom i_Y 0 V (Y.basicOpen_le h) (X k) =
            (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom gk := by
          have hring : CommRingCat.ofHom (chartCoordAlgHom i_Y 0 V (Y.basicOpen_le h)).toRingHom =
              CommRingCat.ofHom (chartCoordAlgHom i_Y 0 U_l le_rfl).toRingHom ≫
                Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op := by
            apply Spec.map_injective
            rw [Spec.map_comp, ← cancel_epi (hUl_aff.basicOpen h).isoSpec.hom,
              SpecMap_chartCoordAlgHom i_Y 0 V (hUl_aff.basicOpen h) (Y.basicOpen_le h)]
            have hmap : (hUl_aff.basicOpen h).isoSpec.hom ≫
                Spec.map (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op) =
                Y.homOfLE (Y.basicOpen_le h) ≫ hUl_aff.isoSpec.hom := by
              rw [(hUl_aff.basicOpen h).isoSpec_hom, hUl_aff.isoSpec_hom]
              exact Scheme.Opens.toSpecΓ_SpecMap_presheaf_map V U_l (Y.basicOpen_le h)
            rw [← Category.assoc, hmap, Category.assoc,
              SpecMap_chartCoordAlgHom i_Y 0 U_l hUl_aff le_rfl, ← Category.assoc]
            congr 1
            rw [← cancel_mono W_l.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
              Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc]
          exact ConcreteCategory.congr_hom hring (X k)
        rw [hres_k]
        have hunit_h : IsUnit ((Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom h) :=
          Y.toRingedSpace.isUnit_res_basicOpen h
        have hmul_eq : (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom h =
            (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom h1 *
              (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom gk := map_mul _ h1 gk
        rw [hmul_eq] at hunit_h
        exact isUnit_of_mul_isUnit_right hunit_h
      obtain ⟨RU, hRU⟩ :=
        quadricRightInv_chartZero_away (chartCoordAlgHom i_Y 0 V (Y.basicOpen_le h)) k hu_k
      have hspan := span_kaehlerDifferential_chartCoordAlgHom_basicOpen i_Y 0 h
      obtain ⟨G, hG_ne, hG⟩ := exists_nonzero_poly_regular_quotient_of_span_rightInv (K := K)
        (d := d) (chartCoordAlgHom i_Y 0 V (Y.basicOpen_le h)) hspan
        (fun r : QuadricIdx N ↦ TauCeti.dehomogenize 0 (quadricMonomial K N r)) RU hRU
      refine ⟨0, h, G, hy_h, hV_le_sm, hG_ne, fun t ht z hz ↦ ?_⟩
      dsimp only at hz ⊢
      have hdehom : TauCeti.dehomogenize 0 (∑ r : QuadricIdx N, C (t r) * quadricMonomial K N r) =
          ∑ r : QuadricIdx N, C (t r) * TauCeti.dehomogenize 0 (quadricMonomial K N r) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by
          rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      rw [hdehom] at hz ⊢
      exact (hG t ht).2 ((hUl_aff.basicOpen h).primeIdealOf z).asIdeal hz
    · let V := Y.basicOpen h1
      let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
      have _ : Algebra.IsStandardSmoothOfRelativeDimension d K Γ(Y, V) := hh1_sm.toAlgebra
      obtain ⟨RU, hRU⟩ :=
        quadricRightInv_chartPos (chartCoordAlgHom i_Y l V (Y.basicOpen_le h1)) hl0
      have hspan := span_kaehlerDifferential_chartCoordAlgHom_basicOpen i_Y l h1
      obtain ⟨G, hG_ne, hG⟩ := exists_nonzero_poly_regular_quotient_of_span_rightInv (K := K)
        (d := d) (chartCoordAlgHom i_Y l V (Y.basicOpen_le h1)) hspan
        (fun r : QuadricIdx N ↦ TauCeti.dehomogenize l (quadricMonomial K N r)) RU hRU
      refine ⟨l, h1, G, hy_h1, hh1_le, hG_ne, fun t ht z hz ↦ ?_⟩
      dsimp only at hz ⊢
      have hdehom : TauCeti.dehomogenize l (∑ r : QuadricIdx N, C (t r) * quadricMonomial K N r) =
          ∑ r : QuadricIdx N, C (t r) * TauCeti.dehomogenize l (quadricMonomial K N r) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by
          rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      rw [hdehom] at hz ⊢
      exact (hG t ht).2 ((hUl_aff.basicOpen h1).primeIdealOf z).asIdeal hz
  let S_diff : Set Y := (U_sm : Set Y) \ {x_Y pt}
  choose l_pt h_pt G_pt hy_pt hle_pt hG_ne_pt hG_pt using fun y : ↥S_diff ↦
    hcov_pt y.1 y.2
  have hcomp : IsCompact S_diff := TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨S_cov, hS_cov⟩ := hcomp.elim_finite_subcover
    (fun y : ↥S_diff ↦ (Y.basicOpen (h_pt y) : Set Y))
    (fun y ↦ (Y.basicOpen (h_pt y)).isOpen)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hy_pt ⟨y, hy⟩⟩)
  -- (3) Avoiding generic points of irreducible components of `B` and `Set.univ : Set Y`.
  let U_all : Set Y := Set.univ
  have hB_fin : (irreducibleComponents (B : Type _)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hY_fin : (irreducibleComponents (U_all : Type _)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hB_poly (W : irreducibleComponents (B : Type _)) :
      ∃ G : MvPolynomial (QuadricIdx N) K, G ≠ 0 ∧
        ∀ t : QuadricIdx N → K, MvPolynomial.eval t G ≠ 0 →
          ∀ η : Y, IsGenericPoint η ((Subtype.val : B → Y) '' W.1) →
            (∑ r : QuadricIdx N, C (t r) * quadricMonomial K N r) ∉
              (i_Y η).asHomogeneousIdeal := by
    have hW_irr : IsIrreducible ((Subtype.val : B → Y) '' W.1) :=
      W.2.1.image Subtype.val continuous_subtype_val.continuousOn
    have hW_cl : IsClosed ((Subtype.val : B → Y) '' W.1) :=
      hB_cl.isClosedEmbedding_subtypeVal.isClosedMap W.1
        (isClosed_of_mem_irreducibleComponents W.1 W.2)
    let η0 : Y := hW_irr.genericPoint
    have hη0_gen : IsGenericPoint η0 ((Subtype.val : B → Y) '' W.1) :=
      hW_irr.closure_genericPoint hW_cl
    have hη0_mem : η0 ∈ B := by
      have hmem : η0 ∈ (Subtype.val : B → Y) '' W.1 := by
        rw [← hη0_gen]; exact subset_closure (Set.mem_singleton η0)
      obtain ⟨⟨y, hyB⟩, _, rfl⟩ := hmem
      exact hyB
    have hη0_ne : i_Y η0 ≠ coordPointZero K N pt := fun heq ↦
      hx_notB ((i_Y.isClosedEmbedding.injective (heq.trans (by rw [← hx_emb]; rfl))) ▸ hη0_mem)
    obtain ⟨G, hG_ne, hG⟩ := exists_quadric_avoid_point i_Y η0 hη0_ne
    refine ⟨G, hG_ne, fun t ht η hη ↦ ?_⟩
    have hη_eq : η = η0 := hη.eq hη0_gen
    rw [hη_eq]
    exact hG t ht
  choose G_B hGB_ne hGB using hB_poly
  have hY_poly (W : irreducibleComponents (U_all : Type _)) :
      ∃ G : MvPolynomial (QuadricIdx N) K, G ≠ 0 ∧
        ∀ t : QuadricIdx N → K, MvPolynomial.eval t G ≠ 0 →
          ∀ η : Y, IsGenericPoint η ((Subtype.val : U_all → Y) '' W.1) →
            (∑ r : QuadricIdx N, C (t r) * quadricMonomial K N r) ∉
              (i_Y η).asHomogeneousIdeal := by
    have hW_irr : IsIrreducible ((Subtype.val : U_all → Y) '' W.1) :=
      W.2.1.image Subtype.val continuous_subtype_val.continuousOn
    have hW_cl : IsClosed ((Subtype.val : U_all → Y) '' W.1) :=
      isClosed_univ.isClosedEmbedding_subtypeVal.isClosedMap W.1
        (isClosed_of_mem_irreducibleComponents W.1 W.2)
    let η0 : Y := hW_irr.genericPoint
    have hη0_gen : IsGenericPoint η0 ((Subtype.val : U_all → Y) '' W.1) :=
      hW_irr.closure_genericPoint hW_cl
    have hη0_ne_x : η0 ≠ x_Y pt := by
      intro heq
      -- If `η0 = x_Y pt`, then `W.1 = {x_Y pt}`, contradicting `dim 𝒪_{Y, x_Y pt} = d ≥ 1`.
      have hdim_x : ringKrullDim (Y.presheaf.stalk (x_Y pt)) = (d : WithBot ℕ∞) :=
        hstalk_dim (x_Y pt) hx_notB hx_cl
      have hcoht_x : (1 : ℕ∞) ≤ @Order.coheight Y (specializationPreorder Y) (x_Y pt) := by
        have hco := AlgebraicGeometry.ringKrullDim_stalk_eq_coheight (X := Y) (x_Y pt)
        rw [hdim_x] at hco
        have hd_cast : ((d : ℕ∞) : WithBot ℕ∞) =
            ((@Order.coheight Y (specializationPreorder Y) (x_Y pt) : ℕ∞) : WithBot ℕ∞) := hco
        have hco_eq : @Order.coheight Y (specializationPreorder Y) (x_Y pt) = d :=
          (WithBot.coe_eq_coe.mp hd_cast).symm
        rw [hco_eq]
        exact_mod_cast hd
      obtain ⟨p, hp_head, hp_len⟩ :=
        @Order.exists_series_of_le_coheight Y (specializationPreorder Y) (x_Y pt) 1 hcoht_x
      let y1 : Y := p ⟨1, by omega⟩
      have hlt : @LT.lt Y (specializationPreorder Y).toLT (x_Y pt) y1 := by
        have h0 : p ⟨0, by omega⟩ = x_Y pt := hp_head
        rw [← h0]
        exact p.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hx_in_cl : x_Y pt ∈ closure ({y1} : Set Y) :=
        specializes_iff_mem_closure.mp hlt.le
      have hy1_ne : y1 ≠ x_Y pt := fun h ↦ hlt.ne h.symm
      -- `closure {y1}` is irreducible in `U_all`, so lies in an irreducible component `W'`.
      have hirr1 : IsIrreducible ((Subtype.val : U_all → Y) ⁻¹' closure {y1}) := by
        refine ⟨⟨⟨y1, trivial⟩, subset_closure (Set.mem_singleton y1)⟩, ?_⟩
        intro U1 U2 hU1 hU2 h1 h2
        rw [isOpen_induced_iff] at hU1 hU2
        obtain ⟨U1', hU1', rfl⟩ := hU1
        obtain ⟨U2', hU2', rfl⟩ := hU2
        obtain ⟨⟨a, _⟩, ha1, ha2⟩ := h1
        obtain ⟨⟨b, _⟩, hb1, hb2⟩ := h2
        obtain ⟨z, hz, hz1, hz2⟩ := isIrreducible_singleton.closure.isPreirreducible U1' U2'
          hU1' hU2' ⟨a, ha1, ha2⟩ ⟨b, hb1, hb2⟩
        exact ⟨⟨z, trivial⟩, hz, hz1, hz2⟩
      obtain ⟨W', hW'_comp, hcl_sub_W'⟩ :=
        exists_mem_irreducibleComponents_subset_of_isIrreducible _ hirr1
      have hW_eq_x : (Subtype.val : U_all → Y) '' W.1 = {x_Y pt} := by
        rw [← hη0_gen, heq, hx_cl.closure_eq]
      have hW_sub_W' : W.1 ⊆ W' := by
        rintro ⟨z, _⟩ hz
        have hzx : z = x_Y pt := by
          have : z ∈ (Subtype.val : U_all → Y) '' W.1 := ⟨⟨z, trivial⟩, hz, rfl⟩
          rwa [hW_eq_x, Set.mem_singleton_iff] at this
        subst hzx
        exact hcl_sub_W' hx_in_cl
      have hWW' : W.1 = W' := W.2.eq_of_le hW'_comp.1 hW_sub_W'
      have hy1_in_W : (⟨y1, trivial⟩ : U_all) ∈ W.1 := by
        rw [hWW']
        exact hcl_sub_W' (subset_closure (Set.mem_singleton y1))
      have hy1_img : y1 ∈ (Subtype.val : U_all → Y) '' W.1 :=
        ⟨⟨y1, trivial⟩, hy1_in_W, rfl⟩
      rw [hW_eq_x, Set.mem_singleton_iff] at hy1_img
      exact hy1_ne hy1_img
    have hη0_ne : i_Y η0 ≠ coordPointZero K N pt := fun heq ↦
      hη0_ne_x (i_Y.isClosedEmbedding.injective (heq.trans (by rw [← hx_emb]; rfl)))
    obtain ⟨G, hG_ne, hG⟩ := exists_quadric_avoid_point i_Y η0 hη0_ne
    refine ⟨G, hG_ne, fun t ht η hη ↦ ?_⟩
    have hη_eq : η = η0 := hη.eq hη0_gen
    rw [hη_eq]
    exact hG t ht
  choose G_Y hGY_ne hGY using hY_poly
  -- (4) Multiply all finitely many nonzero polynomials and pick `t` where the product is nonzero.
  let F_B : Finset (irreducibleComponents (B : Type _)) := hB_fin.toFinset.attach.map
    ⟨fun x ↦ ⟨x.1, (hB_fin.mem_toFinset).mp x.2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let F_Y : Finset (irreducibleComponents (U_all : Type _)) := hY_fin.toFinset.attach.map
    ⟨fun x ↦ ⟨x.1, (hY_fin.mem_toFinset).mp x.2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let G_tot : MvPolynomial (QuadricIdx N) K :=
    G0 * (∏ y ∈ S_cov, G_pt y) * (∏ W ∈ F_B, G_B W) * (∏ W ∈ F_Y, G_Y W)
  have hG_tot_ne : G_tot ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hG0_ne ?_) ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun y _ ↦ hG_ne_pt y
    · exact Finset.prod_ne_zero_iff.mpr fun W _ ↦ hGB_ne W
    · exact Finset.prod_ne_zero_iff.mpr fun W _ ↦ hGY_ne W
  obtain ⟨t, ht_tot⟩ := exists_eval_ne_zero_of_ne_zero hG_tot_ne
  have ht0 : MvPolynomial.eval t G0 ≠ 0 := by
    intro h0; apply ht_tot; simp [G_tot, map_mul, h0]
  have ht_pt : ∀ y ∈ S_cov, MvPolynomial.eval t (G_pt y) ≠ 0 := by
    intro y hy h0; apply ht_tot
    have hprod : MvPolynomial.eval t (∏ z ∈ S_cov, G_pt z) = 0 := by
      rw [map_prod]; exact Finset.prod_eq_zero hy h0
    simp [G_tot, map_mul, hprod]
  have ht_B : ∀ W : irreducibleComponents (B : Type _), MvPolynomial.eval t (G_B W) ≠ 0 := by
    intro W h0; apply ht_tot
    have hW_mem : W ∈ F_B := by
      simp only [F_B, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨W.1, hB_fin.mem_toFinset.mpr W.2, rfl⟩
    have hprod : MvPolynomial.eval t (∏ Z ∈ F_B, G_B Z) = 0 := by
      rw [map_prod]; exact Finset.prod_eq_zero hW_mem h0
    simp [G_tot, map_mul, hprod]
  have ht_Y : ∀ W : irreducibleComponents (U_all : Type _), MvPolynomial.eval t (G_Y W) ≠ 0 := by
    intro W h0; apply ht_tot
    have hW_mem : W ∈ F_Y := by
      simp only [F_Y, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨W.1, hY_fin.mem_toFinset.mpr W.2, rfl⟩
    have hprod : MvPolynomial.eval t (∏ Z ∈ F_Y, G_Y Z) = 0 := by
      rw [map_prod]; exact Finset.prod_eq_zero hW_mem h0
    simp [G_tot, map_mul, hprod]
  -- (5) Define `Q` and verify every required property of `Y' = hypersurfaceSlice i_Y Q hQ`.
  let Q : MvPolynomial (Fin (N + 1)) K :=
    ∑ r : QuadricIdx N, C (t r) * quadricMonomial K N r
  have hQ : Q ∈ projSpaceGraded K N 2 := by
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    have h1 := SetLike.mul_mem_graded
      ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C (Fin (N + 1)) (t r)))
      ((MvPolynomial.mem_homogeneousSubmodule 2 _).mpr (isHomogeneous_quadricMonomial N r))
    simpa only [zero_add] using h1
  have hQ0 : MvPolynomial.eval (Pi.single 0 (1 : K)) Q = 0 := by
    simp only [Q, map_sum, map_mul, eval_zeroPoint_quadricMonomial, mul_zero, Finset.sum_const_zero]
  let Y' := hypersurfaceSlice i_Y Q hQ
  let j : Y' ⟶ Y := sliceProj i_Y Q hQ
  have hlift : ∃ x' : Spec (.of K) ⟶ Y', x' ≫ j = x_Y :=
    slice_lift_section_of_eval_zero i_Y hx_over hx_emb hQ hQ0
  have hreg_and_dim (x' : Y') (hx'B : j x' ∉ B) :
      x' ∈ (j ≫ (Y ↘ Spec (.of K))).smoothLocus ∧
        ringKrullDim (Y'.presheaf.stalk x') + 1 = ringKrullDim (Y.presheaf.stalk (j x')) := by
    have hj_sm : j x' ∈ (Y ↘ Spec (.of K)).smoothLocus := hUsm_le hx'B
    by_cases hxeq : j x' = x_Y pt
    · have hx'V0 : j x' ∈ V0 := hxeq ▸ hx_h0
      let _ : Algebra K Γ(Y, V0) := ((Y.baseRingToStructurePresheaf K).app (op V0)).hom.toAlgebra
      obtain ⟨D, hD⟩ := hG0 t ht0
      have hD' : D (chartCoordAlgHom i_Y 0 V0 hV0_le (TauCeti.dehomogenize 0 Q)) ∉
          (hV0_aff.primeIdealOf ⟨j x', hx'V0⟩).asIdeal := by
        have hsub : (⟨j x', hx'V0⟩ : (V0 : Scheme.{u})) = ⟨x_Y pt, hx_h0⟩ := Subtype.ext hxeq
        rw [hsub]
        exact hD
      exact slice_regular_and_dim_drop_at_point i_Y hQ 0 V0 hV0_aff hV0_le x' hx'V0 hj_sm
        (D.algebraMap_notMem_maximalIdeal_sq hD')
    · have hmem_diff : j x' ∈ S_diff := ⟨hx'B, hxeq⟩
      have hmem_uni := hS_cov hmem_diff
      simp only [Set.mem_iUnion] at hmem_uni
      obtain ⟨y0, hy0_mem, hx'V⟩ := hmem_uni
      let l := l_pt y0
      let h := h_pt y0
      let U_l := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)
      let V := Y.basicOpen h
      have hUl_aff : IsAffineOpen U_l :=
        (Proj.isAffineOpen_basicOpen (projSpaceGraded K N) (X l)
          (X_mem_projSpaceGraded K N l) one_pos).preimage i_Y
      have hV_aff : IsAffineOpen V := hUl_aff.basicOpen h
      let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
      have hf_mem : chartCoordAlgHom i_Y l V (Y.basicOpen_le h) (TauCeti.dehomogenize l Q) ∈
          (hV_aff.primeIdealOf ⟨j x', hx'V⟩).asIdeal := by
        obtain ⟨e, he⟩ := hypersurfaceSlice_chart_iso i_Y Q hQ l V hV_aff (Y.basicOpen_le h)
        let f := chartCoordAlgHom i_Y l V (Y.basicOpen_le h) (TauCeti.dehomogenize l Q)
        have hx'V_pre : x' ∈ sliceProj i_Y Q hQ ⁻¹ᵁ V := hx'V
        let xV : (sliceProj i_Y Q hQ ⁻¹ᵁ V : Scheme.{u}) := ⟨x', hx'V_pre⟩
        let z := e.hom xV
        have hz : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) z =
            hV_aff.primeIdealOf ⟨j x', hx'V⟩ := by
          dsimp only [z]
          rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
          have hres : (sliceProj i_Y Q hQ ∣_ V) xV = ⟨j x', hx'V⟩ := by
            apply Subtype.ext
            change V.ι ((sliceProj i_Y Q hQ ∣_ V) xV) = j x'
            rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]; rfl
          rw [hres]; rfl
        rw [← hz]
        change Ideal.Quotient.mk (Ideal.span {f}) f ∈ z.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
        exact z.asIdeal.zero_mem
      have hnot_sq := hG_pt y0 t (ht_pt y0 hy0_mem) ⟨j x', hx'V⟩ hf_mem
      exact slice_regular_and_dim_drop_at_point i_Y hQ l V hV_aff (Y.basicOpen_le h) x' hx'V
        hj_sm hnot_sq
  have hsm_sub : (((j ≫ (Y ↘ Spec (.of K))).smoothLocus : Set Y')ᶜ) ⊆ j ⁻¹' B := fun x' hx' ↦ by
    by_contra hx'B
    exact hx' (hreg_and_dim x' hx'B).1
  have hB'_dim : closedSetDimLe (j ⁻¹' B) (dimPred b) := by
    have hpre : j ⁻¹' B = j ⁻¹' (B ∩ Set.range j) := by
      ext x'; exact ⟨fun h ↦ ⟨h, Set.mem_range_self x'⟩, fun h ↦ h.1⟩
    rw [hpre]
    refine closedSetDimLe_preimage_of_isClosedEmbedding j.isClosedEmbedding ?_
    refine closedSetDimLe_inter_of_avoid_genericPoints hB_cl hB_dim fun W hW η hη hrange ↦ ?_
    rw [mem_range_sliceProj_iff i_Y Q hQ η] at hrange
    exact hGB ⟨W, hW⟩ t (ht_B ⟨W, hW⟩) η hη hrange
  have hY'_dim : closedSetDimLe (Set.univ : Set Y') (dimPred m) := by
    have hpre : (Set.univ : Set Y') = j ⁻¹' ((Set.univ : Set Y) ∩ Set.range j) := by
      ext x'; simp
    rw [hpre]
    refine closedSetDimLe_preimage_of_isClosedEmbedding j.isClosedEmbedding ?_
    refine closedSetDimLe_inter_of_avoid_genericPoints isClosed_univ hY_dim
      fun W hW η hη hrange ↦ ?_
    rw [mem_range_sliceProj_iff i_Y Q hQ η] at hrange
    exact hGY ⟨W, hW⟩ t (ht_Y ⟨W, hW⟩) η hη hrange
  have hdim_cl : ∀ x' : Y', j x' ∉ B → IsClosed ({x'} : Set Y') →
      ringKrullDim (Y'.presheaf.stalk x') = ((d - 1 : ℕ) : WithBot ℕ∞) := by
    intro x' hx'B hx'_cl
    have hj_cl : IsClosed ({j x'} : Set Y) := by
      simpa only [Set.image_singleton] using j.isClosedEmbedding.isClosedMap {x'} hx'_cl
    have hdrop := (hreg_and_dim x' hx'B).2
    rw [hstalk_dim (j x') hx'B hj_cl] at hdrop
    cases hst : ringKrullDim (Y'.presheaf.stalk x') with
    | bot =>
      rw [hst] at hdrop
      exact absurd hdrop WithBot.bot_ne_coe
    | coe v =>
      rw [hst] at hdrop
      cases v with
      | top =>
        have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) = ((d : ℕ∞) : WithBot ℕ∞) := by
          simpa using hdrop
        exact absurd (WithBot.coe_injective htop) (ENat.top_ne_natCast d)
      | coe n =>
        have hnat : n + 1 = d := by exact_mod_cast hdrop
        have : n = d - 1 := by omega
        subst this; rfl
  exact ⟨Q, hQ, hQ0, hlift, hsm_sub, hB'_dim, hY'_dim, hdim_cl⟩

end BertiniStep

section BertiniSequence

variable {K : Type u} [Field K] [IsAlgClosed K]

private lemma dimPred_iterate_eq_bot (n : ℕ) :
    dimPred^[n + 1] (n : WithBot ℕ) = ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change dimPred^[n + 1] (n : WithBot ℕ) = ⊥
    exact ih

private lemma dimPred_iterate_sub (g k : ℕ) (hk : k ≤ g) :
    dimPred^[k] (g : WithBot ℕ) = ((g - k : ℕ) : WithBot ℕ) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [Function.iterate_succ_apply]
      change dimPred^[k] (g : WithBot ℕ) = _
      rw [ih g (by omega)]
      simp

/-- Inductive state after `k` Bertini quadric slices of `X ⊆ ℙ^N_K`. -/
private structure BertiniState {N : ℕ} (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [i_X.IsOver (Spec (.of K))] (x₀ : Spec (.of K) ⟶ X)
    (g k : ℕ) where
  Y : Scheme.{u}
  over : Y.Over (Spec (.of K))
  hY_lft : LocallyOfFiniteType (Y ↘ Spec (.of K))
  j : Y ⟶ X
  hj_cl : IsClosedImmersion j
  hj_over : j.IsOver (Spec (.of K))
  x : Spec (.of K) ⟶ Y
  hx_j : x ≫ j = x₀
  Q : Fin k → MvPolynomial (Fin (N + 1)) K
  hQ : ∀ i, Q i ∈ projSpaceGraded K N 2 ∧ MvPolynomial.eval (Pi.single 0 (1 : K)) (Q i) = 0
  hB_sm : (((Y ↘ Spec (.of K)).smoothLocus : Set Y)ᶜ) ⊆
    j ⁻¹' (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ)
  hB_dim : closedSetDimLe (j ⁻¹' (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ))
    (dimPred^[k] ((g - 2 : ℕ) : WithBot ℕ))
  hY_dim : closedSetDimLe (Set.univ : Set Y) (dimPred^[k] (g : WithBot ℕ))
  hstalk_dim : ∀ y : Y, j y ∈ (X ↘ Spec (.of K)).smoothLocus → IsClosed ({y} : Set Y) →
    ringKrullDim (Y.presheaf.stalk y) = ((g - k : ℕ) : WithBot ℕ∞)
  hker : ∀ (l : Fin (N + 1)) (U : X.affineOpens)
    (hUle : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)),
    let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    j.ker.ideal U =
      Ideal.span (Set.range (fun i : Fin k ↦
        chartCoordAlgHom i_X l U.1 hUle (TauCeti.dehomogenize l (Q i))))
  hrange : ∀ z : X, z ∈ Set.range j ↔ ∀ i : Fin k, Q i ∈ (i_X z).asHomogeneousIdeal

private lemma bertiniState_step {N : ℕ} {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [IsClosedImmersion i_X] [i_X.IsOver (Spec (.of K))]
    (x₀ : Spec (.of K) ⟶ X) (hx₀_over : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hx₀_emb : x₀ ≫ i_X = coordPointZero K N)
    (hx₀_sm : x₀ (IsLocalRing.closedPoint K) ∈ (X ↘ Spec (.of K)).smoothLocus)
    {g k : ℕ} (hk : k < g)
    (S : BertiniState X i_X x₀ g k) :
    ∃ (Q_next : MvPolynomial (Fin (N + 1)) K) (S' : BertiniState X i_X x₀ g (k + 1)),
      (∀ i : Fin k, S'.Q i.castSucc = S.Q i) ∧ S'.Q (Fin.last k) = Q_next := by
  let _ := S.over
  have _ := S.hY_lft
  have _ := S.hj_cl
  have _ := S.hj_over
  have _ : IsNoetherian S.Y := isNoetherian_of_finiteType S.j
  let i_Y : S.Y ⟶ projSpace K N := S.j ≫ i_X
  have _ : IsClosedImmersion i_Y := inferInstance
  have _ : i_Y.IsOver (Spec (.of K)) := inferInstance
  have hx_over : S.x ≫ (S.Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    rw [← comp_over S.j (Spec (.of K)), ← Category.assoc, S.hx_j, hx₀_over]
  have hx_emb : S.x ≫ i_Y = coordPointZero K N := by
    rw [← Category.assoc, S.hx_j, hx₀_emb]
  let B : Set S.Y := S.j ⁻¹' (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ)
  have hB_cl : IsClosed B :=
    ((X ↘ Spec (.of K)).smoothLocus.isOpen.isClosed_compl).preimage S.j.continuous
  have hx_notB : S.x (IsLocalRing.closedPoint K) ∉ B := by
    change S.j (S.x (IsLocalRing.closedPoint K : Spec (.of K))) ∉
      ((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ
    rw [Set.notMem_compl_iff]
    change (S.x ≫ S.j) (IsLocalRing.closedPoint K : Spec (.of K)) ∈ _
    rw [S.hx_j]
    exact hx₀_sm
  obtain ⟨Q_next, hQ_next, hQ_next0, ⟨x', hx'⟩, hsm', hB'_dim, hY'_dim, hdim'⟩ :=
    exists_quadric_bertini_slice i_Y S.x hx_over hx_emb B hB_cl S.hB_sm hx_notB
      S.hB_dim S.hY_dim (by omega : 1 ≤ g - k)
      (fun y hyB hcl ↦ S.hstalk_dim y (by simpa [B] using hyB) hcl)
  let Y' := hypersurfaceSlice i_Y Q_next hQ_next
  let j_step : Y' ⟶ S.Y := sliceProj i_Y Q_next hQ_next
  let over' : Y'.Over (Spec (.of K)) := ⟨j_step ≫ (S.Y ↘ Spec (.of K))⟩
  let j' : Y' ⟶ X := j_step ≫ S.j
  let Q' : Fin (k + 1) → MvPolynomial (Fin (N + 1)) K := Fin.snoc S.Q Q_next
  have hpre_B : j_step ⁻¹' B = j' ⁻¹' (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) := rfl
  have hiter_B : dimPred^[k + 1] ((g - 2 : ℕ) : WithBot ℕ) =
      dimPred (dimPred^[k] ((g - 2 : ℕ) : WithBot ℕ)) :=
    Function.iterate_succ_apply' dimPred k _
  have hiter_Y : dimPred^[k + 1] (g : WithBot ℕ) =
      dimPred (dimPred^[k] (g : WithBot ℕ)) :=
    Function.iterate_succ_apply' dimPred k _
  refine ⟨Q_next,
    { Y := Y'
      over := over'
      hY_lft := inferInstanceAs (LocallyOfFiniteType (j_step ≫ (S.Y ↘ Spec (.of K))))
      j := j'
      hj_cl := inferInstance
      hj_over := ⟨by
        change (j_step ≫ S.j) ≫ (X ↘ Spec (.of K)) = j_step ≫ (S.Y ↘ Spec (.of K))
        rw [Category.assoc, comp_over S.j (Spec (.of K))]⟩
      x := x'
      hx_j := by rw [← Category.assoc, hx', S.hx_j]
      Q := Q'
      hQ := Fin.lastCases (by simpa [Q'] using And.intro hQ_next hQ_next0)
        (fun i ↦ by simpa [Q'] using S.hQ i)
      hB_sm := hpre_B ▸ hsm'
      hB_dim := by rw [hiter_B, ← hpre_B]; exact hB'_dim
      hY_dim := by rw [hiter_Y]; exact hY'_dim
      hstalk_dim := fun y hy hcl ↦ by
        have h1 := hdim' y (by simpa [B, j'] using hy) hcl
        have hsub : g - k - 1 = g - (k + 1) := by omega
        rwa [hsub] at h1
      hker := fun l U hUle ↦ by
        dsimp only [j']
        rw [ker_ideal_sliceProj_comp i_X S.j hQ_next l U hUle, S.hker l U hUle]
        let _ : Algebra K Γ(X, U.1) :=
          ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
        rw [← Ideal.span_union]
        congr 1
        ext a
        simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Fin.exists_fin_succ']
        constructor
        · rintro (⟨i, rfl⟩ | rfl)
          · exact Or.inl ⟨i, by simp [Q']⟩
          · exact Or.inr (by simp [Q'])
        · rintro (⟨i, rfl⟩ | rfl)
          · exact Or.inl ⟨i, by simp [Q']⟩
          · exact Or.inr (by simp [Q'])
      hrange := fun z ↦ by
        constructor
        · rintro ⟨w, rfl⟩ i
          refine Fin.lastCases ?_ (fun i0 ↦ ?_) i
          · simp only [Q', Fin.snoc_last]
            have hmem : j_step w ∈ Set.range j_step := Set.mem_range_self w
            rw [mem_range_sliceProj_iff i_Y Q_next hQ_next (j_step w)] at hmem
            exact hmem
          · simp only [Q', Fin.snoc_castSucc]
            exact (S.hrange (S.j (j_step w))).mp (Set.mem_range_self (j_step w)) i0
        · intro hall
          have hz_S : z ∈ Set.range S.j :=
            (S.hrange z).mpr fun i0 ↦ by simpa [Q'] using hall i0.castSucc
          obtain ⟨y, rfl⟩ := hz_S
          have hy_next : y ∈ Set.range j_step := by
            rw [mem_range_sliceProj_iff i_Y Q_next hQ_next y]
            change Q_next ∈ (i_X (S.j y)).asHomogeneousIdeal
            simpa [Q'] using hall (Fin.last k)
          obtain ⟨w, rfl⟩ := hy_next
          exact ⟨w, rfl⟩ },
    fun i ↦ by simp [Q'],
    by simp [Q']⟩

/-- **`g`-step projective quadric Bertini sequence**: given a normal integral closed subscheme
`i_X : X ⟶ ℙ^N_K` of dimension `g ≥ 2` centered at a regular `K`-rational point
`x₀ ↦ [1 : 0 : … : 0]`, there exist `g` quadrics `Q₀, …, Q_{g-1}` vanishing at `[1 : 0 : … : 0]`
such that:
* `Y_curve = X ∩ V₊(Q₀, …, Q_{g-2})` is smooth of relative dimension `1` and contained in
  `(X ↘ Spec K).smoothLocus`;
* `Y_pt = X ∩ V₊(Q₀, …, Q_{g-1})` is finite and smooth of relative dimension `0`;
* `x₀` lifts to both `Y_curve` and `Y_pt`. -/
theorem exists_quadric_bertini_sequence {N g : ℕ} (hg : 2 ≤ g) {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [IsClosedImmersion i_X] [i_X.IsOver (Spec (.of K))]
    (x₀ : Spec (.of K) ⟶ X) (hx₀_over : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hx₀_emb : x₀ ≫ i_X = coordPointZero K N)
    (hx₀_reg : x₀ (IsLocalRing.closedPoint K) ∈ X.regularLocus)
    (hdim : topologicalKrullDim X = (g : WithBot ℕ∞)) :
    ∃ (Q : Fin g → MvPolynomial (Fin (N + 1)) K)
      (Y_curve : Scheme.{u}) (_ : Y_curve.Over (Spec (.of K))) (j_curve : Y_curve ⟶ X)
      (x_curve : Spec (.of K) ⟶ Y_curve)
      (Y_pt : Scheme.{u}) (_ : Y_pt.Over (Spec (.of K))) (j_pt : Y_pt ⟶ X)
      (x_pt : Spec (.of K) ⟶ Y_pt),
      (∀ i, Q i ∈ projSpaceGraded K N 2 ∧ MvPolynomial.eval (Pi.single 0 (1 : K)) (Q i) = 0) ∧
      IsClosedImmersion j_curve ∧ j_curve.IsOver (Spec (.of K)) ∧
      SmoothOfRelativeDimension 1 (Y_curve ↘ Spec (.of K)) ∧
      (∀ y : Y_curve, j_curve y ∈ (X ↘ Spec (.of K)).smoothLocus) ∧
      x_curve ≫ j_curve = x₀ ∧
      IsClosedImmersion j_pt ∧ j_pt.IsOver (Spec (.of K)) ∧
      SmoothOfRelativeDimension 0 (Y_pt ↘ Spec (.of K)) ∧
      Finite Y_pt ∧
      x_pt ≫ j_pt = x₀ ∧
      (∀ (l : Fin (N + 1)) (U : X.affineOpens)
        (hUle : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)),
        let _ : Algebra K Γ(X, U.1) :=
          ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
        j_curve.ker.ideal U =
          Ideal.span (Set.range (fun i : Fin (g - 1) ↦
            chartCoordAlgHom i_X l U.1 hUle
              (TauCeti.dehomogenize l (Q ⟨i.1, by omega⟩))))) ∧
      (∀ (l : Fin (N + 1)) (U : X.affineOpens)
        (hUle : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)),
        let _ : Algebra K Γ(X, U.1) :=
          ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
        j_pt.ker.ideal U =
          Ideal.span (Set.range (fun i : Fin g ↦
            chartCoordAlgHom i_X l U.1 hUle (TauCeti.dehomogenize l (Q i))))) ∧
      (∀ z : X, z ∈ Set.range j_pt ↔ ∀ i : Fin g, Q i ∈ (i_X z).asHomogeneousIdeal) := by
  have hx₀_sm : x₀ (IsLocalRing.closedPoint K) ∈ (X ↘ Spec (.of K)).smoothLocus :=
    (mem_smoothLocus_iff_isRegularLocalRing_stalk _).mpr (Scheme.mem_regularLocus.mp hx₀_reg)
  -- Base state `k = 0`.
  have hS0 : Nonempty (BertiniState X i_X x₀ g 0) := ⟨{
    Y := X
    over := inferInstance
    hY_lft := inferInstance
    j := 𝟙 X
    hj_cl := inferInstance
    hj_over := inferInstance
    x := x₀
    hx_j := Category.comp_id x₀
    Q := Fin.elim0
    hQ := fun i ↦ Fin.elim0 i
    hB_sm := subset_rfl
    hB_dim := closedSetDimLe_singularLocus_of_isNormalScheme hg hdim.le
    hY_dim := closedSetDimLe_univ_of_topologicalKrullDim_le hdim.le
    hstalk_dim := fun y _ hy_cl ↦ by
      rw [Nat.sub_zero, ← hdim]
      exact TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
        (X ↘ Spec (.of K)) hy_cl
    hker := fun l U _ ↦ by
      dsimp only
      rw [Scheme.Hom.ker_apply, Set.range_eq_empty, Ideal.span_empty]
      ext a
      change (Scheme.Hom.app (𝟙 X) U.1).hom a = 0 ↔ a = 0
      simp only [Scheme.Hom.id_app]
      rfl
    hrange := fun z ↦ ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ⟨z, rfl⟩⟩ }⟩
  -- Build state at `k = g - 1` by induction.
  have hSk : ∀ k ≤ g - 1, Nonempty (BertiniState X i_X x₀ g k) := by
    intro k
    induction k with
    | zero => intro _; exact hS0
    | succ k ih =>
      intro hk
      obtain ⟨S⟩ := ih (by omega)
      obtain ⟨_, S', -, -⟩ := bertiniState_step i_X x₀ hx₀_over hx₀_emb hx₀_sm (by omega) S
      exact ⟨S'⟩
  obtain ⟨S_c⟩ := hSk (g - 1) le_rfl
  obtain ⟨Q_last, S_p, hQ_cast, hQ_last⟩ :=
    bertiniState_step i_X x₀ hx₀_over hx₀_emb hx₀_sm (by omega : g - 1 < g) S_c
  have hg_eq : g - 1 + 1 = g := Nat.sub_add_cancel (by omega)
  let e_fin : Fin g ≃ Fin (g - 1 + 1) := finCongr hg_eq.symm
  let Q : Fin g → MvPolynomial (Fin (N + 1)) K := fun i ↦ S_p.Q (e_fin i)
  -- Check `Y_curve = S_c.Y` has empty singular locus `B_{g-1} = ∅`.
  let _ := S_c.over
  have _ := S_c.hj_cl
  have _ := S_c.hj_over
  have _ : LocallyOfFiniteType (S_c.Y ↘ Spec (.of K)) := by
    rw [← comp_over S_c.j (Spec (.of K))]; infer_instance
  have hBc_empty : S_c.j ⁻¹' (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) = ∅ := by
    have hcl : IsClosed (S_c.j ⁻¹' (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ)) :=
      ((X ↘ Spec (.of K)).smoothLocus.isOpen.isClosed_compl).preimage S_c.j.continuous
    rw [← closedSetDimLe_bot_iff hcl]
    have hiter : dimPred^[g - 1] ((g - 2 : ℕ) : WithBot ℕ) = ⊥ := by
      have h1 : g - 1 = (g - 2) + 1 := by omega
      rw [h1]
      exact dimPred_iterate_eq_bot (g - 2)
    have hB := S_c.hB_dim
    rwa [hiter] at hB
  have hjc_sm : ∀ y : S_c.Y, S_c.j y ∈ (X ↘ Spec (.of K)).smoothLocus := fun y ↦ by
    by_contra hnot
    have : y ∈ (∅ : Set S_c.Y) := hBc_empty ▸ hnot
    exact this
  have hYc_sm : Smooth (S_c.Y ↘ Spec (.of K)) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff]
    refine eq_top_iff.mpr fun y _ ↦ ?_
    by_contra hnot
    have : y ∈ (∅ : Set S_c.Y) := hBc_empty ▸ S_c.hB_sm hnot
    exact this
  have hYc_sm1 : SmoothOfRelativeDimension 1 (S_c.Y ↘ Spec (.of K)) :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      (S_c.Y ↘ Spec (.of K)) 1).mpr ⟨hYc_sm, fun y hy_cl ↦ by
        have h1 := S_c.hstalk_dim y (hjc_sm y) hy_cl
        have hsub : g - (g - 1) = 1 := by omega
        rwa [hsub] at h1⟩
  -- Check `Y_pt = S_p.Y` has `B_g = ∅`, `Finite Y_pt`, and `SmoothOfRelativeDimension 0`.
  let _ := S_p.over
  have _ := S_p.hj_cl
  have _ := S_p.hj_over
  have _ : IsNoetherian S_p.Y := isNoetherian_of_finiteType S_p.j
  have _ : LocallyOfFiniteType (S_p.Y ↘ Spec (.of K)) := by
    rw [← comp_over S_p.j (Spec (.of K))]; infer_instance
  have hBp_empty : S_p.j ⁻¹' (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) = ∅ := by
    have hcl : IsClosed (S_p.j ⁻¹' (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ)) :=
      ((X ↘ Spec (.of K)).smoothLocus.isOpen.isClosed_compl).preimage S_p.j.continuous
    rw [← closedSetDimLe_bot_iff hcl]
    have hiter : dimPred^[g - 1 + 1] ((g - 2 : ℕ) : WithBot ℕ) = ⊥ := by
      rw [Function.iterate_succ_apply']
      have h1 : g - 1 = (g - 2) + 1 := by omega
      rw [h1, dimPred_iterate_eq_bot (g - 2)]
      rfl
    have hB := S_p.hB_dim
    rwa [hiter] at hB
  have hjp_sm : ∀ y : S_p.Y, S_p.j y ∈ (X ↘ Spec (.of K)).smoothLocus := fun y ↦ by
    by_contra hnot
    have : y ∈ (∅ : Set S_p.Y) := hBp_empty ▸ hnot
    exact this
  have hYp_sm : Smooth (S_p.Y ↘ Spec (.of K)) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff]
    refine eq_top_iff.mpr fun y _ ↦ ?_
    by_contra hnot
    have : y ∈ (∅ : Set S_p.Y) := hBp_empty ▸ S_p.hB_sm hnot
    exact this
  have hYp_sm0 : SmoothOfRelativeDimension 0 (S_p.Y ↘ Spec (.of K)) :=
    (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      (S_p.Y ↘ Spec (.of K)) 0).mpr ⟨hYp_sm, fun y hy_cl ↦ by
        have h1 := S_p.hstalk_dim y (hjp_sm y) hy_cl
        have hsub : g - (g - 1 + 1) = 0 := by omega
        rwa [hsub] at h1⟩
  have hYp_fin : Finite S_p.Y := by
    have hdim0 : closedSetDimLe (Set.univ : Set S_p.Y) (0 : WithBot ℕ) := by
      have hiter : dimPred^[g - 1 + 1] (g : WithBot ℕ) = (0 : WithBot ℕ) := by
        rw [dimPred_iterate_sub g (g - 1 + 1) (by omega)]
        have hsub : g - (g - 1 + 1) = 0 := by omega
        rw [hsub]
        rfl
      have hY := S_p.hY_dim
      rwa [hiter] at hY
    exact finite_of_closedSetDimLe_zero hdim0
  refine ⟨Q, S_c.Y, S_c.over, S_c.j, S_c.x, S_p.Y, S_p.over, S_p.j, S_p.x,
    fun i ↦ S_p.hQ (e_fin i), S_c.hj_cl, S_c.hj_over, hYc_sm1, hjc_sm, S_c.hx_j,
    S_p.hj_cl, S_p.hj_over, hYp_sm0, hYp_fin, S_p.hx_j, ?_, ?_, ?_⟩
  · intro l U hUle
    rw [S_c.hker l U hUle]
    let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    congr 1
    ext a
    simp only [Set.mem_range]
    refine exists_congr fun i ↦ ?_
    have hQi : Q ⟨i.1, by omega⟩ = S_c.Q i := by
      dsimp only [Q]
      have hidx : e_fin ⟨i.1, by omega⟩ = i.castSucc := by
        apply Fin.ext; simp [e_fin]
      rw [hidx, hQ_cast i]
    rw [hQi]
  · intro l U hUle
    rw [S_p.hker l U hUle]
    let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
    congr 1
    ext a
    simp only [Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e_fin.symm j, by simpa [Q] using hj⟩,
      fun ⟨i, hi⟩ ↦ ⟨e_fin i, hi⟩⟩
  · intro z
    rw [S_p.hrange z]
    exact ⟨fun h i ↦ h (e_fin i), fun h j ↦ by simpa [Q] using h (e_fin.symm j)⟩

end BertiniSequence

end TauCeti.AlgebraicGeometry.AbelianVariety

end
