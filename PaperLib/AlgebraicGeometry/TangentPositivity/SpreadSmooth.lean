/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.RingHom.Locally
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import PaperLib.AlgebraicGeometry.TangentPositivity.ProjBaseChange

/-!
# Spreading smoothness of projective schemes to finitely generated subrings

This module provides `exists_fg_subring_spread_smooth`: given a homogeneous ideal `I` in
`K[X₀, …, X_M]` over a field `K` whose projective scheme `Proj (K[X₀, …, X_M] ⧸ I)` is smooth of
relative dimension `n` over `Spec K`, together with a finite set `F` of homogeneous polynomials in
`I`, there exists a finitely generated subring `R ⊆ K` and a homogeneous ideal `I₀` over `R`
extending to `I`, containing lifts of all elements of `F`, such that `Proj (R[X₀, …, X_M] ⧸ I₀)` is
smooth of relative dimension `n` over `Spec R`.

We also record `isNoetherianRing_fg_subring`, `flat_of_subring_field`,
`exists_ne_zero_smul_eq_zero_of_tmul_eq_zero`, and the standard affine-cover finiteness properties
of `Proj (R[X₀, …, X_M] ⧸ I)`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

noncomputable section

section SubringAlgebra

/-- Every finitely generated subring of a commutative ring is Noetherian. -/
theorem isNoetherianRing_fg_subring {K : Type u} [CommRing K] (R : Subring K)
    (hfg : ∃ s : Finset K, R = Subring.closure (s : Set K)) : IsNoetherianRing R := by
  obtain ⟨s, rfl⟩ := hfg
  let φ : MvPolynomial s ℤ →+* Subring.closure (s : Set K) :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun x ↦ ⟨x.1, Subring.subset_closure x.2⟩
  have hsurj : Function.Surjective φ := by
    intro y
    have hy : y.1 ∈ (φ.range.map (Subring.closure (s : Set K)).subtype) := by
      have hle : Subring.closure (s : Set K) ≤
          φ.range.map (Subring.closure (s : Set K)).subtype := by
        rw [Subring.closure_le]
        intro a ha
        refine ⟨⟨a, Subring.subset_closure ha⟩, ⟨MvPolynomial.X ⟨a, ha⟩, ?_⟩, rfl⟩
        simp [φ]
      exact hle y.2
    obtain ⟨z, ⟨p, hp⟩, hz⟩ := hy
    exact ⟨p, hp.trans (Subtype.ext hz)⟩
  exact isNoetherianRing_of_surjective (MvPolynomial s ℤ) (Subring.closure (s : Set K)) φ hsurj

/-- Every subring of a field `K` makes `K` flat over that subring. -/
theorem flat_of_subring_field {K : Type u} [Field K] (R : Subring K) : Module.Flat R K := by
  let F := FractionRing R
  have hunit : ∀ x : nonZeroDivisors R, IsUnit (algebraMap R K x.1) := fun x ↦
    IsUnit.mk0 (x.1 : K) fun hx ↦ nonZeroDivisors.ne_zero x.2 (Subtype.ext hx)
  let _ : Algebra F K := (IsLocalization.lift hunit).toAlgebra
  have _ : IsScalarTower R F K := IsScalarTower.of_algebraMap_eq fun r ↦
    (IsLocalization.lift_eq hunit r).symm
  have _ : Module.Flat R F := IsLocalization.flat F (nonZeroDivisors R)
  exact Module.Flat.trans R F K

/-- If `1 ⊗ₜ m = 0` in `K ⊗[R] M` for a subring `R` of a field `K`, then some nonzero `r : R`
annihilates `m`. -/
theorem exists_ne_zero_smul_eq_zero_of_tmul_eq_zero {K : Type u} [Field K] (R : Subring K)
    {M : Type u} [AddCommGroup M] [Module R M] {m : M}
    (h : (1 : K) ⊗ₜ[R] m = 0) : ∃ r : R, r ≠ 0 ∧ r • m = 0 := by
  let F := FractionRing R
  have hunit : ∀ x : nonZeroDivisors R, IsUnit (algebraMap R K x.1) := fun x ↦
    IsUnit.mk0 (x.1 : K) fun hx ↦ nonZeroDivisors.ne_zero x.2 (Subtype.ext hx)
  let _ : Algebra F K := (IsLocalization.lift hunit).toAlgebra
  have _ : IsScalarTower R F K := IsScalarTower.of_algebraMap_eq fun r ↦
    (IsLocalization.lift_eq hunit r).symm
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span F ({(1 : K)} : Set K))
  let e1 : F ≃ₗ[F] Submodule.span F ({(1 : K)} : Set K) :=
    LinearEquiv.ofBijective
      ((LinearMap.toSpanSingleton F K (1 : K)).codRestrict _ fun c ↦
        Submodule.smul_mem _ c (Submodule.subset_span rfl))
      ⟨fun a b hab ↦ by
        have h2 : a • (1 : K) = b • (1 : K) := congrArg Subtype.val hab
        simpa [Algebra.smul_def] using h2,
       fun ⟨_, hy⟩ ↦ by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy; exact ⟨c, rfl⟩⟩
  let ρ : K →ₗ[F] F := e1.symm.toLinearMap.comp (Submodule.projectionOnto _ _ hW)
  have hρ1 : ρ 1 = 1 := by
    have hmem : (1 : K) ∈ Submodule.span F ({(1 : K)} : Set K) := Submodule.subset_span rfl
    change e1.symm (Submodule.projectionOnto _ _ hW 1) = 1
    rw [Submodule.projectionOnto_apply_left hW ⟨1, hmem⟩]
    apply e1.injective; rw [LinearEquiv.apply_symm_apply]; ext
    change (1 : K) = (1 : F) • (1 : K); simp
  have hF : (1 : F) ⊗ₜ[R] m = 0 := by
    simpa [hρ1] using congrArg (LinearMap.rTensor M (ρ.restrictScalars R)) h
  obtain ⟨⟨r, hr⟩, hrm⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors R)
    (TensorProduct.mk R F M 1)).mp hF
  exact ⟨r, nonZeroDivisors.ne_zero hr, hrm⟩

end SubringAlgebra

section ProjChartSmooth

/-- The standard coordinate basic opens cover `Proj (R[X₀, …, X_M] ⧸ I)`. -/
theorem proj_iSup_basicOpen {R : Type u} [CommRing R] {M : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    ⨆ k : Fin (M + 1),
      Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)) = ⊤ := by
  have h := congrArg (TopologicalSpace.Opens.map (projClosedImmersion I).base).obj
    (iSup_projectiveSpaceBasicOpen R M)
  rw [TopologicalSpace.Opens.map_iSup, TopologicalSpace.Opens.map_top] at h
  simp_rw [← projClosedImmersion_preimage_basicOpen I]; exact h

/-- Each standard coordinate basic open of `Proj (R[X₀, …, X_M] ⧸ I)` is affine. -/
theorem isAffineOpen_projBasicOpen {R : Type u} [CommRing R] {M : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (k : Fin (M + 1)) :
    IsAffineOpen
      (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))) :=
  IsAffine.of_isIso (projChartIsoSpec I k).hom

/-- `Proj (R[X₀, …, X_M] ⧸ I)` is quasi-compact. -/
theorem proj_compactSpace {R : Type u} [CommRing R] {M : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    CompactSpace (Proj I.quotientGrading) := by
  rw [← isCompact_univ_iff]
  have hcov : (Set.univ : Set (Proj I.quotientGrading)) = ⋃ k : Fin (M + 1),
      (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)) :
        Set (Proj I.quotientGrading)) := by
    simpa using (congrArg SetLike.coe (proj_iSup_basicOpen I)).symm
  rw [hcov]; exact isCompact_iUnion fun k ↦ (isAffineOpen_projBasicOpen I k).isCompact

/-- `Proj (R[X₀, …, X_M] ⧸ I)` is quasi-separated. -/
theorem proj_quasiSeparatedSpace {R : Type u} [CommRing R] {M : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    QuasiSeparatedSpace (Proj I.quotientGrading) := by
  let U : Fin (M + 1) → (Proj I.quotientGrading).Opens := fun k ↦
    Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))
  refine Scheme.quasiSeparatedSpace_of_isOpenCover U (proj_iSup_basicOpen I)
    (fun k ↦ isAffineOpen_projBasicOpen I k) fun i j ↦ ?_
  have hmul : U i ⊓ U j = Proj.basicOpen I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i) *
        Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j)) :=
    (Proj.basicOpen_mul I.quotientGrading _ _).symm
  have hmem : Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i) *
      Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j) ∈ I.quotientGrading 2 :=
    SetLike.GradedMul.mul_mem (I.mk_X_mem_quotientGrading i) (I.mk_X_mem_quotientGrading j)
  have haff : IsAffineOpen (U i ⊓ U j) := by
    rw [hmul]; exact IsAffine.of_isIso
      (Proj.basicOpenIsoSpec I.quotientGrading _ hmem (by omega)).hom
  simpa using haff.isCompact

private lemma proj_over_appLE_eq_projChartRingEquiv {R : Type u} [CommRing R] {M : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (k : Fin (M + 1)) :
    ((Proj I.quotientGrading ↘ Spec (.of R)).appLE ⊤
        (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)))
        le_top).hom =
      (projChartRingEquiv I k).toRingHom.comp
        ((algebraMap R (MvPolynomial (Fin M) R ⧸ I.toIdeal.map (TauCeti.dehomogenize k))).comp
          (Scheme.ΓSpecIso (.of R)).hom.hom) := by
  let x := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)
  have hx := I.mk_X_mem_quotientGrading k
  have h1 : (Proj I.quotientGrading ↘ Spec (.of R)).appLE ⊤
      (Proj.basicOpen I.quotientGrading x) le_top =
      (Proj.toSpecCoeff I.quotientGrading).appLE ⊤ (Proj.basicOpen I.quotientGrading x) le_top := by
    have hEq : ∀ {f g : Proj I.quotientGrading ⟶ Spec (.of R)} (_ : f = g),
        f.appLE ⊤ (Proj.basicOpen I.quotientGrading x) le_top =
          g.appLE ⊤ (Proj.basicOpen I.quotientGrading x) le_top := by rintro f _ rfl; rfl
    exact hEq (HomogeneousIdeal.over_proj_quotientGrading I)
  have h2 : (Proj.toSpecCoeff I.quotientGrading).appLE ⊤ (Proj.basicOpen I.quotientGrading x)
      le_top =
      (Scheme.ΓSpecIso (.of R)).hom ≫
        CommRingCat.ofHom (algebraMap R (HomogeneousLocalization.Away I.quotientGrading x)) ≫
        Proj.awayToSection I.quotientGrading x := by
    rw [Proj.toSpecCoeff_def]
    refine (Scheme.Hom.appLE_comp_appLE (Proj.toSpecZero I.quotientGrading) _ ⊤ ⊤ _ le_top
      le_top).symm.trans ?_
    rw [Proj.toSpecZero_appLE_basicOpen I.quotientGrading hx Nat.one_pos]
    refine Eq.trans (b := Scheme.Hom.appTop _ ≫ _) (Scheme.Hom.appLE_eq_app _ =≫ _) ?_
    rw [Scheme.ΓSpecIso_naturality_assoc, HomogeneousLocalization.algebraMap_eq_comp]
    simp only [CommRingCat.ofHom_comp, Category.assoc]; rfl
  rw [h1, h2]
  ext s
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, projChartRingEquiv_apply]
  exact congrArg (Proj.awayToSection I.quotientGrading x)
    (AlgEquiv.commutes (I.awayEquivDehomogenize k).symm _).symm

private lemma smoothOfRelativeDimension_proj_iff {R : Type u} [CommRing R] {M n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    SmoothOfRelativeDimension n (Proj I.quotientGrading ↘ Spec (.of R)) ↔
      ∀ k : Fin (M + 1),
        RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
          (algebraMap R (MvPolynomial (Fin M) R ⧸ I.toIdeal.map (TauCeti.dehomogenize k))) := by
  let U : Fin (M + 1) → (Proj I.quotientGrading).affineOpens := fun k ↦
    ⟨Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)),
      isAffineOpen_projBasicOpen I k⟩
  have hU : ⨆ k : Fin (M + 1), (U k : (Proj I.quotientGrading).Opens) = ⊤ :=
    proj_iSup_basicOpen I
  rw [HasRingHomProperty.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension n)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)) U hU]
  have hIso := RingHom.locally_respectsIso
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n))
  refine forall_congr' fun k ↦ ?_
  rw [proj_over_appLE_eq_projChartRingEquiv I k]
  let A := MvPolynomial (Fin M) R ⧸ I.toIdeal.map (TauCeti.dehomogenize k)
  let eL : A ≃+* Γ(Proj I.quotientGrading, (U k).1) := projChartRingEquiv I k
  let eR : Γ(Spec (.of R), ⊤) ≃+* R := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  have hR_eq : (Scheme.ΓSpecIso (.of R)).hom.hom = eR.toRingHom := rfl
  rw [hR_eq]
  constructor
  · intro h
    have h1 := hIso.left _ eL.symm h
    have h2 : eL.symm.toRingHom.comp (eL.toRingHom.comp
        ((algebraMap R A).comp eR.toRingHom)) = (algebraMap R A).comp eR.toRingHom := by
      ext x; simp
    rw [h2] at h1
    have h3 := hIso.right _ eR.symm h1
    have h4 : ((algebraMap R A).comp eR.toRingHom).comp eR.symm.toRingHom = algebraMap R A := by
      ext x; simp
    rwa [h4] at h3
  · intro h
    exact hIso.left _ eL (hIso.right _ eR h)

end ProjChartSmooth

section ElementaryPolynomialDescent

/-- The canonical `R`-algebra surjection `R[X₀, …, X_{M-1}, W] →ₐ[R] (R[X] ⧸ J)_{mk g}`
sending `X_j ↦ mk (X_j)` and `W ↦ 1 / mk g`. -/
private def locAwayEval {R : Type u} [CommRing R] {M : ℕ}
    (J : Ideal (MvPolynomial (Fin M) R)) (g : MvPolynomial (Fin M) R) :
    MvPolynomial (Option (Fin M)) R →ₐ[R] Localization.Away (Ideal.Quotient.mk J g) :=
  MvPolynomial.aeval fun o ↦ match o with
    | none => IsLocalization.Away.invSelf (Ideal.Quotient.mk J g)
    | some j => algebraMap (MvPolynomial (Fin M) R ⧸ J) _ (Ideal.Quotient.mk J (MvPolynomial.X j))

private lemma locAwayEval_rename_some {R : Type u} [CommRing R] {M : ℕ}
    (J : Ideal (MvPolynomial (Fin M) R)) (g p : MvPolynomial (Fin M) R) :
    locAwayEval J g (MvPolynomial.rename Option.some p) =
      algebraMap (MvPolynomial (Fin M) R ⧸ J) _ (Ideal.Quotient.mk J p) := by
  rw [locAwayEval, MvPolynomial.aeval_rename]
  have hcomp :
      (IsScalarTower.toAlgHom R (MvPolynomial (Fin M) R ⧸ J)
        (Localization.Away (Ideal.Quotient.mk J g))).comp (Ideal.Quotient.mkₐ R J) =
      MvPolynomial.aeval ((fun o ↦ match o with
        | none => IsLocalization.Away.invSelf (Ideal.Quotient.mk J g)
        | some j => algebraMap (MvPolynomial (Fin M) R ⧸ J) _
            (Ideal.Quotient.mk J (MvPolynomial.X j))) ∘ Option.some) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  exact (AlgHom.congr_fun hcomp p).symm

private lemma locAwayEval_X_none {R : Type u} [CommRing R] {M : ℕ}
    (J : Ideal (MvPolynomial (Fin M) R)) (g : MvPolynomial (Fin M) R) :
    locAwayEval J g (MvPolynomial.X none) =
      IsLocalization.Away.invSelf (Ideal.Quotient.mk J g) := by
  simp [locAwayEval]

private lemma locAwayEval_surjective {R : Type u} [CommRing R] {M : ℕ}
    (J : Ideal (MvPolynomial (Fin M) R)) (g : MvPolynomial (Fin M) R) :
    Function.Surjective (locAwayEval J g) := by
  intro x
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk J g)) x
  obtain ⟨m, hm⟩ := s.2
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨MvPolynomial.rename Option.some p * MvPolynomial.X none ^ m, ?_⟩
  rw [map_mul, map_pow, locAwayEval_rename_some, locAwayEval_X_none]
  dsimp only
  symm
  apply (IsLocalization.mk'_eq_iff_eq_mul).mpr
  rw [mul_assoc, ← hm, map_pow, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _),
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

private lemma ker_locAwayEval {R : Type u} [CommRing R] {M : ℕ}
    (J : Ideal (MvPolynomial (Fin M) R)) (g : MvPolynomial (Fin M) R) :
    RingHom.ker (locAwayEval J g).toRingHom =
      J.map (MvPolynomial.rename Option.some) ⊔
        Ideal.span {MvPolynomial.rename Option.some g * MvPolynomial.X none - 1} := by
  let Iloc : Ideal (MvPolynomial (Option (Fin M)) R) :=
    Ideal.span {MvPolynomial.rename Option.some g * MvPolynomial.X none - 1}
  let gW : MvPolynomial (Option (Fin M)) R := MvPolynomial.rename Option.some g
  let W : MvPolynomial (Option (Fin M)) R := MvPolynomial.X none
  have hgW_mem : gW * W - 1 ∈ Iloc := Ideal.subset_span rfl
  have hpow_sub : ∀ d : ℕ, (gW * W) ^ d - 1 ∈ Iloc := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have h : (gW * W) ^ (d + 1) - 1 = (gW * W) ^ d * (gW * W - 1) + ((gW * W) ^ d - 1) := by ring
      rw [h]; exact Iloc.add_mem (Iloc.mul_mem_left _ hgW_mem) ih
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp
    have hclear : ∀ q : MvPolynomial (Option (Fin M)) R,
        ∃ (D : ℕ) (r : MvPolynomial (Fin M) R),
          gW ^ D * q - MvPolynomial.rename Option.some r ∈ Iloc := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C a => exact ⟨0, MvPolynomial.C a, by simp⟩
      | add q₁ q₂ ih₁ ih₂ =>
        obtain ⟨D₁, r₁, h₁⟩ := ih₁; obtain ⟨D₂, r₂, h₂⟩ := ih₂
        refine ⟨D₁ + D₂, g ^ D₂ * r₁ + g ^ D₁ * r₂, ?_⟩
        have heq : gW ^ (D₁ + D₂) * (q₁ + q₂) -
            MvPolynomial.rename Option.some (g ^ D₂ * r₁ + g ^ D₁ * r₂) =
            gW ^ D₂ * (gW ^ D₁ * q₁ - MvPolynomial.rename Option.some r₁) +
              gW ^ D₁ * (gW ^ D₂ * q₂ - MvPolynomial.rename Option.some r₂) := by
          simp only [map_add, map_mul, map_pow, gW]; ring
        rw [heq]; exact Iloc.add_mem (Iloc.mul_mem_left _ h₁) (Iloc.mul_mem_left _ h₂)
      | mul_X q v ih =>
        obtain ⟨D, r, h⟩ := ih
        cases v with
        | none =>
          refine ⟨D + 1, r, ?_⟩
          have heq : gW ^ (D + 1) * (q * W) - MvPolynomial.rename Option.some r =
              (gW * W) * (gW ^ D * q - MvPolynomial.rename Option.some r) +
                MvPolynomial.rename Option.some r * (gW * W - 1) := by ring
          rw [heq]; exact Iloc.add_mem (Iloc.mul_mem_left _ h) (Iloc.mul_mem_left _ hgW_mem)
        | some j =>
          refine ⟨D, r * MvPolynomial.X j, ?_⟩
          have heq : gW ^ D * (q * MvPolynomial.X (some j)) -
              MvPolynomial.rename Option.some (r * MvPolynomial.X j) =
              MvPolynomial.X (some j) * (gW ^ D * q - MvPolynomial.rename Option.some r) := by
            simp only [map_mul, MvPolynomial.rename_X]; ring
          rw [heq]; exact Iloc.mul_mem_left _ h
    obtain ⟨D, r, hr⟩ := hclear p
    have hIloc_ker : Iloc ≤ RingHom.ker (locAwayEval J g).toRingHom := by
      rw [Ideal.span_le]; rintro _ rfl
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_mul, map_one, locAwayEval_rename_some, locAwayEval_X_none,
        IsLocalization.Away.mul_invSelf, sub_self]
    have hzero : algebraMap (MvPolynomial (Fin M) R ⧸ J)
        (Localization.Away (Ideal.Quotient.mk J g)) (Ideal.Quotient.mk J r) = 0 := by
      have h1 : locAwayEval J g (gW ^ D * p - MvPolynomial.rename Option.some r) = 0 := hIloc_ker hr
      rwa [map_sub, map_mul, hp, mul_zero, zero_sub, neg_eq_zero, locAwayEval_rename_some] at h1
    obtain ⟨⟨_, ⟨m, rfl⟩⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk J g)) _ _).mp hzero
    have hmemJ : g ^ m * r ∈ J := by
      rwa [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    have hpow_mem : gW ^ (m + D) * p ∈ J.map (MvPolynomial.rename Option.some) ⊔ Iloc := by
      have heq : gW ^ (m + D) * p = MvPolynomial.rename Option.some (g ^ m * r) +
            gW ^ m * (gW ^ D * p - MvPolynomial.rename Option.some r) := by
        simp only [map_mul, map_pow, gW]; ring
      rw [heq]
      exact Submodule.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hmemJ))
        (Ideal.mem_sup_right (Iloc.mul_mem_left _ hr))
    have hdecomp : p = W ^ (m + D) * (gW ^ (m + D) * p) - ((gW * W) ^ (m + D) - 1) * p := by ring
    rw [hdecomp]
    exact Submodule.sub_mem _ (Ideal.mul_mem_left _ _ hpow_mem)
      (Ideal.mem_sup_right (Iloc.mul_mem_right _ (hpow_sub (m + D))))
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]; intro q hq
      rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        locAwayEval_rename_some, Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
    · rw [Ideal.span_le]; rintro _ rfl
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_mul, map_one, locAwayEval_rename_some, locAwayEval_X_none,
        IsLocalization.Away.mul_invSelf, sub_self]

private def liftMvPoly {α : Type*} {K : Type u} [CommRing K] {R : Subring K}
    (p : MvPolynomial α K) (hp : ∀ m, p.coeff m ∈ R) : MvPolynomial α R :=
  ∑ m ∈ p.support, MvPolynomial.monomial m ⟨p.coeff m, hp m⟩

private lemma map_liftMvPoly {α : Type*} {K : Type u} [CommRing K] {R : Subring K}
    (p : MvPolynomial α K) (hp : ∀ m, p.coeff m ∈ R) :
    MvPolynomial.map (algebraMap R K) (liftMvPoly p hp) = p := by
  rw [liftMvPoly, map_sum]; simp only [MvPolynomial.map_monomial]; exact p.as_sum.symm

private lemma coeff_mem_closure_coeffs {α : Type*} {K : Type u} [CommRing K]
    (p : MvPolynomial α K) (S : Finset K)
    (hS : ∀ m ∈ p.support, p.coeff m ∈ S) (m : α →₀ ℕ) :
    p.coeff m ∈ Subring.closure (S : Set K) := by
  by_cases hm : m ∈ p.support
  · exact Subring.subset_closure (hS m hm)
  · rw [MvPolynomial.notMem_support_iff.mp hm]; exact zero_mem _

private lemma poly_coeffs_finset {α : Type*} {K : Type u} [CommRing K]
    (p : MvPolynomial α K) :
    ∃ S : Finset K, ∀ m, p.coeff m ∈ Subring.closure (S : Set K) := by
  classical
  exact ⟨p.support.image (fun m ↦ p.coeff m), fun m ↦
    coeff_mem_closure_coeffs p _ (fun _ hm' ↦ Finset.mem_image_of_mem _ hm') m⟩

private lemma exists_finset_coeffs_family {α ι : Type*} [Finite ι] {K : Type u} [CommRing K]
    (f : ι → MvPolynomial α K) :
    ∃ S : Finset K, ∀ i m, (f i).coeff m ∈ Subring.closure (S : Set K) := by
  classical
  cases nonempty_fintype ι
  refine ⟨Finset.univ.biUnion fun i ↦ (f i).support.image fun m ↦ (f i).coeff m, fun i m ↦ ?_⟩
  exact coeff_mem_closure_coeffs (f i) _
    (fun _ hm' ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hm'⟩) m

private lemma exists_fin_linear_comb_of_mem_span {A : Type*} [CommRing A] {κ : Type*} [Fintype κ]
    (u : κ → A) {x : A} (hx : x ∈ Ideal.span (Set.range u)) :
    ∃ c : κ → A, ∑ i, c i * u i = x :=
  Ideal.mem_span_range_iff_exists_fun.mp hx

private lemma map_dehomogenize {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {M : ℕ} (k : Fin (M + 1)) (p : MvPolynomial (Fin (M + 1)) R) :
    MvPolynomial.map f (TauCeti.dehomogenize k p) =
      TauCeti.dehomogenize k (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p v ih =>
    simp only [map_mul, MvPolynomial.map_X, ih]; congr 1
    by_cases hvk : v = k
    · subst hvk; simp [TauCeti.dehomogenize_X]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hvk
      simp [TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]

/-- Pure `R`-algebra step: given lifted polynomial presentation data over `R` satisfying all
kernel, section-retraction, and Jacobian unit identities, `Localization.Away (mk J₀ g₀)` is
standard smooth of relative dimension `n` over `R`. -/
private lemma isStandardSmooth_locAway_of_lift {R : Type u} [CommRing R] {M n : ℕ}
    {ι σ : Type} {G : Type u} [Finite ι] [Fintype σ] [DecidableEq σ] [Fintype G]
    (J₀ : Ideal (MvPolynomial (Fin M) R)) (g₀ : MvPolynomial (Fin M) R)
    (kerGen₀ : Option G → MvPolynomial (Option (Fin M)) R)
    (hker₀_eq : RingHom.ker (locAwayEval J₀ g₀).toRingHom = Ideal.span (Set.range kerGen₀))
    (u₀ : ι → MvPolynomial (Fin M) R) (uDeg : ι → ℕ)
    (rel₀ : σ → MvPolynomial ι R)
    (q₀ : Fin M → MvPolynomial ι R) (qInv₀ rInv₀ : MvPolynomial ι R)
    (cRel₀ : σ → Option G → MvPolynomial (Option (Fin M)) R)
    (cQ₀ : Fin M → Option G → MvPolynomial (Option (Fin M)) R)
    (cQInv₀ : Option G → MvPolynomial (Option (Fin M)) R)
    (dA₀ : ι → σ → MvPolynomial ι R) (dB₀ : Option G → σ → MvPolynomial ι R)
    (dJac₀ : σ → MvPolynomial ι R)
    (map : σ → ι) (map_inj : Function.Injective map) (hdim : Nat.card ι - Nat.card σ = n)
    (hrel₀_id : ∀ r : σ, ∑ z : Option G, cRel₀ r z * kerGen₀ z =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.rename Option.some (u₀ i) *
        MvPolynomial.X none ^ uDeg i) (rel₀ r))
    (hq₀_id : ∀ j : Fin M, ∑ z : Option G, cQ₀ j z * kerGen₀ z =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.rename Option.some (u₀ i) *
        MvPolynomial.X none ^ uDeg i) (q₀ j) - MvPolynomial.X (some j))
    (hqInv₀_id : ∑ z : Option G, cQInv₀ z * kerGen₀ z =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.rename Option.some (u₀ i) *
        MvPolynomial.X none ^ uDeg i) qInv₀ - MvPolynomial.X none)
    (hdA₀_id : ∀ i : ι, ∑ r : σ, dA₀ i r * rel₀ r = MvPolynomial.X i -
      MvPolynomial.aeval (Option.elim' qInv₀ q₀)
        (MvPolynomial.aeval (R := R) (fun i ↦ MvPolynomial.rename Option.some (u₀ i) *
          MvPolynomial.X none ^ uDeg i) (MvPolynomial.X i : MvPolynomial ι R)))
    (hdB₀_id : ∀ z : Option G, ∑ r : σ, dB₀ z r * rel₀ r =
      MvPolynomial.aeval (Option.elim' qInv₀ q₀) (kerGen₀ z))
    (hdJac₀_id : ∑ r : σ, dJac₀ r * rel₀ r =
      (Matrix.of fun (r : σ) (s : σ) ↦ MvPolynomial.pderiv (map r) (rel₀ s)).det * rInv₀ - 1) :
    RingHom.IsStandardSmoothOfRelativeDimension n
      ((algebraMap (MvPolynomial (Fin M) R ⧸ J₀)
        (Localization.Away (Ideal.Quotient.mk J₀ g₀))).comp
        (algebraMap R (MvPolynomial (Fin M) R ⧸ J₀))) := by
  let φ₀ : MvPolynomial (Option (Fin M)) R →ₐ[R] MvPolynomial ι R :=
    MvPolynomial.aeval (Option.elim' qInv₀ q₀)
  let ψ₀ : MvPolynomial ι R →ₐ[R] MvPolynomial (Option (Fin M)) R :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.rename Option.some (u₀ i) *
      MvPolynomial.X none ^ uDeg i
  let val₀ : ι → Localization.Away (Ideal.Quotient.mk J₀ g₀) := fun i ↦
    locAwayEval J₀ g₀ (MvPolynomial.rename Option.some (u₀ i) * MvPolynomial.X none ^ uDeg i)
  have hkerGen₀_zero : ∀ z : Option G, locAwayEval J₀ g₀ (kerGen₀ z) = 0 := fun z ↦ by
    have hz : kerGen₀ z ∈ RingHom.ker (locAwayEval J₀ g₀).toRingHom := by
      rw [hker₀_eq]; exact Ideal.subset_span ⟨z, rfl⟩
    exact hz
  have hcomp_ψ₀ : (locAwayEval J₀ g₀).comp ψ₀ = MvPolynomial.aeval val₀ := by
    apply MvPolynomial.algHom_ext; intro i; simp [ψ₀, val₀]
  have hcomp_φ₀ : (MvPolynomial.aeval val₀).comp φ₀ = locAwayEval J₀ g₀ := by
    apply MvPolynomial.algHom_ext
    intro v; cases v with
    | none =>
      rw [AlgHom.comp_apply, show φ₀ (MvPolynomial.X none) = qInv₀ by simp [φ₀],
        ← hcomp_ψ₀, AlgHom.comp_apply, ← sub_eq_zero, ← map_sub, ← hqInv₀_id, map_sum]
      exact Finset.sum_eq_zero fun z _ ↦ by rw [map_mul, hkerGen₀_zero, mul_zero]
    | some j =>
      rw [AlgHom.comp_apply, show φ₀ (MvPolynomial.X (some j)) = q₀ j by simp [φ₀],
        ← hcomp_ψ₀, AlgHom.comp_apply, ← sub_eq_zero, ← map_sub, ← hq₀_id j, map_sum]
      exact Finset.sum_eq_zero fun z _ ↦ by rw [map_mul, hkerGen₀_zero, mul_zero]
  have hsurj₀ : Function.Surjective (MvPolynomial.aeval (R := R) val₀) := fun x ↦ by
    obtain ⟨p, rfl⟩ := locAwayEval_surjective J₀ g₀ x
    exact ⟨φ₀ p, by rw [← AlgHom.comp_apply, hcomp_φ₀]⟩
  have hp_sub_all : ∀ p : MvPolynomial ι R, p - φ₀ (ψ₀ p) ∈ Ideal.span (Set.range rel₀) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hC : φ₀ (ψ₀ (MvPolynomial.C a)) = MvPolynomial.C a := by
        simp only [φ₀, ψ₀, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [hC, sub_self]; exact Ideal.zero_mem _
    | add p₁ p₂ ih₁ ih₂ =>
      have h : (p₁ + p₂) - φ₀ (ψ₀ (p₁ + p₂)) =
          (p₁ - φ₀ (ψ₀ p₁)) + (p₂ - φ₀ (ψ₀ p₂)) := by simp only [map_add]; ring
      rw [h]; exact Ideal.add_mem _ ih₁ ih₂
    | mul_X p i ih =>
      have hXi : MvPolynomial.X i - φ₀ (ψ₀ (MvPolynomial.X i)) ∈
          Ideal.span (Set.range rel₀) := by
        dsimp only [φ₀, ψ₀]; rw [← hdA₀_id i]
        exact Ideal.sum_mem _ fun r _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩)
      have h : p * MvPolynomial.X i - φ₀ (ψ₀ (p * MvPolynomial.X i)) =
          (p - φ₀ (ψ₀ p)) * MvPolynomial.X i +
            φ₀ (ψ₀ p) * (MvPolynomial.X i - φ₀ (ψ₀ (MvPolynomial.X i))) := by
        simp only [map_mul]; ring
      rw [h]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ hXi)
  have hspan_rel₀ : Ideal.span (Set.range rel₀) =
      RingHom.ker (MvPolynomial.aeval (R := R) val₀).toRingHom := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← hcomp_ψ₀, AlgHom.comp_apply, ← hrel₀_id r, map_sum]
      exact Finset.sum_eq_zero fun z _ ↦ by rw [map_mul, hkerGen₀_zero, mul_zero]
    · intro p hp
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp
      have hψp_mem : ψ₀ p ∈ Ideal.span (Set.range kerGen₀) := by
        rw [← hker₀_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        change ((locAwayEval J₀ g₀).comp ψ₀) p = 0
        rw [hcomp_ψ₀]; exact hp
      have hφψ_mem : φ₀ (ψ₀ p) ∈ Ideal.span (Set.range rel₀) := by
        have hle : Ideal.span (Set.range kerGen₀) ≤
            (Ideal.span (Set.range rel₀)).comap φ₀.toRingHom := by
          rw [Ideal.span_le]
          rintro _ ⟨z, rfl⟩
          rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          dsimp only [φ₀]; rw [← hdB₀_id z]
          exact Ideal.sum_mem _ fun r _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩)
        exact hle hψp_mem
      have hsum : p = (p - φ₀ (ψ₀ p)) + φ₀ (ψ₀ p) := by ring
      rw [hsum]; exact Ideal.add_mem _ (hp_sub_all p) hφψ_mem
  let P₀_pre : Algebra.PreSubmersivePresentation R (Localization.Away (Ideal.Quotient.mk J₀ g₀))
      ι σ :=
    { toGenerators := Algebra.Generators.ofSurjective val₀ hsurj₀
      relation := rel₀
      span_range_relation_eq_ker := by
        rw [hspan_rel₀]; ext p
        simp only [Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rfl
      map := map
      map_inj := map_inj }
  have hjac_eq : P₀_pre.jacobiMatrix =
      Matrix.of fun (r : σ) (s : σ) ↦ MvPolynomial.pderiv (map r) (rel₀ s) :=
    Matrix.ext fun r s ↦ P₀_pre.jacobiMatrix_apply r s
  have hjac₀_unit : IsUnit P₀_pre.jacobian := by
    refine IsUnit.of_mul_eq_one (MvPolynomial.aeval val₀ rInv₀) ?_
    rw [P₀_pre.jacobian_eq_jacobiMatrix_det, P₀_pre.algebraMap_apply, hjac_eq]
    have h0 : MvPolynomial.aeval (R := R) val₀
        ((Matrix.of fun (r : σ) (s : σ) ↦ MvPolynomial.pderiv (map r) (rel₀ s)).det * rInv₀ - 1) =
        0 := by
      rw [← hdJac₀_id, map_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [map_mul]
      have hrel_zero : MvPolynomial.aeval (R := R) val₀ (rel₀ r) = 0 := by
        have hr : rel₀ r ∈ RingHom.ker (MvPolynomial.aeval (R := R) val₀).toRingHom := by
          rw [← hspan_rel₀]; exact Ideal.subset_span ⟨r, rfl⟩
        exact hr
      rw [hrel_zero, mul_zero]
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h0; exact h0
  let P₀ : Algebra.SubmersivePresentation R (Localization.Away (Ideal.Quotient.mk J₀ g₀)) ι σ :=
    { toPreSubmersivePresentation := P₀_pre, jacobian_isUnit := hjac₀_unit }
  have hss : Algebra.IsStandardSmoothOfRelativeDimension n R
      (Localization.Away (Ideal.Quotient.mk J₀ g₀)) :=
    P₀.isStandardSmoothOfRelativeDimension hdim
  rw [RingHom.IsStandardSmoothOfRelativeDimension]
  convert hss using 1; apply Algebra.algebra_ext; intro r; rfl

private noncomputable def locAwayKerGen {R : Type u} [CommRing R] {M : ℕ} {G : Type u}
    (k : Fin (M + 1)) (gPoly : MvPolynomial (Fin M) R)
    (gLift : G → MvPolynomial (Fin (M + 1)) R) :
    Option G → MvPolynomial (Option (Fin M)) R :=
  Option.elim' (MvPolynomial.rename Option.some gPoly * MvPolynomial.X none - 1)
    (fun g ↦ MvPolynomial.rename Option.some (TauCeti.dehomogenize k (gLift g)))

private lemma ker_locAwayEval_eq_span_locAwayKerGen {R : Type u} [CommRing R] {M : ℕ} {G : Type u}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (k : Fin (M + 1)) (gPoly : MvPolynomial (Fin M) R)
    (gLift : G → MvPolynomial (Fin (M + 1)) R)
    (hI : I.toIdeal = Ideal.span (Set.range gLift)) :
    RingHom.ker (locAwayEval (I.toIdeal.map (TauCeti.dehomogenize k)) gPoly).toRingHom =
      Ideal.span (Set.range (locAwayKerGen k gPoly gLift)) := by
  have hJ : I.toIdeal.map (TauCeti.dehomogenize k) =
      Ideal.span (Set.range fun g : G ↦ TauCeti.dehomogenize k (gLift g)) := by
    rw [hI, Ideal.map_span]; congr 1; ext x; simp
  rw [ker_locAwayEval, hJ, Ideal.map_span, ← Ideal.span_union]
  congr 1; ext p
  simp only [Set.mem_union, Set.mem_image, Set.mem_range, Set.mem_singleton_iff,
    Option.exists, locAwayKerGen, Option.elim'_none, Option.elim'_some]
  constructor
  · exact fun h ↦ h.elim (fun ⟨_, ⟨g, hg⟩, hp⟩ ↦ Or.inr ⟨g, hg ▸ hp⟩) (fun hp ↦ Or.inl hp.symm)
  · exact fun h ↦ h.elim (fun hp ↦ Or.inr hp.symm) (fun ⟨g, hg⟩ ↦ Or.inl ⟨_, ⟨g, rfl⟩, hg⟩)

/-- Collect coefficients of a `K`-level polynomial presentation witnessing smoothness of a single
localization and spread it to any subring `R ≤ K` containing those coefficients. -/
private lemma exists_finset_spread_of_K_identities {K : Type u} [Field K] {M n : ℕ}
    {ι σ : Type} [Finite ι] [Fintype σ] [DecidableEq σ]
    (G : Finset (MvPolynomial (Fin (M + 1)) K)) (k : Fin (M + 1)) (gPoly : MvPolynomial (Fin M) K)
    (uPoly : ι → MvPolynomial (Fin M) K) (uDeg : ι → ℕ) (relK : σ → MvPolynomial ι K)
    (qPoly : Fin M → MvPolynomial ι K) (qInv rInv : MvPolynomial ι K)
    (cRel : σ → Option G → MvPolynomial (Option (Fin M)) K)
    (cQ : Fin M → Option G → MvPolynomial (Option (Fin M)) K)
    (cQInv : Option G → MvPolynomial (Option (Fin M)) K)
    (dA : ι → σ → MvPolynomial ι K) (dB : Option G → σ → MvPolynomial ι K)
    (dJac : σ → MvPolynomial ι K)
    (map : σ → ι) (map_inj : Function.Injective map) (hdim : Nat.card ι - Nat.card σ = n)
    (hcRel : ∀ r, ∑ z : Option G, cRel r z * locAwayKerGen k gPoly (fun g : G ↦ g.1) z =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.rename Option.some (uPoly i) *
        MvPolynomial.X none ^ uDeg i) (relK r))
    (hcQ : ∀ j, ∑ z : Option G, cQ j z * locAwayKerGen k gPoly (fun g : G ↦ g.1) z =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.rename Option.some (uPoly i) *
        MvPolynomial.X none ^ uDeg i) (qPoly j) - MvPolynomial.X (some j))
    (hcQInv : ∑ z : Option G, cQInv z * locAwayKerGen k gPoly (fun g : G ↦ g.1) z =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.rename Option.some (uPoly i) *
        MvPolynomial.X none ^ uDeg i) qInv - MvPolynomial.X none)
    (hdA : ∀ i, ∑ r : σ, dA i r * relK r = MvPolynomial.X i -
      MvPolynomial.aeval (Option.elim' qInv qPoly)
        (MvPolynomial.aeval (fun i ↦ MvPolynomial.rename Option.some (uPoly i) *
          MvPolynomial.X none ^ uDeg i) (MvPolynomial.X i : MvPolynomial ι K)))
    (hdB : ∀ z : Option G, ∑ r : σ, dB z r * relK r =
      MvPolynomial.aeval (Option.elim' qInv qPoly) (locAwayKerGen k gPoly (fun g : G ↦ g.1) z))
    (hdJac : ∑ r : σ, dJac r * relK r =
      (Matrix.of fun (r : σ) (s : σ) ↦ MvPolynomial.pderiv (map r) (relK s)).det * rInv - 1) :
    ∃ St : Finset K, ∀ (R : Subring K) (_ : (St : Set K) ⊆ R)
      (I₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
      (gLift : G → MvPolynomial (Fin (M + 1)) R)
      (_ : I₀.toIdeal = Ideal.span (Set.range gLift))
      (_ : ∀ g : G, MvPolynomial.map (algebraMap R K) (gLift g) = g.1)
      (g₀ : MvPolynomial (Fin M) R)
      (_ : MvPolynomial.map (algebraMap R K) g₀ = gPoly),
      RingHom.IsStandardSmoothOfRelativeDimension n
        ((algebraMap (MvPolynomial (Fin M) R ⧸ I₀.toIdeal.map (TauCeti.dehomogenize k))
          (Localization.Away
            (Ideal.Quotient.mk (I₀.toIdeal.map (TauCeti.dehomogenize k)) g₀))).comp
          (algebraMap R (MvPolynomial (Fin M) R ⧸ I₀.toIdeal.map (TauCeti.dehomogenize k)))) := by
  classical
  obtain ⟨S1, hS1⟩ := exists_finset_coeffs_family uPoly
  obtain ⟨S2, hS2⟩ := exists_finset_coeffs_family relK
  obtain ⟨S3, hS3⟩ := exists_finset_coeffs_family qPoly
  obtain ⟨S4, hS4⟩ := poly_coeffs_finset qInv
  obtain ⟨S5, hS5⟩ := poly_coeffs_finset rInv
  obtain ⟨S6, hS6⟩ := exists_finset_coeffs_family (fun p : σ × Option G ↦ cRel p.1 p.2)
  obtain ⟨S7, hS7⟩ := exists_finset_coeffs_family (fun p : Fin M × Option G ↦ cQ p.1 p.2)
  obtain ⟨S8, hS8⟩ := exists_finset_coeffs_family cQInv
  obtain ⟨S9, hS9⟩ := exists_finset_coeffs_family (fun p : ι × σ ↦ dA p.1 p.2)
  obtain ⟨S10, hS10⟩ := exists_finset_coeffs_family (fun p : Option G × σ ↦ dB p.1 p.2)
  obtain ⟨S11, hS11⟩ := exists_finset_coeffs_family dJac
  let Slist : Finset (Finset K) := {S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11}
  let St : Finset K := Slist.biUnion id
  refine ⟨St, fun R hSt I₀ gLift hI₀_span hgLift_map g₀ hg₀ ↦ ?_⟩
  have hmem : ∀ S' ∈ Slist, Subring.closure (S' : Set K) ≤ R := fun S' hS' ↦ by
    rw [Subring.closure_le]
    exact (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem id hS')).trans hSt
  have hm1 : ∀ i m, (uPoly i).coeff m ∈ R := fun i m ↦ hmem S1 (by simp [Slist]) (hS1 i m)
  have hm2 : ∀ r m, (relK r).coeff m ∈ R := fun r m ↦ hmem S2 (by simp [Slist]) (hS2 r m)
  have hm3 : ∀ j m, (qPoly j).coeff m ∈ R := fun j m ↦ hmem S3 (by simp [Slist]) (hS3 j m)
  have hm4 : ∀ m, qInv.coeff m ∈ R := fun m ↦ hmem S4 (by simp [Slist]) (hS4 m)
  have hm5 : ∀ m, rInv.coeff m ∈ R := fun m ↦ hmem S5 (by simp [Slist]) (hS5 m)
  have hm6 : ∀ r z m, (cRel r z).coeff m ∈ R :=
    fun r z m ↦ hmem S6 (by simp [Slist]) (hS6 (r, z) m)
  have hm7 : ∀ j z m, (cQ j z).coeff m ∈ R :=
    fun j z m ↦ hmem S7 (by simp [Slist]) (hS7 (j, z) m)
  have hm8 : ∀ z m, (cQInv z).coeff m ∈ R := fun z m ↦ hmem S8 (by simp [Slist]) (hS8 z m)
  have hm9 : ∀ i r m, (dA i r).coeff m ∈ R := fun i r m ↦ hmem S9 (by simp [Slist]) (hS9 (i, r) m)
  have hm10 : ∀ z r m, (dB z r).coeff m ∈ R :=
    fun z r m ↦ hmem S10 (by simp [Slist]) (hS10 (z, r) m)
  have hm11 : ∀ r m, (dJac r).coeff m ∈ R := fun r m ↦ hmem S11 (by simp [Slist]) (hS11 r m)
  let u₀ : ι → MvPolynomial (Fin M) R := fun i ↦ liftMvPoly (uPoly i) (hm1 i)
  let rel₀ : σ → MvPolynomial ι R := fun r ↦ liftMvPoly (relK r) (hm2 r)
  let q₀ : Fin M → MvPolynomial ι R := fun j ↦ liftMvPoly (qPoly j) (hm3 j)
  let qInv₀ : MvPolynomial ι R := liftMvPoly qInv hm4
  let rInv₀ : MvPolynomial ι R := liftMvPoly rInv hm5
  let cRel₀ : σ → Option G → MvPolynomial (Option (Fin M)) R :=
    fun r z ↦ liftMvPoly (cRel r z) (hm6 r z)
  let cQ₀ : Fin M → Option G → MvPolynomial (Option (Fin M)) R :=
    fun j z ↦ liftMvPoly (cQ j z) (hm7 j z)
  let cQInv₀ : Option G → MvPolynomial (Option (Fin M)) R := fun z ↦ liftMvPoly (cQInv z) (hm8 z)
  let dA₀ : ι → σ → MvPolynomial ι R := fun i r ↦ liftMvPoly (dA i r) (hm9 i r)
  let dB₀ : Option G → σ → MvPolynomial ι R := fun z r ↦ liftMvPoly (dB z r) (hm10 z r)
  let dJac₀ : σ → MvPolynomial ι R := fun r ↦ liftMvPoly (dJac r) (hm11 r)
  have hker₀_eq := ker_locAwayEval_eq_span_locAwayKerGen I₀ k g₀ gLift hI₀_span
  have hmap_kerGen₀ : ∀ z : Option G,
      MvPolynomial.map (algebraMap R K) (locAwayKerGen k g₀ gLift z) =
        locAwayKerGen k gPoly (fun g : G ↦ g.1) z := fun z ↦ by
    cases z with
    | none => simp [locAwayKerGen, MvPolynomial.map_rename, hg₀]
    | some g => simp [locAwayKerGen, MvPolynomial.map_rename, hgLift_map]
  have hmap_φ₀ : ∀ p : MvPolynomial (Option (Fin M)) R,
      MvPolynomial.map (algebraMap R K) (MvPolynomial.aeval (Option.elim' qInv₀ q₀) p) =
        MvPolynomial.aeval (Option.elim' qInv qPoly) (MvPolynomial.map (algebraMap R K) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    | mul_X p v ih =>
      rw [map_mul, map_mul, map_mul, map_mul, ih, MvPolynomial.map_X,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      cases v with
      | none => simp [qInv₀, map_liftMvPoly]
      | some j => simp [q₀, map_liftMvPoly]
  have hmap_ψ₀ : ∀ p : MvPolynomial ι R,
      MvPolynomial.map (algebraMap R K)
        (MvPolynomial.aeval (fun i ↦ MvPolynomial.rename Option.some (u₀ i) *
          MvPolynomial.X none ^ uDeg i) p) =
        MvPolynomial.aeval (fun i ↦ MvPolynomial.rename Option.some (uPoly i) *
          MvPolynomial.X none ^ uDeg i) (MvPolynomial.map (algebraMap R K) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    | mul_X p i ih =>
      rw [map_mul, map_mul, map_mul, map_mul, ih, MvPolynomial.map_X,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp [u₀, MvPolynomial.map_rename, map_liftMvPoly]
  have hinjM : Function.Injective (MvPolynomial.map (algebraMap R K) :
      MvPolynomial (Option (Fin M)) R →+* MvPolynomial (Option (Fin M)) K) :=
    MvPolynomial.map_injective _ Subtype.val_injective
  have hinjι : Function.Injective (MvPolynomial.map (algebraMap R K) :
      MvPolynomial ι R →+* MvPolynomial ι K) :=
    MvPolynomial.map_injective _ Subtype.val_injective
  refine isStandardSmooth_locAway_of_lift (I₀.toIdeal.map (TauCeti.dehomogenize k)) g₀
    (locAwayKerGen k g₀ gLift) hker₀_eq u₀ uDeg rel₀ q₀ qInv₀ rInv₀ cRel₀ cQ₀ cQInv₀
    dA₀ dB₀ dJac₀ map map_inj hdim ?_ ?_ ?_ ?_ ?_ ?_
  · intro r; exact hinjM (by
      simp only [map_sum, map_mul, hmap_kerGen₀, hmap_ψ₀, cRel₀, rel₀, map_liftMvPoly]
      exact hcRel r)
  · intro j; exact hinjM (by
      simp only [map_sum, map_mul, map_sub, MvPolynomial.map_X, hmap_kerGen₀, hmap_ψ₀,
        cQ₀, q₀, map_liftMvPoly]
      exact hcQ j)
  · exact hinjM (by
      simp only [map_sum, map_mul, map_sub, MvPolynomial.map_X, hmap_kerGen₀, hmap_ψ₀,
        cQInv₀, qInv₀, map_liftMvPoly]
      exact hcQInv)
  · intro i; exact hinjι (by
      simp only [map_sum, map_mul, map_sub, MvPolynomial.map_X, hmap_φ₀, hmap_ψ₀,
        dA₀, rel₀, map_liftMvPoly]
      exact hdA i)
  · intro z; exact hinjι (by
      simp only [map_sum, map_mul, hmap_φ₀, hmap_kerGen₀, dB₀, rel₀, map_liftMvPoly]
      exact hdB z)
  · refine hinjι ?_
    have hjac₀_map : MvPolynomial.map (algebraMap R K)
        (Matrix.of fun (r : σ) (s : σ) ↦ MvPolynomial.pderiv (map r) (rel₀ s)).det =
        (Matrix.of fun (r : σ) (s : σ) ↦ MvPolynomial.pderiv (map r) (relK s)).det := by
      rw [RingHom.map_det]; congr 1
      refine Matrix.ext fun i j ↦ ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
        ← MvPolynomial.pderiv_map]
      dsimp only [rel₀]; rw [map_liftMvPoly]
    simp only [map_sum, map_mul, map_sub, map_one, hjac₀_map, dJac₀, rel₀, rInv₀, map_liftMvPoly]
    exact hdJac

/-- Single-localization step for spreading smoothness: given a polynomial `gPoly` on chart `k`
whose localization is standard smooth of relative dimension `n` over `K`, produce a finite subset
`St ⊆ K` spreading that localization's standard-smooth presentation to any subring `R ≤ K`
containing `St`. -/
private lemma exists_finset_spread_locAway_smooth {K : Type u} [Field K] {M n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) K))
    (G : Finset (MvPolynomial (Fin (M + 1)) K))
    (hG : Ideal.span (G : Set (MvPolynomial (Fin (M + 1)) K)) = I.toIdeal)
    (k : Fin (M + 1)) (gPoly : MvPolynomial (Fin M) K)
    (hst : RingHom.IsStandardSmoothOfRelativeDimension n
      ((algebraMap (MvPolynomial (Fin M) K ⧸ I.toIdeal.map (TauCeti.dehomogenize k))
        (Localization.Away
          (Ideal.Quotient.mk (I.toIdeal.map (TauCeti.dehomogenize k)) gPoly))).comp
        (algebraMap K (MvPolynomial (Fin M) K ⧸ I.toIdeal.map (TauCeti.dehomogenize k))))) :
    ∃ St : Finset K, ∀ (R : Subring K) (_ : (St : Set K) ⊆ R)
      (I₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
      (gLift : G → MvPolynomial (Fin (M + 1)) R)
      (_ : I₀.toIdeal = Ideal.span (Set.range gLift))
      (_ : ∀ g : G, MvPolynomial.map (algebraMap R K) (gLift g) = g.1)
      (g₀ : MvPolynomial (Fin M) R)
      (_ : MvPolynomial.map (algebraMap R K) g₀ = gPoly),
      RingHom.IsStandardSmoothOfRelativeDimension n
        ((algebraMap (MvPolynomial (Fin M) R ⧸ I₀.toIdeal.map (TauCeti.dehomogenize k))
          (Localization.Away
            (Ideal.Quotient.mk (I₀.toIdeal.map (TauCeti.dehomogenize k)) g₀))).comp
          (algebraMap R (MvPolynomial (Fin M) R ⧸ I₀.toIdeal.map (TauCeti.dehomogenize k)))) := by
  classical
  let JK : Ideal (MvPolynomial (Fin M) K) := I.toIdeal.map (TauCeti.dehomogenize k)
  rw [RingHom.IsStandardSmoothOfRelativeDimension] at hst
  have hst' : Algebra.IsStandardSmoothOfRelativeDimension n K
      (Localization.Away (Ideal.Quotient.mk JK gPoly)) := by
    convert hst using 1; apply Algebra.algebra_ext; intro r; rfl
  obtain ⟨ι, σ, hFinσ, hFinι, P', hP'dim⟩ := hst'.out
  cases nonempty_fintype ι
  cases nonempty_fintype σ
  have hval_ex : ∀ i : ι, ∃ (u : MvPolynomial (Fin M) K) (d : ℕ),
      locAwayEval JK gPoly (MvPolynomial.rename Option.some u * MvPolynomial.X none ^ d) =
        P'.val i := fun i ↦ by
    obtain ⟨⟨a, s⟩, ha⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk JK gPoly)) (P'.val i)
    obtain ⟨d, hd⟩ := s.2
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨u, d, ?_⟩
    rw [map_mul, map_pow, locAwayEval_rename_some, locAwayEval_X_none, ← ha]
    dsimp only; symm
    apply (IsLocalization.mk'_eq_iff_eq_mul).mpr
    rw [mul_assoc, ← hd, map_pow, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _),
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  choose uPoly uDeg huPoly using hval_ex
  choose qPoly hqPoly using fun j : Fin M ↦ P'.aeval_val_surjective
    (algebraMap (MvPolynomial (Fin M) K ⧸ JK) (Localization.Away (Ideal.Quotient.mk JK gPoly))
      (Ideal.Quotient.mk JK (MvPolynomial.X j)))
  obtain ⟨qInv, hqInv⟩ := P'.aeval_val_surjective
    (IsLocalization.Away.invSelf (Ideal.Quotient.mk JK gPoly))
  obtain ⟨uJac, huJac⟩ := P'.jacobian_isUnit
  obtain ⟨rInv, hrInv⟩ := P'.aeval_val_surjective (↑uJac⁻¹)
  let φK : MvPolynomial (Option (Fin M)) K →ₐ[K] MvPolynomial ι K :=
    MvPolynomial.aeval (Option.elim' qInv qPoly)
  let ψK : MvPolynomial ι K →ₐ[K] MvPolynomial (Option (Fin M)) K :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.rename Option.some (uPoly i) *
      MvPolynomial.X none ^ (uDeg i)
  have hcomp_φ : (MvPolynomial.aeval P'.val).comp φK = locAwayEval JK gPoly := by
    apply MvPolynomial.algHom_ext
    intro v; cases v with
    | none => simp [φK, locAwayEval, hqInv]
    | some j => simp [φK, locAwayEval, hqPoly]
  have hcomp_ψ : (locAwayEval JK gPoly).comp ψK = MvPolynomial.aeval P'.val := by
    apply MvPolynomial.algHom_ext; intro i; simp [ψK, huPoly]
  have hI_range : I.toIdeal = Ideal.span (Set.range fun g : G ↦ g.1) := by
    rw [← hG]; congr 1; exact Subtype.range_coe.symm
  have hker_eq := ker_locAwayEval_eq_span_locAwayKerGen I k gPoly (fun g : G ↦ g.1) hI_range
  let kerGen := locAwayKerGen k gPoly (fun g : G ↦ g.1)
  have hrel_ker : ∀ r : σ, ψK (P'.relation r) ∈ Ideal.span (Set.range kerGen) := fun r ↦ by
    rw [← hker_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change ((locAwayEval JK gPoly).comp ψK) (P'.relation r) = 0
    rw [hcomp_ψ]; exact P'.aeval_val_relation r
  choose cRel hcRel using fun r : σ ↦ exists_fin_linear_comb_of_mem_span kerGen (hrel_ker r)
  have hq_ker : ∀ j : Fin M, ψK (qPoly j) - MvPolynomial.X (some j) ∈
      Ideal.span (Set.range kerGen) := fun j ↦ by
    rw [← hker_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
    change ((locAwayEval JK gPoly).comp ψK) (qPoly j) -
      locAwayEval JK gPoly (MvPolynomial.X (some j)) = 0
    rw [hcomp_ψ, hqPoly]; simp [locAwayEval]
  choose cQ hcQ using fun j : Fin M ↦ exists_fin_linear_comb_of_mem_span kerGen (hq_ker j)
  have hqInv_ker : ψK qInv - MvPolynomial.X none ∈ Ideal.span (Set.range kerGen) := by
    rw [← hker_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
    change ((locAwayEval JK gPoly).comp ψK) qInv -
      locAwayEval JK gPoly (MvPolynomial.X none) = 0
    rw [hcomp_ψ, hqInv, locAwayEval_X_none]; exact sub_self _
  obtain ⟨cQInv, hcQInv⟩ := exists_fin_linear_comb_of_mem_span kerGen hqInv_ker
  have hspan_rel : Ideal.span (Set.range P'.relation) =
      RingHom.ker (MvPolynomial.aeval P'.val).toRingHom := by
    rw [P'.span_range_relation_eq_ker, P'.ker_eq_ker_aeval_val]; rfl
  have ha_mem : ∀ i : ι, MvPolynomial.X i - φK (ψK (MvPolynomial.X i)) ∈
      Ideal.span (Set.range P'.relation) := fun i ↦ by
    rw [hspan_rel, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
    change MvPolynomial.aeval P'.val (MvPolynomial.X i) -
      ((MvPolynomial.aeval P'.val).comp φK) (ψK (MvPolynomial.X i)) = 0
    rw [hcomp_φ]
    change MvPolynomial.aeval P'.val (MvPolynomial.X i) -
      ((locAwayEval JK gPoly).comp ψK) (MvPolynomial.X i) = 0
    rw [hcomp_ψ]; exact sub_self _
  choose dA hdA using fun i : ι ↦ exists_fin_linear_comb_of_mem_span P'.relation (ha_mem i)
  have hb_mem : ∀ z : Option G, φK (kerGen z) ∈ Ideal.span (Set.range P'.relation) := fun z ↦ by
    rw [hspan_rel, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change ((MvPolynomial.aeval P'.val).comp φK) (kerGen z) = 0
    rw [hcomp_φ]
    have hz : kerGen z ∈ Ideal.span (Set.range kerGen) := Ideal.subset_span ⟨z, rfl⟩
    rwa [← hker_eq] at hz
  choose dB hdB using fun z : Option G ↦ exists_fin_linear_comb_of_mem_span P'.relation (hb_mem z)
  have hjac_eq : P'.jacobiMatrix =
      Matrix.of fun (r : σ) (s : σ) ↦ MvPolynomial.pderiv (P'.map r) (P'.relation s) :=
    Matrix.ext fun r s ↦ P'.jacobiMatrix_apply r s
  have hjac_mem : (Matrix.of fun (r : σ) (s : σ) ↦
      MvPolynomial.pderiv (P'.map r) (P'.relation s)).det * rInv - 1 ∈
      Ideal.span (Set.range P'.relation) := by
    rw [← hjac_eq, hspan_rel, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_mul, map_one, hrInv]
    have hdet : MvPolynomial.aeval P'.val P'.jacobiMatrix.det = (uJac : _) := by
      rw [huJac, P'.jacobian_eq_jacobiMatrix_det, P'.algebraMap_apply]
    rw [hdet, Units.mul_inv]; exact sub_self _
  obtain ⟨dJac, hdJac⟩ := exists_fin_linear_comb_of_mem_span P'.relation hjac_mem
  exact exists_finset_spread_of_K_identities G k gPoly uPoly uDeg P'.relation qPoly qInv rInv
    cRel cQ cQInv dA dB dJac P'.map P'.map_inj hP'dim hcRel hcQ hcQInv hdA hdB hdJac

/-- Given a finite homogeneous generating set `G` of `I` and a chart `k` where `K[X] ⧸ J_K` is
locally standard smooth of relative dimension `n`, produce a finite subset `S_k ⊆ K` spreading
smoothness of chart `k` to any subring `R ≤ K` containing `S_k`. -/
private lemma exists_finset_spread_chart_smooth {K : Type u} [Field K] {M n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) K))
    (G : Finset (MvPolynomial (Fin (M + 1)) K))
    (hG : Ideal.span (G : Set (MvPolynomial (Fin (M + 1)) K)) = I.toIdeal)
    (k : Fin (M + 1))
    (hsm : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
      (algebraMap K (MvPolynomial (Fin M) K ⧸ I.toIdeal.map (TauCeti.dehomogenize k)))) :
    ∃ S_k : Finset K, ∀ (R : Subring K)
      (_ : (S_k : Set K) ⊆ R)
      (I₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
      (gLift : G → MvPolynomial (Fin (M + 1)) R)
      (_ : I₀.toIdeal = Ideal.span (Set.range gLift))
      (_ : ∀ g : G, MvPolynomial.map (algebraMap R K) (gLift g) = g.1),
      RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
        (algebraMap R (MvPolynomial (Fin M) R ⧸ I₀.toIdeal.map (TauCeti.dehomogenize k))) := by
  classical
  let JK : Ideal (MvPolynomial (Fin M) K) := I.toIdeal.map (TauCeti.dehomogenize k)
  have hJK_span : JK = Ideal.span (Set.range fun g : G ↦ TauCeti.dehomogenize k g.1) := by
    rw [show JK = I.toIdeal.map (TauCeti.dehomogenize k) from rfl, ← hG, Ideal.map_span]
    congr 1; ext x; simp
  obtain ⟨T, hT_span, hT_sm⟩ := (RingHom.locally_iff_finite _ _).mp hsm
  choose gPoly hgPoly using fun t : T ↦ Ideal.Quotient.mk_surjective (I := JK) t.1
  have h1_mem : (1 : MvPolynomial (Fin M) K ⧸ JK) ∈ Ideal.span (Set.range fun t : T ↦ t.1) := by
    have : (Set.range fun t : T ↦ t.1) = (T : Set (MvPolynomial (Fin M) K ⧸ JK)) :=
      Subtype.range_coe
    rw [this, hT_span]; trivial
  obtain ⟨cA, hcA⟩ := exists_fin_linear_comb_of_mem_span (fun t : T ↦ t.1) h1_mem
  choose cPoly hcPoly using fun t : T ↦ Ideal.Quotient.mk_surjective (I := JK) (cA t)
  have hrem_mem : (1 : MvPolynomial (Fin M) K) - ∑ t : T, cPoly t * gPoly t ∈ JK := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_sum]
    simp_rw [map_mul, hcPoly, hgPoly]; rw [hcA, sub_self]
  rw [hJK_span] at hrem_mem
  obtain ⟨aPart, haPart⟩ :=
    exists_fin_linear_comb_of_mem_span (fun g : G ↦ TauCeti.dehomogenize k g.1) hrem_mem
  have hpiece : ∀ t : T, _ := fun t ↦ exists_finset_spread_locAway_smooth I G hG k (gPoly t) (by
    have hst := hT_sm t.1 t.2
    generalize hteq : (t : MvPolynomial (Fin M) K ⧸ JK) = a at hst
    rw [← hgPoly t] at hteq; cases hteq; exact hst)
  choose St hSt using hpiece
  obtain ⟨Sg, hSg⟩ := exists_finset_coeffs_family gPoly
  obtain ⟨Sc, hSc⟩ := exists_finset_coeffs_family cPoly
  obtain ⟨Sa, hSa⟩ := exists_finset_coeffs_family aPart
  let Sk : Finset K := Sg ∪ Sc ∪ Sa ∪ Finset.univ.biUnion St
  refine ⟨Sk, fun R hSk I₀ gLift hI₀_span hgLift_map ↦ ?_⟩
  have hclos : ∀ S' : Finset K, S' ⊆ Sk → Subring.closure (S' : Set K) ≤ R := fun S' hS' ↦ by
    rw [Subring.closure_le]
    exact (Finset.coe_subset.mpr hS').trans hSk
  let g₀ : T → MvPolynomial (Fin M) R := fun t ↦
    liftMvPoly (gPoly t) fun m ↦ hclos Sg (by intro x hx; simp [Sk, hx]) (hSg t m)
  let c₀ : T → MvPolynomial (Fin M) R := fun t ↦
    liftMvPoly (cPoly t) fun m ↦ hclos Sc (by intro x hx; simp [Sk, hx]) (hSc t m)
  let a₀ : G → MvPolynomial (Fin M) R := fun g ↦
    liftMvPoly (aPart g) fun m ↦ hclos Sa (by intro x hx; simp [Sk, hx]) (hSa g m)
  let J₀ : Ideal (MvPolynomial (Fin M) R) := I₀.toIdeal.map (TauCeti.dehomogenize k)
  let A₀ := MvPolynomial (Fin M) R ⧸ J₀
  have hpart₀ : ∑ g : G, a₀ g * TauCeti.dehomogenize k (gLift g) =
      (1 : MvPolynomial (Fin M) R) - ∑ t : T, c₀ t * g₀ t := by
    apply MvPolynomial.map_injective (algebraMap R K) Subtype.val_injective
    simp only [map_sum, map_mul, map_sub, map_one, map_dehomogenize, hgLift_map, a₀, c₀, g₀,
      map_liftMvPoly]
    exact haPart
  have hspan_top : Ideal.span (Set.range fun t : T ↦ Ideal.Quotient.mk J₀ (g₀ t)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : A₀) = ∑ t : T, Ideal.Quotient.mk J₀ (c₀ t) * Ideal.Quotient.mk J₀ (g₀ t) := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J₀)]
      simp_rw [← map_mul, ← map_sum]
      rw [← map_sub, ← hpart₀, map_sum]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (by
        rw [hI₀_span]; exact Ideal.subset_span ⟨g, rfl⟩)), mul_zero]
    rw [h1]
    exact Ideal.sum_mem _ fun t _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)
  refine RingHom.locally_of_exists
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n))
    (algebraMap R A₀) (fun t : T ↦ Ideal.Quotient.mk J₀ (g₀ t)) hspan_top
    (fun t : T ↦ Localization.Away (Ideal.Quotient.mk J₀ (g₀ t))) fun t ↦ ?_
  have hSt_sub : (St t : Set K) ⊆ R := by
    intro x hx
    exact hSk (Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hx⟩)))
  exact hSt t R hSt_sub I₀ gLift hI₀_span hgLift_map (g₀ t) (map_liftMvPoly _ _)

/-- **Spreading smoothness of `Proj (K[X] ⧸ I)` to a finitely generated subring.**
Given a homogeneous ideal `I` in `K[X₀, …, X_M]` over a field `K` whose projective scheme is
smooth of relative dimension `n` over `Spec K`, and a finite set `F` of homogeneous polynomials in
`I`, there exists a finitely generated subring `R ⊆ K` and a homogeneous ideal `I₀` over `R`
extending to `I`, containing lifts of all elements of `F`, such that `Proj (R[X₀, …, X_M] ⧸ I₀)`
is smooth of relative dimension `n` over `Spec R`. -/
theorem exists_fg_subring_spread_smooth {K : Type u} [Field K] {M n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) K))
    [SmoothOfRelativeDimension n (Proj I.quotientGrading ↘ Spec (.of K))]
    (F : Finset (MvPolynomial (Fin (M + 1)) K))
    (hF_mem : ∀ f ∈ F, f ∈ I.toIdeal)
    (hF_hom : ∀ f ∈ F, ∃ d, f ∈ MvPolynomial.homogeneousSubmodule (Fin (M + 1)) K d) :
    ∃ (R : Subring K) (_ : ∃ s : Finset K, R = Subring.closure (s : Set K))
      (I₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)),
      mapHomogeneousIdeal K I₀ = I ∧
      (∀ f ∈ F, ∃ f₀ ∈ I₀.toIdeal, MvPolynomial.map (algebraMap R K) f₀ = f) ∧
      SmoothOfRelativeDimension n (Proj I₀.quotientGrading ↘ Spec (.of R)) := by
  classical
  -- Build a finite homogeneous generating set `G` of `I.toIdeal` containing `F`.
  obtain ⟨S₀, hS₀⟩ := (IsNoetherian.noetherian I.toIdeal)
  let G : Finset (MvPolynomial (Fin (M + 1)) K) :=
    F ∪ S₀.biUnion fun p ↦ (Finset.range (p.totalDegree + 1)).image
      fun d ↦ MvPolynomial.homogeneousComponent d p
  have hG_mem : ∀ g ∈ G, g ∈ I.toIdeal := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgF | hgS
    · exact hF_mem g hgF
    · obtain ⟨p, hp, hd⟩ := Finset.mem_biUnion.mp hgS
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hd
      have hpI : p ∈ I.toIdeal := hS₀ ▸ Ideal.subset_span hp
      exact MvPolynomial.homogeneousComponent_mem_of_mem I.isHomogeneous hpI d
  have hG_hom : ∀ g ∈ G, ∃ d, g ∈ MvPolynomial.homogeneousSubmodule (Fin (M + 1)) K d := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgF | hgS
    · exact hF_hom g hgF
    · obtain ⟨p, _, hd⟩ := Finset.mem_biUnion.mp hgS
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨d, MvPolynomial.homogeneousComponent_mem d p⟩
  have hG_span : Ideal.span (G : Set (MvPolynomial (Fin (M + 1)) K)) = I.toIdeal := by
    apply le_antisymm
    · rw [Ideal.span_le]; exact fun g hg ↦ hG_mem g hg
    · rw [← hS₀, Ideal.span_le]
      intro p hp
      rw [← MvPolynomial.sum_homogeneousComponent p]
      refine Ideal.sum_mem _ fun d hd ↦ Ideal.subset_span ?_
      refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, hp, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩))
  -- Collect coefficients of `G` and of all `M + 1` smooth chart spreads.
  have hcharts := (smoothOfRelativeDimension_proj_iff (n := n) I).mp inferInstance
  choose Sk hSk using fun k : Fin (M + 1) ↦
    exists_finset_spread_chart_smooth I G hG_span k (hcharts k)
  obtain ⟨SG, hSG⟩ := exists_finset_coeffs_family (fun g : G ↦ g.1)
  let S : Finset K := SG ∪ Finset.univ.biUnion Sk
  let R : Subring K := Subring.closure (S : Set K)
  have hSG_R : ∀ (g : G) m, g.1.coeff m ∈ R := fun g m ↦
    (Subring.closure_mono (Finset.coe_subset.mpr Finset.subset_union_left)) (hSG g m)
  let gLift : G → MvPolynomial (Fin (M + 1)) R := fun g ↦ liftMvPoly g.1 (hSG_R g)
  have hgLift_map : ∀ g : G, MvPolynomial.map (algebraMap R K) (gLift g) = g.1 := fun g ↦
    map_liftMvPoly g.1 (hSG_R g)
  have hgLift_hom : ∀ g : G,
      SetLike.IsHomogeneousElem (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R) (gLift g) := by
    intro g
    obtain ⟨d, hd⟩ := hG_hom g.1 g.2
    refine ⟨d, ?_⟩
    rw [MvPolynomial.mem_homogeneousSubmodule] at hd ⊢
    intro m hm
    have hm' : g.1.coeff m ≠ 0 := by
      intro h0
      apply hm
      apply Subtype.ext
      simpa [gLift, liftMvPoly] using h0
    exact hd hm'
  let I₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R) :=
    ⟨Ideal.span (Set.range gLift),
      Ideal.homogeneous_span _ _ fun x hx ↦ by
        obtain ⟨g, rfl⟩ := hx; exact hgLift_hom g⟩
  refine ⟨R, ⟨S, rfl⟩, I₀, ?_, ?_, ?_⟩
  · apply HomogeneousIdeal.ext
    rw [mapHomogeneousIdeal_toIdeal, show I₀.toIdeal = Ideal.span (Set.range gLift) from rfl,
      Ideal.map_span]
    rw [← hG_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨_, ⟨g, rfl⟩, hx⟩ ↦ hx ▸ (hgLift_map g).symm ▸ g.2,
      fun hx ↦ ⟨gLift ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hgLift_map ⟨x, hx⟩⟩⟩
  · intro f hf
    let g : G := ⟨f, Finset.mem_union_left _ hf⟩
    exact ⟨gLift g, Ideal.subset_span ⟨g, rfl⟩, hgLift_map g⟩
  · rw [smoothOfRelativeDimension_proj_iff]
    intro k
    have hSk_R : (Sk k : Set K) ⊆ R := fun x hx ↦
      Subring.subset_closure (Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hx⟩)))
    exact hSk k R hSk_R I₀ gLift rfl hgLift_map

end ElementaryPolynomialDescent

end

end AlgebraicGeometry
