module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.Henselization
public import TauCeti.RingTheory.PowerSeries.Hensel

import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus
import TauCeti.RingTheory.Henselian.Etale

/-!
# Smooth Henselian Lifting of Residue-Field Points

Over a Henselian local ring `(R, 𝔪, κ)` with canonical residue map `π : R →+* κ`, sections of étale
algebras lift uniquely from `κ` to `R` (`TauCeti.HenselianLocalRing.comp_bijective` and
`TauCeti.HenselianLocalRing.comp_bijective_of_algebra`). Replacing étaleness by smoothness drops
uniqueness in positive relative dimension while preserving surjectivity of reduction modulo `𝔪`:
locally near the kernel of a `κ`-valued point, a smooth (or pointwise smooth, finitely presented)
algebra is standard smooth, factors through an étale algebra over a polynomial ring
`R₀[T₁, …, Tₙ]`, lifts polynomial coordinates along the surjection `R → κ`, and lifts the étale
tail via `TauCeti.HenselianLocalRing.comp_bijective_of_algebra`.

Passing to schemes via affine chart reductions and the openness of the smooth locus
(`AlgebraicGeometry.Scheme.Hom.smooth_smoothLocus_ι_comp`), every residue-field point
`x₀ : Spec κ ⟶ X` landing in the smooth locus `f.smoothLocus` of a locally finitely presented
morphism `f : X ⟶ S` lifts along any `g : Spec R ⟶ S` to a morphism `x : Spec R ⟶ X` satisfying
`x ≫ f = g` and `Spec.map π ≫ x = x₀` (hence sending the closed point of `Spec R` to the image of
`x₀`). In particular, for smooth morphisms `f : X ⟶ S`, reduction to `Spec κ` is surjective on
relative valued points, sections of `X ⟶ Spec R` exist if and only if special-fiber `κ`-points
exist, and local morphisms `Spec A ⟶ S` through `f x` lift whenever `f.residueFieldMap x` is an
isomorphism (specializing to the canonical henselization morphism `S.fromSpecHenselization (f x)`).
Finally, over the complete Henselian local domain `PowerSeries ℚ`, the ramified double cover
`T² = t` witnesses that smoothness cannot be weakened to finite presentation, whereas affine
1-space `Spec (PowerSeries ℚ)[X]` witnesses smooth non-uniqueness with infinitely many distinct
lifts of every residue-field point.

## Main declarations

* `HenselianLocalRing.exists_algHom_of_isSmoothAt`,
  `HenselianLocalRing.exists_algHom_of_mem_smoothLocus`, and
  `HenselianLocalRing.exists_algHom_self_of_isSmoothAt`: pointwise smooth-locus Henselian
  lifting for finitely presented algebras over an arbitrary base or over the Henselian local ring
  itself.
* `HenselianLocalRing.comp_surjective_of_algebra_of_smooth` and
  `HenselianLocalRing.exists_algHom_of_algebra_of_smooth`: relative smooth Henselian
  lifting over an arbitrary commutative base ring `R₀`.
* `HenselianLocalRing.comp_ofId_surjective_of_smooth` and
  `HenselianLocalRing.exists_algHom_of_smooth`: absolute smooth Henselian lifting of
  residue-field points of smooth `R`-algebras.
* `AlgebraicGeometry.Scheme.closedPoint_eq_of_SpecMap_residue_comp_eq`: closed-point preservation
  for scheme lifts compatible with `Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))`.
* `AlgebraicGeometry.Scheme.Hom.exists_lift_of_smooth`,
  `AlgebraicGeometry.Scheme.Hom.exists_lift_of_mem_smoothLocus`, and
  `AlgebraicGeometry.Scheme.Hom.exists_lift_closedPoint_of_mem_smoothLocus`: lifting residue-field
  morphisms along smooth morphisms and along the smooth locus of locally finitely presented
  morphisms.
* `AlgebraicGeometry.Scheme.Hom.surjective_comp_residue_of_smooth`,
  `AlgebraicGeometry.Scheme.Hom.exists_section_of_residueField_mem_smoothLocus`, and
  `AlgebraicGeometry.Scheme.Hom.exists_section_iff_residueField_of_smooth`: surjectivity of
  special-fiber point reduction and residue-field criteria for sections over `Spec R`.
* `AlgebraicGeometry.Scheme.Hom.exists_lift_of_mem_smoothLocus_of_isIso_residueFieldMap`,
  `AlgebraicGeometry.Scheme.Hom.exists_lift_of_smooth_of_isIso_residueFieldMap`,
  `AlgebraicGeometry.Scheme.Hom.exists_lift_fromSpecHenselization_of_mem_smoothLocus`, and
  `AlgebraicGeometry.Scheme.Hom.exists_lift_fromSpecHenselization_of_smooth`: lifting local
  morphisms from Henselian local rings and scheme henselizations through smooth points with
  residue-field isomorphism.
* `AlgebraicGeometry.Scheme.exists_injective_maximalIdeal_sections_spec_polynomial`,
  `AlgebraicGeometry.Scheme.exists_ne_sections_spec_polynomial_powerSeries_rat`,
  `AlgebraicGeometry.Scheme.infinite_sections_over_residuePoint_spec_polynomial_powerSeries_rat`,
  `HenselianLocalRing.not_exists_algHom_quotient_X_sq_sub_powerSeries_rat`,
  `AlgebraicGeometry.Scheme.not_exists_section_quotient_X_sq_sub_powerSeries_rat`, and
  `AlgebraicGeometry.Scheme.exists_henselian_domain_finitePresentation_residuePoint_no_section`:
  positive non-uniqueness and singular non-lifting sharpness witnesses over Henselian local rings
  and `PowerSeries ℚ`.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped Polynomial PowerSeries

/-! ### Smooth Henselian Lifting for Commutative Algebras -/

namespace HenselianLocalRing

section Algebras

/-- Internal standard-smooth lifting step over an arbitrary base ring `R₀`: factor `R₀ → A`
through an étale `MvPolynomial (Fin d) R₀`-algebra, lift polynomial variables along
`IsLocalRing.residue R`, and apply `TauCeti.HenselianLocalRing.comp_bijective_of_algebra`. -/
private theorem exists_algHom_of_isStandardSmooth {R₀ A R : Type*} [CommRing R₀] [CommRing A]
    [Algebra R₀ A] [Algebra.IsStandardSmooth R₀ A] [CommRing R] [HenselianLocalRing R]
    [Algebra R₀ R] (ψ : A →ₐ[R₀] ResidueField R) :
    ∃ φ : A →ₐ[R₀] R, (IsScalarTower.toAlgHom R₀ R (ResidueField R)).comp φ = ψ := by
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth R₀ A›
  have : Algebra.IsStandardSmoothOfRelativeDimension P.dimension R₀ A :=
    P.isStandardSmoothOfRelativeDimension rfl
  obtain ⟨g, hg⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial P.dimension R₀ A
  let Poly := MvPolynomial (Fin P.dimension) R₀
  let : Algebra Poly A := g.toRingHom.toAlgebra
  have : Algebra.Etale Poly A := hg
  choose v hv using fun i : Fin P.dimension ↦
    IsLocalRing.residue_surjective (ψ (g (MvPolynomial.X i)))
  let evR : Poly →ₐ[R₀] R := MvPolynomial.aeval v
  let : Algebra Poly R := evR.toRingHom.toAlgebra
  have : IsScalarTower R₀ Poly R := IsScalarTower.of_algebraMap_eq' evR.comp_algebraMap.symm
  have : IsScalarTower Poly R (ResidueField R) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hcomm : ψ.comp g = (IsScalarTower.toAlgHom R₀ R (ResidueField R)).comp evR :=
    MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, evR, MvPolynomial.aeval_X,
        ResidueField.algebraMap_eq, hv i]
  let ψPoly : A →ₐ[Poly] ResidueField R :=
    { ψ with commutes' := fun p ↦ AlgHom.congr_fun hcomm p }
  obtain ⟨φPoly, hφPoly⟩ :=
    (TauCeti.HenselianLocalRing.comp_bijective_of_algebra
      (R := Poly) (S := R) (A := A)).2 ψPoly
  refine ⟨φPoly.restrictScalars R₀, AlgHom.ext fun a ↦ ?_⟩
  exact AlgHom.congr_fun hφPoly a

/-- **Pointwise smooth-locus Henselian lifting over an arbitrary base.** Let `A` be a finitely
presented `R₀`-algebra, let `R` be a Henselian local `R₀`-algebra, and let
`ψ : A →ₐ[R₀] IsLocalRing.ResidueField R` be an `R₀`-algebra homomorphism whose prime kernel
`RingHom.ker ψ` is smooth over `R₀` (`Algebra.IsSmoothAt R₀ (RingHom.ker ψ)`). Then `ψ` lifts
along `IsLocalRing.residue R` to an `R₀`-algebra homomorphism `φ : A →ₐ[R₀] R`. -/
theorem exists_algHom_of_isSmoothAt {R₀ A R : Type*} [CommRing R₀] [CommRing A] [Algebra R₀ A]
    [Algebra.FinitePresentation R₀ A] [CommRing R] [HenselianLocalRing R] [Algebra R₀ R]
    (ψ : A →ₐ[R₀] ResidueField R)
    (hψ : have := RingHom.ker_isPrime ψ; Algebra.IsSmoothAt R₀ (RingHom.ker ψ)) :
    ∃ φ : A →ₐ[R₀] R, (IsScalarTower.toAlgHom R₀ R (ResidueField R)).comp φ = ψ := by
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have : Algebra.IsSmoothAt R₀ (RingHom.ker ψ) := hψ
  obtain ⟨h, hh, _⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R₀ (RingHom.ker ψ)
  have hh_unit : IsUnit (ψ h) :=
    isUnit_iff_ne_zero.mpr fun hh0 ↦ hh (RingHom.mem_ker.mpr hh0)
  let ψh : Localization.Away h →ₐ[R₀] ResidueField R :=
    IsLocalization.Away.liftAlgHom h (f := ψ) hh_unit
  obtain ⟨φh, hφh⟩ := exists_algHom_of_isStandardSmooth ψh
  refine ⟨φh.comp (IsScalarTower.toAlgHom R₀ A (Localization.Away h)), AlgHom.ext fun a ↦ ?_⟩
  have ha : IsLocalRing.residue R (φh (algebraMap A (Localization.Away h) a)) =
      ψh (algebraMap A (Localization.Away h) a) :=
    AlgHom.congr_fun hφh (algebraMap A (Localization.Away h) a)
  exact ha.trans (IsLocalization.Away.lift_eq h hh_unit a)

/-- Prime-spectrum formulation of `exists_algHom_of_isSmoothAt`: if `A` is finitely presented over
`R₀`, `R` is a Henselian local `R₀`-algebra, and the prime point `⟨RingHom.ker ψ, _⟩` lies in
`Algebra.smoothLocus R₀ A`, then `ψ : A →ₐ[R₀] IsLocalRing.ResidueField R` lifts to `A →ₐ[R₀] R`. -/
theorem exists_algHom_of_mem_smoothLocus {R₀ A R : Type*} [CommRing R₀] [CommRing A] [Algebra R₀ A]
    [Algebra.FinitePresentation R₀ A] [CommRing R] [HenselianLocalRing R] [Algebra R₀ R]
    (ψ : A →ₐ[R₀] ResidueField R)
    (hψ : ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩ ∈ Algebra.smoothLocus R₀ A) :
    ∃ φ : A →ₐ[R₀] R, (IsScalarTower.toAlgHom R₀ R (ResidueField R)).comp φ = ψ :=
  exists_algHom_of_isSmoothAt ψ hψ

/-- Absolute pointwise smooth-locus Henselian lifting: over a Henselian local ring `R`, any
residue-field point `ψ : S →ₐ[R] IsLocalRing.ResidueField R` of a finitely presented `R`-algebra
`S` that is smooth over `R` at `RingHom.ker ψ` lifts to an `R`-algebra section `φ : S →ₐ[R] R`. -/
theorem exists_algHom_self_of_isSmoothAt {R S : Type*} [CommRing R] [HenselianLocalRing R]
    [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S] (ψ : S →ₐ[R] ResidueField R)
    (hψ : have := RingHom.ker_isPrime ψ; Algebra.IsSmoothAt R (RingHom.ker ψ)) :
    ∃ φ : S →ₐ[R] R, (Algebra.ofId R (ResidueField R)).comp φ = ψ :=
  exists_algHom_of_isSmoothAt ψ hψ

/-- **Relative smooth Henselian lifting.** Over an arbitrary commutative ring `R₀`, if `A` is a
smooth `R₀`-algebra and `R` is a Henselian local `R₀`-algebra, then reduction modulo the maximal
ideal of `R` is surjective from `A →ₐ[R₀] R` onto `A →ₐ[R₀] IsLocalRing.ResidueField R`. -/
theorem comp_surjective_of_algebra_of_smooth {R₀ A R : Type*} [CommRing R₀] [CommRing A]
    [Algebra R₀ A] [Algebra.Smooth R₀ A] [CommRing R] [HenselianLocalRing R] [Algebra R₀ R] :
    Function.Surjective
      ((IsScalarTower.toAlgHom R₀ R (ResidueField R)).comp :
        (A →ₐ[R₀] R) → A →ₐ[R₀] ResidueField R) :=
  fun ψ ↦ exists_algHom_of_isSmoothAt ψ (by
    have := RingHom.ker_isPrime ψ
    infer_instance)

/-- Existential form of relative smooth Henselian lifting: every `R₀`-algebra homomorphism
`ψ : A →ₐ[R₀] IsLocalRing.ResidueField R` out of a smooth `R₀`-algebra `A` into the residue field
of a Henselian local `R₀`-algebra `R` lifts to `φ : A →ₐ[R₀] R`. -/
theorem exists_algHom_of_algebra_of_smooth {R₀ A R : Type*} [CommRing R₀] [CommRing A]
    [Algebra R₀ A] [Algebra.Smooth R₀ A] [CommRing R] [HenselianLocalRing R] [Algebra R₀ R]
    (ψ : A →ₐ[R₀] ResidueField R) :
    ∃ φ : A →ₐ[R₀] R, (IsScalarTower.toAlgHom R₀ R (ResidueField R)).comp φ = ψ :=
  comp_surjective_of_algebra_of_smooth ψ

/-- **Absolute smooth Henselian lifting.** Over a Henselian local ring `R`, postcomposition with
`Algebra.ofId R (IsLocalRing.ResidueField R)` is surjective from `R`-algebra retractions
`S →ₐ[R] R` of a smooth `R`-algebra `S` onto residue-field points
`S →ₐ[R] IsLocalRing.ResidueField R`. -/
theorem comp_ofId_surjective_of_smooth {R S : Type*} [CommRing R] [HenselianLocalRing R]
    [CommRing S] [Algebra R S] [Algebra.Smooth R S] :
    Function.Surjective
      ((Algebra.ofId R (ResidueField R)).comp : (S →ₐ[R] R) → S →ₐ[R] ResidueField R) :=
  comp_surjective_of_algebra_of_smooth

/-- Every residue-field point `ψ : S →ₐ[R] IsLocalRing.ResidueField R` of a smooth `R`-algebra `S`
over a Henselian local ring `R` lifts to an `R`-algebra retraction `φ : S →ₐ[R] R`. -/
theorem exists_algHom_of_smooth {R S : Type*} [CommRing R] [HenselianLocalRing R]
    [CommRing S] [Algebra R S] [Algebra.Smooth R S] (ψ : S →ₐ[R] ResidueField R) :
    ∃ φ : S →ₐ[R] R, (Algebra.ofId R (ResidueField R)).comp φ = ψ :=
  comp_ofId_surjective_of_smooth ψ

end Algebras

end HenselianLocalRing

/-! ### Smooth Henselian Lifting of Scheme Morphisms -/

namespace AlgebraicGeometry

universe u

section SchemeLifting

/-- Any morphism `h : Spec T ⟶ Z` from the spectrum of a local ring `T` whose closed point maps
into an affine open `W` of `Z` factors through `hW.fromSpec : Spec Γ(Z, W) ⟶ Z`. -/
private theorem exists_SpecMap_fromSpec_of_isAffineOpen {Z : Scheme.{u}} {T : Type u}
    [CommRing T] [IsLocalRing T] (h : Spec (.of T) ⟶ Z) {W : Z.Opens} (hW : IsAffineOpen W)
    (hmem : h (closedPoint T) ∈ W) :
    ∃ α : Γ(Z, W) ⟶ .of T, Spec.map α ≫ hW.fromSpec = h := by
  refine ⟨Z.presheaf.germ W (h (closedPoint T)) hmem ≫ Scheme.stalkClosedPointTo h, ?_⟩
  rw [Spec.map_comp_assoc, ← IsAffineOpen.fromSpecStalk, hW.fromSpecStalk_eq_fromSpecStalk,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

/-- If `x : Spec R ⟶ X` restricts along the closed-point immersion
`Spec (ResidueField R) ⟶ Spec R` to `x₀`, then `x` maps `closedPoint R` to
`x₀ (closedPoint (ResidueField R))`. -/
theorem Scheme.closedPoint_eq_of_SpecMap_residue_comp_eq {X : Scheme.{u}} {R : Type u}
    [CommRing R] [IsLocalRing R] {x : Spec (.of R) ⟶ X}
    {x₀ : Spec (.of (ResidueField R)) ⟶ X}
    (hx : Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ x = x₀) :
    x (closedPoint R) = x₀ (closedPoint (ResidueField R)) := by
  have : IsLocalHom (CommRingCat.ofHom (IsLocalRing.residue R)).hom :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue R))
  have hcp :
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) (closedPoint (ResidueField R)) =
        closedPoint R :=
    Spec_closedPoint
  calc x (closedPoint R)
      = x (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
          (closedPoint (ResidueField R))) := (congrArg x hcp).symm
    _ = (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ x)
          (closedPoint (ResidueField R)) := rfl
    _ = x₀ (closedPoint (ResidueField R)) := by rw [hx]

/-- **Smooth Henselian lifting for smooth scheme morphisms.** Let `f : X ⟶ S` be a smooth morphism
of schemes, let `R` be a Henselian local ring, and let `g : Spec R ⟶ S` be a morphism of schemes.
Every residue-field morphism `x₀ : Spec (ResidueField R) ⟶ X` satisfying
`x₀ ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ g` lifts to a morphism
`x : Spec R ⟶ X` satisfying `x ≫ f = g` and
`Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ x = x₀`. -/
theorem Scheme.Hom.exists_lift_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    {R : Type u} [CommRing R] [HenselianLocalRing R] (g : Spec (.of R) ⟶ S)
    (x₀ : Spec (.of (ResidueField R)) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ g) :
    ∃ x : Spec (.of R) ⟶ X,
      x ≫ f = g ∧ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ x = x₀ := by
  have hfp₀ : f (x₀ (closedPoint (ResidueField R))) = g (closedPoint R) := by
    have hgx₀ :
        g (closedPoint R) =
          (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ g)
            (closedPoint (ResidueField R)) :=
      Scheme.closedPoint_eq_of_SpecMap_residue_comp_eq rfl
    calc f (x₀ (closedPoint (ResidueField R)))
        = (x₀ ≫ f) (closedPoint (ResidueField R)) := rfl
      _ = (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ g)
            (closedPoint (ResidueField R)) := by rw [hx₀]
      _ = g (closedPoint R) := hgx₀.symm
  obtain ⟨_, ⟨U : S.Opens, hU', rfl⟩, hsU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g (closedPoint R))) isOpen_univ
  have hU : IsAffineOpen U := hU'
  have hpU : x₀ (closedPoint (ResidueField R)) ∈ f ⁻¹ᵁ U := by
    change f (x₀ (closedPoint (ResidueField R))) ∈ U
    rwa [hfp₀]
  obtain ⟨_, ⟨V : X.Opens, hV', rfl⟩, hpV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hpU (f ⁻¹ᵁ U).isOpen
  have hV : IsAffineOpen V := hV'
  have e : V ≤ f ⁻¹ᵁ U := hVU
  have hsm_app : (f.appLE U V e).hom.Smooth :=
    HasRingHomProperty.appLE (P := @Smooth) f ‹_› ⟨U, hU⟩ ⟨V, hV⟩ e
  obtain ⟨αg, hαg⟩ := exists_SpecMap_fromSpec_of_isAffineOpen g hU hsU
  obtain ⟨αx₀, hαx₀⟩ := exists_SpecMap_fromSpec_of_isAffineOpen x₀ hV hpV
  have hcomm_cat : f.appLE U V e ≫ αx₀ = αg ≫ CommRingCat.ofHom (IsLocalRing.residue R) := by
    have : Mono hU.fromSpec := IsOpenImmersion.mono hU.fromSpec
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    rw [Spec.map_comp_assoc, IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e, ← Category.assoc,
      hαx₀, hx₀, Spec.map_comp_assoc, ← hαg]
  let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  let : Algebra Γ(S, U) R := αg.hom.toAlgebra
  let : Algebra Γ(S, U) (ResidueField R) :=
    ((IsLocalRing.residue R).comp αg.hom).toAlgebra
  have : IsScalarTower Γ(S, U) R (ResidueField R) :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      (DFunLike.congr_fun (ResidueField.algebraMap_eq R) (αg.hom r)).symm
  have : Algebra.Smooth Γ(S, U) Γ(X, V) := hsm_app
  let ψ : Γ(X, V) →ₐ[Γ(S, U)] ResidueField R :=
    { αx₀.hom with
      commutes' := fun r ↦
        RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hcomm_cat) r }
  obtain ⟨φ, hφ⟩ := HenselianLocalRing.exists_algHom_of_algebra_of_smooth ψ
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hV.fromSpec, ?_, ?_⟩
  · rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e, ← Spec.map_comp_assoc]
    have hφ_cat : f.appLE U V e ≫ CommRingCat.ofHom φ.toRingHom = αg :=
      CommRingCat.hom_ext (RingHom.ext fun r ↦ φ.commutes r)
    rw [hφ_cat, hαg]
  · rw [← Spec.map_comp_assoc]
    have hres_cat :
        CommRingCat.ofHom φ.toRingHom ≫ CommRingCat.ofHom (IsLocalRing.residue R) = αx₀ :=
      CommRingCat.hom_ext (RingHom.ext fun a ↦ AlgHom.congr_fun hφ a)
    rw [hres_cat, hαx₀]

/-- **Smooth Henselian lifting along the smooth locus.** Let `f : X ⟶ S` be locally of finite
presentation, let `R` be a Henselian local ring, and let `g : Spec R ⟶ S` be a morphism of schemes.
If `x₀ : Spec (ResidueField R) ⟶ X` satisfies
`x₀ ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ g` and its unique underlying
point lies in `f.smoothLocus`, then there exists `x : Spec R ⟶ X` such that `x ≫ f = g` and
`Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ x = x₀`. -/
theorem Scheme.Hom.exists_lift_of_mem_smoothLocus {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] {R : Type u} [CommRing R] [HenselianLocalRing R]
    (g : Spec (.of R) ⟶ S) (x₀ : Spec (.of (ResidueField R)) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ g)
    (hsm : x₀ (closedPoint (ResidueField R)) ∈ f.smoothLocus) :
    ∃ x : Spec (.of R) ⟶ X,
      x ≫ f = g ∧ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ x = x₀ := by
  have hrange : Set.range x₀ ⊆ Set.range f.smoothLocus.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have hz : z = closedPoint (ResidueField R) := Subsingleton.elim _ _
    rwa [hz]
  let y₀ : Spec (.of (ResidueField R)) ⟶ f.smoothLocus.toScheme :=
    IsOpenImmersion.lift f.smoothLocus.ι x₀ hrange
  have hy₀_fac : y₀ ≫ f.smoothLocus.ι = x₀ := IsOpenImmersion.lift_fac f.smoothLocus.ι x₀ hrange
  have hy₀ :
      y₀ ≫ (f.smoothLocus.ι ≫ f) = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ g := by
    rw [← Category.assoc, hy₀_fac, hx₀]
  obtain ⟨y, hyf, hyres⟩ := Scheme.Hom.exists_lift_of_smooth (f.smoothLocus.ι ≫ f) g y₀ hy₀
  refine ⟨y ≫ f.smoothLocus.ι, ?_, ?_⟩
  · rwa [Category.assoc]
  · rw [← Category.assoc, hyres, hy₀_fac]

/-- If `f : X ⟶ S` is locally of finite presentation, `R` is a Henselian local ring,
`g : Spec R ⟶ S` is a scheme morphism, and `x₀ : Spec (ResidueField R) ⟶ X` satisfies
`x₀ ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ g` with
`x₀ (closedPoint (ResidueField R)) ∈ f.smoothLocus`, then `x₀` lifts to `x : Spec R ⟶ X` over `g`
sending `closedPoint R` to `x₀ (closedPoint (ResidueField R))`. -/
theorem Scheme.Hom.exists_lift_closedPoint_of_mem_smoothLocus {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] {R : Type u} [CommRing R] [HenselianLocalRing R]
    (g : Spec (.of R) ⟶ S) (x₀ : Spec (.of (ResidueField R)) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ g)
    (hsm : x₀ (closedPoint (ResidueField R)) ∈ f.smoothLocus) :
    ∃ x : Spec (.of R) ⟶ X,
      x ≫ f = g ∧ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ x = x₀ ∧
        x (closedPoint R) = x₀ (closedPoint (ResidueField R)) := by
  obtain ⟨x, hxf, hxres⟩ := Scheme.Hom.exists_lift_of_mem_smoothLocus f g x₀ hx₀ hsm
  exact ⟨x, hxf, hxres, Scheme.closedPoint_eq_of_SpecMap_residue_comp_eq hxres⟩

/-- **Surjectivity on relative points for smooth morphisms.** If `f : X ⟶ S` is smooth, `R` is a
Henselian local ring, and `g : Spec R ⟶ S` is any `S`-point, then precomposition with
`Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))` is surjective from `S`-morphisms
`Spec R ⟶ X` onto `S`-morphisms `Spec (IsLocalRing.ResidueField R) ⟶ X`. -/
theorem Scheme.Hom.surjective_comp_residue_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    {R : Type u} [CommRing R] [HenselianLocalRing R] (g : Spec (.of R) ⟶ S) :
    Function.Surjective
      (fun x : {x : Spec (.of R) ⟶ X // x ≫ f = g} ↦
        (⟨Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ x.1,
          by rw [Category.assoc, x.2]⟩ :
          {x₀ : Spec (.of (ResidueField R)) ⟶ X //
            x₀ ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ g})) := by
  rintro ⟨x₀, hx₀⟩
  obtain ⟨x, hxf, hxres⟩ := Scheme.Hom.exists_lift_of_smooth f g x₀ hx₀
  exact ⟨⟨x, hxf⟩, Subtype.ext hxres⟩

/-- Over a Henselian local ring `R`, if `f : X ⟶ Spec R` is locally of finite presentation and
admits a residue-field point landing in `f.smoothLocus`, then `f` admits a section `Spec R ⟶ X`. -/
theorem Scheme.Hom.exists_section_of_residueField_mem_smoothLocus {X : Scheme.{u}} {R : Type u}
    [CommRing R] [HenselianLocalRing R] (f : X ⟶ Spec (.of R)) [LocallyOfFinitePresentation f]
    (h : ∃ x₀ : Spec (.of (ResidueField R)) ⟶ X,
      x₀ ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ∧
        x₀ (closedPoint (ResidueField R)) ∈ f.smoothLocus) :
    ∃ s : Spec (.of R) ⟶ X, s ≫ f = 𝟙 (Spec (.of R)) := by
  obtain ⟨x₀, hx₀, hsm⟩ := h
  obtain ⟨s, hsf, -⟩ := Scheme.Hom.exists_lift_of_mem_smoothLocus f (𝟙 (Spec (.of R))) x₀
    (by rw [Category.comp_id]; exact hx₀) hsm
  exact ⟨s, hsf⟩

/-- **Residue-field section criterion for smooth schemes over a Henselian local ring.** For any
smooth morphism `f : X ⟶ Spec R` over a Henselian local ring `R`, a section `Spec R ⟶ X` exists if
and only if the special fiber possesses a `ResidueField R`-point over `Spec R`. -/
theorem Scheme.Hom.exists_section_iff_residueField_of_smooth {X : Scheme.{u}} {R : Type u}
    [CommRing R] [HenselianLocalRing R] (f : X ⟶ Spec (.of R)) [Smooth f] :
    (∃ s : Spec (.of R) ⟶ X, s ≫ f = 𝟙 (Spec (.of R))) ↔
      (∃ x₀ : Spec (.of (ResidueField R)) ⟶ X,
        x₀ ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) := by
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ s, ?_⟩,
    fun ⟨x₀, hx₀⟩ ↦ ?_⟩
  · rw [Category.assoc, hs, Category.comp_id]
  · obtain ⟨s, hsf, -⟩ := Scheme.Hom.exists_lift_of_smooth f (𝟙 (Spec (.of R))) x₀
      (by rw [Category.comp_id]; exact hx₀)
    exact ⟨s, hsf⟩

/-- **Lifting local morphisms through smooth points with unchanged residue field.** If
`f : X ⟶ S` is locally of finite presentation, `x ∈ f.smoothLocus` satisfies
`IsIso (f.residueFieldMap x)`, and `φ : 𝒪_{S, f x} ⟶ A` is a local homomorphism into a Henselian
local ring `A`, then `Spec.map φ ≫ S.fromSpecStalk (f x)` lifts along `f` to `s : Spec A ⟶ X`
sending `closedPoint A` to `x`. -/
theorem Scheme.Hom.exists_lift_of_mem_smoothLocus_of_isIso_residueFieldMap {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFinitePresentation f] (x : X) (hx : x ∈ f.smoothLocus)
    [IsIso (f.residueFieldMap x)] {A : Type u} [CommRing A] [HenselianLocalRing A]
    (φ : S.presheaf.stalk (f x) ⟶ .of A) [IsLocalHom φ.hom] :
    ∃ s : Spec (.of A) ⟶ X,
      s ≫ f = Spec.map φ ≫ S.fromSpecStalk (f x) ∧ s (closedPoint A) = x := by
  let ψ : S.presheaf.stalk (f x) ⟶ .of (ResidueField A) :=
    φ ≫ CommRingCat.ofHom (IsLocalRing.residue A)
  have : IsLocalHom ψ.hom :=
    inferInstanceAs (IsLocalHom ((IsLocalRing.residue A).comp φ.hom))
  let x₀ : Spec (.of (ResidueField A)) ⟶ X :=
    Spec.map (inv (f.residueFieldMap x) ≫ S.descResidueField ψ) ≫ X.fromSpecResidueField x
  have hx₀_pt : x₀ (closedPoint (ResidueField A)) = x :=
    Scheme.fromSpecResidueField_apply x _
  have hx₀_comp : x₀ ≫ f =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫ Spec.map φ ≫
        S.fromSpecStalk (f x) := by
    calc x₀ ≫ f
        = Spec.map (inv (f.residueFieldMap x) ≫ S.descResidueField ψ) ≫
            (X.fromSpecResidueField x ≫ f) := Category.assoc _ _ _
      _ = Spec.map (inv (f.residueFieldMap x) ≫ S.descResidueField ψ) ≫
            Spec.map (f.residueFieldMap x) ≫ S.fromSpecResidueField (f x) := by
          rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
      _ = Spec.map (S.descResidueField ψ) ≫ S.fromSpecResidueField (f x) := by
          rw [← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc]
      _ = Spec.map ψ ≫ S.fromSpecStalk (f x) :=
          S.descResidueField_fromSpecResidueField ψ
      _ = Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫ Spec.map φ ≫
            S.fromSpecStalk (f x) := by
          rw [Spec.map_comp_assoc]
  obtain ⟨s, hsf, hsres⟩ := Scheme.Hom.exists_lift_of_mem_smoothLocus f
    (Spec.map φ ≫ S.fromSpecStalk (f x)) x₀ hx₀_comp (hx₀_pt.symm ▸ hx)
  exact ⟨s, hsf, (Scheme.closedPoint_eq_of_SpecMap_residue_comp_eq hsres).trans hx₀_pt⟩

/-- **Smooth generalization of `Scheme.Hom.exists_lift_of_isIso_residueFieldMap`.** If `f : X ⟶ S`
is smooth, `x : X` satisfies `IsIso (f.residueFieldMap x)`, and `φ : 𝒪_{S, f x} ⟶ A` is a local
homomorphism into a Henselian local ring `A`, then `Spec.map φ ≫ S.fromSpecStalk (f x)` lifts along
`f` to `s : Spec A ⟶ X` sending `closedPoint A` to `x`. -/
theorem Scheme.Hom.exists_lift_of_smooth_of_isIso_residueFieldMap {X S : Scheme.{u}} (f : X ⟶ S)
    [Smooth f] (x : X) [IsIso (f.residueFieldMap x)] {A : Type u} [CommRing A]
    [HenselianLocalRing A] (φ : S.presheaf.stalk (f x) ⟶ .of A) [IsLocalHom φ.hom] :
    ∃ s : Spec (.of A) ⟶ X,
      s ≫ f = Spec.map φ ≫ S.fromSpecStalk (f x) ∧ s (closedPoint A) = x :=
  Scheme.Hom.exists_lift_of_mem_smoothLocus_of_isIso_residueFieldMap f x
    ((f.smoothLocus_eq_top).ge trivial) φ

/-- For `f : X ⟶ S` locally of finite presentation and `x ∈ f.smoothLocus` with
`IsIso (f.residueFieldMap x)`, the canonical henselization morphism
`S.fromSpecHenselization (f x) : Spec (S.henselization (f x)) ⟶ S` lifts along `f` through `x`. -/
theorem Scheme.Hom.exists_lift_fromSpecHenselization_of_mem_smoothLocus {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFinitePresentation f] (x : X) (hx : x ∈ f.smoothLocus)
    [IsIso (f.residueFieldMap x)] :
    ∃ s : Spec (S.henselization (f x)) ⟶ X,
      s ≫ f = S.fromSpecHenselization (f x) ∧
        s (closedPoint (S.henselization (f x))) = x := by
  rw [Scheme.fromSpecHenselization_def]
  exact Scheme.Hom.exists_lift_of_mem_smoothLocus_of_isIso_residueFieldMap f x hx
    (S.toHenselization (f x))

/-- For any smooth morphism `f : X ⟶ S` and `x : X` with `IsIso (f.residueFieldMap x)`, the
canonical henselization morphism `S.fromSpecHenselization (f x)` lifts along `f` to a morphism
`Spec (S.henselization (f x)) ⟶ X` sending the closed point to `x`. -/
theorem Scheme.Hom.exists_lift_fromSpecHenselization_of_smooth {X S : Scheme.{u}} (f : X ⟶ S)
    [Smooth f] (x : X) [IsIso (f.residueFieldMap x)] :
    ∃ s : Spec (S.henselization (f x)) ⟶ X,
      s ≫ f = S.fromSpecHenselization (f x) ∧
        s (closedPoint (S.henselization (f x))) = x :=
  Scheme.Hom.exists_lift_fromSpecHenselization_of_mem_smoothLocus f x
    ((f.smoothLocus_eq_top).ge trivial)

end SchemeLifting

end AlgebraicGeometry

/-! ### Positive Non-Uniqueness and Singular Sharpness Witnesses -/

namespace HenselianLocalRing

/-- Ring-theoretic singular non-lifting witness over the Henselian local domain `PowerSeries ℚ`:
the finitely presented algebra `(PowerSeries ℚ)[X] ⧸ (X² - t)` admits a residue-field homomorphism
over `PowerSeries ℚ` (`X ↦ 0`), yet admits no `PowerSeries ℚ`-algebra section into
`PowerSeries ℚ`. -/
theorem not_exists_algHom_quotient_X_sq_sub_powerSeries_rat :
    let A := ℚ⟦X⟧[X] ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C (PowerSeries.X : ℚ⟦X⟧)}
    Algebra.FinitePresentation ℚ⟦X⟧ A ∧
      Nonempty (A →ₐ[ℚ⟦X⟧] ResidueField ℚ⟦X⟧) ∧
      IsEmpty (A →ₐ[ℚ⟦X⟧] ℚ⟦X⟧) := by
  dsimp only
  set I : Ideal ℚ⟦X⟧[X] :=
    Ideal.span {Polynomial.X ^ 2 - Polynomial.C (PowerSeries.X : ℚ⟦X⟧)}
  have hfpA : Algebra.FinitePresentation ℚ⟦X⟧ (ℚ⟦X⟧[X] ⧸ I) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
  have hX_mem : (PowerSeries.X : ℚ⟦X⟧) ∈ maximalIdeal ℚ⟦X⟧ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  have hX_res : IsLocalRing.residue ℚ⟦X⟧ (PowerSeries.X : ℚ⟦X⟧) = 0 :=
    (residue_eq_zero_iff _).mpr hX_mem
  let ev₀ : ℚ⟦X⟧[X] →ₐ[ℚ⟦X⟧] ResidueField ℚ⟦X⟧ := Polynomial.aeval 0
  have hker : I ≤ RingHom.ker ev₀ := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [ev₀, ResidueField.algebraMap_eq, hX_res]
  refine ⟨hfpA, ⟨Ideal.Quotient.liftₐ I ev₀ fun _ hp ↦ hker hp⟩, ⟨fun φ ↦ ?_⟩⟩
  set g : ℚ⟦X⟧ := φ (Ideal.Quotient.mk I Polynomial.X)
  have hmk_zero :
      Ideal.Quotient.mk I (Polynomial.X ^ 2 - Polynomial.C (PowerSeries.X : ℚ⟦X⟧)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hg_sq : g ^ 2 = PowerSeries.X := by
    let ψR : ℚ⟦X⟧[X] →ₐ[ℚ⟦X⟧] ℚ⟦X⟧ := φ.comp (Ideal.Quotient.mkₐ ℚ⟦X⟧ I)
    have h0 : ψR (Polynomial.X ^ 2 - Polynomial.C (PowerSeries.X : ℚ⟦X⟧)) = 0 := by
      simp [ψR, hmk_zero]
    rw [map_sub, map_pow, ← Polynomial.algebraMap_eq, ψR.commutes] at h0
    exact sub_eq_zero.mp h0
  have hc0 : PowerSeries.constantCoeff g = 0 := by
    have h0 := congrArg PowerSeries.constantCoeff hg_sq
    rw [map_pow, PowerSeries.constantCoeff_X, sq_eq_zero_iff] at h0
    exact h0
  have hc1 := congrArg (PowerSeries.coeff 1) hg_sq
  rw [sq, PowerSeries.coeff_one_mul, hc0, mul_zero, add_zero,
    PowerSeries.coeff_one_X] at hc1
  exact zero_ne_one hc1

end HenselianLocalRing

namespace AlgebraicGeometry

universe u

section Witnesses

private theorem smooth_spec_polynomial (R : Type u) [CommRing R] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap R R[X]))) := by
  have hsm : Algebra.Smooth R R[X] := ⟨inferInstance, inferInstance⟩
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr hsm

/-- Over any Henselian local ring `R`, the affine line `Spec R[X] ⟶ Spec R` is smooth and lifts
every residue-field point `x₀ : Spec (ResidueField R) ⟶ Spec R[X]` to an injective
`maximalIdeal R`-indexed family of `R`-sections reducing to `x₀`. -/
theorem Scheme.exists_injective_maximalIdeal_sections_spec_polynomial {R : Type u} [CommRing R]
    [HenselianLocalRing R]
    (x₀ : Spec (.of (ResidueField R)) ⟶ Spec (.of R[X]))
    (hx₀ : x₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap R R[X])) =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap R R[X]))) ∧
      ∃ ι : maximalIdeal R →
          {s : Spec (.of R) ⟶ Spec (.of R[X]) //
            s ≫ Spec.map (CommRingCat.ofHom (algebraMap R R[X])) = 𝟙 (Spec (.of R)) ∧
              Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ s = x₀},
        Function.Injective ι := by
  have hsm := smooth_spec_polynomial R
  obtain ⟨sBase, hsBase_sec, hsBase_res⟩ :=
    Scheme.Hom.exists_lift_of_smooth (Spec.map (CommRingCat.ofHom (algebraMap R R[X])))
      (𝟙 (Spec (.of R))) x₀ (by rw [Category.comp_id]; exact hx₀)
  obtain ⟨φBase, rfl⟩ := Spec.map_surjective sBase
  have hφBase_alg : CommRingCat.ofHom (algebraMap R R[X]) ≫ φBase = 𝟙 (CommRingCat.of R) :=
    Spec.map_injective (by rw [Spec.map_comp, hsBase_sec, Spec.map_id])
  set a₀ : R := φBase.hom Polynomial.X
  refine ⟨hsm, ⟨fun m ↦ ⟨Spec.map (CommRingCat.ofHom (Polynomial.aeval (a₀ + m.1)).toRingHom),
    ?_, ?_⟩, fun m₁ m₂ hm ↦ ?_⟩⟩
  · rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext fun r ↦ (Polynomial.aeval (a₀ + m.1)).commutes r))
  · rw [← hsBase_res, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    have hBaseAlg : φBase.hom = (Polynomial.aeval a₀).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro r
        calc φBase.hom (Polynomial.C r)
            = (CommRingCat.ofHom (algebraMap R R[X]) ≫ φBase).hom r := by
                rw [← Polynomial.algebraMap_eq, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
                  RingHom.comp_apply]
          _ = r := by rw [hφBase_alg]; rfl
          _ = (Polynomial.aeval a₀).toRingHom (Polynomial.C r) := by simp
      · simp [a₀]
    refine RingHom.ext fun p ↦ ?_
    change IsLocalRing.residue R ((Polynomial.aeval (a₀ + m.1)) p) =
      IsLocalRing.residue R (φBase.hom p)
    rw [hBaseAlg]
    have hm0 : IsLocalRing.residue R m.1 = 0 := (residue_eq_zero_iff _).mpr m.2
    have haeval :
        (Algebra.ofId R (ResidueField R)).comp (Polynomial.aeval (a₀ + m.1)) =
          (Algebra.ofId R (ResidueField R)).comp (Polynomial.aeval a₀) := by
      apply Polynomial.algHom_ext
      simp [ResidueField.algebraMap_eq, hm0]
    exact AlgHom.congr_fun haeval p
  · have hSpec := congrArg Subtype.val hm
    dsimp only at hSpec
    have hhom := CommRingCat.hom_ext_iff.mp (Spec.map_injective hSpec)
    have hX := RingHom.congr_fun hhom Polynomial.X
    simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.aeval_X] at hX
    exact Subtype.ext (add_left_cancel hX)

/-- **Positive smooth non-uniqueness witness over `PowerSeries ℚ`.** The affine line
`Spec (PowerSeries ℚ)[X] ⟶ Spec (PowerSeries ℚ)` is smooth, and the two distinct sections induced
by `X ↦ 0` and `X ↦ t` (`PowerSeries.X`) reduce to the exact same residue-field point over
`Spec (PowerSeries ℚ)`. -/
theorem Scheme.exists_ne_sections_spec_polynomial_powerSeries_rat :
    let f : Spec (.of ℚ⟦X⟧[X]) ⟶ Spec (.of ℚ⟦X⟧) :=
      Spec.map (CommRingCat.ofHom (algebraMap ℚ⟦X⟧ ℚ⟦X⟧[X]))
    Smooth f ∧
      ∃ s₀ s₁ : Spec (.of ℚ⟦X⟧) ⟶ Spec (.of ℚ⟦X⟧[X]),
        s₀ ≠ s₁ ∧ s₀ ≫ f = 𝟙 (Spec (.of ℚ⟦X⟧)) ∧ s₁ ≫ f = 𝟙 (Spec (.of ℚ⟦X⟧)) ∧
          Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℚ⟦X⟧)) ≫ s₀ =
            Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℚ⟦X⟧)) ≫ s₁ := by
  intro f
  let s₀ : Spec (.of ℚ⟦X⟧) ⟶ Spec (.of ℚ⟦X⟧[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : ℚ⟦X⟧)).toRingHom)
  let s₁ : Spec (.of ℚ⟦X⟧) ⟶ Spec (.of ℚ⟦X⟧[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (PowerSeries.X : ℚ⟦X⟧)).toRingHom)
  have hX_mem : (PowerSeries.X : ℚ⟦X⟧) ∈ maximalIdeal ℚ⟦X⟧ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  have hX_res : IsLocalRing.residue ℚ⟦X⟧ (PowerSeries.X : ℚ⟦X⟧) = 0 :=
    (residue_eq_zero_iff _).mpr hX_mem
  refine ⟨smooth_spec_polynomial ℚ⟦X⟧, s₀, s₁, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hhom := CommRingCat.hom_ext_iff.mp (Spec.map_injective heq)
    have hX := RingHom.congr_fun hhom Polynomial.X
    simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.aeval_X] at hX
    have hc1 := congrArg (PowerSeries.coeff 1) hX
    rw [map_zero, PowerSeries.coeff_one_X] at hc1
    exact zero_ne_one hc1
  · rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext fun r ↦ (Polynomial.aeval (0 : ℚ⟦X⟧)).commutes r))
  · rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map
      (CommRingCat.hom_ext
        (RingHom.ext fun r ↦ (Polynomial.aeval (PowerSeries.X : ℚ⟦X⟧)).commutes r))
  · rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    have haeval :
        (Algebra.ofId ℚ⟦X⟧ (ResidueField ℚ⟦X⟧)).comp (Polynomial.aeval (0 : ℚ⟦X⟧)) =
          (Algebra.ofId ℚ⟦X⟧ (ResidueField ℚ⟦X⟧)).comp
            (Polynomial.aeval (PowerSeries.X : ℚ⟦X⟧)) := by
      apply Polynomial.algHom_ext
      simp [ResidueField.algebraMap_eq, hX_res]
    exact RingHom.ext fun p ↦ AlgHom.congr_fun haeval p

/-- Over `PowerSeries ℚ`, every residue-field point of `Spec (PowerSeries ℚ)[X]` over
`Spec (PowerSeries ℚ)` lifts to infinitely many distinct `PowerSeries ℚ`-sections. -/
theorem Scheme.infinite_sections_over_residuePoint_spec_polynomial_powerSeries_rat
    (x₀ : Spec (.of (ResidueField ℚ⟦X⟧)) ⟶ Spec (.of ℚ⟦X⟧[X]))
    (hx₀ : x₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ⟦X⟧ ℚ⟦X⟧[X])) =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℚ⟦X⟧))) :
    Infinite {s : Spec (.of ℚ⟦X⟧) ⟶ Spec (.of ℚ⟦X⟧[X]) //
      s ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ⟦X⟧ ℚ⟦X⟧[X])) = 𝟙 (Spec (.of ℚ⟦X⟧)) ∧
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℚ⟦X⟧)) ≫ s = x₀} := by
  obtain ⟨-, ι, hι⟩ := Scheme.exists_injective_maximalIdeal_sections_spec_polynomial x₀ hx₀
  have hX_mem : (PowerSeries.X : ℚ⟦X⟧) ∈ maximalIdeal ℚ⟦X⟧ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  have hinf_max : Infinite (maximalIdeal ℚ⟦X⟧) := by
    refine Infinite.of_injective
      (fun q : ℚ ↦ ⟨PowerSeries.C q * PowerSeries.X, Ideal.mul_mem_left _ _ hX_mem⟩)
      fun q₁ q₂ hq ↦ ?_
    have hc1 := congrArg (PowerSeries.coeff 1 ∘ Subtype.val) hq
    simpa [PowerSeries.coeff_one_mul, PowerSeries.coeff_one_X] using hc1
  exact Infinite.of_injective ι hι

/-- **Negative singular sharpness witness over `PowerSeries ℚ`.** For the finitely presented
ramified double cover `A = (PowerSeries ℚ)[X] ⧸ (X² - t)` over the complete Henselian local domain
`PowerSeries ℚ`, the structure morphism `Spec A ⟶ Spec (PowerSeries ℚ)` is locally of finite
presentation and admits a residue-field point over `Spec (PowerSeries ℚ)`, yet admits zero sections
`Spec (PowerSeries ℚ) ⟶ Spec A`. -/
theorem Scheme.not_exists_section_quotient_X_sq_sub_powerSeries_rat :
    let A := ℚ⟦X⟧[X] ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C (PowerSeries.X : ℚ⟦X⟧)}
    let f : Spec (.of A) ⟶ Spec (.of ℚ⟦X⟧) :=
      Spec.map (CommRingCat.ofHom (algebraMap ℚ⟦X⟧ A))
    LocallyOfFinitePresentation f ∧
      (∃ x₀ : Spec (.of (ResidueField ℚ⟦X⟧)) ⟶ Spec (.of A),
        x₀ ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℚ⟦X⟧))) ∧
      ¬ ∃ s : Spec (.of ℚ⟦X⟧) ⟶ Spec (.of A), s ≫ f = 𝟙 (Spec (.of ℚ⟦X⟧)) := by
  intro A f
  obtain ⟨hfpA, ⟨ψ⟩, hEmpty⟩ :=
    HenselianLocalRing.not_exists_algHom_quotient_X_sq_sub_powerSeries_rat
  have hlfp : LocallyOfFinitePresentation f := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.mpr hfpA
  refine ⟨hlfp, ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom), ?_⟩, ?_⟩
  · rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ψ.commutes r))
  · rintro ⟨s, hs⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    have hcomp : CommRingCat.ofHom (algebraMap ℚ⟦X⟧ A) ≫ φ = 𝟙 (CommRingCat.of ℚ⟦X⟧) :=
      Spec.map_injective (by rw [Spec.map_comp, hs, Spec.map_id])
    exact hEmpty.false
      { φ.hom with
        commutes' := fun r ↦
          RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hcomp) r }

/-- **Smoothness is essential for Henselian lifting on schemes.** There exist a Henselian local
domain `R` and a finitely presented `R`-algebra `A` such that `Spec A ⟶ Spec R` is locally of
finite presentation and possesses a `ResidueField R`-rational point over `Spec R`, yet possesses no
`R`-section `Spec R ⟶ Spec A`. -/
theorem Scheme.exists_henselian_domain_finitePresentation_residuePoint_no_section :
    ∃ (R A : Type) (_ : CommRing R) (_ : IsDomain R) (_ : HenselianLocalRing R)
      (_ : CommRing A) (_ : Algebra R A),
      Algebra.FinitePresentation R A ∧
        LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R A))) ∧
        (∃ x₀ : Spec (.of (ResidueField R)) ⟶ Spec (.of A),
          x₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
            Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) ∧
        ¬ ∃ s : Spec (.of R) ⟶ Spec (.of A),
          s ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = 𝟙 (Spec (.of R)) := by
  let A := ℚ⟦X⟧[X] ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C (PowerSeries.X : ℚ⟦X⟧)}
  obtain ⟨hfpA, -, -⟩ :=
    HenselianLocalRing.not_exists_algHom_quotient_X_sq_sub_powerSeries_rat
  obtain ⟨hlfp, hx₀, hno⟩ := Scheme.not_exists_section_quotient_X_sq_sub_powerSeries_rat
  exact ⟨ℚ⟦X⟧, A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hfpA, hlfp, hx₀, hno⟩

end Witnesses

end AlgebraicGeometry
