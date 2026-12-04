module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularFiberIntegrality
public import TauCeti.AlgebraicGeometry.Curves.Smooth
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.RationalPoint.IdealSheaf
public import TauCeti.AlgebraicGeometry.SpecialFiber.LinearEquivalence
public import TauCeti.AlgebraicGeometry.SpecialFiber.Picard
public import TauCeti.AlgebraicGeometry.SpecialFiber.Reduced
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.Connected.Basic
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Smooth Curve Structure and DVR Picard Specialization for `X₁(L)`

Using the smooth proper `ℤ_{(ℓ)}`-model `X1Model L ℓ h4 hℓL` and its geometric fiber integrality in
characteristic `ℓ` (`ModularFiberIntegrality`), this module establishes:

1. **Base-change functoriality and curve geometry of `X₁(L)`**:
   - `x1FiberBaseChange` and `isPullback_x1FiberBaseChange` for any tower `ℤ_{(ℓ)} → R → S`.
   - `isIntegral_x1Fiber_of_flat_local` (covering every field of characteristic `0` and every DVR
     flat over `ℤ_{(ℓ)}`).
   - Explicit `K`-algebra isomorphism `x1FiberFunctionFieldEquiv : (X₁(L)_K).functionField ≃ₐ[K]
     Y1FunctionField K L`.
   - `smoothOfRelativeDimension_x1Model` and `smoothOfRelativeDimension_x1Fiber`, proving that
     `X₁(L) ⟶ Spec ℤ_{(ℓ)}` (and every base change) is smooth of relative dimension `1`, hence
     every integral fiber `X₁(L)_K` is a smooth proper curve (`IsCurveOver K`, `coheight ≤ 1`,
     discrete valuation stalks) and every flat DVR base change `X₁(L)_V` is regular Noetherian of
     dimension at most `2` (`coheight ≤ 2`).
2. **DVR Picard specialization `Pic(X_V) ≃* Pic(X_K)` and `sp_V : Pic(X_K) →* Pic(X_k)`**:
   - Because the special fiber `X₁(L)_k` is smooth and integral (in particular irreducible and
     reduced), generic-fiber Picard excision (`SpecialFiber/Picard`, `SpecialFiber/Reduced`,
     `SpecialFiber/LinearEquivalence`) yields an isomorphism
     `picardGenericFiberMulEquiv : LineBundleClass (X₁(L)_V) ≃* LineBundleClass (X₁(L)_K)`.
   - Composing its inverse with pullback to the special fiber yields the specialization homomorphism
     `picardSpecializationHom : LineBundleClass (X₁(L)_K) →* LineBundleClass (X₁(L)_k)`.
   - For any section `s : Spec V ⟶ X₁(L)_V`, `picardSpecializationHom_section` proves that
     `sp_V([𝒪_{X_K}(s_K)]) = [𝒪_{X_k}(s_k)]` via relative effective Cartier base change of sections,
     and `pullback_toLineBundleClass_ofPoint` gives the analogous base change along any field
     extension `K → Ω`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite Order
open IsLocalRing TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularJLine
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinitySmooth
open PaperLib.GaloisRepresentation.ModularNewform.ModularProperModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularFiberIntegrality

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurvePicard

/-! ### 1. Base-Change Functoriality, Integrality, and Smooth Relative Dimension `1` -/

section BaseChangeAndGeometry

variable (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
  [IsDomain (Y1CoordRing ℚ L)]

/-- Canonical base-change morphism `X₁(L)_S ⟶ X₁(L)_R` for a tower `ℤ_{(ℓ)} → R → S`. -/
noncomputable def x1FiberBaseChange (R S : Type) [CommRing R] [CommRing S]
    [Algebra (ZLocAt ℓ) R] [Algebra (ZLocAt ℓ) S] [Algebra R S]
    [IsScalarTower (ZLocAt ℓ) R S] :
    X1Fiber L ℓ h4 hℓL S ⟶ X1Fiber L ℓ h4 hℓL R :=
  (isPullback_x1Fiber L ℓ h4 hℓL R).lift (x1FiberFst L ℓ h4 hℓL S)
    ((X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (by
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hcomp : (algebraMap R S).comp (algebraMap (ZLocAt ℓ) R) = algebraMap (ZLocAt ℓ) S := by
        ext r; exact (IsScalarTower.algebraMap_apply (ZLocAt ℓ) R S r).symm
      rw [hcomp]
      exact (isPullback_x1Fiber L ℓ h4 hℓL S).w)

@[reassoc (attr := simp)]
theorem x1FiberBaseChange_comp_fst (R S : Type) [CommRing R] [CommRing S]
    [Algebra (ZLocAt ℓ) R] [Algebra (ZLocAt ℓ) S] [Algebra R S]
    [IsScalarTower (ZLocAt ℓ) R S] :
    x1FiberBaseChange L ℓ h4 hℓL R S ≫ x1FiberFst L ℓ h4 hℓL R = x1FiberFst L ℓ h4 hℓL S :=
  IsPullback.lift_fst _ _ _ _

@[reassoc]
theorem x1FiberBaseChange_comp_over (R S : Type) [CommRing R] [CommRing S]
    [Algebra (ZLocAt ℓ) R] [Algebra (ZLocAt ℓ) S] [Algebra R S]
    [IsScalarTower (ZLocAt ℓ) R S] :
    x1FiberBaseChange L ℓ h4 hℓL R S ≫ (X1Fiber L ℓ h4 hℓL R ↘ Spec (.of R)) =
      (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) :=
  IsPullback.lift_snd _ _ _ _

/-- The base-change square relating `X₁(L)_S` and `X₁(L)_R` is a pullback square. -/
theorem isPullback_x1FiberBaseChange (R S : Type) [CommRing R] [CommRing S]
    [Algebra (ZLocAt ℓ) R] [Algebra (ZLocAt ℓ) S] [Algebra R S]
    [IsScalarTower (ZLocAt ℓ) R S] :
    IsPullback (x1FiberBaseChange L ℓ h4 hℓL R S) (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S))
      (X1Fiber L ℓ h4 hℓL R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  refine IsPullback.of_right ?_ (x1FiberBaseChange_comp_over L ℓ h4 hℓL R S)
    (isPullback_x1Fiber L ℓ h4 hℓL R)
  have hcomp : Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) R)) =
      Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) S)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; ext r
    exact (IsScalarTower.algebraMap_apply (ZLocAt ℓ) R S r).symm
  rw [x1FiberBaseChange_comp_fst, hcomp]
  exact isPullback_x1Fiber L ℓ h4 hℓL S

/-- Base change of `X₁(L)` is functorial in towers `ℤ_{(ℓ)} → R → S → T`. -/
theorem x1FiberBaseChange_comp (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
    [Algebra (ZLocAt ℓ) R] [Algebra (ZLocAt ℓ) S] [Algebra (ZLocAt ℓ) T]
    [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower (ZLocAt ℓ) R S] [IsScalarTower (ZLocAt ℓ) S T]
    [IsScalarTower (ZLocAt ℓ) R T] [IsScalarTower R S T] :
    x1FiberBaseChange L ℓ h4 hℓL S T ≫ x1FiberBaseChange L ℓ h4 hℓL R S =
      x1FiberBaseChange L ℓ h4 hℓL R T := by
  refine (isPullback_x1Fiber L ℓ h4 hℓL R).hom_ext ?_ ?_
  · rw [Category.assoc, x1FiberBaseChange_comp_fst, x1FiberBaseChange_comp_fst,
      x1FiberBaseChange_comp_fst]
  · rw [Category.assoc, x1FiberBaseChange_comp_over, x1FiberBaseChange_comp_over_assoc,
      x1FiberBaseChange_comp_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; apply CommRingCat.hom_ext; ext r
    exact (IsScalarTower.algebraMap_apply R S T r).symm

/-- Every fiber `X₁(L)_S` over a Noetherian `ℤ_{(ℓ)}`-algebra `S` is a Noetherian scheme. -/
private theorem isNoetherian_x1Fiber_aux (S : Type) [CommRing S] [IsNoetherianRing S]
    [Algebra (ZLocAt ℓ) S] :
    IsNoetherian (X1Fiber L ℓ h4 hℓL S) := by
  have : IsLocallyNoetherian (Spec (.of S)) := isLocallyNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian (X1Fiber L ℓ h4 hℓL S) :=
    LocallyOfFiniteType.isLocallyNoetherian (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S))
  have : CompactSpace (X1Fiber L ℓ h4 hℓL S) :=
    (quasiCompact_iff_compactSpace (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S))).mp inferInstance
  exact {}

instance isNoetherian_x1Fiber (S : Type) [CommRing S] [IsNoetherianRing S]
    [Algebra (ZLocAt ℓ) S] :
    IsNoetherian (X1Fiber L ℓ h4 hℓL S) :=
  isNoetherian_x1Fiber_aux L ℓ h4 hℓL S

/-- For any regular local ring `R` flat over `ℤ_{(ℓ)}` (in particular, any field of characteristic
`0` or any DVR flat over `ℤ_{(ℓ)}`), `X₁(L)_R` is integral with `Γ(X₁(L)_R, 𝒪) ≃ R`. -/
theorem isIntegral_x1Fiber_of_flat_local (R : Type) [CommRing R] [IsLocalRing R]
    [IsRegularRing R] [Algebra (ZLocAt ℓ) R] [Module.Flat (ZLocAt ℓ) R] :
    IsIntegral (X1Fiber L ℓ h4 hℓL R) := by
  have hΓ : Function.Bijective (baseRingToGlobalSections R (X1Fiber L ℓ h4 hℓL R)) :=
    baseRingToGlobalSections_bijective_of_flat_baseChange (isPullback_x1Fiber L ℓ h4 hℓL R)
      (baseRingToGlobalSections_bijective_x1Model L ℓ h4 hℓL)
  let eΓ : R ≃+* Γ(X1Fiber L ℓ h4 hℓL R, ⊤) :=
    RingEquiv.ofBijective (baseRingToGlobalSections R (X1Fiber L ℓ h4 hℓL R)) hΓ
  have : Nontrivial Γ(X1Fiber L ℓ h4 hℓL R, ⊤) := eΓ.injective.nontrivial
  have : IsLocalRing Γ(X1Fiber L ℓ h4 hℓL R, ⊤) :=
    IsLocalRing.of_surjective' eΓ.toRingHom eΓ.surjective
  have : ConnectedSpace (X1Fiber L ℓ h4 hℓL R) := Scheme.connectedSpace_of_isLocalRing_Γ _
  have : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of R)) := inferInstance
  have : TauCeti.AlgebraicGeometry.IsRegular (X1Fiber L ℓ h4 hℓL R) :=
    TauCeti.AlgebraicGeometry.IsRegular.of_smooth (X1Fiber L ℓ h4 hℓL R ↘ Spec (.of R))
  exact isIntegral_of_connected_of_isRegularLocalRing_stalk _

/-- Any field `K` of characteristic `0` has a canonical flat `ℤ_{(ℓ)}`-algebra structure via
`ℤ_{(ℓ)} → ℚ → K`. -/
noncomputable def zLocAtToCharZero (K : Type) [Field K] [CharZero K] : ZLocAt ℓ →+* K :=
  (algebraMap ℚ K).comp (algebraMap (ZLocAt ℓ) ℚ)

theorem flat_zLocAtToCharZero (K : Type) [Field K] [CharZero K]
    [Algebra (ZLocAt ℓ) K] (hAlg : algebraMap (ZLocAt ℓ) K = zLocAtToCharZero ℓ K) :
    Module.Flat (ZLocAt ℓ) K := by
  have hinj : Function.Injective (algebraMap (ZLocAt ℓ) K) := by
    rw [hAlg]
    exact (algebraMap ℚ K).injective.comp (IsFractionRing.injective (ZLocAt ℓ) ℚ)
  have : Module.IsTorsionFree (ZLocAt ℓ) K :=
    Module.IsTorsionFree.of_smul_eq_zero fun {r b} hrb ↦ by
      rw [Algebra.smul_def, mul_eq_zero] at hrb
      exact hrb.imp (fun hr ↦ hinj (hr.trans (map_zero _).symm)) id
  exact inferInstance

/-- For every field `K` of characteristic `0`, `X₁(L)_K` is integral. -/
theorem isIntegral_x1Fiber_of_charZero (K : Type) [Field K] [CharZero K]
    [Algebra (ZLocAt ℓ) K] (hAlg : algebraMap (ZLocAt ℓ) K = zLocAtToCharZero ℓ K) :
    IsIntegral (X1Fiber L ℓ h4 hℓL K) := by
  have : Module.Flat (ZLocAt ℓ) K := flat_zLocAtToCharZero ℓ K hAlg
  exact isIntegral_x1Fiber_of_flat_local L ℓ h4 hℓL K

include h4 in
/-- For every field `K` of characteristic `0` and `4 ≤ L`, `Y1CoordRing K L` is an integral domain
(using an auxiliary prime `ℓ ∤ L`). -/
theorem isDomain_y1CoordRing_of_charZero (K : Type) [Field K] [CharZero K] :
    IsDomain (Y1CoordRing K L) := by
  obtain ⟨ℓ', hℓ'gt, hℓ'p⟩ := Nat.exists_infinite_primes (L + 1)
  have : Fact ℓ'.Prime := ⟨hℓ'p⟩
  have hℓ'L : ¬ ℓ' ∣ L := fun hdvd ↦ by
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hdvd
    omega
  let : Algebra (ZLocAt ℓ') K := (zLocAtToCharZero ℓ' K).toAlgebra
  have : IsIntegral (X1Fiber L ℓ' h4 hℓ'L K) := isIntegral_x1Fiber_of_charZero L ℓ' h4 hℓ'L K rfl
  have hLK : IsUnit (L : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hNontriv : Nontrivial (Y1CoordRing K L) := (injective_y1JAlgHom K L h4 hLK).nontrivial
  have : Nonempty (Spec (.of (Y1CoordRing K L))) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr hNontriv
  have : IsIntegral (Spec (.of (Y1CoordRing K L))) :=
    isIntegral_of_isOpenImmersion (x1FiberAffineChart L ℓ' h4 hℓ'L K)
  exact (affine_isIntegral_iff (.of (Y1CoordRing K L))).mp inferInstance

/-- Canonical `K`-algebra isomorphism between the scheme-theoretic function field of `X₁(L)_K` and
`Y1FunctionField K L = FractionRing (Y1CoordRing K L)`. -/
noncomputable def x1FiberFunctionFieldEquiv (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)] :
    (X1Fiber L ℓ h4 hℓL K).functionField ≃ₐ[K] ModularCurveReduction.Y1FunctionField K L :=
  Classical.choice <|
    (x1FiberAffineChart L ℓ h4 hℓL K).nonempty_functionField_algEquiv_of_isOpenImmersion
      (x1FiberAffineChart_over L ℓ h4 hℓL K) (ModularCurveReduction.Y1FunctionField K L)

/-- The canonical affine-chart ring isomorphism `Γ(X₁(L)_K, im(Y₁(L)_K)) ≃+* Y1CoordRing K L`. -/
noncomputable def x1FiberAffineSectionsEquiv (K : Type) [Field K] [Algebra (ZLocAt ℓ) K] :
    Γ(X1Fiber L ℓ h4 hℓL K, x1FiberAffineChart L ℓ h4 hℓL K ''ᵁ ⊤) ≃+* Y1CoordRing K L :=
  (((x1FiberAffineChart L ℓ h4 hℓL K).appIso ⊤) ≪≫
    Scheme.ΓSpecIso (.of (Y1CoordRing K L))).commRingCatIsoToRingEquiv

theorem x1FiberAffineSectionsEquiv_apply (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    (s : Γ(X1Fiber L ℓ h4 hℓL K, x1FiberAffineChart L ℓ h4 hℓL K ''ᵁ ⊤)) :
    x1FiberAffineSectionsEquiv L ℓ h4 hℓL K s =
      (((x1FiberAffineChart L ℓ h4 hℓL K).appIso ⊤).hom ≫
        (Scheme.ΓSpecIso (.of (Y1CoordRing K L))).hom).hom s := by
  rfl

/-- Explicit `K`-algebra isomorphism `(X₁(L)_K).functionField ≃ₐ[K] Y1FunctionField K L` induced by
`x1FiberAffineSectionsEquiv`, with explicit formula on elements of `Y1CoordRing K L`. -/
noncomputable def x1FiberFunctionFieldEquivExplicit (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)] :
    (X1Fiber L ℓ h4 hℓL K).functionField ≃ₐ[K] ModularCurveReduction.Y1FunctionField K L := by
  let ι := x1FiberAffineChart L ℓ h4 hℓL K
  let XK := X1Fiber L ℓ h4 hℓL K
  have hV : IsAffineOpen (ι ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion ι
  have : Nonempty (ι ''ᵁ ⊤) := ⟨⟨ι (Classical.arbitrary _), ⟨_, trivial, rfl⟩⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen XK _ hV
  let θ := x1FiberAffineSectionsEquiv L ℓ h4 hℓL K
  refine AlgEquiv.ofRingEquiv (f := IsFractionRing.ringEquivOfRingEquiv θ) fun c ↦ ?_
  have hθ (r : Γ(Spec (.of K), ⊤)) : θ ((XK ↘ Spec (.of K)).appLE ⊤ (ι ''ᵁ ⊤) le_top r) =
      algebraMap K (Y1CoordRing K L) ((Scheme.ΓSpecIso (.of K)).hom r) := by
    suffices hs : (XK ↘ Spec (.of K)).appLE ⊤ (ι ''ᵁ ⊤) le_top ≫ (ι.appIso ⊤).hom ≫
        (Scheme.ΓSpecIso _).hom =
        (Scheme.ΓSpecIso (.of K)).hom ≫ CommRingCat.ofHom (algebraMap K (Y1CoordRing K L)) from
      congr($hs r)
    rw [← cancel_epi (Scheme.ΓSpecIso (.of K)).inv, Iso.inv_hom_id_assoc, Scheme.Hom.appIso_hom',
      reassoc_of% Scheme.Hom.appLE_comp_appLE ι (XK ↘ Spec (.of K)) ⊤ (ι ''ᵁ ⊤) ⊤ le_top
        (Scheme.Hom.preimage_image_eq _ _).ge]
    have hι : ι ≫ (XK ↘ Spec (.of K)) =
        Spec.map (CommRingCat.ofHom (algebraMap K (Y1CoordRing K L))) :=
      x1FiberAffineChart_over L ℓ h4 hℓL K
    have hle : ∀ (pf : ⊤ ≤ (ι ≫ XK ↘ Spec (.of K)) ⁻¹ᵁ ⊤),
        (Scheme.ΓSpecIso (.of K)).inv ≫ (ι ≫ XK ↘ Spec (.of K)).appLE ⊤ ⊤ pf ≫
          (Scheme.ΓSpecIso (.of (Y1CoordRing K L))).hom =
        CommRingCat.ofHom (algebraMap K (Y1CoordRing K L)) := by
      rw [hι]
      intro pf
      rw [show Scheme.Hom.appLE _ ⊤ ⊤ pf = Scheme.Hom.appTop _ from Scheme.Hom.appLE_eq_app _,
        Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact hle _
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_eq_comp_appLE K _ (ι ''ᵁ ⊤), RingHom.comp_apply]
  refine (IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _).trans ?_
  rw [CommRingCat.hom_comp, RingHom.comp_apply, hθ, Iso.inv_hom_id_apply,
    ← IsScalarTower.algebraMap_apply]

/-- The image of `Y₁(L)_K` in `X₁(L)_K` is nonempty whenever `Y1CoordRing K L` is a domain. -/
instance nonempty_image_x1FiberAffineChart (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    [IsDomain (Y1CoordRing K L)] :
    Nonempty (x1FiberAffineChart L ℓ h4 hℓL K ''ᵁ ⊤) :=
  ⟨⟨x1FiberAffineChart L ℓ h4 hℓL K (Classical.arbitrary _), ⟨_, trivial, rfl⟩⟩⟩

/-- `x1FiberFunctionFieldEquivExplicit` sends the germ of a section `s` over `im(Y₁(L)_K)` to the
image of `x1FiberAffineSectionsEquiv s` in `Y1FunctionField K L`. -/
theorem x1FiberFunctionFieldEquivExplicit_germ (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    (s : Γ(X1Fiber L ℓ h4 hℓL K, x1FiberAffineChart L ℓ h4 hℓL K ''ᵁ ⊤)) :
    x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K
        ((X1Fiber L ℓ h4 hℓL K).germToFunctionField _ s) =
      algebraMap (Y1CoordRing K L) (ModularCurveReduction.Y1FunctionField K L)
        (x1FiberAffineSectionsEquiv L ℓ h4 hℓL K s) := by
  let ι := x1FiberAffineChart L ℓ h4 hℓL K
  let XK := X1Fiber L ℓ h4 hℓL K
  have hV : IsAffineOpen (ι ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion ι
  have := functionField_isFractionRing_of_isAffineOpen XK _ hV
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (x1FiberAffineSectionsEquiv L ℓ h4 hℓL K) s

/-- Transport `TauCeti.IsFunctionField` along a `K`-algebra equivalence. -/
theorem isFunctionField_of_algEquiv {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (hF : TauCeti.IsFunctionField K F) (e : F ≃ₐ[K] E) :
    TauCeti.IsFunctionField K E := by
  let : Algebra F E := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K E c = e (algebraMap K F c)
    exact (e.commutes c).symm
  have : FiniteDimensional F E :=
    Module.Finite.of_surjective
      ({ toFun := e, map_add' := map_add e, map_smul' := fun r x ↦ by
          change e (r * x) = e r * e x; exact map_mul e r x } : F →ₗ[F] E)
      e.surjective
  exact hF.finite_extension

/-- **Smoothness of relative dimension `1`**: `X₁(L)_{ℤ_{(ℓ)}} ⟶ Spec ℤ_{(ℓ)}` is smooth of
relative dimension `1`. -/
private theorem smoothOfRelativeDimension_x1Model_aux :
    SmoothOfRelativeDimension 1 (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) := by
  let toBase := X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))
  -- Generic fiber `X_ℚ` and special fiber `X_{ZMod ℓ}` both have `PureRelativeDimension 1`.
  have hgen : PureRelativeDimension 1 (genericFiber (ZLocAt ℓ) ℚ toBase).hom := by
    have : IsIntegral (X1Fiber L ℓ h4 hℓL ℚ) := isIntegral_x1Fiber_of_charZero L ℓ h4 hℓL ℚ (by
      ext r; simp [zLocAtToCharZero])
    have hF_rat : TauCeti.IsFunctionField ℚ (ModularCurveReduction.Y1FunctionField ℚ L) :=
      isFunctionField_y1FunctionField_of_isDomain ℚ L h4
        (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L)))
    have hF_X : TauCeti.IsFunctionField ℚ (X1Fiber L ℓ h4 hℓL ℚ).functionField :=
      isFunctionField_of_algEquiv hF_rat (x1FiberFunctionFieldEquiv L ℓ h4 hℓL ℚ).symm
    have : SmoothOfRelativeDimension 1 (X1Fiber L ℓ h4 hℓL ℚ ↘ Spec (.of ℚ)) :=
      smoothOfRelativeDimension_one_of_isFunctionField hF_X
    have : PureRelativeDimension 1 (X1Fiber L ℓ h4 hℓL ℚ ↘ Spec (.of ℚ)) := inferInstance
    let isoG : X1Fiber L ℓ h4 hℓL ℚ ≅ (genericFiber (ZLocAt ℓ) ℚ toBase).left :=
      (isPullback_x1Fiber L ℓ h4 hℓL ℚ).isoPullback
    have hcomm : isoG.hom ≫ (genericFiber (ZLocAt ℓ) ℚ toBase).hom =
        X1Fiber L ℓ h4 hℓL ℚ ↘ Spec (.of ℚ) :=
      (isPullback_x1Fiber L ℓ h4 hℓL ℚ).isoPullback_hom_snd
    rw [← hcomm] at this
    exact (MorphismProperty.cancel_left_of_respectsIso (@PureRelativeDimension 1)
      isoG.hom (genericFiber (ZLocAt ℓ) ℚ toBase).hom).mp this
  have hspec : PureRelativeDimension 1 (specialFiber (ZLocAt ℓ) toBase).hom := by
    let : Algebra (ZLocAt ℓ) (ZMod ℓ) := (zLocAtToZMod ℓ).toAlgebra
    have hAlgZMod : algebraMap (ZLocAt ℓ) (ZMod ℓ) = zLocAtToCharP (ZMod ℓ) ℓ :=
      IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl (by
        ext n
        change zLocAtToZMod ℓ (algebraMap ℤ (ZLocAt ℓ) n) =
          zLocAtToCharP (ZMod ℓ) ℓ (algebraMap ℤ (ZLocAt ℓ) n)
        simp only [eq_intCast, map_intCast])
    have : IsIntegral (X1Fiber L ℓ h4 hℓL (ZMod ℓ)) :=
      isIntegral_x1Fiber_of_charP (ZMod ℓ) h4 hℓL hAlgZMod
    have : IsDomain (Y1CoordRing (ZMod ℓ) L) := isDomain_y1CoordRing_zmod L ℓ h4 hℓL
    have hF_fp :
        TauCeti.IsFunctionField (ZMod ℓ) (ModularCurveReduction.Y1FunctionField (ZMod ℓ) L) :=
      isFunctionField_y1FunctionField_zmod L ℓ h4 hℓL
    have hF_X : TauCeti.IsFunctionField (ZMod ℓ) (X1Fiber L ℓ h4 hℓL (ZMod ℓ)).functionField :=
      isFunctionField_of_algEquiv hF_fp (x1FiberFunctionFieldEquiv L ℓ h4 hℓL (ZMod ℓ)).symm
    have : SmoothOfRelativeDimension 1 (X1Fiber L ℓ h4 hℓL (ZMod ℓ) ↘ Spec (.of (ZMod ℓ))) :=
      smoothOfRelativeDimension_one_of_isFunctionField hF_X
    -- Transport `PureRelativeDimension 1` along `X1Fiber (ZMod ℓ) ≅ specialFiber (ZLocAt ℓ)`.
    let eRes : IsLocalRing.ResidueField (ZLocAt ℓ) ≃+* ZMod ℓ := residueFieldZLocAtEquivZMod ℓ
    have hpb : IsPullback (x1FiberFst L ℓ h4 hℓL (ZMod ℓ))
        ((X1Fiber L ℓ h4 hℓL (ZMod ℓ) ↘ Spec (.of (ZMod ℓ))) ≫
          Spec.map eRes.toCommRingCatIso.hom)
        toBase (Spec.map (CommRingCat.ofHom (IsLocalRing.residue (ZLocAt ℓ)))) := by
      refine (isPullback_x1Fiber L ℓ h4 hℓL (ZMod ℓ)).of_iso (Iso.refl _) (Iso.refl _)
        (Scheme.Spec.mapIso eRes.toCommRingCatIso.op) (Iso.refl _)
        (by simp) (by simp) (by simp; rfl) (by
          change Spec.map (CommRingCat.ofHom (zLocAtToZMod ℓ)) ≫ 𝟙 _ =
            Spec.map eRes.toCommRingCatIso.hom ≫
              (Spec.map (CommRingCat.ofHom (IsLocalRing.residue (ZLocAt ℓ))) ≫ 𝟙 _)
          rw [Category.comp_id, Category.comp_id, ← Spec.map_comp]
          congr 1; apply CommRingCat.hom_ext
          exact IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl (by
            ext n
            change zLocAtToZMod ℓ (algebraMap ℤ (ZLocAt ℓ) n) =
              eRes (IsLocalRing.residue (ZLocAt ℓ) (algebraMap ℤ (ZLocAt ℓ) n))
            simp only [eq_intCast, map_intCast]))
    let isoSpec : X1Fiber L ℓ h4 hℓL (ZMod ℓ) ≅ (specialFiber (ZLocAt ℓ) toBase).left :=
      hpb.isoPullback
    have hcomm : isoSpec.hom ≫ (specialFiber (ZLocAt ℓ) toBase).hom =
        (X1Fiber L ℓ h4 hℓL (ZMod ℓ) ↘ Spec (.of (ZMod ℓ))) ≫
          Spec.map eRes.toCommRingCatIso.hom :=
      hpb.isoPullback_hom_snd
    have : PureRelativeDimension 1 ((X1Fiber L ℓ h4 hℓL (ZMod ℓ) ↘ Spec (.of (ZMod ℓ))) ≫
        Spec.map eRes.toCommRingCatIso.hom) :=
      (MorphismProperty.cancel_right_of_respectsIso (@PureRelativeDimension 1)
        (X1Fiber L ℓ h4 hℓL (ZMod ℓ) ↘ Spec (.of (ZMod ℓ)))
        (Spec.map eRes.toCommRingCatIso.hom)).mpr inferInstance
    rw [← hcomm] at this
    exact (MorphismProperty.cancel_left_of_respectsIso (@PureRelativeDimension 1)
      isoSpec.hom (specialFiber (ZLocAt ℓ) toBase).hom).mp this
  have hfib : ∀ y, PureRelativeDimension 1 (toBase.fiberToSpecResidueField y) :=
    (forall_fiberToSpecResidueField_iff ℚ toBase (@PureRelativeDimension 1)).mpr ⟨hgen, hspec⟩
  have hPure : PureRelativeDimension 1 toBase := by
    refine (pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber toBase).mpr
      ⟨⟨fun y ↦ (relativeDimensionLE_iff_of_field (toBase.fiberToSpecResidueField y)).mp
          ((pureRelativeDimension_iff_of_field _).mp (hfib y)).1⟩,
        fun y ↦ ((pureRelativeDimension_iff_of_field _).mp (hfib y)).2⟩
  exact (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension toBase).mpr
    ⟨inferInstance, hPure⟩

instance smoothOfRelativeDimension_x1Model :
    SmoothOfRelativeDimension 1 (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) :=
  smoothOfRelativeDimension_x1Model_aux L ℓ h4 hℓL

private theorem smoothOfRelativeDimension_x1Fiber_aux (S : Type) [CommRing S]
    [Algebra (ZLocAt ℓ) S] :
    SmoothOfRelativeDimension 1 (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) :=
  MorphismProperty.of_isPullback (isPullback_x1Fiber L ℓ h4 hℓL S) inferInstance

instance smoothOfRelativeDimension_x1Fiber (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    SmoothOfRelativeDimension 1 (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) :=
  smoothOfRelativeDimension_x1Fiber_aux L ℓ h4 hℓL S

/-- Every integral fiber `X₁(L)_K` over a field `K` is a smooth proper curve over `K`. -/
theorem isCurveOver_x1Fiber (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] :
    (X1Fiber L ℓ h4 hℓL K).IsCurveOver K :=
  Scheme.IsCurveOver.of_smooth K (X1Fiber L ℓ h4 hℓL K)

theorem coheight_le_one_x1Fiber (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] (x : X1Fiber L ℓ h4 hℓL K) :
    Order.coheight x ≤ 1 := by
  have := isCurveOver_x1Fiber L ℓ h4 hℓL K
  exact Scheme.IsCurveOver.coheight_le_one (k := K) x

theorem isDiscreteValuationRing_stalk_x1Fiber (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] (y : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL K)) :
    IsDiscreteValuationRing ((X1Fiber L ℓ h4 hℓL K).presheaf.stalk (y : X1Fiber L ℓ h4 hℓL K)) :=
  isDiscreteValuationRing_stalk_of_smooth K y

theorem finiteDimensional_cohomology_one_trivial_x1Fiber (K : Type) [Field K]
    [Algebra (ZLocAt ℓ) K] :
    FiniteDimensional K
      (Cohomology (InvertibleSheaf.trivial (X1Fiber L ℓ h4 hℓL K)).obj 1) := by
  let L0 := InvertibleSheaf.trivial (X1Fiber L ℓ h4 hℓL K)
  have : TauCeti.SheafOfModules.IsInvertible
      (R := (X1Fiber L ℓ h4 hℓL K).ringCatSheaf) L0.obj := L0.property
  let F : _root_.SheafOfModules (X1Fiber L ℓ h4 hℓL K).ringCatSheaf := L0.obj
  have : L0.obj.IsLocallyFree := inferInstanceAs F.IsLocallyFree
  have : L0.obj.IsFiniteType := inferInstanceAs F.IsFiniteType
  exact finite_cohomology_of_isFinite_to_projectiveLine K (x1FiberToProjLine L ℓ h4 hℓL K) L0.obj 1

/-- Every point of `X₁(L)_V` over a DVR `V` has codimension at most `2`. -/
theorem coheight_le_two_x1Fiber_dvr (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra (ZLocAt ℓ) V] (x : X1Fiber L ℓ h4 hℓL V) :
    Order.coheight x ≤ 2 := by
  have hle := topologicalKrullDim_le_add_of_relativeDimensionLE (d := 1)
    (X1Fiber L ℓ h4 hℓL V ↘ Spec (.of V))
  have hVdim : topologicalKrullDim (Spec (.of V)) ≤ 1 := by
    rw [show topologicalKrullDim (Spec (.of V)) = topologicalKrullDim (PrimeSpectrum V) from rfl,
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact Ring.krullDimLE_iff.mp inferInstance
  have hXdim : topologicalKrullDim (X1Fiber L ℓ h4 hℓL V) ≤ 2 := by
    calc topologicalKrullDim (X1Fiber L ℓ h4 hℓL V)
        ≤ topologicalKrullDim (Spec (.of V)) + 1 := hle
      _ ≤ 1 + 1 := add_le_add hVdim le_rfl
      _ = 2 := by norm_num
  have hco : ((Order.coheight x : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) :=
    (TauCeti.coheight_le_topologicalKrullDim x).trans hXdim
  exact WithBot.coe_le_coe.mp hco

/-- Helper: given a section `s : Spec R ⟶ X₁(L)_R` and a base change `R → S`, the base-changed
section `s_S : Spec S ⟶ X₁(L)_S` forms a pullback square with `s` and `x1FiberBaseChange R S`. -/
noncomputable def sectionBaseChange (R S : Type) [CommRing R] [CommRing S]
    [Algebra (ZLocAt ℓ) R] [Algebra (ZLocAt ℓ) S]
    [Algebra R S] [IsScalarTower (ZLocAt ℓ) R S]
    (s : Spec (.of R) ⟶ X1Fiber L ℓ h4 hℓL R)
    (hs : s ≫ (X1Fiber L ℓ h4 hℓL R ↘ Spec (.of R)) = 𝟙 (Spec (.of R))) :
    Spec (.of S) ⟶ X1Fiber L ℓ h4 hℓL S :=
  (isPullback_x1FiberBaseChange L ℓ h4 hℓL R S).lift
    (Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ s) (𝟙 (Spec (.of S)))
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

theorem sectionBaseChange_over (R S : Type) [CommRing R] [CommRing S]
    [Algebra (ZLocAt ℓ) R] [Algebra (ZLocAt ℓ) S]
    [Algebra R S] [IsScalarTower (ZLocAt ℓ) R S]
    (s : Spec (.of R) ⟶ X1Fiber L ℓ h4 hℓL R)
    (hs : s ≫ (X1Fiber L ℓ h4 hℓL R ↘ Spec (.of R)) = 𝟙 (Spec (.of R))) :
    sectionBaseChange L ℓ h4 hℓL R S s hs ≫ (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) =
      𝟙 (Spec (.of S)) :=
  IsPullback.lift_snd _ _ _ _

theorem sectionBaseChange_comp_baseChange (R S : Type) [CommRing R] [CommRing S]
    [Algebra (ZLocAt ℓ) R] [Algebra (ZLocAt ℓ) S]
    [Algebra R S] [IsScalarTower (ZLocAt ℓ) R S]
    (s : Spec (.of R) ⟶ X1Fiber L ℓ h4 hℓL R)
    (hs : s ≫ (X1Fiber L ℓ h4 hℓL R ↘ Spec (.of R)) = 𝟙 (Spec (.of R))) :
    sectionBaseChange L ℓ h4 hℓL R S s hs ≫ x1FiberBaseChange L ℓ h4 hℓL R S =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ s :=
  IsPullback.lift_fst _ _ _ _

theorem isPullback_sectionBaseChange (R S : Type) [CommRing R] [CommRing S]
    [Algebra (ZLocAt ℓ) R] [Algebra (ZLocAt ℓ) S]
    [Algebra R S] [IsScalarTower (ZLocAt ℓ) R S]
    (s : Spec (.of R) ⟶ X1Fiber L ℓ h4 hℓL R)
    (hs : s ≫ (X1Fiber L ℓ h4 hℓL R ↘ Spec (.of R)) = 𝟙 (Spec (.of R))) :
    IsPullback (sectionBaseChange L ℓ h4 hℓL R S s hs)
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (x1FiberBaseChange L ℓ h4 hℓL R S) s := by
  have houter : IsPullback (𝟙 (Spec (.of S))) (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) (𝟙 (Spec (.of R))) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h1 := sectionBaseChange_over L ℓ h4 hℓL R S s hs
  have h2 := sectionBaseChange_comp_baseChange L ℓ h4 hℓL R S s hs
  refine IsPullback.of_right ?_ h2 (isPullback_x1FiberBaseChange L ℓ h4 hℓL R S).flip
  simpa only [h1, hs] using houter

/-- Helper: on a smooth proper integral curve `X` over a field `F`, the inverse of the line-bundle
class of a section's kernel ideal sheaf is `𝒪_X([p])`. -/
private theorem inv_mk_ker_section_eq_toLineBundleClass {F : Type} [Field F] {X : Scheme.{0}}
    [X.Over (Spec (.of F))] [IsIntegral X] [IsNoetherian X] [IsProper (X ↘ Spec (.of F))]
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (s : Spec (.of F) ⟶ X) (hs : s ≫ (X ↘ Spec (.of F)) = 𝟙 (Spec (.of F)))
    (p : CodimensionOnePoint X) (hp : (p : X) = s (closedPoint F))
    (hIs : s.ker.IsEffectiveCartier) :
    (LineBundleClass.mk hIs.toInvertibleSheaf)⁻¹ =
      SchemeWeilDivisor.toLineBundleClass hX (WeilDivisor.ofPoint p) := by
  have : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs
  have hneg : SchemeWeilDivisor.toLineBundleClass hX (-WeilDivisor.ofPoint p) =
      LineBundleClass.mk hIs.toInvertibleSheaf :=
    (SchemeWeilDivisor.toLineBundleClass_eq_mk_iff hX).mpr
      ⟨eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hX _) ≪≫
        (s.kerSheafIsoNegPoint hp hX).symm ≪≫ eqToIso hIs.toInvertibleSheaf_obj.symm⟩
  have hmul : SchemeWeilDivisor.toLineBundleClass hX (-WeilDivisor.ofPoint p) *
      SchemeWeilDivisor.toLineBundleClass hX (WeilDivisor.ofPoint p) = 1 := by
    rw [← SchemeWeilDivisor.toLineBundleClass_add, neg_add_cancel,
      SchemeWeilDivisor.toLineBundleClass_zero]
  rw [hneg] at hmul
  exact (eq_inv_of_mul_eq_one_right hmul).symm

/-- **Base change of `[𝒪(p)]` along any field extension `K → Ω`**: if `s` is a `K`-rational point
of `X₁(L)_K` with image `p_K` and base-changed point `p_Ω`, then pullback along `X₁(L)_Ω ⟶ X₁(L)_K`
sends `[𝒪_{X_K}(p_K)]` to `[𝒪_{X_Ω}(p_Ω)]`. -/
theorem pullback_toLineBundleClass_ofPoint (K Ω : Type) [Field K] [Field Ω]
    [Algebra (ZLocAt ℓ) K] [Algebra (ZLocAt ℓ) Ω] [Algebra K Ω] [IsScalarTower (ZLocAt ℓ) K Ω]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsIntegral (X1Fiber L ℓ h4 hℓL Ω)]
    [∀ y : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL K),
      IsDiscreteValuationRing ((X1Fiber L ℓ h4 hℓL K).presheaf.stalk y)]
    [∀ y : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL Ω),
      IsDiscreteValuationRing ((X1Fiber L ℓ h4 hℓL Ω).presheaf.stalk y)]
    (s : Spec (.of K) ⟶ X1Fiber L ℓ h4 hℓL K)
    (hs : s ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (pK : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL K))
    (hpK : (pK : X1Fiber L ℓ h4 hℓL K) = s (closedPoint K))
    (pΩ : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL Ω))
    (hpΩ : (pΩ : X1Fiber L ℓ h4 hℓL Ω) =
      sectionBaseChange L ℓ h4 hℓL K Ω s hs (closedPoint Ω)) :
    LineBundleClass.pullback (x1FiberBaseChange L ℓ h4 hℓL K Ω)
        (SchemeWeilDivisor.toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL K)
          (WeilDivisor.ofPoint pK)) =
      SchemeWeilDivisor.toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL Ω)
        (WeilDivisor.ofPoint pΩ) := by
  have : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs
  have hRel : s.ker.IsRelativeEffectiveCartier (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) :=
    Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs
  let sΩ := sectionBaseChange L ℓ h4 hℓL K Ω s hs
  have hkerΩ : sΩ.ker = s.ker.comap (x1FiberBaseChange L ℓ h4 hℓL K Ω) :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback s
      (isPullback_sectionBaseChange L ℓ h4 hℓL K Ω s hs)
  have hIΩ : (s.ker.comap (x1FiberBaseChange L ℓ h4 hℓL K Ω)).IsEffectiveCartier :=
    (hRel.comap_of_isPullback (isPullback_x1FiberBaseChange L ℓ h4 hℓL K Ω)).isEffectiveCartier
  have hIΩ' : sΩ.ker.IsEffectiveCartier := hkerΩ ▸ hIΩ
  rw [← inv_mk_ker_section_eq_toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL K)
    s hs pK hpK hRel.isEffectiveCartier,
    ← inv_mk_ker_section_eq_toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL Ω)
    sΩ (sectionBaseChange_over L ℓ h4 hℓL K Ω s hs) pΩ hpΩ hIΩ',
    LineBundleClass.pullback_inv, hRel.isEffectiveCartier.pullback_mk_toInvertibleSheaf hIΩ]
  congr 1
  exact LineBundleClass.mk_toInvertibleSheaf_congr hIΩ hIΩ' hkerΩ.symm

end BaseChangeAndGeometry

/-! ### 2. DVR Picard Specialization Isomorphism `Pic(X_V) ≃* Pic(X_K)` and `sp_V` -/

section DVRPicardSpecialization

variable (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
  [IsDomain (Y1CoordRing ℚ L)]
  (V K k : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Algebra (ZLocAt ℓ) V] [Module.Flat (ZLocAt ℓ) V]
  [Field K] [Algebra (ZLocAt ℓ) K] [Algebra V K] [IsScalarTower (ZLocAt ℓ) V K]
  [IsFractionRing V K]
  [Field k] [CharP k ℓ] [Algebra (ZLocAt ℓ) k] [Algebra V k] [IsScalarTower (ZLocAt ℓ) V k]

omit [IsDomain V] [IsDiscreteValuationRing V] [Module.Flat (ZLocAt ℓ) V] [IsFractionRing V K] in
/-- Canonical isomorphism between `genericFiber V K (X₁(L)_V)` and `X₁(L)_K`. -/
noncomputable def x1FiberGenericFiberIso :
    X1Fiber L ℓ h4 hℓL K ≅
      (genericFiber V K (X1Fiber L ℓ h4 hℓL V ↘ Spec (.of V))).left :=
  (isPullback_x1FiberBaseChange L ℓ h4 hℓL V K).isoPullback

omit [IsDomain V] [IsDiscreteValuationRing V] [Module.Flat (ZLocAt ℓ) V] [IsFractionRing V K] in
@[reassoc (attr := simp)]
theorem x1FiberGenericFiberIso_hom_fst :
    (x1FiberGenericFiberIso L ℓ h4 hℓL V K).hom ≫
        genericFiberι V K (X1Fiber L ℓ h4 hℓL V ↘ Spec (.of V)) =
      x1FiberBaseChange L ℓ h4 hℓL V K :=
  (isPullback_x1FiberBaseChange L ℓ h4 hℓL V K).isoPullback_hom_fst

omit [Module.Flat (ZLocAt ℓ) V] [CharP k ℓ] in
/-- Given a ring equivalence `eRes : ResidueField V ≃+* k` compatible with `V → k`, canonical
isomorphism between `X₁(L)_k` and `specialFiber V (X₁(L)_V)`. -/
noncomputable def x1FiberSpecialFiberIso
    (eRes : IsLocalRing.ResidueField V ≃+* k)
    (heRes : ∀ v : V, eRes (IsLocalRing.residue V v) = algebraMap V k v) :
    X1Fiber L ℓ h4 hℓL k ≅
      (specialFiber V (X1Fiber L ℓ h4 hℓL V ↘ Spec (.of V))).left := by
  have hpb : IsPullback (x1FiberBaseChange L ℓ h4 hℓL V k)
      ((X1Fiber L ℓ h4 hℓL k ↘ Spec (.of k)) ≫ Spec.map eRes.toCommRingCatIso.hom)
      (X1Fiber L ℓ h4 hℓL V ↘ Spec (.of V))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue V))) := by
    refine (isPullback_x1FiberBaseChange L ℓ h4 hℓL V k).of_iso (Iso.refl _) (Iso.refl _)
      (Scheme.Spec.mapIso eRes.toCommRingCatIso.op) (Iso.refl _)
      (by simp) (by simp) (by simp) (by
        change Spec.map (CommRingCat.ofHom (algebraMap V k)) ≫ 𝟙 _ =
          Spec.map eRes.toCommRingCatIso.hom ≫
            (Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)) ≫ 𝟙 _)
        rw [Category.comp_id, Category.comp_id, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; ext v
        exact (heRes v).symm)
  exact hpb.isoPullback

omit [Module.Flat (ZLocAt ℓ) V] [CharP k ℓ] in
@[reassoc (attr := simp)]
theorem x1FiberSpecialFiberIso_hom_fst
    (eRes : IsLocalRing.ResidueField V ≃+* k)
    (heRes : ∀ v : V, eRes (IsLocalRing.residue V v) = algebraMap V k v) :
    (x1FiberSpecialFiberIso L ℓ h4 hℓL V k eRes heRes).hom ≫
        specialFiberι V (X1Fiber L ℓ h4 hℓL V ↘ Spec (.of V)) =
      x1FiberBaseChange L ℓ h4 hℓL V k :=
  IsPullback.isoPullback_hom_fst _

/-- **Bijectivity of `Pic(X₁(L)_V) → Pic(X₁(L)_K)`**: because the special fiber `X₁(L)_k` is
smooth and integral (irreducible and reduced), restriction to the generic fiber is a group
isomorphism. -/
theorem bijective_pullback_x1Fiber_dvr_generic
    (hAlgk : algebraMap (ZLocAt ℓ) k = zLocAtToCharP k ℓ)
    (eRes : IsLocalRing.ResidueField V ≃+* k)
    (heRes : ∀ v : V, eRes (IsLocalRing.residue V v) = algebraMap V k v) :
    Function.Bijective (LineBundleClass.pullbackHom (x1FiberBaseChange L ℓ h4 hℓL V K)) := by
  let XV := X1Fiber L ℓ h4 hℓL V
  let toBase := XV ↘ Spec (.of V)
  have : IsIntegral XV := isIntegral_x1Fiber_of_flat_local L ℓ h4 hℓL V
  have : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of V)) := inferInstance
  have : TauCeti.AlgebraicGeometry.IsRegular XV :=
    TauCeti.AlgebraicGeometry.IsRegular.of_smooth toBase
  have hX : ∀ x : XV, Order.coheight x ≤ 2 := coheight_le_two_x1Fiber_dvr L ℓ h4 hℓL V
  -- Identify `pullback (x1FiberBaseChange V K)` with `pullback (genericFiberι V K toBase)`
  -- composed with the isomorphism `x1FiberGenericFiberIso`.
  let isoG := x1FiberGenericFiberIso L ℓ h4 hℓL V K
  have hfac : LineBundleClass.pullbackHom (x1FiberBaseChange L ℓ h4 hℓL V K) =
      (LineBundleClass.pullbackHom isoG.hom).comp
        (LineBundleClass.pullbackHom (genericFiberι V K toBase)) := by
    ext a
    rw [MonoidHom.comp_apply, LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp,
      x1FiberGenericFiberIso_hom_fst]
  have hbij_iso : Function.Bijective (LineBundleClass.pullbackHom isoG.hom) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨LineBundleClass.pullbackHom isoG.inv, ?_, ?_⟩
    · intro a
      rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
        LineBundleClass.pullback_comp, Iso.inv_hom_id, LineBundleClass.pullback_id]
    · intro a
      rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
        LineBundleClass.pullback_comp, Iso.hom_inv_id, LineBundleClass.pullback_id]
  rw [hfac]
  refine hbij_iso.comp ⟨?_, by
    intro b
    simpa only [LineBundleClass.pullbackHom_apply] using
      toBase.pullback_genericFiberι_surjective_of_isRegular K hX b⟩
  -- Injectivity of `Pic(XV) → Pic(genericFiber)`: the special fiber is integral, hence irreducible
  -- and reduced, so its unique component has multiplicity 1 and trivial class in `Pic(XV)`.
  rw [injective_iff_map_eq_one]
  intro a ha
  have hη : toBase (genericPoint XV) ≠ closedPoint V :=
    toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field V)
  have hmax_ne : maximalIdeal V ≠ ⊥ := toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη
  obtain ⟨π, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hπ : maximalIdeal V = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ_irr
  have hπ_reg : IsSMulRegular V π := fun x y hxy ↦ mul_left_cancel₀ hπ_irr.ne_zero hxy
  have : IsIntegral (X1Fiber L ℓ h4 hℓL k) := isIntegral_x1Fiber_of_charP k h4 hℓL hAlgk
  let isoS := x1FiberSpecialFiberIso L ℓ h4 hℓL V k eRes heRes
  have : IsIntegral (specialFiber V toBase).left := IsIntegral.of_isIso isoS.hom
  have : IsReduced (specialFiber V toBase).left := inferInstance
  -- Every component in `S_comp` has multiplicity 1.
  have hmult1 : ∀ x : CodimensionOnePoint XV, toBase x = closedPoint V →
      toBase.specialFiberMultiplicity π x = 1 :=
    (toBase.isReduced_specialFiber_iff_specialFiberMultiplicity_eq_one_of_isRegular hX hη hπ).mp
      inferInstance
  -- Every component in `S_comp` is the unique generic point of the irreducible special fiber.
  let S_comp := (toBase.finite_setOf_base_eq_closedPoint hmax_ne hη).toFinset
  have hS_sub : ∀ x ∈ S_comp, ∀ y ∈ S_comp, x = y := by
    intro x hx y hy
    have hx' : toBase (x : XV) = closedPoint V := (Set.Finite.mem_toFinset _).mp hx
    have hy' : toBase (y : XV) = closedPoint V := (Set.Finite.mem_toFinset _).mp hy
    have hx_range : (x : XV) ∈ Set.range (specialFiberι V toBase) := by
      rw [range_specialFiberι]; exact hx'
    have hy_range : (y : XV) ∈ Set.range (specialFiberι V toBase) := by
      rw [range_specialFiberι]; exact hy'
    obtain ⟨x₀, hx₀⟩ := hx_range
    obtain ⟨y₀, hy₀⟩ := hy_range
    have hx_max : Maximal (fun z ↦ toBase z = closedPoint V) (x : XV) :=
      (toBase.maximal_base_eq_closedPoint_iff hmax_ne hη).mpr ⟨hx', x.2⟩
    have hy_max : Maximal (fun z ↦ toBase z = closedPoint V) (y : XV) :=
      (toBase.maximal_base_eq_closedPoint_iff hmax_ne hη).mpr ⟨hy', y.2⟩
    let ιs := specialFiberι V toBase
    let η_s := genericPoint (specialFiber V toBase).left
    have hη_mem : toBase (ιs η_s) = closedPoint V := by
      have : ιs η_s ∈ Set.range ιs := ⟨η_s, rfl⟩
      rwa [range_specialFiberι] at this
    have hsp_x : ιs η_s ⤳ (x : XV) :=
      hx₀ ▸ ((genericPoint_spec _).specializes trivial).map ιs.continuous
    have hsp_y : ιs η_s ⤳ (y : XV) :=
      hy₀ ▸ ((genericPoint_spec _).specializes trivial).map ιs.continuous
    have heq_x : (x : XV) = ιs η_s :=
      (Specializes.antisymm (hx_max.2 hη_mem hsp_x) hsp_x).eq
    have heq_y : (y : XV) = ιs η_s :=
      (Specializes.antisymm (hy_max.2 hη_mem hsp_y) hsp_y).eq
    exact Subtype.ext (heq_x.trans heq_y.symm)
  -- The linear-equivalence relation `∏_{η ∈ S_comp} [𝒪(C_η)]^{m_η} = 1` kills the component class.
  have hrel := toBase.prod_inv_mk_toInvertibleSheaf_vanishingIdeal_pow_eq_one hX hη hπ hπ_reg
  have hcomp_one : ∀ η ∈ S_comp,
      (LineBundleClass.mk
        (Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
          hX η.2).toInvertibleSheaf)⁻¹ = 1 := fun η hηS ↦ by
    have hsingle : S_comp = {η} := by
      ext y; simp only [Finset.mem_singleton]
      exact ⟨fun hy ↦ hS_sub y hy η hηS, fun hy ↦ hy ▸ hηS⟩
    have hm1 : toBase.specialFiberMultiplicity π η = 1 :=
      hmult1 η ((Set.Finite.mem_toFinset _).mp hηS)
    change ∏ i ∈ S_comp, _ = 1 at hrel
    rw [hsingle, Finset.prod_singleton, hm1, pow_one] at hrel
    exact hrel
  rw [LineBundleClass.pullbackHom_apply] at ha
  obtain ⟨v, hv⟩ := (toBase.pullback_genericFiberι_eq_one_iff_of_isRegular K hX hη).mp ha
  rw [hv]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [hcomp_one i.1 i.2, one_zpow]

/-- **DVR Picard isomorphism** `Pic(X₁(L)_V) ≃* Pic(X₁(L)_K)`. -/
noncomputable def picardGenericFiberMulEquiv
    (hAlgk : algebraMap (ZLocAt ℓ) k = zLocAtToCharP k ℓ)
    (eRes : IsLocalRing.ResidueField V ≃+* k)
    (heRes : ∀ v : V, eRes (IsLocalRing.residue V v) = algebraMap V k v) :
    LineBundleClass (X1Fiber L ℓ h4 hℓL V) ≃* LineBundleClass (X1Fiber L ℓ h4 hℓL K) :=
  MulEquiv.ofBijective (LineBundleClass.pullbackHom (x1FiberBaseChange L ℓ h4 hℓL V K))
    (bijective_pullback_x1Fiber_dvr_generic L ℓ h4 hℓL V K k hAlgk eRes heRes)

@[simp]
theorem picardGenericFiberMulEquiv_apply
    (hAlgk : algebraMap (ZLocAt ℓ) k = zLocAtToCharP k ℓ)
    (eRes : IsLocalRing.ResidueField V ≃+* k)
    (heRes : ∀ v : V, eRes (IsLocalRing.residue V v) = algebraMap V k v)
    (a : LineBundleClass (X1Fiber L ℓ h4 hℓL V)) :
    picardGenericFiberMulEquiv L ℓ h4 hℓL V K k hAlgk eRes heRes a =
      LineBundleClass.pullback (x1FiberBaseChange L ℓ h4 hℓL V K) a :=
  LineBundleClass.pullbackHom_apply (x1FiberBaseChange L ℓ h4 hℓL V K) a

/-- **DVR Picard specialization homomorphism** `sp_V : Pic(X₁(L)_K) →* Pic(X₁(L)_k)`. -/
noncomputable def picardSpecializationHom
    (hAlgk : algebraMap (ZLocAt ℓ) k = zLocAtToCharP k ℓ)
    (eRes : IsLocalRing.ResidueField V ≃+* k)
    (heRes : ∀ v : V, eRes (IsLocalRing.residue V v) = algebraMap V k v) :
    LineBundleClass (X1Fiber L ℓ h4 hℓL K) →* LineBundleClass (X1Fiber L ℓ h4 hℓL k) :=
  (LineBundleClass.pullbackHom (x1FiberBaseChange L ℓ h4 hℓL V k)).comp
    (picardGenericFiberMulEquiv L ℓ h4 hℓL V K k hAlgk eRes heRes).symm.toMonoidHom

/-- The specialization homomorphism factors through `Pic(X₁(L)_V)`: on any class pulled back from
`X₁(L)_V`, `sp_V` is simply restriction to the special fiber `X₁(L)_k`. -/
theorem picardSpecializationHom_pullback
    (hAlgk : algebraMap (ZLocAt ℓ) k = zLocAtToCharP k ℓ)
    (eRes : IsLocalRing.ResidueField V ≃+* k)
    (heRes : ∀ v : V, eRes (IsLocalRing.residue V v) = algebraMap V k v)
    (a : LineBundleClass (X1Fiber L ℓ h4 hℓL V)) :
    picardSpecializationHom L ℓ h4 hℓL V K k hAlgk eRes heRes
        (LineBundleClass.pullback (x1FiberBaseChange L ℓ h4 hℓL V K) a) =
      LineBundleClass.pullback (x1FiberBaseChange L ℓ h4 hℓL V k) a := by
  rw [picardSpecializationHom, MonoidHom.comp_apply, LineBundleClass.pullbackHom_apply,
    MulEquiv.coe_toMonoidHom, ← picardGenericFiberMulEquiv_apply L ℓ h4 hℓL V K k hAlgk eRes heRes,
    MulEquiv.symm_apply_apply]

/-- **Compatibility of Picard specialization with sections**: for any `V`-section
`s : Spec V ⟶ X₁(L)_V` with generic point `p_K` and special point `p_k`, the specialization
homomorphism `sp_V : Pic(X₁(L)_K) →* Pic(X₁(L)_k)` sends `[𝒪_{X_K}(p_K)]` to `[𝒪_{X_k}(p_k)]`. -/
theorem picardSpecializationHom_section
    (hAlgk : algebraMap (ZLocAt ℓ) k = zLocAtToCharP k ℓ)
    (eRes : IsLocalRing.ResidueField V ≃+* k)
    (heRes : ∀ v : V, eRes (IsLocalRing.residue V v) = algebraMap V k v)
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)]
    [IsIntegral (X1Fiber L ℓ h4 hℓL k)]
    [∀ y : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL K),
      IsDiscreteValuationRing ((X1Fiber L ℓ h4 hℓL K).presheaf.stalk y)]
    [∀ y : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL k),
      IsDiscreteValuationRing ((X1Fiber L ℓ h4 hℓL k).presheaf.stalk y)]
    (s : Spec (.of V) ⟶ X1Fiber L ℓ h4 hℓL V)
    (hs : s ≫ (X1Fiber L ℓ h4 hℓL V ↘ Spec (.of V)) = 𝟙 (Spec (.of V)))
    (pK : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL K))
    (hpK : (pK : X1Fiber L ℓ h4 hℓL K) =
      sectionBaseChange L ℓ h4 hℓL V K s hs (closedPoint K))
    (pk : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL k))
    (hpk : (pk : X1Fiber L ℓ h4 hℓL k) =
      sectionBaseChange L ℓ h4 hℓL V k s hs (closedPoint k)) :
    picardSpecializationHom L ℓ h4 hℓL V K k hAlgk eRes heRes
        (SchemeWeilDivisor.toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL K)
          (WeilDivisor.ofPoint pK)) =
      SchemeWeilDivisor.toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL k)
        (WeilDivisor.ofPoint pk) := by
  have : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs
  have hRel : s.ker.IsRelativeEffectiveCartier (X1Fiber L ℓ h4 hℓL V ↘ Spec (.of V)) :=
    Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs
  let sK := sectionBaseChange L ℓ h4 hℓL V K s hs
  let sk := sectionBaseChange L ℓ h4 hℓL V k s hs
  have hkerK : sK.ker = s.ker.comap (x1FiberBaseChange L ℓ h4 hℓL V K) :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback s
      (isPullback_sectionBaseChange L ℓ h4 hℓL V K s hs)
  have hkerk : sk.ker = s.ker.comap (x1FiberBaseChange L ℓ h4 hℓL V k) :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback s
      (isPullback_sectionBaseChange L ℓ h4 hℓL V k s hs)
  have hIK : (s.ker.comap (x1FiberBaseChange L ℓ h4 hℓL V K)).IsEffectiveCartier :=
    (hRel.comap_of_isPullback (isPullback_x1FiberBaseChange L ℓ h4 hℓL V K)).isEffectiveCartier
  have hIk : (s.ker.comap (x1FiberBaseChange L ℓ h4 hℓL V k)).IsEffectiveCartier :=
    (hRel.comap_of_isPullback (isPullback_x1FiberBaseChange L ℓ h4 hℓL V k)).isEffectiveCartier
  have hIK' : sK.ker.IsEffectiveCartier := hkerK ▸ hIK
  have hIk' : sk.ker.IsEffectiveCartier := hkerk ▸ hIk
  have hpullK : LineBundleClass.pullback (x1FiberBaseChange L ℓ h4 hℓL V K)
      (LineBundleClass.mk hRel.isEffectiveCartier.toInvertibleSheaf)⁻¹ =
      SchemeWeilDivisor.toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL K)
        (WeilDivisor.ofPoint pK) := by
    rw [LineBundleClass.pullback_inv, hRel.isEffectiveCartier.pullback_mk_toInvertibleSheaf hIK]
    rw [← inv_mk_ker_section_eq_toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL K)
      sK (sectionBaseChange_over L ℓ h4 hℓL V K s hs) pK hpK hIK']
    congr 1
    exact LineBundleClass.mk_toInvertibleSheaf_congr hIK hIK' hkerK.symm
  have hpullk : LineBundleClass.pullback (x1FiberBaseChange L ℓ h4 hℓL V k)
      (LineBundleClass.mk hRel.isEffectiveCartier.toInvertibleSheaf)⁻¹ =
      SchemeWeilDivisor.toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL k)
        (WeilDivisor.ofPoint pk) := by
    rw [LineBundleClass.pullback_inv, hRel.isEffectiveCartier.pullback_mk_toInvertibleSheaf hIk]
    rw [← inv_mk_ker_section_eq_toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL k)
      sk (sectionBaseChange_over L ℓ h4 hℓL V k s hs) pk hpk hIk']
    congr 1
    exact LineBundleClass.mk_toInvertibleSheaf_congr hIk hIk' hkerk.symm
  rw [← hpullK, picardSpecializationHom_pullback, hpullk]

end DVRPicardSpecialization

end PaperLib.GaloisRepresentation.ModularNewform.ModularCurvePicard
