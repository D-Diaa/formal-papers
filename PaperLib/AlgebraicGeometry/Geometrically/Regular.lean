module

public import PaperLib.AlgebraicGeometry.Morphisms.NormalPullback
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.RegularLocalRing.GeometricallyRegular

import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Etale.Descent
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.RingTheory.RegularLocalRing.Smooth
import TauCeti.RingTheory.Smooth.Field
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Geometrically Regular Morphisms and Grothendieck's Smoothness Criterion

Geometrically regular morphisms of schemes (`AlgebraicGeometry.GeometricallyRegular`), their
permanence, Zariski locality, hierarchy implications, flat regularity ascent, commutative-algebra
bridges to `TauCeti.Excellence.GeometricallyRegular`, Grothendieck's 5-way TFAE characterizing
smoothness of morphisms locally of finite type over a field via geometric regularity and purely
inseparable or perfect-closure base change, and the global fiberwise smoothness criterion for flat
morphisms locally of finite presentation.

## Main declarations

- `AlgebraicGeometry.Iso.isRegular_iff`,
  `AlgebraicGeometry.instIsClosedUnderIsomorphismsIsRegular`: isomorphism invariance of
  `TauCeti.AlgebraicGeometry.IsRegular`.
- `AlgebraicGeometry.GeometricallyRegular`, `AlgebraicGeometry.geometricallyRegular_iff`,
  `AlgebraicGeometry.GeometricallyRegular.eq_geometrically`: the morphism property testing
  `TauCeti.AlgebraicGeometry.IsRegular` on all geometric fibers over fields, with base-change
  stability, Zariski locality on source and target, hierarchy instances (`Smooth`, `Etale`,
  `IsOpenImmersion`, `IsIso` $\Rightarrow$ `GeometricallyRegular` $\Rightarrow$
  `GeometricallyNormal`, `GeometricallyReduced`, and with `GeometricallyConnected` $\Rightarrow$
  `GeometricallyIntegral`),
  and flat ascent `AlgebraicGeometry.GeometricallyRegular.isRegular_of_flat`.
- `Excellence.GeometricallyRegular.isGeometricallyReduced`,
`Excellence.GeometricallyRegular.isRegularRing_tensorProduct_of_isPurelyInseparable_of_isNoetherian`
  and `Excellence.smooth_iff_geometricallyRegular_of_finiteType`: commutative-algebra regularity
  under arbitrary purely inseparable extensions, geometric reducedness, and Grothendieck's affine
  smoothness criterion.
- `AlgebraicGeometry.GeometricallyRegular.geometricallyRegular_algebra`,
  `AlgebraicGeometry.geometricallyRegular_Spec_iff_of_finiteType`,
  `AlgebraicGeometry.smooth_Spec_iff_geometricallyRegular`,
  `AlgebraicGeometry.GeometricallyRegular.tfae_smooth_of_locallyOfFiniteType`,
  `AlgebraicGeometry.smooth_iff_geometricallyRegular_of_locallyOfFiniteType`,
  `AlgebraicGeometry.smooth_iff_isRegular_algebraicClosure_of_locallyOfFiniteType`,
  `AlgebraicGeometry.smooth_iff_isRegular_perfectClosure_of_locallyOfFiniteType`,
  `AlgebraicGeometry.smooth_iff_geometricallyRegular`: affine bridges, 5-way scheme TFAE over a
  field, and the global flat finitely presented smoothness criterion.
- `AlgebraicGeometry.geometricallyRegular_Spec_polynomial`,
  `AlgebraicGeometry.exists_nontrivial_isRegular_not_geometricallyRegular`: explicit `[Nontrivial]`
  positive and sharpness witnesses (in particular, $\mathrm{Spec}(L[Y]) \to \mathrm{Spec}(k)$ for
  $k = \mathbb{F}_2(t)$ and $L = k[x]/(x^2 - t)$ is regular and locally of finite type, yet neither
  geometrically regular nor smooth).
-/

public section

open CategoryTheory MorphismProperty Limits TensorProduct
open scoped Polynomial

namespace AlgebraicGeometry

universe u

/-! ### Definition, Permanence, Zariski Locality, Hierarchy, and Flat Ascent -/

section MorphismPropertyAPI

variable {X Y Z S : Scheme.{u}}

/-- Isomorphic schemes are simultaneously regular (`TauCeti.AlgebraicGeometry.IsRegular`). -/
theorem Iso.isRegular_iff (e : X ≅ Y) :
    TauCeti.AlgebraicGeometry.IsRegular X ↔ TauCeti.AlgebraicGeometry.IsRegular Y :=
  ⟨fun _ ↦ .of_isOpenImmersion e.inv, fun _ ↦ .of_isOpenImmersion e.hom⟩

/-- Regularity of schemes (`TauCeti.AlgebraicGeometry.IsRegular`) is closed under scheme
isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsIsRegular :
    ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u})
      TauCeti.AlgebraicGeometry.IsRegular :=
  ⟨fun e _ ↦ .of_isOpenImmersion e.inv⟩

/-- A morphism of schemes `f : X ⟶ Y` is **geometrically regular** if every geometric fiber
`X ×[Y] Spec K` over a field `K` is a regular scheme (`TauCeti.AlgebraicGeometry.IsRegular`). -/
class GeometricallyRegular (f : X ⟶ Y) : Prop where
  /-- Every geometric fiber of `f` over a field is a regular scheme. -/
  geometrically_isRegular : geometrically TauCeti.AlgebraicGeometry.IsRegular f

/-- Characterization of `AlgebraicGeometry.GeometricallyRegular` in terms of
`AlgebraicGeometry.geometrically` applied to `TauCeti.AlgebraicGeometry.IsRegular`. -/
@[grind =]
theorem geometricallyRegular_iff (f : X ⟶ Y) :
    GeometricallyRegular f ↔ geometrically TauCeti.AlgebraicGeometry.IsRegular f :=
  ⟨fun h ↦ h.geometrically_isRegular, fun h ↦ ⟨h⟩⟩

/-- `AlgebraicGeometry.GeometricallyRegular` agrees as a `MorphismProperty` with `geometrically`
applied to `TauCeti.AlgebraicGeometry.IsRegular`. -/
theorem GeometricallyRegular.eq_geometrically :
    @GeometricallyRegular.{u} = geometrically TauCeti.AlgebraicGeometry.IsRegular := by
  ext X Y f
  exact geometricallyRegular_iff f

/-- `AlgebraicGeometry.GeometricallyRegular` is stable under base change. -/
instance instIsStableUnderBaseChangeGeometricallyRegular :
    IsStableUnderBaseChange @GeometricallyRegular.{u} :=
  GeometricallyRegular.eq_geometrically ▸ inferInstance

/-- `AlgebraicGeometry.GeometricallyRegular` respects scheme isomorphisms. -/
instance instRespectsIsoGeometricallyRegular :
    RespectsIso @GeometricallyRegular.{u} :=
  IsStableUnderBaseChange.respectsIso

/-- The first projection `pullback.fst f g` along a geometrically regular morphism `g` is
geometrically regular. -/
instance instGeometricallyRegularPullbackFst (f : X ⟶ Z) (g : Y ⟶ Z) [GeometricallyRegular g] :
    GeometricallyRegular (pullback.fst f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback f g).flip ‹_›

/-- The second projection `pullback.snd f g` along a geometrically regular morphism `f` is
geometrically regular. -/
instance instGeometricallyRegularPullbackSnd (f : X ⟶ Z) (g : Y ⟶ Z) [GeometricallyRegular f] :
    GeometricallyRegular (pullback.snd f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback f g) ‹_›

/-- Restricting a geometrically regular morphism `f : X ⟶ S` over an open subset `V : S.Opens`
gives a geometrically regular morphism `f ∣_ V`. -/
instance instGeometricallyRegularMorphismRestrict (f : X ⟶ S) (V : S.Opens)
    [GeometricallyRegular f] : GeometricallyRegular (f ∣_ V) :=
  MorphismProperty.of_isPullback (isPullback_morphismRestrict ..).flip ‹_›

/-- Every scheme-theoretic fiber `f.fiberToSpecResidueField s` of a geometrically regular morphism
`f : X ⟶ S` is geometrically regular over `Spec κ(s)`. -/
instance instGeometricallyRegularFiberToSpecResidueField (f : X ⟶ S) (s : S)
    [GeometricallyRegular f] : GeometricallyRegular (f.fiberToSpecResidueField s) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) ‹_›

/-- Every scheme-theoretic fiber `f.fiber s` of a geometrically regular morphism `f : X ⟶ S` is a
regular scheme (`TauCeti.AlgebraicGeometry.IsRegular`). -/
instance instIsRegularFiberOfGeometricallyRegular (f : X ⟶ S) (s : S)
    [GeometricallyRegular f] : TauCeti.AlgebraicGeometry.IsRegular (f.fiber s) :=
  GeometricallyRegular.geometrically_isRegular _ _ _ (.of_hasPullback _ _)

/-- A morphism `f : X ⟶ S` is geometrically regular if and only if for every point `s : S`, its
scheme-theoretic fiber `f.fiberToSpecResidueField s` is geometrically regular over `Spec κ(s)`. -/
theorem GeometricallyRegular.iff_geometricallyRegular_fiber (f : X ⟶ S) :
    GeometricallyRegular f ↔ ∀ s : S, GeometricallyRegular (f.fiberToSpecResidueField s) := by
  simp only [GeometricallyRegular.eq_geometrically,
    ← geometrically_iff_forall_fiberToSpecResidueField]

/-- `AlgebraicGeometry.GeometricallyRegular` is Zariski-local at the target. -/
instance instIsZariskiLocalAtTargetGeometricallyRegular :
    IsZariskiLocalAtTarget @GeometricallyRegular.{u} :=
  GeometricallyRegular.eq_geometrically ▸ inferInstance

/-- `AlgebraicGeometry.GeometricallyRegular` is Zariski-local at the source. -/
instance instIsZariskiLocalAtSourceGeometricallyRegular :
    IsZariskiLocalAtSource @GeometricallyRegular.{u} := by
  let R : ObjectProperty Scheme.{u} := fun Y ↦ IsIntegral Y ∧ Subsingleton Y
  have : R.IsClosedUnderIsomorphisms :=
    ⟨fun e ⟨hI, hS⟩ ↦ ⟨.of_isIso e.hom, (Scheme.homeoOfIso e).subsingleton_congr.mp hS⟩⟩
  let P : MorphismProperty Scheme.{u} :=
    fun X Y _ ↦ R Y → TauCeti.AlgebraicGeometry.IsRegular X
  have : P.RespectsIso := RespectsIso.mk P
    (fun e _ h hY ↦ have := h hY; TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion e.hom)
    (fun e _ h hY ↦ h (R.prop_of_iso e.symm hY))
  have : IsZariskiLocalAtSource P := IsZariskiLocalAtSource.mk'
    (fun _ U hf hY ↦ have := hf hY; inferInstanceAs (TauCeti.AlgebraicGeometry.IsRegular U))
    (fun {X _} _ {_} U hU hf hY ↦ (TauCeti.AlgebraicGeometry.isRegular_iff_openCover
      (X.openCoverOfIsOpenCover U hU)).mpr fun i ↦ hf i hY)
  have hfun : (fun (X Y : Scheme.{u}) (_ : X ⟶ Y) ↦
        IsIntegral Y → Subsingleton Y → TauCeti.AlgebraicGeometry.IsRegular X) = P :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
      propext ⟨fun h ⟨hI, hS⟩ ↦ h hI hS, fun h hI hS ↦ h ⟨hI, hS⟩⟩
  have heq : @GeometricallyRegular.{u} = MorphismProperty.universally P := by
    rw [GeometricallyRegular.eq_geometrically, geometrically_eq_universally, hfun]
  exact heq ▸ universally_isZariskiLocalAtSource P

/-- Precomposing a geometrically regular morphism `g : Y ⟶ Z` with an open immersion `f : X ⟶ Y`
yields a geometrically regular morphism `f ≫ g`. -/
theorem GeometricallyRegular.comp_of_isOpenImmersion (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [GeometricallyRegular g] : GeometricallyRegular (f ≫ g) :=
  IsZariskiLocalAtSource.comp ‹_› f

/-- Low-priority instance for precomposing a geometrically regular morphism with an open
immersion. -/
instance (priority := low) instGeometricallyRegularCompOfIsOpenImmersion (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [GeometricallyRegular g] : GeometricallyRegular (f ≫ g) :=
  GeometricallyRegular.comp_of_isOpenImmersion f g

/-- Zariski open-cover characterization of `AlgebraicGeometry.GeometricallyRegular` on the
source. -/
theorem geometricallyRegular_iff_of_openCover (f : X ⟶ Y) (𝒰 : X.OpenCover) :
    GeometricallyRegular f ↔ ∀ i, GeometricallyRegular (𝒰.f i ≫ f) :=
  IsZariskiLocalAtSource.iff_of_openCover 𝒰

/-- If `X` is geometrically regular over a one-point integral base `S` (such as `Spec K` for a
field `K`), then `X` is a regular scheme. -/
theorem GeometricallyRegular.isRegular_of_subsingleton (f : X ⟶ S) [hf : GeometricallyRegular f]
    [IsIntegral S] [Subsingleton S] : TauCeti.AlgebraicGeometry.IsRegular X :=
  self_of_isIntegral_of_geometrically hf.geometrically_isRegular

/-- Every smooth morphism of schemes is geometrically regular. -/
instance (priority := low) instGeometricallyRegularOfSmooth (f : X ⟶ Y) [Smooth f] :
    GeometricallyRegular f := by
  rw [geometricallyRegular_iff, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K _ y
  exact TauCeti.AlgebraicGeometry.IsRegular.of_smooth (pullback.snd f y)

/-- Every étale morphism of schemes is geometrically regular. -/
instance (priority := low) instGeometricallyRegularOfEtale (f : X ⟶ Y) [Etale f] :
    GeometricallyRegular f :=
  have : Smooth f := inferInstance
  inferInstance

/-- Every open immersion of schemes is geometrically regular. -/
instance (priority := low) instGeometricallyRegularOfIsOpenImmersion (f : X ⟶ Y)
    [IsOpenImmersion f] : GeometricallyRegular f :=
  have : Etale f := inferInstance
  inferInstance

/-- Every isomorphism of schemes is geometrically regular. -/
instance (priority := low) instGeometricallyRegularOfIsIso (f : X ⟶ Y) [IsIso f] :
    GeometricallyRegular f :=
  have : IsOpenImmersion f := inferInstance
  inferInstance

/-- Every geometric fiber over a field of a geometrically regular morphism `f : X ⟶ Y` is a normal
scheme (`TauCeti.AlgebraicGeometry.IsNormalScheme`). -/
theorem GeometricallyRegular.geometrically_isNormalScheme (f : X ⟶ Y) [GeometricallyRegular f] :
    geometrically TauCeti.AlgebraicGeometry.IsNormalScheme f :=
  fun _ _ y _ fst snd h ↦
    have := GeometricallyRegular.geometrically_isRegular y fst snd h
    inferInstance

/-- Every geometrically regular morphism of schemes is geometrically normal
(`AlgebraicGeometry.GeometricallyNormal`). -/
instance (priority := low) instGeometricallyNormalOfGeometricallyRegular (f : X ⟶ Y)
    [GeometricallyRegular f] : GeometricallyNormal f :=
  ⟨GeometricallyRegular.geometrically_isNormalScheme f⟩

/-- Every geometrically regular morphism of schemes is geometrically reduced. -/
instance (priority := low) instGeometricallyReducedOfGeometricallyRegular (f : X ⟶ Y)
    [GeometricallyRegular f] : GeometricallyReduced f where
  geometrically_isReduced _ _ y _ fst snd h :=
    have := GeometricallyRegular.geometrically_isRegular y fst snd h
    inferInstance

/-- Every morphism of schemes that is both geometrically regular and geometrically connected is
geometrically integral. -/
instance (priority := low) instGeometricallyIntegralOfGeometricallyRegular (f : X ⟶ Y)
    [GeometricallyRegular f] [GeometricallyConnected f] : GeometricallyIntegral f where
  geometrically_isIntegral _ _ y _ fst snd h :=
    have := GeometricallyRegular.geometrically_isRegular y fst snd h
    have := GeometricallyConnected.geometrically_connectedSpace y fst snd h
    TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk _

private lemma of_postcomp_isOpenImmersion {A B C : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C)
    [IsOpenImmersion h] [GeometricallyRegular (g ≫ h)] : GeometricallyRegular g := by
  let P : MorphismProperty Scheme.{u} := @GeometricallyRegular.{u}
  have hp : P.HasOfPostcompProperty @IsOpenImmersion :=
    hasOfPostcompProperty_isOpenImmersion_of_morphismRestrict P
      fun f U hf ↦ @instGeometricallyRegularMorphismRestrict _ _ f U hf
  exact hp.of_postcomp g h inferInstance ‹_›

private lemma isRegularRing_fiber_of_geometricallyRegular_Spec {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    [hf : GeometricallyRegular (Spec.map (CommRingCat.ofHom (algebraMap R S)))]
    (p : Ideal R) [p.IsPrime] : IsRegularRing (p.Fiber S) := by
  let q : PrimeSpectrum R := ⟨p, ‹_›⟩
  have hfib : TauCeti.AlgebraicGeometry.IsRegular
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber q) :=
    hf.geometrically_isRegular _ _ _ (.of_hasPullback _ _)
  have hSpec : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of (p.Fiber S))) :=
    (Iso.isRegular_iff (Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R S q))).mp hfib
  exact (TauCeti.AlgebraicGeometry.isRegular_Spec_iff (.of (p.Fiber S))).mp hSpec

/-- **Ascent of regularity along flat geometrically regular morphisms.** If `f : X ⟶ Y` is flat and
geometrically regular, `Y` is a regular scheme, and `X` is locally Noetherian, then `X` is a
regular scheme. -/
theorem GeometricallyRegular.isRegular_of_flat (f : X ⟶ Y) [GeometricallyRegular f] [Flat f]
    [TauCeti.AlgebraicGeometry.IsRegular Y] [IsLocallyNoetherian X] :
    TauCeti.AlgebraicGeometry.IsRegular X := by
  refine TauCeti.AlgebraicGeometry.isRegular_iff_forall_exists_affineOpens.mpr fun x ↦ ?_
  obtain ⟨V, hV, hfxV, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (f x))
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (f.mem_preimage.mpr hfxV)
  refine ⟨⟨U, hU⟩, hxU, ?_⟩
  let φ := f.appLE V U hUV
  algebraize [φ.hom]
  have : IsRegularRing Γ(Y, V) := TauCeti.AlgebraicGeometry.IsRegular.component_regular ⟨V, hV⟩
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Module.Flat Γ(Y, V) Γ(X, U) :=
    HasRingHomProperty.appLE @Flat f ‹_› ⟨V, hV⟩ ⟨U, hU⟩ hUV
  refine TauCeti.IsRegularRing.of_flat_of_isRegularRing_fiber (R := Γ(Y, V)) fun p hp ↦ ?_
  have := hU.isOpenImmersion_fromSpec
  have := hV.isOpenImmersion_fromSpec
  have hg : GeometricallyRegular (Spec.map φ) := by
    have : GeometricallyRegular (Spec.map φ ≫ hV.fromSpec) := by
      rw [IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV]
      exact IsZariskiLocalAtSource.comp ‹_› hU.fromSpec
    exact of_postcomp_isOpenImmersion (Spec.map φ) hV.fromSpec
  have : GeometricallyRegular (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) Γ(X, U)))) := by
    have heq : Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) Γ(X, U))) = Spec.map φ := by
      congr 1
    exact heq ▸ hg
  exact isRegularRing_fiber_of_geometricallyRegular_Spec p

end MorphismPropertyAPI

end AlgebraicGeometry

/-! ### Commutative-Algebra Regularity under Purely Inseparable Extensions and Smoothness -/

namespace Excellence

section CommutativeAlgebra

universe u v

private lemma isReduced_of_isRegularRing (R : Type*) [CommRing R] [IsRegularRing R] :
    IsReduced R :=
  isReduced_ofLocalizationMaximal R fun p _ ↦
    let _ : IsRegularLocalRing (Localization.AtPrime p) :=
      IsRegularRing.isRegularLocalRing_localization p
    inferInstance

private lemma isRegularLocalRing_of_flat_ringHom
    {A C : Type*} [CommRing A] [CommRing C] [IsRegularRing A] [IsNoetherianRing C]
    (φ : A →+* C) (hφ : φ.Flat) (Q : Ideal C) [Q.IsPrime]
    (hPQ : (Q.comap φ).map φ = Q) : IsRegularLocalRing (Localization.AtPrime Q) := by
  algebraize [φ]
  have : Module.Flat A C := RingHom.flat_algebraMap_iff.mp hφ
  let P : Ideal A := Q.comap (algebraMap A C)
  have : P.IsPrime := Ideal.IsPrime.comap (algebraMap A C)
  have : Q.LiesOver P := ⟨rfl⟩
  have : IsRegularLocalRing (Localization.AtPrime P) :=
    IsRegularRing.isRegularLocalRing_localization P
  let _ := Localization.AtPrime.algebraOfLiesOver P Q
  refine TauCeti.IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq
    (R := Localization.AtPrime P) ?_
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P),
    ← IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q),
    Ideal.map_map,
    ← IsScalarTower.algebraMap_eq A (Localization.AtPrime P) (Localization.AtPrime Q),
    IsScalarTower.algebraMap_eq A C (Localization.AtPrime Q), ← Ideal.map_map]
  exact congrArg (Ideal.map (algebraMap C (Localization.AtPrime Q))) hPQ

private lemma isRegularLocalRing_of_purelyInseparable_subextension
    {k E K B : Type*} [Field k] [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
    [IsScalarTower k E K] [CommRing B] [Algebra k B] [IsRegularRing (E ⊗[k] B)]
    [IsNoetherianRing (K ⊗[k] B)] (Q : Ideal (K ⊗[k] B)) [Q.IsPrime]
    (hPQ : (Q.comap (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k E K) (AlgHom.id k B) :
      E ⊗[k] B →+* K ⊗[k] B)).map
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k E K) (AlgHom.id k B) :
        E ⊗[k] B →+* K ⊗[k] B) = Q) :
    IsRegularLocalRing (Localization.AtPrime Q) :=
  isRegularLocalRing_of_flat_ringHom _
    (RingHom.Flat.tensorProductMap (R := k) (S := k)
      (f := IsScalarTower.toAlgHom k E K) (g := AlgHom.id k B)
      (RingHom.flat_algebraMap_iff.mpr inferInstance) (.id _)) Q hPQ

/-- If `B` is a geometrically regular `k`-algebra and `K / k` is an arbitrary (not necessarily
finite) purely inseparable field extension such that `K ⊗[k] B` is Noetherian, then `K ⊗[k] B` is a
regular ring. -/
theorem GeometricallyRegular.isRegularRing_tensorProduct_of_isPurelyInseparable_of_isNoetherian
    (k : Type u) (K : Type*) (B : Type v) [Field k] [Field K] [Algebra k K]
    [IsPurelyInseparable k K] [CommRing B] [Algebra k B]
    [TauCeti.Excellence.GeometricallyRegular k B]
    [IsNoetherianRing (K ⊗[k] B)] : IsRegularRing (K ⊗[k] B) := by
  refine isRegularRing_iff.mpr fun Q hQ ↦ ?_
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian Q : Q.FG)
  obtain ⟨M', hM'fin, hsM'⟩ :=
    TensorProduct.exists_finite_submodule_left_of_setFinite (s : Set (K ⊗[k] B)) s.finite_toSet
  obtain ⟨t, ht⟩ := hM'fin.fg_top
  let E : IntermediateField k K := IntermediateField.adjoin k (Subtype.val '' (t : Set M'))
  have : FiniteDimensional k E :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ IsPurelyInseparable.isIntegral' k x
  have : IsPurelyInseparable k E := IsPurelyInseparable.tower_bot k E K
  have : IsRegularRing (E ⊗[k] B) :=
    TauCeti.Excellence.GeometricallyRegular.isRegularRing_tensorProduct' E
  have hM'le : M' ≤ E.toSubalgebra.toSubmodule := by
    intro x hx
    have hxt : (⟨x, hx⟩ : M') ∈ Submodule.span k (t : Set M') := by
      rw [ht]; trivial
    have hxim : x ∈ Submodule.map M'.subtype (Submodule.span k (t : Set M')) :=
      ⟨⟨x, hx⟩, hxt, rfl⟩
    rw [Submodule.map_span] at hxim
    exact Submodule.span_le.mpr (fun _ hy ↦ IntermediateField.subset_adjoin k _ hy) hxim
  refine isRegularLocalRing_of_purelyInseparable_subextension (E := E) Q ?_
  refine le_antisymm Ideal.map_comap_le ?_
  have hsub : (s : Set (K ⊗[k] B)) ⊆ Q := by rw [← hs]; exact Ideal.subset_span
  intro x hx
  rw [← hs] at hx
  refine Ideal.span_le.mpr (fun z hz ↦ ?_) hx
  obtain ⟨w, rfl⟩ := hsM' hz
  obtain ⟨w', hw'⟩ : ∃ w' : E ⊗[k] B,
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (↥E) K) (AlgHom.id k B) w' =
        M'.subtype.rTensor B w :=
    TensorProduct.inductionOn (motive := fun w ↦ ∃ w' : E ⊗[k] B,
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (↥E) K) (AlgHom.id k B) w' =
          M'.subtype.rTensor B w) w
      (fun m b ↦ ⟨(⟨m.1, hM'le m.2⟩ : E) ⊗ₜ[k] b, by simp⟩)
      (fun x y ⟨x', hx'⟩ ⟨y', hy'⟩ ↦
        ⟨x' + y', by rw [map_add, map_add, hx', hy']⟩)
  rw [← hw']
  refine Ideal.mem_map_of_mem _ ?_
  rw [Ideal.mem_comap]
  change Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (↥E) K) (AlgHom.id k B) w' ∈ Q
  rw [hw']
  exact hsub hz

/-- Every geometrically regular `k`-algebra `B` is geometrically reduced over `k`
(`Algebra.IsGeometricallyReduced k B`), with no finite-type assumption on `B`. -/
scoped instance (priority := low) GeometricallyRegular.isGeometricallyReduced
    (k : Type u) (B : Type v) [Field k] [CommRing B] [Algebra k B]
    [TauCeti.Excellence.GeometricallyRegular k B] :
    Algebra.IsGeometricallyReduced k B := by
  let L := AlgebraicClosure k
  let P : Type u := perfectClosure k L
  have : Algebra.IsAlgebraic P L := Algebra.IsAlgebraic.tower_top (K := k) P
  have : Algebra.IsSeparable P L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hRedBP : IsReduced (B ⊗[k] P) := by
    refine IsReduced.tensorProduct_of_flat_of_forall_fg fun C hC ↦ ?_
    obtain ⟨s, hs⟩ := hC
    let E : IntermediateField k P := IntermediateField.adjoin k (s : Set P)
    have : FiniteDimensional k E :=
      IntermediateField.finiteDimensional_adjoin fun x _ ↦ IsPurelyInseparable.isIntegral' k x
    have : IsPurelyInseparable k E := IsPurelyInseparable.tower_bot k E P
    have hCE : C ≤ E.toSubalgebra := by
      rw [← hs, Algebra.adjoin_le_iff]
      exact fun x hx ↦ IntermediateField.subset_adjoin k (s : Set P) hx
    have : IsRegularRing (E ⊗[k] B) :=
      TauCeti.Excellence.GeometricallyRegular.isRegularRing_tensorProduct' E
    have : IsReduced (E ⊗[k] B) := isReduced_of_isRegularRing (E ⊗[k] B)
    have : IsReduced (B ⊗[k] E) :=
      isReduced_of_injective (Algebra.TensorProduct.comm k B E)
        (Algebra.TensorProduct.comm k B E).injective
    exact isReduced_of_injective
      (Algebra.TensorProduct.map (AlgHom.id k B) (Subalgebra.inclusion hCE))
      (TensorProduct.map_injective_of_flat_flat _ _ Function.injective_id
        (Subalgebra.inclusion_injective hCE))
  have : IsReduced (P ⊗[k] B) :=
    isReduced_of_injective (Algebra.TensorProduct.comm k P B)
      (Algebra.TensorProduct.comm k P B).injective
  have : IsReduced (L ⊗[k] B) :=
    TauCeti.isReduced_tensorProduct_of_isReduced_of_isSeparable k (E := P) (F := L) B
  exact Algebra.IsGeometricallyReduced.of_isReduced_tensorProduct L

private lemma smooth_of_perfectField_of_isRegularRing {P A : Type*}
    [Field P] [PerfectField P] [CommRing A] [Algebra P A] [Algebra.FiniteType P A]
    [IsRegularRing A] : Algebra.Smooth P A := by
  have : Algebra.FinitePresentation P A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FormallySmooth P A := by
    rw [← Algebra.smoothLocus_eq_univ_iff]
    refine Set.eq_univ_iff_forall.mpr fun q ↦ ?_
    have : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
      IsRegularRing.isRegularLocalRing_localization q.asIdeal
    have : Algebra.EssFiniteType P (Localization.AtPrime q.asIdeal) :=
      .comp P A (Localization.AtPrime q.asIdeal)
    have : Algebra.FormallySmooth P (IsLocalRing.ResidueField (Localization.AtPrime q.asIdeal)) :=
      TauCeti.formallySmooth_of_perfectField
    exact TauCeti.formallySmooth_of_isRegularLocalRing
  exact ⟨inferInstance, inferInstance⟩

private lemma smooth_of_geometricallyRegular_of_perfectField_baseChange
    {k : Type u} {B : Type v} (P : Type u) [Field k] [Field P] [Algebra k P] [PerfectField P]
    [IsPurelyInseparable k P] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [TauCeti.Excellence.GeometricallyRegular k B] : Algebra.Smooth k B := by
  let _ : Algebra P (P ⊗[k] B) := Algebra.TensorProduct.leftAlgebra
  have : IsNoetherianRing (P ⊗[k] B) := Algebra.FiniteType.isNoetherianRing P (P ⊗[k] B)
  have : IsRegularRing (P ⊗[k] B) :=
    GeometricallyRegular.isRegularRing_tensorProduct_of_isPurelyInseparable_of_isNoetherian k P B
  have : Algebra.Smooth P (P ⊗[k] B) := smooth_of_perfectField_of_isRegularRing
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat P

/-- **Grothendieck's affine smoothness criterion.** A finite-type `k`-algebra `B` over a field `k`
is smooth over `k` if and only if it is geometrically regular over `k`
(`TauCeti.Excellence.GeometricallyRegular k B`). -/
theorem smooth_iff_geometricallyRegular_of_finiteType {k : Type u} {B : Type v}
    [Field k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B] :
    Algebra.Smooth k B ↔ TauCeti.Excellence.GeometricallyRegular k B :=
  ⟨fun _ ↦ inferInstance, fun _ ↦
    smooth_of_geometricallyRegular_of_perfectField_baseChange
      (perfectClosure k (AlgebraicClosure k))⟩

end CommutativeAlgebra

end Excellence

/-! ### Affine Bridge, Grothendieck's 5-Way Scheme TFAE, and Global Fiberwise Smoothness -/

namespace AlgebraicGeometry

universe u

section SmoothnessCriterion

/-- If `Spec B ⟶ Spec k` is geometrically regular as a morphism of schemes, then `B` is a
geometrically regular `k`-algebra (`TauCeti.Excellence.GeometricallyRegular k B`), with no
finite-type hypothesis on `B`. -/
theorem GeometricallyRegular.geometricallyRegular_algebra {k B : Type u}
    [Field k] [CommRing B] [Algebra k B]
    [GeometricallyRegular (Spec.map (CommRingCat.ofHom (algebraMap k B)))] :
    TauCeti.Excellence.GeometricallyRegular k B := by
  have hReg (E : Type u) [Field E] [Algebra k E] : IsRegularRing (E ⊗[k] B) := by
    have hpb : TauCeti.AlgebraicGeometry.IsRegular
        (pullback (Spec.map (CommRingCat.ofHom (algebraMap k B)))
          (Spec.map (CommRingCat.ofHom (algebraMap k E)))) :=
      pullback_of_geometrically GeometricallyRegular.geometrically_isRegular E _
    have hSpec : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of (B ⊗[k] E))) :=
      (Iso.isRegular_iff (pullbackSpecIso k B E)).mp hpb
    have : IsRegularRing (B ⊗[k] E) :=
      (TauCeti.AlgebraicGeometry.isRegular_Spec_iff (.of (B ⊗[k] E))).mp hSpec
    exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k B E).toRingEquiv
  have : IsRegularRing B := by
    have := hReg k
    exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.lid k B).toRingEquiv
  exact ⟨inferInstance, fun E _ _ _ _ ↦ hReg E⟩

/-- For a finite-type `k`-algebra `B` over a field `k`, `Spec B ⟶ Spec k` is smooth if and only if
it is geometrically regular. -/
theorem smooth_Spec_iff_geometricallyRegular {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k B))) ↔
      GeometricallyRegular (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  have : TauCeti.Excellence.GeometricallyRegular k B :=
    GeometricallyRegular.geometricallyRegular_algebra
  have : Algebra.Smooth k B :=
    Excellence.smooth_iff_geometricallyRegular_of_finiteType.mpr inferInstance
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)

/-- For a finite-type `k`-algebra `B` over a field `k`, `Spec B ⟶ Spec k` is geometrically regular
as a morphism of schemes if and only if `B` is geometrically regular as a `k`-algebra
(`TauCeti.Excellence.GeometricallyRegular k B`). -/
theorem geometricallyRegular_Spec_iff_of_finiteType {k B : Type u} [Field k] [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] :
    GeometricallyRegular (Spec.map (CommRingCat.ofHom (algebraMap k B))) ↔
      TauCeti.Excellence.GeometricallyRegular k B := by
  rw [← smooth_Spec_iff_geometricallyRegular, HasRingHomProperty.Spec_iff (P := @Smooth),
    CommRingCat.hom_ofHom, RingHom.smooth_algebraMap,
    Excellence.smooth_iff_geometricallyRegular_of_finiteType]

private lemma smooth_of_smooth_baseChange_field {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (hfK : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :
    Smooth f := by
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : Surjective g := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : Flat g := HasRingHomProperty.Spec_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : QuasiCompact g := ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩
  have : RespectsIso (@Smooth : MorphismProperty Scheme.{u}) :=
    IsStableUnderBaseChange.respectsIso
  have hfK' : Smooth (pullback.fst g f) := by
    have heq : (pullbackSymmetry f g).inv ≫ pullback.snd f g = pullback.fst g f :=
      pullbackSymmetry_inv_comp_snd f g
    rw [← heq]
    exact MorphismProperty.RespectsIso.precomp (@Smooth : MorphismProperty Scheme.{u})
      (pullbackSymmetry f g).inv _ hfK
  exact MorphismProperty.of_pullback_fst_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := g) (g := f)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hfK'

private lemma smooth_of_isRegular_pullback_perfectField {k K : Type u}
    [Field k] [Field K] [PerfectField K] [Algebra k K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [TauCeti.AlgebraicGeometry.IsRegular
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))] :
    Smooth f :=
  smooth_of_smooth_baseChange_field (K := K) f
    (Scheme.Hom.smooth_of_isRegularLocalRing_stalk
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))

private lemma smooth_of_forall_purelyInseparable_isRegular {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (h : ∀ (E : Type u) [Field E] [Algebra k E] [Module.Finite k E] [IsPurelyInseparable k E],
      TauCeti.AlgebraicGeometry.IsRegular
        (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E))))) :
    Smooth f := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  refine top_unique fun x _ ↦ ?_
  obtain ⟨R, g, hg, y, φ, hφ, rfl, hft⟩ := f.exists_isOpenImmersion_finiteType x
  have hSmoothSpec : Smooth (Spec.map φ) := by
    algebraize [φ.hom]
    have hφ_alg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
      rw [← hφ]; rfl
    have hReg (E : Type u) [Field E] [Algebra k E] [Module.Finite k E] [IsPurelyInseparable k E] :
        IsRegularRing (E ⊗[k] R) := by
      have hpb := h E
      obtain ⟨ι, hι, -⟩ :=
        TauCeti.AlgebraicGeometry.exists_isOpenImmersion_tensorProduct_of_isPullback
          (k := k) (A := R) (K := E) hφ_alg
          (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap k E))))
      have hSpec : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of (R ⊗[k] E))) :=
        TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion ι
      have : IsRegularRing (R ⊗[k] E) :=
        (TauCeti.AlgebraicGeometry.isRegular_Spec_iff (.of (R ⊗[k] E))).mp hSpec
      exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k R E).toRingEquiv
    have : IsRegularRing R := by
      have := hReg k
      exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.lid k R).toRingEquiv
    have : TauCeti.Excellence.GeometricallyRegular k R := ⟨inferInstance, fun E _ _ _ _ ↦ hReg E⟩
    have hSmoothR : Algebra.Smooth k R :=
      Excellence.smooth_iff_geometricallyRegular_of_finiteType.mpr inferInstance
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr hSmoothR)
  have : Smooth (g ≫ f) := hφ ▸ hSmoothSpec
  have hy : y ∈ (g ≫ f).smoothLocus := (Scheme.Hom.smoothLocus_eq_top (g ≫ f)).ge trivial
  rwa [← g.preimage_smoothLocus_eq f] at hy

/-- **Grothendieck's 5-way TFAE characterizing smoothness over a field.** For a morphism
`f : X ⟶ Spec k` locally of finite type over a field `k`, the following are equivalent:
1. `f` is smooth (`Smooth f`);
2. `f` is geometrically regular (`GeometricallyRegular f`);
3. the base change `X ×[Spec k] Spec k̄` to the algebraic closure `AlgebraicClosure k` is regular;
4. the base change `X ×[Spec k] Spec k^{p^{-∞}}` to `perfectClosure k (AlgebraicClosure k)` is
   regular;
5. for every finite purely inseparable field extension `E / k`, `X ×[Spec k] Spec E` is regular. -/
theorem GeometricallyRegular.tfae_smooth_of_locallyOfFiniteType {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    List.TFAE
      [Smooth f,
       GeometricallyRegular f,
       TauCeti.AlgebraicGeometry.IsRegular
         (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))),
       TauCeti.AlgebraicGeometry.IsRegular
         (pullback f
           (Spec.map (CommRingCat.ofHom (algebraMap k (perfectClosure k (AlgebraicClosure k)))))),
       ∀ (E : Type u) [Field E] [Algebra k E] [Module.Finite k E] [IsPurelyInseparable k E],
         TauCeti.AlgebraicGeometry.IsRegular
           (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E))))] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun h ↦
    pullback_of_geometrically h.geometrically_isRegular (AlgebraicClosure k) _
  tfae_have 3 → 1 := fun _ ↦
    smooth_of_isRegular_pullback_perfectField (K := AlgebraicClosure k) f
  tfae_have 2 → 4 := fun h ↦
    pullback_of_geometrically h.geometrically_isRegular
      (perfectClosure k (AlgebraicClosure k)) _
  tfae_have 4 → 1 := fun _ ↦
    smooth_of_isRegular_pullback_perfectField
      (K := perfectClosure k (AlgebraicClosure k)) f
  tfae_have 2 → 5 := fun h E _ _ _ _ ↦
    pullback_of_geometrically h.geometrically_isRegular E _
  tfae_have 5 → 1 := fun h ↦ smooth_of_forall_purelyInseparable_isRegular f h
  tfae_finish

/-- A morphism `f : X ⟶ Spec k` locally of finite type over a field `k` is smooth if and only if
it is geometrically regular. -/
theorem smooth_iff_geometricallyRegular_of_locallyOfFiniteType {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    Smooth f ↔ GeometricallyRegular f :=
  (GeometricallyRegular.tfae_smooth_of_locallyOfFiniteType f).out 1 2

/-- A morphism `f : X ⟶ Spec k` locally of finite type over a field `k` is smooth if and only if
its base change to `AlgebraicClosure k` is a regular scheme. -/
theorem smooth_iff_isRegular_algebraicClosure_of_locallyOfFiniteType {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    Smooth f ↔ TauCeti.AlgebraicGeometry.IsRegular
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) :=
  (GeometricallyRegular.tfae_smooth_of_locallyOfFiniteType f).out 1 3

/-- A morphism `f : X ⟶ Spec k` locally of finite type over a field `k` is smooth if and only if
its base change to `perfectClosure k (AlgebraicClosure k)` is a regular scheme. -/
theorem smooth_iff_isRegular_perfectClosure_of_locallyOfFiniteType {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    Smooth f ↔ TauCeti.AlgebraicGeometry.IsRegular
      (pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap k (perfectClosure k (AlgebraicClosure k)))))) :=
  (GeometricallyRegular.tfae_smooth_of_locallyOfFiniteType f).out 1 4

/-- **Global fiberwise smoothness criterion.** A flat morphism of schemes `f : X ⟶ S` locally of
finite presentation is smooth if and only if it is geometrically regular. -/
theorem smooth_iff_geometricallyRegular {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] [Flat f] :
    Smooth f ↔ GeometricallyRegular f := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  refine Smooth.of_smooth_fiberToSpecResidueField f fun s ↦ ?_
  have hft : LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) inferInstance
  have hgr : GeometricallyRegular (f.fiberToSpecResidueField s) :=
    instGeometricallyRegularFiberToSpecResidueField f s
  exact (@smooth_iff_geometricallyRegular_of_locallyOfFiniteType (S.residueField s) _ _
    (f.fiberToSpecResidueField s) hft).mpr hgr

end SmoothnessCriterion

/-! ### Explicit `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

/-- Over any field `k`, the affine line `Spec k[X]` is a nontrivial scheme whose structure morphism
`Spec k[X] ⟶ Spec k` is smooth of relative dimension `1`, smooth, and geometrically regular. -/
theorem geometricallyRegular_Spec_polynomial (k : Type u) [Field k] :
    Nontrivial (Spec (.of k[X])) ∧
      SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) ∧
      Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) ∧
      GeometricallyRegular (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) := by
  have hNontriv : Nontrivial (Spec (.of k[X])) := by
    refine ⟨⟨Ideal.span {Polynomial.X}, Ideal.span_singleton_prime Polynomial.X_ne_zero |>.mpr
      Polynomial.prime_X⟩,
      ⟨Ideal.span {Polynomial.X - 1}, Ideal.span_singleton_prime
        (Polynomial.X_sub_C_ne_zero 1) |>.mpr (Polynomial.irreducible_X_sub_C (1 : k)).prime⟩, ?_⟩
    intro h
    have heq : (Ideal.span {Polynomial.X} : Ideal k[X]) =
        Ideal.span {Polynomial.X - (1 : k[X])} := congrArg PrimeSpectrum.asIdeal h
    have hmem : (Polynomial.X : k[X]) ∈ Ideal.span {Polynomial.X - (1 : k[X])} := by
      rw [← heq]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have hval := congrArg (Polynomial.eval (1 : k)) hq
    simp at hval
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 k (MvPolynomial Unit k) := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k Unit
  have hStd : Algebra.IsStandardSmoothOfRelativeDimension 1 k k[X] :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv k Unit)
  have hDim1 : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) :=
    HasRingHomProperty.Spec_iff.mpr
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
        (algebraMap k k[X])
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mpr hStd))
  have hSmooth : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) :=
    SmoothOfRelativeDimension.smooth 1 _
  exact ⟨hNontriv, hDim1, hSmooth, inferInstance⟩

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma not_exists_sq_eq_ratFunc_X :
    ∀ b : RatFunc (ZMod 2), b ^ 2 ≠ (RatFunc.X : RatFunc (ZMod 2)) := by
  intro b hb
  have h0 : b ≠ 0 := by
    rintro rfl
    have : (0 : RatFunc (ZMod 2)).intDegree = (RatFunc.X : RatFunc (ZMod 2)).intDegree := by
      simpa using congrArg RatFunc.intDegree hb
    simp at this
  have hdeg : (b ^ 2).intDegree = 2 * b.intDegree := by
    rw [sq, RatFunc.intDegree_mul h0 h0, two_mul]
  rw [hb, RatFunc.intDegree_X] at hdeg
  omega

private lemma irreducible_X_sq_sub_C_ratFunc_X :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : RatFunc (ZMod 2)) :
      Polynomial (RatFunc (ZMod 2))) :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_two not_exists_sq_eq_ratFunc_X

/-- Irreducibility fact for $X^2 - t \in \mathbb{F}_2(t)[X]$. -/
scoped instance instFactIrreducibleXSqSubCRatFuncX : Fact (Irreducible
    (Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : RatFunc (ZMod 2)) :
      Polynomial (RatFunc (ZMod 2)))) :=
  ⟨irreducible_X_sq_sub_C_ratFunc_X⟩

/-- The purely inseparable degree-2 field extension `L = k[x] / (x^2 - t)` of the imperfect
rational function field `k = 𝔽₂(t)`. -/
noncomputable abbrev ImperfectInseparableExtension : Type :=
  AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : RatFunc (ZMod 2)) :
    Polynomial (RatFunc (ZMod 2)))

private lemma finiteDimensional_imperfectInseparableExtension :
    FiniteDimensional (RatFunc (ZMod 2)) ImperfectInseparableExtension :=
  PowerBasis.finite (AdjoinRoot.powerBasis irreducible_X_sq_sub_C_ratFunc_X.ne_zero)

private lemma not_geometricallyRegular_polynomial_imperfectInseparableExtension :
    ¬ TauCeti.Excellence.GeometricallyRegular (RatFunc (ZMod 2))
        (Polynomial ImperfectInseparableExtension) := by
  intro h
  let k₀ := RatFunc (ZMod 2)
  let p₀ : Polynomial k₀ := Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : k₀)
  have : FiniteDimensional k₀ ImperfectInseparableExtension :=
    finiteDimensional_imperfectInseparableExtension
  have : ExpChar k₀ 2 := inferInstanceAs (ExpChar (RatFunc (ZMod 2)) 2)
  have hroot_sq : (AdjoinRoot.root p₀ : ImperfectInseparableExtension) ^ 2 =
      algebraMap k₀ ImperfectInseparableExtension RatFunc.X := by
    rw [← sub_eq_zero]
    have h0 : Polynomial.aeval (AdjoinRoot.root p₀) p₀ = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa [p₀] using h0
  have : IsPurelyInseparable k₀ (IntermediateField.adjoin k₀ {AdjoinRoot.root p₀}) :=
    (IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem
      k₀ ImperfectInseparableExtension 2).mpr ⟨1, RatFunc.X, by simpa using hroot_sq.symm⟩
  have htop : IntermediateField.adjoin k₀ {AdjoinRoot.root p₀} = ⊤ :=
    IntermediateField.adjoin_root_eq_top p₀
  have : IsPurelyInseparable k₀ ImperfectInseparableExtension :=
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).isPurelyInseparable
  let f : ImperfectInseparableExtension →ₐ[k₀] Polynomial ImperfectInseparableExtension :=
    { toRingHom := Polynomial.C
      commutes' := fun _ ↦ rfl }
  have hsurj := TauCeti.Excellence.GeometricallyRegular.surjective_algebraMap_of_algHom
    ImperfectInseparableExtension f
  obtain ⟨b, hb⟩ := hsurj (AdjoinRoot.root p₀)
  have hb2 : algebraMap k₀ ImperfectInseparableExtension (b ^ 2) =
      algebraMap k₀ ImperfectInseparableExtension RatFunc.X := by
    rw [map_pow, hb, hroot_sq]
  exact not_exists_sq_eq_ratFunc_X b ((algebraMap k₀ ImperfectInseparableExtension).injective hb2)

/-- **Sharpness of geometric regularity over imperfect fields.** Over `k = RatFunc (ZMod 2)`, let
`L = ImperfectInseparableExtension` and `X₀ = Spec L[Y]`. Then `X₀` is a `[Nontrivial]` regular
scheme (`TauCeti.AlgebraicGeometry.IsRegular X₀`) locally of finite type over `Spec k`, yet its
structure morphism `X₀ ⟶ Spec k` is neither geometrically regular nor smooth. -/
theorem exists_nontrivial_isRegular_not_geometricallyRegular :
    let k := RatFunc (ZMod 2)
    let L := ImperfectInseparableExtension
    let f : Spec (.of L[X]) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k L[X]))
    Nontrivial (Spec (.of L[X])) ∧
      LocallyOfFiniteType f ∧
      TauCeti.AlgebraicGeometry.IsRegular (Spec (.of L[X])) ∧
      ¬ GeometricallyRegular f ∧
      ¬ Smooth f := by
  dsimp only
  let k := RatFunc (ZMod 2)
  let L := ImperfectInseparableExtension
  let f : Spec (.of L[X]) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k L[X]))
  have : FiniteDimensional k L := finiteDimensional_imperfectInseparableExtension
  have : Algebra.FiniteType k L[X] := Algebra.FiniteType.trans (S := L) inferInstance inferInstance
  have hft : LocallyOfFiniteType f :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hNontriv : Nontrivial (Spec (.of L[X])) := (geometricallyRegular_Spec_polynomial L).1
  have hReg : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of L[X])) := inferInstance
  have hNotGeom : ¬ GeometricallyRegular f := by
    rw [geometricallyRegular_Spec_iff_of_finiteType]
    exact not_geometricallyRegular_polynomial_imperfectInseparableExtension
  have hNotSmooth : ¬ Smooth f := fun hs ↦
    hNotGeom (inferInstanceAs (GeometricallyRegular f))
  exact ⟨hNontriv, hft, hReg, hNotGeom, hNotSmooth⟩

end Witnesses

end AlgebraicGeometry
