/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Normal
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component

/-!
# Geometrically and Universally Normal Morphisms, Locally Integral Schemes, and Wide Pullbacks

Under standard Lean axioms, this module develops relative normality, local integrality,
connected-component (`π₀`) pullback homeomorphisms, and finite wide-pullback
(`CategoryTheory.Limits.widePullback`) permanence on `Scheme`, building on
`TauCeti.AlgebraicGeometry.IsNormalScheme`:

1. `AlgebraicGeometry.GeometricallyNormal` and `AlgebraicGeometry.UniversallyNormal`: base-change
   and composition permanence, Zariski locality on source and target, open-immersion and étale
   inheritance, and `AlgebraicGeometry.GeometricallyIntegral.comp_of_flat_of_universallyOpen`.
2. `AlgebraicGeometry.IsLocallyIntegralScheme` and
   `AlgebraicGeometry.connectedComponentsPullbackHomeomorph`: Zariski locality,
   `IsIntegral X ↔ ConnectedSpace X ∧ IsLocallyIntegralScheme X`, locally Noetherian normal
   local integrality, and binary `π₀` pullback homeomorphisms.
3. Finite `Limits.widePullback` permanence along `WidePullback.base`, `WidePullback.π`, and
   `widePullbackMap` (with specializations and `connectedComponentsWidePullbackHomeomorph`),
   together with concrete positive and negative arithmetic witnesses.

## Main definitions

* `AlgebraicGeometry.GeometricallyNormal`: scheme morphisms whose geometric fibers over all fields
  are normal schemes.
* `AlgebraicGeometry.UniversallyNormal`: scheme morphisms whose base changes along arbitrary
  morphisms from normal schemes remain normal.
* `AlgebraicGeometry.IsLocallyIntegralScheme`: reduced schemes locally covered by preirreducible
  open subschemes.
* `AlgebraicGeometry.connectedComponentsPullbackHomeomorph`: canonical homeomorphism on
  `ConnectedComponents` induced by binary `pullback.map` of geometrically connected universally
  open morphisms.
* `AlgebraicGeometry.widePullbackMap` and
  `AlgebraicGeometry.connectedComponentsWidePullbackHomeomorph`: functorial morphism between finite
  wide fiber products over a base scheme and its induced `ConnectedComponents` homeomorphism.

## Main results

* `AlgebraicGeometry.GeometricallyNormal.eq_geometrically`,
  `AlgebraicGeometry.UniversallyNormal.eq_universally`,
  `AlgebraicGeometry.instUniversallyNormalOfEtale`, and
  `AlgebraicGeometry.GeometricallyIntegral.comp_of_flat_of_universallyOpen`.
* `AlgebraicGeometry.isIntegral_iff_connectedSpace_and_isLocallyIntegralScheme`,
  `AlgebraicGeometry.instIsLocallyIntegralSchemeOfIsNormalScheme`, and
  `AlgebraicGeometry.geometricallyConnected_pullbackMap`.
* `AlgebraicGeometry.widePullbackMap_mem`, `AlgebraicGeometry.widePullback_base_mem`,
  `AlgebraicGeometry.widePullback_π_mem_of_ne`, `AlgebraicGeometry.widePullback_π_mem`, and
  `AlgebraicGeometry.geometricallyNormal_widePullback_base_of_universallyNormal_ne`.

## References

* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der mathematischen Wissenschaften 166, Ch. I,
  §3-6, ISBN 978-3-540-05113-8.
* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. IV: Étude locale des
  schémas et des morphismes de schémas (Première partie)*][ega-iv-1] (1964), Publ. Math., Inst.
  Hautes Étud. Sci. 20, 101-355, doi:10.1007/bf02684747.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, xvi+496,
  Ch. II, §3-4, ISBN 0-387-90244-9, MR463157.

## Tags

scheme morphism, geometrically normal, universally normal, locally integral scheme, wide pullback,
connected components
-/

public section

open CategoryTheory MorphismProperty Limits TopologicalSpace
open scoped Polynomial

/-- A connected topological space locally covered by open preirreducible sets is irreducible. -/
theorem irreducibleSpace_of_connectedSpace_of_forall_exists_isPreirreducible
    {α : Type*} [TopologicalSpace α] [ConnectedSpace α]
    (hcov : ∀ x : α, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧ IsPreirreducible U) : IrreducibleSpace α := by
  refine { toPreirreducibleSpace := ⟨?_⟩, toNonempty := inferInstance }
  rw [isPreirreducible_iff_isClosed_union_isClosed]; intro z₁ z₂ hz₁ hz₂ hcov_z
  let U₁ : Set α := {x | ∃ V : Set α, IsOpen V ∧ IsPreirreducible V ∧ x ∈ V ∧ V ⊆ z₁}
  have hU₁_open : IsOpen U₁ := isOpen_iff_forall_mem_open.mpr fun _ ⟨V, hVo, hVp, hxV, hVz₁⟩ ↦
    ⟨V, fun _ hyV ↦ ⟨V, hVo, hVp, hyV, hVz₁⟩, hVo, hxV⟩
  have hU₁_closed : IsClosed U₁ := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hx
    obtain ⟨V, hVo, hxV, hVp⟩ := hcov x
    refine ⟨V, fun y hyV ⟨W, hWo, _, hyW, hWz₁⟩ ↦ hx ⟨V, hVo, hVp, hxV, ?_⟩, hVo, hxV⟩
    exact (isPreirreducible_iff_isClosed_union_isClosed.mp hVp z₁ Wᶜ hz₁ hWo.isClosed_compl
      fun v _ ↦ (Classical.em (v ∈ W)).imp (@hWz₁ v) id).resolve_right fun hVWc ↦ hVWc hyV hyW
  rcases isClopen_iff.mp ⟨hU₁_closed, hU₁_open⟩ with hU₁_empty | hU₁_univ
  · right; intro x _; obtain ⟨V, hVo, hxV, hVp⟩ := hcov x
    refine ((isPreirreducible_iff_isClosed_union_isClosed.mp hVp z₁ z₂ hz₁ hz₂
      ((Set.subset_univ V).trans hcov_z)).resolve_left fun hVz₁ ↦ ?_) hxV
    exact Set.eq_empty_iff_forall_notMem.mp hU₁_empty x ⟨V, hVo, hVp, hxV, hVz₁⟩
  · left; intro x _; obtain ⟨_, _, _, hxV, hVz₁⟩ : x ∈ U₁ := hU₁_univ ▸ Set.mem_univ x
    exact hVz₁ hxV

namespace AlgebraicGeometry

universe u

/-! ### Geometrically normal and universally normal morphisms -/

section GeometricallyAndUniversallyNormal

variable {X Y Z S : Scheme.{u}}
/-- Isomorphic schemes `X ≅ Y` are simultaneously normal (`IsNormalScheme`). -/
theorem Iso.isNormalScheme_iff (e : X ≅ Y) :
    TauCeti.AlgebraicGeometry.IsNormalScheme X ↔ TauCeti.AlgebraicGeometry.IsNormalScheme Y :=
  ⟨fun _ ↦ .of_isOpenImmersion e.inv, fun _ ↦ .of_isOpenImmersion e.hom⟩

/-- `TauCeti.AlgebraicGeometry.IsNormalScheme` is closed under scheme isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsNormalScheme :
    ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u})
      TauCeti.AlgebraicGeometry.IsNormalScheme := ⟨fun e _ ↦ .of_isOpenImmersion e.inv⟩

private instance [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Y] :
    TauCeti.AlgebraicGeometry.IsNormalScheme (X ⨿ Y) := by
  rw [TauCeti.AlgebraicGeometry.isNormalScheme_iff_openCover (coprodOpenCover.{u, 0} X Y)]
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> dsimp [coprodOpenCover] <;> infer_instance

/-- Every one-point integral scheme `B` is normal, being isomorphic to the spectrum of a field. -/
instance (priority := low) instIsNormalSchemeOfIsIntegralOfSubsingleton (B : Scheme.{u})
    [IsIntegral B] [Subsingleton B] : TauCeti.AlgebraicGeometry.IsNormalScheme B :=
  let := (isField_of_isIntegral_of_subsingleton B).toField; .of_isOpenImmersion B.isoSpec.hom

private lemma geometricallyIntegral_id (S : Scheme.{u}) : GeometricallyIntegral (𝟙 S) :=
  TauCeti.AlgebraicGeometry.geometricallyIntegral_of_isIso (𝟙 S)

private lemma geometricallyConnected_id (S : Scheme.{u}) : GeometricallyConnected (𝟙 S) :=
  ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun _ _ x ↦
    (asIso (pullback.snd (𝟙 S) x)).hom.homeomorph.connectedSpace_iff.mpr inferInstance⟩

/-- Smooth morphisms of schemes form a multiplicative `MorphismProperty`. -/
instance instIsMultiplicativeSmooth :
    MorphismProperty.IsMultiplicative (@Smooth : MorphismProperty Scheme.{u}) where
  id_mem W := SmoothOfRelativeDimension.smooth (n := 0) (f := 𝟙 W)

private lemma isZariskiLocalAtSource_universally_normal (R : ObjectProperty Scheme.{u})
    [R.IsClosedUnderIsomorphisms] :
    IsZariskiLocalAtSource (MorphismProperty.universally
      fun X Y _ ↦ R Y → TauCeti.AlgebraicGeometry.IsNormalScheme X) := by
  let P : MorphismProperty Scheme.{u} :=
    fun X Y _ ↦ R Y → TauCeti.AlgebraicGeometry.IsNormalScheme X
  have : P.RespectsIso := RespectsIso.mk P
    (fun e _ h hY ↦ have := h hY; TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion e.hom)
    (fun e _ h hY ↦ h (R.prop_of_iso e.symm hY))
  have : IsZariskiLocalAtSource P := IsZariskiLocalAtSource.mk'
    (fun _ U hf hY ↦ have := hf hY; inferInstanceAs (TauCeti.AlgebraicGeometry.IsNormalScheme U))
    (fun {X _} _ {_} U hU hf hY ↦ (TauCeti.AlgebraicGeometry.isNormalScheme_iff_openCover
      (X.openCoverOfIsOpenCover U hU)).mpr fun i ↦ hf i hY)
  exact universally_isZariskiLocalAtSource P

/-- A morphism of schemes `f : X ⟶ Y` is **geometrically normal** if every geometric fiber
`X ×[Y] Spec K` over a field `K` is a normal scheme (`TauCeti.AlgebraicGeometry.IsNormalScheme`). -/
class GeometricallyNormal (f : X ⟶ Y) : Prop where
  /-- Every geometric fiber of `f` over a field is a normal scheme. -/
  geometrically_isNormalScheme : geometrically TauCeti.AlgebraicGeometry.IsNormalScheme f

/-- Characterization of `AlgebraicGeometry.GeometricallyNormal` in terms of
`AlgebraicGeometry.geometrically` applied to `TauCeti.AlgebraicGeometry.IsNormalScheme`. -/
@[grind =] theorem geometricallyNormal_iff (f : X ⟶ Y) :
    GeometricallyNormal f ↔ geometrically TauCeti.AlgebraicGeometry.IsNormalScheme f :=
  ⟨fun h ↦ h.geometrically_isNormalScheme, fun h ↦ ⟨h⟩⟩

/-- A morphism of schemes `f : X ⟶ Y` is **universally normal** if base change along `f` preserves
normal schemes (`TauCeti.AlgebraicGeometry.IsNormalScheme`). -/
class UniversallyNormal (f : X ⟶ Y) : Prop where
  /-- Base change of any normal scheme along `f` is a normal scheme. -/
  isNormalScheme_pullback :
    ∀ ⦃Z : Scheme.{u}⦄ (g : Z ⟶ Y) [TauCeti.AlgebraicGeometry.IsNormalScheme Z],
      TauCeti.AlgebraicGeometry.IsNormalScheme (pullback f g)

/-- Characterization of `AlgebraicGeometry.UniversallyNormal` as preservation of
`TauCeti.AlgebraicGeometry.IsNormalScheme` under pullback along arbitrary morphisms into `Y`. -/
@[grind =] theorem universallyNormal_iff (f : X ⟶ Y) :
    UniversallyNormal f ↔
      ∀ ⦃Z : Scheme.{u}⦄ (g : Z ⟶ Y) [TauCeti.AlgebraicGeometry.IsNormalScheme Z],
        TauCeti.AlgebraicGeometry.IsNormalScheme (pullback f g) :=
  ⟨fun h ↦ h.isNormalScheme_pullback, fun h ↦ ⟨h⟩⟩

namespace GeometricallyNormal

/-- `AlgebraicGeometry.GeometricallyNormal` equals `geometrically` of `IsNormalScheme`. -/
theorem eq_geometrically :
    @GeometricallyNormal.{u} = geometrically TauCeti.AlgebraicGeometry.IsNormalScheme := by
  ext X Y f; exact geometricallyNormal_iff f

/-- `AlgebraicGeometry.GeometricallyNormal` is stable under base change. -/
instance instIsStableUnderBaseChange : IsStableUnderBaseChange @GeometricallyNormal.{u} :=
  eq_geometrically ▸ inferInstance

/-- `AlgebraicGeometry.GeometricallyNormal` respects scheme isomorphisms. -/
instance instRespectsIso : RespectsIso @GeometricallyNormal.{u} :=
  IsStableUnderBaseChange.respectsIso

/-- `AlgebraicGeometry.GeometricallyNormal` is Zariski-local at the target. -/
instance instIsZariskiLocalAtTarget : IsZariskiLocalAtTarget @GeometricallyNormal.{u} :=
  eq_geometrically ▸ inferInstance

/-- `AlgebraicGeometry.GeometricallyNormal` is Zariski-local at the source. -/
instance instIsZariskiLocalAtSource : IsZariskiLocalAtSource @GeometricallyNormal.{u} := by
  let R : ObjectProperty Scheme.{u} := fun Y ↦ IsIntegral Y ∧ Subsingleton Y
  have : R.IsClosedUnderIsomorphisms :=
    ⟨fun e ⟨hI, hS⟩ ↦ ⟨.of_isIso e.hom, (Scheme.homeoOfIso e).subsingleton_congr.mp hS⟩⟩
  have hfun : (fun (X Y : Scheme.{u}) (_ : X ⟶ Y) ↦
        IsIntegral Y → Subsingleton Y → TauCeti.AlgebraicGeometry.IsNormalScheme X) =
      (fun X Y _ ↦ R Y → TauCeti.AlgebraicGeometry.IsNormalScheme X) :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
      propext ⟨fun h ⟨hI, hS⟩ ↦ h hI hS, fun h hI hS ↦ h ⟨hI, hS⟩⟩
  have heq : @GeometricallyNormal.{u} = MorphismProperty.universally
      (fun X Y _ ↦ R Y → TauCeti.AlgebraicGeometry.IsNormalScheme X) := by
    rw [eq_geometrically, geometrically_eq_universally, hfun]
  exact heq ▸ isZariskiLocalAtSource_universally_normal R

/-- First projection `pullback.fst f g` along `GeometricallyNormal g` is geometrically normal. -/
instance instPullbackFst (f : X ⟶ Z) (g : Y ⟶ Z) [GeometricallyNormal g] :
    GeometricallyNormal (pullback.fst f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback f g).flip ‹_›

/-- Second projection `pullback.snd f g` along `GeometricallyNormal f` is geometrically normal. -/
instance instPullbackSnd (f : X ⟶ Z) (g : Y ⟶ Z) [GeometricallyNormal f] :
    GeometricallyNormal (pullback.snd f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback f g) ‹_›

/-- A `GeometricallyNormal` scheme over a one-point integral base `S` is normal. -/
theorem isNormalScheme_of_subsingleton (f : X ⟶ S) [GeometricallyNormal f]
    [IsIntegral S] [Subsingleton S] : TauCeti.AlgebraicGeometry.IsNormalScheme X :=
  self_of_isIntegral_of_geometrically (f := f) GeometricallyNormal.geometrically_isNormalScheme

end GeometricallyNormal

namespace UniversallyNormal

/-- `AlgebraicGeometry.UniversallyNormal` equals `MorphismProperty.universally` of preserving
`TauCeti.AlgebraicGeometry.IsNormalScheme` under pullback. -/
theorem eq_universally :
    @UniversallyNormal.{u} = MorphismProperty.universally
      (fun X Y _ ↦ TauCeti.AlgebraicGeometry.IsNormalScheme Y →
        TauCeti.AlgebraicGeometry.IsNormalScheme X) := by
  ext X Y f; rw [universallyNormal_iff]
  refine ⟨fun hf X' Y' i₁ i₂ f' hpb hY' ↦ ?_, fun hf Z g hZ ↦ ?_⟩
  · have := hf i₂; exact (Iso.isNormalScheme_iff hpb.flip.isoPullback.symm).mp inferInstance
  · exact hf (Limits.pullback.fst f g) g (Limits.pullback.snd f g)
      (IsPullback.of_hasPullback f g).flip hZ

/-- `AlgebraicGeometry.UniversallyNormal` is stable under base change. -/
instance instIsStableUnderBaseChange : IsStableUnderBaseChange @UniversallyNormal.{u} :=
  eq_universally ▸ MorphismProperty.universally_isStableUnderBaseChange _

/-- `AlgebraicGeometry.UniversallyNormal` respects scheme isomorphisms. -/
instance instRespectsIso : RespectsIso @UniversallyNormal.{u} := IsStableUnderBaseChange.respectsIso

/-- `AlgebraicGeometry.UniversallyNormal` is stable under composition. -/
instance instIsStableUnderComposition : IsStableUnderComposition @UniversallyNormal.{u} := by
  rw [eq_universally]
  have : IsStableUnderComposition (C := Scheme.{u})
      (fun X Y _ ↦ TauCeti.AlgebraicGeometry.IsNormalScheme Y →
        TauCeti.AlgebraicGeometry.IsNormalScheme X) := ⟨fun _ _ hf hg hZ ↦ hf (hg hZ)⟩
  exact IsStableUnderComposition.universally _

/-- `AlgebraicGeometry.UniversallyNormal` contains identities and is closed under composition. -/
instance instIsMultiplicative : IsMultiplicative @UniversallyNormal.{u} where
  id_mem W := ⟨fun _ g _ ↦ .of_isOpenImmersion (Limits.pullback.snd (𝟙 W) g)⟩

/-- `AlgebraicGeometry.UniversallyNormal` is Zariski-local at the target. -/
instance instIsZariskiLocalAtTarget : IsZariskiLocalAtTarget @UniversallyNormal.{u} := by
  rw [eq_universally]; refine universally_isZariskiLocalAtTarget _ fun {X} _ f _ U hU H _ ↦ ?_
  have hcov : ⨆ i, f ⁻¹ᵁ U i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, show iSup U = ⊤ from hU, Scheme.Hom.preimage_top]
  exact (TauCeti.AlgebraicGeometry.isNormalScheme_iff_openCover
    (X.openCoverOfIsOpenCover (fun i ↦ f ⁻¹ᵁ U i) hcov)).mpr fun i ↦ H i inferInstance

/-- `AlgebraicGeometry.UniversallyNormal` is Zariski-local at the source. -/
instance instIsZariskiLocalAtSource : IsZariskiLocalAtSource @UniversallyNormal.{u} :=
  eq_universally ▸
    isZariskiLocalAtSource_universally_normal TauCeti.AlgebraicGeometry.IsNormalScheme

/-- Composition of universally normal morphisms is universally normal. -/
theorem comp (f : X ⟶ Y) (g : Y ⟶ Z) [UniversallyNormal f] [UniversallyNormal g] :
    UniversallyNormal (f ≫ g) := MorphismProperty.comp_mem _ f g ‹_› ‹_›

/-- First projection `pullback.fst f g` along `UniversallyNormal g` is universally normal. -/
instance instPullbackFst (f : X ⟶ Z) (g : Y ⟶ Z) [UniversallyNormal g] :
    UniversallyNormal (Limits.pullback.fst f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback f g).flip ‹_›

/-- Second projection `pullback.snd f g` along `UniversallyNormal f` is universally normal. -/
instance instPullbackSnd (f : X ⟶ Z) (g : Y ⟶ Z) [UniversallyNormal f] :
    UniversallyNormal (Limits.pullback.snd f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback f g) ‹_›

/-- The source `X` of `UniversallyNormal f` over a normal scheme `S` is normal. -/
theorem isNormalScheme_of_isNormalScheme (f : X ⟶ S) [UniversallyNormal f]
    [TauCeti.AlgebraicGeometry.IsNormalScheme S] : TauCeti.AlgebraicGeometry.IsNormalScheme X :=
  have := UniversallyNormal.isNormalScheme_pullback (f := f) (𝟙 S)
  .of_isOpenImmersion (inv (Limits.pullback.fst f (𝟙 S)))

/-- Pullback of a normal scheme `Y` along `UniversallyNormal f` is normal. -/
instance instIsNormalSchemePullbackLeft (f : X ⟶ S) (g : Y ⟶ S) [UniversallyNormal f]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Y] :
    TauCeti.AlgebraicGeometry.IsNormalScheme (Limits.pullback f g) :=
  UniversallyNormal.isNormalScheme_pullback g

/-- Pullback of a normal scheme `X` along `UniversallyNormal g` is normal. -/
instance instIsNormalSchemePullbackRight (f : X ⟶ S) (g : Y ⟶ S)
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] [UniversallyNormal g] :
    TauCeti.AlgebraicGeometry.IsNormalScheme (Limits.pullback f g) :=
  (Iso.isNormalScheme_iff (Limits.pullbackSymmetry f g)).mpr
    (UniversallyNormal.isNormalScheme_pullback f)

end UniversallyNormal

/-- Every universally normal morphism `f : X ⟶ Y` is geometrically normal. -/
instance (priority := low) instGeometricallyNormalOfUniversallyNormal (f : X ⟶ Y)
    [UniversallyNormal f] : GeometricallyNormal f := by
  rw [geometricallyNormal_iff, geometrically_iff_of_isClosedUnderIsomorphisms]
  exact fun _ _ y ↦ UniversallyNormal.isNormalScheme_pullback y

/-- Every étale morphism `f : X ⟶ Y` is universally normal, with no Noetherian assumptions. -/
instance (priority := low) instUniversallyNormalOfEtale (f : X ⟶ Y) [Etale f] :
    UniversallyNormal f where
  isNormalScheme_pullback _ g _ :=
    TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk.mpr fun w ↦
      ((Limits.pullback.snd f g).isDomain_and_isIntegrallyClosed_stalk_iff_of_etale w).mp
        ⟨inferInstance, inferInstance⟩

/-- Every étale morphism `f : X ⟶ Y` is geometrically normal, with no Noetherian assumptions. -/
instance (priority := low) instGeometricallyNormalOfEtale (f : X ⟶ Y) [Etale f] :
    GeometricallyNormal f := inferInstance

/-- Every open immersion `f : X ⟶ Y` is universally normal. -/
theorem UniversallyNormal.of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] :
    UniversallyNormal f := inferInstance

/-- Every open immersion `f : X ⟶ Y` is geometrically normal. -/
theorem GeometricallyNormal.of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] :
    GeometricallyNormal f := inferInstance

/-- `AlgebraicGeometry.GeometricallyIntegral` is closed under composition whenever the first
morphism `f` is flat and universally open, with no Noetherian assumptions. -/
theorem GeometricallyIntegral.comp_of_flat_of_universallyOpen (f : X ⟶ Y) (g : Y ⟶ Z)
    [GeometricallyIntegral f] [GeometricallyIntegral g] [Flat f] [UniversallyOpen f] :
    GeometricallyIntegral (f ≫ g) := by
  have : GeometricallyIrreducible (f ≫ g) := by
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x ↦ ?_⟩
    have := GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f := pullback.snd g x)
    rw [← (pullbackRightPullbackFstIso g x f).hom.homeomorph.irreducibleSpace_iff]; infer_instance
  have : GeometricallyReduced (f ≫ g) := by
    rw [geometricallyReduced_iff, geometrically_iff_of_isClosedUnderIsomorphisms]; intro K _ x
    have := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd g x)
    have : Finite (irreducibleComponents ↥(pullback g x)) :=
      (irreducibleComponents_eq_singleton (X := ↥(pullback g x)) ▸
        Set.finite_singleton _).to_subtype
    have := GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents
      (pullback.snd f (pullback.fst g x))
    exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso g x f).inv
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible (f ≫ g)

end GeometricallyAndUniversallyNormal

/-! ### Locally integral schemes and binary $\pi_0$ pullback homeomorphisms -/

section LocallyIntegralAndPi0

/-- A scheme `X` is **locally integral** if it is reduced and every point `x : X` admits an open
neighborhood `U : X.Opens` whose underlying set `(U : Set X)` is preirreducible. -/
class IsLocallyIntegralScheme (X : Scheme.{u}) : Prop extends IsReduced X where
  /-- Every point of `X` belongs to a preirreducible open subset. -/
  exists_opens_isPreirreducible (x : X) : ∃ U : X.Opens, x ∈ U ∧ IsPreirreducible (U : Set X)

/-- Characterization of `AlgebraicGeometry.IsLocallyIntegralScheme` as being reduced and locally
covered by preirreducible open subschemes. -/
@[grind =] theorem isLocallyIntegralScheme_iff (X : Scheme.{u}) :
    IsLocallyIntegralScheme X ↔
      IsReduced X ∧ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsPreirreducible (U : Set X) :=
  ⟨fun h ↦ ⟨h.toIsReduced, h.exists_opens_isPreirreducible⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsReduced := h₁, exists_opens_isPreirreducible := h₂ }⟩
variable {X Y : Scheme.{u}}
/-- Every integral scheme is locally integral. -/
instance (priority := low) instIsLocallyIntegralSchemeOfIsIntegral [IsIntegral X] :
    IsLocallyIntegralScheme X where
  exists_opens_isPreirreducible _ :=
    ⟨⊤, trivial, by simpa using (IrreducibleSpace.isIrreducible_univ X).isPreirreducible⟩

namespace IsLocallyIntegralScheme

/-- Local integrality pulls back along open immersions `f : X ⟶ Y`. -/
theorem of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] [IsLocallyIntegralScheme Y] :
    IsLocallyIntegralScheme X :=
  { toIsReduced := isReduced_of_isOpenImmersion f
    exists_opens_isPreirreducible := fun x ↦
      let ⟨V, hfxV, hVp⟩ := IsLocallyIntegralScheme.exists_opens_isPreirreducible (f x)
      ⟨f ⁻¹ᵁ V, hfxV, hVp.preimage f.isOpenEmbedding⟩ }

/-- Every open subscheme `U : X.Opens` of a locally integral scheme `X` is locally integral. -/
instance opens [IsLocallyIntegralScheme X] (U : X.Opens) : IsLocallyIntegralScheme U :=
  of_isOpenImmersion U.ι

/-- A scheme `X` covered by locally integral open-cover components `𝒰.X i` is locally integral. -/
theorem of_openCover (𝒰 : X.OpenCover) (h𝒰 : ∀ i, IsLocallyIntegralScheme (𝒰.X i)) :
    IsLocallyIntegralScheme X := by
  have (i : 𝒰.I₀) : IsReduced (𝒰.X i) := (h𝒰 i).toIsReduced
  refine { toIsReduced := IsReduced.of_openCover X 𝒰, exists_opens_isPreirreducible := ?_ }
  intro x; obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  obtain ⟨V, hyV, hVp⟩ := (h𝒰 i).exists_opens_isPreirreducible y
  exact ⟨⟨(𝒰.f i) '' (V : Set (𝒰.X i)), (𝒰.f i).isOpenEmbedding.isOpenMap _ V.2⟩,
    ⟨y, hyV, rfl⟩, hVp.image _ (𝒰.f i).continuous.continuousOn⟩

/-- Every connected locally integral scheme is an integral scheme, with no Noetherian hypothesis. -/
theorem isIntegral_of_connectedSpace [IsLocallyIntegralScheme X] [ConnectedSpace X] :
    IsIntegral X :=
  have : IrreducibleSpace X :=
    irreducibleSpace_of_connectedSpace_of_forall_exists_isPreirreducible fun x ↦
      let ⟨U, hxU, hUp⟩ := IsLocallyIntegralScheme.exists_opens_isPreirreducible x
      ⟨U, U.2, hxU, hUp⟩
  isIntegral_of_irreducibleSpace_of_isReduced X

/-- Every locally Noetherian scheme `X` whose stalks are integral domains is locally integral. -/
theorem of_isLocallyNoetherian_of_isDomain_stalk [IsLocallyNoetherian X]
    (h : ∀ x : X, IsDomain (X.presheaf.stalk x)) : IsLocallyIntegralScheme X := by
  have (x : X) : IsDomain (X.presheaf.stalk x) := h x
  refine { toIsReduced := isReduced_of_isReduced_stalk X, exists_opens_isPreirreducible := ?_ }
  intro x; let U : X.Opens := X.connectedComponentOpen x
  have hxU : x ∈ U := by change x ∈ (U : Set X); simp [U, mem_connectedComponent]
  have : IrreducibleSpace U.toScheme :=
    TauCeti.AlgebraicGeometry.irreducibleSpace_of_connected_of_isDomain_stalk U.toScheme fun u ↦
      (asIso (U.ι.stalkMap u)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain
        (X.presheaf.stalk (U.ι u))
  refine ⟨U, hxU, ?_⟩
  simpa only [Set.image_univ, Scheme.Opens.range_ι] using
    (IrreducibleSpace.isIrreducible_univ U.toScheme).isPreirreducible.image
      U.ι U.ι.continuous.continuousOn

end IsLocallyIntegralScheme

/-- Zariski open-cover characterization of `AlgebraicGeometry.IsLocallyIntegralScheme`. -/
theorem isLocallyIntegralScheme_iff_openCover (𝒰 : X.OpenCover) :
    IsLocallyIntegralScheme X ↔ ∀ i, IsLocallyIntegralScheme (𝒰.X i) :=
  ⟨fun _ i ↦ .of_isOpenImmersion (𝒰.f i), IsLocallyIntegralScheme.of_openCover 𝒰⟩

private instance [IsLocallyIntegralScheme X]
    [IsLocallyIntegralScheme Y] : IsLocallyIntegralScheme (X ⨿ Y) := by
  rw [isLocallyIntegralScheme_iff_openCover (coprodOpenCover.{u, 0} X Y)]
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> dsimp [coprodOpenCover] <;> infer_instance

/-- `AlgebraicGeometry.IsLocallyIntegralScheme` is closed under scheme isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsLocallyIntegralScheme :
    ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) IsLocallyIntegralScheme :=
  ⟨fun e _ ↦ .of_isOpenImmersion e.inv⟩

/-- A scheme `X` is integral iff `ConnectedSpace X` and `IsLocallyIntegralScheme X`. -/
theorem isIntegral_iff_connectedSpace_and_isLocallyIntegralScheme (X : Scheme.{u}) :
    IsIntegral X ↔ ConnectedSpace X ∧ IsLocallyIntegralScheme X :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨_, _⟩ ↦ IsLocallyIntegralScheme.isIntegral_of_connectedSpace⟩

/-- Every locally Noetherian normal scheme is locally integral. -/
instance (priority := low) instIsLocallyIntegralSchemeOfIsNormalScheme (X : Scheme.{u})
    [IsLocallyNoetherian X] [TauCeti.AlgebraicGeometry.IsNormalScheme X] :
    IsLocallyIntegralScheme X :=
  IsLocallyIntegralScheme.of_isLocallyNoetherian_of_isDomain_stalk fun _ ↦ inferInstance

/-- The inverse of `Scheme.Hom.connectedComponentsHomeomorph` sends the connected component of
`f x` back to the connected component of `x`. -/
@[simp] theorem Scheme.Hom.connectedComponentsHomeomorph_symm_mk_apply {X S : Scheme.{u}}
    (f : X ⟶ S) [GeometricallyConnected f] (hf : IsOpenMap f) (x : X) :
    (f.connectedComponentsHomeomorph hf).symm (.mk (f x)) = .mk x :=
  (f.connectedComponentsHomeomorph hf).injective (by simp)

private abbrev geomConnOpenProp : MorphismProperty Scheme.{u} :=
  @GeometricallyConnected ⊓ @UniversallyOpen

private instance : geomConnOpenProp.{u}.IsMultiplicative where
  id_mem S := ⟨geometricallyConnected_id S, inferInstance⟩
  comp_mem g h hg hh :=
    ⟨@GeometricallyConnected.comp _ _ _ g h hg.1 hh.1 hg.2 hh.2,
      MorphismProperty.comp_mem _ g h hg.2 hh.2⟩

private instance : geomConnOpenProp.{u}.IsStableUnderBaseChange := IsStableUnderBaseChange.inf

section BinaryPi0

variable {X₁ S₁ X₂ S₂ B : Scheme.{u}} (f₁ : X₁ ⟶ S₁) (f₂ : X₂ ⟶ S₂) (g₁ : S₁ ⟶ B) (g₂ : S₂ ⟶ B)
  [GeometricallyConnected f₁] [UniversallyOpen f₁] [GeometricallyConnected f₂] [UniversallyOpen f₂]
/-- Binary `pullback.map` of geometrically connected universally open maps stays
geometrically connected. -/
theorem geometricallyConnected_pullbackMap :
    GeometricallyConnected (pullback.map (f₁ ≫ g₁) (f₂ ≫ g₂) g₁ g₂ f₁ f₂ (𝟙 B)
        (Category.comp_id _) (Category.comp_id _)) :=
  (MorphismProperty.pullbackMap (P := geomConnOpenProp.{u}) ⟨‹_›, ‹_›⟩ ⟨‹_›, ‹_›⟩ rfl rfl).1

/-- Canonical homeomorphism `ConnectedComponents (pullback (f₁ ≫ g₁) (f₂ ≫ g₂)) ≃ₜ
ConnectedComponents (pullback g₁ g₂)` for geometrically connected universally open `f₁, f₂`. -/
@[expose] noncomputable def connectedComponentsPullbackHomeomorph :
    ConnectedComponents ↥(pullback (f₁ ≫ g₁) (f₂ ≫ g₂)) ≃ₜ
      ConnectedComponents ↥(pullback g₁ g₂) :=
  have := geometricallyConnected_pullbackMap f₁ f₂ g₁ g₂
  have : UniversallyOpen (pullback.map (f₁ ≫ g₁) (f₂ ≫ g₂) g₁ g₂ f₁ f₂ (𝟙 B)
      (Category.comp_id _) (Category.comp_id _)) :=
    pullbackMap (P := @UniversallyOpen) ‹_› ‹_› rfl rfl
  Scheme.Hom.connectedComponentsHomeomorph _
    (pullback.map (f₁ ≫ g₁) (f₂ ≫ g₂) g₁ g₂ f₁ f₂ (𝟙 B)
      (Category.comp_id _) (Category.comp_id _)).isOpenMap

/-- Definitional unfolding of `AlgebraicGeometry.connectedComponentsPullbackHomeomorph` as
`Scheme.Hom.connectedComponentsHomeomorph` applied to the induced `pullback.map`. -/
theorem connectedComponentsPullbackHomeomorph_def :
    connectedComponentsPullbackHomeomorph f₁ f₂ g₁ g₂ =
      let F := pullback.map (f₁ ≫ g₁) (f₂ ≫ g₂) g₁ g₂ f₁ f₂ (𝟙 B) (Category.comp_id _)
        (Category.comp_id _)
      have := geometricallyConnected_pullbackMap f₁ f₂ g₁ g₂
      have : UniversallyOpen F := pullbackMap (P := @UniversallyOpen) ‹_› ‹_› rfl rfl
      Scheme.Hom.connectedComponentsHomeomorph F F.isOpenMap := rfl

/-- Evaluation of `AlgebraicGeometry.connectedComponentsPullbackHomeomorph` on the connected
component of a point `x`. -/
@[simp, grind =]
theorem connectedComponentsPullbackHomeomorph_mk (x : ↥(pullback (f₁ ≫ g₁) (f₂ ≫ g₂))) :
    connectedComponentsPullbackHomeomorph f₁ f₂ g₁ g₂ (.mk x) =
      .mk (pullback.map (f₁ ≫ g₁) (f₂ ≫ g₂) g₁ g₂ f₁ f₂ (𝟙 B)
        (Category.comp_id _) (Category.comp_id _) x) := rfl

/-- The inverse of `AlgebraicGeometry.connectedComponentsPullbackHomeomorph` maps the connected
component of the `pullback.map`-image of `x` back to `.mk x`. -/
@[simp, grind =] theorem connectedComponentsPullbackHomeomorph_symm_mk_apply
    (x : ↥(pullback (f₁ ≫ g₁) (f₂ ≫ g₂))) :
    (connectedComponentsPullbackHomeomorph f₁ f₂ g₁ g₂).symm
      (.mk (pullback.map (f₁ ≫ g₁) (f₂ ≫ g₂) g₁ g₂ f₁ f₂ (𝟙 B)
        (Category.comp_id _) (Category.comp_id _) x)) = .mk x :=
  (connectedComponentsPullbackHomeomorph f₁ f₂ g₁ g₂).injective (by simp)

end BinaryPi0

end LocallyIntegralAndPi0

/-! ### Finite wide-pullback (`Limits.widePullback`) permanence and $\pi_0$ homeomorphism -/

section FiniteWidePullback

/-- Every finite family of scheme morphisms `f : ∀ j : J, Y j ⟶ B` admits `widePullback B Y f`. -/
instance instHasWidePullbackOfFinite {J : Type*} [Finite J] (B : Scheme.{u})
    (Y : J → Scheme.{u}) (f : ∀ j, Y j ⟶ B) : HasWidePullback B Y f := by
  classical cases nonempty_fintype J; infer_instance

private lemma comp_eqToHom_congr {ι : Type*} {W : Scheme.{u}} {Y : ι → Scheme.{u}}
    (g : ∀ i, W ⟶ Y i) {a b : ι} (h : a = b) : g a ≫ eqToHom (congrArg Y h) = g b := by
  subst h; exact Category.comp_id _

private noncomputable def widePullbackEmptyIso {J : Type*} [IsEmpty J] (B : Scheme.{u})
    (Y : J → Scheme.{u}) (f : ∀ j, Y j ⟶ B) : widePullback B Y f ≅ B where
  hom := WidePullback.base f; inv := WidePullback.lift (𝟙 B) isEmptyElim isEmptyElim
  hom_inv_id := WidePullback.hom_ext _ _ _ isEmptyElim (by simp); inv_hom_id := by simp

private noncomputable def widePullbackOptionIso {J : Type*} [Finite J] (B : Scheme.{u})
    (Y : Option J → Scheme.{u}) (f : ∀ j, Y j ⟶ B) :
    widePullback B Y f ≅ pullback (f none) (WidePullback.base (fun j : J ↦ f (some j))) where
  hom := pullback.lift (WidePullback.π f none)
    (WidePullback.lift (WidePullback.base f) (fun j ↦ WidePullback.π f (some j))
      (fun j ↦ WidePullback.π_arrow f (some j))) (by simp)
  inv := WidePullback.lift
    (pullback.fst (f none) (WidePullback.base (fun j : J ↦ f (some j))) ≫ f none)
    (fun o ↦ Option.casesOn o (pullback.fst (f none) (WidePullback.base (fun j : J ↦ f (some j))))
      (fun j ↦ pullback.snd (f none) (WidePullback.base (fun j : J ↦ f (some j))) ≫
        WidePullback.π (fun i : J ↦ f (some i)) j))
    (by rintro (_ | j) <;> simp [pullback.condition])
  hom_inv_id := WidePullback.hom_ext _ _ _ (by rintro (_ | j) <;> simp) (by simp)
  inv_hom_id := pullback.hom_ext (by simp)
    (WidePullback.hom_ext _ _ _ (fun _ ↦ by simp) (by simp [pullback.condition]))

private noncomputable def widePullbackReindexIso {J' J : Type*} (e : J' ≃ J)
    [Finite J'] [Finite J] (B : Scheme.{u}) (Y : J → Scheme.{u}) (f : ∀ j, Y j ⟶ B) :
    widePullback B (fun i ↦ Y (e i)) (fun i ↦ f (e i)) ≅ widePullback B Y f where
  hom := WidePullback.lift (WidePullback.base (fun i ↦ f (e i)))
    (fun j ↦ WidePullback.π (fun i ↦ f (e i)) (e.symm j) ≫
      eqToHom (congrArg Y (e.apply_symm_apply j)))
    (fun j ↦ by
      have h : ∀ {a b : J} (hab : a = b), eqToHom (congrArg Y hab) ≫ f b = f a := by
        rintro a _ rfl; exact Category.id_comp _
      rw [Category.assoc, h (e.apply_symm_apply j), WidePullback.π_arrow])
  inv := WidePullback.lift (WidePullback.base f) (fun i ↦ WidePullback.π f (e i))
    (fun i ↦ WidePullback.π_arrow f (e i))
  hom_inv_id := WidePullback.hom_ext _ _ _
    (fun i ↦ by
      simp only [Category.assoc, WidePullback.lift_π, Category.id_comp]
      exact comp_eqToHom_congr (Y := fun k ↦ Y (e k)) (WidePullback.π _) (e.symm_apply_apply i))
    (by simp)
  inv_hom_id := WidePullback.hom_ext _ _ _
    (fun j ↦ by
      simp only [Category.assoc, WidePullback.lift_π, WidePullback.lift_π_assoc, Category.id_comp]
      exact comp_eqToHom_congr (WidePullback.π f) (e.apply_symm_apply j)) (by simp)

section WidePullbackMapDef
variable {J : Type*} [Finite J] {B : Scheme.{u}} {X S : J → Scheme.{u}}
  (f : ∀ j, X j ⟶ S j) (g : ∀ j, S j ⟶ B)

/-- Functorial morphism between finite wide fiber products over a base scheme `B`. -/
@[expose] noncomputable def widePullbackMap :
    widePullback B X (fun j ↦ f j ≫ g j) ⟶ widePullback B S g :=
  WidePullback.lift (WidePullback.base (fun j ↦ f j ≫ g j))
    (fun j ↦ WidePullback.π (fun i ↦ f i ≫ g i) j ≫ f j) (by simp)

/-- Definitional unfolding of `AlgebraicGeometry.widePullbackMap` via `WidePullback.lift`. -/
theorem widePullbackMap_def : widePullbackMap f g =
    WidePullback.lift (WidePullback.base (fun j ↦ f j ≫ g j))
      (fun j ↦ WidePullback.π (fun i ↦ f i ≫ g i) j ≫ f j) (by simp) := rfl

/-- `AlgebraicGeometry.widePullbackMap` commutes with the base projections `WidePullback.base`. -/
@[reassoc (attr := simp)] theorem widePullbackMap_base :
    widePullbackMap f g ≫ WidePullback.base g = WidePullback.base (fun j ↦ f j ≫ g j) := by
  simp [widePullbackMap]

/-- Composing `AlgebraicGeometry.widePullbackMap` with the `j`-th projection `WidePullback.π`
agrees with projecting on the source and postcomposing with `f j`. -/
@[reassoc (attr := simp)] theorem widePullbackMap_π (j : J) :
    widePullbackMap f g ≫ WidePullback.π g j =
      WidePullback.π (fun i ↦ f i ≫ g i) j ≫ f j := by simp [widePullbackMap]

end WidePullbackMapDef

section Permanence
variable (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
  {J : Type*} [Finite J] {B : Scheme.{u}}

/-- Permanence of any multiplicative base-change-stable `P` along `widePullbackMap`. -/
theorem widePullbackMap_mem {X S : J → Scheme.{u}}
    (f : ∀ j, X j ⟶ S j) (g : ∀ j, S j ⟶ B) (hf : ∀ j, P (f j)) : P (widePullbackMap f g) := by
  have : P.RespectsIso := IsStableUnderBaseChange.respectsIso
  refine Finite.induction_empty_option
    (P := fun α ↦ ∀ [Finite α] {X S : α → Scheme.{u}} (f : ∀ j, X j ⟶ S j) (g : ∀ j, S j ⟶ B),
      (∀ j, P (f j)) → P (widePullbackMap f g)) ?_ ?_ ?_ J f g hf
  · intro α β e ih _ X S f g hf; have : Finite α := Finite.of_equiv β e.symm
    have heq : (widePullbackReindexIso e B X (fun j ↦ f j ≫ g j)).inv ≫
        widePullbackMap (fun i ↦ f (e i)) (fun i ↦ g (e i)) ≫
        (widePullbackReindexIso e B S g).hom = widePullbackMap f g :=
      WidePullback.hom_ext _ _ _
        (fun j ↦ by
          simp only [widePullbackReindexIso, widePullbackMap, Category.assoc,
            WidePullback.lift_π, WidePullback.lift_π_assoc]
          have h : ∀ {a b : β} (hab : a = b),
              WidePullback.π (fun i ↦ f i ≫ g i) a ≫ f a ≫ eqToHom (congrArg S hab) =
                WidePullback.π (fun i ↦ f i ≫ g i) b ≫ f b := by rintro a _ rfl; simp
          exact h (e.apply_symm_apply j)) (by simp [widePullbackReindexIso])
    rw [← heq, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]
    exact ih (fun i ↦ f (e i)) (fun i ↦ g (e i)) (fun i ↦ hf (e i))
  · intro _ X S f g _
    have heq : (widePullbackEmptyIso B X (fun j ↦ f j ≫ g j)).hom ≫
        𝟙 B ≫ (widePullbackEmptyIso B S g).inv = widePullbackMap f g :=
      WidePullback.hom_ext _ _ _ isEmptyElim (by simp [widePullbackEmptyIso])
    rw [← heq, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]; exact P.id_mem B
  · intro α _ ih _ X S f g hf
    let m := pullback.map (f none ≫ g none)
      (WidePullback.base (fun j : α ↦ f (some j) ≫ g (some j)))
      (g none) (WidePullback.base (fun j : α ↦ g (some j)))
      (f none) (widePullbackMap (fun j : α ↦ f (some j)) (fun j : α ↦ g (some j))) (𝟙 B)
      (Category.comp_id _) (by simp)
    have heq : (widePullbackOptionIso B X (fun j ↦ f j ≫ g j)).hom ≫ m ≫
        (widePullbackOptionIso B S g).inv = widePullbackMap f g :=
      WidePullback.hom_ext _ _ _
        (by rintro (_ | j) <;> simp [widePullbackOptionIso, m]) (by simp [widePullbackOptionIso, m])
    rw [← heq, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]
    exact P.pullbackMap (hf none) (ih _ _ fun j ↦ hf (some j)) rfl (by simp)

/-- Permanence along `WidePullback.base f : widePullback B Y f ⟶ B` for finite `J`. -/
theorem widePullback_base_mem {Y : J → Scheme.{u}}
    (f : ∀ j, Y j ⟶ B) (hf : ∀ j, P (f j)) : P (WidePullback.base f) := by
  have : P.RespectsIso := IsStableUnderBaseChange.respectsIso
  let e₂ : widePullback B (fun _ : J ↦ B) (fun _ ↦ 𝟙 B) ≅ B :=
    { hom := WidePullback.base _, inv := WidePullback.lift (𝟙 B) (fun _ ↦ 𝟙 B) (by simp)
      hom_inv_id := WidePullback.hom_ext _ _ _
        (fun j ↦ by simpa using (WidePullback.π_arrow (fun _ : J ↦ 𝟙 B) j).symm) (by simp)
      inv_hom_id := by simp }
  have h : (fun j ↦ f j ≫ 𝟙 B) = f := funext fun j ↦ Category.comp_id (f j)
  rw [← h, ← widePullbackMap_base f (fun _ ↦ 𝟙 B)]
  have := e₂.isIso_hom
  exact RespectsIso.postcomp P e₂.hom _ (widePullbackMap_mem P f (fun _ ↦ 𝟙 B) hf)

/-- Sharp projection permanence: if `P (f i)` for all `i ≠ j`, then `P (WidePullback.π f j)`. -/
theorem widePullback_π_mem_of_ne {Y : J → Scheme.{u}}
    (f : ∀ j, Y j ⟶ B) (j : J) (hf : ∀ i, i ≠ j → P (f i)) : P (WidePullback.π f j) := by
  classical
  have : P.RespectsIso := IsStableUnderBaseChange.respectsIso
  let e : Option {i : J // i ≠ j} ≃ J :=
    { toFun := fun o ↦ o.casesOn j Subtype.val
      invFun := fun i ↦ if h : i = j then none else some ⟨i, h⟩
      left_inv := fun o ↦ by cases o with | none => simp | some i => simp [i.2]
      right_inv := fun i ↦ by by_cases h : i = j <;> simp [h] }
  have heq : (widePullbackReindexIso e B Y f).inv ≫
      (widePullbackOptionIso B (fun o ↦ Y (e o)) (fun o ↦ f (e o))).hom ≫
      pullback.fst (f j) (WidePullback.base (fun i : {i : J // i ≠ j} ↦ f i.1)) =
      WidePullback.π f j := by simp [widePullbackReindexIso, widePullbackOptionIso, e]
  rw [← heq, P.cancel_left_of_respectsIso, P.cancel_left_of_respectsIso]
  exact P.pullback_fst _ _ (widePullback_base_mem P _ fun i ↦ hf i.1 i.2)

/-- General projection permanence along `WidePullback.π f j : widePullback B Y f ⟶ Y j`. -/
theorem widePullback_π_mem {Y : J → Scheme.{u}}
    (f : ∀ j, Y j ⟶ B) (hf : ∀ j, P (f j)) (j : J) : P (WidePullback.π f j) :=
  widePullback_π_mem_of_ne P f j fun i _ ↦ hf i

end Permanence
private abbrev geomIntFlatOpenProp : MorphismProperty Scheme.{u} :=
  @GeometricallyIntegral ⊓ (@Flat ⊓ @UniversallyOpen)

private instance : geomIntFlatOpenProp.{u}.IsMultiplicative where
  id_mem S := ⟨geometricallyIntegral_id S, inferInstance, inferInstance⟩
  comp_mem g h hg hh :=
    ⟨@GeometricallyIntegral.comp_of_flat_of_universallyOpen _ _ _ g h hg.1 hh.1 hg.2.1 hg.2.2,
      MorphismProperty.comp_mem _ g h hg.2.1 hh.2.1, MorphismProperty.comp_mem _ g h hg.2.2 hh.2.2⟩

private instance : geomIntFlatOpenProp.{u}.IsStableUnderBaseChange :=
  @IsStableUnderBaseChange.inf _ _ _ _ inferInstance IsStableUnderBaseChange.inf

section Specializations

variable {J : Type*} [Finite J] {B : Scheme.{u}} {Y : J → Scheme.{u}} (f : ∀ j, Y j ⟶ B)
/-- Finite `WidePullback.base f` of `UniversallyNormal` morphisms is `UniversallyNormal`. -/
instance instUniversallyNormalWidePullbackBase [∀ j, UniversallyNormal (f j)] :
    UniversallyNormal (WidePullback.base f) :=
  widePullback_base_mem (@UniversallyNormal.{u}) f fun _ ↦ inferInstance

/-- Finite `WidePullback.π f j` of `UniversallyNormal` morphisms is `UniversallyNormal`. -/
instance instUniversallyNormalWidePullbackPi [∀ j, UniversallyNormal (f j)] (j : J) :
    UniversallyNormal (WidePullback.π f j) :=
  widePullback_π_mem (@UniversallyNormal.{u}) f (fun _ ↦ inferInstance) j

/-- Finite `WidePullback.base f` of `LocallyOfFiniteType` morphisms is `LocallyOfFiniteType`. -/
instance instLocallyOfFiniteTypeWidePullbackBase [∀ j, LocallyOfFiniteType (f j)] :
    LocallyOfFiniteType (WidePullback.base f) :=
  widePullback_base_mem (@LocallyOfFiniteType) f fun _ ↦ inferInstance

/-- Finite `WidePullback.π f j` of `LocallyOfFiniteType` morphisms is `LocallyOfFiniteType`. -/
instance instLocallyOfFiniteTypeWidePullbackPi [∀ j, LocallyOfFiniteType (f j)] (j : J) :
    LocallyOfFiniteType (WidePullback.π f j) :=
  widePullback_π_mem (@LocallyOfFiniteType) f (fun _ ↦ inferInstance) j

/-- Finite `WidePullback.base f` of `Smooth` morphisms is `Smooth`. -/
instance instSmoothWidePullbackBase [∀ j, Smooth (f j)] : Smooth (WidePullback.base f) :=
  widePullback_base_mem (@Smooth) f fun _ ↦ inferInstance

/-- Finite `WidePullback.π f j` of `Smooth` morphisms is `Smooth`. -/
instance instSmoothWidePullbackPi [∀ j, Smooth (f j)] (j : J) : Smooth (WidePullback.π f j) :=
  widePullback_π_mem (@Smooth) f (fun _ ↦ inferInstance) j

/-- Finite `WidePullback.base f` of `Etale` morphisms is `Etale`. -/
instance instEtaleWidePullbackBase [∀ j, Etale (f j)] : Etale (WidePullback.base f) :=
  widePullback_base_mem (@Etale) f fun _ ↦ inferInstance

/-- Finite `WidePullback.π f j` of `Etale` morphisms is `Etale`. -/
instance instEtaleWidePullbackPi [∀ j, Etale (f j)] (j : J) : Etale (WidePullback.π f j) :=
  widePullback_π_mem (@Etale) f (fun _ ↦ inferInstance) j

/-- Finite `WidePullback.base f` of `IsProper` morphisms is `IsProper`. -/
instance instIsProperWidePullbackBase [∀ j, IsProper (f j)] : IsProper (WidePullback.base f) :=
  widePullback_base_mem (@IsProper) f fun _ ↦ inferInstance

/-- Finite `WidePullback.π f j` of `IsProper` morphisms is `IsProper`. -/
instance instIsProperWidePullbackPi [∀ j, IsProper (f j)] (j : J) : IsProper (WidePullback.π f j) :=
  widePullback_π_mem (@IsProper) f (fun _ ↦ inferInstance) j

/-- Finite `WidePullback.base f` of `Flat` morphisms is `Flat`. -/
instance instFlatWidePullbackBase [∀ j, Flat (f j)] : Flat (WidePullback.base f) :=
  widePullback_base_mem (@Flat) f fun _ ↦ inferInstance

/-- Finite `WidePullback.π f j` of `Flat` morphisms is `Flat`. -/
instance instFlatWidePullbackPi [∀ j, Flat (f j)] (j : J) : Flat (WidePullback.π f j) :=
  widePullback_π_mem (@Flat) f (fun _ ↦ inferInstance) j

/-- Finite `WidePullback.base f` of `UniversallyOpen` morphisms is `UniversallyOpen`. -/
instance instUniversallyOpenWidePullbackBase [∀ j, UniversallyOpen (f j)] :
    UniversallyOpen (WidePullback.base f) :=
  widePullback_base_mem (@UniversallyOpen) f fun _ ↦ inferInstance

/-- Finite `WidePullback.π f j` of `UniversallyOpen` morphisms is `UniversallyOpen`. -/
instance instUniversallyOpenWidePullbackPi [∀ j, UniversallyOpen (f j)] (j : J) :
    UniversallyOpen (WidePullback.π f j) :=
  widePullback_π_mem (@UniversallyOpen) f (fun _ ↦ inferInstance) j

/-- Finite `WidePullback.base f` preserves `GeometricallyConnected` for universally open maps. -/
instance instGeometricallyConnectedWidePullbackBase
    [∀ j, GeometricallyConnected (f j)] [∀ j, UniversallyOpen (f j)] :
    GeometricallyConnected (WidePullback.base f) :=
  (widePullback_base_mem geomConnOpenProp.{u} f fun _ ↦ ⟨inferInstance, inferInstance⟩).1

/-- Finite `WidePullback.π f j` preserves `GeometricallyConnected` for universally open maps. -/
instance instGeometricallyConnectedWidePullbackPi
    [∀ j, GeometricallyConnected (f j)] [∀ j, UniversallyOpen (f j)] (j : J) :
    GeometricallyConnected (WidePullback.π f j) :=
  (widePullback_π_mem geomConnOpenProp.{u} f (fun _ ↦ ⟨inferInstance, inferInstance⟩) j).1

/-- Finite `WidePullback.base f` preserves `GeometricallyIntegral` for flat open morphisms. -/
instance instGeometricallyIntegralWidePullbackBase
    [∀ j, GeometricallyIntegral (f j)] [∀ j, Flat (f j)] [∀ j, UniversallyOpen (f j)] :
    GeometricallyIntegral (WidePullback.base f) :=
  (widePullback_base_mem geomIntFlatOpenProp.{u} f
    fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩).1

/-- Finite `WidePullback.π f j` preserves `GeometricallyIntegral` for flat open morphisms. -/
instance instGeometricallyIntegralWidePullbackPi
    [∀ j, GeometricallyIntegral (f j)] [∀ j, Flat (f j)] [∀ j, UniversallyOpen (f j)] (j : J) :
    GeometricallyIntegral (WidePullback.π f j) :=
  (widePullback_π_mem geomIntFlatOpenProp.{u} f
    (fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩) j).1

/-- Over one-point integral `B`, `widePullback B Y f` of `GeometricallyIntegral` `f` is integral. -/
instance instIsIntegralWidePullbackOfSubsingleton [Subsingleton B] [IsIntegral B]
    [∀ j, GeometricallyIntegral (f j)] : IsIntegral (widePullback B Y f) :=
  GeometricallyIntegral.isIntegral_of_subsingleton (WidePullback.base f)

/-- Over a normal base `B`, `widePullback B Y f` of `UniversallyNormal` morphisms is normal. -/
instance instIsNormalSchemeWidePullback [TauCeti.AlgebraicGeometry.IsNormalScheme B]
    [∀ j, UniversallyNormal (f j)] :
    TauCeti.AlgebraicGeometry.IsNormalScheme (widePullback B Y f) :=
  UniversallyNormal.isNormalScheme_of_isNormalScheme (WidePullback.base f)

/-- If `f j₀` is `GeometricallyNormal` and `f i` is `UniversallyNormal` for all `i ≠ j₀`, then
`WidePullback.base f` is `GeometricallyNormal`. -/
theorem geometricallyNormal_widePullback_base_of_universallyNormal_ne (j₀ : J)
    [GeometricallyNormal (f j₀)] (h : ∀ i, i ≠ j₀ → UniversallyNormal (f i)) :
    GeometricallyNormal (WidePullback.base f) := by
  rw [geometricallyNormal_iff, geometrically_iff_of_isClosedUnderIsomorphisms]; intro K _ y
  have : UniversallyNormal (WidePullback.π f j₀) :=
    widePullback_π_mem_of_ne (@UniversallyNormal.{u}) f j₀ h
  have : TauCeti.AlgebraicGeometry.IsNormalScheme (pullback (f j₀) y) :=
    (geometrically_iff_of_isClosedUnderIsomorphisms.mp
      GeometricallyNormal.geometrically_isNormalScheme) K y
  rw [← WidePullback.π_arrow f j₀]
  exact (Iso.isNormalScheme_iff
    (pullbackRightPullbackFstIso (f j₀) y (WidePullback.π f j₀))).mp inferInstance

end Specializations

section WidePullbackPi0

variable {J : Type*} [Finite J] {B : Scheme.{u}} {X S : J → Scheme.{u}}
  (f : ∀ j, X j ⟶ S j) (g : ∀ j, S j ⟶ B)

/-- `widePullbackMap` of `UniversallyOpen` morphisms over finite `J` is `UniversallyOpen`. -/
instance instUniversallyOpenWidePullbackMap [∀ j, UniversallyOpen (f j)] :
    UniversallyOpen (widePullbackMap f g) :=
  widePullbackMap_mem (@UniversallyOpen) f g fun _ ↦ inferInstance

/-- `widePullbackMap` preserves `GeometricallyConnected` for universally open morphisms. -/
instance instGeometricallyConnectedWidePullbackMap
    [∀ j, GeometricallyConnected (f j)] [∀ j, UniversallyOpen (f j)] :
    GeometricallyConnected (widePullbackMap f g) :=
  (widePullbackMap_mem geomConnOpenProp.{u} f g fun _ ↦ ⟨inferInstance, inferInstance⟩).1

/-- Canonical homeomorphism on connected components induced by `widePullbackMap` for a finite
family of geometrically connected universally open morphisms over `B`. -/
@[expose] noncomputable def connectedComponentsWidePullbackHomeomorph
    [∀ j, GeometricallyConnected (f j)] [∀ j, UniversallyOpen (f j)] :
    ConnectedComponents ↥(widePullback B X (fun j ↦ f j ≫ g j)) ≃ₜ
      ConnectedComponents ↥(widePullback B S g) :=
  Scheme.Hom.connectedComponentsHomeomorph (widePullbackMap f g) (widePullbackMap f g).isOpenMap

/-- Definitional unfolding of `AlgebraicGeometry.connectedComponentsWidePullbackHomeomorph` as
`Scheme.Hom.connectedComponentsHomeomorph` applied to `widePullbackMap f g`. -/
theorem connectedComponentsWidePullbackHomeomorph_def
    [∀ j, GeometricallyConnected (f j)] [∀ j, UniversallyOpen (f j)] :
    connectedComponentsWidePullbackHomeomorph f g =
      Scheme.Hom.connectedComponentsHomeomorph
        (widePullbackMap f g) (widePullbackMap f g).isOpenMap := rfl

/-- Evaluation of `AlgebraicGeometry.connectedComponentsWidePullbackHomeomorph` on the connected
component of a point `x`. -/
@[simp, grind =] theorem connectedComponentsWidePullbackHomeomorph_mk
    [∀ j, GeometricallyConnected (f j)] [∀ j, UniversallyOpen (f j)]
    (x : ↥(widePullback B X (fun j ↦ f j ≫ g j))) :
    connectedComponentsWidePullbackHomeomorph f g (.mk x) = .mk (widePullbackMap f g x) := rfl

/-- The inverse of `AlgebraicGeometry.connectedComponentsWidePullbackHomeomorph` maps the
connected component of `widePullbackMap f g x` back to `.mk x`. -/
@[simp, grind =] theorem connectedComponentsWidePullbackHomeomorph_symm_mk_apply
    [∀ j, GeometricallyConnected (f j)] [∀ j, UniversallyOpen (f j)]
    (x : ↥(widePullback B X (fun j ↦ f j ≫ g j))) :
    (connectedComponentsWidePullbackHomeomorph f g).symm (.mk (widePullbackMap f g x)) = .mk x :=
  (connectedComponentsWidePullbackHomeomorph f g).injective (by simp)

end WidePullbackPi0

end FiniteWidePullback

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

private lemma nontrivial_Spec_prod (A B : Type u) [CommRing A] [Nontrivial A]
    [CommRing B] [Nontrivial B] : Nontrivial (Spec (.of (A × B))) := by
  obtain ⟨pA⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
  obtain ⟨pB⟩ := (inferInstance : Nonempty (PrimeSpectrum B))
  let q₁ : Spec (.of (A × B)) := PrimeSpectrum.comap (RingHom.fst A B) pA
  let q₂ : Spec (.of (A × B)) := PrimeSpectrum.comap (RingHom.snd A B) pB
  refine ⟨⟨q₁, q₂, fun h ↦ pA.isPrime.1 ?_⟩⟩
  have hmem : ((1 : A), (0 : B)) ∈ q₂.asIdeal := pB.asIdeal.zero_mem
  have hmem' : ((1 : A), (0 : B)) ∈ q₁.asIdeal := by rwa [h]
  exact pA.asIdeal.eq_top_of_isUnit_mem hmem' isUnit_one

/-- `Spec (.of ℤ)` is nontrivial, normal, locally integral, and integral. -/
theorem spec_int_isNormalScheme_and_isLocallyIntegralScheme_and_isIntegral :
    Nontrivial (Spec (.of ℤ)) ∧ TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of ℤ)) ∧
      IsLocallyIntegralScheme (Spec (.of ℤ)) ∧ IsIntegral (Spec (.of ℤ)) := by
  refine ⟨⟨⟨(⊥ : PrimeSpectrum ℤ), ⟨Ideal.span {(2 : ℤ)},
      (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two⟩, fun h ↦ ?_⟩⟩,
    inferInstance, inferInstance, inferInstance⟩
  have hId : (⊥ : Ideal ℤ) = Ideal.span {(2 : ℤ)} := congrArg PrimeSpectrum.asIdeal h
  have h2 : (2 : ℤ) = 0 := Ideal.mem_bot.mp (hId.symm ▸ Ideal.mem_span_singleton_self (2 : ℤ))
  omega

/-- Disconnected positive witness: `Spec (.of ℤ) ⨿ Spec (.of ℤ)` is nontrivial, normal, locally
integral, and not integral, while `coprod.inl` is universally normal, geometrically normal, and not
an isomorphism. -/
theorem coprod_Spec_int_witness :
    Nontrivial ↥(Spec (.of ℤ) ⨿ Spec (.of ℤ)) ∧
      TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of ℤ) ⨿ Spec (.of ℤ)) ∧
      IsLocallyIntegralScheme (Spec (.of ℤ) ⨿ Spec (.of ℤ)) ∧
      ¬ IsIntegral (Spec (.of ℤ) ⨿ Spec (.of ℤ)) ∧
      UniversallyNormal (coprod.inl : Spec (.of ℤ) ⟶ Spec (.of ℤ) ⨿ Spec (.of ℤ)) ∧
      GeometricallyNormal (coprod.inl : Spec (.of ℤ) ⟶ Spec (.of ℤ) ⨿ Spec (.of ℤ)) ∧
      ¬ IsIso (coprod.inl : Spec (.of ℤ) ⟶ Spec (.of ℤ) ⨿ Spec (.of ℤ)) := by
  let X := Spec (.of ℤ); let x : X := (⊥ : PrimeSpectrum ℤ)
  have hdisj := (isCompl_range_inl_inr X X).disjoint
  refine ⟨⟨⟨(coprod.inl : X ⟶ X ⨿ X) x, (coprod.inr : X ⟶ X ⨿ X) x, fun h ↦
      Set.disjoint_iff.mp hdisj ⟨⟨x, rfl⟩, ⟨x, h.symm⟩⟩⟩⟩,
    inferInstance, inferInstance, fun _ ↦ ?_, inferInstance, inferInstance, fun _ ↦ ?_⟩
  · obtain ⟨z, hz⟩ := PreirreducibleSpace.isPreirreducible_univ (X := ↥(X ⨿ X))
      (Set.range (coprod.inl : X ⟶ X ⨿ X)) (Set.range (coprod.inr : X ⟶ X ⨿ X))
      (coprod.inl : X ⟶ X ⨿ X).isOpenEmbedding.isOpen_range
      (coprod.inr : X ⟶ X ⨿ X).isOpenEmbedding.isOpen_range
      ⟨(coprod.inl : X ⟶ X ⨿ X) x, Set.mem_univ _, x, rfl⟩
      ⟨(coprod.inr : X ⟶ X ⨿ X) x, Set.mem_univ _, x, rfl⟩
    exact Set.disjoint_iff.mp hdisj hz.2
  · obtain ⟨y, hy⟩ := (Scheme.homeoOfIso (asIso (coprod.inl : X ⟶ X ⨿ X))).surjective
      ((coprod.inr : X ⟶ X ⨿ X) x)
    exact Set.disjoint_iff.mp hdisj ⟨⟨y, hy⟩, ⟨x, rfl⟩⟩

/-- Negative witness on a nontrivial scheme: `Spec (.of (ℤ × ZMod 4))` is nontrivial, not normal,
and not locally integral. -/
theorem spec_int_prod_zmod_four_witness :
    Nontrivial (Spec (.of (ℤ × ZMod 4))) ∧
      ¬ TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of (ℤ × ZMod 4))) ∧
      ¬ IsLocallyIntegralScheme (Spec (.of (ℤ × ZMod 4))) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  have hnotRed : ¬ IsReduced (Spec (.of (ℤ × ZMod 4))) := fun h ↦ by
    have hR : _root_.IsReduced (ℤ × ZMod 4) := (affine_isReduced_iff (.of (ℤ × ZMod 4))).mp h
    have h2 : (2 : ZMod 4) = 0 := congrArg Prod.snd
      (hR.eq_zero ((0 : ℤ), (2 : ZMod 4)) ⟨2, by ext <;> decide⟩)
    revert h2; decide
  exact ⟨nontrivial_Spec_prod ℤ (ZMod 4),
    fun h ↦ hnotRed (by have := h; infer_instance), fun h ↦ hnotRed h.toIsReduced⟩

/-- Negative morphism witness from a nontrivial scheme: `Spec (.of ((ℚ[X] ⧸ (X^2)) × ℚ))` is
nontrivial, and its structure morphism to `Spec (.of ℚ)` is neither geometrically normal nor
universally normal. -/
theorem spec_quotient_X_sq_prod_rat_witness :
    let R := (ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}) × ℚ
    Nontrivial (Spec (.of R)) ∧
      ¬ GeometricallyNormal (Spec.map (CommRingCat.ofHom (algebraMap ℚ R))) ∧
      ¬ UniversallyNormal (Spec.map (CommRingCat.ofHom (algebraMap ℚ R))) := by
  let I : Ideal ℚ[X] := Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}
  let R := (ℚ[X] ⧸ I) × ℚ
  have : Nontrivial (ℚ[X] ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    rcases Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℚ[X]) ∈ _) with ⟨q, hq⟩
    have hev := congrArg (Polynomial.eval (0 : ℚ)) hq; simp at hev
  have hnotGN : ¬ GeometricallyNormal (Spec.map (CommRingCat.ofHom (algebraMap ℚ R))) := fun hf ↦ by
    have : TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of R)) :=
      GeometricallyNormal.isNormalScheme_of_subsingleton
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ R)))
    have hR : _root_.IsReduced R := (affine_isReduced_iff (.of R)).mp inferInstance
    have hε0 : ((Ideal.Quotient.mk I Polynomial.X, 0) : R) = 0 := hR.eq_zero _ ⟨2, by
      ext
      · change (Ideal.Quotient.mk I Polynomial.X) ^ 2 = 0
        rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      · rfl⟩
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hε0))
    have h1 := congrArg (fun p : ℚ[X] ↦ p.coeff 1) hq; simp [sq, mul_assoc] at h1
  exact ⟨nontrivial_Spec_prod (ℚ[X] ⧸ I) ℚ, hnotGN, fun h ↦ hnotGN (by have := h; infer_instance)⟩

end Witnesses

end AlgebraicGeometry
