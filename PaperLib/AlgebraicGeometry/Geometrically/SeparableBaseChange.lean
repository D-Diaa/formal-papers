module

public import PaperLib.AlgebraicGeometry.Normalization.Absolute
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.RingTheory.Etale.IndEtale

import PaperLib.AlgebraicGeometry.Geometrically.Connected
import PaperLib.RingTheory.Henselization.Normal.Basic
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.RingTheory.Etale.Field

/-!
# Separable Base Change of Normal Schemes and Geometric Irreducibility of Normalization

This module develops two structural theorems for geometric properties of schemes over fields:

1. **Separable field base change preserves normality** (Stacks Tag 0C3M): every separable field
   extension `L / k` is ind-étale (`TauCeti.Algebra.IndEtale.of_isSeparable`), so base change of
   any normal `k`-scheme along `Spec L ⟶ Spec k` remains normal with zero Noetherian or finiteness
   hypotheses. Combined with local Noetherianity of base change (either for `LocallyOfFiniteType`
   morphisms over an arbitrary field extension, or for locally Noetherian schemes over a finite
   extension), this yields integrality of separable base changes of normal geometrically connected
   schemes and the equivalence `GeometricallyIrreducible f ↔ GeometricallyConnected f` for normal
   `k`-schemes locally of finite type over `k`.
2. **Geometric irreducibility of absolute normalization**: for any integral scheme `W` and morphism
   `f : W ⟶ Spec (.of l)` over a field `l` (with zero Noetherian or finiteness assumptions), the
   normalization composite `W.fromNormalization ≫ f : W.normalization ⟶ Spec (.of l)` is
   geometrically irreducible if and only if `f` is geometrically irreducible.

## Main declarations

* `TauCeti.Algebra.IndEtale.of_isSeparable`
* `AlgebraicGeometry.isNormalScheme_of_isPullback_of_isSeparable`,
  `AlgebraicGeometry.isNormalScheme_pullback_of_isSeparable`
* `AlgebraicGeometry.isLocallyNoetherian_of_isPullback_of_locallyOfFiniteType`,
  `AlgebraicGeometry.isLocallyNoetherian_pullback_of_locallyOfFiniteType`,
  `AlgebraicGeometry.isLocallyNoetherian_of_isPullback_of_finiteDimensional`,
  `AlgebraicGeometry.isLocallyNoetherian_pullback_of_finiteDimensional`
* `AlgebraicGeometry.isIntegral_of_isPullback_of_isNormalScheme_of_isSeparable`,
  `AlgebraicGeometry.isIntegral_pullback_of_locallyOfFiniteType_of_isNormalScheme`,
  `AlgebraicGeometry.isIntegral_pullback_of_finiteDimensional_of_isNormalScheme`
* `AlgebraicGeometry.geometricallyIrreducible_iff_geometricallyConnected_of_isNormalScheme`,
  `AlgebraicGeometry.geometricallyIrreducible_of_geometricallyConnected_of_isNormalScheme`
* `AlgebraicGeometry.geometricallyIrreducible_fromNormalization_comp_iff`,
  `AlgebraicGeometry.geometricallyIrreducible_fromNormalization_comp`,
  `AlgebraicGeometry.geometricallyConnected_fromNormalization_comp`
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped TensorProduct Polynomial nonZeroDivisors

universe u

/-! ### 1. Separable Field Base Change Preserves Normality of Schemes (Stacks Tag 0C3M) -/

namespace TauCeti.Algebra.IndEtale

section SeparableField

private noncomputable def finsetAdjoinDiagram (k L : Type u) [Field k] [Field L] [Algebra k L] :
    Finset L ⥤ CommAlgCat.{u} k where
  obj s := CommAlgCat.of k (IntermediateField.adjoin k (s : Set L))
  map {s t} h := CommAlgCat.ofHom
    (IntermediateField.inclusion (IntermediateField.adjoin.mono k (s : Set L) (t : Set L)
      (Finset.coe_subset.mpr (leOfHom h))))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private noncomputable def finsetAdjoinCocone (k L : Type u) [Field k] [Field L] [Algebra k L] :
    Cocone (finsetAdjoinDiagram k L) where
  pt := CommAlgCat.of k L
  ι :=
    { app := fun s ↦ CommAlgCat.ofHom (IntermediateField.adjoin k (s : Set L)).val
      naturality := fun _ _ _ ↦ by ext; rfl }

private lemma mem_adjoin_finset_singleton (k : Type u) {L : Type u} [Field k] [Field L]
    [Algebra k L] (x : L) : x ∈ IntermediateField.adjoin k (({x} : Finset L) : Set L) :=
  IntermediateField.subset_adjoin k (({x} : Finset L) : Set L) (Finset.mem_coe.mpr (by simp))

private noncomputable def coconeLeg (k L : Type u) [Field k] [Field L] [Algebra k L]
    (c : Cocone (finsetAdjoinDiagram k L)) (s : Finset L) :
    IntermediateField.adjoin k (s : Set L) →ₐ[k] c.pt :=
  (c.ι.app s).hom

private theorem finsetAdjoinCocone_leg_eq {k L : Type u} [Field k] [Field L] [Algebra k L]
    (c : Cocone (finsetAdjoinDiagram k L)) {s : Finset L}
    (x : IntermediateField.adjoin k (s : Set L)) :
    coconeLeg k L c {(x : L)} ⟨(x : L), mem_adjoin_finset_singleton k (x : L)⟩ =
      coconeLeg k L c s x := by
  classical
  let t : Finset L := insert (x : L) s
  have h1 : ({(x : L)} : Finset L) ≤ t :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have h2 : s ≤ t := Finset.subset_insert _ _
  have hw1 := ConcreteCategory.congr_hom (c.w (homOfLE h1))
    ⟨(x : L), mem_adjoin_finset_singleton k (x : L)⟩
  have hw2 := ConcreteCategory.congr_hom (c.w (homOfLE h2)) x
  exact hw1.symm.trans hw2

private noncomputable def finsetAdjoinCoconeIsColimit (k L : Type u) [Field k] [Field L]
    [Algebra k L] : IsColimit (finsetAdjoinCocone k L) where
  desc c := CommAlgCat.ofHom
    { toFun := fun x ↦ coconeLeg k L c {x} ⟨x, mem_adjoin_finset_singleton k x⟩
      map_one' :=
        (finsetAdjoinCocone_leg_eq c
          (1 : IntermediateField.adjoin k ((∅ : Finset L) : Set L))).trans
          (map_one (coconeLeg k L c ∅))
      map_mul' := fun x y ↦ by
        classical
        let s : Finset L := {x, y}
        let x' : IntermediateField.adjoin k (s : Set L) :=
          ⟨x, IntermediateField.subset_adjoin k (s : Set L) (by simp [s])⟩
        let y' : IntermediateField.adjoin k (s : Set L) :=
          ⟨y, IntermediateField.subset_adjoin k (s : Set L) (by simp [s])⟩
        calc coconeLeg k L c {x * y} ⟨x * y, mem_adjoin_finset_singleton k (x * y)⟩
            = coconeLeg k L c s (x' * y') := finsetAdjoinCocone_leg_eq c (x' * y')
          _ = coconeLeg k L c s x' * coconeLeg k L c s y' :=
              map_mul (coconeLeg k L c s) x' y'
          _ = coconeLeg k L c {x} ⟨x, mem_adjoin_finset_singleton k x⟩ *
                coconeLeg k L c {y} ⟨y, mem_adjoin_finset_singleton k y⟩ := by
              rw [finsetAdjoinCocone_leg_eq c x', finsetAdjoinCocone_leg_eq c y']
      map_zero' :=
        (finsetAdjoinCocone_leg_eq c
          (0 : IntermediateField.adjoin k ((∅ : Finset L) : Set L))).trans
          (map_zero (coconeLeg k L c ∅))
      map_add' := fun x y ↦ by
        classical
        let s : Finset L := {x, y}
        let x' : IntermediateField.adjoin k (s : Set L) :=
          ⟨x, IntermediateField.subset_adjoin k (s : Set L) (by simp [s])⟩
        let y' : IntermediateField.adjoin k (s : Set L) :=
          ⟨y, IntermediateField.subset_adjoin k (s : Set L) (by simp [s])⟩
        calc coconeLeg k L c {x + y} ⟨x + y, mem_adjoin_finset_singleton k (x + y)⟩
            = coconeLeg k L c s (x' + y') := finsetAdjoinCocone_leg_eq c (x' + y')
          _ = coconeLeg k L c s x' + coconeLeg k L c s y' :=
              map_add (coconeLeg k L c s) x' y'
          _ = coconeLeg k L c {x} ⟨x, mem_adjoin_finset_singleton k x⟩ +
                coconeLeg k L c {y} ⟨y, mem_adjoin_finset_singleton k y⟩ := by
              rw [finsetAdjoinCocone_leg_eq c x', finsetAdjoinCocone_leg_eq c y']
      commutes' := fun r ↦
        (finsetAdjoinCocone_leg_eq c
          (algebraMap k (IntermediateField.adjoin k ((∅ : Finset L) : Set L)) r)).trans
          ((coconeLeg k L c ∅).commutes r) }
  fac c s := CommAlgCat.hom_ext <| AlgHom.ext fun x ↦ finsetAdjoinCocone_leg_eq c x
  uniq c m hm := CommAlgCat.hom_ext <| AlgHom.ext fun (x : L) ↦
    ConcreteCategory.congr_hom (hm {x}) ⟨x, mem_adjoin_finset_singleton k x⟩

/-- Every separable field extension `L / k` is ind-étale, presented as the filtered colimit of its
finite separable intermediate fields `k(s)` indexed by `s : Finset L`. -/
instance of_isSeparable (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Algebra.IsSeparable k L] : TauCeti.Algebra.IndEtale k L := by
  classical
  refine of_isColimit (D := finsetAdjoinDiagram k L) (c := finsetAdjoinCocone k L)
    (fun s ↦ ?_) (finsetAdjoinCoconeIsColimit k L) AlgEquiv.refl
  let E := IntermediateField.adjoin k (s : Set L)
  have : FiniteDimensional k E :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsSeparable.isSeparable k x).isIntegral
  exact Algebra.Etale.of_isSeparable k E

end SeparableField

end TauCeti.Algebra.IndEtale

namespace AlgebraicGeometry

private noncomputable abbrev specAlgMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

private noncomputable abbrev affineSectionsAlgebra {k : Type u} [CommRing k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (U : X.Opens) : Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra

private noncomputable def affineOpenBaseChangeChart {k L : Type u} [CommRing k] [CommRing L]
    [Algebra k L] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) {U : Y.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(Y, U) := affineSectionsAlgebra f U
    Spec (.of (Γ(Y, U) ⊗[k] L)) ⟶ pullback f (specAlgMap k L) :=
  let _ : Algebra k Γ(Y, U) := affineSectionsAlgebra f U
  have hφ : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(Y, U))) := by
    rw [hU.fromSpec_comp_eq_SpecMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  ((pullbackSpecIso k Γ(Y, U) L).symm ≪≫ pullback.congrHom hφ.symm rfl ≪≫
    (pullbackRightPullbackFstIso f (specAlgMap k L) hU.fromSpec).symm).hom ≫
    pullback.snd hU.fromSpec (pullback.fst f (specAlgMap k L))

private instance isOpenImmersion_affineOpenBaseChangeChart {k L : Type u} [CommRing k]
    [CommRing L] [Algebra k L] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) {U : Y.Opens}
    (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(Y, U) := affineSectionsAlgebra f U
    IsOpenImmersion (affineOpenBaseChangeChart (L := L) f hU) := by
  let _ : Algebra k Γ(Y, U) := affineSectionsAlgebra f U
  dsimp only [affineOpenBaseChangeChart]
  infer_instance

private theorem range_affineOpenBaseChangeChart {k L : Type u} [CommRing k] [CommRing L]
    [Algebra k L] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) {U : Y.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(Y, U) := affineSectionsAlgebra f U
    Set.range (affineOpenBaseChangeChart (L := L) f hU) =
      pullback.fst f (specAlgMap k L) ⁻¹' (U : Set Y) := by
  let _ : Algebra k Γ(Y, U) := affineSectionsAlgebra f U
  have hφ : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(Y, U))) := by
    rw [hU.fromSpec_comp_eq_SpecMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  let e : Spec (.of (Γ(Y, U) ⊗[k] L)) ≅
      pullback hU.fromSpec (pullback.fst f (specAlgMap k L)) :=
    (pullbackSpecIso k Γ(Y, U) L).symm ≪≫ pullback.congrHom hφ.symm rfl ≪≫
      (pullbackRightPullbackFstIso f (specAlgMap k L) hU.fromSpec).symm
  let p := pullback.snd hU.fromSpec (pullback.fst f (specAlgMap k L))
  have hrng : Set.range (e.hom ≫ p) = Set.range p := by
    ext z
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨e.hom w, hw⟩,
      fun ⟨w, hw⟩ ↦ ⟨e.inv w, by
        change p (e.hom (e.inv w)) = z
        have hew : e.hom (e.inv w) = w := by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
        rw [hew, hw]⟩⟩
  change Set.range (e.hom ≫ p) = _
  rw [hrng, Scheme.Pullback.range_snd, ← Scheme.Hom.coe_opensRange,
    IsAffineOpen.opensRange_fromSpec]

section SeparableNormalBaseChange

private theorem isNormalScheme_spec_tensorProduct_of_indEtale {k L A : Type u} [CommRing k]
    [CommRing L] [Algebra k L] [TauCeti.Algebra.IndEtale k L] [CommRing A] [Algebra k A]
    (hA : IsNormalScheme (Spec (.of A))) :
    IsNormalScheme (Spec (.of (A ⊗[k] L))) := by
  rw [isNormalScheme_Spec_iff_forall_localization] at hA ⊢
  intro q _
  have : TauCeti.Algebra.IndEtale A (A ⊗[k] L) := TauCeti.Algebra.IndEtale.baseChange A
  obtain ⟨_, _⟩ := hA (q.under A)
  exact ⟨TauCeti.Algebra.IndEtale.isDomain_localization_atPrime_of_localization_under (R := A) q,
    TauCeti.Algebra.IndEtale.isIntegrallyClosed_localization_atPrime_of_localization_under
      (R := A) q⟩

/-- **Stacks Tag 0C3M (`IsPullback` form)**: base change of any normal scheme `Y` over a field `k`
along a separable field extension `L / k` preserves `IsNormalScheme` (with zero Noetherian or
finiteness assumptions). -/
@[stacks 0C3M]
theorem isNormalScheme_of_isPullback_of_isSeparable {k L : Type u} [Field k] [Field L]
    [Algebra k L] [Algebra.IsSeparable k L] {Y Z : Scheme.{u}} [IsNormalScheme Y]
    {fst : Z ⟶ Y} {snd : Z ⟶ Spec (.of L)} {f : Y ⟶ Spec (.of k)}
    (H : IsPullback fst snd f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :
    IsNormalScheme Z := by
  refine IsNormalScheme.of_forall_exists_isOpenImmersion fun z ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (fst z)) isOpen_univ
  have hU' : IsAffineOpen U := hU
  let _ : Algebra k Γ(Y, U) := affineSectionsAlgebra f U
  have hNormU : IsNormalScheme (Spec Γ(Y, U)) :=
    (isNormalScheme_iff_forall_affineOpens.mp inferInstance) ⟨U, hU'⟩
  have hNormTensor : IsNormalScheme (Spec (.of (Γ(Y, U) ⊗[k] L))) :=
    isNormalScheme_spec_tensorProduct_of_indEtale (k := k) (L := L) (A := Γ(Y, U)) hNormU
  let ι : Spec (.of (Γ(Y, U) ⊗[k] L)) ⟶ Z :=
    affineOpenBaseChangeChart (L := L) f hU' ≫ H.isoPullback.inv
  have hz_mem : H.isoPullback.hom z ∈ Set.range (affineOpenBaseChangeChart (L := L) f hU') := by
    rw [range_affineOpenBaseChangeChart, Set.mem_preimage]
    have hfst : pullback.fst f (specAlgMap k L) (H.isoPullback.hom z) = fst z := by
      rw [← Scheme.Hom.comp_apply, H.isoPullback_hom_fst]
    rwa [hfst]
  obtain ⟨w, hw⟩ := hz_mem
  refine ⟨Spec (.of (Γ(Y, U) ⊗[k] L)), ι, inferInstance, hNormTensor, w, ?_⟩
  simp only [ι, Scheme.Hom.comp_apply, hw]
  rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl

/-- **Stacks Tag 0C3M (`pullback` instance)**: for any normal `k`-scheme `Y` and separable field
extension `L / k`, the base change `pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))` is
normal. -/
@[stacks 0C3M]
instance isNormalScheme_pullback_of_isSeparable {k L : Type u} [Field k] [Field L]
    [Algebra k L] [Algebra.IsSeparable k L] {Y : Scheme.{u}} [IsNormalScheme Y]
    (f : Y ⟶ Spec (.of k)) :
    IsNormalScheme (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
  isNormalScheme_of_isPullback_of_isSeparable (.of_hasPullback f _)

/-- Base change of a `LocallyOfFiniteType` `k`-scheme along any field extension `L / k` is locally
Noetherian (`IsPullback` form). -/
theorem isLocallyNoetherian_of_isPullback_of_locallyOfFiniteType {k L : Type u} [Field k]
    [Field L] [Algebra k L] {Y Z : Scheme.{u}} {fst : Z ⟶ Y} {snd : Z ⟶ Spec (.of L)}
    {f : Y ⟶ Spec (.of k)} [LocallyOfFiniteType f]
    (H : IsPullback fst snd f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :
    IsLocallyNoetherian Z := by
  have : LocallyOfFiniteType snd := MorphismProperty.of_isPullback H inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian snd

/-- Base change of a `LocallyOfFiniteType` `k`-scheme along any field extension `L / k` is locally
Noetherian (`pullback` instance). -/
instance isLocallyNoetherian_pullback_of_locallyOfFiniteType {k L : Type u} [Field k] [Field L]
    [Algebra k L] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    IsLocallyNoetherian (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
  isLocallyNoetherian_of_isPullback_of_locallyOfFiniteType (.of_hasPullback f _)

/-- Base change of a locally Noetherian `k`-scheme along any finite field extension `L / k` is
locally Noetherian (`IsPullback` form). -/
theorem isLocallyNoetherian_of_isPullback_of_finiteDimensional {k L : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] {Y Z : Scheme.{u}} [IsLocallyNoetherian Y]
    {fst : Z ⟶ Y} {snd : Z ⟶ Spec (.of L)} {f : Y ⟶ Spec (.of k)}
    (H : IsPullback fst snd f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :
    IsLocallyNoetherian Z := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.FiniteType.of_finite (RingHom.finite_algebraMap.mpr inferInstance))
  have : LocallyOfFiniteType fst := MorphismProperty.of_isPullback H.flip inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian fst

/-- Base change of a locally Noetherian `k`-scheme along any finite field extension `L / k` is
locally Noetherian (`pullback` form). -/
theorem isLocallyNoetherian_pullback_of_finiteDimensional {k L : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (f : Y ⟶ Spec (.of k)) :
    IsLocallyNoetherian (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
  isLocallyNoetherian_of_isPullback_of_finiteDimensional (.of_hasPullback f _)

/-- For any normal geometrically connected `k`-scheme `Y` and separable field extension `L / k`, if
the base change `Z = Y ×_k L` is locally Noetherian (for example when `LocallyOfFiniteType f`, or
when `IsLocallyNoetherian Y` and `FiniteDimensional k L`), then `Z` is connected, normal, and
integral (`IsPullback` form). -/
theorem isIntegral_of_isPullback_of_isNormalScheme_of_isSeparable {k L : Type u} [Field k]
    [Field L] [Algebra k L] [Algebra.IsSeparable k L] {Y Z : Scheme.{u}} [IsNormalScheme Y]
    {fst : Z ⟶ Y} {snd : Z ⟶ Spec (.of L)} {f : Y ⟶ Spec (.of k)} [GeometricallyConnected f]
    [IsLocallyNoetherian Z]
    (H : IsPullback fst snd f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :
    IsIntegral Z := by
  have : ConnectedSpace Z := GeometricallyConnected.geometrically_connectedSpace _ _ _ H
  have : IsNormalScheme Z := isNormalScheme_of_isPullback_of_isSeparable H
  have : IrreducibleSpace Z :=
    irreducibleSpace_of_connected_of_isDomain_stalk Z fun _ ↦ inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

/-- For any normal geometrically connected `k`-scheme `Y` locally of finite type over `k` and any
separable field extension `L / k`, the base change `pullback f (Spec L ⟶ Spec k)` is integral. -/
instance isIntegral_pullback_of_locallyOfFiniteType_of_isNormalScheme {k L : Type u} [Field k]
    [Field L] [Algebra k L] [Algebra.IsSeparable k L] {Y : Scheme.{u}} [IsNormalScheme Y]
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] [GeometricallyConnected f] :
    IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
  isIntegral_of_isPullback_of_isNormalScheme_of_isSeparable (.of_hasPullback f _)

/-- For any locally Noetherian normal geometrically connected `k`-scheme `Y` and any finite
separable field extension `L / k`, `pullback f (Spec L ⟶ Spec k)` is integral. -/
theorem isIntegral_pullback_of_finiteDimensional_of_isNormalScheme {k L : Type u} [Field k]
    [Field L] [Algebra k L] [FiniteDimensional k L] [Algebra.IsSeparable k L] {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormalScheme Y] (f : Y ⟶ Spec (.of k))
    [GeometricallyConnected f] :
    IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) := by
  have : IsLocallyNoetherian (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
    isLocallyNoetherian_pullback_of_finiteDimensional f
  exact isIntegral_of_isPullback_of_isNormalScheme_of_isSeparable (.of_hasPullback f _)

/-- Every normal `k`-scheme locally of finite type over `k` is geometrically irreducible if and
only if it is geometrically connected. -/
theorem geometricallyIrreducible_iff_geometricallyConnected_of_isNormalScheme {k : Type u}
    [Field k] {Y : Scheme.{u}} [IsNormalScheme Y] (f : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType f] :
    GeometricallyIrreducible f ↔ GeometricallyConnected f := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  rw [geometricallyIrreducible_iff_irreducibleSpace_separableClosure]
  have : IsIntegral
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k))))) :=
    inferInstance
  infer_instance

/-- Every normal geometrically connected `k`-scheme locally of finite type over `k` is
automatically geometrically irreducible. -/
theorem geometricallyIrreducible_of_geometricallyConnected_of_isNormalScheme {k : Type u}
    [Field k] {Y : Scheme.{u}} [IsNormalScheme Y] (f : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [GeometricallyConnected f] :
    GeometricallyIrreducible f :=
  (geometricallyIrreducible_iff_geometricallyConnected_of_isNormalScheme f).mpr inferInstance

end SeparableNormalBaseChange

/-! ### 2. Geometric Irreducibility of Absolute Normalization -/

section NormalizationGeometricallyIrreducible

private theorem isPrime_nilradical_localization_of_injective {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] (M : Submonoid A) [IsLocalization M B]
    (hinj : Function.Injective (algebraMap A B)) (hprime : (nilradical A).IsPrime) :
    (nilradical B).IsPrime := by
  have : Nontrivial A := ⟨⟨0, 1, fun h01 ↦ hprime.ne_top <| (Ideal.eq_top_iff_one _).mpr <|
    mem_nilradical.mpr ⟨1, by simp [← h01]⟩⟩⟩
  have : Nontrivial B := ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := A) <|
    hinj (by rw [map_zero, map_one, h01])⟩⟩
  have hdisj : Disjoint (M : Set A) (nilradical A : Set A) := by
    rw [Set.disjoint_left]
    intro m hm hnil
    obtain ⟨n, hn⟩ := mem_nilradical.mp hnil
    have hunit : IsUnit (algebraMap A B m) := IsLocalization.map_units B ⟨m, hm⟩
    have h0 : (algebraMap A B m) ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact (hunit.pow n).ne_zero h0
  have hp_map : (Ideal.map (algebraMap A B) (nilradical A)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M B (nilradical A) hprime hdisj
  suffices h_eq : nilradical B = Ideal.map (algebraMap A B) (nilradical A) by
    rwa [h_eq]
  refine le_antisymm (fun b hb ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_)
  · obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M b
    change IsLocalization.mk' B a s ∈ nilradical B at hb
    change IsLocalization.mk' B a s ∈ Ideal.map (algebraMap A B) (nilradical A)
    obtain ⟨n, hn⟩ := mem_nilradical.mp hb
    have han : algebraMap A B (a ^ n) = 0 := by
      have h1 : algebraMap A B (s : A) * IsLocalization.mk' B a s = algebraMap A B a :=
        IsLocalization.mk'_spec' B a s
      calc algebraMap A B (a ^ n) = (algebraMap A B a) ^ n := map_pow _ _ _
        _ = (algebraMap A B (s : A) * IsLocalization.mk' B a s) ^ n := by rw [h1]
        _ = (algebraMap A B (s : A)) ^ n * (IsLocalization.mk' B a s) ^ n := mul_pow _ _ _
        _ = 0 := by rw [hn, mul_zero]
    have ha_nil : a ∈ nilradical A := mem_nilradical.mpr ⟨n, hinj (han.trans (map_zero _).symm)⟩
    have hmk : IsLocalization.mk' B a s = algebraMap A B a * IsLocalization.mk' B 1 s := by
      rw [IsLocalization.mk'_eq_mul_mk'_one]
    rw [hmk, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ha_nil)
  · obtain ⟨n, hn⟩ := mem_nilradical.mp ha
    exact mem_nilradical.mpr ⟨n, by rw [← map_pow, hn, map_zero]⟩

private theorem isPrime_nilradical_of_injective {S T : Type*} [CommRing S] [CommRing T]
    (g : S →+* T) (hinj : Function.Injective g) (hprime : (nilradical T).IsPrime) :
    (nilradical S).IsPrime := by
  have hcomap : nilradical S = (nilradical T).comap g := by
    ext x
    simp only [mem_nilradical, Ideal.mem_comap]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by rw [← map_pow, hn, map_zero]⟩,
      fun ⟨n, hn⟩ ↦ ⟨n, hinj (by rw [map_pow, hn, map_zero])⟩⟩
  rw [hcomap]
  exact hprime.comap g

private theorem irreducibleSpace_of_open_cover_inter {α : Type*} [TopologicalSpace α] {ι : Type*}
    [Nonempty ι] {V : ι → Set α} (hopen : ∀ i, IsOpen (V i)) (hirr : ∀ i, IsIrreducible (V i))
    (hinter : ∀ i j, (V i ∩ V j).Nonempty) (hcov : (⋃ i, V i) = Set.univ) :
    IrreducibleSpace α := by
  have : Nonempty α := let ⟨i₀⟩ := ‹Nonempty ι›; let ⟨x₀, _⟩ := (hirr i₀).1; ⟨x₀⟩
  have : PreirreducibleSpace α := PreirreducibleSpace.of_forall_nonempty_inter
    fun {U₁ U₂} hU₁ hU₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ by
      obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x₁)
      obtain ⟨i₂, hi₂⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x₂)
      obtain ⟨y, hy₂, hy₁, hyU₂⟩ :=
        (hirr i₂).2 (V i₁) U₂ (hopen i₁) hU₂ (hinter i₂ i₁) ⟨x₂, hi₂, hx₂⟩
      obtain ⟨z, -, hz₁, -, hz₂⟩ := (hirr i₁).2 U₁ (V i₂ ∩ U₂) hU₁ ((hopen i₂).inter hU₂)
        ⟨x₁, hi₁, hx₁⟩ ⟨y, hy₁, hy₂, hyU₂⟩
      exact ⟨z, hz₁, hz₂⟩
  exact ⟨‹Nonempty α›⟩

private noncomputable abbrev functionFieldBaseAlgebra {l : Type u} [CommRing l] {W : Scheme.{u}}
    [IrreducibleSpace W] (f : W ⟶ Spec (.of l)) {U₀ : W.Opens} [Nonempty U₀] :
    Algebra l W.functionField :=
  ((Scheme.ΓSpecIso (.of l)).inv ≫ f.appLE ⊤ U₀ le_top ≫ W.germToFunctionField U₀).hom.toAlgebra

private theorem isScalarTower_affineSectionsAlgebra_functionField {l : Type u} [CommRing l]
    {W : Scheme.{u}} [IrreducibleSpace W] (f : W ⟶ Spec (.of l)) {U₀ : W.Opens} [Nonempty U₀]
    (U : W.Opens) [Nonempty U] :
    let _ : Algebra l W.functionField := functionFieldBaseAlgebra f (U₀ := U₀)
    let _ : Algebra l Γ(W, U) := affineSectionsAlgebra f U
    IsScalarTower l Γ(W, U) W.functionField := by
  let _ : Algebra l W.functionField := functionFieldBaseAlgebra f (U₀ := U₀)
  let _ : Algebra l Γ(W, U) := affineSectionsAlgebra f U
  refine IsScalarTower.of_algebraMap_eq fun r ↦ ?_
  have hη₀ : genericPoint W ∈ U₀ :=
    ((genericPoint_spec W).mem_open_set_iff U₀.isOpen).mpr (by simpa using ‹Nonempty U₀›)
  have hη : genericPoint W ∈ U :=
    ((genericPoint_spec W).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have : Nonempty (U₀ ⊓ U : W.Opens) := ⟨⟨genericPoint W, hη₀, hη⟩⟩
  have hle₀ : (U₀ ⊓ U : W.Opens) ≤ U₀ := inf_le_left
  have hle : (U₀ ⊓ U : W.Opens) ≤ U := inf_le_right
  have h1 : f.appLE ⊤ U₀ le_top ≫ W.germToFunctionField U₀ =
      f.appLE ⊤ (U₀ ⊓ U) le_top ≫ W.germToFunctionField (U₀ ⊓ U) := by
    rw [← f.appLE_map (e := le_top) (homOfLE hle₀).op, Category.assoc]
    congr 1
    exact (W.presheaf.germ_res (homOfLE hle₀) (genericPoint W) ⟨hη₀, hη⟩).symm
  have h2 : f.appLE ⊤ U le_top ≫ W.germToFunctionField U =
      f.appLE ⊤ (U₀ ⊓ U) le_top ≫ W.germToFunctionField (U₀ ⊓ U) := by
    rw [← f.appLE_map (e := le_top) (homOfLE hle).op, Category.assoc]
    congr 1
    exact (W.presheaf.germ_res (homOfLE hle) (genericPoint W) ⟨hη₀, hη⟩).symm
  exact ConcreteCategory.congr_hom
    (by rw [Category.assoc, h1, ← h2, ← Category.assoc] :
      (Scheme.ΓSpecIso (.of l)).inv ≫ f.appLE ⊤ U₀ le_top ≫ W.germToFunctionField U₀ =
        ((Scheme.ΓSpecIso (.of l)).inv ≫ f.appLE ⊤ U le_top) ≫ W.germToFunctionField U) r

/-- **Geometric irreducibility of absolute normalization (`iff` form)**: for any integral scheme
`W` and morphism `f : W ⟶ Spec (.of l)` over a field `l` (with zero Noetherian or finiteness
hypotheses), `W.fromNormalization ≫ f` is geometrically irreducible if and only if `f` is
geometrically irreducible. -/
theorem geometricallyIrreducible_fromNormalization_comp_iff {l : Type u} [Field l]
    {W : Scheme.{u}} [IsIntegral W] (f : W ⟶ Spec (.of l)) :
    GeometricallyIrreducible (W.fromNormalization ≫ f) ↔ GeometricallyIrreducible f := by
  refine ⟨fun _ ↦ GeometricallyIrreducible.of_comp_of_surjective W.fromNormalization f,
    fun hf ↦ ?_⟩
  let Ω := SeparableClosure l
  rw [geometricallyIrreducible_iff_irreducibleSpace_separableClosure] at hf ⊢
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hηU₀, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint W)) isOpen_univ
  have hU₀' : IsAffineOpen U₀ := hU₀
  have : Nonempty U₀ := ⟨⟨_, hηU₀⟩⟩
  let K : Type u := W.functionField
  let _ : Algebra l K := functionFieldBaseAlgebra f (U₀ := U₀)
  have hK_nilPrime : (nilradical (K ⊗[l] Ω)).IsPrime := by
    let R₀ : Type u := Γ(W, U₀)
    let _ : Algebra l R₀ := affineSectionsAlgebra f U₀
    have : IsScalarTower l R₀ K :=
      isScalarTower_affineSectionsAlgebra_functionField f (U₀ := U₀) U₀
    have : IsDomain R₀ :=
      (affine_isIntegral_iff Γ(W, U₀)).mp (isIntegral_of_isOpenImmersion hU₀'.fromSpec)
    have : IsFractionRing R₀ K := functionField_isFractionRing_of_isAffineOpen W U₀ hU₀'
    let ι₀ := affineOpenBaseChangeChart (L := Ω) f hU₀'
    have hne₀ : Nonempty (Spec (.of (R₀ ⊗[l] Ω))) := by
      obtain ⟨z₀, hz₀⟩ := (pullback.fst f (specAlgMap l Ω)).surjective (genericPoint W)
      have hz_mem : z₀ ∈ Set.range ι₀ := by
        rw [range_affineOpenBaseChangeChart, Set.mem_preimage, hz₀]; exact hηU₀
      obtain ⟨w₀, -⟩ := hz_mem
      exact ⟨w₀⟩
    have hirr₀ : IrreducibleSpace (PrimeSpectrum (R₀ ⊗[l] Ω)) :=
      show IrreducibleSpace (Spec (.of (R₀ ⊗[l] Ω))) from ι₀.isOpenEmbedding.irreducibleSpace
    have hprime₀ : (nilradical (R₀ ⊗[l] Ω)).IsPrime :=
      PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hirr₀
    let φK : R₀ ⊗[l] Ω →ₐ[l] K ⊗[l] Ω :=
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom l R₀ K) (AlgHom.id l Ω)
    let _ : Algebra (R₀ ⊗[l] Ω) (K ⊗[l] Ω) := φK.toRingHom.toAlgebra
    have : IsScalarTower R₀ (R₀ ⊗[l] Ω) (K ⊗[l] Ω) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by
        change φK (r ⊗ₜ[l] 1) = algebraMap R₀ K r ⊗ₜ[l] 1; rfl
    have : IsLocalization (Algebra.algebraMapSubmonoid (R₀ ⊗[l] Ω) R₀⁰) (K ⊗[l] Ω) :=
      IsLocalization.tensorProduct_tensorProduct l Ω R₀⁰ K <| RingHom.ext fun x ↦ by
        change φK (1 ⊗ₜ[l] x) = 1 ⊗ₜ[l] x
        simp [φK]
    have hinjK : Function.Injective (algebraMap (R₀ ⊗[l] Ω) (K ⊗[l] Ω)) :=
      Module.Flat.rTensor_preserves_injective_linearMap
        (IsScalarTower.toAlgHom l R₀ K).toLinearMap (IsFractionRing.injective R₀ K)
    exact isPrime_nilradical_localization_of_injective
      (Algebra.algebraMapSubmonoid (R₀ ⊗[l] Ω) R₀⁰) hinjK hprime₀
  let gN : W.normalization ⟶ Spec (.of l) := W.fromNormalization ≫ f
  let ZN : Scheme.{u} := pullback gN (specAlgMap l Ω)
  let pN : ZN ⟶ W.normalization := pullback.fst gN (specAlgMap l Ω)
  let Idx := { U : W.affineOpens // Nonempty (U.1 : W.Opens) }
  have : Nonempty Idx := ⟨⟨⟨U₀, hU₀'⟩, ⟨⟨genericPoint W, hηU₀⟩⟩⟩⟩
  let chartSet (I : Idx) : Set ZN :=
    pN ⁻¹' ((W.fromNormalization ⁻¹ᵁ I.1.1 : W.normalization.Opens) : Set _)
  have hchart_open (I : Idx) : IsOpen (chartSet I) :=
    (W.fromNormalization ⁻¹ᵁ I.1.1).isOpen.preimage pN.continuous
  have hchart_irr (I : Idx) : IsIrreducible (chartSet I) := by
    let U : W.Opens := I.1.1
    have hU : IsAffineOpen U := I.1.2
    have : Nonempty U := I.2
    let V : W.normalization.Opens := W.fromNormalization ⁻¹ᵁ U
    have hV : IsAffineOpen V := hU.preimage W.fromNormalization
    let R : Type u := Γ(W, U)
    let S : Type u := Γ(W.normalization, V)
    let _ : Algebra l R := affineSectionsAlgebra f U
    let _ : Algebra l S := affineSectionsAlgebra gN V
    have : IsScalarTower l R K := isScalarTower_affineSectionsAlgebra_functionField f (U₀ := U₀) U
    have hRS_tower : IsScalarTower l R S := IsScalarTower.of_algebraMap_eq fun r ↦ by
      have hcomp := Scheme.Hom.appLE_comp_appLE W.fromNormalization f ⊤ U V le_top le_rfl
      have happV : W.fromNormalization.appLE U V le_rfl = W.fromNormalization.app U := by
        simp only [Scheme.Hom.appLE]
        have hid : homOfLE (le_rfl : V ≤ W.fromNormalization ⁻¹ᵁ U) = 𝟙 V := Subsingleton.elim _ _
        rw [hid, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
      have hcomm : (Scheme.ΓSpecIso (.of l)).inv ≫ (W.fromNormalization ≫ f).appLE ⊤ V le_top =
          ((Scheme.ΓSpecIso (.of l)).inv ≫ f.appLE ⊤ U le_top) ≫ W.fromNormalization.app U := by
        rw [← hcomp, happV, Category.assoc]
      exact ConcreteCategory.congr_hom hcomm r
    let eS : S ≃ₐ[R] integralClosure R K := W.normalizationSectionAlgEquiv hU
    let jSK : S →ₐ[l] K :=
      ((integralClosure R K).val.restrictScalars l).comp (eS.toAlgHom.restrictScalars l)
    have hjSK_inj : Function.Injective jSK := Subtype.val_injective.comp eS.injective
    have hjSK_O : Function.Injective (Algebra.TensorProduct.map jSK (AlgHom.id l Ω)) :=
      Module.Flat.rTensor_preserves_injective_linearMap jSK.toLinearMap hjSK_inj
    have : IsDomain S :=
      (affine_isIntegral_iff Γ(W.normalization, V)).mp (isIntegral_of_isOpenImmersion hV.fromSpec)
    have : Nontrivial (S ⊗[l] Ω) := ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := S) <|
      Algebra.TensorProduct.includeLeft_injective (S := S) (algebraMap l Ω).injective
        (by rw [map_zero, map_one, h01])⟩⟩
    have hprimeS : (nilradical (S ⊗[l] Ω)).IsPrime :=
      isPrime_nilradical_of_injective (Algebra.TensorProduct.map jSK (AlgHom.id l Ω)).toRingHom
        hjSK_O hK_nilPrime
    have hirrSpecS : IrreducibleSpace (Spec (.of (S ⊗[l] Ω))) :=
      PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr hprimeS
    let ιV : Spec (.of (S ⊗[l] Ω)) ⟶ ZN := affineOpenBaseChangeChart (L := Ω) gN hV
    have hrngV : Set.range ιV = chartSet I := range_affineOpenBaseChangeChart gN hV
    rw [← hrngV, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (Spec (.of (S ⊗[l] Ω)))).image ιV
      ιV.continuous.continuousOn
  have hchart_inter (I₁ I₂ : Idx) : (chartSet I₁ ∩ chartSet I₂).Nonempty := by
    have hne₁ : (I₁.1.1 : Set W).Nonempty := let ⟨u⟩ := I₁.2; ⟨u.1, u.2⟩
    have hne₂ : (I₂.1.1 : Set W).Nonempty := let ⟨u⟩ := I₂.2; ⟨u.1, u.2⟩
    have hη₁ : genericPoint W ∈ I₁.1.1 :=
      ((genericPoint_spec W).mem_open_set_iff I₁.1.1.isOpen).mpr (by simpa using hne₁)
    have hη₂ : genericPoint W ∈ I₂.1.1 :=
      ((genericPoint_spec W).mem_open_set_iff I₂.1.1.isOpen).mpr (by simpa using hne₂)
    obtain ⟨z, hz⟩ := pN.surjective (genericPoint W.normalization)
    refine ⟨z, ?_, ?_⟩
    · change W.fromNormalization (pN z) ∈ I₁.1.1
      rw [hz, W.fromNormalization_genericPoint]; exact hη₁
    · change W.fromNormalization (pN z) ∈ I₂.1.1
      rw [hz, W.fromNormalization_genericPoint]; exact hη₂
  have hchart_cov : (⋃ I : Idx, chartSet I) = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
      W.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (W.fromNormalization (pN z))) isOpen_univ
    exact ⟨⟨⟨U, hU⟩, ⟨⟨_, hzU⟩⟩⟩, hzU⟩
  exact irreducibleSpace_of_open_cover_inter hchart_open hchart_irr hchart_inter hchart_cov

/-- **Geometric irreducibility of absolute normalization (`instance`)**: for any integral
geometrically irreducible `l`-scheme `W`,
`W.fromNormalization ≫ f : W.normalization ⟶ Spec (.of l)` is geometrically irreducible (with zero
Noetherian or finiteness assumptions). -/
instance geometricallyIrreducible_fromNormalization_comp {l : Type u} [Field l]
    {W : Scheme.{u}} [IsIntegral W] (f : W ⟶ Spec (.of l)) [GeometricallyIrreducible f] :
    GeometricallyIrreducible (W.fromNormalization ≫ f) :=
  (geometricallyIrreducible_fromNormalization_comp_iff f).mpr inferInstance

/-- For any integral geometrically irreducible `l`-scheme `W`, `W.fromNormalization ≫ f` is also
geometrically connected. -/
instance geometricallyConnected_fromNormalization_comp {l : Type u} [Field l]
    {W : Scheme.{u}} [IsIntegral W] (f : W ⟶ Spec (.of l)) [GeometricallyIrreducible f] :
    GeometricallyConnected (W.fromNormalization ≫ f) :=
  inferInstance

end NormalizationGeometricallyIrreducible

/-! ### 3. Examples -/

section Witnesses

private lemma nontrivial_spec_polynomial (k : Type u) [Field k] :
    Nontrivial (Spec (.of k[X])) := by
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.irreducible_X.prime⟩, ?_⟩
  intro h
  have heq : (⊥ : Ideal k[X]) = Ideal.span {Polynomial.X} := congrArg PrimeSpectrum.asIdeal h
  have hmem : (Polynomial.X : k[X]) ∈ (⊥ : Ideal k[X]) := by
    rw [heq]; exact Ideal.mem_span_singleton_self _
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hmem)

private lemma isNormalScheme_spec_polynomial (k : Type u) [Field k] :
    IsNormalScheme (Spec (.of k[X])) := by
  rw [isNormalScheme_Spec_iff_forall_localization]
  intro _ _; exact ⟨inferInstance, inferInstance⟩

private lemma geometricallyConnected_spec_polynomial (k : Type u) [Field k] :
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) := by
  let f : Spec (.of k[X]) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k[X]))
  let s : Spec (.of k) ⟶ Spec (.of k[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
  have hs : s ≫ f = 𝟙 (Spec (.of k)) := by
    dsimp [s, f]; rw [← Spec.map_comp, ← Spec.map_id]; congr 1; ext r; simp
  exact GeometricallyConnected.of_section f hs

private lemma witness_affineLine (k : Type u) [Field k] :
    let f : Spec (.of k[X]) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k[X]))
    let g : Spec (.of (SeparableClosure k)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k)))
    Nontrivial (Spec (.of k[X])) ∧ TauCeti.Algebra.IndEtale k (SeparableClosure k) ∧
      IsNormalScheme (pullback f g) ∧ IsIntegral (pullback f g) ∧ GeometricallyIrreducible f ∧
      GeometricallyIrreducible ((Spec (.of k[X])).fromNormalization ≫ f) := by
  dsimp only
  let f : Spec (.of k[X]) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k[X]))
  have : IsNormalScheme (Spec (.of k[X])) := isNormalScheme_spec_polynomial k
  have : LocallyOfFiniteType f :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : GeometricallyConnected f := geometricallyConnected_spec_polynomial k
  have hIrr : GeometricallyIrreducible f :=
    geometricallyIrreducible_of_geometricallyConnected_of_isNormalScheme f
  exact ⟨nontrivial_spec_polynomial k, inferInstance, inferInstance, inferInstance, hIrr,
    inferInstance⟩

/-- Example over `ℚ` (characteristic `0`): `SeparableClosure ℚ / ℚ` is ind-étale, the base
change of `Spec ℚ[X] ⟶ Spec ℚ` to `SeparableClosure ℚ` is normal and integral, and both
`Spec ℚ[X] ⟶ Spec ℚ` and its composition with absolute normalization are geometrically
irreducible. -/
theorem witness_separableBaseChange_rat :
    let f : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))
    let g : Spec (.of (SeparableClosure ℚ)) ⟶ Spec (.of ℚ) :=
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (SeparableClosure ℚ)))
    Nontrivial (Spec (.of ℚ[X])) ∧ TauCeti.Algebra.IndEtale ℚ (SeparableClosure ℚ) ∧
      IsNormalScheme (pullback f g) ∧ IsIntegral (pullback f g) ∧ GeometricallyIrreducible f ∧
      GeometricallyIrreducible ((Spec (.of ℚ[X])).fromNormalization ≫ f) :=
  witness_affineLine ℚ

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Example over `ZMod 2` (characteristic `2`): `SeparableClosure (ZMod 2) / ZMod 2` is
ind-étale, the base change of `Spec (ZMod 2)[X] ⟶ Spec (ZMod 2)` to
`SeparableClosure (ZMod 2)` is normal and integral, and both the structure morphism and its
composition with absolute normalization are geometrically irreducible. -/
theorem witness_separableBaseChange_zmod :
    let k := ZMod 2
    let f : Spec (.of k[X]) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k[X]))
    let g : Spec (.of (SeparableClosure k)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k)))
    Nontrivial (Spec (.of k[X])) ∧ TauCeti.Algebra.IndEtale k (SeparableClosure k) ∧
      IsNormalScheme (pullback f g) ∧ IsIntegral (pullback f g) ∧ GeometricallyIrreducible f ∧
      GeometricallyIrreducible ((Spec (.of k[X])).fromNormalization ≫ f) :=
  witness_affineLine (ZMod 2)

/-- Example over `ℚ` showing that geometric connectedness cannot be omitted: for
`K₁ = AdjoinRoot (X ^ 2 + 1 : ℚ[X])`, the scheme `X₁ = Spec (.of K₁[X]) ⟶ Spec (.of ℚ)` is
nontrivial, normal, integral, and locally of finite type over `ℚ`; its separable-closure base
change remains normal by Stacks Tag 0C3M, yet `f₁` is neither geometrically connected nor
geometrically irreducible, and its separable-closure base change is not integral. -/
theorem witness_normal_not_geometricallyConnected_rat :
    let K₁ := AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])
    let X₁ : Scheme.{0} := Spec (.of K₁[X])
    let f₁ : X₁ ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ K₁[X]))
    let g : Spec (.of (SeparableClosure ℚ)) ⟶ Spec (.of ℚ) :=
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (SeparableClosure ℚ)))
    Nontrivial X₁ ∧ IsNormalScheme X₁ ∧ IsIntegral X₁ ∧ LocallyOfFiniteType f₁ ∧
      IsNormalScheme (pullback f₁ g) ∧ ¬ GeometricallyConnected f₁ ∧
      ¬ GeometricallyIrreducible f₁ ∧ ¬ IsIntegral (pullback f₁ g) := by
  dsimp only
  let p : ℚ[X] := Polynomial.X ^ 2 + 1
  let K₁ := AdjoinRoot p
  let X₁ : Scheme.{0} := Spec (.of K₁[X])
  let f₁ : X₁ ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ K₁[X]))
  let g : Spec (.of (SeparableClosure ℚ)) ⟶ Spec (.of ℚ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (SeparableClosure ℚ)))
  obtain ⟨hNontriv, hInt, _, hNotGC, hNotGI, _⟩ :=
    rat_quadratic_geometricallyReduced_not_geometricallyConnected
  have : IsDomain K₁[X] := (affine_isIntegral_iff (.of K₁[X])).mp hInt
  have : IsDomain K₁ := Function.Injective.isDomain Polynomial.C Polynomial.C_injective
  have hp_ne : p ≠ 0 := by
    intro h0
    have hval := congrArg (Polynomial.eval (0 : ℚ)) h0
    simp [p] at hval
  have hp_prime : (Ideal.span {p}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime (Ideal.span {p})).mp this
  have hirr : Irreducible p := ((Ideal.span_singleton_prime hp_ne).mp hp_prime).irreducible
  have : Fact (Irreducible p) := ⟨hirr⟩
  have hNorm : IsNormalScheme X₁ := isNormalScheme_spec_polynomial K₁
  have : Module.Finite ℚ K₁ := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : Algebra.FiniteType ℚ K₁[X] :=
    Algebra.FiniteType.trans (S := K₁) inferInstance inferInstance
  have hFT : LocallyOfFiniteType f₁ :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hNormBC : IsNormalScheme (pullback f₁ g) := inferInstance
  have hNotIntBC : ¬ IsIntegral (pullback f₁ g) := fun hIntBC ↦ by
    have : IrreducibleSpace ↥(pullback f₁ g) := inferInstance
    exact hNotGI ((geometricallyIrreducible_iff_irreducibleSpace_separableClosure f₁).mpr this)
  exact ⟨hNontriv, hNorm, hInt, hFT, hNormBC, hNotGC, hNotGI, hNotIntBC⟩

end Witnesses

end AlgebraicGeometry
