module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.CartierDuality
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtale
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.EtaleQuotient
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.StandardGroups
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.FrobeniusVerschiebung
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Finite
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Scheme
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
import TauCeti.Algebra.TensorProduct.Ideal
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic
import TauCeti.RingTheory.Etale.Reduced
import TauCeti.RingTheory.Henselian.FiniteEtale

/-!
# Short Exact Sequences, Connected/Étale/Multiplicative Structure, and Perfect-Field Splitting

This module develops short exact sequences of Barsotti-Tate (`p`-divisible) groups, the
connected/étale/multiplicative predicates and their Serre-duality and base-change properties,
and the canonical unique splitting of the connected-étale exact sequence for finite locally
free commutative group schemes over any perfect field.

## Main definitions

- `PaperLib.BarsottiTate.IsShortExactBT`: short exact sequences of Barsotti-Tate groups.
- `PaperLib.BarsottiTate.BarsottiTateGroup.IsConnected`, `IsEtale`, `IsMultiplicative`:
  connected, étale, and multiplicative predicates for Barsotti-Tate groups.
- `PaperLib.BarsottiTate.etaleSection`, `PaperLib.BarsottiTate.connectedEtaleSplitIso`:
  canonical splitting section and product isomorphism `H^0 × H^{et} ≅ H` over perfect fields.

## Main results

- `PaperLib.BarsottiTate.IsShortExactBT.height_eq`, `IsShortExactBT.baseChange`,
  `IsShortExactBT.serreDual`: height additivity, base-change, and Serre-duality preservation.
- `PaperLib.BarsottiTate.BarsottiTateGroup.IsMultiplicative.isConnected`: every multiplicative
  Barsotti-Tate group over a local ring of residue characteristic `p` is connected.
- `PaperLib.BarsottiTate.hom_eq_zero_of_etale_to_connected`,
  `PaperLib.BarsottiTate.etaleSection_unique`,
  `PaperLib.BarsottiTate.connectedEtaleSplitIso_naturality`: vanishing, uniqueness, and
  naturality of the perfect-field splitting.

## References

- J. Tate (1967), *p-divisible groups*, Proc. Conf. Local Fields (Driebergen, 1966), 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, Lecture Notes in Math. 302, Springer.
- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, Ch. I-II.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

public section

namespace PaperLib.BarsottiTate

private noncomputable abbrev hopfEquiv (R : Type u) [CommRing R] :=
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R

/-- Reconstruct a morphism `G ⟶ H` of finite group schemes from a map of coordinate Hopf algebras.
-/
noncomputable def ofCoordHopfMap {R : Type u} [CommRing R] {G H : FiniteGroupScheme R}
    (φ : coordinateHopfAlgebra R H ⟶ coordinateHopfAlgebra R G) : G ⟶ H :=
  ((hopfEquiv R).rightOp.inverse.preimage φ).unop

theorem coordHopfMap_ofCoordHopfMap {R : Type u} [CommRing R] {G H : FiniteGroupScheme R}
    (φ : coordinateHopfAlgebra R H ⟶ coordinateHopfAlgebra R G) :
    coordHopfMap (ofCoordHopfMap φ) = φ := by
  rw [coordHopfMap_def, ofCoordHopfMap, Quiver.Hom.op_unop]
  exact (hopfEquiv R).rightOp.inverse.map_preimage φ

theorem coordHopfMap_zeroHom {R : Type u} [CommRing R] {G H : FiniteGroupScheme R} :
    coordHopfMap (zeroHom G H) =
      ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom R (coordinateHopfAlgebra R G)).comp
          (Bialgebra.counitBialgHom R (coordinateHopfAlgebra R H)))) := by
  let triv := FiniteLocallyFreeBicommutativeHopfAlgCat.of R R
  let T := (hopfEquiv R).functor.obj (op triv)
  let eT : coordinateHopfAlgebra R T ≅ triv := ((hopfEquiv R).unitIso.app (op triv)).unop
  have htriv : IsZero T := by
    refine ⟨fun X ↦ ⟨{
        default := ofCoordHopfMap (ObjectProperty.homMk
          (_root_.CommHopfAlgCat.ofHom (Bialgebra.counitBialgHom R _)) ≫ eT.inv)
        uniq := fun g ↦ by
          apply coordHopfMap_injective; apply (cancel_mono eT.hom).mp
          rw [coordHopfMap_ofCoordHopfMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro x
          exact LinearMap.congr_fun (CoalgHom.counit_comp
            (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
              (coordHopfMap g ≫ eT.hom)).toCoalgHom) x }⟩,
      fun X ↦ ⟨{
        default := ofCoordHopfMap (eT.hom ≫ ObjectProperty.homMk
          (_root_.CommHopfAlgCat.ofHom (Bialgebra.unitBialgHom R _)))
        uniq := fun g ↦ by
          apply coordHopfMap_injective; apply (cancel_epi eT.inv).mp
          rw [coordHopfMap_ofCoordHopfMap, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro r
          change (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (eT.inv ≫ coordHopfMap g)).toAlgHom (algebraMap R triv.obj r) =
            algebraMap R (coordinateHopfAlgebra R X) r
          exact (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (eT.inv ≫ coordHopfMap g)).toAlgHom.commutes r }⟩⟩
  let g1 : G ⟶ T := ofCoordHopfMap (eT.hom ≫ ObjectProperty.homMk
    (_root_.CommHopfAlgCat.ofHom (Bialgebra.unitBialgHom R _)))
  let g2 : T ⟶ H := ofCoordHopfMap (ObjectProperty.homMk
    (_root_.CommHopfAlgCat.ofHom (Bialgebra.counitBialgHom R _)) ≫ eT.inv)
  rw [← show g1 ≫ g2 = zeroHom G H by rw [htriv.eq_of_tgt g1 (zeroHom G T), zeroHom_comp],
    coordHopfMap_comp, coordHopfMap_ofCoordHopfMap, coordHopfMap_ofCoordHopfMap, Category.assoc,
    ← Category.assoc eT.inv, Iso.inv_hom_id, Category.id_comp]
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro _; rfl

theorem isZero_of_id_eq_zeroHom {R : Type u} [CommRing R] {H : FiniteGroupScheme R}
    (hid : 𝟙 H = zeroHom H H) : IsZero H := by
  refine ⟨fun Y ↦ ⟨{ default := zeroHom H Y, uniq := fun f ↦ ?_ }⟩,
    fun Y ↦ ⟨{ default := zeroHom Y H, uniq := fun f ↦ ?_ }⟩⟩
  · rw [← Category.id_comp f, hid, zeroHom_comp]
  · rw [← Category.comp_id f, hid, comp_zeroHom]

theorem isIso_of_isShortExact_isZero_left {R : Type u} [CommRing R]
    {K G Q : FiniteGroupScheme R} {i : K ⟶ G} {π : G ⟶ Q}
    (hex : IsShortExact i π) (hZ : IsZero K) : IsIso π := by
  obtain ⟨s, hs, _⟩ := hex.isCokernel (𝟙 G) (hZ.eq_of_src _ _)
  have : Epi π := hex.epi_right
  exact ⟨⟨s, hs, (cancel_epi π).mp
    (by rw [← Category.assoc, hs, Category.id_comp, Category.comp_id])⟩⟩

theorem isIso_of_isShortExact_isZero_right {R : Type u} [CommRing R]
    {K G Q : FiniteGroupScheme R} {i : K ⟶ G} {π : G ⟶ Q}
    (hex : IsShortExact i π) (hZ : IsZero Q) : IsIso i := by
  obtain ⟨l, hl, _⟩ := hex.isKernel (𝟙 G) (hZ.eq_of_tgt _ _)
  have : Mono i := hex.mono_left
  exact ⟨⟨l, (cancel_mono i).mp
    (by rw [Category.assoc, hl, Category.comp_id, Category.id_comp]), hl⟩⟩

theorem isIso_of_bijective_coordHopfMap {R : Type u} [CommRing R]
    {G H : FiniteGroupScheme R} (f : G ⟶ H)
    (hbij : Function.Bijective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (coordHopfMap f))) : IsIso f := by
  let eAlg := AlgEquiv.ofBijective
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap f)).toAlgHom hbij
  let φinv : coordinateHopfAlgebra R G ⟶ coordinateHopfAlgebra R H :=
    ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
      { eAlg.symm.toAlgHom with
        map_smul' := fun r x ↦ map_smul eAlg.symm r x
        counit_comp := by
          ext x; obtain ⟨a, rfl⟩ := hbij.2 x
          change Coalgebra.counit (R := R) (eAlg.symm (eAlg a)) = Coalgebra.counit (R := R) (eAlg a)
          rw [eAlg.symm_apply_apply]
          exact (LinearMap.congr_fun (CoalgHom.counit_comp
            (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
              (coordHopfMap f)).toCoalgHom) a).symm
        map_comp_comul := by
          ext x; obtain ⟨a, rfl⟩ := hbij.2 x
          have hc : TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap
              (Coalgebra.comul (R := R) a) = Coalgebra.comul (R := R) (eAlg a) :=
            LinearMap.congr_fun (CoalgHom.map_comp_comul
              (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
                (coordHopfMap f)).toCoalgHom) a
          change TensorProduct.map eAlg.symm.toLinearMap eAlg.symm.toLinearMap
              (Coalgebra.comul (R := R) (eAlg a)) =
            Coalgebra.comul (R := R) (eAlg.symm (eAlg a))
          rw [eAlg.symm_apply_apply, ← hc]
          change ((TensorProduct.map eAlg.symm.toLinearMap eAlg.symm.toLinearMap).comp
            (TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap)) _ = _
          rw [← TensorProduct.map_comp, show eAlg.symm.toLinearMap.comp eAlg.toLinearMap =
            LinearMap.id from LinearMap.ext eAlg.symm_apply_apply, TensorProduct.map_id,
            LinearMap.id_apply] })
  have : IsIso (coordHopfMap f) := ⟨⟨φinv,
    FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext (BialgHom.ext fun a ↦ eAlg.symm_apply_apply a),
    FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
      (BialgHom.ext fun b ↦ eAlg.apply_symm_apply b)⟩⟩
  have : IsIso ((hopfEquiv R).rightOp.inverse.map f.op) := by
    rw [← coordHopfMap_def]; infer_instance
  have : IsIso f.op := isIso_of_fully_faithful (hopfEquiv R).rightOp.inverse f.op
  exact isIso_of_op f

theorem isShortExact_kerι {R : Type u} [CommRing R] {G H : FiniteGroupScheme R}
    (f : G ⟶ H) [Flat ((forgetToGrp R).map f).hom.hom.left]
    (hsurj : Surjective ((forgetToGrp R).map f).hom.hom.left) :
    IsShortExact (kerι f) f := by
  have hcl : IsClosedImmersion ((forgetToGrp R).map (kerι f)).hom.hom.left := by
    have hpb := GroupScheme.isPullback_kernel_left ((forgetToGrp R).map f)
    have hcl_z : IsClosedImmersion
        ((forgetToGrp R).map (zeroHom (trivialObj R) H)).hom.hom.left := by
      rw [isClosedImmersion_iff_surjective_coordHopfMap, coordHopfMap_zeroHom]
      have hid : 𝟙 (trivialObj R) = zeroHom (trivialObj R) (trivialObj R) :=
        (isZero_trivialObj R).eq_of_src _ _
      intro y
      have hy : algebraMap R (coordinateHopfAlgebra R (trivialObj R))
          (Coalgebra.counit (R := R) y) = y :=
        (congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom m y)
          (by rw [← coordHopfMap_id, hid, coordHopfMap_zeroHom] :
            𝟙 (coordinateHopfAlgebra R (trivialObj R)) = ObjectProperty.homMk
              (_root_.CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom R _).comp
                (Bialgebra.counitBialgHom R _))))).symm
      refine ⟨algebraMap R (coordinateHopfAlgebra R H) (Coalgebra.counit (R := R) y), ?_⟩
      change algebraMap R _ (Coalgebra.counit (R := R)
        (algebraMap R (coordinateHopfAlgebra R H) (Coalgebra.counit (R := R) y))) = y
      rw [Bialgebra.counit_algebraMap, hy]
    have heq : ((forgetToGrp R).map (zeroHom (trivialObj R) H)).hom.hom.left =
        (MonObj.one (X := H.obj.obj.X)).left := by
      rw [forgetToGrp_map_zeroHom]
      exact Category.id_comp (MonObj.one (X := H.obj.obj.X)).left
    rw [heq] at hcl_z
    exact MorphismProperty.of_isPullback hpb.flip hcl_z
  refine ⟨kerι_comp f, hcl, inferInstance, hsurj, fun {W} u hu ↦ ?_⟩
  have hff : (forgetToGrp R).FullyFaithful := .ofFullyFaithful _
  have hu' : (forgetToGrp R).map u ≫ (forgetToGrp R).map f = 0 := by
    rw [← CategoryTheory.Functor.map_comp, hu, forgetToGrp_map_zeroHom]
  let l : W ⟶ kerObj f := ObjectProperty.homMk (ObjectProperty.homMk
    (kernel.lift ((forgetToGrp R).map f) ((forgetToGrp R).map u) hu'))
  have hl : l ≫ kerι f = u := hff.map_injective (kernel.lift_ι _ _ hu')
  have : Mono (kerι f) := (forgetToGrp R).mono_of_mono_map equalizer.ι_mono
  exact ⟨l, hl, fun l' hl' ↦ (cancel_mono (kerι f)).mp (hl'.trans hl.symm)⟩

/-- Canonical base-change isomorphism for coordinate Hopf algebras of finite group schemes. -/
noncomputable def coordHopfBaseChangeIso {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (H : FiniteGroupScheme R) :
    coordinateHopfAlgebra S ((baseChangeFiniteGroupScheme (algebraMap R S)).obj H) ≅
      FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S (coordinateHopfAlgebra R H) :=
  ((hopfEquiv S).rightOp.inverse.mapIso ((baseChangeFiniteGroupSchemeIso S).app H).symm.op) ≪≫
    coordinateHopfAlgebraBaseChangeIso S H

theorem flat_of_etale_hom {R : Type u} [CommRing R] {H₁ H₂ : FiniteGroupScheme R}
    (h₁ : Etale H₁.obj.obj.X.hom) (h₂ : Etale H₂.obj.obj.X.hom) (f : H₁ ⟶ H₂) :
    Flat ((forgetToGrp R).map f).hom.hom.left := by
  have : Etale H₂.obj.obj.X.hom := h₂
  have hcomp : ((forgetToGrp R).map f).hom.hom.left ≫ H₂.obj.obj.X.hom = H₁.obj.obj.X.hom :=
    Over.w ((forgetToGrp R).map f).hom.hom
  have : Etale (((forgetToGrp R).map f).hom.hom.left ≫ H₂.obj.obj.X.hom) := hcomp.symm ▸ h₁
  have : Etale ((forgetToGrp R).map f).hom.hom.left :=
    Etale.of_comp ((forgetToGrp R).map f).hom.hom.left H₂.obj.obj.X.hom
  infer_instance

theorem isZero_etaleQuotient_of_isLocalRing {R : Type u} [CommRing R] [HenselianLocalRing R]
    (H : FiniteGroupScheme R) [IsLocalRing (coordinateHopfAlgebra R H)] :
    IsZero (etaleQuotient H) := by
  have : IsIso (connectedIncl H) := isIso_connectedIncl_of_isLocalRing H
  have hproj0 : etaleProj H = zeroHom H (etaleQuotient H) :=
    (cancel_epi (connectedIncl H)).mp <| by
      rw [(connectedEtale_isShortExact H).comp_eq_zero, comp_zeroHom]
  have : Epi (etaleProj H) := (connectedEtale_isShortExact H).epi_right
  exact isZero_of_id_eq_zeroHom <| (cancel_epi (etaleProj H)).mp <| by
    rw [Category.comp_id, comp_zeroHom, hproj0]

theorem isLocalRing_coordHopf_of_iso {R : Type u} [CommRing R] {H₁ H₂ : FiniteGroupScheme R}
    (e : H₁ ≅ H₂) [IsLocalRing (coordinateHopfAlgebra R H₁)] :
    IsLocalRing (coordinateHopfAlgebra R H₂) := by
  have : IsIso (coordHopfMap e.hom) := by rw [coordHopfMap_def]; infer_instance
  exact (RingEquiv.ofBijective
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap e.hom)).toAlgHom.toRingHom
    (ConcreteCategory.bijective_of_isIso (coordHopfMap e.hom))).symm.isLocalRing

theorem etale_of_iso {R : Type u} [CommRing R] {H₁ H₂ : FiniteGroupScheme R} (e : H₁ ≅ H₂)
    (h₁ : Etale H₁.obj.obj.X.hom) : Etale H₂.obj.obj.X.hom := by
  have : Etale H₁.obj.obj.X.hom := h₁
  have hcomp : ((forgetToGrp R).map e.inv).hom.hom.left ≫ H₁.obj.obj.X.hom = H₂.obj.obj.X.hom :=
    Over.w ((forgetToGrp R).map e.inv).hom.hom
  have : IsIso ((forgetToGrp R).map e.inv).hom.hom.left :=
    CategoryTheory.Functor.map_isIso (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _) e.inv
  rw [← hcomp]; infer_instance

theorem etale_baseChange {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (H : FiniteGroupScheme R) (hEt : Etale H.obj.obj.X.hom) :
    Etale ((baseChangeFiniteGroupScheme φ).obj H).obj.obj.X.hom := by
  have hcomp : ((baseChangeForgetToGrpIso φ).app H).hom.hom.hom.left ≫
      pullback.snd H.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ)) =
      ((baseChangeFiniteGroupScheme φ).obj H).obj.obj.X.hom :=
    Over.w ((baseChangeForgetToGrpIso φ).app H).hom.hom.hom
  have : IsIso ((baseChangeForgetToGrpIso φ).app H).hom.hom.hom.left :=
    CategoryTheory.Functor.map_isIso (Grp.forget _ ⋙ Over.forget _)
      ((baseChangeForgetToGrpIso φ).app H).hom
  have hEtPb : Etale (pullback.snd H.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ))) :=
    MorphismProperty.pullback_snd H.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ)) hEt
  rw [← hcomp]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @Etale) _ _).mpr hEtPb

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
theorem finrank_eq_coordHopf_finrank {R : Type u} [CommRing R] [IsLocalRing R]
    (H : FiniteGroupScheme R) (x : Spec (CommRingCat.of R)) :
    H.obj.obj.X.hom.finrank x = Module.finrank R (coordinateHopfAlgebra R H) := by
  let E := hopfEquiv R
  let eH := (E.counitIso.app H).symm
  let αH := (functorCompιIso R).app (op (coordinateHopfAlgebra R H))
  let isoLeft : H.obj.obj.X.left ≅
      ((hopfSpec (CommRingCat.of R)).obj (op (coordinateHopfAlgebra R H).obj)).X.left :=
    (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _).mapIso eH ≪≫
      (Grp.forget _ ⋙ Over.forget _).mapIso αH
  have hsq : H.obj.obj.X.hom = isoLeft.hom ≫
      ((hopfSpec (CommRingCat.of R)).obj (op (coordinateHopfAlgebra R H).obj)).X.hom := by
    have h1 := Over.w ((forgetToGrp R).map eH.hom).hom.hom
    have h2 := Over.w αH.hom.hom.hom
    exact h1.symm.trans ((congrArg (fun m ↦ ((forgetToGrp R).map eH.hom).hom.hom.left ≫ m)
      h2.symm).trans (Category.assoc _ _ _).symm)
  have hfl : Flat ((hopfSpec (CommRingCat.of R)).obj (op (coordinateHopfAlgebra R H).obj)).X.hom :=
    (TauCeti.moduleFlat_iff_flat_hopfSpec R (coordinateHopfAlgebra R H).obj).mp inferInstance
  have hfi : IsFinite ((hopfSpec (CommRingCat.of R)).obj
      (op (coordinateHopfAlgebra R H).obj)).X.hom :=
    (TauCeti.moduleFinite_iff_isFinite_hopfSpec R (coordinateHopfAlgebra R H).obj).mp inferInstance
  have : Module.Free R (coordinateHopfAlgebra R H) := Module.free_of_flat_of_isLocalRing
  rw [hsq, congrFun (@Scheme.Hom.finrank_comp_left_of_isIso _ _ _ isoLeft.hom _
    inferInstance hfl hfi) x, TauCeti.finrank_hopfSpec R (coordinateHopfAlgebra R H).obj x]
  exact congrFun (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := coordinateHopfAlgebra R H)) x

theorem finrank_pos_of_isLocalRing {R : Type u} [CommRing R] [IsLocalRing R]
    (H : FiniteGroupScheme R) (x : Spec (CommRingCat.of R)) :
    0 < H.obj.obj.X.hom.finrank x := by
  rw [finrank_eq_coordHopf_finrank]
  have : Module.Free R (coordinateHopfAlgebra R H) := Module.free_of_flat_of_isLocalRing
  have : Nontrivial (coordinateHopfAlgebra R H) :=
    (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R H)).toRingHom.domain_nontrivial
  let b := Module.Free.chooseBasis R (coordinateHopfAlgebra R H)
  rw [Module.finrank_eq_card_basis b]
  exact Fintype.card_pos_iff.mpr <| by
    by_contra h
    rw [not_nonempty_iff] at h
    have : Subsingleton (coordinateHopfAlgebra R H) := b.repr.toEquiv.subsingleton
    exact not_subsingleton (coordinateHopfAlgebra R H) this

section ShortExactBT

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]

/-- A short exact sequence `0 → G₀ →[i] G →[π] G₁ → 0` of Barsotti-Tate groups over `R`, defined
as levelwise short exactness `0 → G₀[p^n] → G[p^n] → G₁[p^n] → 0` for every `n : ℕ`. -/
def IsShortExactBT {h₀ h h₁ : ℕ} {G₀ : BarsottiTateGroup R p h₀}
    {G : BarsottiTateGroup R p h} {G₁ : BarsottiTateGroup R p h₁}
    (i : BarsottiTateHom G₀ G) (π : BarsottiTateHom G G₁) : Prop :=
  ∀ n : ℕ, IsShortExact (i.app n) (π.app n)

theorem isShortExactBT_iff {h₀ h h₁ : ℕ} {G₀ : BarsottiTateGroup R p h₀}
    {G : BarsottiTateGroup R p h} {G₁ : BarsottiTateGroup R p h₁}
    (i : BarsottiTateHom G₀ G) (π : BarsottiTateHom G G₁) :
    IsShortExactBT i π ↔ ∀ n : ℕ, IsShortExact (i.app n) (π.app n) := Iff.rfl

namespace IsShortExactBT

variable {h₀ h h₁ : ℕ} {G₀ : BarsottiTateGroup R p h₀} {G : BarsottiTateGroup R p h}
  {G₁ : BarsottiTateGroup R p h₁} {i : BarsottiTateHom G₀ G} {π : BarsottiTateHom G G₁}

/-- Level-`n` short exact sequence of finite group schemes extracted from `IsShortExactBT`. -/
theorem level (hex : IsShortExactBT i π) (n : ℕ) : IsShortExact (i.app n) (π.app n) := hex n

/-- The composite `i.comp π` in a short exact sequence of Barsotti-Tate groups vanishes. -/
theorem comp_eq_zero (hex : IsShortExactBT i π) : i.comp π = 0 :=
  BarsottiTateHom.ext fun n ↦ (hex n).comp_eq_zero

/-- Height is additive in a short exact sequence of Barsotti-Tate groups over a nontrivial ring. -/
theorem height_eq [Nontrivial R] (hex : IsShortExactBT i π) : h = h₀ + h₁ := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let x : Spec (CommRingCat.of R) := ⟨m, hm.isPrime⟩
  have hmul := (hex 1).finrank_eq_mul x
  rw [G.order_eq 1 x, G₀.order_eq 1 x, G₁.order_eq 1 x, one_mul, one_mul, one_mul, ← pow_add]
    at hmul
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hmul

/-- Base change preserves short exact sequences of Barsotti-Tate groups. -/
theorem baseChange {S : Type u} [CommRing S] (φ : R →+* S) (hex : IsShortExactBT i π) :
    IsShortExactBT (i.baseChange φ) (π.baseChange φ) := fun n ↦ by
  rw [BarsottiTateHom.baseChange_app, BarsottiTateHom.baseChange_app]; exact (hex n).baseChange φ

/-- Serre duality sends a short exact sequence `0 → G₀ → G → G₁ → 0` to
`0 → G₁^D → G^D → G₀^D → 0`. -/
theorem serreDual (hex : IsShortExactBT i π) :
    IsShortExactBT (serreDualMap π) (serreDualMap i) := fun n ↦ by
  rw [serreDualMap_app, serreDualMap_app]; exact (hex n).cartierDual

/-- Stability of `IsShortExactBT` under isomorphisms of the three terms. -/
theorem of_iso {h₀' h' h₁' : ℕ} {G₀' : BarsottiTateGroup R p h₀'}
    {G' : BarsottiTateGroup R p h'} {G₁' : BarsottiTateGroup R p h₁'}
    {i' : BarsottiTateHom G₀' G'} {π' : BarsottiTateHom G' G₁'}
    (hex : IsShortExactBT i π) (e₀ : BarsottiTateIso G₀ G₀') (e : BarsottiTateIso G G')
    (e₁ : BarsottiTateIso G₁ G₁') (hi : e₀.hom.comp i' = i.comp e.hom)
    (hπ : e.hom.comp π' = π.comp e₁.hom) : IsShortExactBT i' π' := fun n ↦
  (hex n).of_iso
    ⟨e₀.hom.app n, e₀.inv.app n, congrArg (·.app n) e₀.hom_inv_id, congrArg (·.app n) e₀.inv_hom_id⟩
    ⟨e.hom.app n, e.inv.app n, congrArg (·.app n) e.hom_inv_id, congrArg (·.app n) e.inv_hom_id⟩
    ⟨e₁.hom.app n, e₁.inv.app n, congrArg (·.app n) e₁.hom_inv_id, congrArg (·.app n) e₁.inv_hom_id⟩
    (congrArg (·.app n) hi) (congrArg (·.app n) hπ)

end IsShortExactBT

end ShortExactBT

section ConnectedEtaleMultiplicativeBT

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]

/-- A Barsotti-Tate group `G` over `R` is **connected** if every truncation `G[p^n]` has a local
coordinate Hopf algebra. -/
def BarsottiTateGroup.IsConnected {h : ℕ} (G : BarsottiTateGroup R p h) : Prop :=
  ∀ n : ℕ, IsLocalRing (coordinateHopfAlgebra R (G.level n))

/-- A Barsotti-Tate group `G` over `R` is **étale** if every truncation `G[p^n]` is étale over
`Spec R`. -/
def BarsottiTateGroup.IsEtale {h : ℕ} (G : BarsottiTateGroup R p h) : Prop :=
  ∀ n : ℕ, Etale (G.level n).obj.obj.X.hom

/-- A Barsotti-Tate group `G` over `R` is of **multiplicative type** if its Serre dual `G^D` is
étale. -/
def BarsottiTateGroup.IsMultiplicative {h : ℕ} (G : BarsottiTateGroup R p h) : Prop :=
  (serreDual G).IsEtale

theorem BarsottiTateGroup.isConnected_def {h : ℕ} (G : BarsottiTateGroup R p h) :
    G.IsConnected ↔ ∀ n : ℕ, IsLocalRing (coordinateHopfAlgebra R (G.level n)) := Iff.rfl

theorem BarsottiTateGroup.isEtale_def {h : ℕ} (G : BarsottiTateGroup R p h) :
    G.IsEtale ↔ ∀ n : ℕ, Etale (G.level n).obj.obj.X.hom := Iff.rfl

theorem BarsottiTateGroup.isMultiplicative_def {h : ℕ} (G : BarsottiTateGroup R p h) :
    G.IsMultiplicative ↔ (serreDual G).IsEtale := Iff.rfl

theorem BarsottiTateGroup.isConnected_of_iso {h₁ h₂ : ℕ} {G₁ : BarsottiTateGroup R p h₁}
    {G₂ : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G₁ G₂) (hG : G₁.IsConnected) :
    G₂.IsConnected := fun n ↦ have := hG n; isLocalRing_coordHopf_of_iso (e.levelIso n)

theorem BarsottiTateGroup.isEtale_of_iso {h₁ h₂ : ℕ} {G₁ : BarsottiTateGroup R p h₁}
    {G₂ : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G₁ G₂) (hG : G₁.IsEtale) :
    G₂.IsEtale := fun n ↦ etale_of_iso (e.levelIso n) (hG n)

theorem BarsottiTateGroup.isMultiplicative_of_iso {h₁ h₂ : ℕ} {G₁ : BarsottiTateGroup R p h₁}
    {G₂ : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G₁ G₂) (hG : G₁.IsMultiplicative) :
    G₂.IsMultiplicative := fun n ↦
  etale_of_iso ((cartierDualFunctor R).mapIso (e.levelIso n).symm.op) (hG n)

/-- The standard constant étale Barsotti-Tate group `(ℚ_p / ℤ_p)^r` is étale. -/
theorem BarsottiTateGroup.isEtale_constantEtaleBT (r : ℕ) : (constantEtaleBT R p r).IsEtale :=
  fun n ↦ etale_constantEtaleBT_level R p r n

/-- The standard multiplicative Barsotti-Tate group `μ_{p^∞}^d` is of multiplicative type. -/
theorem BarsottiTateGroup.isMultiplicative_multiplicativeBT (d : ℕ) :
    (multiplicativeBT R p d).IsMultiplicative :=
  BarsottiTateGroup.isEtale_of_iso (multiplicativeSerreDualIso R p d).symm
    (BarsottiTateGroup.isEtale_constantEtaleBT d)

/-- The Serre dual `G^D` is étale if and only if `G` is of multiplicative type. -/
theorem BarsottiTateGroup.isEtale_serreDual_iff {h : ℕ} (G : BarsottiTateGroup R p h) :
    (serreDual G).IsEtale ↔ G.IsMultiplicative := Iff.rfl

/-- The Serre dual `G^D` is of multiplicative type if and only if `G` is étale. -/
theorem BarsottiTateGroup.isMultiplicative_serreDual_iff {h : ℕ} (G : BarsottiTateGroup R p h) :
    (serreDual G).IsMultiplicative ↔ G.IsEtale :=
  ⟨fun hM ↦ BarsottiTateGroup.isEtale_of_iso (serreDualDualIso G).symm hM,
   fun hE ↦ BarsottiTateGroup.isEtale_of_iso (serreDualDualIso G) hE⟩

/-- Étaleness of Barsotti-Tate groups is stable under arbitrary base change. -/
theorem BarsottiTateGroup.IsEtale.baseChange {S : Type u} [CommRing S] {h : ℕ}
    {G : BarsottiTateGroup R p h} (hEt : G.IsEtale) (φ : R →+* S) :
    (G.baseChange φ).IsEtale := fun n ↦ etale_baseChange φ (G.level n) (hEt n)

/-- Multiplicative type of Barsotti-Tate groups is stable under arbitrary base change. -/
theorem BarsottiTateGroup.IsMultiplicative.baseChange {S : Type u} [CommRing S] {h : ℕ}
    {G : BarsottiTateGroup R p h} (hM : G.IsMultiplicative) (φ : R →+* S) :
    (G.baseChange φ).IsMultiplicative :=
  BarsottiTateGroup.isEtale_of_iso (baseChangeSerreDualIso φ G).symm
    (BarsottiTateGroup.IsEtale.baseChange hM φ)

/-- Over a Henselian local ring, a Barsotti-Tate group is connected iff every levelwise
connected-component inclusion `G[p^n]^0 ↪ G[p^n]` is an isomorphism. -/
theorem BarsottiTateGroup.isConnected_iff_isIso_connectedIncl [HenselianLocalRing R] {h : ℕ}
    (G : BarsottiTateGroup R p h) :
    G.IsConnected ↔ ∀ n : ℕ, IsIso (connectedIncl (G.level n)) :=
  forall_congr' fun n ↦ (isIso_connectedIncl_iff_isLocalRing (G.level n)).symm

/-- Over a Henselian local ring, a Barsotti-Tate group is connected iff every levelwise étale
quotient `G[p^n]^{et}` is trivial. -/
theorem BarsottiTateGroup.isConnected_iff_isZero_etaleQuotient [HenselianLocalRing R] {h : ℕ}
    (G : BarsottiTateGroup R p h) :
    G.IsConnected ↔ ∀ n : ℕ, IsZero (etaleQuotient (G.level n)) :=
  forall_congr' fun n ↦
    ⟨fun _ ↦ isZero_etaleQuotient_of_isLocalRing (G.level n), fun hZ ↦
      (isIso_connectedIncl_iff_isLocalRing _).mp
        (isIso_of_isShortExact_isZero_right (connectedEtale_isShortExact _) hZ)⟩

/-- Over a Henselian local ring, a Barsotti-Tate group is étale iff every levelwise étale quotient
projection `G[p^n] ↠ G[p^n]^{et}` is an isomorphism. -/
theorem BarsottiTateGroup.isEtale_iff_isIso_etaleProj [HenselianLocalRing R] {h : ℕ}
    (G : BarsottiTateGroup R p h) :
    G.IsEtale ↔ ∀ n : ℕ, IsIso (etaleProj (G.level n)) :=
  forall_congr' fun n ↦ (isIso_etaleProj_iff_etale (G.level n)).symm

/-- Over a Henselian local ring, a Barsotti-Tate group is étale iff every levelwise connected
component `G[p^n]^0` is trivial. -/
theorem BarsottiTateGroup.isEtale_iff_isZero_connectedComponent [HenselianLocalRing R] {h : ℕ}
    (G : BarsottiTateGroup R p h) :
    G.IsEtale ↔ ∀ n : ℕ, IsZero (connectedComponent (G.level n)) := by
  rw [G.isEtale_iff_isIso_etaleProj]
  refine forall_congr' fun n ↦ ⟨fun hIso ↦ ?_, fun hZ ↦
    isIso_of_isShortExact_isZero_left (connectedEtale_isShortExact (G.level n)) hZ⟩
  have hincl0 : connectedIncl (G.level n) =
      zeroHom (connectedComponent (G.level n)) (G.level n) :=
    (cancel_mono (etaleProj (G.level n))).mp <| by
      rw [(connectedEtale_isShortExact (G.level n)).comp_eq_zero, zeroHom_comp]
  have : Mono (connectedIncl (G.level n)) := mono_connectedIncl (G.level n)
  exact isZero_of_id_eq_zeroHom <| (cancel_mono (connectedIncl (G.level n))).mp <| by
    rw [Category.id_comp, zeroHom_comp, hincl0]

theorem isLocalRing_of_tensor_residueField [IsLocalRing R]
    {A : Type u} [CommRing A] [Algebra R A] [Module.Finite R A]
    (hloc : IsLocalRing (IsLocalRing.ResidueField R ⊗[R] A)) : IsLocalRing A := by
  let k := IsLocalRing.ResidueField R; let 𝔪 := IsLocalRing.maximalIdeal R
  let eRk : (R ⧸ 𝔪) ≃ₐ[R] k := (Ideal.quotientEquivAlgOfEq R IsLocalRing.ker_residue.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R k) IsLocalRing.residue_surjective)
  let eAk : (A ⧸ 𝔪.map (algebraMap R A)) ≃+* (k ⊗[R] A) :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A 𝔪).toRingEquiv.trans
      (Algebra.TensorProduct.congr (R := R) eRk (AlgEquiv.refl : A ≃ₐ[R] A)).toRingEquiv
  have : IsLocalRing (A ⧸ 𝔪.map (algebraMap R A)) := eAk.symm.isLocalRing
  have : Nontrivial A := (Ideal.Quotient.mk (𝔪.map (algebraMap R A))).domain_nontrivial
  refine IsLocalRing.of_unique_max_ideal ?_
  obtain ⟨M₀, hM₀⟩ := Ideal.exists_maximal A
  refine ⟨M₀, hM₀, fun M hM ↦ ?_⟩
  have hle : ∀ N : Ideal A, N.IsMaximal → 𝔪.map (algebraMap R A) ≤ N := fun N hN ↦
    Ideal.map_le_iff_le_comap.mpr <| (IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R A)
        (fun x ↦ (Algebra.IsIntegral.of_finite R A).isIntegral x) N)).ge
  let q := Ideal.Quotient.mk (𝔪.map (algebraMap R A))
  have hmaxq : ∀ N : Ideal A, N.IsMaximal → (N.map q).IsMaximal := fun N hN ↦
    Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr <|
      (DoubleQuot.quotQuotEquivQuotOfLE (hle N hN)).toMulEquiv.isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient N).mp hN)
  have heq : M.map q = M₀.map q :=
    (IsLocalRing.eq_maximalIdeal (hmaxq M hM)).trans
      (IsLocalRing.eq_maximalIdeal (hmaxq M₀ hM₀)).symm
  have hiff : ∀ N : Ideal A, 𝔪.map (algebraMap R A) ≤ N → ∀ x, q x ∈ N.map q ↔ x ∈ N :=
    fun N hN x ↦ by
      rw [Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa using N.add_mem hy (hN ((Ideal.Quotient.eq).mp hyx.symm)),
        fun hx ↦ ⟨x, hx, rfl⟩⟩
  ext x; rw [← hiff M (hle M hM), heq, hiff M₀ (hle M₀ hM₀)]

/-- Over a local ring `R` whose residue field has characteristic `p`, every multiplicative-type
Barsotti-Tate group is connected. -/
theorem BarsottiTateGroup.IsMultiplicative.isConnected [IsLocalRing R]
    [CharP (IsLocalRing.ResidueField R) p] {h : ℕ} {G : BarsottiTateGroup R p h}
    (hM : G.IsMultiplicative) : G.IsConnected := by
  intro n
  let k := IsLocalRing.ResidueField R; let φ : R →+* k := IsLocalRing.residue R
  have hEtD : Etale (cartierDualObj ((G.baseChange φ).level n)).obj.obj.X.hom := hM.baseChange φ n
  have hF0 : iterRelativeFrobenius p n ((G.baseChange φ).level n) =
      zeroHom _ (frobeniusTwistIter p n ((G.baseChange φ).level n)) :=
    iterRelativeFrobenius_eq_zero_of_cartierDual_etale_of_isLocalRing p n _
      ((G.baseChange φ).mulBy_pow_level_eq_zero n)
  have : Etale (etaleQuotient ((G.baseChange φ).level n)).obj.obj.X.hom := etale_etaleQuotient _
  have : IsIso (iterRelativeFrobenius p n (etaleQuotient ((G.baseChange φ).level n))) :=
    isIso_iterRelativeFrobenius_of_etale p n _
  have hproj0 : etaleProj ((G.baseChange φ).level n) = zeroHom _ _ :=
    (cancel_mono (iterRelativeFrobenius p n (etaleQuotient ((G.baseChange φ).level n)))).mp <| by
      rw [iterRelativeFrobenius_naturality, hF0, zeroHom_comp, zeroHom_comp]
  have : Epi (etaleProj ((G.baseChange φ).level n)) := (connectedEtale_isShortExact _).epi_right
  have hZ : IsZero (etaleQuotient ((G.baseChange φ).level n)) := isZero_of_id_eq_zeroHom <|
    (cancel_epi (etaleProj ((G.baseChange φ).level n))).mp <| by
      rw [Category.comp_id, comp_zeroHom, hproj0]
  have : IsLocalRing (coordinateHopfAlgebra k ((baseChangeFiniteGroupScheme (algebraMap R k)).obj
      (G.level n))) := (isIso_connectedIncl_iff_isLocalRing _).mp
    (isIso_of_isShortExact_isZero_right (connectedEtale_isShortExact _) hZ)
  let eIso := coordHopfBaseChangeIso (R := R) (S := k) (G.level n)
  exact isLocalRing_of_tensor_residueField <| (RingEquiv.ofBijective
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eIso.hom).toAlgHom.toRingHom
    (ConcreteCategory.bijective_of_isIso eIso.hom)).isLocalRing

end ConnectedEtaleMultiplicativeBT

section PerfectFieldSplitting

private lemma isReduced_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (hA : IsReduced A) : IsReduced B := ⟨fun b ⟨n, hn⟩ ↦
  e.symm.injective ((IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩).trans
    (map_zero e.symm).symm)⟩

private lemma isReduced_of_etale_field {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    [Algebra.Etale k A] : IsReduced A := by
  obtain ⟨_, _, _, _, _, e, _⟩ := (Algebra.Etale.iff_exists_algEquiv_prod (K := k) (A := A)).mp
    inferInstance
  exact isReduced_of_ringEquiv e.toRingEquiv.symm inferInstance

private lemma isReduced_quotient_of_etale_field {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    [Algebra.Etale k A] (J : Ideal A) : IsReduced (A ⧸ J) := by
  obtain ⟨I, _, Ai, _, _, e, _⟩ := (Algebra.Etale.iff_exists_algEquiv_prod (K := k) (A := A)).mp
    inferInstance
  let J' : Ideal (∀ i : I, Ai i) := J.map e.toRingHom
  refine isReduced_of_ringEquiv (Ideal.quotientEquiv J J' e.toRingEquiv rfl).symm
    ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
  classical
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn; rw [Ideal.Quotient.eq_zero_iff_mem]
  let g : ∀ i : I, Ai i := fun i ↦ if f i = 0 then 0 else (f i ^ n)⁻¹ * f i
  have hmul : f ^ n * g = f := by
    ext i; simp only [Pi.mul_apply, Pi.pow_apply, g]
    split_ifs with hi
    · rw [hi, mul_zero]
    · rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hi), one_mul]
  rw [← hmul]; exact J'.mul_mem_right g hn

/-- Over any field `k`, every morphism from an étale finite group scheme to a connected finite
group scheme (local coordinate ring) is the zero morphism. -/
theorem hom_eq_zero_of_etale_to_connected {k : Type u} [Field k] {H₁ H₂ : FiniteGroupScheme k}
    (h₁ : Etale H₁.obj.obj.X.hom) [IsLocalRing (coordinateHopfAlgebra k H₂)] (f : H₁ ⟶ H₂) :
    f = zeroHom H₁ H₂ := by
  let A₁ := coordinateHopfAlgebra k H₁; let A₂ := coordinateHopfAlgebra k H₂
  have : Algebra.Etale k A₁ := (etale_hom_iff_algebraEtale H₁).mp h₁
  have : IsReduced A₁ := isReduced_of_etale_field (k := k) (A := A₁)
  have : IsArtinianRing A₂ := IsArtinianRing.of_finite k A₂
  let ε₂ := Bialgebra.counitAlgHom k A₂
  have hmax : RingHom.ker ε₂.toRingHom = IsLocalRing.maximalIdeal A₂ :=
    IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective ε₂.toRingHom fun c ↦ ⟨algebraMap k A₂ c, ε₂.commutes c⟩)
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson A₂
  have hjac : IsLocalRing.maximalIdeal A₂ = Ring.jacobson A₂ := by
    rw [← Ideal.jacobson_bot]; exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm
  apply coordHopfMap_injective; rw [coordHopfMap_zeroHom]
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro a
  let φ := (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap f)).toAlgHom
  have hmem : a - algebraMap k A₂ (ε₂ a) ∈ RingHom.ker ε₂.toRingHom := by
    rw [RingHom.mem_ker]; change ε₂ (a - algebraMap k A₂ (ε₂ a)) = 0; simp [ε₂]
  have hnil : IsNilpotent (a - algebraMap k A₂ (ε₂ a)) := ⟨N, by
    rw [← Ideal.mem_bot, ← Ideal.zero_eq_bot, ← hN]; exact Ideal.pow_mem_pow (hjac ▸ hmax ▸ hmem) N⟩
  have hnil' : IsNilpotent (φ a - φ (algebraMap k A₂ (ε₂ a))) := by
    simpa [map_sub] using hnil.map φ.toRingHom
  rw [φ.commutes] at hnil'
  exact sub_eq_zero.mp (IsNilpotent.eq_zero hnil')

private lemma eq_of_comp_etaleProj_eq {k : Type u} [Field k] {H₁ H₂ : FiniteGroupScheme k}
    (h₁ : Etale H₁.obj.obj.X.hom) {f g : H₁ ⟶ H₂}
    (h : f ≫ etaleProj H₂ = g ≫ etaleProj H₂) : f = g := by
  have hdiff : addHom f (negHom g) ≫ etaleProj H₂ = zeroHom H₁ (etaleQuotient H₂) := by
    apply toCommGrp_map_injective
    simp only [CategoryTheory.Functor.map_comp, toCommGrp_map_addHom, toCommGrp_map_negHom,
      Preadditive.add_comp, Preadditive.neg_comp, toCommGrp_map_zeroHom]
    rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_comp, add_neg_cancel]
  obtain ⟨v, hv, _⟩ := (connectedEtale_isShortExact H₂).isKernel _ hdiff
  have : HenselianLocalRing (coordinateHopfAlgebra k (connectedComponent H₂)) :=
    henselianLocalRing_coordinateHopfAlgebra_connectedComponent H₂
  have h0 : addHom f (negHom g) = zeroHom H₁ H₂ := by
    rw [← hv, hom_eq_zero_of_etale_to_connected h₁ v, zeroHom_comp]
  apply toCommGrp_map_injective
  have h1 := congrArg (toCommGrp k).map h0
  rw [toCommGrp_map_addHom, toCommGrp_map_negHom, toCommGrp_map_zeroHom] at h1
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1)

private lemma exists_etaleSection_perfectField {k : Type u} [Field k] [PerfectField k]
    (H : FiniteGroupScheme k) :
    ∃ s : etaleQuotient H ⟶ H, s ≫ etaleProj H = 𝟙 (etaleQuotient H) := by
  let A := coordinateHopfAlgebra k H; let N : Ideal A := nilradical A
  have hredQ : IsReduced (A ⧸ N) := ⟨fun x ⟨n, hn⟩ ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
    obtain ⟨m, hm⟩ := hn; rw [Ideal.Quotient.eq_zero_iff_mem]; exact ⟨n * m, by rwa [pow_mul]⟩⟩
  have hfinQ : Module.Finite k (A ⧸ N) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k N).toLinearMap Ideal.Quotient.mk_surjective
  have hetQ : Algebra.Etale k (A ⧸ N) :=
    (TauCeti.algebraEtale_iff_finite_and_isReduced (k := k) (A := A ⧸ N)).mpr ⟨hfinQ, hredQ⟩
  have hredQ2 : IsReduced ((A ⧸ N) ⊗[k] (A ⧸ N)) :=
    ((TauCeti.algebraEtale_iff_finite_and_isReduced (k := k) (A := (A ⧸ N) ⊗[k] (A ⧸ N))).mp
      (Algebra.Etale.comp k (A ⧸ N) ((A ⧸ N) ⊗[k] (A ⧸ N)))).2
  let qN : A →ₐ[k] A ⧸ N := Ideal.Quotient.mkₐ k N
  have hker_q2 : RingHom.ker (Algebra.TensorProduct.map qN qN).toRingHom =
      Ideal.leftTensorIdeal k A N ⊔ Ideal.rightTensorIdeal k A N := by
    have h := AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal qN qN
      Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
    have hkerN : RingHom.ker qN = N := Ideal.mk_ker
    change RingHom.ker (Algebra.TensorProduct.map qN qN) = _; rw [h, hkerN]
  let Nhopf : HopfIdeal k A := HopfIdeal.ofIdeal N
    (fun x hx ↦ by
      have hnil : IsNilpotent x := hx; rw [← hker_q2, RingHom.mem_ker]
      exact IsNilpotent.eq_zero
        (hnil.map ((Algebra.TensorProduct.map qN qN).comp (Bialgebra.comulAlgHom k A)).toRingHom))
    (fun x hx ↦ have hnil : IsNilpotent x := hx
      IsNilpotent.eq_zero (hnil.map (Bialgebra.counitAlgHom k A).toRingHom))
    (fun x hx ↦ have hnil : IsNilpotent x := hx
      hnil.map (HopfAlgebra.antipodeAlgHom k A).toRingHom)
  let Qobj := CommHopfAlgCat.quotient A.obj Nhopf
  let Qcat : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} k :=
    ⟨Qobj, (TauCeti.finiteLocallyFreeBicommutativeHopfAlgProperty_iff k Qobj).mpr
      ⟨hfinQ, inferInstance, isCocomm_quotient Nhopf⟩⟩
  let Hred : FiniteGroupScheme k := (hopfEquiv k).functor.obj (op Qcat)
  let qHopf : A ⟶ Qcat := ObjectProperty.homMk (CommHopfAlgCat.mkQuotient A.obj Nhopf)
  let ιRed : Hred ⟶ H := (hopfEquiv k).functor.map qHopf.op ≫ (hopfEquiv k).counitIso.hom.app H
  have hq_surj : Function.Surjective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom qHopf) :=
    CommHopfAlgCat.mkQuotient_surjective A.obj Nhopf
  have hmono_ιRed : Mono ιRed := by
    have : Epi qHopf := ⟨fun {Z} f g hfg ↦ by
      apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro y
      obtain ⟨x, rfl⟩ := hq_surj y
      simpa [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp] using
        congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom m x) hfg⟩
    have : Mono qHopf.op := inferInstance
    change Mono ((hopfEquiv k).functor.map qHopf.op ≫ (hopfEquiv k).counitIso.hom.app H)
    infer_instance
  let eHred : coordinateHopfAlgebra k Hred ≅ Qcat := ((hopfEquiv k).unitIso.app (op Qcat)).unop
  have het_Qcat : Algebra.Etale k Qcat := hetQ
  have het_Hred : Etale Hred.obj.obj.X.hom := (etale_hom_iff_algebraEtale Hred).mpr <|
    Algebra.Etale.of_equiv (AlgEquiv.ofBijective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eHred.inv).toAlgHom
      (ConcreteCategory.bijective_of_isIso eHred.inv))
  let u : Hred ⟶ etaleQuotient H := ιRed ≫ etaleProj H
  let φu := (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap u)).toAlgHom
  have hB_et : Algebra.Etale k (coordinateHopfAlgebra k (etaleQuotient H)) :=
    (etale_hom_iff_algebraEtale _).mp (etale_etaleQuotient H)
  have hB_red : IsReduced (coordinateHopfAlgebra k (etaleQuotient H)) :=
    isReduced_of_etale_field (k := k)
  have hπ_inj : Function.Injective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap (etaleProj H))) :=
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
      ⟨(flat_iff_flat_coordHopfMap _).mp (connectedEtale_isShortExact H).flat_right,
       (surjective_iff_surjective_comap_coordHopfMap _).mp
         (connectedEtale_isShortExact H).surjective_right⟩).injective
  have hι_eq : coordHopfMap ιRed = qHopf ≫ eHred.inv := by
    rw [coordHopfMap_def]; apply (cancel_mono eHred.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h2 : (hopfEquiv k).rightOp.inverse.map ιRed.op =
        (((hopfEquiv k).inverse.map ((hopfEquiv k).counitIso.hom.app H)).unop ≫
          ((hopfEquiv k).inverse.map ((hopfEquiv k).functor.map qHopf.op)).unop) := by
      dsimp only [ιRed]; rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
    have h3 : ((hopfEquiv k).inverse.map ((hopfEquiv k).functor.map qHopf.op)).unop ≫ eHred.hom =
        ((hopfEquiv k).unitIso.app (op A)).unop.hom ≫ qHopf :=
      (congrArg Quiver.Hom.unop ((hopfEquiv k).unitIso.hom.naturality qHopf.op)).symm
    have h4 : ((hopfEquiv k).inverse.map ((hopfEquiv k).counitIso.hom.app H)).unop ≫
        ((hopfEquiv k).unitIso.app (op A)).unop.hom = 𝟙 A :=
      congrArg Quiver.Hom.unop ((hopfEquiv k).unit_inverse_comp H)
    rw [h2, Category.assoc, h3, ← Category.assoc, h4, Category.id_comp]
  have hφu_inj : Function.Injective φu := fun x y hxy ↦ by
    have hq0 : FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom qHopf
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap (etaleProj H)) (x - y)) = 0 := by
      have hcomp : coordHopfMap u = coordHopfMap (etaleProj H) ≫ qHopf ≫ eHred.inv := by
        rw [coordHopfMap_comp, hι_eq]
      have hsub : φu (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hval : FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eHred.inv
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom qHopf
            (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
              (coordHopfMap (etaleProj H)) (x - y))) = 0 := by
        simpa [φu, hcomp, FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp] using hsub
      exact (ConcreteCategory.bijective_of_isIso eHred.inv).1 (hval.trans (map_zero _).symm)
    obtain ⟨m, hm⟩ : IsNilpotent (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap (etaleProj H)) (x - y)) := (Ideal.Quotient.eq_zero_iff_mem).mp hq0
    exact sub_eq_zero.mp (IsNilpotent.eq_zero ⟨m, hπ_inj (by rw [map_pow, hm, map_zero])⟩)
  have hflat_u : Flat ((forgetToGrp k).map u).hom.hom.left :=
    flat_of_etale_hom het_Hred (etale_etaleQuotient H) u
  have hsurj_u : Surjective ((forgetToGrp k).map u).hom.hom.left := by
    rw [surjective_iff_surjective_comap_coordHopfMap]
    let : Algebra (coordinateHopfAlgebra k (etaleQuotient H)) (coordinateHopfAlgebra k Hred) :=
      φu.toRingHom.toAlgebra
    have : IsScalarTower k (coordinateHopfAlgebra k (etaleQuotient H))
        (coordinateHopfAlgebra k Hred) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (φu.commutes c).symm
    have : Module.Finite (coordinateHopfAlgebra k (etaleQuotient H))
        (coordinateHopfAlgebra k Hred) := Module.Finite.of_restrictScalars_finite k _ _
    have : Algebra.IsIntegral (coordinateHopfAlgebra k (etaleQuotient H))
        (coordinateHopfAlgebra k Hred) := Algebra.IsIntegral.of_finite _ _
    intro P
    obtain ⟨Q, _, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal
      (⊥ : Ideal (coordinateHopfAlgebra k Hred)) (fun b hb ↦ by
        rw [hφu_inj ((Ideal.mem_bot.mp hb).trans (map_zero φu).symm)]; exact P.asIdeal.zero_mem)
    exact ⟨⟨Q, hQp⟩, PrimeSpectrum.ext hQu⟩
  have hex_u := isShortExact_kerι u hsurj_u
  have het_ker : Etale (kerObj u).obj.obj.X.hom := by
    rw [etale_hom_iff_algebraEtale]
    have : Algebra.Etale k (coordinateHopfAlgebra k Hred) :=
      (etale_hom_iff_algebraEtale Hred).mp het_Hred
    have hsurj_k :=
      (isClosedImmersion_iff_surjective_coordHopfMap _).mp hex_u.isClosedImmersion_left
    exact (TauCeti.algebraEtale_iff_finite_and_isReduced (k := k)).mpr ⟨inferInstance,
      isReduced_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective (f :=
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap (kerι u))).toAlgHom) hsurj_k).toRingEquiv
        (isReduced_quotient_of_etale_field (k := k) _)⟩
  obtain ⟨v, hv, _⟩ := (connectedEtale_isShortExact H).isKernel (kerι u ≫ ιRed)
    (by rw [Category.assoc]; exact kerι_comp u)
  have : HenselianLocalRing (coordinateHopfAlgebra k (connectedComponent H)) :=
    henselianLocalRing_coordinateHopfAlgebra_connectedComponent H
  have hker0 : kerι u ≫ ιRed = zeroHom (kerObj u) H := by
    rw [← hv, hom_eq_zero_of_etale_to_connected het_ker v, zeroHom_comp]
  have : Mono (kerι u) := hex_u.mono_left
  have : IsIso u := isIso_of_isShortExact_isZero_left hex_u <| isZero_of_id_eq_zeroHom <|
    (cancel_mono (kerι u ≫ ιRed)).mp <| by rw [Category.id_comp, zeroHom_comp, hker0]
  exact ⟨inv u ≫ ιRed, by
    rw [Category.assoc, show ιRed ≫ etaleProj H = u from rfl, IsIso.inv_hom_id]⟩

/-- The unique canonical splitting section `H^{et} ⟶ H` of `etaleProj H : H ↠ H^{et}` over any
perfect field `k`. -/
noncomputable def etaleSection {k : Type u} [Field k] [PerfectField k] (H : FiniteGroupScheme k) :
    etaleQuotient H ⟶ H := (exists_etaleSection_perfectField H).choose

/-- `etaleSection H` is a right inverse to `etaleProj H`. -/
@[simp] theorem etaleSection_comp_etaleProj {k : Type u} [Field k] [PerfectField k]
    (H : FiniteGroupScheme k) : etaleSection H ≫ etaleProj H = 𝟙 (etaleQuotient H) :=
  (exists_etaleSection_perfectField H).choose_spec

/-- Uniqueness of the splitting section `H^{et} ⟶ H` over any perfect field `k`. -/
theorem etaleSection_unique {k : Type u} [Field k] [PerfectField k] (H : FiniteGroupScheme k)
    (s : etaleQuotient H ⟶ H) (hs : s ≫ etaleProj H = 𝟙 (etaleQuotient H)) :
    s = etaleSection H :=
  eq_of_comp_etaleProj_eq (etale_etaleQuotient H) (hs.trans (etaleSection_comp_etaleProj H).symm)

/-- Naturality of the canonical splitting section `etaleSection` over a perfect field `k`. -/
theorem etaleSection_naturality {k : Type u} [Field k] [PerfectField k]
    {H₁ H₂ : FiniteGroupScheme k} (f : H₁ ⟶ H₂) :
    etaleSection H₁ ≫ f = etaleMap f ≫ etaleSection H₂ :=
  eq_of_comp_etaleProj_eq (etale_etaleQuotient H₁) <| by
    rw [Category.assoc, ← etaleProj_comp_etaleMap, ← Category.assoc, etaleSection_comp_etaleProj,
      Category.id_comp, Category.assoc, etaleSection_comp_etaleProj, Category.comp_id]

/-- Canonical product isomorphism `H^0 × H^{et} ≅ H` for any finite locally free commutative group
scheme `H` over a perfect field `k`. -/
noncomputable def connectedEtaleSplitIso {k : Type u} [Field k] [PerfectField k]
    (H : FiniteGroupScheme k) :
    prodFiniteGroupScheme (connectedComponent H) (etaleQuotient H) ≅ H := by
  let hom := addHom (prodFst (connectedComponent H) (etaleQuotient H) ≫ connectedIncl H)
    (prodSnd _ _ ≫ etaleSection H)
  have hf_ker : addHom (𝟙 H) (negHom (etaleProj H ≫ etaleSection H)) ≫ etaleProj H =
      zeroHom H (etaleQuotient H) := by
    apply toCommGrp_map_injective
    simp only [CategoryTheory.Functor.map_comp, toCommGrp_map_addHom, toCommGrp_map_negHom,
      Preadditive.add_comp, Preadditive.neg_comp, toCommGrp_map_zeroHom, Category.assoc,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← (toCommGrp k).map_comp (etaleSection H), etaleSection_comp_etaleProj,
      CategoryTheory.Functor.map_id, Category.comp_id, add_neg_cancel]
  let retr := ((connectedEtale_isShortExact H).isKernel _ hf_ker).choose
  have hretr := ((connectedEtale_isShortExact H).isKernel _ hf_ker).choose_spec.1
  let inv := prodLift retr (etaleProj H)
  refine ⟨hom, inv, ?_, ?_⟩
  · have hhom_proj : hom ≫ etaleProj H = prodSnd (connectedComponent H) (etaleQuotient H) := by
      rw [addHom_comp, Category.assoc, (connectedEtale_isShortExact H).comp_eq_zero, comp_zeroHom,
        zeroHom_addHom, Category.assoc, etaleSection_comp_etaleProj, Category.comp_id]
    apply prod_hom_ext
    · have : Mono (connectedIncl H) := mono_connectedIncl H
      apply (cancel_mono (connectedIncl H)).mp
      dsimp only [inv]
      rw [Category.assoc, Category.assoc, ← Category.assoc (prodLift retr _), prodLift_fst, hretr,
        comp_addHom, Category.comp_id, Category.id_comp]
      apply toCommGrp_map_injective
      simp only [CategoryTheory.Functor.map_comp, toCommGrp_map_addHom, toCommGrp_map_negHom,
        Preadditive.comp_neg, ← Category.assoc]
      rw [← (toCommGrp k).map_comp hom (etaleProj H), hhom_proj]; simp [hom]
    · dsimp only [inv]; rw [Category.assoc, prodLift_snd, Category.id_comp, hhom_proj]
  · dsimp only [inv]
    rw [comp_addHom, ← Category.assoc, prodLift_fst, ← Category.assoc, prodLift_snd, hretr]
    apply toCommGrp_map_injective; simp [add_assoc]

/-- Naturality of `connectedEtaleSplitIso` with respect to morphisms `f : H₁ ⟶ H₂`. -/
theorem connectedEtaleSplitIso_naturality {k : Type u} [Field k] [PerfectField k]
    {H₁ H₂ : FiniteGroupScheme k} (f : H₁ ⟶ H₂) :
    prodMap (connectedMap f) (etaleMap f) ≫ (connectedEtaleSplitIso H₂).hom =
      (connectedEtaleSplitIso H₁).hom ≫ f := by
  change prodMap (connectedMap f) (etaleMap f) ≫
      addHom (prodFst _ _ ≫ connectedIncl H₂) (prodSnd _ _ ≫ etaleSection H₂) =
    addHom (prodFst _ _ ≫ connectedIncl H₁) (prodSnd _ _ ≫ etaleSection H₁) ≫ f
  rw [comp_addHom, addHom_comp, ← Category.assoc, prodMap_fst, Category.assoc,
    connectedMap_comp_incl, ← Category.assoc, ← Category.assoc, prodMap_snd, Category.assoc,
    Category.assoc, ← etaleSection_naturality, Category.assoc]

end PerfectFieldSplitting

end PaperLib.BarsottiTate
