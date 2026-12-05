/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LerayComparison.SliceLocalization
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleAffineBase
public import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.LocallyConstant
public import PaperLib.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance
public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import PaperLib.FieldTheory.IsAlgClosed.BrauerC1
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Strict
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Unramified.LocalStructure
import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.ExactSequence
import PaperLib.AlgebraicGeometry.Frobenius.EtaleSite
import PaperLib.FieldTheory.GaloisCohomology.ArtinSchreier
import TauCeti.AlgebraicGeometry.Frobenius.Iterate
import TauCeti.AlgebraicGeometry.Frobenius.Perfection
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
import TauCeti.RingTheory.DiscreteValuationRing.Etale
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Flat
/-! # Regular Domains, Étale DVR Orders, and Purely Inseparable Invariance
Foundations on `Scheme.smallEtaleTopology` (standard Lean axioms): slice restriction,
regular domains (`R^{q+1} j_* 𝔾_m = 0`), étale DVR valuations, and purely inseparable invariance. -/
public noncomputable section
universe u
open scoped Polynomial TensorProduct PaperLib.AlgebraicGeometry.Cohomology
open CategoryTheory Limits Opposite AlgebraicGeometry PaperLib.AlgebraicGeometry.Frobenius
open TauCeti.AlgebraicGeometry TauCeti.CategoryTheory PaperLib.AlgebraicGeometry.Cohomology
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
/-- Characteristic-free cohomological dimension bound `cd_ℓ(G_K) ≤ 1` for every $C_1$ field `K`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_isC1 {K : Type u} [Field K]
    [Field.IsC1 K] (ℓ : ℕ) [Fact ℓ.Prime] :
    TauCeti.cohomologicalDimensionAt.{u} ℓ (TauCeti.AbsoluteGaloisGroup K) ≤ 1 := by
  by_cases hℓ : (ℓ : K) = 0
  · have : CharP K ℓ := ((Fact.out : ℓ.Prime).eq_one_or_self_of_dvd _ (ringChar.dvd hℓ)).elim
      (fun h1 ↦ False.elim (CharP.char_ne_one K (ringChar K) h1)) (· ▸ ringChar.charP K)
    exact FieldTheory.GaloisCohomology.cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_charP
      K ℓ
  · exact PaperLib.Field.IsC1.cohomologicalDimensionAt_absoluteGaloisGroup_le_one (Ne.isUnit hℓ)

/-- Characteristic-free vanishing of `H^{q+1}_cont(G_K, (Kˢ)ˣ)` for every $C_1$ field `K`. -/
theorem subsingleton_continuousCohomology_succ_unitsCoeff_of_isC1 {K : Type u} [Field K]
    [Field.IsC1 K] (q : ℕ) : Subsingleton (continuousCohomology (q + 1)
      (TauCeti.ofDiscreteModule ℤ (TauCeti.AbsoluteGaloisGroup K) (TauCeti.UnitsCoeff K))) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_; rcases q with _ | _ | n
  · simpa using ConcreteCategory.congr_hom ((TauCeti.hilbert90 K).eq_of_src (𝟙 _) 0) x
  · simpa using ConcreteCategory.congr_hom
      ((PaperLib.Field.IsC1.isZero_continuousCohomology_two_unitsCoeff K).eq_of_src (𝟙 _) 0) x
  · by_contra hx
    let C := TauCeti.ofDiscreteModule ℤ (TauCeti.AbsoluteGaloisGroup K) (TauCeti.UnitsCoeff K)
    have ht := TauCeti.ContinuousCohomology.isAddTorsion_continuousCohomology (X := C) (n + 2) x
    obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd (n := addOrderOf x) fun h ↦
      hx (by simpa [h] using addOrderOf_nsmul_eq_zero x)
    have : Fact ℓ.Prime := ⟨hℓ⟩; have hcd := (TauCeti.cohomologicalDimensionAt_le_iff ℓ _ 1).mp
      (by exact_mod_cast cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_isC1 (K := K) ℓ)
    have hy : (addOrderOf x / ℓ) • x ∈ AddCommGroup.primaryComponent _ ℓ :=
      AddCommGroup.mem_primaryComponent.mpr ⟨1, by
        rw [pow_one, smul_smul, Nat.mul_div_cancel' hℓd, addOrderOf_nsmul_eq_zero]⟩
    rw [TauCeti.strictCohomologicalDimensionLE_iff.mp hcd.strictCohomologicalDimensionLE_add_one
      (TauCeti.UnitsCoeff K) (n + 3) (by omega), AddSubgroup.mem_bot] at hy
    exact (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd ht.addOrderOf_pos hℓd) hℓ.pos)
      (addOrderOf_dvd_of_nsmul_eq_zero hy)).not_gt (Nat.div_lt_self ht.addOrderOf_pos hℓ.one_lt)

/-- **Brauer–Tsen vanishing on `Spec K`**: `H^{q+1}_ét(Spec K, 𝔾_m) = 0` for every $C_1$ field. -/
theorem subsingleton_specSmallEtaleGm_H_succ_of_isC1 {K : Type u} [Field K] [Field.IsC1 K]
    (q : ℕ) : Subsingleton (Sheaf.H.{u} (Spec (.of K)).smallEtaleGm (q + 1)) :=
  @Equiv.subsingleton _ _ (sheafHMapAddEquiv (specSmallEtaleGmIsoGalois K) (q + 1)).toEquiv
    (subsingleton_galoisSheafH_succ_of_cont K q (TauCeti.UnitsCoeff K)
      (subsingleton_continuousCohomology_succ_unitsCoeff_of_isC1 (K := K) q))

/-- Morphisms in `X.Etale` into an object with monomorphic structural morphism are unique. -/
lemma etale_hom_ext_of_mono {X : Scheme.{u}} {A B : X.Etale} [Mono B.hom] {f g : A ⟶ B} : f = g :=
  (Scheme.Etale.forgetFullyFaithful X).map_injective <| CommaMorphism.ext
    ((cancel_mono B.hom).mp (f.w.trans g.w.symm)) (Subsingleton.elim _ _)

/-- Terminal object `Scheme.AffineEtale.mk (𝟙 (Spec R))` in `(Spec R).AffineEtale`. -/
def isTerminalAffineEtaleMkId (R : CommRingCat.{u}) :
    IsTerminal (Scheme.AffineEtale.mk (𝟙 (Spec R))) := IsTerminal.ofUniqueHom
  (fun U ↦ MorphismProperty.CostructuredArrow.homMk (Scheme.Spec.preimage U.hom) trivial <|
    (Category.comp_id _).trans (Scheme.Spec.map_preimage U.hom))
  (fun U m ↦ MorphismProperty.CostructuredArrow.Hom.ext <| Quiver.Hom.unop_inj <| Spec.map_injective
    (((Category.comp_id _).symm.trans m.w).trans (Scheme.Spec.map_preimage U.hom).symm))

/-- Cohomology equivalence between `(Spec R).AffineEtale` and `(Spec R).smallEtaleTopology`. -/
def affineEtaleHAddEquiv {R : CommRingCat.{u}}
    (F : Sheaf (Spec R).smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    ((Scheme.AffineEtale.sheafEquiv (Spec R) AddCommGrpCat.{u}).inverse.obj F).H.{u} n ≃+
      F.H.{u} n :=
  let S := Spec R; let e := Scheme.AffineEtale.sheafEquiv S AddCommGrpCat.{u}
  let secF := (sheafSections S.smallEtaleTopology AddCommGrpCat.{u}).obj
    (op (Scheme.Etale.mk (𝟙 S))) ⋙ forget AddCommGrpCat.{u}
  let c₁ : secF.CorepresentableBy _ := ((constantSheafAdj S.smallEtaleTopology AddCommGrpCat.{u}
    (Scheme.Etale.mkIdTerminal S)).corepresentableBy (.of (ULift ℤ))).ofIso
    (Functor.isoWhiskerLeft _ AddCommGrpCat.coyonedaObjIsoForget)
  let c₂ : secF.CorepresentableBy (e.functor.obj ((constantSheaf (Scheme.AffineEtale.topology S)
      AddCommGrpCat.{u}).obj (.of (ULift ℤ)))) :=
    ⟨fun {G} ↦ (e.toAdjunction.homEquiv _ G).trans <| ((constantSheafAdj _ AddCommGrpCat.{u}
        (isTerminalAffineEtaleMkId R)).homEquiv _ (e.inverse.obj G)).trans
        (AddCommGrpCat.coyonedaObjIsoForget.app _).toEquiv, fun _ _ ↦ rfl⟩
  have := Functor.preservesZeroMorphisms_of_isLeftAdjoint e.functor
  have := Functor.additive_of_preserves_binary_products e.functor
  AddEquiv.ofBijective _ (Sheaf.H.lerayEdge_bijective e.toAdjunction (c₁.uniqueUpToIso c₂).hom F n)

private abbrev specHom {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom f)

private lemma specHom_comp_eq {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C} {h : A →+* C} (heq : ∀ x, g (f x) = h x) :
    specHom g ≫ specHom f = specHom h :=
  (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext heq)))

private lemma abExt {A B : AddCommGrpCat.{u}} {f g : A ⟶ B} (h : ∀ x, f x = g x) : f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext h)

/-- Base-change projection `(f.smallEtaleBaseChange.obj U).left ⟶ U.left`. -/
@[expose] def smallEtaleBaseChangeProj {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Etale) :
    (f.smallEtaleBaseChange.obj U).left ⟶ U.left :=
  (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫ pullback.fst U.hom f

/-- Formula for `smallEtaleBaseChangeProj` via `smallEtaleBaseChangeCompForgetIso`. -/
lemma smallEtaleBaseChangeProj_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Etale) :
    smallEtaleBaseChangeProj f U = (Comma.leftIso
      (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫ pullback.fst U.hom f := rfl

/-- Naturality of `smallEtaleBaseChangeProj` in `U : Y.Etale`. -/
lemma smallEtaleBaseChangeProj_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Etale}
    (g : V ⟶ U) : (f.smallEtaleBaseChange.map g).left ≫ smallEtaleBaseChangeProj f U =
      smallEtaleBaseChangeProj f V ≫ g.left := by
  have hnat : (f.smallEtaleBaseChange.map g).left ≫
      (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom =
      (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V)).hom ≫
        ((CategoryTheory.Over.pullback f).map ((Scheme.Etale.forget Y).map g)).left :=
    congrArg CommaMorphism.left (f.smallEtaleBaseChangeCompForgetIso.hom.naturality g)
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ pullback.fst U.hom f) hnat).trans <|
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))

/-- Canonical pushforward comparison `Y.smallEtaleGm ⟶ f_* (X.smallEtaleGm)`. -/
@[expose] def smallEtaleGmPushforwardHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Y.smallEtaleGm ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj X.smallEtaleGm :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (MonoidHom.toAdditive (Units.map
       (smallEtaleBaseChangeProj f U.unop).appTop.hom.toMonoidHom))
     naturality := fun {U V} g ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun
         (x : Additive Γ(U.unop.left, ⊤)ˣ) ↦ Additive.toMul.injective <| Units.ext <| by
           change (smallEtaleBaseChangeProj f V.unop).appTop (g.unop.left.appTop x.toMul.1) =
             (f.smallEtaleBaseChange.map g.unop).left.appTop
               ((smallEtaleBaseChangeProj f U.unop).appTop x.toMul.1)
           rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
             ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
             smallEtaleBaseChangeProj_naturality] }⟩

/-- Sectionwise evaluation of `smallEtaleGmPushforwardHom f` on `U : Y.Etale`. -/
@[simp] lemma smallEtaleGmPushforwardHom_app_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Etale) (x : Additive Γ(U.left, ⊤)ˣ) :
    ConcreteCategory.hom (Y := X.smallEtaleGm.obj.obj (op (f.smallEtaleBaseChange.obj U)))
      ((smallEtaleGmPushforwardHom f).hom.app (op U)) x =
      Additive.ofMul (Units.map (smallEtaleBaseChangeProj f U).appTop.hom.toMonoidHom x.toMul) :=
  rfl

private def smallEtaleHAddEquivOfSchemeIso {X Y : Scheme.{u}} (e : X ≅ Y)
    (FX : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (FY : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    (hIso : (smallEtaleSliceRestrict Y (Scheme.Etale.mk e.hom) AddCommGrpCat.{u}).obj FY ≅ FX)
    (n : ℕ) : Sheaf.H.{u} FX n ≃+ Sheaf.H.{u} FY n :=
  let U : Y.Etale := Scheme.Etale.mk e.hom
  let hU : IsTerminal U := IsTerminal.ofUniqueHom
    (fun W ↦ (Scheme.Etale.forgetFullyFaithful _).preimage
      (Over.homMk (W.hom ≫ e.inv) (by simp [U])))
    fun _ _ ↦ have : IsIso U.hom := inferInstanceAs (IsIso e.hom); etale_hom_ext_of_mono
  let e1 := (FY.cohomologyPresheafObjIsoH n hU).addCommGroupIsoToAddEquiv.symm
  let e3 : Sheaf.H.{u} ((smallEtaleSliceRestrict Y U AddCommGrpCat.{u}).obj FY) n ≃+
      Sheaf.H.{u} FX n := sheafHMapAddEquiv hIso n
  (e1.trans ((smallEtaleH'AddEquivSliceH _ U _ n).trans e3)).symm

private def sliceRestrictIso {S : Scheme.{u}} (U : S.Etale)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf U.left.smallEtaleTopology AddCommGrpCat.{u})
    (h : ∀ V : U.left.Etaleᵒᵖ,
      ((smallEtaleSliceRestrict S U AddCommGrpCat.{u}).obj F).obj.obj V = G.obj.obj V)
    (hmap : ∀ {V₁ V₂ : U.left.Etaleᵒᵖ} (φ : V₁ ⟶ V₂),
      ((smallEtaleSliceRestrict S U AddCommGrpCat.{u}).obj F).obj.map φ =
        eqToHom (h V₁) ≫ G.obj.map φ ≫ eqToHom (h V₂).symm) :
    (smallEtaleSliceRestrict S U AddCommGrpCat.{u}).obj F ≅ G :=
  let e := NatIso.ofComponents (fun V ↦ eqToIso (h V)) fun φ ↦ by
    rw [hmap φ, eqToIso.hom, eqToIso.hom, Category.assoc, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  ⟨⟨e.hom⟩, ⟨e.inv⟩, Sheaf.hom_ext e.hom_inv_id, Sheaf.hom_ext e.inv_hom_id⟩

/-- Restricting `S.smallEtaleGm` along `smallEtaleSliceRestrict S U` gives `U.left.smallEtaleGm`. -/
def smallEtaleSliceRestrictGmIso {S : Scheme.{u}} (U : S.Etale) :
    (smallEtaleSliceRestrict S U AddCommGrpCat.{u}).obj S.smallEtaleGm ≅ U.left.smallEtaleGm :=
  sliceRestrictIso U _ _ (smallEtaleSliceRestrict_obj_obj _ U _)
    (smallEtaleSliceRestrict_obj_map _ U _)

/-- Transport of `H^n_ét(X, 𝔾_m)` along a scheme isomorphism `e : X ≅ Y`. -/
def smallEtaleGmHAddEquivOfSchemeIso {X Y : Scheme.{u}} (e : X ≅ Y) (n : ℕ) :
    Sheaf.H.{u} X.smallEtaleGm n ≃+ Sheaf.H.{u} Y.smallEtaleGm n :=
  smallEtaleHAddEquivOfSchemeIso e _ _ (smallEtaleSliceRestrictGmIso (Scheme.Etale.mk e.hom)) n

/-- Restricting `S.smallEtaleLocallyConstantAb A` along `smallEtaleSliceRestrict S U`. -/
def smallEtaleSliceRestrictLocallyConstantIso {S : Scheme.{u}} (U : S.Etale) (A : Type u)
    [AddCommGroup A] : (smallEtaleSliceRestrict S U AddCommGrpCat.{u}).obj
      (S.smallEtaleLocallyConstantAb A) ≅ U.left.smallEtaleLocallyConstantAb A :=
  sliceRestrictIso U _ _ (smallEtaleSliceRestrict_obj_obj _ U _)
    (smallEtaleSliceRestrict_obj_map _ U _)

/-- Transport of `H^q_ét(X, smallEtaleLocallyConstantAb A)` along a scheme isomorphism. -/
def smallEtaleLocallyConstantHAddEquivOfSchemeIso {X Y : Scheme.{u}} (e : X ≅ Y) (A : Type u)
    [AddCommGroup A] (q : ℕ) : Sheaf.H.{u} (X.smallEtaleLocallyConstantAb A) q ≃+
      Sheaf.H.{u} (Y.smallEtaleLocallyConstantAb A) q :=
  smallEtaleHAddEquivOfSchemeIso e _ _
    (smallEtaleSliceRestrictLocallyConstantIso (Scheme.Etale.mk e.hom) A) q
/-! ### 4. Regular Domains, `$R^{q+1} j_* \mathbb{G}_m = 0$`, and Étale DVR Orders -/
section RegularDomainsAndHigherDirectImage
open TauCeti.CategoryTheory
/-- An abelian presheaf that is locally subsingleton on covers sheafifies to zero. -/
theorem isZero_presheafToSheaf_of_locally_subsingleton {C : Type*} [Category.{u} C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u}] (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (hP : ∀ U : C, ∃ R : Presieve U, Sieve.generate R ∈ J U ∧
      ∀ ⦃V : C⦄ (f : V ⟶ U), R f → Subsingleton (P.obj (op V))) :
    IsZero ((presheafToSheaf J AddCommGrpCat.{u}).obj P) := by
  let L := (presheafToSheaf J AddCommGrpCat.{u}).obj P; rw [IsZero.iff_id_eq_zero]
  apply ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv P L).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_zero, comp_zero]
  change (sheafificationAdjunction J AddCommGrpCat.{u}).unit.app P ≫ 𝟙 _ = 0; rw [Category.comp_id]
  refine NatTrans.ext <| funext fun U ↦ abExt fun x ↦ ?_
  obtain ⟨R, hR, hsub⟩ := hP U.unop; refine ((Presieve.isSheafFor_iff_generate R).mpr <|
    (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff (Sieve.generate R).arrows _).mpr
      (fun E ↦ L.property E.unop _ hR)).isSeparatedFor.ext fun V f hf ↦ ?_
  have := hsub f hf; let η := (sheafificationAdjunction J AddCommGrpCat.{u}).unit.app P
  exact (ConcreteCategory.congr_hom (η.naturality f.op) x).symm.trans (by
    change η.app (op V) (P.map f.op x) = L.obj.map f.op 0
    rw [Subsingleton.elim (P.map f.op x) 0, map_zero, map_zero])

/-- Every prime ideal `p` of a regular ring `B` avoids an element `h` whose away-localization
`Localization.Away h` is an integral domain and `h` annihilates the localization kernel. -/
theorem isDomain_localization_away_of_regular {B : Type u} [CommRing B] [IsRegularRing B]
    (p : Ideal B) [p.IsPrime] : ∃ h : B, h ∉ p ∧ IsDomain (Localization.Away h) ∧
      ∀ a : B, algebraMap B (Localization.AtPrime p) a = 0 → h * a = 0 := by
  classical
  have : IsRegularLocalRing (Localization.AtPrime p) := isRegularRing_iff.mp ‹_› p
  have : IsDomain (Localization.AtPrime p) := TauCeti.IsRegularLocalRing.isDomain
  let q₀ := RingHom.ker (algebraMap B (Localization.AtPrime p))
  have hq₀p : q₀.IsPrime := RingHom.ker_isPrime _
  have hq₀le {q : Ideal B} [q.IsPrime] (hqp : q ≤ p) : q₀ ≤ q := fun x hx ↦
    let ⟨⟨_, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ x).mp hx
    (‹q.IsPrime›.mem_or_mem (hsx.symm ▸ q.zero_mem)).resolve_left fun hsq ↦ hs (hqp hsq)
  have hfin := minimalPrimes.finite_of_isNoetherianRing B
  have : IsReduced B := isReduced_ofLocalizationMaximal B fun M _ ↦
    have : IsRegularLocalRing (Localization.AtPrime M) := isRegularRing_iff.mp ‹_› M
    have := TauCeti.IsRegularLocalRing.isDomain (R := Localization.AtPrime M); inferInstance
  let S := hfin.toFinset.erase q₀
  have hnotle : ∀ q ∈ S, ∃ b : B, b ∈ q ∧ b ∉ p := fun q hqS ↦ by
    have hqm := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hqS); have := hqm.1.1
    by_contra hall; push Not at hall
    exact Finset.ne_of_mem_erase hqS (le_antisymm (hqm.2 ⟨hq₀p, bot_le⟩ (hq₀le hall)) (hq₀le hall))
  choose g hgm hgn using hnotle; let h : B := ∏ q ∈ S.attach, g q.1 q.2
  have hh : h ∉ p := fun hhp ↦ let ⟨q, _, hgq⟩ := ‹p.IsPrime›.prod_mem_iff.mp hhp; hgn q.1 q.2 hgq
  have hkill : ∀ a ∈ q₀, h * a = 0 := fun a ha ↦ IsReduced.eq_zero _ <| by
    rw [← mem_nilradical, nilradical, ← Ideal.sInf_minimalPrimes]
    refine Ideal.mem_sInf.mpr fun q hq ↦ ?_
    by_cases hqq : q = q₀
    · exact hqq ▸ q₀.mul_mem_left h ha
    · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun q' : {x // x ∈ S} ↦ g q'.1 q'.2)
        (Finset.mem_attach S ⟨q, Finset.mem_erase.mpr ⟨hqq, hfin.mem_toFinset.mpr hq⟩⟩)
      exact show h * a ∈ q by dsimp only [h]; rw [hc, mul_assoc]; exact q.mul_mem_right _ (hgm q _)
  let φ := IsLocalization.Away.lift h (S := Localization.Away h) (g := algebraMap B
    (Localization.AtPrime p)) (IsLocalization.map_units _ (⟨h, hh⟩ : p.primeCompl))
  refine ⟨h, hh, Function.Injective.isDomain φ <| (injective_iff_map_eq_zero φ).mpr fun z hz ↦ ?_,
    fun a ha ↦ hkill a ha⟩
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers h) z
  have ha := congrArg (φ ·) (IsLocalization.mk'_spec (Localization.Away h) a s)
  rw [map_mul, hz, zero_mul, IsLocalization.Away.lift_eq (S := Localization.Away h)] at ha
  exact (IsLocalization.mk'_eq_zero_iff a s).mpr ⟨⟨h, 1, pow_one h⟩, hkill a ha.symm⟩

/-- For an étale domain `D` over a domain `R` with fraction field `K`, `D ⊗_R K` is a field. -/
theorem etale_domain_tensor_fractionRing_isField {R D K : Type u} [CommRing R] [IsDomain R]
    [CommRing D] [IsDomain D] [Algebra R D] [Algebra.Etale R D] [Field K] [Algebra R K]
    [IsFractionRing R K] : Function.Injective (algebraMap R D) ∧ IsField (TensorProduct R D K) ∧
      Function.Injective (Algebra.TensorProduct.includeLeftRingHom :
        D →+* TensorProduct R D K) := by
  have hinc : Function.Injective (Algebra.TensorProduct.includeLeftRingHom :
      D →+* TensorProduct R D K) := fun _ _ hab ↦ (TensorProduct.rid R D).symm.injective <|
    (Module.Flat.lTensor_preserves_injective_linearMap (M := D) (Algebra.linearMap R K)
      (IsFractionRing.injective R K)) (by simpa using hab)
  have hRD : Function.Injective (algebraMap R D) := (injective_iff_map_eq_zero _).mpr fun r hr ↦ by
    by_contra hr0
    have hrK : algebraMap R K r ≠ 0 :=
      fun h0 ↦ hr0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
    exact one_ne_zero (hinc ((by rw [← mul_inv_cancel₀ hrK, ← Algebra.smul_def,
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hr, TensorProduct.zero_tmul] :
        ((1 : D) ⊗ₜ[R] (1 : K) : TensorProduct R D K) = 0).trans (map_zero _).symm))
  have hle : Algebra.algebraMapSubmonoid D (nonZeroDivisors R) ≤ nonZeroDivisors D :=
    fun _ ⟨_, hr, h⟩ ↦ h ▸ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero hr (hRD (h0.trans (map_zero _).symm))
  have := IsLocalization.tensor (R := R) (S := D) K (nonZeroDivisors R)
  have : IsDomain (TensorProduct R D K) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  let eC := (Algebra.TensorProduct.comm R K D).toRingEquiv
  have : IsDomain (TensorProduct R K D) := eC.injective.isDomain eC.toRingHom
  have : Module.Finite K (TensorProduct R K D) := Algebra.FormallyUnramified.finite_of_free K _
  exact ⟨hRD, eC.symm.toMulEquiv.isField ((Algebra.IsIntegral.isField_iff_isField (R := K)
    (S := TensorProduct R K D) (RingHom.injective _)).mp (Field.toIsField K)), hinc⟩

/-- Every point of an étale scheme `U` over a regular affine `Spec R` has an affine open
neighborhood `Spec D ⟶ U.left` with `D` an étale integral domain over `R`. -/
theorem exists_affine_domain_open_etale_spec {R : Type u} [CommRing R] [IsRegularRing R]
    (U : (Spec (.of R)).Etale) (x : U.left) :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra R D) (_ : Algebra.Etale R D)
      (iD : Spec (.of D) ⟶ U.left) (_ : IsOpenImmersion iD),
      Spec.map (CommRingCat.ofHom (algebraMap R D)) = iD ≫ U.hom ∧ x ∈ Set.range iD := by
  obtain ⟨B, i, _, ⟨y, hy⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := x) (U := ⊤) (Set.mem_univ _)
  have : Etale U.hom := U.prop; have : Etale (i ≫ U.hom) := inferInstance
  let rB := (Scheme.Spec.preimage (i ≫ U.hom)).unop
  have hrB : Spec.map rB = i ≫ U.hom := Scheme.Spec.map_preimage _
  let _ : Algebra R B := rB.hom.toAlgebra; have : Algebra.Etale R B := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp (hrB.symm ▸ ‹Etale (i ≫ U.hom)›))
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have : IsRegularRing B := (isRegularRing_iff_isRegularLocalRing_stalk_Spec B).mpr fun z ↦
    ((i ≫ U.hom).isRegularLocalRing_stalk_iff_of_flat_of_formallyUnramified z).mp
      ((isRegularRing_iff_isRegularLocalRing_stalk_Spec (.of R)).mp ‹_› ((i ≫ U.hom) z))
  have : y.asIdeal.IsPrime := y.isPrime
  obtain ⟨h, hh, hDomD, _⟩ := isDomain_localization_away_of_regular y.asIdeal
  let D := Localization.Away h; let iD : Spec (.of D) ⟶ U.left := specHom (algebraMap B D) ≫ i
  have : IsOpenImmersion (specHom (algebraMap B D)) := IsOpenImmersion.of_isLocalization (S := D) h
  have hRD : specHom (algebraMap R D) = iD ≫ U.hom := by
    rw [Category.assoc, ← hrB, ← Spec.map_comp]; rfl
  have : Algebra.Etale R D := RingHom.etale_algebraMap.mp <| (HasRingHomProperty.Spec_iff
    (P := @Etale)).mp (hRD.symm ▸ (inferInstance : Etale (iD ≫ U.hom)))
  obtain ⟨zD, hzD⟩ : y ∈ Set.range (PrimeSpectrum.comap (algebraMap B D)) :=
    (PrimeSpectrum.localization_away_comap_range D h).symm ▸ hh
  exact ⟨D, inferInstance, hDomD, inferInstance, inferInstance, iD, inferInstance, hRD, zD,
    (Scheme.Hom.comp_apply (specHom (algebraMap B D)) i zD).trans ((congrArg i hzD).trans hy)⟩

/-- **Higher direct image vanishing for `𝔾_m` along a `$C_1$` fraction-field inclusion**. -/
theorem isZero_higherDirectImage_gm_fractionRing {R K : Type u} [CommRing R] [IsDomain R]
    [IsRegularRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field.IsC1 K] (q : ℕ) :
    IsZero (((Spec.map (CommRingCat.ofHom (algebraMap R K))).smallEtaleHigherDirectImage
      (q + 1)).obj (Spec (.of K)).smallEtaleGm) := by
  let j : Spec (.of K) ⟶ Spec (.of R) := specHom (algebraMap R K)
  refine IsZero.of_iso (isZero_presheafToSheaf_of_locally_subsingleton _ fun U ↦ ?_)
    (j.smallEtaleBaseChange.sheafHigherDirectImageObjIsoSheafify
      (Spec (.of R)).smallEtaleTopology (Spec (.of K)).smallEtaleTopology _ (q + 1))
  choose D _ _ _ _ iD _ hRD hx using exists_affine_domain_open_etale_spec U
  let Vx (x : U.left) : (Spec (.of R)).Etale := have := U.prop; Scheme.Etale.mk (iD x ≫ U.hom)
  let fx (x : U.left) : Vx x ⟶ U :=
    (Scheme.Etale.forgetFullyFaithful _).preimage (Over.homMk (iD x) rfl)
  refine ⟨Presieve.ofArrows Vx fx, (Scheme.mem_smallEtaleTopology_iff _).mpr fun x ↦
    let ⟨y, hy⟩ := hx x; ⟨Vx x, fx x, y, Sieve.ofArrows_mk _ _ x, hy⟩, ?_⟩
  rintro _ _ ⟨x⟩; let L := TensorProduct R K (D x)
  let eC := (Algebra.TensorProduct.comm R K (D x)).toRingEquiv
  let _ : Field L := (eC.toMulEquiv.isField
    (etale_domain_tensor_fractionRing_isField (R := R) (D := D x) (K := K)).2.1).toField
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  have : Algebra.IsAlgebraic K L := .of_finite K L
  have := Field.IsC1.of_isAlgebraic (K := K) (L := L); let W := j.smallEtaleBaseChange.obj (Vx x)
  let isoW : W.left ≅ Spec (.of L) := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app (Vx x))
    ≪≫ pullback.congrHom (hRD x).symm rfl ≪≫ pullbackSpecIso R (D x) K
    ≪≫ Scheme.Spec.mapIso eC.toCommRingCatIso.op
  have := subsingleton_specSmallEtaleGm_H_succ_of_isC1 (K := L) q
  have := (smallEtaleGmHAddEquivOfSchemeIso isoW (q + 1)).toEquiv.subsingleton
  exact ((smallEtaleH'AddEquivSliceH _ W _ (q + 1)).trans
    (sheafHMapAddEquiv (smallEtaleSliceRestrictGmIso W) (q + 1))).toEquiv.subsingleton
section DVR
open IsDiscreteValuationRing
variable (D : Type u) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
private lemma exists_dvr_unit_zpow {ϖ : D} (hϖ : Irreducible ϖ) (g : (FractionRing D)ˣ) :
    ∃ (n : ℤ) (u : Dˣ),
      g.1 = algebraMap D (FractionRing D) u * algebraMap D (FractionRing D) ϖ ^ n :=
  let ⟨n, u, h⟩ := exists_units_eq_smul_zpow_of_irreducible (K := FractionRing D) hϖ g.ne_zero
  ⟨n, u, by simpa [Units.smul_def, Algebra.smul_def] using h⟩

/-- Additive valuation `dvrOrder D : (FractionRing D)ˣ → ℤ` of a discrete valuation ring `D`. -/
def dvrOrder (g : (FractionRing D)ˣ) : ℤ :=
  (exists_dvr_unit_zpow D (exists_irreducible D).choose_spec g).choose

/-- Characterization of `dvrOrder D g` from `g = u * ϖ^n` for any uniformizer `ϖ`. -/
lemma dvrOrder_eq_of_eq_mul_zpow {ϖ : D} (hϖ : Irreducible ϖ) (g : (FractionRing D)ˣ) (u : Dˣ)
    (n : ℤ) (hg : g.1 = algebraMap D (FractionRing D) u * algebraMap D (FractionRing D) ϖ ^ n) :
    dvrOrder D g = n := by
  let ϖ₀ := (exists_irreducible D).choose; have hϖ₀ := (exists_irreducible D).choose_spec
  obtain ⟨v, hv⟩ := associated_of_irreducible D hϖ₀ hϖ
  obtain ⟨u₀, h1⟩ := (exists_dvr_unit_zpow D hϖ₀ g).choose_spec
  have hϖ₀0 : algebraMap D (FractionRing D) ϖ₀ ≠ 0 :=
    fun h0 ↦ hϖ₀.ne_zero (IsFractionRing.injective D _ (h0.trans (map_zero _).symm))
  let N : ℕ := max (-dvrOrder D g).toNat (-n).toNat
  have hN1 : 0 ≤ dvrOrder D g + N := (by omega); have hN2 : 0 ≤ n + N := by omega
  have hϖv : algebraMap D (FractionRing D) ϖ =
      algebraMap D (FractionRing D) v.1 * algebraMap D (FractionRing D) ϖ₀ := by
    rw [← map_mul, mul_comm, hv]
  have hm : algebraMap D (FractionRing D) u₀.1 * algebraMap D (FractionRing D) ϖ₀ ^ dvrOrder D g *
      algebraMap D (FractionRing D) ϖ₀ ^ (N : ℤ) = algebraMap D (FractionRing D) (u * v ^ n).1 *
      algebraMap D (FractionRing D) ϖ₀ ^ n * algebraMap D (FractionRing D) ϖ₀ ^ (N : ℤ) :=
    congrArg (· * _) <| by
      dsimp only [ϖ₀, dvrOrder]; rw [← h1, hg, hϖv, mul_zpow, ← mul_assoc, Units.val_mul, map_mul]
      exact congrArg (fun x ↦ algebraMap D (FractionRing D) u.1 * x * _) <|
        (Units.val_zpow_eq_zpow_val (Units.map (algebraMap D (FractionRing D)).toMonoidHom v)
          n).symm.trans (congrArg Units.val (map_zpow
            (Units.map (algebraMap D (FractionRing D)).toMonoidHom) v n).symm)
  rw [mul_assoc, mul_assoc, ← zpow_add₀ hϖ₀0, ← zpow_add₀ hϖ₀0, ← Int.toNat_of_nonneg hN1,
    ← Int.toNat_of_nonneg hN2, zpow_natCast, zpow_natCast, ← map_pow, ← map_pow, ← map_mul,
    ← map_mul] at hm
  have := unit_mul_pow_congr_pow hϖ₀ hϖ₀ u₀ (u * v ^ n) _ _ (IsFractionRing.injective D _ hm); omega

/-- Multiplicative homomorphism `(FractionRing D)ˣ →* Multiplicative ℤ` of `dvrOrder D`. -/
@[expose] def dvrOrderHom : (FractionRing D)ˣ →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (dvrOrder D g)
  map_one' := congrArg Multiplicative.ofAdd <|
    let ⟨_, hϖ⟩ := exists_irreducible D; dvrOrder_eq_of_eq_mul_zpow D hϖ 1 1 0 (by simp)
  map_mul' g₁ g₂ := congrArg Multiplicative.ofAdd <| by
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible D
    obtain ⟨n₁, u₁, h₁⟩ := exists_dvr_unit_zpow D hϖ g₁
    obtain ⟨n₂, u₂, h₂⟩ := exists_dvr_unit_zpow D hϖ g₂
    have hϖ0 : algebraMap D (FractionRing D) ϖ ≠ 0 :=
      fun h0 ↦ hϖ.ne_zero (IsFractionRing.injective D _ (h0.trans (map_zero _).symm))
    rw [dvrOrder_eq_of_eq_mul_zpow D hϖ g₁ u₁ n₁ h₁, dvrOrder_eq_of_eq_mul_zpow D hϖ g₂ u₂ n₂ h₂]
    exact dvrOrder_eq_of_eq_mul_zpow D hϖ (g₁ * g₂) (u₁ * u₂) (n₁ + n₂) (by
      rw [Units.val_mul, h₁, h₂, Units.val_mul, map_mul, zpow_add₀ hϖ0]; ring)

/-- Evaluation of `dvrOrderHom`. -/
@[simp] lemma dvrOrderHom_apply (g : (FractionRing D)ˣ) :
    dvrOrderHom D g = Multiplicative.ofAdd (dvrOrder D g) := rfl

/-- Units of `D` have `dvrOrder D = 0`. -/
@[simp] lemma dvrOrder_unit_eq_zero (u : Dˣ) :
    dvrOrder D (Units.map (algebraMap D (FractionRing D) : D →* FractionRing D) u) = 0 :=
  let ⟨_, hϖ⟩ := exists_irreducible D; dvrOrder_eq_of_eq_mul_zpow D hϖ _ u 0 (by simp)

/-- Elements of `(FractionRing D)ˣ` with nonnegative `dvrOrder` lie in `D`. -/
lemma dvrOrder_nonneg_imp_mem (g : (FractionRing D)ˣ) (hg : 0 ≤ dvrOrder D g) :
    ∃ c : D, algebraMap D (FractionRing D) c = g.1 := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible D; obtain ⟨n, u, hn⟩ := exists_dvr_unit_zpow D hϖ g
  rw [dvrOrder_eq_of_eq_mul_zpow D hϖ g u n hn] at hg
  exact ⟨u.1 * ϖ ^ n.toNat, by rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg hg, ← hn]⟩

/-- Injective DVR homomorphisms preserving a uniformizer preserve `dvrOrder`. -/
lemma dvrOrder_map {D₂ : Type u} [CommRing D₂] [IsDomain D₂] [IsDiscreteValuationRing D₂]
    (φ : D →+* D₂) (hφ : Function.Injective φ) {ϖ : D} (hϖ : Irreducible ϖ)
    (hϖ₂ : Irreducible (φ ϖ)) (g : (FractionRing D)ˣ) :
    dvrOrder D₂ (Units.map (IsLocalization.map (FractionRing D₂) φ
      (fun _ hx ↦ Set.mem_preimage.mpr (mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        nonZeroDivisors.ne_zero hx (hφ (h0.trans (map_zero _).symm))))).toMonoidHom g) =
      dvrOrder D g := by
  obtain ⟨n, u, hu⟩ := exists_dvr_unit_zpow D hϖ g; rw [dvrOrder_eq_of_eq_mul_zpow D hϖ g u n hu]
  let hle : nonZeroDivisors D ≤ (nonZeroDivisors D₂).comap φ := fun _ hx ↦ Set.mem_preimage.mpr
    (mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero hx (hφ (h0.trans (map_zero _).symm)))
  refine dvrOrder_eq_of_eq_mul_zpow D₂ hϖ₂ _ (Units.map φ.toMonoidHom u) n ?_
  have h1 := congrArg (IsLocalization.map (FractionRing D₂) φ hle) hu
  rwa [map_mul, map_zpow₀, IsLocalization.map_eq hle, IsLocalization.map_eq hle] at h1
end DVR
/-- Localization of a principal ideal ring is a principal ideal ring. -/
lemma isPrincipalIdealRing_of_isLocalization {R S : Type u} [CommRing R] [IsPrincipalIdealRing R]
    [CommRing S] [Algebra R S] (M : Submonoid R) [IsLocalization M S] : IsPrincipalIdealRing S :=
  ⟨fun I ↦ let ⟨g, hg⟩ := IsPrincipalIdealRing.principal (I.under R)
    ⟨algebraMap R S g, by
      change I = Ideal.span {algebraMap R S g}; rw [← Set.image_singleton, ← Ideal.map_span,
        show Ideal.span {g} = Submodule.span R {g} from rfl, ← hg]
      exact (IsLocalization.map_under M S I).symm⟩⟩

/-- Localization of a PID at a nonzero prime ideal is a discrete valuation ring. -/
lemma isDiscreteValuationRing_atPrime_of_pid {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (P : Ideal R) [P.IsPrime] (hP : P ≠ ⊥) :
    IsDiscreteValuationRing (Localization.AtPrime P) :=
  have := isPrincipalIdealRing_of_isLocalization (S := Localization.AtPrime P) P.primeCompl
  ⟨fun hbot ↦ hP <| (Submodule.eq_bot_iff P).mpr fun x hx ↦
    IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors <| by
      rw [map_zero]; exact Ideal.mem_bot.mp (hbot ▸
        (IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)) ▸
          Ideal.mem_map_of_mem _ hx)⟩
section EtaleDVR
variable {R K B : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing B] [Algebra R B] [Algebra.Etale R B]
/-- Étale local ring over a DVR prime is a DVR preserving uniformizers. -/
theorem etale_localRing_dvr (P : Ideal B) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime (P.under R))] :
    let p := P.under R; let Rp := Localization.AtPrime p; let BP := Localization.AtPrime P
    ∃ (_ : IsDomain BP) (_ : IsDiscreteValuationRing BP), Function.Injective (algebraMap R BP) ∧
      ∀ ϖ : Rp, Irreducible ϖ →
        Irreducible (Localization.localRingHom p P (algebraMap R B) rfl ϖ) := by
  let p := P.under R; let Rp := Localization.AtPrime p; let BP := Localization.AtPrime P
  let _ : Algebra Rp BP := (Localization.localRingHom p P (algebraMap R B) rfl).toAlgebra
  have : IsScalarTower R Rp BP := .of_algebraMap_eq fun r ↦
    (Localization.localRingHom_to_map p P (algebraMap R B) rfl r).symm
  have : IsLocalHom (algebraMap Rp BP) :=
    inferInstanceAs (IsLocalHom (Localization.localRingHom p P (algebraMap R B) rfl))
  have : Module.Flat Rp BP := (Module.flat_iff_of_isLocalization (R := R) (S := Rp) (M := BP)
    p.primeCompl).mpr (Localization.flat (R := R) (S := B) P.primeCompl)
  have : Algebra.FormallyUnramified R BP := Algebra.FormallyUnramified.comp R B BP
  have : Algebra.FormallyUnramified Rp BP := Algebra.FormallyUnramified.of_restrictScalars R Rp BP
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have : Algebra.EssFiniteType R BP := .comp _ B _
  have : Algebra.EssFiniteType Rp BP := .of_comp R _ _
  have hmax : (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp BP) = IsLocalRing.maximalIdeal BP :=
    Algebra.FormallyUnramified.map_maximalIdeal (R := Rp) (S := BP)
  have : _root_.IsRegularLocalRing BP :=
    TauCeti.IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq hmax
  have : IsDomain BP := TauCeti.IsRegularLocalRing.isDomain
  have : IsDiscreteValuationRing BP :=
    TauCeti.IsDiscreteValuationRing.of_flat_of_map_maximalIdeal_eq hmax
  have : Module.FaithfullyFlat Rp BP := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ⟨inferInstance, inferInstance, (IsScalarTower.algebraMap_eq R Rp BP).symm ▸
    (FaithfulSMul.algebraMap_injective Rp BP).comp
      (IsLocalization.injective Rp p.primeCompl_le_nonZeroDivisors), fun _ hϖ ↦
    TauCeti.IsDiscreteValuationRing.irreducible_algebraMap_of_map_maximalIdeal_eq hmax hϖ⟩

/-- Canonical `R`-algebra map `B ⊗_R K →ₐ[R] FractionRing B_P` at a DVR prime `P`. -/
@[expose] def etaleTensorToFrac (P : Ideal B) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime (P.under R))] :
    TensorProduct R B K →ₐ[R] FractionRing (Localization.AtPrime P) :=
  let h := etale_localRing_dvr (R := R) P; let _ := h.choose; let BP := Localization.AtPrime P
  have hle : nonZeroDivisors R ≤ (nonZeroDivisors BP).comap (algebraMap R BP) :=
    fun _ hr ↦ Set.mem_preimage.mpr (mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero hr (h.choose_spec.choose_spec.1 (h0.trans (map_zero _).symm)))
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R B (FractionRing BP))
    { toRingHom := IsLocalization.map (FractionRing BP) (algebraMap R BP) hle
      commutes' := fun r ↦ IsLocalization.map_eq hle r } fun _ _ ↦ .all _ _

/-- Evaluation of `etaleTensorToFrac P` on `b ⊗ 1`. -/
lemma etaleTensorToFrac_includeLeft (P : Ideal B) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime (P.under R))] (b : B) :
    etaleTensorToFrac (R := R) (K := K) P (Algebra.TensorProduct.includeLeftRingHom b) =
      algebraMap (Localization.AtPrime P) (FractionRing (Localization.AtPrime P))
        (algebraMap B (Localization.AtPrime P) b) := by
  let h := etale_localRing_dvr (R := R) P; let _ := h.choose
  rw [etaleTensorToFrac, Algebra.TensorProduct.includeLeftRingHom_apply,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one, IsScalarTower.coe_toAlgHom']
  exact IsScalarTower.algebraMap_apply B (Localization.AtPrime P) _ b

/-- Evaluation of `etaleTensorToFrac P` on `1 ⊗ algebraMap R K r`. -/
@[simp] lemma etaleTensorToFrac_one_tmul_algebraMap (P : Ideal B) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime (P.under R))] (r : R) :
    etaleTensorToFrac (R := R) (K := K) P ((1 : B) ⊗ₜ[R] algebraMap R K r) =
      algebraMap (Localization.AtPrime P) (FractionRing (Localization.AtPrime P))
        (algebraMap R (Localization.AtPrime P) r) := by
  let h := etale_localRing_dvr (R := R) P; let _ := h.choose
  simp only [etaleTensorToFrac, Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.coe_mk]
  exact IsLocalization.map_eq _ r

/-- Multiplicative discrete valuation at `P` on `(B ⊗_R K)ˣ`. -/
@[expose] def etaleDvrOrderHom (P : Ideal B) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime (P.under R))] :
    (TensorProduct R B K)ˣ →* Multiplicative ℤ :=
  let h := etale_localRing_dvr (R := R) P; let _ := h.choose; let _ := h.choose_spec.choose
  (dvrOrderHom (Localization.AtPrime P)).comp
    (Units.map (etaleTensorToFrac (R := R) (K := K) P).toRingHom.toMonoidHom)

/-- Additive discrete valuation `etaleDvrOrder P g : ℤ` on `(B ⊗_R K)ˣ`. -/
abbrev etaleDvrOrder (P : Ideal B) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime (P.under R))] (g : (TensorProduct R B K)ˣ) : ℤ :=
  Multiplicative.toAdd (etaleDvrOrderHom (R := R) (K := K) P g)

/-- Additivity of `etaleDvrOrder P` on products of units. -/
@[simp] lemma etaleDvrOrder_mul (P : Ideal B) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime (P.under R))]
    (g₁ g₂ : (TensorProduct R B K)ˣ) :
    etaleDvrOrder (R := R) (K := K) P (g₁ * g₂) =
      etaleDvrOrder (R := R) (K := K) P g₁ + etaleDvrOrder (R := R) (K := K) P g₂ := by
  rw [etaleDvrOrder, map_mul, toAdd_mul]

/-- Integer-power law for `etaleDvrOrder P`. -/
@[simp] lemma etaleDvrOrder_zpow (P : Ideal B) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime (P.under R))]
    (g : (TensorProduct R B K)ˣ) (m : ℤ) :
    etaleDvrOrder (R := R) (K := K) P (g ^ m) = m * etaleDvrOrder (R := R) (K := K) P g := by
  rw [etaleDvrOrder, map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id]

/-- Finite-product law for `etaleDvrOrder P`. -/
@[simp] lemma etaleDvrOrder_prod {ι : Type*} (P : Ideal B) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime (P.under R))]
    (s : Finset ι) (g : ι → (TensorProduct R B K)ˣ) :
    etaleDvrOrder (R := R) (K := K) P (∏ i ∈ s, g i) =
      ∑ i ∈ s, etaleDvrOrder (R := R) (K := K) P (g i) := by
  rw [etaleDvrOrder, map_prod, toAdd_prod]

/-- Units of `B` have `etaleDvrOrder P = 0`. -/
lemma etaleDvrOrder_unit (P : Ideal B) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime (P.under R))] (u : Bˣ) :
    etaleDvrOrder (R := R) (K := K) P
      (Units.map Algebra.TensorProduct.includeLeftRingHom.toMonoidHom u) = 0 := by
  let h := etale_localRing_dvr (R := R) P; let _ := h.choose; let _ := h.choose_spec.choose
  exact (congrArg (dvrOrder (Localization.AtPrime P))
    (Units.ext (etaleTensorToFrac_includeLeft (R := R) (K := K) P u.1))).trans
    (dvrOrder_unit_eq_zero _ (Units.map (algebraMap B (Localization.AtPrime P)).toMonoidHom u))

/-- Naturality of `etaleDvrOrder` along an étale `R`-algebra map `φ : B₁ →ₐ[R] B₂`. -/
lemma etaleDvrOrder_naturality {B₁ B₂ : Type u} [CommRing B₁] [Algebra R B₁] [Algebra.Etale R B₁]
    [CommRing B₂] [Algebra R B₂] [Algebra.Etale R B₂] (φ : B₁ →ₐ[R] B₂) (P₂ : Ideal B₂)
    [P₂.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime (P₂.under R))]
    [IsDiscreteValuationRing (Localization.AtPrime ((P₂.comap φ.toRingHom).under R))]
    (g : (TensorProduct R B₁ K)ˣ) :
    etaleDvrOrder (R := R) (K := K) P₂
        (Units.map (Algebra.TensorProduct.map φ (AlgHom.id R K)).toRingHom.toMonoidHom g) =
      etaleDvrOrder (R := R) (K := K) (P₂.comap φ.toRingHom) g := by
  let P₁ := P₂.comap φ.toRingHom; let p := P₂.under R
  have hp : P₁.under R = p := Ideal.ext fun r ↦ by
    change φ (algebraMap R B₁ r) ∈ P₂ ↔ algebraMap R B₂ r ∈ P₂; rw [φ.commutes]
  let h₁ := etale_localRing_dvr (R := R) P₁; let _ := h₁.choose; let _ := h₁.choose_spec.choose
  let h₂ := etale_localRing_dvr (R := R) P₂; let _ := h₂.choose; let _ := h₂.choose_spec.choose
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime p)
  have hϖ₁ : Irreducible (Localization.localRingHom p P₁ (algebraMap R B₁) hp.symm ϖ) := by
    have hAux : ∀ (q : Ideal R) [q.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime q)]
        (hq : q = P₁.under R) (x : Localization.AtPrime q), Irreducible x →
        Irreducible (Localization.localRingHom q P₁ (algebraMap R B₁) hq x) := by
      rintro _ _ _ rfl x hx; exact h₁.choose_spec.choose_spec.2 x hx
    exact hAux p hp.symm ϖ hϖ
  let loc12 := Localization.localRingHom P₁ P₂ φ.toRingHom rfl
  have hloc_eq : loc12.comp (Localization.localRingHom p P₁ (algebraMap R B₁) hp.symm) =
      Localization.localRingHom p P₂ (algebraMap R B₂) rfl :=
    IsLocalization.ringHom_ext p.primeCompl <| RingHom.ext fun r ↦ by
      change loc12 (Localization.localRingHom p P₁ (algebraMap R B₁) hp.symm (algebraMap R _ r)) =
        Localization.localRingHom p P₂ (algebraMap R B₂) rfl (algebraMap R _ r)
      rw [Localization.localRingHom_to_map, Localization.localRingHom_to_map,
        Localization.localRingHom_to_map]; exact congrArg _ (φ.commutes r)
  have hloc_ϖ := RingHom.congr_fun hloc_eq ϖ
  have hϖ₂ : Irreducible (loc12 (Localization.localRingHom p P₁ (algebraMap R B₁) hp.symm ϖ)) :=
    hloc_ϖ ▸ h₂.choose_spec.choose_spec.2 ϖ hϖ
  have hloc_inj : Function.Injective loc12 := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    by_contra hx0; obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ₁
    rw [map_mul, map_pow] at hx
    exact (mul_ne_zero (Units.map loc12.toMonoidHom u).ne_zero (pow_ne_zero m hϖ₂.ne_zero)) hx
  let hle12 : nonZeroDivisors (Localization.AtPrime P₁) ≤
      (nonZeroDivisors (Localization.AtPrime P₂)).comap loc12 := fun _ hx ↦ Set.mem_preimage.mpr
    (mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero hx (hloc_inj (h0.trans (map_zero _).symm)))
  let frac12 : FractionRing (Localization.AtPrime P₁) →+* FractionRing (Localization.AtPrime P₂) :=
    IsLocalization.map _ loc12 hle12
  let frac12Alg : FractionRing (Localization.AtPrime P₁) →ₐ[R]
      FractionRing (Localization.AtPrime P₂) :=
    { toRingHom := frac12
      commutes' := fun r ↦ by
        change IsLocalization.map _ loc12 hle12 (algebraMap R _ r) = algebraMap R _ r
        rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime P₁), IsLocalization.map_eq hle12,
          IsScalarTower.algebraMap_apply R B₁, Localization.localRingHom_to_map,
          show φ.toRingHom (algebraMap R B₁ r) = algebraMap R B₂ r from φ.commutes r,
          ← IsScalarTower.algebraMap_apply R B₂ (Localization.AtPrime P₂)]; rfl }
  have hcomm : frac12.comp (etaleTensorToFrac (R := R) (K := K) P₁).toRingHom =
      (etaleTensorToFrac (R := R) (K := K) P₂).toRingHom.comp
        (Algebra.TensorProduct.map φ (AlgHom.id R K)).toRingHom :=
    congrArg AlgHom.toRingHom <| Algebra.TensorProduct.ext
      (f := frac12Alg.comp (etaleTensorToFrac (R := R) (K := K) P₁))
      (g := (etaleTensorToFrac (R := R) (K := K) P₂).comp
        (Algebra.TensorProduct.map φ (AlgHom.id R K))) (AlgHom.ext fun b ↦ by
      change frac12 (etaleTensorToFrac (R := R) (K := K) P₁
          (Algebra.TensorProduct.includeLeftRingHom b)) =
        etaleTensorToFrac (R := R) (K := K) P₂ (Algebra.TensorProduct.includeLeftRingHom (φ b))
      rw [etaleTensorToFrac_includeLeft, etaleTensorToFrac_includeLeft,
        IsLocalization.map_eq hle12, Localization.localRingHom_to_map]; rfl)
      (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (nonZeroDivisors R) <|
        RingHom.ext fun r ↦ by
          change frac12 (etaleTensorToFrac (R := R) (K := K) P₁ ((1 : B₁) ⊗ₜ[R] algebraMap R K r)) =
            etaleTensorToFrac (R := R) (K := K) P₂
              (Algebra.TensorProduct.map φ (AlgHom.id R K) ((1 : B₁) ⊗ₜ[R] algebraMap R K r))
          rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
            etaleTensorToFrac_one_tmul_algebraMap, etaleTensorToFrac_one_tmul_algebraMap,
            IsLocalization.map_eq hle12, IsScalarTower.algebraMap_apply R B₁,
            Localization.localRingHom_to_map,
            show φ.toRingHom (algebraMap R B₁ r) = algebraMap R B₂ r from φ.commutes r,
            ← IsScalarTower.algebraMap_apply R B₂ (Localization.AtPrime P₂)])
  refine (congrArg (dvrOrder (Localization.AtPrime P₂))
    (Units.ext (RingHom.congr_fun hcomm g.1).symm)).trans (dvrOrder_map _ loc12 hloc_inj hϖ₁ hϖ₂ _)
end EtaleDVR
section SpecPullbackGm
variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
private def specPullbackIso {B : Type u} [CommRing B] [Algebra R B]
    (f : Spec (.of B) ⟶ Spec (.of R)) [Etale f] (hf : f = specHom (algebraMap R B)) :
    ((specHom (algebraMap R K)).smallEtaleBaseChange.obj (Scheme.Etale.mk f)).left ≅
      Spec (.of (TensorProduct R B K)) :=
  Comma.leftIso ((specHom (algebraMap R K)).smallEtaleBaseChangeCompForgetIso.app
    (Scheme.Etale.mk f)) ≪≫ pullback.congrHom hf rfl ≪≫ pullbackSpecIso R B K

private lemma specPullbackIso_inv_proj {B : Type u} [CommRing B] [Algebra R B]
    (f : Spec (.of B) ⟶ Spec (.of R)) [Etale f] (hf : f = specHom (algebraMap R B)) :
    ((specPullbackIso (K := K) f hf).inv ≫
        smallEtaleBaseChangeProj (specHom (algebraMap R K)) (Scheme.Etale.mk f) =
      specHom Algebra.TensorProduct.includeLeftRingHom) ∧
    ((specPullbackIso (K := K) f hf).inv ≫
        (Comma.leftIso ((specHom (algebraMap R K)).smallEtaleBaseChangeCompForgetIso.app
          (Scheme.Etale.mk f))).hom ≫ pullback.snd f (specHom (algebraMap R K)) =
      specHom (Algebra.TensorProduct.includeRight (R := R) (B := K)).toRingHom) := by
  subst hf
  let e := Comma.leftIso ((specHom (algebraMap R K)).smallEtaleBaseChangeCompForgetIso.app
    (Scheme.Etale.mk (specHom (algebraMap R B))))
  let c := pullback.congrHom (rfl : specHom (algebraMap R B) = _)
    (rfl : specHom (algebraMap R K) = _)
  exact ⟨(congrArg (_ ≫ ·) (smallEtaleBaseChangeProj_eq ..)).trans <| (Category.assoc ..).trans <|
      (congrArg (_ ≫ ·) <| (Category.assoc ..).trans <| (congrArg (c.inv ≫ ·) (e.inv_hom_id_assoc
        _)).trans (by rw [pullback.congrHom_inv, pullback.map_id]; exact Category.id_comp _)).trans
        (pullbackSpecIso_inv_fst ..),
    (Category.assoc ..).trans <| (congrArg (_ ≫ ·) <| (Category.assoc ..).trans <|
      (congrArg (c.inv ≫ ·) (e.inv_hom_id_assoc _)).trans
        (by rw [pullback.congrHom_inv]; simp)).trans (pullbackSpecIso_inv_snd ..)⟩

/-- Identification of sections of `(Spec K ⟶ Spec R)_* 𝔾_m` over an affine étale `Spec B`. -/
def specPullbackGmEquiv {B : Type u} [CommRing B] [Algebra R B]
    (f : Spec (.of B) ⟶ Spec (.of R)) [Etale f]
    (hf : f = Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    (((Spec.map (CommRingCat.ofHom (algebraMap R K))).smallEtalePushforward
        AddCommGrpCat.{u}).obj (Spec (.of K)).smallEtaleGm).obj.obj (op (Scheme.Etale.mk f)) ≃+
      Additive (TensorProduct R B K)ˣ :=
  (Units.mapEquiv ((Scheme.Γ.mapIso (specPullbackIso (K := K) f hf).symm.op ≪≫
    Scheme.ΓSpecIso (.of (TensorProduct R B K))).commRingCatIsoToRingEquiv).toMulEquiv).toAdditive

/-- Compatibility of `specPullbackGmEquiv` with the canonical pushforward map `𝔾_m ⟶ j_* 𝔾_m`. -/
lemma specPullbackGmEquiv_pushforward {B : Type u} [CommRing B] [Algebra R B]
    (f : Spec (.of B) ⟶ Spec (.of R)) [Etale f]
    (hf : f = Spec.map (CommRingCat.ofHom (algebraMap R B))) (u : Γ(Spec (.of B), ⊤)ˣ) :
    (specPullbackGmEquiv (K := K) f hf
      ((smallEtaleGmPushforwardHom (Spec.map (CommRingCat.ofHom (algebraMap R K)))).hom.app
        (op (Scheme.Etale.mk f)) (Additive.ofMul u))).toMul =
      Units.map Algebra.TensorProduct.includeLeftRingHom.toMonoidHom
        (Units.map (Scheme.ΓSpecIso (.of B)).hom.hom.toMonoidHom u) :=
  Units.ext <| ConcreteCategory.congr_hom (show (smallEtaleBaseChangeProj
      (specHom (algebraMap R K)) (Scheme.Etale.mk f)).appTop ≫
        (specPullbackIso (K := K) f hf).inv.appTop ≫
          (Scheme.ΓSpecIso (.of (TensorProduct R B K))).hom =
      (Scheme.ΓSpecIso (.of B)).hom ≫
        CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom by
    rw [← Scheme.Hom.comp_appTop_assoc, (specPullbackIso_inv_proj f hf).1]
    exact Scheme.ΓSpecIso_naturality _) u.1

/-- Naturality of `specPullbackGmEquiv` along an étale `R`-algebra morphism `φ : B₁ →ₐ[R] B₂`. -/
lemma specPullbackGmEquiv_map {B₁ B₂ : Type u} [CommRing B₁] [Algebra R B₁] [CommRing B₂]
    [Algebra R B₂] (φ : B₁ →ₐ[R] B₂) (f₁ : Spec (.of B₁) ⟶ Spec (.of R)) [Etale f₁]
    (hf₁ : f₁ = Spec.map (CommRingCat.ofHom (algebraMap R B₁)))
    (f₂ : Spec (.of B₂) ⟶ Spec (.of R)) [Etale f₂]
    (hf₂ : f₂ = Spec.map (CommRingCat.ofHom (algebraMap R B₂)))
    (m : Scheme.Etale.mk f₂ ⟶ Scheme.Etale.mk f₁)
    (hm : m.left = Spec.map (CommRingCat.ofHom φ.toRingHom))
    (g : (((Spec.map (CommRingCat.ofHom (algebraMap R K))).smallEtalePushforward
        AddCommGrpCat.{u}).obj (Spec (.of K)).smallEtaleGm).obj.obj (op (Scheme.Etale.mk f₁))) :
    (specPullbackGmEquiv (K := K) f₂ hf₂
      ((((Spec.map (CommRingCat.ofHom (algebraMap R K))).smallEtalePushforward
        AddCommGrpCat.{u}).obj (Spec (.of K)).smallEtaleGm).obj.map m.op g)).toMul =
      Units.map (Algebra.TensorProduct.map φ (AlgHom.id R K)).toRingHom.toMonoidHom
        (specPullbackGmEquiv (K := K) f₁ hf₁ g).toMul := by
  let j := specHom (algebraMap R K); let iso₁ := specPullbackIso (K := K) f₁ hf₁
  let iso₂ := specPullbackIso (K := K) f₂ hf₂
  let e₁ := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app (Scheme.Etale.mk f₁))
  let e₂ := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app (Scheme.Etale.mk f₂))
  let jm : (j.smallEtaleBaseChange.obj (Scheme.Etale.mk f₂)).left ⟶
      (j.smallEtaleBaseChange.obj (Scheme.Etale.mk f₁)).left := (j.smallEtaleBaseChange.map m).left
  have hsq : iso₂.inv ≫ jm ≫ iso₁.hom =
      specHom (Algebra.TensorProduct.map φ (AlgHom.id R K)).toRingHom := by
    refine (Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv iso₁).mp ?_)
    apply (cancel_mono e₁.hom).mp; apply pullback.hom_ext
    · let hMid : B₁ →+* TensorProduct R B₂ K :=
        Algebra.TensorProduct.includeLeftRingHom.comp φ.toRingHom
      exact ((Category.assoc ..).trans <| (Category.assoc ..).trans <|
          (congrArg (iso₂.inv ≫ jm ≫ ·) (smallEtaleBaseChangeProj_eq j _).symm).trans <|
          (congrArg (iso₂.inv ≫ ·) (smallEtaleBaseChangeProj_naturality j m)).trans <|
          (Category.assoc ..).symm.trans <|
          (congrArg₂ (· ≫ ·) (specPullbackIso_inv_proj f₂ hf₂).1 hm).trans
            (specHom_comp_eq (h := hMid) fun _ ↦ rfl)).trans
        ((Category.assoc ..).trans <| (Category.assoc ..).trans <|
          (congrArg (_ ≫ iso₁.inv ≫ ·) (smallEtaleBaseChangeProj_eq j _).symm).trans <|
          (congrArg (_ ≫ ·) (specPullbackIso_inv_proj f₁ hf₁).1).trans
            (specHom_comp_eq (h := hMid) fun _ ↦ by
              simp [hMid, Algebra.TensorProduct.includeLeftRingHom_apply])).symm
    · have hw : jm ≫ e₁.hom ≫ pullback.snd f₁ j = e₂.hom ≫ pullback.snd f₂ j :=
        (congrArg (jm ≫ ·) (Over.w (j.smallEtaleBaseChangeCompForgetIso.hom.app _))).trans <|
          (j.smallEtaleBaseChange.map m).w.trans
            (Over.w (j.smallEtaleBaseChangeCompForgetIso.hom.app _)).symm
      exact ((Category.assoc ..).trans <| (Category.assoc ..).trans <|
          (congrArg (iso₂.inv ≫ ·) hw).trans (specPullbackIso_inv_proj f₂ hf₂).2).trans
        ((Category.assoc ..).trans <| (Category.assoc ..).trans <|
          (congrArg (_ ≫ ·) (specPullbackIso_inv_proj f₁ hf₁).2).trans
            (specHom_comp_eq fun _ ↦ by simp)).symm
  have h1 : iso₁.hom.appTop (iso₁.inv.appTop g.toMul.1) = g.toMul.1 :=
    ConcreteCategory.congr_hom ((Scheme.Hom.comp_appTop iso₁.hom iso₁.inv).symm.trans
      (by rw [iso₁.hom_inv_id, Scheme.Hom.id_appTop])) g.toMul.1
  refine Units.ext ?_
  have h := ConcreteCategory.congr_hom (show iso₁.hom.appTop ≫ jm.appTop ≫ iso₂.inv.appTop ≫
      (Scheme.ΓSpecIso (.of (TensorProduct R B₂ K))).hom =
      (Scheme.ΓSpecIso (.of (TensorProduct R B₁ K))).hom ≫
        CommRingCat.ofHom (Algebra.TensorProduct.map φ (AlgHom.id R K)).toRingHom by
    rw [← Scheme.Hom.comp_appTop_assoc, ← Scheme.Hom.comp_appTop_assoc, hsq]
    exact Scheme.ΓSpecIso_naturality _) (iso₁.inv.appTop g.toMul.1)
  simp only [ConcreteCategory.comp_apply, h1] at h; exact h
end SpecPullbackGm
end RegularDomainsAndHigherDirectImage
/-! ### 5. Locally Connected Pushforwards and Purely Inseparable Invariance -/
section PurelyInseparableInvariance
/-- Canonical comparison `Y.smallEtaleLocallyConstantAb A ⟶ f_* (X.smallEtaleLocallyConstantAb A)`.
-/
@[expose] def smallEtaleLocallyConstantPushforwardHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (A : Type u) [AddCommGroup A] :
    Y.smallEtaleLocallyConstantAb A ⟶
      (f.smallEtalePushforward AddCommGrpCat.{u}).obj (X.smallEtaleLocallyConstantAb A) :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun (c : LocallyConstant U.unop.left A) ↦
       c.comap (smallEtaleBaseChangeProj f U.unop).base.hom) fun _ _ ↦ rfl)
     naturality := fun {U _} g ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun
         (c : LocallyConstant U.unop.left A) ↦ LocallyConstant.ext fun x ↦
           congrArg c (congrArg (fun m ↦ m x) (smallEtaleBaseChangeProj_naturality f g.unop).symm)
     }⟩

/-- Sectionwise evaluation of `smallEtaleLocallyConstantPushforwardHom f A` on `U : Y.Etale`. -/
@[simp] lemma smallEtaleLocallyConstantPushforwardHom_app_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    (A : Type u) [AddCommGroup A] (U : Y.Etale) (c : LocallyConstant U.left A) :
    ConcreteCategory.hom (Y := (X.smallEtaleLocallyConstantAb A).obj.obj
        (op (f.smallEtaleBaseChange.obj U)))
      ((smallEtaleLocallyConstantPushforwardHom f A).hom.app (op U)) c =
      c.comap (smallEtaleBaseChangeProj f U).base.hom := rfl

/-- If every `U : Y.Etale` has a small-étale cover by connected `V_i` whose base changes along
`f : X ⟶ Y` are connected, then `smallEtaleLocallyConstantPushforwardHom f A` is an isomorphism. -/
theorem isIso_smallEtaleLocallyConstantPushforwardHom_of_locally_connected {X Y : Scheme.{u}}
    (f : X ⟶ Y) (A : Type u) [AddCommGroup A]
    (hloc : ∀ U : Y.Etale, ∃ (ι : Type u) (V : ι → Y.Etale) (g : ∀ i, V i ⟶ U),
      Sieve.ofArrows V g ∈ Y.smallEtaleTopology U ∧
      ∀ i, ConnectedSpace (V i).left ∧ ConnectedSpace (f.smallEtaleBaseChange.obj (V i)).left) :
    IsIso (smallEtaleLocallyConstantPushforwardHom f A) := by
  let α := smallEtaleLocallyConstantPushforwardHom f A; let FY := Y.smallEtaleLocallyConstantAb A
  have hbij (V : Y.Etale) [ConnectedSpace V.left]
      [ConnectedSpace (f.smallEtaleBaseChange.obj V).left] :
      Function.Bijective (α.hom.app (op V)) :=
    let ⟨y₀⟩ := (inferInstance : Nonempty (f.smallEtaleBaseChange.obj V).left)
    ⟨fun c₁ c₂ hc ↦
      let c₁' : LocallyConstant V.left A := c₁; let c₂' : LocallyConstant V.left A := c₂
      LocallyConstant.ext fun x ↦
        (congrFun (c₁'.isLocallyConstant.eq_const x)
            (smallEtaleBaseChangeProj f V y₀)).symm.trans <|
          (congrArg (fun s : LocallyConstant _ A ↦ s y₀) hc).trans
            (congrFun (c₂'.isLocallyConstant.eq_const x) (smallEtaleBaseChangeProj f V y₀)),
     fun d ↦
      let d' : LocallyConstant (f.smallEtaleBaseChange.obj V).left A := d
      ⟨LocallyConstant.const _ (d' y₀),
        LocallyConstant.ext fun y ↦ (congrFun (d'.isLocallyConstant.eq_const y₀) y).symm⟩⟩
  have : Mono α := ⟨fun {Z} m₁ m₂ h ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ abExt fun z ↦
    let ⟨_, V, g, hcov, hconn⟩ := hloc U.unop
    LocallyConstant.ext fun x ↦ by
      obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp <|
        ((Scheme.ofArrows_mem_smallEtaleTopology_iff g).mp hcov).symm ▸ Set.mem_univ x
      have := (hconn i).1; have := (hconn i).2
      let s₁ : LocallyConstant (V i).left A := FY.obj.map (g i).op (m₁.hom.app U z)
      let s₂ : LocallyConstant (V i).left A := FY.obj.map (g i).op (m₂.hom.app U z)
      change s₁ y = s₂ y
      refine congrArg (fun s : LocallyConstant (V i).left A ↦ s y) ((hbij (V i)).1 ?_)
      have h1 := ConcreteCategory.congr_hom (α.hom.naturality (g i).op) (m₁.hom.app U z)
      have h2 := ConcreteCategory.congr_hom (α.hom.naturality (g i).op) (m₂.hom.app U z)
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1 h2; rw [h1, h2]
      exact congrArg (((f.smallEtalePushforward AddCommGrpCat.{u}).obj
        (X.smallEtaleLocallyConstantAb A)).obj.map (g i).op)
          (ConcreteCategory.congr_hom (congrArg (fun m : Z ⟶ _ ↦ m.hom.app U) h) z)⟩
  have : Epi α := (Sheaf.isLocallySurjective_iff_epi' (A := AddCommGrpCat.{u}) α).mp
    ⟨fun {U} d ↦ let ⟨_, V, g, hcov, hconn⟩ := hloc U
      Y.smallEtaleTopology.superset_covering (by
        rintro W _ ⟨_, a, _, ⟨i⟩, rfl⟩; have := (hconn i).1; have := (hconn i).2
        obtain ⟨c, hc⟩ := (hbij (V i)).2
          (((f.smallEtalePushforward AddCommGrpCat.{u}).obj _).obj.map (g i).op d)
        refine ⟨FY.obj.map a.op c, ?_⟩
        have hnat := ConcreteCategory.congr_hom (α.hom.naturality a.op) c
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
        rw [hnat, hc, ← Functor.map_comp_apply]; rfl) hcov⟩
  exact isIso_of_mono_of_epi α

/-- For any universal homeomorphism `f : X₀ ⟶ X`, pushing forward `smallEtaleLocallyConstantAb A`
recovers `X.smallEtaleLocallyConstantAb A`. -/
def smallEtaleLocallyConstantPushforwardIso {X₀ X : Scheme.{u}} (f : X₀ ⟶ X)
    [IsUniversalHomeomorphism f] (A : Type u) [AddCommGroup A] :
    X.smallEtaleLocallyConstantAb A ≅
      (f.smallEtalePushforward AddCommGrpCat.{u}).obj (X₀.smallEtaleLocallyConstantAb A) := by
  let α := smallEtaleLocallyConstantPushforwardHom f A
  have hApp (U : X.Etaleᵒᵖ) : IsIso (α.hom.app U) := by
    have : IsUniversalHomeomorphism (smallEtaleBaseChangeProj f U.unop) :=
      MorphismProperty.comp_mem @IsUniversalHomeomorphism _ _
        (@IsUniversalHomeomorphism.of_isIso _ _ _ (Iso.isIso_hom _))
        (MorphismProperty.of_isPullback (IsPullback.of_hasPullback U.unop.hom f).flip ‹_›)
    let h := (IsUniversalHomeomorphism.isHomeomorph (smallEtaleBaseChangeProj f U.unop)).homeomorph
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨fun c₁ c₂ hc ↦
        let c₁' : LocallyConstant U.unop.left A := c₁; let c₂' : LocallyConstant U.unop.left A := c₂
        LocallyConstant.ext fun x ↦ (congrArg c₁' (h.apply_symm_apply x)).symm.trans <|
          (congrArg (fun s : LocallyConstant (f.smallEtaleBaseChange.obj U.unop).left A ↦
            s (h.symm x)) hc).trans (congrArg c₂' (h.apply_symm_apply x)),
       fun d ↦
        let d' : LocallyConstant (f.smallEtaleBaseChange.obj U.unop).left A := d
        ⟨⟨fun x ↦ d' (h.symm x), d'.isLocallyConstant.comp_continuous h.symm.continuous⟩,
          LocallyConstant.ext fun x ↦ by
            change d' (h.symm (h x)) = d' x; exact congrArg d' (h.symm_apply_apply x)⟩⟩
  have : IsIso ((sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}).map α) :=
    NatIso.isIso_of_isIso_app α.hom
  have := isIso_of_reflects_iso α (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u})
  exact asIso α

private lemma injective_includeRight_tensor_field {k L A : Type u} [Field k] [Field L]
    [Algebra k L] [CommRing A] [Algebra k A] :
    Function.Injective (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)) :=
  fun _ _ hxy ↦ (TensorProduct.lid k A).symm.injective <|
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) (Algebra.linearMap k L)
      (algebraMap k L).injective (by simpa using hxy)

private lemma isPRadical_tensor_left {k L A : Type u} [Field k] [Field L] [Algebra k L]
    [CommRing A] [Nontrivial A] [Algebra k A] (p : ℕ) [Fact p.Prime] [CharP k p]
    [IsPRadical (algebraMap k L) p] :
    IsPRadical (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)).toRingHom p where
  ker_le' _ ha :=
    (injective_includeRight_tensor_field (ha.trans (map_zero _).symm) ▸ Ideal.zero_mem _)
  pow_mem' z := by
    induction z using TensorProduct.inductionOn with
    | tmul b a =>
      obtain ⟨n, c, hc⟩ := IsPRadical.pow_mem (algebraMap k L) p b
      exact ⟨n, c • a ^ (p ^ n), by
        change (1 : L) ⊗ₜ[k] (c • a ^ (p ^ n)) = (b ⊗ₜ[k] a) ^ (p ^ n)
        rw [Algebra.TensorProduct.tmul_pow, ← hc, ← TensorProduct.smul_tmul, Algebra.smul_def,
          mul_one]⟩
    | add _ _ hx hy =>
      obtain ⟨nx, ax, hax⟩ := hx; obtain ⟨ny, ay, hay⟩ := hy; let N := max nx ny
      have : Nontrivial (TensorProduct k L A) := injective_includeRight_tensor_field.nontrivial
      have : CharP (TensorProduct k L A) p :=
        (RingHom.charP_iff_charP (algebraMap k (TensorProduct k L A)) p).mp inferInstance
      exact ⟨N, ax ^ (p ^ (N - nx)) + ay ^ (p ^ (N - ny)), by
        rw [add_pow_char_pow, map_add, map_pow, map_pow, hax, hay, ← pow_mul, ← pow_mul, ← pow_add,
          ← pow_add, Nat.add_sub_of_le (le_max_left nx ny), Nat.add_sub_of_le (le_max_right nx ny)]⟩

private lemma exists_standardEtale_descend_of_isPRadical {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ_inj : Function.Injective φ) (p : ℕ) [Fact p.Prime] [CharP B p]
    [IsPRadical φ p] (P : StandardEtalePair B) :
    ∃ (N : ℕ) (P₀ : StandardEtalePair A), P₀.map φ = P.map (_root_.iterateFrobenius B p N) := by
  classical
  obtain ⟨p₁, p₂, m, hcond⟩ := P.cond
  let S : Finset B := P.f.support.image P.f.coeff ∪ P.g.support.image P.g.coeff ∪
    p₁.support.image p₁.coeff ∪ p₂.support.image p₂.coeff
  obtain ⟨N, y, hy⟩ := IsPRadical.pow_mem_of_finite φ p (fun s : S ↦ s.1)
  let σ := _root_.iterateFrobenius B p N; let y₀ (b : B) : A := if hb : b ∈ S then y ⟨b, hb⟩ else 0
  let lift (q : B[X]) : A[X] := ∑ i ∈ q.support, Polynomial.monomial i (y₀ (q.coeff i))
  have hlift (q : B[X]) (hq : q.support.image q.coeff ⊆ S) : (lift q).map φ = q.map σ := by
    ext i; rw [Polynomial.coeff_map, Polynomial.coeff_map, show (lift q).coeff i =
      ∑ j ∈ q.support, (Polynomial.monomial j (y₀ (q.coeff j))).coeff i from
        map_sum (Polynomial.lcoeff A i) _ _, map_sum]; simp_rw [Polynomial.coeff_monomial]
    by_cases hi : i ∈ q.support
    · have hiS := hq (Finset.mem_image_of_mem _ hi)
      rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [hji]) (fun h ↦ absurd hi h)]
      simpa [y₀, hiS, σ] using (hy ⟨q.coeff i, hiS⟩).trans (iterateFrobenius_def p N _).symm
    · rw [Finset.sum_eq_zero fun _ hj ↦ by simp [show _ ≠ i from fun h ↦ hi (h ▸ hj)],
        Polynomial.notMem_support_iff.mp hi, map_zero]
  have hf₀ : (lift P.f).map φ = P.f.map σ := hlift _ fun _ hx ↦ by simp [S, hx]
  have hg₀ : (lift P.g).map φ = P.g.map σ := hlift _ fun _ hx ↦ by simp [S, hx]
  have hmonic : (lift P.f).Monic := hφ_inj <| by
    rw [map_one]; change φ ((lift P.f).coeff (lift P.f).natDegree) = 1
    rw [← Polynomial.coeff_map, ← Polynomial.natDegree_map_eq_of_injective hφ_inj (lift P.f)]
    exact hf₀ ▸ P.monic_f.map σ
  have hcond₀ : Polynomial.derivative (lift P.f) * lift p₁ + lift P.f * lift p₂ = lift P.g ^ m :=
    Polynomial.map_injective φ hφ_inj <| by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
        ← Polynomial.derivative_map, hf₀, hg₀, hlift p₁ (fun _ hx ↦ by simp [S, hx]),
        hlift p₂ (fun _ hx ↦ by simp [S, hx]), Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul, ← Polynomial.map_add, ← Polynomial.map_pow, hcond]
  refine ⟨N, ⟨lift P.f, hmonic, lift P.g, ⟨lift p₁, lift p₂, m, hcond₀⟩⟩, ?_⟩
  exact (fun {f₁ f₂ g₁ g₂ : B[X]} (hm₁ : f₁.Monic) (hm₂ : f₂.Monic) (hc₁ hc₂)
      (hf : f₁ = f₂) (hg : g₁ = g₂) ↦ by subst hf hg; rfl :
    ∀ {f₁ f₂ g₁ g₂ : B[X]} (hm₁ : f₁.Monic) (hm₂ : f₂.Monic) (hc₁ hc₂), f₁ = f₂ → g₁ = g₂ →
      (⟨f₁, hm₁, g₁, hc₁⟩ : StandardEtalePair B) = ⟨f₂, hm₂, g₂, hc₂⟩) _ _ _ _ hf₀ hg₀

private def specPullbackIsoStandardEtaleMap {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    (P : StandardEtalePair R) : pullback (specHom (algebraMap R P.Ring)) (specHom (algebraMap R T))
      ≅ Spec (.of (P.map (algebraMap R T)).Ring) :=
  let pres : StandardEtalePresentation R P.Ring :=
    ⟨P, P.X, P.hasMap_X, by simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩
  ((isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R T P.Ring)).flip).isoPullback.symm ≪≫
    Scheme.Spec.mapIso (pres.baseChange (T := T)).equivRing.symm.toRingEquiv.toCommRingCatIso.op

private lemma specPullbackIsoStandardEtaleMap_inv_snd {R T : Type u} [CommRing R] [CommRing T]
    [Algebra R T] (P : StandardEtalePair R) :
    (specPullbackIsoStandardEtaleMap P).inv ≫
        pullback.snd (specHom (algebraMap R P.Ring)) (specHom (algebraMap R T)) =
      specHom (algebraMap T (P.map (algebraMap R T)).Ring) := by
  let pres : StandardEtalePresentation R P.Ring :=
    ⟨P, P.X, P.hasMap_X, by simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩
  rw [specPullbackIsoStandardEtaleMap, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    IsPullback.isoPullback_hom_snd]
  exact specHom_comp_eq fun t ↦ (pres.baseChange (T := T)).equivRing.commutes t

private lemma exists_etale_Spec_lift_of_isPRadical {A B C : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ_inj : Function.Injective φ.hom) (p : ℕ) [Fact p.Prime] [CharP B p]
    [IsPRadical φ.hom p] (q : B ⟶ C) [Etale (Spec.map q)] (w : Spec C) :
    ∃ (h : C) (_ : h ∉ w.asIdeal) (D : CommRingCat.{u}) (r : A ⟶ D) (_ : Etale (Spec.map r))
      (e : Spec (.of (Localization.Away h)) ≅ pullback (Spec.map r) (Spec.map φ)),
      e.hom ≫ pullback.snd (Spec.map r) (Spec.map φ) =
        specHom (algebraMap C (Localization.Away h)) ≫ Spec.map q := by
  let _ : Algebra A B := φ.hom.toAlgebra; let _ : Algebra B C := q.hom.toAlgebra
  have : Algebra.Etale B C :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp ‹_›)
  have : w.asIdeal.IsPrime := w.isPrime; have : Algebra.IsEtaleAt B w.asIdeal := inferInstance
  obtain ⟨h, hh, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := B) w.asIdeal
  obtain ⟨P⟩ := hstd.nonempty_standardEtalePresentation
  obtain ⟨N, P₀, hP₀⟩ := exists_standardEtale_descend_of_isPRadical φ.hom hφ_inj p P.P
  let r : A ⟶ .of P₀.Ring := CommRingCat.ofHom (algebraMap A P₀.Ring)
  have hEt_r : Etale (Spec.map r) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let σ := _root_.iterateFrobenius B p N
  have : Etale (specHom (algebraMap B P.P.Ring)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let UP : (Spec B).Etale := @Scheme.Etale.mk _ _ (specHom (algebraMap B P.P.Ring)) ‹_›
  have hB0 : (p : Γ(Spec B, ⊤)) = 0 := Scheme.natCast_spec_eq_zero B
  let isoFrob : UP.left ≅ pullback UP.hom ((Spec B).iterateFrobenius p hB0 N) :=
    Comma.leftIso ((Scheme.Etale.forget (Spec B)).mapIso
      ((iterateRelativeFrobeniusSmallEtaleIso (Spec B) p hB0 N).app UP)) ≪≫
      smallEtaleObjLeftIso ((Spec B).iterateFrobenius p hB0 N) UP
  let e_loc := Scheme.Spec.mapIso P.equivRing.symm.toRingEquiv.toCommRingCatIso.op
  let e_frob := pullback.congrHom (rfl : UP.hom = UP.hom)
    (Scheme.Spec_map_iterateFrobenius B N).symm
  let e_eq := eqToIso (congrArg (fun Q : StandardEtalePair B ↦ Spec (.of Q.Ring)) hP₀.symm)
  let sP := @specPullbackIsoStandardEtaleMap B B _ _ σ.toAlgebra P.P
  let sP₀ := specPullbackIsoStandardEtaleMap (R := A) (T := B) P₀
  refine ⟨h, hh, .of P₀.Ring, r, hEt_r, e_loc ≪≫ isoFrob ≪≫ e_frob ≪≫ sP ≪≫ e_eq ≪≫ sP₀.symm, ?_⟩
  have h4 : ∀ {Q₂ : StandardEtalePair B} (hQ : P.P.map σ = Q₂),
      (eqToIso (congrArg (fun Q : StandardEtalePair B ↦ Spec (.of Q.Ring)) hQ)).hom ≫
        specHom (algebraMap B Q₂.Ring) = specHom (algebraMap B (P.P.map σ).Ring) := by
    rintro _ rfl; exact Category.id_comp _
  have h1 : e_loc.hom ≫ UP.hom = specHom (algebraMap C (Localization.Away h)) ≫ Spec.map q := by
    change Spec.map _ ≫ Spec.map _ = _; rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext P.equivRing.symm.commutes))
  have h2 : isoFrob.hom ≫ pullback.snd UP.hom _ = UP.hom :=
    (Category.assoc ..).trans <| (congrArg (_ ≫ ·) (smallEtaleObjLeftIso_hom_snd ..)).trans <|
      Over.w ((Scheme.Etale.forget (Spec B)).map
        ((iterateRelativeFrobeniusSmallEtaleIso (Spec B) p hB0 N).hom.app UP))
  have h3 : sP.hom ≫ specHom (algebraMap B (P.P.map σ).Ring) = pullback.snd UP.hom (specHom σ) :=
    (congrArg (sP.hom ≫ ·) (@specPullbackIsoStandardEtaleMap_inv_snd B B _ _ σ.toAlgebra
      P.P).symm).trans (sP.hom_inv_id_assoc _)
  have h5 : sP₀.inv ≫ pullback.snd (Spec.map r) (Spec.map φ) =
      specHom (algebraMap B (P₀.map φ.hom).Ring) :=
    specPullbackIsoStandardEtaleMap_inv_snd (R := A) (T := B) P₀
  exact (Category.assoc ..).trans <| (congrArg (e_loc.hom ≫ ·) <| (Category.assoc ..).trans <|
    (congrArg (isoFrob.hom ≫ ·) <| (Category.assoc ..).trans <| (congrArg (e_frob.hom ≫ ·) <|
      (Category.assoc ..).trans <| (congrArg (sP.hom ≫ ·) <| (Category.assoc ..).trans <|
        (congrArg (e_eq.hom ≫ ·) h5).trans (h4 hP₀.symm)).trans h3).trans
      (by dsimp [e_frob, pullback.congrHom]; simp; rfl)).trans h2).trans h1

/-- Base change along `Spec (AlgebraicClosure k) ⟶ Spec k` over separably closed `k` is a
universal homeomorphism. -/
theorem isUniversalHomeomorphism_of_sepClosedBaseChange {k : Type u} [Field k] [IsSepClosed k]
    {X Xbar : Scheme.{u}} {π : X ⟶ Spec (.of k)} {πbar : Xbar ⟶ Spec (.of (AlgebraicClosure k))}
    {f : Xbar ⟶ X}
    (hpb : IsPullback f πbar π
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) :
    IsUniversalHomeomorphism f := by
  have hSpec : IsUniversalHomeomorphism (specHom (algebraMap k (AlgebraicClosure k))) := by
    obtain ⟨p, hp⟩ := CharP.exists k; rcases CharP.char_is_prime_or_zero k p with hp' | rfl
    · have : Fact p.Prime := ⟨hp'⟩
      have := IsPurelyInseparable.isPRadical k (AlgebraicClosure k) p
      exact IsUniversalHomeomorphism.SpecMap_of_isPRadical _ p (CharP.cast_eq_zero _ p)
    · have : CharZero k := CharP.charP_to_charZero k
      have : IsIso (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr
          (IsPurelyInseparable.bijective_algebraMap_of_isSeparable k (AlgebraicClosure k))
      infer_instance
  exact MorphismProperty.of_isPullback hpb.flip hSpec

/-- **Purely inseparable invariance of small étale cohomology for affine `k`-schemes** in
characteristic `p`: `Spec (k̄ ⊗_k A) ⟶ Spec A` induces bijections on small-étale cohomology. -/
theorem bijective_smallEtaleLerayEdge_sepClosedBaseChange_charP {k A : Type u} [Field k]
    [IsSepClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] [CommRing A] [Nontrivial A] [Algebra k A]
    (F : Sheaf (Spec (.of (TensorProduct k (AlgebraicClosure k) A))).smallEtaleTopology
      AddCommGrpCat.{u}) (q : ℕ) :
    Function.Bijective ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k)
      (A := AlgebraicClosure k) (B := A)).toRingHom)).smallEtaleLerayEdge F q) := by
  let φ : CommRingCat.of A ⟶ .of (TensorProduct k (AlgebraicClosure k) A) := CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := k) (A := AlgebraicClosure k) (B := A)).toRingHom
  let f := Spec.map φ
  have : IsUniversalHomeomorphism f := isUniversalHomeomorphism_of_sepClosedBaseChange
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k _ A)).flip
  have : Surjective f := inferInstance
  have := IsPurelyInseparable.isPRadical k (AlgebraicClosure k) p
  have : Nontrivial (TensorProduct k (AlgebraicClosure k) A) :=
    injective_includeRight_tensor_field.nontrivial
  have : CharP (TensorProduct k (AlgebraicClosure k) A) p :=
    (RingHom.charP_iff_charP (algebraMap k _) p).mp inferInstance
  have : IsPRadical φ.hom p := isPRadical_tensor_left p
  have hpt (W₀ : (Spec (.of (TensorProduct k (AlgebraicClosure k) A))).Etale) (w : W₀.left) :
      ∃ (Z : (Spec (.of A)).Etale) (g : f.smallEtaleBaseChange.obj Z ⟶ W₀),
        w ∈ Set.range g.left := by
    obtain ⟨B, j, _, ⟨wSpec, hwSpec⟩, -⟩ :=
      Scheme.exists_affine_mem_range_and_range_subset (x := w) (U := ⊤) (Set.mem_univ _)
    let qB := (Scheme.Spec.preimage (j ≫ W₀.hom)).unop
    have hqB : Spec.map qB = j ≫ W₀.hom := Scheme.Spec.map_preimage _
    have : Etale (Spec.map qB) :=
      hqB.symm ▸ MorphismProperty.comp_mem @Etale _ _ inferInstance W₀.prop
    obtain ⟨h, _, D, r, hEt_r, e_lift, he_snd⟩ :=
      exists_etale_Spec_lift_of_isPRadical φ injective_includeRight_tensor_field p qB wSpec
    let Z : (Spec (.of A)).Etale := @Scheme.Etale.mk _ _ (Spec.map r) hEt_r
    let eZ := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app Z)
    let jh := specHom (algebraMap B (Localization.Away h))
    let g_hom := eZ.hom ≫ e_lift.inv ≫ jh ≫ j
    have hgw : g_hom ≫ W₀.hom = (f.smallEtaleBaseChange.obj Z).hom :=
      (Category.assoc ..).trans <| (congrArg (eZ.hom ≫ ·) <| (Category.assoc ..).trans <|
        (congrArg (e_lift.inv ≫ ·) <| (Category.assoc ..).trans <|
          (congrArg (jh ≫ ·) hqB.symm).trans he_snd.symm).trans
        (e_lift.inv_hom_id_assoc _)).trans (Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app Z))
    obtain ⟨z₀, hz₀⟩ : wSpec ∈ Set.range jh :=
      (PrimeSpectrum.localization_away_comap_range (Localization.Away h) h).symm ▸ ‹_›
    refine ⟨Z, (Scheme.Etale.forget _).preimage (Over.homMk g_hom hgw), eZ.inv (e_lift.hom z₀), ?_⟩
    rw [show ((Scheme.Etale.forget _).preimage (Over.homMk g_hom hgw)).left = g_hom from
      congrArg CommaMorphism.left ((Scheme.Etale.forget _).map_preimage _)]
    exact (Scheme.Hom.comp_apply eZ.inv g_hom (e_lift.hom z₀)).symm.trans <|
      (congrArg (fun m : pullback (Spec.map r) (Spec.map φ) ⟶ W₀.left ↦ m (e_lift.hom z₀))
        (eZ.inv_hom_id_assoc _)).trans <|
      (Scheme.Hom.comp_apply e_lift.inv (jh ≫ j) (e_lift.hom z₀)).trans <|
      (congrArg (jh ≫ j) ((Scheme.Hom.comp_apply e_lift.hom e_lift.inv z₀).symm.trans <|
        congrArg (fun m : Spec (.of (Localization.Away h)) ⟶ _ ↦ m z₀) e_lift.hom_inv_id)).trans <|
      (Scheme.Hom.comp_apply jh j z₀).trans ((congrArg j hz₀).trans hwSpec)
  have hcov (W₀) : ∃ (ι : Type u) (Z : ι → (Spec (.of A)).Etale)
      (g : ∀ i, f.smallEtaleBaseChange.obj (Z i) ⟶ W₀),
      Sieve.ofArrows (fun i ↦ f.smallEtaleBaseChange.obj (Z i)) g ∈
        (Spec (.of (TensorProduct k (AlgebraicClosure k) A))).smallEtaleTopology W₀ := by
    choose Z g hg using hpt W₀
    exact ⟨W₀.left, Z, g, (Scheme.ofArrows_mem_smallEtaleTopology_iff g).mpr <|
      Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.mpr ⟨w, hg w⟩⟩
  have : f.smallEtaleBaseChange.IsCoverDense _ := ⟨fun W₀ ↦ let ⟨_, Z, g, hS⟩ := hcov W₀
    (Spec _).smallEtaleTopology.superset_covering
      (by rintro _ _ ⟨_, a, _, ⟨i⟩, rfl⟩; exact ⟨⟨Z i, a, g i, rfl⟩⟩) hS⟩
  have : f.smallEtaleBaseChange.IsDenseSubsite (Spec (.of A)).smallEtaleTopology _ :=
    { functorPushforward_mem_iff := f.functorPushforward_smallEtaleBaseChange_mem_iff }
  have : f.smallEtaleBaseChange.IsOneHypercoverDense.{u} (Spec (.of A)).smallEtaleTopology _ :=
    Functor.IsOneHypercoverDense.of_hasPullbacks hcov
  have : (f.smallEtalePushforward AddCommGrpCat.{u}).IsEquivalence :=
    Functor.isEquivalence_of_isOneHypercoverDense f.smallEtaleBaseChange _ _ AddCommGrpCat.{u}
  have : (f.smallEtalePushforward AddCommGrpCat.{u}).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction
      ((f.smallEtaleAdjunction AddCommGrpCat.{u}).toEquivalence).symm.toAdjunction
  exact Sheaf.H.lerayEdge_bijective (f.smallEtaleAdjunction AddCommGrpCat.{u})
    f.smallEtaleConstantSheafComparison F q

/-- Purely inseparable base-change isomorphism for affine `k`-schemes over separably closed `k`. -/
def smallEtaleLocallyConstantBaseChangeAddEquiv {k A B : Type u} [Field k] [IsSepClosed k]
    [CommRing A] [Nontrivial A] [Algebra k A] [CommRing B]
    (e : TensorProduct k (AlgebraicClosure k) A ≃+* B) (M : Type u) [AddCommGroup M] (q : ℕ) :
    ((Spec (.of A)).smallEtaleLocallyConstantAb M).H.{u} q ≃+
      ((Spec (.of B)).smallEtaleLocallyConstantAb M).H.{u} q := by
  let f := specHom (Algebra.TensorProduct.includeRight (R := k) (A := AlgebraicClosure k)
    (B := A)).toRingHom
  have hpb : IsPullback f (specHom (Algebra.TensorProduct.includeLeftRingHom (R := k)
      (A := AlgebraicClosure k) (B := A))) (specHom (algebraMap k A))
      (specHom (algebraMap k (AlgebraicClosure k))) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k _ A)).flip
  let eB := (smallEtaleLocallyConstantHAddEquivOfSchemeIso
    (Scheme.Spec.mapIso e.toCommRingCatIso.op) M q).symm
  let p := ringChar k; have hp : CharP k p := ringChar.charP k
  if hp0 : p = 0 then
    have : CharP k 0 := hp0 ▸ hp; have : CharZero k := CharP.charP_to_charZero k
    have : IsIso (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (IsPurelyInseparable.bijective_algebraMap_of_isSeparable k (AlgebraicClosure k))
    have : IsIso f := MorphismProperty.of_isPullback hpb.flip inferInstance
    exact (smallEtaleLocallyConstantHAddEquivOfSchemeIso (asIso f) M q).symm.trans eB
  else
    have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right hp0⟩
    have : IsUniversalHomeomorphism f := isUniversalHomeomorphism_of_sepClosedBaseChange hpb
    exact ((sheafHMapAddEquiv (smallEtaleLocallyConstantPushforwardIso f M) q).trans
      (AddEquiv.ofBijective (f.smallEtaleLerayEdge _ q)
        (bijective_smallEtaleLerayEdge_sepClosedBaseChange_charP p _ q))).trans eB
end PurelyInseparableInvariance
end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
