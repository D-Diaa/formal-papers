/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointVanishing

import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing

/-!
# Closed-Point Pushforwards and the Exact Étale Divisor Sequence

Following M. Artin, A. Grothendieck, and J.-L. Verdier (*Théorie des topos et cohomologie étale des
schémas (SGA 4), Tome 3*, Lecture Notes in Math. 305, Springer, 1973, Exp. IX–X) and J. S. Milne
(*Étale Cohomology*, Princeton Univ. Press, 1980, Ch. II, §3.9 and Ch. III, §2), this module
establishes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Closed-Point Pushforwards and Constant Sheaf `ℤ`**:
   stalk vanishing of `i_{𝔪,*} G` away from `V(𝔪)` (`isZero_stalk_closedPointPushforward_of_ne`)
   and epimorphicity of `ℤ_{Spec R} ⟶ i_{𝔪,*} ℤ_{Spec (R ⧸ 𝔪)}` at maximal ideals.
2. **Exact Étale Divisor Sequence**:
   canonical isomorphism `∐_v i_{v*} ℤ ≅ Coker(𝔾_m → j_* 𝔾_{m,K})` (`isIso_etaleDivisorComparison`)
   and exactness of `0 → 𝔾_m → j_* 𝔾_{m,K} → ∐_v i_{v*} ℤ → 0`
   (`shortExact_etaleDivisorSequence`) for every Dedekind domain `R`.
3. **Closed Ground Witness and Sharpness**:
   full instantiation on `Spec ℤ[1/3]` (`groundWitness_genericPush_specZAway3`) and sharpness of
   `q = 0` nonvanishing (`sharpness_genericPush_h0_mu_nontrivial`).
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Scheme TauCeti TauCeti.StrictHenselization Limits
open scoped TensorProduct
open PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
open PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
open PaperLib.NumberTheory.Iwasawa.EtaleDim.StrictHenselPush
open PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointVanishing
open PaperLib.StrictHenselization

universe u

/-! ### Section 3: Closed-Point Pushforward and the Exact Étale Divisor Sequence -/

/-- Constant sheaf `ℤ` on `(Spec R)_ét`. -/
abbrev constInt (R : Type u) [CommRing R] : EtSh R :=
  (constantSheaf (specScheme R).smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))

private def mkIntHom {A : AddCommGrpCat.{u}} (a : A) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A :=
  AddCommGrpCat.ofHom
    { toFun := fun n ↦ n.down • a, map_zero' := by simp, map_add' := fun _ _ ↦ by simp [add_zsmul] }

/-- Presheaf morphism from the constant presheaf `ℤ` to `F.obj` determined by a global section. -/
@[expose] def constPresheafHom {R : Type u} [CommRing R] {F : EtSh R}
    (x : F.obj.obj (op (etaleId (specScheme R)))) :
    (Functor.const (specScheme R).Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F.obj where
  app U := AddCommGrpCat.ofHom
    { toFun := fun n ↦ n.down • (F.obj.map ((isTerminalEtaleId _).from U.unop).op).hom x
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [add_zsmul] }
  naturality X Y f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ by
    change n.down • (F.obj.map _).hom x = (F.obj.map f).hom (n.down • (F.obj.map _).hom x)
    rw [map_zsmul, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
      show ((isTerminalEtaleId _).from X.unop).op ≫ f = ((isTerminalEtaleId _).from Y.unop).op from
        Quiver.Hom.unop_inj ((isTerminalEtaleId _).hom_ext _ _)])

private lemma from_isTerminalEtaleId_left {R : Type u} [CommRing R] (W : (specScheme R).Etale) :
    ((isTerminalEtaleId (specScheme R)).from W).left = W.hom := by
  have hw : ((isTerminalEtaleId (specScheme R)).from W).left ≫ 𝟙 (specScheme R) = W.hom :=
    MorphismProperty.Over.w ((isTerminalEtaleId (specScheme R)).from W)
  exact (Category.comp_id _).symm.trans hw

/-- Global constant sheaf morphism `ℤ_{Spec R} ⟶ F` from a global section `x ∈ F(Spec R)`. -/
@[expose] def constIntHomOfSection {R : Type u} [CommRing R] {F : EtSh R}
    (x : F.obj.obj (op (etaleId (specScheme R)))) : constInt R ⟶ F :=
  ObjectProperty.homMk
    (sheafifyLift (specScheme R).smallEtaleTopology (constPresheafHom x) F.property)

private lemma constIntHomOfSection_stalk_apply {R : Type u} [CommRing R] {F : EtSh R}
    (x : F.obj.obj (op (etaleId (specScheme R)))) (Φ : (specScheme R).smallEtaleTopology.Point)
    (u₀ : Φ.fiber.obj (etaleId (specScheme R))) :
    ((Φ.sheafFiber (A := AddCommGrpCat.{u})).map (constIntHomOfSection x)).hom
      ((Φ.sheafFiberConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))).inv.hom ⟨1⟩) =
      Φ.toPresheafFiber (etaleId (specScheme R)) u₀ F.obj x := by
  rw [Φ.sheafFiberConstantSheafIso_inv (AddCommGrpCat.of (ULift.{u} ℤ)) (etaleId (specScheme R)) u₀]
  have h1 : (toSheafify _ _).app (op (etaleId (specScheme R))) ≫
      Φ.toPresheafFiber (etaleId (specScheme R)) u₀ (constInt R).obj ≫
        (Φ.presheafFiber (A := AddCommGrpCat.{u})).map (constIntHomOfSection x).hom =
      (constPresheafHom x).app (op (etaleId (specScheme R))) ≫
        Φ.toPresheafFiber (etaleId (specScheme R)) u₀ F.obj := by
    rw [Φ.toPresheafFiber_naturality, ← Category.assoc]; congr 1
    exact congrArg (fun η : (Functor.const (specScheme R).Etaleᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F.obj ↦ η.app (op (etaleId (specScheme R))))
      (toSheafify_sheafifyLift (specScheme R).smallEtaleTopology (constPresheafHom x) F.property)
  refine (ConcreteCategory.congr_hom h1 ⟨1⟩).trans
    (congrArg (Φ.toPresheafFiber (etaleId (specScheme R)) u₀ F.obj) ?_)
  change (1 : ℤ) • (F.obj.map ((isTerminalEtaleId _).from (etaleId (specScheme R))).op).hom x = x
  rw [one_zsmul, show (isTerminalEtaleId (specScheme R)).from (etaleId (specScheme R)) = 𝟙 _ from
    (isTerminalEtaleId _).hom_ext _ _, op_id, F.obj.map_id]; rfl

/-- Canonical morphism `η_𝔪 : ℤ_{Spec R} ⟶ i_{𝔪,*} ℤ_{Spec (R ⧸ 𝔪)}`. -/
@[expose] def constIntToClosedPoint (R : Type u) [CommRing R] (𝔪 : Ideal R) :
    constInt R ⟶ (closedPointPushforward R 𝔪).obj (constInt (R ⧸ 𝔪)) :=
  constIntHomOfSection (((toSheafify (specScheme (R ⧸ 𝔪)).smallEtaleTopology
    ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app
      (op ((closedPointBaseChange R 𝔪).obj (etaleId (specScheme R))))).hom ⟨1⟩)

private lemma exists_sheaf_glue_addCommGrp {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U : X.Etale} {S : Sieve U}
    (hS : S ∈ X.smallEtaleTopology U)
    (sec : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → F.obj.obj (op V))
    (hcomp : ∀ ⦃V₁ V₂ W : X.Etale⦄ (g₁ : W ⟶ V₁) (g₂ : W ⟶ V₂) (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U)
      (hf₁ : S f₁) (hf₂ : S f₂), g₁ ≫ f₁ = g₂ ≫ f₂ →
      (F.obj.map g₁.op).hom (sec f₁ hf₁) = (F.obj.map g₂.op).hom (sec f₂ hf₂)) :
    ∃ x : F.obj.obj (op U), ∀ ⦃V : X.Etale⦄ (f : V ⟶ U) (hf : S f),
      (F.obj.map f.op).hom x = sec f hf := by
  have hmk : ∀ {A B : AddCommGrpCat.{u}} (φ : A ⟶ B) (a : A),
      mkIntHom a ≫ φ = mkIntHom (φ.hom a) := fun φ a ↦ AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun n ↦ by change φ.hom (n.down • a) = n.down • φ.hom a; rw [map_zsmul])
  let fam : Presieve.FamilyOfElements
      (F.obj ⋙ coyoneda.obj (op (AddCommGrpCat.of (ULift.{u} ℤ)))) S.arrows :=
    fun _ f hf ↦ mkIntHom (sec f hf)
  obtain ⟨ψ, hψ, -⟩ := (F.property (AddCommGrpCat.of (ULift.{u} ℤ))) S hS fam
    fun _ _ _ g₁ g₂ f₁ f₂ hf₁ hf₂ heq ↦ by
      change mkIntHom (sec f₁ hf₁) ≫ F.obj.map g₁.op = mkIntHom (sec f₂ hf₂) ≫ F.obj.map g₂.op
      rw [hmk, hmk, hcomp g₁ g₂ f₁ f₂ hf₁ hf₂ heq]
  refine ⟨ψ.hom ⟨1⟩, fun _ f hf ↦ ?_⟩
  have h1 := ConcreteCategory.congr_hom (hψ f hf) ⟨1⟩
  change (F.obj.map f.op).hom (ψ.hom ⟨1⟩) = (1 : ℤ) • sec f hf at h1; rwa [one_zsmul] at h1

private lemma sheaf_eq_zero_of_cover_zero {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U : X.Etale} {S : Sieve U}
    (hS : S ∈ X.smallEtaleTopology U) (x : F.obj.obj (op U))
    (hx : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → (F.obj.map f.op).hom x = 0) : x = 0 := by
  have heq : mkIntHom x = mkIntHom (0 : F.obj.obj (op U)) :=
    ((F.property (AddCommGrpCat.of (ULift.{u} ℤ))) S hS).isSeparatedFor.ext fun _ f hf ↦
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ by
        change (F.obj.map f.op).hom (n.down • x) = (F.obj.map f.op).hom (n.down • 0)
        rw [map_zsmul, map_zsmul, hx f hf, map_zero])
  have hval := ConcreteCategory.congr_hom heq ⟨1⟩
  change (1 : ℤ) • x = (1 : ℤ) • (0 : F.obj.obj (op U)) at hval; simpa only [one_zsmul] using hval

/-- Stalks of `i_{𝔪,*} G` vanish at every geometric point `Spec Ω ⟶ Spec R` away from `V(𝔪)`. -/
theorem isZero_stalk_closedPointPushforward_of_ne (R : Type u) [CommRing R] (𝔪 : Ideal R)
    (G : EtSh (R ⧸ 𝔪)) (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
    (hnot : ¬ 𝔪 ≤ RingHom.ker (algebraMap R Ω)) :
    Limits.IsZero (((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj
      ((closedPointPushforward R 𝔪).obj G)) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  obtain ⟨r, hr𝔪, hrΩ⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  let Dr := awayEtale r
  let uDr : (shSitePoint R Ω).fiber.obj Dr := awayFiberPt r (isUnit_iff_ne_zero.mpr hrΩ)
  have hempty : IsEmpty ((closedPointBaseChange R 𝔪).obj Dr).left := ⟨fun z ↦ by
    let p := ((closedPointHom R 𝔪).smallEtaleBaseChangeCompForgetIso.hom.app Dr).left ≫
      pullback.fst _ _
    have hsq : p ≫ specHom (algebraMap R (Localization.Away r)) =
        ((closedPointBaseChange R 𝔪).obj Dr).hom ≫ closedPointHom R 𝔪 := by
      dsimp only [p]
      have h1 : (((closedPointHom R 𝔪).smallEtaleBaseChangeCompForgetIso.hom.app Dr).left ≫
          pullback.fst ((Etale.forget (specScheme R)).obj Dr).hom (closedPointHom R 𝔪)) ≫
          ((Etale.forget (specScheme R)).obj Dr).hom =
          (((closedPointHom R 𝔪).smallEtaleBaseChangeCompForgetIso.hom.app Dr).left ≫
            pullback.snd ((Etale.forget (specScheme R)).obj Dr).hom (closedPointHom R 𝔪)) ≫
          closedPointHom R 𝔪 := by rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact h1.trans (congrArg (· ≫ closedPointHom R 𝔪)
        (Over.w ((closedPointHom R 𝔪).smallEtaleBaseChangeCompForgetIso.hom.app Dr)))
    have hpt : PrimeSpectrum.comap (algebraMap R (Localization.Away r)) (p z) =
        PrimeSpectrum.comap (Ideal.Quotient.mk 𝔪) (((closedPointBaseChange R 𝔪).obj Dr).hom z) :=
      congrArg (fun f : _ ⟶ specScheme R ↦ f z) hsq
    have hr_in : algebraMap R (Localization.Away r) r ∈ (p z).asIdeal := by
      change r ∈ (PrimeSpectrum.comap (algebraMap R (Localization.Away r)) (p z)).asIdeal
      rw [hpt]; change Ideal.Quotient.mk 𝔪 r ∈ (((closedPointBaseChange R 𝔪).obj Dr).hom z).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr𝔪]; exact Ideal.zero_mem _
    exact (p z).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hr_in
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r))⟩
  refine subsingleton_iff.mpr fun a b ↦ sub_eq_zero.mp ?_
  obtain ⟨U, u, s, hs⟩ := (shSitePoint R Ω).toPresheafFiber_jointly_surjective
    (P := ((closedPointPushforward R 𝔪).obj G).obj) (a - b)
  let cU : ((shSitePoint R Ω).fiber.Elements)ᵒᵖ := op (Functor.elementsMk _ U u)
  let cDr : ((shSitePoint R Ω).fiber.Elements)ᵒᵖ := op (Functor.elementsMk _ Dr uDr)
  let cW := IsFiltered.max cU cDr
  let fU : cW.unop.1 ⟶ U := (IsFiltered.leftToMax cU cDr).unop.1
  let fDr : cW.unop.1 ⟶ Dr := (IsFiltered.rightToMax cU cDr).unop.1
  have hW_zero : (((closedPointPushforward R 𝔪).obj G).obj.map fU.op).hom s = 0 := by
    have hemptyW : IsEmpty ((closedPointBaseChange R 𝔪).obj cW.unop.1).left :=
      ⟨fun z ↦ hempty.elim (((closedPointBaseChange R 𝔪).map fDr).left z)⟩
    refine sheaf_eq_zero_of_cover_zero G (S := ⊥) ?_ _ (fun _ _ hf ↦ False.elim hf)
    have hbot : (⊥ : Sieve ((closedPointBaseChange R 𝔪).obj cW.unop.1)) =
        Sieve.ofArrows (fun x : PEmpty.{u + 1} ↦ PEmpty.elim x) (fun x ↦ PEmpty.elim x) :=
      le_antisymm bot_le (fun _ _ ⟨_, _, _, ⟨x⟩, _⟩ ↦ PEmpty.elim x)
    rw [hbot, ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    exact fun z ↦ hemptyW.elim z
  have hw := ConcreteCategory.congr_hom ((shSitePoint R Ω).toPresheafFiber_w
    (P := ((closedPointPushforward R 𝔪).obj G).obj) fU cW.unop.2) s
  simp only [ConcreteCategory.comp_apply] at hw
  rw [(IsFiltered.leftToMax cU cDr).unop.2] at hw
  exact hs.symm.trans (hw.symm.trans ((congrArg _ hW_zero).trans (map_zero _)))

private def closedPointFiberMap (R : Type u) [CommRing R] (𝔪 : Ideal R) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] [Algebra R Ω] [Algebra (R ⧸ 𝔪) Ω] [IsScalarTower R (R ⧸ 𝔪) Ω]
    (U : (specScheme R).Etale) (u : (shSitePoint R Ω).fiber.obj U) :
    (shSitePoint (R ⧸ 𝔪) Ω).fiber.obj ((closedPointBaseChange R 𝔪).obj U) :=
  Over.homMk (pullback.lift u.left (specHom (algebraMap (R ⧸ 𝔪) Ω)) (by
    rw [Over.w u]; exact ((specHom_comp _ _).trans
      (specHom_eq fun r ↦ (IsScalarTower.algebraMap_apply R (R ⧸ 𝔪) Ω r).symm)).symm) ≫
    ((closedPointHom R 𝔪).smallEtaleBaseChangeCompForgetIso.inv.app U).left) (by
    rw [Category.assoc]
    have h1 := Over.w ((closedPointHom R 𝔪).smallEtaleBaseChangeCompForgetIso.inv.app U)
    dsimp only [Functor.comp_obj, Over.forget_obj] at h1
    exact (congrArg (pullback.lift _ _ _ ≫ ·) h1).trans (pullback.lift_snd _ _ _))

private def closedPointStalkHom (R : Type u) [CommRing R] (𝔪 : Ideal R) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] [Algebra R Ω] [Algebra (R ⧸ 𝔪) Ω] [IsScalarTower R (R ⧸ 𝔪) Ω]
    (G : EtSh (R ⧸ 𝔪)) :
    ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj
        ((closedPointPushforward R 𝔪).obj G) ⟶
      ((shSitePoint (R ⧸ 𝔪) Ω).sheafFiber (A := AddCommGrpCat.{u})).obj G :=
  (shSitePoint R Ω).presheafFiberDesc (P := ((closedPointPushforward R 𝔪).obj G).obj)
    (fun U u ↦ (shSitePoint (R ⧸ 𝔪) Ω).toPresheafFiber ((closedPointBaseChange R 𝔪).obj U)
      (closedPointFiberMap R 𝔪 Ω U u) G.obj)
    (fun {U V} f u ↦ by
      have hfm : (shSitePoint (R ⧸ 𝔪) Ω).fiber.map ((closedPointBaseChange R 𝔪).map f)
          (closedPointFiberMap R 𝔪 Ω U u) =
          closedPointFiberMap R 𝔪 Ω V ((shSitePoint R Ω).fiber.map f u) := by
        apply Over.OverMorphism.ext
        dsimp only [closedPointFiberMap, GrothendieckTopology.Point.fiber]
        have hnat : ((closedPointHom R 𝔪).smallEtaleBaseChangeCompForgetIso.inv.app U).left ≫
            ((closedPointBaseChange R 𝔪).map f).left =
            pullback.map _ _ _ _ f.left (𝟙 (specScheme (R ⧸ 𝔪))) (𝟙 (specScheme R))
              (by simp) (by simp) ≫
            ((closedPointHom R 𝔪).smallEtaleBaseChangeCompForgetIso.inv.app V).left :=
          congrArg Over.Hom.left
            (((closedPointHom R 𝔪).smallEtaleBaseChangeCompForgetIso.inv.naturality f).symm)
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hnat).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (by
            apply pullback.hom_ext
            · exact (Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
                  ((Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ f.left) (pullback.lift_fst _ _ _)).trans
                      (pullback.lift_fst _ _ _).symm)))
            · exact (Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
                  ((Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ 𝟙 _) (pullback.lift_snd _ _ _)).trans
                      ((Category.comp_id _).trans (pullback.lift_snd _ _ _).symm))))))))
      rw [← hfm]
      exact (shSitePoint (R ⧸ 𝔪) Ω).toPresheafFiber_w ((closedPointBaseChange R 𝔪).map f)
        (closedPointFiberMap R 𝔪 Ω U u) G.obj)

private lemma closedPointStalkHom_toPresheafFiber (R : Type u) [CommRing R] (𝔪 : Ideal R)
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω] [Algebra (R ⧸ 𝔪) Ω]
    [IsScalarTower R (R ⧸ 𝔪) Ω] (G : EtSh (R ⧸ 𝔪))
    (U : (specScheme R).Etale) (u : (shSitePoint R Ω).fiber.obj U)
    (s : ((closedPointPushforward R 𝔪).obj G).obj.obj (op U)) :
    (closedPointStalkHom R 𝔪 Ω G).hom
      (((shSitePoint R Ω).toPresheafFiber U u ((closedPointPushforward R 𝔪).obj G).obj).hom s) =
      (shSitePoint (R ⧸ 𝔪) Ω).toPresheafFiber ((closedPointBaseChange R 𝔪).obj U)
        (closedPointFiberMap R 𝔪 Ω U u) G.obj s :=
  ConcreteCategory.congr_hom ((shSitePoint R Ω).toPresheafFiber_presheafFiberDesc
    (P := ((closedPointPushforward R 𝔪).obj G).obj) _ _ U u) s

private lemma injective_closedPointStalkHom (R : Type u) [CommRing R] (𝔪 : Ideal R) [𝔪.IsMaximal]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω] [Algebra (R ⧸ 𝔪) Ω]
    [IsScalarTower R (R ⧸ 𝔪) Ω] (G : EtSh (R ⧸ 𝔪)) :
    Function.Injective (closedPointStalkHom R 𝔪 Ω G).hom := by
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  refine (injective_iff_map_eq_zero _).mpr fun germ hgerm ↦ ?_
  let ΦR := shSitePoint R Ω; let Φk := shSitePoint (R ⧸ 𝔪) Ω
  obtain ⟨U, u, s, rfl⟩ := ΦR.toPresheafFiber_jointly_surjective
    (P := ((closedPointPushforward R 𝔪).obj G).obj) germ
  obtain ⟨N, i, _, hiU, hiu⟩ := exists_affineChartNbhd R Ω U u
  let A := N.obj.left; let B : Type u := (R ⧸ 𝔪) ⊗[R] A
  have _ : Module.Finite (R ⧸ 𝔪) B := Algebra.FormallyUnramified.finite_of_free (R ⧸ 𝔪) B
  have _ : IsArtinianRing B := IsArtinianRing.of_finite (R ⧸ 𝔪) B
  let pB : B →ₐ[R] Ω := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R (R ⧸ 𝔪) Ω) N.point
    (fun _ _ ↦ Commute.all _ _)
  let qB : Ideal B := RingHom.ker pB.toRingHom
  have _ : qB.IsPrime := RingHom.ker_isPrime pB.toRingHom
  obtain ⟨eB, heB_not, -, heB_all⟩ := IsArtinianRing.exists_notMem_forall_mem_of_ne qB
  have hsurj : Function.Surjective
      (Algebra.TensorProduct.includeRight (R := R) (A := R ⧸ 𝔪) (B := A)) := fun b ↦ by
    induction b using TensorProduct.inductionOn with
    | tmul k a =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective k
      refine ⟨r • a, ?_⟩
      calc (1 : R ⧸ 𝔪) ⊗ₜ[R] (r • a)
          = (r • (1 : R ⧸ 𝔪)) ⊗ₜ[R] a := (TensorProduct.smul_tmul r _ _).symm
        _ = (Ideal.Quotient.mk 𝔪 r) ⊗ₜ[R] a := by rw [Algebra.smul_def, mul_one]; rfl
    | add _ _ hx hy =>
      obtain ⟨ax, hax⟩ := hx; obtain ⟨ay, hay⟩ := hy; exact ⟨ax + ay, by rw [map_add, hax, hay]⟩
  obtain ⟨a, ha_eq⟩ := hsurj eB
  have hpa : N.point a ≠ 0 := fun h0 ↦ heB_not (by
    rw [← ha_eq, RingHom.mem_ker]
    change Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R (R ⧸ 𝔪) Ω) N.point _
      (1 ⊗ₜ[R] a) = 0
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; exact h0)
  let Aa := Localization.Away a
  let UAa : (specScheme R).Etale := MorphismProperty.Over.mk _ (specHom (algebraMap R Aa))
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.comp R A Aa)))
  let fAaU : UAa ⟶ U := MorphismProperty.Over.homMk (specHom (algebraMap A Aa) ≫ i)
    ((Category.assoc _ i U.hom).trans ((congrArg (specHom (algebraMap A Aa) ≫ ·) hiU).trans
      ((specHom_comp _ _).trans (specHom_eq fun r ↦
        (IsScalarTower.algebraMap_apply R A Aa r).symm))))
  let pAa : Aa →+* Ω :=
    IsLocalization.Away.lift a (g := N.point.toRingHom) (isUnit_iff_ne_zero.mpr hpa)
  let uAa : ΦR.fiber.obj UAa := Over.homMk (specHom pAa) ((specHom_comp _ _).trans
    (specHom_eq fun r ↦ by
      change pAa (algebraMap R Aa r) = algebraMap R Ω r
      dsimp only [pAa]; rw [IsScalarTower.algebraMap_apply R A Aa r, IsLocalization.Away.lift_eq]
      exact N.point.commutes r))
  have hfAa : ΦR.fiber.map fAaU uAa = u := Over.OverMorphism.ext (by
    change specHom pAa ≫ specHom (algebraMap A Aa) ≫ i = u.left
    rw [← Category.assoc, ← hiu]; congr 1
    exact (specHom_comp _ _).trans (specHom_eq fun x ↦ IsLocalization.lift_eq _ x))
  have hsub_fib : Subsingleton ((closedPointBaseChange R 𝔪).obj UAa).left := by
    let ePB : ((closedPointBaseChange R 𝔪).obj UAa).left ≅ specScheme (Aa ⊗[R] (R ⧸ 𝔪)) :=
      ((Over.forget _).mapIso ((closedPointHom R 𝔪).smallEtaleBaseChangeCompForgetIso.app UAa)) ≪≫
        pullbackSpecIso R Aa (R ⧸ 𝔪)
    refine ePB.schemeIsoToHomeo.toEquiv.subsingleton_congr.mpr ⟨fun z₁ z₂ ↦ ?_⟩
    have hsurjAa : Function.Surjective
        (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := Aa) (B := R ⧸ 𝔪)) := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul y k =>
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective k
        refine ⟨algebraMap R Aa r * y, ?_⟩
        have hsmul : algebraMap R Aa r * y = r • y := (Algebra.smul_def r y).symm
        calc (algebraMap R Aa r * y) ⊗ₜ[R] (1 : R ⧸ 𝔪)
            = (r • y) ⊗ₜ[R] (1 : R ⧸ 𝔪) := by rw [hsmul]
          _ = y ⊗ₜ[R] (r • (1 : R ⧸ 𝔪)) := TensorProduct.smul_tmul (R := R) r y (1 : R ⧸ 𝔪)
          _ = y ⊗ₜ[R] Ideal.Quotient.mk 𝔪 r := by rw [Algebra.smul_def, mul_one]; rfl
      | add _ _ hx hy =>
        obtain ⟨ax, hax⟩ := hx; obtain ⟨ay, hay⟩ := hy; exact ⟨ax + ay, by rw [map_add, hax, hay]⟩
    apply PrimeSpectrum.comap_injective_of_surjective _ hsurjAa
    apply PrimeSpectrum.localization_comap_injective Aa (Submonoid.powers a)
    let sw : B →+* Aa ⊗[R] (R ⧸ 𝔪) := (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A Aa)
      (AlgHom.id R (R ⧸ 𝔪))).toRingHom.comp (Algebra.TensorProduct.comm R (R ⧸ 𝔪) A).toRingHom
    have hcom_eq (z : PrimeSpectrum (Aa ⊗[R] (R ⧸ 𝔪))) :
        PrimeSpectrum.comap (algebraMap A Aa)
          (PrimeSpectrum.comap
            (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := Aa) (B := R ⧸ 𝔪)).toRingHom
            z) =
        PrimeSpectrum.comap (Algebra.TensorProduct.includeRight (R := R) (A := R ⧸ 𝔪)
          (B := A)).toRingHom (PrimeSpectrum.comap sw z) := by ext; rfl
    rw [hcom_eq z₁, hcom_eq z₂]; congr 1
    have hqz (z : PrimeSpectrum (Aa ⊗[R] (R ⧸ 𝔪))) : (PrimeSpectrum.comap sw z).asIdeal = qB := by
      by_contra hne
      have hunit : IsUnit (sw eB) := by
        rw [show sw eB = (algebraMap A Aa a) ⊗ₜ[R] (1 : R ⧸ 𝔪) by rw [← ha_eq]; rfl]
        exact (IsLocalization.Away.algebraMap_isUnit a).map
          (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := Aa) (B := R ⧸ 𝔪)).toRingHom
      exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (heB_all _ (PrimeSpectrum.isPrime _) hne)
        hunit)
    exact PrimeSpectrum.ext ((hqz z₁).trans (hqz z₂).symm)
  let sAa := (((closedPointPushforward R 𝔪).obj G).obj.map fAaU.op).hom s
  have hgermAa : (Φk.toPresheafFiber ((closedPointBaseChange R 𝔪).obj UAa)
      (closedPointFiberMap R 𝔪 Ω UAa uAa) G.obj).hom sAa = 0 := by
    have hw := ConcreteCategory.congr_hom
      (ΦR.toPresheafFiber_w (P := ((closedPointPushforward R 𝔪).obj G).obj) fAaU uAa) s
    simp only [ConcreteCategory.comp_apply] at hw; rw [hfAa] at hw
    exact (closedPointStalkHom_toPresheafFiber R 𝔪 Ω G UAa uAa sAa).symm.trans
      ((congrArg (closedPointStalkHom R 𝔪 Ω G).hom hw).trans hgerm)
  rw [← map_zero (Φk.toPresheafFiber ((closedPointBaseChange R 𝔪).obj UAa)
    (closedPointFiberMap R 𝔪 Ω UAa uAa) G.obj).hom] at hgermAa
  obtain ⟨V, fV, wV, -, hfV⟩ := (Φk.toPresheafFiber_eq_iff' _ _ _ _).mp hgermAa
  have hcov : Sieve.ofArrows (fun _ : PUnit.{u + 1} ↦ V) (fun _ ↦ fV) ∈
      (specScheme (R ⧸ 𝔪)).smallEtaleTopology ((closedPointBaseChange R 𝔪).obj UAa) := by
    rw [ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    exact fun z ↦ Set.mem_iUnion.mpr
      ⟨PUnit.unit, wV.left (IsLocalRing.closedPoint Ω), Subsingleton.elim _ z⟩
  have hsAa_zero : sAa = 0 := sheaf_eq_zero_of_cover_zero G hcov sAa
    fun _ _ ⟨_, hW, _, ⟨_⟩, hcomp⟩ ↦ by
      rw [← hcomp, op_comp, G.obj.map_comp]
      change (G.obj.map hW.op).hom ((G.obj.map fV.op).hom sAa) = 0
      rw [show (G.obj.map fV.op).hom sAa = 0 from hfV.trans (map_zero _), map_zero]
  have hw := ConcreteCategory.congr_hom
    (ΦR.toPresheafFiber_w (P := ((closedPointPushforward R 𝔪).obj G).obj) fAaU uAa) s
  simp only [ConcreteCategory.comp_apply] at hw
  rw [hfAa] at hw; exact hw.symm.trans ((congrArg _ hsAa_zero).trans (map_zero _))

private lemma isIso_stalk_constIntToClosedPoint (R : Type u) [CommRing R] (𝔪 : Ideal R)
    [𝔪.IsMaximal] (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω] [Algebra (R ⧸ 𝔪) Ω]
    [IsScalarTower R (R ⧸ 𝔪) Ω] :
    IsIso (((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).map
      (constIntToClosedPoint R 𝔪)) := by
  let ΦR := shSitePoint R Ω; let Φk := shSitePoint (R ⧸ 𝔪) Ω
  let eZ := ΦR.sheafFiberConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))
  let eZk := Φk.sheafFiberConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))
  let st := closedPointStalkHom R 𝔪 Ω (constInt (R ⧸ 𝔪))
  have hcomp_id : eZ.inv ≫ (ΦR.sheafFiber (A := AddCommGrpCat.{u})).map
      (constIntToClosedPoint R 𝔪) ≫ st ≫ eZk.hom = 𝟙 (AddCommGrpCat.of (ULift.{u} ℤ)) := by
    apply AddCommGrpCat.hom_ext; refine AddMonoidHom.ext fun n ↦ ?_
    rw [show n = n.down • (⟨1⟩ : ULift.{u} ℤ) by ext; simp, map_zsmul]
    change n.down • _ = n.down • (⟨1⟩ : ULift.{u} ℤ); congr 1
    let u₀ : ΦR.fiber.obj (etaleId (specScheme R)) :=
      Over.homMk (specHom (algebraMap R Ω)) (Category.comp_id _)
    let x0 : ((closedPointPushforward R 𝔪).obj (constInt (R ⧸ 𝔪))).obj.obj
        (op (etaleId (specScheme R))) :=
      ((toSheafify (specScheme (R ⧸ 𝔪)).smallEtaleTopology
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app
          (op ((closedPointBaseChange R 𝔪).obj (etaleId (specScheme R))))).hom ⟨1⟩
    have hst := constIntHomOfSection_stalk_apply
      (F := (closedPointPushforward R 𝔪).obj (constInt (R ⧸ 𝔪))) x0 ΦR u₀
    change eZk.hom.hom (st.hom (((ΦR.sheafFiber (A := AddCommGrpCat.{u})).map
      (constIntHomOfSection x0)).hom (eZ.inv.hom ⟨1⟩))) = ⟨1⟩
    rw [hst]
    exact (congrArg eZk.hom.hom (closedPointStalkHom_toPresheafFiber R 𝔪 Ω (constInt (R ⧸ 𝔪))
      (etaleId (specScheme R)) u₀ x0)).trans (ConcreteCategory.congr_hom
      (Φk.toSheafify_toPresheafFiber_sheafFiberConstantSheafIso_hom (AddCommGrpCat.of (ULift.{u} ℤ))
        ((closedPointBaseChange R 𝔪).obj (etaleId (specScheme R)))
        (closedPointFiberMap R 𝔪 Ω (etaleId (specScheme R)) u₀)) ⟨1⟩)
  have hsurj_st : Function.Surjective st.hom := fun y ↦
    ⟨((ΦR.sheafFiber (A := AddCommGrpCat.{u})).map (constIntToClosedPoint R 𝔪)).hom
      (eZ.inv.hom (eZk.hom.hom y)),
      (ConcreteCategory.bijective_of_isIso eZk.hom).1 (ConcreteCategory.congr_hom hcomp_id
        (eZk.hom.hom y))⟩
  have : IsIso st :=
    (AddEquiv.ofBijective st.hom
      ⟨injective_closedPointStalkHom R 𝔪 Ω _, hsurj_st⟩).toAddCommGrpIso.isIso_hom
  have : IsIso (eZ.inv ≫ (ΦR.sheafFiber (A := AddCommGrpCat.{u})).map
      (constIntToClosedPoint R 𝔪) ≫ st ≫ eZk.hom) := hcomp_id ▸ inferInstance
  have : IsIso ((ΦR.sheafFiber (A := AddCommGrpCat.{u})).map (constIntToClosedPoint R 𝔪) ≫
      st ≫ eZk.hom) := IsIso.of_isIso_comp_left eZ.inv _
  exact IsIso.of_isIso_comp_right _ (st ≫ eZk.hom)

private lemma ker_algebraMap_ptSepClos (R : Type u) [CommRing R] (x : PrimeSpectrum R) :
    RingHom.ker (algebraMap R (ptSepClos R x)) = x.asIdeal := by
  have _ := isScalarTower_ptSepClos R x
  ext r
  rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply R (Localization.AtPrime x.asIdeal)
      (ptSepClos R x), IsScalarTower.algebraMap_apply (Localization.AtPrime x.asIdeal)
      (ptKappa R x) (ptSepClos R x), map_eq_zero]
  exact (IsLocalRing.residue_eq_zero_iff _).trans
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ x.asIdeal r)

/-- The canonical map `ℤ_{Spec R} ⟶ i_{𝔪,*} ℤ_{Spec (R ⧸ 𝔪)}` is an epimorphism for maximal
ideals `𝔪`. -/
lemma epi_constIntToClosedPoint (R : Type u) [CommRing R] (𝔪 : Ideal R) [𝔪.IsMaximal] :
    Epi (constIntToClosedPoint R 𝔪) := by
  have hC : Limits.IsZero (cokernel (constIntToClosedPoint R 𝔪)) :=
    isZero_of_forall_ptGeomHom fun x ↦ by
      let fib := (shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})
      have : Epi (fib.map (constIntToClosedPoint R 𝔪)) := by
        by_cases hle : 𝔪 ≤ RingHom.ker (algebraMap R (ptSepClos R x))
        · let _ : Algebra (R ⧸ 𝔪) (ptSepClos R x) := (Ideal.Quotient.lift 𝔪
            (algebraMap R (ptSepClos R x)) fun _ hr ↦ hle hr).toAlgebra
          have _ : IsScalarTower R (R ⧸ 𝔪) (ptSepClos R x) :=
            IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
          have : IsIso (fib.map (constIntToClosedPoint R 𝔪)) :=
            isIso_stalk_constIntToClosedPoint R 𝔪 (ptSepClos R x)
          infer_instance
        · exact ⟨fun _ _ _ ↦ (isZero_stalk_closedPointPushforward_of_ne R 𝔪 (constInt (R ⧸ 𝔪))
            (ptSepClos R x) hle).eq_of_src _ _⟩
      exact AddCommGrpCat.isZero_iff_subsingleton.mp ((Limits.isZero_zero _).of_iso
        ((PreservesCokernel.iso fib _).trans
          (cokernel.ofEpi (fib.map (constIntToClosedPoint R 𝔪)))))
  exact Preadditive.epi_of_cokernel_zero (hC.eq_of_tgt _ _)

/-- For any height-one prime `v` of a Dedekind domain `R`, there exist a local uniformizer `π` at
`v` and a Zariski cover `D(t) ∪ D(a) = Spec R` with `v ∈ D(t)`, `v ∉ D(a)`, and `π` invertible on
`D(t · a)` and at all primes of `D(t) \ {v}`. -/
lemma exists_localUniformizer_cover (R : Type u) [CommRing R] [IsDedekindDomain R]
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    ∃ (π t a : R), π ≠ 0 ∧ Irreducible (algebraMap R (Localization.AtPrime v.asIdeal) π) ∧
      a ∈ v.asIdeal ∧ t ∉ v.asIdeal ∧ (∃ b : R, b * t + a = 1) ∧
      IsUnit (algebraMap R (Localization.Away (t * a)) π) ∧
      (∀ P : PrimeSpectrum R, P.asIdeal ≠ v.asIdeal → t ∉ P.asIdeal → π ∉ P.asIdeal) := by
  classical
  have _ : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime v.asIdeal)
  obtain ⟨π, s, rfl⟩ := IsLocalization.exists_mk'_eq v.asIdeal.primeCompl ϖ
  have hπ_irr : Irreducible (algebraMap R (Localization.AtPrime v.asIdeal) π) := by
    rw [← IsLocalization.mk'_spec (Localization.AtPrime v.asIdeal) π s]
    exact (associated_mul_unit_right _ _
      (IsLocalization.map_units (Localization.AtPrime v.asIdeal) s)).irreducible hϖ
  have hπ0 : π ≠ 0 := fun h0 ↦ hπ_irr.ne_zero (by rw [h0, map_zero])
  have hspan0 : Ideal.span ({π} : Set R) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hπ0
  let others := (UniqueFactorizationMonoid.normalizedFactors
    (Ideal.span ({π} : Set R))).toFinset.filter (fun w ↦ w ≠ v.asIdeal)
  have hpick : ∀ w : others, ∃ c : R, c ∈ w.1 ∧ c ∉ v.asIdeal := fun ⟨w, hw⟩ ↦ by
    have hw_mem := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hw).1
    have hw_max := (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor
      w hw_mem)).isMaximal
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor w hw_mem).ne_zero
    by_contra hle; push Not at hle
    exact (Finset.mem_filter.mp hw).2 (hw_max.eq_of_le v.isPrime.ne_top hle)
  choose cf hcf_in hcf_not using hpick
  let t : R := ∏ w : others, cf w
  have ht_not : t ∉ v.asIdeal := fun ht ↦ by
    obtain ⟨w, -, hw⟩ := v.isPrime.prod_mem_iff.mp ht; exact hcf_not w hw
  have htop : Ideal.span ({t} : Set R) ⊔ v.asIdeal = ⊤ := sup_comm v.asIdeal _ ▸ by
    by_contra hne
    have hle : Ideal.span ({t} : Set R) ≤ v.asIdeal :=
      v.isMaximal.eq_of_le hne le_sup_left ▸ le_sup_right
    exact ht_not (hle (Ideal.subset_span (Set.mem_singleton t)))
  obtain ⟨x, hx, a, ha, hxa⟩ := Submodule.mem_sup.mp (htop.symm ▸ Submodule.mem_top : (1 : R) ∈ _)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  have hother_t (P : Ideal R) (hP : P.IsPrime) (hne : P ≠ v.asIdeal) (hπP : π ∈ P) : t ∈ P := by
    have hP_irr :=
      (Ideal.prime_of_isPrime (fun h0 ↦ hπ0 (Ideal.mem_bot.mp (h0 ▸ hπP))) hP).irreducible
    obtain ⟨q, hq_fac, hq_ass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      hspan0 hP_irr (Ideal.dvd_iff_le.mpr (P.span_singleton_le_iff_mem.mpr hπP))
    exact P.mem_of_dvd (Finset.dvd_prod_of_mem cf (Finset.mem_univ _)) (hcf_in ⟨P,
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        ((associated_iff_eq.mp hq_ass) ▸ hq_fac), hne⟩⟩)
  refine ⟨π, t, a, hπ0, hπ_irr, ha, ht_not, ⟨b, hxa⟩, ?_,
    fun P hne htP hπP ↦ htP (hother_t P.asIdeal P.isPrime hne hπP)⟩
  rw [← Ideal.span_singleton_eq_top]; by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  let P := M.comap (algebraMap R (Localization.Away (t * a)))
  have hta_not : t * a ∉ P := fun hmem ↦
    hM.ne_top (Ideal.eq_top_of_isUnit_mem M hmem (IsLocalization.Away.algebraMap_isUnit (t * a)))
  exact hta_not (P.mul_mem_right a (hother_t P (Ideal.IsPrime.comap _)
    (fun heq ↦ hta_not (P.mul_mem_left t (heq ▸ ha))) (M.span_singleton_le_iff_mem.mp hle)))

/-- The étale divisor sheaf `∐_{v : HeightOneSpectrum R} i_{v*} ℤ` on `(Spec R)_ét`. -/
@[expose] def etaleDivisorSheaf (R : Type u) [CommRing R] : EtSh R :=
  let _ : HasColimitsOfShape (Discrete (IsDedekindDomain.HeightOneSpectrum R)) (EtSh R) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  ∐ (fun v : IsDedekindDomain.HeightOneSpectrum R ↦
    (closedPointPushforward R v.asIdeal).obj (constInt (R ⧸ v.asIdeal)))

private lemma cokernel_genericUnitSec_eq_zero_of_isUnit {R K : Type u} [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {W : (specScheme R).Etale} {π : R} (hπ0 : π ≠ 0)
    (hW : IsUnit (W.hom.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom π))) :
    ((cokernel.π (gmToGenericPushGm R K)).hom.app (op W)).hom
      (genericUnitSec W (Units.mk0 (algebraMap R K π)
        (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R K)]; exact hπ0))) = 0 := by
  have heq : ((gmToGenericPushGm R K).hom.app (op W)).hom (Additive.ofMul hW.unit) =
      genericUnitSec W (Units.mk0 (algebraMap R K π)
        (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R K)]; exact hπ0)) := by
    apply Additive.toMul.injective; apply Units.ext
    change (genericBaseChangeProj R K W).appTop.hom (W.hom.appTop.hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom π)) =
      (((genericBaseChange R K).obj W).hom.appTop.hom)
        ((Scheme.ΓSpecIso (.of K)).inv.hom (algebraMap R K π))
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R K))) π
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
      genericBaseChangeProj_w, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    exact congrArg (((genericBaseChange R K).obj W).hom.appTop.hom) hnat.symm
  rw [← heq]
  exact ConcreteCategory.congr_hom
    (show (gmToGenericPushGm R K ≫ cokernel.π (gmToGenericPushGm R K)).hom.app (op W) = 0 by
      rw [cokernel.condition]; rfl) (Additive.ofMul hW.unit)

private lemma exists_away_factor {R : Type u} [CommRing R] (r : R) (W : (specScheme R).Etale)
    (hW : IsUnit (W.hom.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r))) :
    ∃ g : W ⟶ awayEtale r, g ≫ (isTerminalEtaleId (specScheme R)).from (awayEtale r) =
      (isTerminalEtaleId (specScheme R)).from W := by
  let φr : CommRingCat.of (Localization.Away r) ⟶ Γ(W.left, ⊤) := CommRingCat.ofHom
    (IsLocalization.Away.lift r (g := W.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom) hW)
  let g : W.left ⟶ (awayEtale r).left :=
    ΓSpec.adjunction.homEquiv W.left (op (.of (Localization.Away r))) φr.op
  refine ⟨MorphismProperty.Over.homMk g
    ((ΓSpec.adjunction.homEquiv W.left (op (.of R))).symm.injective ?_),
    (isTerminalEtaleId _).hom_ext _ _⟩
  have hL : (Scheme.ΓSpecIso (.of R)).inv ≫ (g ≫ (awayEtale r).hom).appTop =
      (Scheme.ΓSpecIso (.of R)).inv ≫ W.hom.appTop := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]
    have hnat := (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).symm
    have hg := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φr
    calc ((Scheme.ΓSpecIso (.of R)).inv ≫ (awayEtale r).hom.appTop) ≫ g.appTop
        = (CommRingCat.ofHom (algebraMap R (Localization.Away r)) ≫
            (Scheme.ΓSpecIso (.of (Localization.Away r))).inv) ≫ g.appTop :=
          congrArg (· ≫ g.appTop) hnat
      _ = CommRingCat.ofHom (algebraMap R (Localization.Away r)) ≫ φr :=
          (Category.assoc _ _ _).trans (congrArg _ hg)
      _ = (Scheme.ΓSpecIso (.of R)).inv ≫ W.hom.appTop :=
          CommRingCat.hom_ext (RingHom.ext fun x ↦ IsLocalization.lift_eq _ x)
  rw [ΓSpec.adjunction_homEquiv_symm_apply, ΓSpec.adjunction_homEquiv_symm_apply]
  exact congrArg Quiver.Hom.op hL

/-- Gluing a global section of `coker(𝔾_m ⟶ j_* 𝔾_{m,K})` supported on `D(t)` with value `π` on
`D(t)` and `0` on `D(a)` when `D(t) ∪ D(a) = Spec R` and `π` is invertible on `D(t · a)`. -/
lemma exists_glued_div_section (R : Type u) [CommRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {π t a : R} (hπ0 : π ≠ 0) (hba : ∃ b : R, b * t + a = 1)
    (hπu : IsUnit (algebraMap R (Localization.Away (t * a)) π)) :
    ∃ (δ : (cokernel (gmToGenericPushGm R K)).obj.obj (op (etaleId (specScheme R)))),
      (∀ (W : (specScheme R).Etale),
        IsUnit (W.hom.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom t)) →
        ((cokernel (gmToGenericPushGm R K)).obj.map ((isTerminalEtaleId _).from W).op).hom δ =
          ((cokernel.π (gmToGenericPushGm R K)).hom.app (op W)).hom
            (genericUnitSec W (Units.mk0 (algebraMap R K π)
              (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R K)]; exact hπ0)))) ∧
      (∀ (W : (specScheme R).Etale),
        IsUnit (W.hom.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom a)) →
        ((cokernel (gmToGenericPushGm R K)).obj.map
          ((isTerminalEtaleId _).from W).op).hom δ = 0) := by
  let Q := cokernel (gmToGenericPushGm R K)
  let πK : Kˣ := Units.mk0 (algebraMap R K π)
    (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R K)]; exact hπ0)
  let covObj : Bool → (specScheme R).Etale := fun b ↦ if b then awayEtale t else awayEtale a
  let covMap : ∀ b : Bool, covObj b ⟶ etaleId (specScheme R) :=
    fun b ↦ (isTerminalEtaleId _).from (covObj b)
  let S := Sieve.ofArrows covObj covMap
  have hcov : S ∈ (specScheme R).smallEtaleTopology (etaleId (specScheme R)) := by
    rw [ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    intro x; obtain ⟨b, hba_eq⟩ := hba
    by_cases htx : t ∈ x.asIdeal
    · refine Set.mem_iUnion.mpr ⟨false, ?_⟩
      change x ∈ Set.range ((isTerminalEtaleId (specScheme R)).from (awayEtale a)).left
      rw [from_isTerminalEtaleId_left]
      change x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away a)))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]
      exact fun ha' ↦ x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
        (hba_eq ▸ x.asIdeal.add_mem (x.asIdeal.mul_mem_left b htx) ha') isUnit_one)
    · refine Set.mem_iUnion.mpr ⟨true, ?_⟩
      change x ∈ Set.range ((isTerminalEtaleId (specScheme R)).from (awayEtale t)).left
      rw [from_isTerminalEtaleId_left]
      change x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away t)))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away t) t]; exact htx
  have hunit_of_fac (W : (specScheme R).Etale) (r : R) (f : W.left ⟶ (awayEtale r).left)
      (hf : f ≫ (awayEtale r).hom = W.hom) :
      IsUnit (W.hom.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)) := by
    rw [← hf, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    exact (awayEtale_isUnit r).map f.appTop.hom
  have hzero_both (W : (specScheme R).Etale)
      (hWt : IsUnit (W.hom.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom t)))
      (hWa : IsUnit (W.hom.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom a))) :
      ((cokernel.π (gmToGenericPushGm R K)).hom.app (op W)).hom (genericUnitSec W πK) = 0 := by
    let φR : R →+* Γ(W.left, ⊤) := W.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
    let liftTA := IsLocalization.Away.lift (S := Localization.Away (t * a)) (t * a) (g := φR)
      (by rw [map_mul]; exact hWt.mul hWa)
    have hπ_eq : liftTA (algebraMap R (Localization.Away (t * a)) π) = φR π :=
      IsLocalization.Away.lift_eq (S := Localization.Away (t * a)) (t * a) (g := φR)
        (by rw [map_mul]; exact hWt.mul hWa) π
    exact cokernel_genericUnitSec_eq_zero_of_isUnit hπ0 (hπ_eq ▸ hπu.map liftTA)
  let secFam : ∀ ⦃W : (specScheme R).Etale⦄ (f : W ⟶ etaleId (specScheme R)),
      S f → Q.obj.obj (op W) := fun W _ _ ↦ by
    classical
    exact if IsUnit (W.hom.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom t))
      then ((cokernel.π (gmToGenericPushGm R K)).hom.app (op W)).hom (genericUnitSec W πK) else 0
  have hcomp : ∀ ⦃W₁ W₂ Z : (specScheme R).Etale⦄ (g₁ : Z ⟶ W₁) (g₂ : Z ⟶ W₂)
      (f₁ : W₁ ⟶ etaleId (specScheme R)) (f₂ : W₂ ⟶ etaleId (specScheme R))
      (hf₁ : S f₁) (hf₂ : S f₂), g₁ ≫ f₁ = g₂ ≫ f₂ →
      (Q.obj.map g₁.op).hom (secFam f₁ hf₁) = (Q.obj.map g₂.op).hom (secFam f₂ hf₂) := by
    intro W₁ W₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ _; classical
    have hpull (W : (specScheme R).Etale) (g : Z ⟶ W) (hf : S ((isTerminalEtaleId _).from W)) :
        (Q.obj.map g.op).hom (secFam ((isTerminalEtaleId _).from W) hf) =
          if IsUnit (Z.hom.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom t))
          then ((cokernel.π (gmToGenericPushGm R K)).hom.app (op Z)).hom (genericUnitSec Z πK)
          else 0 := by
      have hnat_sec := (ConcreteCategory.congr_hom
        ((cokernel.π (gmToGenericPushGm R K)).hom.naturality g.op) (genericUnitSec W πK)).symm.trans
        (congrArg ((cokernel.π (gmToGenericPushGm R K)).hom.app (op Z)).hom
          (genericUnitSec_natural g πK))
      have hmapu (r : R) (hr : IsUnit (W.hom.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r))) :
          IsUnit (Z.hom.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)) := by
        rw [← MorphismProperty.Over.w g, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
          RingHom.comp_apply]; exact hr.map g.left.appTop.hom
      dsimp only [secFam]; split_ifs with hW hZ hZ'
      · exact hnat_sec
      · exact absurd (hmapu t hW) hZ
      · rcases hf with ⟨_, hWcov, _, ⟨b⟩, _⟩
        cases b
        · rw [map_zero]
          exact (hzero_both Z hZ' (hmapu a (hunit_of_fac W a hWcov.left
            (MorphismProperty.Over.w hWcov)))).symm
        · exact absurd (hunit_of_fac W t hWcov.left (MorphismProperty.Over.w hWcov)) hW
      · exact map_zero _
    have hf1_eq := (isTerminalEtaleId (specScheme R)).hom_ext f₁ ((isTerminalEtaleId _).from W₁)
    have hf2_eq := (isTerminalEtaleId (specScheme R)).hom_ext f₂ ((isTerminalEtaleId _).from W₂)
    subst hf1_eq; subst hf2_eq; exact (hpull W₁ g₁ hf₁).trans (hpull W₂ g₂ hf₂).symm
  obtain ⟨δ, hδ⟩ := exists_sheaf_glue_addCommGrp Q hcov secFam hcomp
  refine ⟨δ, fun W hWt ↦ ?_, fun W hWa ↦ ?_⟩
  · obtain ⟨g, hg⟩ := exists_away_factor t W hWt
    simpa [secFam, hWt] using
      hδ ((isTerminalEtaleId _).from W) ⟨awayEtale t, g, covMap true, ⟨true⟩, hg⟩
  · obtain ⟨g, hg⟩ := exists_away_factor a W hWa
    have h1 := hδ ((isTerminalEtaleId _).from W) ⟨awayEtale a, g, covMap false, ⟨false⟩, hg⟩
    dsimp only [secFam] at h1; split_ifs at h1 with hWt
    · exact h1.trans (hzero_both W hWt hWa)
    · exact h1

/-- Component morphism `i_{v*} ℤ_{Spec (R ⧸ v)} ⟶ coker(𝔾_m ⟶ j_* 𝔾_{m,K})` at a height-one
prime `v` of a Dedekind domain `R`. -/
@[expose] def closedPointConstIntToDivQuot (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    (closedPointPushforward R v.asIdeal).obj (constInt (R ⧸ v.asIdeal)) ⟶
      cokernel (gmToGenericPushGm R K) :=
  let cov := exists_localUniformizer_cover R v
  let δ := (exists_glued_div_section R K cov.choose_spec.choose_spec.choose_spec.1
    cov.choose_spec.choose_spec.choose_spec.2.2.2.2.1
    cov.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1).choose
  let _ : v.asIdeal.IsMaximal := v.isMaximal
  have _ : Epi (constIntToClosedPoint R v.asIdeal) := epi_constIntToClosedPoint R v.asIdeal
  have hker : kernel.ι (constIntToClosedPoint R v.asIdeal) ≫ constIntHomOfSection δ = 0 := by
    apply eq_zero_of_forall_ptGeomHom; intro x
    let Φ := shSitePoint R (ptSepClos R x); let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
    rw [fib.map_comp]
    by_cases hxv : x.asIdeal = v.asIdeal
    · have hle : v.asIdeal ≤ RingHom.ker (algebraMap R (ptSepClos R x)) := by
        rw [ker_algebraMap_ptSepClos, hxv]
      let _ : Algebra (R ⧸ v.asIdeal) (ptSepClos R x) := (Ideal.Quotient.lift v.asIdeal
        (algebraMap R (ptSepClos R x)) fun _ hr ↦ hle hr).toAlgebra
      have _ : IsScalarTower R (R ⧸ v.asIdeal) (ptSepClos R x) :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : IsIso (fib.map (constIntToClosedPoint R v.asIdeal)) :=
        isIso_stalk_constIntToClosedPoint R v.asIdeal _
      have hι0 : fib.map (kernel.ι (constIntToClosedPoint R v.asIdeal)) = 0 := by
        rw [← cancel_mono (fib.map (constIntToClosedPoint R v.asIdeal)), zero_comp,
          ← fib.map_comp, kernel.condition, fib.map_zero]
      rw [hι0, zero_comp]
    · have hδ0 : fib.map (constIntHomOfSection δ) = 0 := by
        let eZ := Φ.sheafFiberConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))
        rw [← cancel_epi eZ.inv, comp_zero]; apply AddCommGrpCat.hom_ext
        refine AddMonoidHom.ext fun n ↦ ?_
        rw [show n = n.down • (⟨1⟩ : ULift.{u} ℤ) by ext; simp, map_zsmul]
        change n.down • ((fib.map (constIntHomOfSection δ)).hom (eZ.inv.hom ⟨1⟩)) = 0
        suffices h1 : ((fib.map (constIntHomOfSection δ)).hom (eZ.inv.hom ⟨1⟩)) = 0 by
          rw [h1, smul_zero]
        let u₀ : Φ.fiber.obj (etaleId (specScheme R)) :=
          Over.homMk (specHom (algebraMap R _)) (Category.comp_id _)
        rw [constIntHomOfSection_stalk_apply δ Φ u₀]
        let π := cov.choose; let t := cov.choose_spec.choose
        let a := cov.choose_spec.choose_spec.choose
        have hspec := cov.choose_spec.choose_spec.choose_spec
        have hδspec := (exists_glued_div_section R K hspec.1 hspec.2.2.2.2.1
          hspec.2.2.2.2.2.1).choose_spec
        by_cases hax : a ∈ x.asIdeal
        · obtain ⟨b, hba⟩ := hspec.2.2.2.2.1
          have htx : t ∉ x.asIdeal := fun ht ↦ x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
            (hba ▸ x.asIdeal.add_mem (x.asIdeal.mul_mem_left b ht) hax) isUnit_one)
          have htπu : IsUnit (algebraMap R (ptSepClos R x) (t * π)) :=
            isUnit_iff_ne_zero.mpr fun h0 ↦
            x.isPrime.mul_notMem htx (hspec.2.2.2.2.2.2 x hxv htx)
              (ker_algebraMap_ptSepClos R x ▸ RingHom.mem_ker.mpr h0)
          let W := awayEtale (t * π); let uW : Φ.fiber.obj W := awayFiberPt (t * π) htπu
          have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w ((isTerminalEtaleId _).from W)
            uW (cokernel (gmToGenericPushGm R K)).obj) δ
          simp only [ConcreteCategory.comp_apply] at hw
          rw [show Φ.fiber.map ((isTerminalEtaleId _).from W) uW = u₀ from
            Over.OverMorphism.ext (by
              change uW.left ≫ ((isTerminalEtaleId (specScheme R)).from W).left = u₀.left
              rw [from_isTerminalEtaleId_left]; exact Over.w uW)] at hw
          have htπW := awayEtale_isUnit (t * π); rw [map_mul, map_mul] at htπW
          have hδW : ((cokernel (gmToGenericPushGm R K)).obj.map
              ((isTerminalEtaleId _).from W).op).hom δ = 0 :=
            (hδspec.1 W (isUnit_of_mul_isUnit_left htπW)).trans
              (cokernel_genericUnitSec_eq_zero_of_isUnit hspec.1 (isUnit_of_mul_isUnit_right htπW))
          exact hw.symm.trans ((congrArg _ hδW).trans (map_zero _))
        · have hau : IsUnit (algebraMap R (ptSepClos R x) a) := isUnit_iff_ne_zero.mpr fun h0 ↦
            hax (ker_algebraMap_ptSepClos R x ▸ RingHom.mem_ker.mpr h0)
          let W := awayEtale a; let uW : Φ.fiber.obj W := awayFiberPt a hau
          have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w ((isTerminalEtaleId _).from W)
            uW (cokernel (gmToGenericPushGm R K)).obj) δ
          simp only [ConcreteCategory.comp_apply] at hw
          rw [show Φ.fiber.map ((isTerminalEtaleId _).from W) uW = u₀ from
            Over.OverMorphism.ext (by
              change uW.left ≫ ((isTerminalEtaleId (specScheme R)).from W).left = u₀.left
              rw [from_isTerminalEtaleId_left]; exact Over.w uW)] at hw
          exact hw.symm.trans ((congrArg _ (hδspec.2 W (awayEtale_isUnit a))).trans (map_zero _))
      rw [hδ0, comp_zero]
  (Abelian.epiIsCokernelOfKernel
    (KernelFork.ofι (kernel.ι (constIntToClosedPoint R v.asIdeal))
      (kernel.condition (constIntToClosedPoint R v.asIdeal)))
    (kernelIsKernel (constIntToClosedPoint R v.asIdeal))).desc
      (CokernelCofork.ofπ (constIntHomOfSection δ) hker)

/-- Comparison morphism `∐_v i_{v*} ℤ ⟶ cokernel (gmToGenericPushGm R K)`. -/
@[expose] def etaleDivisorComparison (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] :
    etaleDivisorSheaf R ⟶ cokernel (gmToGenericPushGm R K) :=
  let _ : HasColimitsOfShape (Discrete (IsDedekindDomain.HeightOneSpectrum R)) (EtSh R) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  Limits.Sigma.desc (closedPointConstIntToDivQuot R K)

private lemma dvr_unit_zpow_decomp {V : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V]
    {ϖ : V} (hϖ : Irreducible ϖ) (q : (FractionRing V)ˣ) :
    let ϖK : (FractionRing V)ˣ := Units.mk0 (algebraMap V (FractionRing V) ϖ)
      (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective V _)]; exact hϖ.ne_zero)
    ∃ (n : ℤ) (u : Vˣ),
      q * (ϖK ^ n)⁻¹ = Units.map (algebraMap V (FractionRing V)).toMonoidHom u := by
  intro ϖK
  obtain ⟨⟨a', b'⟩, hab'⟩ := IsLocalization.surj (nonZeroDivisors V) q.1
  have hb'0 : b'.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b'.2
  have ha'0 : a' ≠ 0 := fun h0 ↦ mul_ne_zero q.ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective V _)).mpr hb'0)
    (hab'.trans (by rw [h0, map_zero]))
  obtain ⟨k₁, u₁, ha'_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha'0 hϖ
  obtain ⟨k₂, u₂, hb'_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb'0 hϖ
  refine ⟨(k₁ : ℤ) - (k₂ : ℤ), u₁ * u₂⁻¹, Units.ext ?_⟩
  let n : ℤ := (k₁ : ℤ) - (k₂ : ℤ)
  change (q * (ϖK ^ n)⁻¹).1 = algebraMap V (FractionRing V) (u₁ * u₂⁻¹ : Vˣ).1
  apply mul_right_cancel₀ (b := (ϖK ^ n).1 * algebraMap V (FractionRing V) b'.1)
    (mul_ne_zero (ϖK ^ n).ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective V _)).mpr hb'0))
  have hqmul : (q * (ϖK ^ n)⁻¹).1 * ((ϖK ^ n).1 * algebraMap V (FractionRing V) b'.1) =
      algebraMap V (FractionRing V) a' := by
    calc (q * (ϖK ^ n)⁻¹).1 * ((ϖK ^ n).1 * algebraMap V (FractionRing V) b'.1)
        = (q.1 * ((ϖK ^ n)⁻¹.1 * (ϖK ^ n).1)) * algebraMap V (FractionRing V) b'.1 := by
            push_cast; ring
      _ = q.1 * algebraMap V (FractionRing V) b'.1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      _ = algebraMap V (FractionRing V) a' := hab'
  have hpow : (ϖK ^ n).1 * (algebraMap V (FractionRing V) ϖ) ^ k₂ =
      (algebraMap V (FractionRing V) ϖ) ^ k₁ := by
    have h1 : (ϖK ^ n).1 * (ϖK ^ (k₂ : ℤ)).1 = (ϖK ^ (k₁ : ℤ)).1 := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; dsimp only [n]; ring
    simpa [ϖK] using h1
  have hu2 : algebraMap V (FractionRing V) (u₁ * u₂⁻¹ : Vˣ).1 * algebraMap V (FractionRing V) u₂.1 =
      algebraMap V (FractionRing V) u₁.1 := by
    rw [← map_mul]; congr 1; exact congrArg Units.val (inv_mul_cancel_right u₁ u₂)
  rw [hqmul, ha'_eq, hb'_eq, map_mul, map_mul, map_pow, map_pow]
  calc algebraMap V (FractionRing V) u₁.1 * (algebraMap V (FractionRing V) ϖ) ^ k₁
      = (algebraMap V (FractionRing V) (u₁ * u₂⁻¹ : Vˣ).1 * algebraMap V (FractionRing V) u₂.1) *
        ((ϖK ^ n).1 * (algebraMap V (FractionRing V) ϖ) ^ k₂) := by rw [hu2, hpow]
    _ = algebraMap V (FractionRing V) (u₁ * u₂⁻¹ : Vˣ).1 * ((ϖK ^ n).1 *
        (algebraMap V (FractionRing V) u₂.1 * (algebraMap V (FractionRing V) ϖ) ^ k₂)) := by ring

private lemma dvr_zpow_eq_unit_imp_zero {V : Type u} [CommRing V] [IsDomain V]
    {ϖ : V} (hϖ : Irreducible ϖ) (n : ℤ) (u : Vˣ)
    (hu : algebraMap V (FractionRing V) u.1 =
      ((Units.mk0 (algebraMap V (FractionRing V) ϖ)
        (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective V _)]
            exact hϖ.ne_zero)) ^ n).1) :
    n = 0 := by
  let ϖK : (FractionRing V)ˣ := Units.mk0 (algebraMap V (FractionRing V) ϖ)
    (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective V _)]; exact hϖ.ne_zero)
  have hpow_zero (k : ℕ) (w : Vˣ) (hku : algebraMap V (FractionRing V) w.1 = (ϖK ^ (k : ℤ)).1) :
      k = 0 := by
    have heq : w.1 = ϖ ^ k := IsFractionRing.injective V _ (by rw [hku, map_pow]; simp [ϖK])
    by_contra hk0
    exact hϖ.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self ϖ hk0) (heq ▸ w.isUnit))
  cases n with
  | ofNat k => exact congrArg Int.ofNat (hpow_zero k u hu)
  | negSucc k =>
    have h1 := congrArg (fun z : (FractionRing V)ˣ ↦ (z⁻¹).1)
      (Units.ext (u := Units.map (algebraMap V (FractionRing V)).toMonoidHom u)
        (v := ϖK ^ Int.negSucc k) hu)
    rw [← map_inv, zpow_negSucc, inv_inv] at h1
    exact absurd (hpow_zero (k + 1) u⁻¹ (h1.trans (by rw [zpow_natCast]))) (Nat.succ_ne_zero k)

private lemma isIso_psi_of_dvr_stalk {R K : Type u} [CommRing R] [Field K]
    [Algebra R K] {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
    [IsDomain (shRing R Ω)] [IsDiscreteValuationRing (shRing R Ω)]
    (eR : Additive (shRing R Ω)ˣ ≃+
      ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj (gmEtaleSheaf (specScheme R)))
    (eK : Additive (FractionRing (shRing R Ω))ˣ ≃+
      ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj
        ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))))
    (hcompat : ∀ u : Additive (shRing R Ω)ˣ,
      (((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).map
        (gmToGenericPushGm R K)).hom (eR u) = eK (Additive.ofMul (Units.map
        (algebraMap (shRing R Ω) (FractionRing (shRing R Ω))).toMonoidHom u.toMul)))
    {ϖ : shRing R Ω} (hϖ : Irreducible ϖ)
    (ψ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
      ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj
        (cokernel (gmToGenericPushGm R K)))
    (hψ1 : ψ.hom ⟨1⟩ = (((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).map
      (cokernel.π (gmToGenericPushGm R K))).hom (eK (Additive.ofMul (Units.mk0
        (algebraMap (shRing R Ω) (FractionRing (shRing R Ω)) ϖ)
        (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hϖ.ne_zero))))) :
    IsIso ψ := by
  let fib := (shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})
  let ϖK : (FractionRing (shRing R Ω))ˣ := Units.mk0 (algebraMap (shRing R Ω) _ ϖ)
    (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hϖ.ne_zero)
  have hψn (n : ℤ) : ψ.hom ⟨n⟩ = (fib.map (cokernel.π (gmToGenericPushGm R K))).hom
      (eK (n • Additive.ofMul ϖK)) := by
    rw [show (⟨n⟩ : ULift.{u} ℤ) = n • (⟨1⟩ : ULift.{u} ℤ) from ULift.ext (by simp),
      map_zsmul, hψ1, ← map_zsmul, ← map_zsmul]
  have hψ_inj : Function.Injective ψ.hom := (injective_iff_map_eq_zero _).mpr fun n hn ↦ by
    rw [hψn n.down] at hn
    let SC := ShortComplex.mk (gmToGenericPushGm R K) (cokernel.π (gmToGenericPushGm R K))
      (cokernel.condition (gmToGenericPushGm R K))
    have hEx : (SC.map fib).Exact :=
      (SC.exact_of_g_is_cokernel (cokernelIsCokernel (gmToGenericPushGm R K))).map fib
    obtain ⟨wR, hwR⟩ := (ShortComplex.ab_exact_iff (SC.map fib)).mp hEx
      (eK (n.down • Additive.ofMul ϖK)) hn
    have h1 := hcompat (eR.symm wR); rw [eR.apply_symm_apply] at h1
    exact ULift.ext (dvr_zpow_eq_unit_imp_zero hϖ n.down (eR.symm wR).toMul
      (congrArg (fun z : Additive (FractionRing (shRing R Ω))ˣ ↦ z.toMul.1)
        (eK.injective (h1.symm.trans hwR))))
  have hψ_surj : Function.Surjective ψ.hom := fun y ↦ by
    have : Epi (fib.map (cokernel.π (gmToGenericPushGm R K))) := fib.map_epi _
    obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective
      (fib.map (cokernel.π (gmToGenericPushGm R K)))).mp inferInstance y
    obtain ⟨n, u, hnu⟩ := dvr_unit_zpow_decomp hϖ (eK.symm z).toMul
    refine ⟨⟨n⟩, (hψn n).trans ?_⟩
    have hdiff : z - eK (n • Additive.ofMul ϖK) =
        (fib.map (gmToGenericPushGm R K)).hom (eR (Additive.ofMul u)) := by
      rw [hcompat]; apply eK.symm.injective
      rw [map_sub, eK.symm_apply_apply, eK.symm_apply_apply]; exact Additive.toMul.injective hnu
    have hkill : (fib.map (cokernel.π (gmToGenericPushGm R K))).hom
        (z - eK (n • Additive.ofMul ϖK)) = 0 := by
      rw [hdiff]
      exact ConcreteCategory.congr_hom (show fib.map (gmToGenericPushGm R K) ≫
        fib.map (cokernel.π (gmToGenericPushGm R K)) = 0 by
          rw [← fib.map_comp, cokernel.condition, fib.map_zero]) _
    rw [map_sub, sub_eq_zero] at hkill; exact hkill.symm
  exact (AddEquiv.ofBijective ψ.hom ⟨hψ_inj, hψ_surj⟩).toAddCommGrpIso.isIso_hom

/-- `etaleDivisorComparison R K` is an isomorphism for every Dedekind domain `R`. -/
theorem isIso_etaleDivisorComparison (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] :
    IsIso (etaleDivisorComparison R K) := by
  let _ : HasColimitsOfShape (Discrete (IsDedekindDomain.HeightOneSpectrum R)) (EtSh R) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  apply isIso_of_forall_ptGeomHom; intro x
  let Ω := ptSepClos R x; let Φ := shSitePoint R Ω
  let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
  have _ := isScalarTower_ptSepClos R x; have _ := isLocalHom_ptSepClos R x
  obtain ⟨hDom, hRV⟩ := isDomain_and_injective_shRing_atPrime R x.asIdeal Ω
  let _ : IsDomain (shRing R Ω) := hDom
  let _ := shFracAlgebra R Ω K hRV
  let Fv (v : IsDedekindDomain.HeightOneSpectrum R) :=
    (closedPointPushforward R v.asIdeal).obj (constInt (R ⧸ v.asIdeal))
  let hc := isColimitOfPreserves fib (coproductIsCoproduct Fv)
  have hne_zero (v : IsDedekindDomain.HeightOneSpectrum R) (hne : v.asIdeal ≠ x.asIdeal) :
      Limits.IsZero (fib.obj (Fv v)) :=
    isZero_stalk_closedPointPushforward_of_ne R v.asIdeal (constInt (R ⧸ v.asIdeal)) Ω (by
      rw [ker_algebraMap_ptSepClos]
      exact fun hle ↦ hne (v.isMaximal.eq_of_le x.isPrime.ne_top hle))
  obtain ⟨eR, eK, hcompat, -, heK_unit⟩ := exists_gm_and_genericPushGm_stalkEquivs R Ω K hRV
  let eLoc := localizationRingEquiv R Ω x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal)
  by_cases hx0 : x.asIdeal = ⊥
  · have hD0 : Limits.IsZero (fib.obj (etaleDivisorSheaf R)) := (Limits.IsZero.iff_id_eq_zero _).mpr
      (hc.hom_ext fun ⟨v⟩ ↦ (hne_zero v (hx0 ▸ v.ne_bot)).eq_of_src _ _)
    have hQ0 : Limits.IsZero (fib.obj (cokernel (gmToGenericPushGm R K))) := by
      let eΩ := shRingEquivPtSepClosOfBot x hx0
      have hsurj_gm : Function.Surjective (fib.map (gmToGenericPushGm R K)).hom := fun y ↦ by
        obtain ⟨u0, hu0_eq⟩ := (algebraMap_bijective_of_ringEquiv_field eΩ).2 (eK.symm y).toMul.1
        have hu0_unit : IsUnit u0 := eΩ.symm_apply_apply u0 ▸ (isUnit_iff_ne_zero.mpr fun h0 ↦
          (eK.symm y).toMul.ne_zero (by
            rw [← hu0_eq, eΩ.injective (h0.trans (map_zero eΩ).symm), map_zero])).map eΩ.symm
        refine ⟨eR (Additive.ofMul hu0_unit.unit), (hcompat _).trans ?_⟩
        exact (congrArg eK (Additive.toMul.injective
          (Units.ext (u := Units.map (algebraMap (shRing R Ω)
            (FractionRing (shRing R Ω))).toMonoidHom hu0_unit.unit)
            (v := (eK.symm y).toMul) hu0_eq))).trans (eK.apply_symm_apply y)
      have : Epi (fib.map (gmToGenericPushGm R K)) :=
        (AddCommGrpCat.epi_iff_surjective _).mpr hsurj_gm
      exact (Limits.isZero_zero _).of_iso ((PreservesCokernel.iso fib _).trans
        (cokernel.ofEpi (fib.map (gmToGenericPushGm R K))))
    have : IsIso (Limits.IsZero.iso hD0 hQ0).hom := inferInstance
    rwa [hD0.eq_of_src (fib.map (etaleDivisorComparison R K)) (Limits.IsZero.iso hD0 hQ0).hom]
  · let v₀ : IsDedekindDomain.HeightOneSpectrum R := ⟨x.asIdeal, x.isPrime, hx0⟩
    have _ : v₀.asIdeal.IsMaximal := v₀.isMaximal
    have hle : v₀.asIdeal ≤ RingHom.ker (algebraMap R Ω) := by rw [ker_algebraMap_ptSepClos]
    let _ : Algebra (R ⧸ v₀.asIdeal) Ω := (Ideal.Quotient.lift v₀.asIdeal
      (algebraMap R Ω) fun _ hr ↦ hle hr).toAlgebra
    have _ : IsScalarTower R (R ⧸ v₀.asIdeal) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsIso (fib.map (constIntToClosedPoint R v₀.asIdeal)) :=
      isIso_stalk_constIntToClosedPoint R v₀.asIdeal Ω
    have : IsIso (fib.map (Limits.Sigma.ι Fv v₀)) := by
      classical
      let coc : Cocone (Discrete.functor Fv ⋙ fib) := Cocone.mk (fib.obj (Fv v₀))
        { app := fun ⟨v⟩ ↦ if h : v = v₀ then eqToHom (congrArg (fun w ↦ fib.obj (Fv w)) h) else 0
          naturality := fun ⟨v⟩ ⟨w⟩ f ↦ by
            have hvw : v = w := Discrete.eq_of_hom f; subst hvw
            have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp }
      let invMap : fib.obj (etaleDivisorSheaf R) ⟶ fib.obj (Fv v₀) := hc.desc coc
      refine ⟨⟨invMap, by simpa [coc, invMap] using hc.fac coc ⟨v₀⟩, hc.hom_ext fun ⟨v⟩ ↦ ?_⟩⟩
      by_cases hv : v = v₀
      · subst hv
        have hf' : fib.map (Limits.Sigma.ι Fv v₀) ≫ invMap = 𝟙 _ := by
          simpa [coc, invMap] using hc.fac coc ⟨v₀⟩
        change (fib.map (Limits.Sigma.ι Fv v₀) ≫ invMap) ≫ fib.map (Limits.Sigma.ι Fv v₀) =
          fib.map (Limits.Sigma.ι Fv v₀) ≫ 𝟙 _
        rw [hf', Category.id_comp, Category.comp_id]
      · exact (hne_zero v (mt (fun h ↦ IsDedekindDomain.HeightOneSpectrum.ext h) hv)).eq_of_src _ _
    let eZ := Φ.sheafFiberConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))
    let ψ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ fib.obj (cokernel (gmToGenericPushGm R K)) :=
      eZ.inv ≫ fib.map (constIntToClosedPoint R v₀.asIdeal) ≫ fib.map (Limits.Sigma.ι Fv v₀) ≫
        fib.map (etaleDivisorComparison R K)
    suffices hψ_iso : IsIso ψ by
      have : IsIso (fib.map (constIntToClosedPoint R v₀.asIdeal) ≫ fib.map (Limits.Sigma.ι Fv v₀) ≫
          fib.map (etaleDivisorComparison R K)) := IsIso.of_isIso_comp_left eZ.inv _
      have : IsIso (fib.map (Limits.Sigma.ι Fv v₀) ≫ fib.map (etaleDivisorComparison R K)) :=
        IsIso.of_isIso_comp_left (fib.map (constIntToClosedPoint R v₀.asIdeal)) _
      exact IsIso.of_isIso_comp_left (fib.map (Limits.Sigma.ι Fv v₀))
        (fib.map (etaleDivisorComparison R K))
    let cov := exists_localUniformizer_cover R v₀
    let π := cov.choose; let t := cov.choose_spec.choose
    have hspec := cov.choose_spec.choose_spec.choose_spec
    let δ := (exists_glued_div_section R K hspec.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2.1).choose
    have hδspec := (exists_glued_div_section R K hspec.1 hspec.2.2.2.2.1
      hspec.2.2.2.2.2.1).choose_spec
    have hcomp_ψ : ψ = eZ.inv ≫ fib.map (constIntHomOfSection δ) := by
      have hfac : constIntToClosedPoint R v₀.asIdeal ≫ Limits.Sigma.ι Fv v₀ ≫
          etaleDivisorComparison R K = constIntHomOfSection δ := by
        rw [show Limits.Sigma.ι Fv v₀ ≫ etaleDivisorComparison R K =
            closedPointConstIntToDivQuot R K v₀ from Limits.colimit.ι_desc
            (Cofan.mk (cokernel (gmToGenericPushGm R K)) (closedPointConstIntToDivQuot R K)) ⟨v₀⟩]
        have _ : Epi (constIntToClosedPoint R v₀.asIdeal) := epi_constIntToClosedPoint R v₀.asIdeal
        exact (Abelian.epiIsCokernelOfKernel
          (KernelFork.ofι (kernel.ι (constIntToClosedPoint R v₀.asIdeal))
            (kernel.condition (constIntToClosedPoint R v₀.asIdeal)))
          (kernelIsKernel (constIntToClosedPoint R v₀.asIdeal))).fac _ WalkingParallelPair.one
      exact congrArg (eZ.inv ≫ ·)
        ((congrArg (fib.map (constIntToClosedPoint R v₀.asIdeal) ≫ ·)
          (fib.map_comp (Limits.Sigma.ι Fv v₀) (etaleDivisorComparison R K)).symm).trans
          ((fib.map_comp _ _).symm.trans (congrArg fib.map hfac)))
    have _ : IsDiscreteValuationRing (Localization.AtPrime v₀.asIdeal) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v₀.ne_bot _
    have _ : IsDiscreteValuationRing (shRing (Localization.AtPrime v₀.asIdeal) Ω) := inferInstance
    have _ : IsDiscreteValuationRing (shRing R Ω) := isDiscreteValuationRing_of_ringEquiv eLoc
    let ϖ : shRing R Ω := algebraMap R (shRing R Ω) π
    have hϖ_irr : Irreducible ϖ := by
      have h1 := StrictHenselization.irreducible_algebraMap
        (R := Localization.AtPrime v₀.asIdeal) (Ω := Ω) hspec.2.1
      have h2 : eLoc ϖ = algebraMap (Localization.AtPrime v₀.asIdeal)
          (shRing (Localization.AtPrime v₀.asIdeal) Ω) (algebraMap R _ π) := by
        dsimp only [ϖ, eLoc]; rw [localizationRingEquiv_apply, map_algebraMap]
      refine ⟨fun hu ↦ h1.not_isUnit (h2 ▸ hu.map eLoc), fun a b hab ↦
        (h1.isUnit_or_isUnit (by rw [← h2, hab, map_mul])).imp
          (fun h ↦ eLoc.symm_apply_apply a ▸ h.map eLoc.symm)
          (fun h ↦ eLoc.symm_apply_apply b ▸ h.map eLoc.symm)⟩
    let ϖK : (FractionRing (shRing R Ω))ˣ := Units.mk0 (algebraMap (shRing R Ω) _ ϖ)
      (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hϖ_irr.ne_zero)
    have hψ1 : ψ.hom ⟨1⟩ = (fib.map (cokernel.π (gmToGenericPushGm R K))).hom
        (eK (Additive.ofMul ϖK)) := by
      rw [hcomp_ψ]
      let u₀ : Φ.fiber.obj (etaleId (specScheme R)) :=
        Over.homMk (specHom (algebraMap R Ω)) (Category.comp_id _)
      change (fib.map (constIntHomOfSection δ)).hom (eZ.inv.hom ⟨1⟩) = _
      rw [constIntHomOfSection_stalk_apply δ Φ u₀]
      have htu : IsUnit (algebraMap R Ω t) := isUnit_iff_ne_zero.mpr fun h0 ↦
        hspec.2.2.2.1 (show t ∈ x.asIdeal from
          ker_algebraMap_ptSepClos R x ▸ RingHom.mem_ker.mpr h0)
      let Dt := awayEtale t; let uDt : Φ.fiber.obj Dt := awayFiberPt t htu
      have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w ((isTerminalEtaleId _).from Dt)
        uDt (cokernel (gmToGenericPushGm R K)).obj) δ
      simp only [ConcreteCategory.comp_apply] at hw
      rw [show Φ.fiber.map ((isTerminalEtaleId _).from Dt) uDt = u₀ from
        Over.OverMorphism.ext (by
          change uDt.left ≫ ((isTerminalEtaleId (specScheme R)).from Dt).left = u₀.left
          rw [from_isTerminalEtaleId_left]; exact Over.w uDt)] at hw
      rw [← hw]; change (Φ.toPresheafFiber Dt uDt (cokernel (gmToGenericPushGm R K)).obj).hom
        (((cokernel (gmToGenericPushGm R K)).obj.map ((isTerminalEtaleId _).from Dt).op).hom δ) = _
      rw [hδspec.1 Dt (awayEtale_isUnit t)]
      let πK : Kˣ := Units.mk0 (algebraMap R K π)
        (by rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R K)]; exact hspec.1)
      have hnat := ConcreteCategory.congr_hom
        (Φ.toPresheafFiber_naturality (cokernel.π (gmToGenericPushGm R K)).hom Dt uDt)
        (genericUnitSec Dt πK)
      refine hnat.symm.trans (congrArg (fib.map (cokernel.π (gmToGenericPushGm R K))).hom ?_)
      apply eK.symm.injective; rw [eK.symm_apply_apply]
      change eK.symm ((shSitePoint R Ω).toPresheafFiber Dt uDt
        ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))).obj (genericUnitSec Dt πK)) = _
      rw [heK_unit Dt uDt πK]; apply Additive.toMul.injective; apply Units.ext
      change IsLocalization.lift (M := nonZeroDivisors R)
        (g := (algebraMap (shRing R Ω) (FractionRing (shRing R Ω))).comp
          (algebraMap R (shRing R Ω)))
        _ (algebraMap R K π) = _
      rw [IsLocalization.lift_eq]; rfl
    exact isIso_psi_of_dvr_stalk eR eK hcompat hϖ_irr ψ hψ1

/-- Canonical étale divisor morphism `j_* 𝔾_{m, Spec K} ⟶ ∐_v i_{v*} ℤ`. -/
@[expose] def etaleDivisorMap (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] :
    (genericPushforward R K).obj (gmEtaleSheaf (specScheme K)) ⟶ etaleDivisorSheaf R :=
  let _ : IsIso (etaleDivisorComparison R K) := isIso_etaleDivisorComparison R K
  cokernel.π (gmToGenericPushGm R K) ≫ (asIso (etaleDivisorComparison R K)).inv

/-- The composition `𝔾_{m, Spec R} ⟶ j_* 𝔾_{m, Spec K} ⟶ ∐_v i_{v*} ℤ` vanishes. -/
@[simp] lemma gmToGenericPushGm_comp_etaleDivisorMap (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] :
    gmToGenericPushGm R K ≫ etaleDivisorMap R K = 0 := by
  dsimp only [etaleDivisorMap]; rw [cokernel.condition_assoc, zero_comp]

/-- **Exact Étale Divisor Sequence** on `(Spec R)_ét` for a Dedekind domain `R`:
`0 → 𝔾_{m, Spec R} → j_* 𝔾_{m, Spec K} → ∐_v i_{v*} ℤ → 0`. -/
theorem shortExact_etaleDivisorSequence (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] :
    (ShortComplex.mk (gmToGenericPushGm R K) (etaleDivisorMap R K)
      (gmToGenericPushGm_comp_etaleDivisorMap R K)).ShortExact := by
  have : Mono (gmToGenericPushGm R K) := mono_gmToGenericPushGm R K
  have : IsIso (etaleDivisorComparison R K) := isIso_etaleDivisorComparison R K
  have hEx0 : (ShortComplex.mk (gmToGenericPushGm R K) (cokernel.π (gmToGenericPushGm R K))
      (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (gmToGenericPushGm R K)))
      inferInstance inferInstance
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := ShortComplex.mk (gmToGenericPushGm R K) (cokernel.π (gmToGenericPushGm R K))
      (cokernel.condition _))
    (Iso.refl _) (Iso.refl _) (asIso (etaleDivisorComparison R K)).symm
    (by simp) (by simp [etaleDivisorMap])) hEx0

/-! ### Section 4: Closed Ground Witness and Sharpness -/

/-- Closed ground witness on `Spec ℤ[1/3]` with fraction field `Frac(ℤ[1/3])`: exact divisor
sequence, Hilbert 90 vanishing `R^1 j_* 𝔾_m = 0`, and higher direct image vanishing
`R^q j_* μ_{3^m}^{⊗ k} = 0` for all `q ≥ 2`. -/
theorem groundWitness_genericPush_specZAway3 (m k q : ℕ) (hq : 2 ≤ q) :
    let R3 := Localization.Away (3 : ℤ)
    let K3 := FractionRing R3
    let _ : IsDomain R3 := IsLocalization.isDomain_of_le_nonZeroDivisors R3
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num : (3 : ℤ) ≠ 0)))
    let _ : IsDedekindDomain R3 := IsLocalization.isDedekindDomain ℤ
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num : (3 : ℤ) ≠ 0)))
      R3
    (ShortComplex.mk (gmToGenericPushGm R3 K3) (etaleDivisorMap R3 K3)
      (by dsimp only [etaleDivisorMap]; rw [cokernel.condition_assoc, zero_comp])).ShortExact ∧
    Limits.IsZero ((genericHigherDirectImage R3 K3 1).obj (gmEtaleSheaf (specScheme K3))) ∧
    Limits.IsZero ((genericHigherDirectImage R3 K3 q).obj
      (tateTwistAbEtaleSheaf (specScheme K3) (3 ^ m) k)) := by
  intro R3 K3 _ _
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : IsUnit ((3 : ℕ) : R3) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := R3) (3 : ℤ)
    simpa only [map_ofNat, Nat.cast_ofNat] using h
  exact ⟨shortExact_etaleDivisorSequence R3 K3, isZero_r1_genericPush_gm R3 K3,
    isZero_genericHigherDirectImage_tateTwist R3 K3 3 h3 m k q hq⟩

/-- Sharpness (`q = 0` nonzero): `(j_* μ_2)(Spec ℤ[1/3])` is nontrivial (contains `±1`). -/
theorem sharpness_genericPush_h0_mu_nontrivial :
    let R3 := Localization.Away (3 : ℤ)
    let K3 := FractionRing R3
    Nontrivial (((genericPushforward R3 K3).obj
      (muEtaleSheaf (specScheme K3) 2)).obj.obj (op (etaleId (specScheme R3)))) := by
  intro R3 K3
  let A : Type := Γ(((genericBaseChange R3 K3).obj (etaleId (specScheme R3))).left, ⊤)
  let s1 : ((genericPushforward R3 K3).obj (muEtaleSheaf (specScheme K3) 2)).obj.obj
      (op (etaleId (specScheme R3))) :=
    Additive.ofMul ⟨(-1 : Aˣ),
      (mem_rootsOfUnity 2 _).mpr (Units.ext (by change ((-1 : A)) ^ 2 = 1; ring))⟩
  refine ⟨⟨s1, 0, fun heq ↦ ?_⟩⟩
  have hval : (-1 : A) = 1 :=
    congrArg (fun z : Additive (rootsOfUnity 2 A) ↦ (z.toMul.1 : A)) heq
  have h20 : (2 : A) = 0 := by
    have h := congrArg (· + (1 : A)) hval
    simpa only [neg_add_cancel, one_add_one_eq_two] using h.symm
  let fK : specScheme K3 ⟶ ((genericBaseChange R3 K3).obj (etaleId (specScheme R3))).left :=
    genericBaseChangeLift R3 K3 (genericPointHom R3 K3) (𝟙 (specScheme K3))
      (by rw [Category.id_comp]; rfl)
  have hK2 : (2 : K3) = 0 := by
    have h1 := congrArg ((Scheme.ΓSpecIso (.of K3)).hom.hom.comp fK.appTop.hom) h20
    simpa only [RingHom.comp_apply, map_ofNat, map_zero] using h1
  have h2ne : (2 : K3) ≠ 0 := by
    rw [show (2 : K3) = algebraMap ℤ K3 2 by simp, IsScalarTower.algebraMap_apply ℤ R3 K3]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R3 K3)).mpr
      ((map_ne_zero_iff _ (IsLocalization.injective R3 (Submonoid.powers_le.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num : (3 : ℤ) ≠ 0))))).mpr (by norm_num))
  exact h2ne hK2

end

end PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush
