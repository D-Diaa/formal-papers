/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.RingTheory.FinitePresentation
import TauCeti.RingTheory.Henselian.Etale
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff
import TauCeti.RingTheory.StrictHenselization.Henselian

/-!
# Exactness of Affine Closed-Immersion Pushforward on Small Étale Sheaves

For every commutative ring $R$ and every ideal $I \subseteq R$, the closed-immersion pushforward
$i_{I,*} \colon \mathrm{EtSh}(R/I) \to \mathrm{EtSh}(R)$ along $\mathrm{Spec}(R/I) \to
\mathrm{Spec}\,R$ is exact on small étale abelian sheaves: its geometric stalk at a separable
closure of any residue field $\kappa(x)$ vanishes for $I \not\subseteq x$ and maps isomorphically
onto the stalk of $\mathcal{G}$ for $I \subseteq x$ via Henselian lifting and finite-presentation
descent. Consequently, $i_{I,*}$ preserves epimorphisms and induces natural additive isomorphisms
$H^p_{\text{ét}}(\mathrm{Spec}\,R, i_{I,*} \mathcal{G}) \simeq
H^p_{\text{ét}}(\mathrm{Spec}(R/I), \mathcal{G})$ for all $p \ge 0$. More generally, any ring
homomorphism $\varphi \colon R \to S$ whose small étale pushforward preserves epimorphisms preserves
small étale cohomology in all degrees.
## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4, Tome 2*, LNM 270, Springer, 1972, Exp. VI,
  VIII.
* J. S. Milne, *Étale Cohomology*, Princeton Univ. Press, 1980, Ch. II–III.
-/

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Scheme Limits TauCeti TauCeti.CategoryTheory
  TauCeti.StrictHenselization
open scoped TensorProduct
open PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
open PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
open PaperLib.NumberTheory.Iwasawa.EtaleDim.StrictHenselPush
open PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointVanishing
open PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush

namespace PaperLib.NumberTheory.Iwasawa.EtaleDim.ClosedImmersionExact

universe u

/-! ### Section 1: Exactness of Affine Closed-Immersion Pushforward -/

section ClosedImmersionExactness

/-- Pullback `i_I^* : EtSh R ⥤ EtSh (R ⧸ I)` along `Spec (R ⧸ I) ⟶ Spec R`. -/
abbrev closedPointPullback (R : Type u) [CommRing R] (I : Ideal R) : EtSh R ⥤ EtSh (R ⧸ I) :=
  (closedPointHom R I).smallEtalePullback AddCommGrpCat.{u}

/-- The adjunction `i_I^* ⊣ i_{I,*}` on small étale abelian sheaves. -/
@[expose] def closedPointAdjunction (R : Type u) [CommRing R] (I : Ideal R) :
    closedPointPullback R I ⊣ closedPointPushforward R I :=
  (closedPointHom R I).smallEtaleAdjunction AddCommGrpCat.{u}

/-- Canonical isomorphism `i_I^* ℤ_{Spec R} ≅ ℤ_{Spec (R ⧸ I)}`. -/
@[expose] def closedPointConstantComparison (R : Type u) [CommRing R] (I : Ideal R) :
    (closedPointPullback R I).obj (constInt R) ≅ constInt (R ⧸ I) :=
  have _ : (closedPointBaseChange R I).Final := final_of_representablyFlat _
  have _ : ((closedPointBaseChange R I).sheafPushforwardContinuous AddCommGrpCat.{u}
      (specScheme R).smallEtaleTopology (specScheme (R ⧸ I)).smallEtaleTopology).IsRightAdjoint :=
    (closedPointHom R I).instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  (closedPointBaseChange R I).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (specScheme R).smallEtaleTopology (specScheme (R ⧸ I)).smallEtaleTopology
    (AddCommGrpCat.of (ULift.{u} ℤ))

/-- Pullback of a geometric fiber point along `Spec (R ⧸ I) ⟶ Spec R`. -/
@[expose] def closedPointFiberPt (R : Type u) [CommRing R] (I : Ideal R) (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] [Algebra R Ω] [Algebra (R ⧸ I) Ω] [IsScalarTower R (R ⧸ I) Ω]
    (U : (specScheme R).Etale) (u : (shSitePoint R Ω).fiber.obj U) :
    (shSitePoint (R ⧸ I) Ω).fiber.obj ((closedPointBaseChange R I).obj U) :=
  Over.homMk (pullback.lift u.left (specHom (algebraMap (R ⧸ I) Ω))
    ((Over.w u).trans ((specHom_eq (fun r ↦ IsScalarTower.algebraMap_apply R (R ⧸ I) Ω r)).trans
      (specHom_comp (Ideal.Quotient.mk I) (algebraMap (R ⧸ I) Ω)).symm)) ≫
      ((closedPointHom R I).smallEtaleBaseChangeCompForgetIso.inv.app U).left)
    (by
      have hw := Over.w ((closedPointHom R I).smallEtaleBaseChangeCompForgetIso.inv.app U)
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hw).trans (pullback.lift_snd _ _ _)))

private lemma closedPointFiberPt_natural (R : Type u) [CommRing R] (I : Ideal R) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] [Algebra R Ω] [Algebra (R ⧸ I) Ω] [IsScalarTower R (R ⧸ I) Ω]
    {U V : (specScheme R).Etale} (f : U ⟶ V) (u : (shSitePoint R Ω).fiber.obj U) :
    (shSitePoint (R ⧸ I) Ω).fiber.map ((closedPointBaseChange R I).map f)
      (closedPointFiberPt R I Ω U u) =
      closedPointFiberPt R I Ω V ((shSitePoint R Ω).fiber.map f u) := by
  apply Over.OverMorphism.ext
  dsimp only [closedPointFiberPt, GrothendieckTopology.Point.fiber]
  have hnat : ((closedPointHom R I).smallEtaleBaseChangeCompForgetIso.inv.app U).left ≫
      ((closedPointBaseChange R I).map f).left =
      pullback.map _ _ _ _ f.left (𝟙 (specScheme (R ⧸ I))) (𝟙 (specScheme R))
        (by simp) (by simp) ≫
      ((closedPointHom R I).smallEtaleBaseChangeCompForgetIso.inv.app V).left :=
    congrArg Over.Hom.left
      (((closedPointHom R I).smallEtaleBaseChangeCompForgetIso.inv.naturality f).symm)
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

/-- Canonical geometric stalk comparison `(i_{I,*} G)_Ω ⟶ G_Ω` at a point `Ω` over `R ⧸ I`. -/
@[expose] def closedPointStalkMap (R : Type u) [CommRing R] (I : Ideal R) (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] [Algebra R Ω] [Algebra (R ⧸ I) Ω] [IsScalarTower R (R ⧸ I) Ω]
    (G : EtSh (R ⧸ I)) :
    ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj
        ((closedPointPushforward R I).obj G) ⟶
      ((shSitePoint (R ⧸ I) Ω).sheafFiber (A := AddCommGrpCat.{u})).obj G :=
  (shSitePoint R Ω).presheafFiberDesc (P := ((closedPointPushforward R I).obj G).obj)
    (fun U u ↦ (shSitePoint (R ⧸ I) Ω).toPresheafFiber
      ((closedPointBaseChange R I).obj U) (closedPointFiberPt R I Ω U u) G.obj)
    (fun {U V} f u ↦ by
      rw [← closedPointFiberPt_natural R I Ω f u]
      exact (shSitePoint (R ⧸ I) Ω).toPresheafFiber_w ((closedPointBaseChange R I).map f)
        (closedPointFiberPt R I Ω U u) G.obj)

/-- Evaluation of `closedPointStalkMap` on a germ from `U`. -/
lemma closedPointStalkMap_toPresheafFiber (R : Type u) [CommRing R] (I : Ideal R)
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω] [Algebra (R ⧸ I) Ω]
    [IsScalarTower R (R ⧸ I) Ω] (G : EtSh (R ⧸ I))
    (U : (specScheme R).Etale) (u : (shSitePoint R Ω).fiber.obj U)
    (s : ((closedPointPushforward R I).obj G).obj.obj (op U)) :
    (closedPointStalkMap R I Ω G).hom
      (((shSitePoint R Ω).toPresheafFiber U u ((closedPointPushforward R I).obj G).obj).hom s) =
      (shSitePoint (R ⧸ I) Ω).toPresheafFiber ((closedPointBaseChange R I).obj U)
        (closedPointFiberPt R I Ω U u) G.obj s :=
  ConcreteCategory.congr_hom ((shSitePoint R Ω).toPresheafFiber_presheafFiberDesc
    (P := ((closedPointPushforward R I).obj G).obj) _ _ U u) s

private lemma sheaf_eq_zero_of_cover_zero' {R : Type u} [CommRing R] (F : EtSh R)
    {U : (specScheme R).Etale} {S : Sieve U} (hS : S ∈ (specScheme R).smallEtaleTopology U)
    (x : F.obj.obj (op U))
    (hx : ∀ ⦃W : (specScheme R).Etale⦄ (f : W ⟶ U), S f → (F.obj.map f.op).hom x = 0) :
    x = 0 := by
  let mkZ {A : AddCommGrpCat.{u}} (a : A) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A :=
    AddCommGrpCat.ofHom
      { toFun := fun n ↦ n.down • a, map_zero' := by simp,
        map_add' := fun _ _ ↦ by simp [add_zsmul] }
  have heq : mkZ x = mkZ (0 : F.obj.obj (op U)) :=
    ((F.property (AddCommGrpCat.of (ULift.{u} ℤ))) S hS).isSeparatedFor.ext fun _ f hf ↦
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ by
        change (F.obj.map f.op).hom (n.down • x) = (F.obj.map f.op).hom (n.down • 0)
        rw [map_zsmul, map_zsmul, hx f hf, map_zero])
  have hval := ConcreteCategory.congr_hom heq ⟨1⟩
  change (1 : ℤ) • x = (1 : ℤ) • (0 : F.obj.obj (op U)) at hval
  simpa only [one_zsmul] using hval

/-- The kernel of `R → ptSepClos R x` is the prime ideal `x.asIdeal`. -/
@[simp] lemma ker_algebraMap_ptSepClos (R : Type u) [CommRing R] (x : PrimeSpectrum R) :
    RingHom.ker (algebraMap R (ptSepClos R x)) = x.asIdeal := by
  have _ := isScalarTower_ptSepClos R x
  ext r
  rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply R (Localization.AtPrime x.asIdeal)
      (ptSepClos R x), IsScalarTower.algebraMap_apply (Localization.AtPrime x.asIdeal)
      (ptKappa R x) (ptSepClos R x), map_eq_zero]
  exact (IsLocalRing.residue_eq_zero_iff _).trans
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ x.asIdeal r)

/-- For EVERY ideal `I ⊆ R` and EVERY sheaf `G` on `(Spec (R ⧸ I))_ét`, the stalk comparison map
`closedPointStalkMap R I Ω G : (i_{I,*} G)_Ω ⟶ G_Ω` is injective. -/
theorem injective_closedPointStalkMap (R : Type u) [CommRing R] (I : Ideal R) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] [Algebra R Ω] [Algebra (R ⧸ I) Ω] [IsScalarTower R (R ⧸ I) Ω]
    (G : EtSh (R ⧸ I)) :
    Function.Injective (closedPointStalkMap R I Ω G).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun germ hgerm ↦ ?_
  let ΦR := shSitePoint R Ω; let ΦQ := shSitePoint (R ⧸ I) Ω
  obtain ⟨U, u, s, rfl⟩ := ΦR.toPresheafFiber_jointly_surjective
    (P := ((closedPointPushforward R I).obj G).obj) germ
  obtain ⟨N, i, _, hiU, hiu⟩ := exists_affineChartNbhd R Ω U u
  let fNU : nbhdToEtale N ⟶ U := MorphismProperty.Over.homMk i hiU
  have hfNU : ΦR.fiber.map fNU (nbhdFiberPt N) = u := Over.OverMorphism.ext hiu
  let sN := (((closedPointPushforward R I).obj G).obj.map fNU.op).hom s
  have hgermN : (ΦQ.toPresheafFiber ((closedPointBaseChange R I).obj (nbhdToEtale N))
      (closedPointFiberPt R I Ω (nbhdToEtale N) (nbhdFiberPt N)) G.obj).hom sN = 0 := by
    have hw := ConcreteCategory.congr_hom
      (ΦR.toPresheafFiber_w (P := ((closedPointPushforward R I).obj G).obj) fNU (nbhdFiberPt N)) s
    simp only [ConcreteCategory.comp_apply] at hw; rw [hfNU] at hw
    exact (closedPointStalkMap_toPresheafFiber R I Ω G
      (nbhdToEtale N) (nbhdFiberPt N) sN).symm.trans
      ((congrArg (closedPointStalkMap R I Ω G).hom hw).trans hgerm)
  obtain ⟨W, hW, wW, hww, hsw⟩ := (ΦQ.toPresheafFiber_eq_iff'
    ((closedPointBaseChange R I).obj (nbhdToEtale N))
    (closedPointFiberPt R I Ω (nbhdToEtale N) (nbhdFiberPt N)) sN 0).mp
    (hgermN.trans (map_zero _).symm)
  rw [map_zero] at hsw
  let A := N.obj.left; let B : Type u := A ⊗[R] (R ⧸ I)
  let ePB : ((closedPointBaseChange R I).obj (nbhdToEtale N)).left ≅ specScheme B :=
    ((Over.forget _).mapIso
      ((closedPointHom R I).smallEtaleBaseChangeCompForgetIso.app (nbhdToEtale N))) ≪≫
      pullbackSpecIso R A (R ⧸ I)
  have hEtW : Etale hW.left := Etale.of_comp hW.left ((closedPointBaseChange R I).obj _).hom
  have _ : UniversallyOpen hW.left := UniversallyOpen.of_flat hW.left
  have hOpenRange : IsOpen (ePB.hom '' Set.range hW.left) :=
    ePB.schemeIsoToHomeo.isOpenMap _ hW.left.isOpenMap.isOpen_range
  let z₀ : specScheme B := ePB.hom ((closedPointFiberPt R I Ω (nbhdToEtale N)
    (nbhdFiberPt N)).left ⟨⊥, Ideal.isPrime_bot⟩)
  have hz₀_mem : z₀ ∈ ePB.hom '' Set.range hW.left := by
    refine ⟨_, ⟨wW.left ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩, rfl⟩
    exact congrArg (fun k : ΦQ.fiber.obj ((closedPointBaseChange R I).obj (nbhdToEtale N)) ↦
      k.left ⟨⊥, Ideal.isPrime_bot⟩) hww
  obtain ⟨_, ⟨b, rfl⟩, hz₀_b, hsub_b⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz₀_mem hOpenRange
  have hsurjA : Function.Surjective
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := R ⧸ I)) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a k =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective k
      refine ⟨algebraMap R A r * a, ?_⟩
      have hsmul : algebraMap R A r * a = r • a := (Algebra.smul_def r a).symm
      calc (algebraMap R A r * a) ⊗ₜ[R] (1 : R ⧸ I)
          = (r • a) ⊗ₜ[R] (1 : R ⧸ I) := by rw [hsmul]
        _ = a ⊗ₜ[R] (r • (1 : R ⧸ I)) := TensorProduct.smul_tmul (R := R) r a (1 : R ⧸ I)
        _ = a ⊗ₜ[R] Ideal.Quotient.mk I r := by rw [Algebra.smul_def, mul_one]; rfl
    | add _ _ hx hy =>
      obtain ⟨ax, hax⟩ := hx; obtain ⟨ay, hay⟩ := hy; exact ⟨ax + ay, by rw [map_add, hax, hay]⟩
  obtain ⟨a, ha_eq⟩ := hsurjA b
  let pB : B →ₐ[R] Ω := Algebra.TensorProduct.lift N.point
    (IsScalarTower.toAlgHom R (R ⧸ I) Ω) (fun _ _ ↦ Commute.all _ _)
  have hpB_eq : (closedPointFiberPt R I Ω (nbhdToEtale N) (nbhdFiberPt N)).left ≫ ePB.hom =
      specHom pB.toRingHom := by
    let isoN := (closedPointHom R I).smallEtaleBaseChangeCompForgetIso.app (nbhdToEtale N)
    have hih : isoN.inv.left ≫ isoN.hom.left = 𝟙 _ :=
      congrArg Over.Hom.left
        ((closedPointHom R I).smallEtaleBaseChangeCompForgetIso.inv_hom_id_app (nbhdToEtale N))
    let pl := pullback.lift (nbhdFiberPt N).left (specHom (algebraMap (R ⧸ I) Ω))
      ((Over.w (nbhdFiberPt N)).trans
        ((specHom_eq (fun r ↦ IsScalarTower.algebraMap_apply R (R ⧸ I) Ω r)).trans
          (specHom_comp (Ideal.Quotient.mk I) (algebraMap (R ⧸ I) Ω)).symm))
    have hstep : (closedPointFiberPt R I Ω (nbhdToEtale N) (nbhdFiberPt N)).left ≫ ePB.hom =
        pl ≫ (pullbackSpecIso R A (R ⧸ I)).hom := by
      refine (Category.assoc pl isoN.inv.left _).trans ?_
      refine congrArg (pl ≫ ·) ?_
      exact (Category.assoc isoN.inv.left isoN.hom.left _).symm.trans
        ((congrArg (· ≫ (pullbackSpecIso R A (R ⧸ I)).hom) hih).trans (Category.id_comp _))
    rw [hstep]
    apply (cancel_mono (pullbackSpecIso R A (R ⧸ I)).inv).mp
    refine (Category.assoc pl (pullbackSpecIso R A (R ⧸ I)).hom
      (pullbackSpecIso R A (R ⧸ I)).inv).trans ?_
    refine (congrArg (pl ≫ ·) (Iso.hom_inv_id (pullbackSpecIso R A (R ⧸ I)))).trans ?_
    refine (Category.comp_id pl).trans ?_
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans ?_
      refine (specHom_eq (f := N.point.toRingHom)
        (g := pB.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom) fun x ↦ by
        change N.point x = pB (x ⊗ₜ[R] (1 : R ⧸ I))
        dsimp only [pB]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]).trans ?_
      refine (specHom_comp _ _).symm.trans ?_
      exact (congrArg (specHom pB.toRingHom ≫ ·) (pullbackSpecIso_inv_fst R A (R ⧸ I)).symm).trans
        (Category.assoc _ _ _).symm
    · refine (pullback.lift_snd _ _ _).trans ?_
      refine (specHom_eq (f := algebraMap (R ⧸ I) Ω)
        (g := pB.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom) fun x ↦ by
        change algebraMap (R ⧸ I) Ω x = pB ((1 : A) ⊗ₜ[R] x)
        dsimp only [pB]; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl).trans ?_
      refine (specHom_comp _ _).symm.trans ?_
      exact (congrArg (specHom pB.toRingHom ≫ ·) (pullbackSpecIso_inv_snd R A (R ⧸ I)).symm).trans
        (Category.assoc _ _ _).symm
  have hpa : N.point a ≠ 0 := by
    have hz0 : z₀ = PrimeSpectrum.comap pB.toRingHom ⟨⊥, Ideal.isPrime_bot⟩ :=
      congrArg (fun f : specScheme Ω ⟶ specScheme B ↦ f ⟨⊥, Ideal.isPrime_bot⟩) hpB_eq
    change b ∉ z₀.asIdeal at hz₀_b
    rw [hz0] at hz₀_b
    intro h0; apply hz₀_b; change pB b = 0
    rw [← ha_eq]; change N.point a * algebraMap (R ⧸ I) Ω 1 = 0
    rw [map_one, mul_one]; exact h0
  let Aa := Localization.Away a
  let UAa : (specScheme R).Etale := MorphismProperty.Over.mk _ (specHom (algebraMap R Aa))
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.comp R A Aa)))
  let fAaN : UAa ⟶ nbhdToEtale N := MorphismProperty.Over.homMk (specHom (algebraMap A Aa))
    ((specHom_comp _ _).trans (specHom_eq fun r ↦ (IsScalarTower.algebraMap_apply R A Aa r).symm))
  let pAa : Aa →+* Ω :=
    IsLocalization.Away.lift a (g := N.point.toRingHom) (isUnit_iff_ne_zero.mpr hpa)
  let uAa : ΦR.fiber.obj UAa := Over.homMk (specHom pAa) ((specHom_comp _ _).trans
    (specHom_eq fun r ↦ by
      change pAa (algebraMap R Aa r) = algebraMap R Ω r
      dsimp only [pAa, IsLocalization.Away.lift]
      rw [IsScalarTower.algebraMap_apply R A Aa r, IsLocalization.lift_eq]
      exact N.point.commutes r))
  have hfAaN : ΦR.fiber.map fAaN uAa = nbhdFiberPt N := Over.OverMorphism.ext
    ((specHom_comp _ _).trans (specHom_eq fun x ↦ IsLocalization.lift_eq _ x))
  let VAa := (closedPointBaseChange R I).obj UAa
  let VN := (closedPointBaseChange R I).obj (nbhdToEtale N)
  let gV : VAa ⟶ VN := (closedPointBaseChange R I).map fAaN
  let Z : (specScheme (R ⧸ I)).Etale := MorphismProperty.Over.mk _
    (pullback.snd hW.left gV.left ≫ VAa.hom)
    (have _ : Etale (pullback.snd hW.left gV.left) :=
       MorphismProperty.pullback_snd hW.left gV.left hEtW
     MorphismProperty.comp_mem @Etale _ _ inferInstance VAa.prop)
  let pZ : Z ⟶ VAa := MorphismProperty.Over.homMk (pullback.snd hW.left gV.left) rfl
  let qZ : Z ⟶ W := MorphismProperty.Over.homMk (pullback.fst hW.left gV.left)
    (by
      have hwW : hW.left ≫ VN.hom = W.hom := Over.w hW.hom
      have hwG : gV.left ≫ VN.hom = VAa.hom := Over.w gV.hom
      change pullback.fst hW.left gV.left ≫ W.hom = pullback.snd hW.left gV.left ≫ VAa.hom
      rw [← hwW, ← Category.assoc, pullback.condition, Category.assoc, hwG])
  have hpZ_surj : Set.range pZ.left = Set.univ := by
    ext y; simp only [Set.mem_range, Set.mem_univ, iff_true]
    have hgy_b : ePB.hom (gV.left y) ∈ PrimeSpectrum.basicOpen b := by
      let ePBA : VAa.left ≅ specScheme (Aa ⊗[R] (R ⧸ I)) :=
        ((Over.forget _).mapIso
          ((closedPointHom R I).smallEtaleBaseChangeCompForgetIso.app UAa)) ≪≫
          pullbackSpecIso R Aa (R ⧸ I)
      let mapB : B →+* Aa ⊗[R] (R ⧸ I) :=
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A Aa)
          (AlgHom.id R (R ⧸ I))).toRingHom
      have hsqB : gV.left ≫ ePB.hom = ePBA.hom ≫ specHom mapB := by
        apply (cancel_mono (pullbackSpecIso R A (R ⧸ I)).inv).mp
        let isoN := (closedPointHom R I).smallEtaleBaseChangeCompForgetIso.app (nbhdToEtale N)
        let isoA := (closedPointHom R I).smallEtaleBaseChangeCompForgetIso.app UAa
        have hnat := congrArg Over.Hom.left
          ((closedPointHom R I).smallEtaleBaseChangeCompForgetIso.hom.naturality fAaN)
        dsimp only [Functor.comp_map, Over.forget_map, Functor.id_map] at hnat
        have hmid : (pullbackSpecIso R Aa (R ⧸ I)).hom ≫ specHom mapB ≫
            (pullbackSpecIso R A (R ⧸ I)).inv =
            pullback.map (specHom (algebraMap R Aa)) (closedPointHom R I)
              (specHom (algebraMap R A)) (closedPointHom R I)
              fAaN.left (𝟙 (specScheme (R ⧸ I))) (𝟙 (specScheme R))
              (by
                change UAa.hom ≫ 𝟙 (specScheme R) = fAaN.left ≫ (nbhdToEtale N).hom
                exact (Category.comp_id _).trans (Over.w fAaN.hom).symm)
              (by simp) := by
          apply pullback.hom_ext
          · have hfst : specHom mapB ≫
                Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
                Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
                  specHom (algebraMap A Aa) := by
              refine (specHom_comp _ _).trans
                ((specHom_eq fun x ↦ ?_).trans (specHom_comp _ _).symm)
              change mapB (x ⊗ₜ[R] (1 : R ⧸ I)) = (algebraMap A Aa x) ⊗ₜ[R] (1 : R ⧸ I)
              dsimp only [mapB]; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                Algebra.TensorProduct.map_tmul]; rfl
            refine (Category.assoc _ _ _).trans ?_
            refine (congrArg _ ((Category.assoc _ _ _).trans
              (congrArg _ (pullbackSpecIso_inv_fst R A (R ⧸ I))))).trans ?_
            refine (congrArg _ hfst).trans ((Category.assoc _ _ _).symm.trans ?_)
            refine (congrArg (· ≫ specHom (algebraMap A Aa))
              (pullbackSpecIso_hom_fst R Aa (R ⧸ I))).trans ?_
            exact (pullback.lift_fst _ _ _).symm
          · have hsnd : specHom mapB ≫
                Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) =
                Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := by
              refine (specHom_comp _ _).trans (specHom_eq fun x ↦ ?_)
              change mapB ((1 : A) ⊗ₜ[R] x) = (1 : Aa) ⊗ₜ[R] x
              dsimp only [mapB]; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                Algebra.TensorProduct.map_tmul, map_one]; rfl
            refine (Category.assoc _ _ _).trans ?_
            refine (congrArg _ ((Category.assoc _ _ _).trans
              (congrArg _ (pullbackSpecIso_inv_snd R A (R ⧸ I))))).trans ?_
            refine (congrArg _ hsnd).trans ((pullbackSpecIso_hom_snd R Aa (R ⧸ I)).trans ?_)
            exact ((Category.comp_id _).symm.trans (pullback.lift_snd _ _ _).symm)
        have hl : (gV.left ≫ ePB.hom) ≫ (pullbackSpecIso R A (R ⧸ I)).inv =
            gV.left ≫ isoN.hom.left := by
          refine (Category.assoc gV.left ePB.hom _).trans (congrArg (gV.left ≫ ·) ?_)
          refine (Category.assoc isoN.hom.left (pullbackSpecIso R A (R ⧸ I)).hom
            (pullbackSpecIso R A (R ⧸ I)).inv).trans ?_
          exact (congrArg (isoN.hom.left ≫ ·)
            (Iso.hom_inv_id (pullbackSpecIso R A (R ⧸ I)))).trans (Category.comp_id _)
        have hr : (ePBA.hom ≫ specHom mapB) ≫ (pullbackSpecIso R A (R ⧸ I)).inv =
            isoA.hom.left ≫ (pullbackSpecIso R Aa (R ⧸ I)).hom ≫ specHom mapB ≫
              (pullbackSpecIso R A (R ⧸ I)).inv := by
          refine (Category.assoc ePBA.hom (specHom mapB) _).trans ?_
          exact Category.assoc isoA.hom.left (pullbackSpecIso R Aa (R ⧸ I)).hom _
        exact hl.trans (hnat.trans ((congrArg (isoA.hom.left ≫ ·) hmid.symm).trans hr.symm))
      have hval : ePB.hom (gV.left y) = PrimeSpectrum.comap mapB (ePBA.hom y) :=
        congrArg (fun f : VAa.left ⟶ specScheme B ↦ f y) hsqB
      change b ∉ (ePB.hom (gV.left y)).asIdeal
      rw [hval]
      have hunit : IsUnit (mapB b) := by
        have hm : mapB b = Algebra.TensorProduct.includeLeftRingHom (R := R) (A := Aa)
            (B := R ⧸ I) (algebraMap A Aa a) := by
          rw [← ha_eq]; rfl
        rw [hm]
        exact (IsLocalization.Away.algebraMap_isUnit a).map
          (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := Aa) (B := R ⧸ I))
      exact fun hmem ↦ (ePBA.hom y).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)
    obtain ⟨x', ⟨w', hw'⟩, hx'⟩ := hsub_b hgy_b
    have hweq : hW.left w' = gV.left y := hw'.trans (ePB.schemeIsoToHomeo.injective hx')
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback w' y hweq
    exact ⟨z, hz⟩
  have hsAa0 : (G.obj.map gV.op).hom sN = 0 := by
    refine sheaf_eq_zero_of_cover_zero' G (S := Sieve.ofArrows (fun _ : PUnit.{u + 1} ↦ Z)
      (fun _ ↦ pZ)) ?_ _ fun W' f' hf' ↦ ?_
    · rw [ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
      intro y; refine Set.mem_iUnion.mpr ⟨PUnit.unit, ?_⟩; rw [hpZ_surj]; trivial
    · rcases hf' with ⟨_, g', _, ⟨⟨⟩⟩, rfl⟩
      have hfac : pZ ≫ gV = qZ ≫ hW := MorphismProperty.Over.Hom.ext pullback.condition.symm
      have hcomp : (G.obj.map gV.op ≫ G.obj.map (g' ≫ pZ).op).hom sN = 0 := by
        rw [← G.obj.map_comp, ← op_comp, Category.assoc, hfac, ← Category.assoc, op_comp,
          G.obj.map_comp, op_comp, G.obj.map_comp]
        have hsw' : (G.obj.map hW.op).hom sN = 0 := hsw
        change (G.obj.map g'.op).hom ((G.obj.map qZ.op).hom ((G.obj.map hW.op).hom sN)) = 0
        rw [hsw', map_zero, map_zero]
      exact hcomp
  have hw := ConcreteCategory.congr_hom
    (ΦR.toPresheafFiber_w (P := ((closedPointPushforward R I).obj G).obj) (fAaN ≫ fNU) uAa) s
  simp only [ConcreteCategory.comp_apply] at hw
  have hfu : ΦR.fiber.map (fAaN ≫ fNU) uAa = u := by
    rw [Functor.map_comp, ConcreteCategory.comp_apply, hfAaN, hfNU]
  rw [hfu] at hw
  refine hw.symm.trans ?_
  have hmap : (((closedPointPushforward R I).obj G).obj.map (fAaN ≫ fNU).op).hom s = 0 := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]; exact hsAa0
  rw [hmap, map_zero]
  rfl

/-- If `Ω` is separable algebraic over `ResidueField (Localization.AtPrime P)` compatibly with `R`,
the canonical pointing `toTarget R Ω : shRing R Ω → Ω` is surjective. -/
theorem toTarget_surjective_atPrime (R : Type u) [CommRing R] (P : Ideal R) [P.IsPrime]
    (Ω : Type u) [Field Ω] [Algebra R Ω] [Algebra (Localization.AtPrime P) Ω]
    [IsScalarTower R (Localization.AtPrime P) Ω]
    [Algebra (IsLocalRing.ResidueField (Localization.AtPrime P)) Ω]
    [IsScalarTower (Localization.AtPrime P) (IsLocalRing.ResidueField (Localization.AtPrime P)) Ω]
    [Algebra.IsSeparable (IsLocalRing.ResidueField (Localization.AtPrime P)) Ω] :
    Function.Surjective (toTarget R Ω) := by
  intro α
  let κ := IsLocalRing.ResidueField (Localization.AtPrime P)
  have hsep : IsSeparable κ α := Algebra.IsSeparable.isSeparable κ α
  let g := minpoly κ α
  have hgm : g.Monic := minpoly.monic hsep.isIntegral
  have hlift : ∀ j : Fin g.natDegree, ∃ (r : R) (s : P.primeCompl),
      IsLocalRing.residue (Localization.AtPrime P) (IsLocalization.mk' _ r s) = g.coeff j :=
    fun j ↦ by
      obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (g.coeff j)
      obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
      exact ⟨r, s, hx⟩
  choose r s hrs using hlift
  let S : P.primeCompl := ∏ j : Fin g.natDegree, s j
  have hS_unit_Ω : IsUnit (algebraMap R Ω S.1) := by
    rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime P) Ω,
      IsScalarTower.algebraMap_apply (Localization.AtPrime P) κ Ω]
    have h1 : IsUnit (algebraMap R (Localization.AtPrime P) S.1) :=
      IsLocalization.map_units (Localization.AtPrime P) S
    exact (h1.map (IsLocalRing.residue _)).map (algebraMap κ Ω)
  let B₀ := Localization.Away S.1
  let ptB₀ : B₀ →ₐ[R] Ω :=
    { toRingHom := IsLocalization.Away.lift S.1 hS_unit_Ω
      commutes' := fun t ↦ IsLocalization.lift_eq _ t }
  have _ : Nontrivial B₀ := ptB₀.toRingHom.domain_nontrivial
  have hetB₀ : Algebra.Etale R B₀ := Algebra.Etale.of_isLocalizationAway S.1
  let nbhd : Neighbourhood R Ω :=
    ⟨Over.mk (CommAlgCat.ofHom (ULift.algEquiv.symm.toAlgHom.comp ptB₀)),
      (isPointedNeighbourhood_iff R Ω _).mpr hetB₀⟩
  have hs_unit_B₀ : ∀ j : Fin g.natDegree, IsUnit (algebraMap R B₀ (s j).1) := fun j ↦ by
    have hdvd : (s j).1 ∣ S.1 := by
      have hSval : S.1 = ∏ i : Fin g.natDegree, (s i).1 :=
        map_prod P.primeCompl.subtype s Finset.univ
      rw [hSval]
      exact Finset.dvd_prod_of_mem (fun i ↦ (s i).1) (Finset.mem_univ j)
    exact isUnit_of_dvd_unit (map_dvd (algebraMap R B₀) hdvd)
      (IsLocalization.Away.algebraMap_isUnit S.1)
  let b : Fin g.natDegree → B₀ := fun j ↦ algebraMap R B₀ (r j) * ↑(hs_unit_B₀ j).unit⁻¹
  have hb_pt : ∀ j : Fin g.natDegree, ptB₀ (b j) = algebraMap κ Ω (g.coeff j) := fun j ↦ by
    have h1 : algebraMap R Ω (s j).1 ≠ 0 := by
      have : IsUnit (algebraMap R Ω (s j).1) := by
        have := (hs_unit_B₀ j).map ptB₀.toRingHom
        simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] using this
      exact this.ne_zero
    have hcomp_R : ∀ t : R, algebraMap R Ω t =
        algebraMap κ Ω (IsLocalRing.residue (Localization.AtPrime P) (algebraMap R _ t)) :=
      fun t ↦ by
        rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime P) Ω,
          IsScalarTower.algebraMap_apply (Localization.AtPrime P) κ Ω]; rfl
    apply mul_right_cancel₀ h1
    calc ptB₀ (b j) * algebraMap R Ω (s j).1
        = ptB₀ (b j) * ptB₀ (algebraMap R B₀ (s j).1) := by rw [ptB₀.commutes]
      _ = ptB₀ (b j * algebraMap R B₀ (s j).1) := (map_mul ptB₀ _ _).symm
      _ = ptB₀ (algebraMap R B₀ (r j)) := by
          simp only [b, mul_assoc, IsUnit.val_inv_mul, mul_one]
      _ = algebraMap R Ω (r j) := ptB₀.commutes (r j)
      _ = algebraMap κ Ω (IsLocalRing.residue _ (algebraMap R _ (r j))) := hcomp_R (r j)
      _ = algebraMap κ Ω (IsLocalRing.residue _ (IsLocalization.mk' _ (r j) (s j) *
            algebraMap R _ (s j).1)) := by rw [IsLocalization.mk'_spec]
      _ = algebraMap κ Ω (g.coeff j) * algebraMap R Ω (s j).1 := by
          rw [map_mul, map_mul, hrs j, ← hcomp_R (s j).1]
  let G : Polynomial B₀ := Polynomial.monicOfCoeff b
  have hG_monic : G.Monic := Polynomial.monic_monicOfCoeff b
  have hG_map : G.map ptB₀.toRingHom = g.map (algebraMap κ Ω) := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    by_cases hi : i < g.natDegree
    · rw [Polynomial.coeff_monicOfCoeff b ⟨i, hi⟩]; exact hb_pt ⟨i, hi⟩
    · push Not at hi
      by_cases heq : i = g.natDegree
      · subst heq; rw [Polynomial.coeff_monicOfCoeff_self, map_one, hgm.coeff_natDegree, map_one]
      · have hgt : g.natDegree < i := lt_of_le_of_ne hi (Ne.symm heq)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [Polynomial.natDegree_monicOfCoeff]; exact hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, map_zero]
  have heval_down : ∀ Q : Polynomial B₀,
      (Q.eval₂ nbhd.obj.hom.hom.toRingHom (ULift.up α)).down = (Q.map ptB₀.toRingHom).eval α :=
    fun Q ↦ by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
      let downHom : ULift.{u} Ω →+* Ω := ULift.ringEquiv.toRingHom
      change downHom (∑ i ∈ Finset.range (Q.natDegree + 1), _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow]; rfl
  have hroot : G.eval₂ nbhd.obj.hom.hom.toRingHom (ULift.up α) = 0 := by
    apply ULift.ext
    rw [heval_down G, hG_map, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]; rfl
  have hunit : IsUnit (G.derivative.eval₂ nbhd.obj.hom.hom.toRingHom (ULift.up α)) := by
    have hdown : (G.derivative.eval₂ nbhd.obj.hom.hom.toRingHom (ULift.up α)).down =
        (g.derivative.map (algebraMap κ Ω)).eval α := by
      rw [heval_down G.derivative, ← Polynomial.derivative_map, hG_map, Polynomial.derivative_map]
    have hne : (g.derivative.map (algebraMap κ Ω)).eval α ≠ 0 := by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hsep.aeval_derivative_ne_zero (minpoly.aeval κ α)
    have hunitΩ : IsUnit (ULift.ringEquiv (R := Ω)
        (G.derivative.eval₂ nbhd.obj.hom.hom.toRingHom (ULift.up α))) :=
      isUnit_iff_ne_zero.mpr (hdown.trans_ne hne)
    exact (MulEquiv.isUnit_map (ULift.ringEquiv (R := Ω))).mp hunitΩ
  obtain ⟨D, _, c, _, hpt⟩ := nbhd.exists_refinement_isRoot R Ω G hG_monic (ULift.up α) hroot hunit
  refine ⟨stage R Ω D c, ?_⟩
  rw [toTarget_stage_apply, Neighbourhood.point_apply, hpt]

/-- For every prime `x` of `R`, the canonical pointing `R_x^{sh} → ptSepClos R x` is surjective. -/
theorem toTarget_surjective_ptSepClos (R : Type u) [CommRing R] (x : PrimeSpectrum R) :
    Function.Surjective (toTarget R (ptSepClos R x)) :=
  have _ := isScalarTower_ptSepClos R x
  toTarget_surjective_atPrime R x.asIdeal (ptSepClos R x)

/-- If `toTarget R Ω : R_Ω^{sh} → Ω` is surjective, then `closedPointStalkMap R I Ω G` is
surjective for every étale abelian sheaf `G` on `Spec (R ⧸ I)`. -/
theorem surjective_closedPointStalkMap (R : Type u) [CommRing R] (I : Ideal R) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] [Algebra R Ω] [Algebra (R ⧸ I) Ω] [IsScalarTower R (R ⧸ I) Ω]
    (hsurj : Function.Surjective (toTarget R Ω)) (G : EtSh (R ⧸ I)) :
    Function.Surjective (closedPointStalkMap R I Ω G).hom := by
  classical
  let ΦR := shSitePoint R Ω; let ΦQ := shSitePoint (R ⧸ I) Ω
  let S := shRing R Ω ⧸ I.map (algebraMap R (shRing R Ω))
  have hkerI : I.map (algebraMap R (shRing R Ω)) ≤ RingHom.ker (toTarget R Ω).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]; intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, IsScalarTower.algebraMap_apply R (R ⧸ I) Ω,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  let quotToΩ : S →+* Ω := Ideal.Quotient.lift _ (toTarget R Ω).toRingHom fun _ h ↦ hkerI h
  have hquot_surj : Function.Surjective quotToΩ := fun ω ↦ by
    obtain ⟨x, hx⟩ := hsurj ω; exact ⟨Ideal.Quotient.mk _ x, hx⟩
  have _ : Nontrivial S := quotToΩ.domain_nontrivial
  have _ : HenselianLocalRing S :=
    (Ideal.Quotient.mk _).henselianLocalRing_of_surjective Ideal.Quotient.mk_surjective
  let _ : Algebra (R ⧸ I) S := RingHom.toAlgebra <|
    Ideal.Quotient.lift I ((Ideal.Quotient.mk _).comp (algebraMap R (shRing R Ω))) fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  have _ : IsLocalHom quotToΩ := .of_surjective _ hquot_surj
  let eRes : IsLocalRing.ResidueField S ≃ₐ[R ⧸ I] Ω :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (IsLocalRing.ResidueField.lift quotToΩ)
      ⟨RingHom.injective _, fun ω ↦ by
        obtain ⟨x, hx⟩ := hquot_surj ω; exact ⟨IsLocalRing.residue S x, hx⟩⟩)
      fun q ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        change toTarget R Ω (algebraMap R (shRing R Ω) r) =
          algebraMap (R ⧸ I) Ω (Ideal.Quotient.mk I r)
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (R ⧸ I) Ω,
          Ideal.Quotient.algebraMap_eq]
  intro germ
  obtain ⟨U, u, s, rfl⟩ := ΦQ.toPresheafFiber_jointly_surjective (P := G.obj) germ
  obtain ⟨M, i, _, hiU, hiu⟩ := exists_affineChartNbhd (R ⧸ I) Ω U u
  let fMU : nbhdToEtale M ⟶ U := MorphismProperty.Over.homMk i hiU
  have hfMU : ΦQ.fiber.map fMU (nbhdFiberPt M) = u := Over.OverMorphism.ext hiu
  let B := M.obj.left
  let sM : G.obj.obj (op (nbhdToEtale M)) := (G.obj.map fMU.op).hom s
  obtain ⟨ψ, hψ⟩ := (HenselianLocalRing.comp_bijective_of_algebra (R := R ⧸ I) (S := S)
    (A := B)).2 (eRes.symm.toAlgHom.comp M.point)
  have hψ_pt (b : B) : quotToΩ (ψ b) = M.point b := by
    have h1 := AlgHom.congr_fun hψ b
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1
    have h2 := congrArg eRes h1
    rw [AlgEquiv.apply_symm_apply] at h2
    exact (IsLocalRing.ResidueField.lift_residue_apply quotToΩ (ψ b)).symm.trans h2
  obtain ⟨n, π, hπ_surj, ⟨relSet, hrelSet⟩⟩ :=
    (inferInstance : Algebra.FinitePresentation (R ⧸ I) B).out
  choose y hy using fun j : Fin n ↦ Ideal.Quotient.mk_surjective (ψ (π (MvPolynomial.X j)))
  choose P hP using fun p : relSet ↦ MvPolynomial.map_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective p.1
  have haeval_mem (p : relSet) :
      MvPolynomial.aeval y (P p) ∈ I.map (algebraMap R (shRing R Ω)) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hkerp : π p.1 = 0 := by
      have hp : p.1 ∈ RingHom.ker π.toRingHom := hrelSet ▸ Ideal.subset_span p.2
      exact RingHom.mem_ker.mp hp
    have h1 : Ideal.Quotient.mk (I.map (algebraMap R (shRing R Ω)))
        (MvPolynomial.aeval y (P p)) =
        (MvPolynomial.aeval (fun j ↦ ψ (π (MvPolynomial.X j))) p.1) := by
      rw [← hP p]
      induction P p using MvPolynomial.induction_on with
      | C r =>
        simp only [MvPolynomial.aeval_C, MvPolynomial.map_C]
        rfl
      | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X f₁ j ih =>
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, ih, hy j]
    have h2 : MvPolynomial.aeval (fun j ↦ ψ (π (MvPolynomial.X j))) p.1 = ψ (π p.1) := by
      induction p.1 using MvPolynomial.induction_on with
      | C r => simp
      | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X f₁ j ih => simp [ih]
    rw [h1, h2, hkerp, map_zero]
  have hdecomp : ∀ p : relSet, ∃ (k : ℕ) (a : Fin k → R) (z : Fin k → shRing R Ω),
      (∀ t, a t ∈ I) ∧ MvPolynomial.aeval y (P p) =
        ∑ t : Fin k, z t * algebraMap R (shRing R Ω) (a t) := fun p ↦ by
    have hm := Submodule.mem_span_set.mp (haeval_mem p)
    obtain ⟨c, hc, hsum⟩ := hm
    let e := c.support.equivFin
    have hpre : ∀ t : Fin c.support.card, ∃ a ∈ I, algebraMap R (shRing R Ω) a = (e.symm t).1 :=
      fun t ↦ hc (e.symm t).2
    choose a ha ha_eq using hpre
    refine ⟨c.support.card, a, fun t ↦ c (e.symm t).1, ha, ?_⟩
    rw [← hsum, Finsupp.sum, ← Finset.sum_coe_sort c.support]
    refine (Fintype.sum_equiv e.symm _ _ fun t ↦ ?_).symm
    change c (e.symm t).1 * algebraMap R (shRing R Ω) (a t) = c (e.symm t).1 • (e.symm t).1
    rw [ha_eq t, smul_eq_mul]
  choose k a z ha hz using hdecomp
  let ι := Fin n ⊕ (Σ p : relSet, Fin (k p))
  let vals : ι → shRing R Ω := Sum.elim y (fun q ↦ z q.1 q.2)
  obtain ⟨N₀, v₀, hv₀⟩ := exists_stage_family R Ω vals
  let y₀ : Fin n → N₀.obj.left := fun j ↦ v₀ (Sum.inl j)
  let z₀ : ∀ p : relSet, Fin (k p) → N₀.obj.left := fun p t ↦ v₀ (Sum.inr ⟨p, t⟩)
  let δ : relSet → N₀.obj.left := fun p ↦
    MvPolynomial.aeval y₀ (P p) - ∑ t : Fin (k p), z₀ p t * algebraMap R N₀.obj.left (a p t)
  have hδ0 (p : relSet) : stage R Ω N₀ (δ p) = 0 := by
    dsimp only [δ]
    rw [map_sub, map_sum]
    have haev : stage R Ω N₀ (MvPolynomial.aeval y₀ (P p)) = MvPolynomial.aeval y (P p) := by
      induction P p using MvPolynomial.induction_on with
      | C r => simp
      | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X f₁ j ih =>
        rw [map_mul, map_mul, map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact congrArg (_ * ·) (hv₀ (Sum.inl j))
    rw [haev, hz p]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [map_mul, AlgHom.commutes]
    change vals (Sum.inr ⟨p, t⟩) * algebraMap R (shRing R Ω) (a p t) =
      stage R Ω N₀ (v₀ (Sum.inr ⟨p, t⟩)) * algebraMap R (shRing R Ω) (a p t)
    rw [hv₀ (Sum.inr ⟨p, t⟩)]
  have hkill : ∀ p : relSet, ∃ (N₁ : Neighbourhood R Ω) (f : N₀ ⟶ N₁),
      f.hom.left.hom (δ p) = 0 := fun p ↦ by
    let eqv := equivSmallModel.{u} (Neighbourhood R Ω)
    let _ : IsFiltered (SmallModel.{u} (Neighbourhood R Ω)) := IsFiltered.of_equivalence eqv
    let j₀ := eqv.functor.obj N₀
    let e₀ := eqv.unitIso.app N₀
    let x₀ : (diagram R Ω).obj j₀ := e₀.hom.hom.left.hom (δ p)
    have h0 : colimit.ι (diagram R Ω) j₀ x₀ =
        colimit.ι (diagram R Ω) j₀ (0 : (diagram R Ω).obj j₀) := by
      rw [map_zero]
      apply (ConcreteCategory.bijective_of_isIso (algebraIsoColimitDiagram R Ω).inv).1
      rw [map_zero]
      change ((algebraIsoColimitDiagram R Ω).inv.hom.comp
        (colimit.ι (diagram R Ω) j₀).hom) x₀ = 0
      rw [algebraIsoColimitDiagram_inv_comp_ι R Ω j₀, stage_hom_apply]
      exact hδ0 p
    obtain ⟨j₁, g₁, g₂, hg⟩ := (Concrete.colimit_rep_eq_iff_exists (diagram R Ω) x₀ 0).mp h0
    rw [map_zero] at hg
    exact ⟨eqv.inverse.obj j₁, e₀.hom ≫ eqv.inverse.map g₁, hg⟩
  have hkill_all : ∃ (N' : Neighbourhood R Ω) (f : N₀ ⟶ N'),
      ∀ p : relSet, f.hom.left.hom (δ p) = 0 := by
    have : ∀ (S : Finset relSet), ∃ (N' : Neighbourhood R Ω) (f : N₀ ⟶ N'),
        ∀ p ∈ S, f.hom.left.hom (δ p) = 0 := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => exact ⟨N₀, 𝟙 N₀, by simp⟩
      | @insert q S _ ih =>
        obtain ⟨N', f', hf'⟩ := ih
        obtain ⟨Nq, fq, hfq⟩ := hkill q
        let M' := IsFiltered.max N' Nq
        let g' : N' ⟶ M' := IsFiltered.leftToMax N' Nq
        let gq : Nq ⟶ M' := IsFiltered.rightToMax N' Nq
        let M'' := IsFiltered.coeq (f' ≫ g') (fq ≫ gq)
        let c : M' ⟶ M'' := IsFiltered.coeqHom (f' ≫ g') (fq ≫ gq)
        refine ⟨M'', (f' ≫ g') ≫ c, fun p hp ↦ ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hpS
        · rw [IsFiltered.coeq_condition (f' ≫ g') (fq ≫ gq)]
          change c.hom.left.hom (gq.hom.left.hom (fq.hom.left.hom (δ p))) = 0
          rw [hfq, map_zero, map_zero]
        · change c.hom.left.hom (g'.hom.left.hom (f'.hom.left.hom (δ p))) = 0
          rw [hf' p hpS, map_zero, map_zero]
    obtain ⟨N', f', hf'⟩ := this Finset.univ
    exact ⟨N', f', fun p ↦ hf' p (Finset.mem_univ p)⟩
  obtain ⟨N', f', hf'⟩ := hkill_all
  let A := N'.obj.left
  let _ : Algebra (R ⧸ I) (A ⊗[R] (R ⧸ I)) :=
    (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := R ⧸ I)).toRingHom.toAlgebra
  let yN : Fin n → A := fun j ↦ f'.hom.left.hom (y₀ j)
  let evalTens : MvPolynomial (Fin n) (R ⧸ I) →ₐ[R ⧸ I] A ⊗[R] (R ⧸ I) :=
    MvPolynomial.aeval (fun j ↦ yN j ⊗ₜ[R] (1 : R ⧸ I))
  have hker_le : RingHom.ker π.toRingHom ≤ RingHom.ker evalTens.toRingHom := by
    rw [← hrelSet, Ideal.span_le]; intro p hp
    change evalTens p = 0
    have h1 : evalTens p = (MvPolynomial.aeval yN (P ⟨p, hp⟩)) ⊗ₜ[R] (1 : R ⧸ I) := by
      have hgen (q : MvPolynomial (Fin n) R) :
          evalTens (MvPolynomial.map (Ideal.Quotient.mk I) q) =
            (MvPolynomial.aeval yN q) ⊗ₜ[R] (1 : R ⧸ I) := by
        induction q using MvPolynomial.induction_on with
        | C r =>
          simp only [MvPolynomial.map_C, evalTens, MvPolynomial.aeval_C]
          change (1 : A) ⊗ₜ[R] Ideal.Quotient.mk I r = (algebraMap R A r) ⊗ₜ[R] (1 : R ⧸ I)
          have hsm : algebraMap R A r = r • (1 : A) := by rw [Algebra.smul_def, mul_one]
          rw [hsm, TensorProduct.smul_tmul]; congr 1
          rw [Algebra.smul_def, mul_one]; rfl
        | add f₁ f₂ ih₁ ih₂ => simp only [map_add, TensorProduct.add_tmul, ih₁, ih₂]
        | mul_X f₁ j ih =>
          simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, ih, evalTens]
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have hpeq := hP ⟨p, hp⟩
      exact (congrArg evalTens hpeq.symm).trans (hgen (P ⟨p, hp⟩))
    rw [h1]
    have hrel : MvPolynomial.aeval yN (P ⟨p, hp⟩) =
        ∑ t : Fin (k ⟨p, hp⟩), f'.hom.left.hom (z₀ ⟨p, hp⟩ t) * algebraMap R A (a ⟨p, hp⟩ t) := by
      have h0 := hf' ⟨p, hp⟩
      dsimp only [δ] at h0
      rw [map_sub, map_sum] at h0
      have haev : f'.hom.left.hom (MvPolynomial.aeval y₀ (P ⟨p, hp⟩)) =
          MvPolynomial.aeval yN (P ⟨p, hp⟩) := by
        induction P ⟨p, hp⟩ using MvPolynomial.induction_on with
        | C r => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; exact f'.hom.left.hom.commutes r
        | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | mul_X f₁ j ih => simp [ih, yN]
      rw [haev] at h0
      refine sub_eq_zero.mp ?_
      simpa only [map_mul, AlgHom.commutes] using h0
    rw [hrel, TensorProduct.sum_tmul]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hsm : f'.hom.left.hom (z₀ ⟨p, hp⟩ t) * algebraMap R A (a ⟨p, hp⟩ t) =
        a ⟨p, hp⟩ t • f'.hom.left.hom (z₀ ⟨p, hp⟩ t) := by
      rw [Algebra.smul_def, mul_comm]
    rw [hsm, TensorProduct.smul_tmul]
    have ha0 : a ⟨p, hp⟩ t • (1 : R ⧸ I) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (ha ⟨p, hp⟩ t)
    rw [ha0, TensorProduct.tmul_zero]
  let φ : B →ₐ[R ⧸ I] A ⊗[R] (R ⧸ I) :=
    (Ideal.Quotient.liftₐ (RingHom.ker π.toRingHom) evalTens fun _ h ↦ hker_le h).comp
      (Ideal.quotientKerAlgEquivOfSurjective hπ_surj).symm.toAlgHom
  have hφ_π (q : MvPolynomial (Fin n) (R ⧸ I)) : φ (π q) = evalTens q := by
    have hinv : (Ideal.quotientKerAlgEquivOfSurjective hπ_surj).symm (π q) =
        Ideal.Quotient.mk _ q :=
      (Ideal.quotientKerAlgEquivOfSurjective hπ_surj).injective (by simp)
    change Ideal.Quotient.liftₐ (RingHom.ker π.toRingHom) evalTens (fun _ h ↦ hker_le h)
      ((Ideal.quotientKerAlgEquivOfSurjective hπ_surj).symm (π q)) = evalTens q
    rw [hinv]; exact Ideal.Quotient.liftₐ_apply _ _ _ _
  let pB : A ⊗[R] (R ⧸ I) →ₐ[R ⧸ I] Ω :=
    { toRingHom := (Algebra.TensorProduct.lift N'.point
        (IsScalarTower.toAlgHom R (R ⧸ I) Ω) (fun _ _ ↦ Commute.all _ _)).toRingHom
      commutes' := fun q ↦ by
        change Algebra.TensorProduct.lift N'.point (IsScalarTower.toAlgHom R (R ⧸ I) Ω)
          (fun _ _ ↦ Commute.all _ _) (1 ⊗ₜ[R] q) = algebraMap (R ⧸ I) Ω q
        simp }
  have hpB_φ : pB.comp φ = M.point := by
    ext b; obtain ⟨q, rfl⟩ := hπ_surj b
    rw [AlgHom.comp_apply, hφ_π]
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X f₁ j ih =>
      simp only [map_mul, MvPolynomial.aeval_X, evalTens, ih]
      congr 1
      change Algebra.TensorProduct.lift N'.point (IsScalarTower.toAlgHom R (R ⧸ I) Ω)
        (fun _ _ ↦ Commute.all _ _) (yN j ⊗ₜ[R] (1 : R ⧸ I)) = M.point (π (MvPolynomial.X j))
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, ← hψ_pt (π (MvPolynomial.X j)), ← hy j]
      change N'.point (f'.hom.left.hom (y₀ j)) = toTarget R Ω (y j)
      rw [Neighbourhood.point_hom_apply, ← toTarget_stage_apply R Ω N₀ (y₀ j)]
      exact congrArg (toTarget R Ω) (hv₀ (Sum.inl j))
  let ePB : ((closedPointBaseChange R I).obj (nbhdToEtale N')).left ≅
      specScheme (A ⊗[R] (R ⧸ I)) :=
    ((Over.forget _).mapIso
      ((closedPointHom R I).smallEtaleBaseChangeCompForgetIso.app (nbhdToEtale N'))) ≪≫
      pullbackSpecIso R A (R ⧸ I)
  let hNM : (closedPointBaseChange R I).obj (nbhdToEtale N') ⟶ nbhdToEtale M :=
    MorphismProperty.Over.homMk (ePB.hom ≫ specHom φ.toRingHom) (by
      let isoN' := (closedPointHom R I).smallEtaleBaseChangeCompForgetIso.app (nbhdToEtale N')
      have h1 : specHom φ.toRingHom ≫ (nbhdToEtale M).hom =
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) :=
        (specHom_comp _ _).trans (specHom_eq fun q ↦ φ.commutes q)
      refine (Category.assoc ePB.hom (specHom φ.toRingHom) (nbhdToEtale M).hom).trans ?_
      refine (Category.assoc isoN'.hom.left (pullbackSpecIso R A (R ⧸ I)).hom _).trans ?_
      have h2 : (pullbackSpecIso R A (R ⧸ I)).hom ≫ (specHom φ.toRingHom ≫ (nbhdToEtale M).hom) =
          pullback.snd (specHom (algebraMap R A)) (closedPointHom R I) :=
        (congrArg ((pullbackSpecIso R A (R ⧸ I)).hom ≫ ·) h1).trans
          (pullbackSpecIso_hom_snd R A (R ⧸ I))
      exact (congrArg (isoN'.hom.left ≫ ·) h2).trans (Over.w isoN'.hom))
  have hhNM_pt : ΦQ.fiber.map hNM (closedPointFiberPt R I Ω (nbhdToEtale N') (nbhdFiberPt N')) =
      nbhdFiberPt M := by
    apply Over.OverMorphism.ext
    dsimp only [GrothendieckTopology.Point.fiber, hNM]
    refine (Category.assoc (closedPointFiberPt R I Ω (nbhdToEtale N') (nbhdFiberPt N')).left
      ePB.hom (specHom φ.toRingHom)).symm.trans ?_
    have hpB_eq : (closedPointFiberPt R I Ω (nbhdToEtale N') (nbhdFiberPt N')).left ≫ ePB.hom =
        specHom pB.toRingHom := by
      let isoN' := (closedPointHom R I).smallEtaleBaseChangeCompForgetIso.app (nbhdToEtale N')
      have hih : isoN'.inv.left ≫ isoN'.hom.left = 𝟙 _ :=
        congrArg Over.Hom.left
          ((closedPointHom R I).smallEtaleBaseChangeCompForgetIso.inv_hom_id_app (nbhdToEtale N'))
      let pl := pullback.lift (nbhdFiberPt N').left (specHom (algebraMap (R ⧸ I) Ω))
        ((Over.w (nbhdFiberPt N')).trans
          ((specHom_eq (fun r ↦ IsScalarTower.algebraMap_apply R (R ⧸ I) Ω r)).trans
            (specHom_comp (Ideal.Quotient.mk I) (algebraMap (R ⧸ I) Ω)).symm))
      have hstep : (closedPointFiberPt R I Ω (nbhdToEtale N') (nbhdFiberPt N')).left ≫ ePB.hom =
          pl ≫ (pullbackSpecIso R A (R ⧸ I)).hom := by
        refine (Category.assoc pl isoN'.inv.left _).trans ?_
        refine congrArg (pl ≫ ·) ?_
        exact (Category.assoc isoN'.inv.left isoN'.hom.left _).symm.trans
          ((congrArg (· ≫ (pullbackSpecIso R A (R ⧸ I)).hom) hih).trans (Category.id_comp _))
      rw [hstep]
      apply (cancel_mono (pullbackSpecIso R A (R ⧸ I)).inv).mp
      refine (Category.assoc pl (pullbackSpecIso R A (R ⧸ I)).hom
        (pullbackSpecIso R A (R ⧸ I)).inv).trans ?_
      refine (congrArg (pl ≫ ·) (Iso.hom_inv_id (pullbackSpecIso R A (R ⧸ I)))).trans ?_
      refine (Category.comp_id pl).trans ?_
      apply pullback.hom_ext
      · refine (pullback.lift_fst _ _ _).trans ?_
        refine (specHom_eq (f := N'.point.toRingHom)
          (g := pB.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom) fun x ↦ by
          change N'.point x = pB (x ⊗ₜ[R] (1 : R ⧸ I)); simp [pB]).trans ?_
        refine (specHom_comp _ _).symm.trans ?_
        exact (congrArg (specHom pB.toRingHom ≫ ·)
          (pullbackSpecIso_inv_fst R A (R ⧸ I)).symm).trans (Category.assoc _ _ _).symm
      · refine (pullback.lift_snd _ _ _).trans ?_
        refine (specHom_eq (f := algebraMap (R ⧸ I) Ω)
          (g := pB.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom) fun x ↦ by
          change algebraMap (R ⧸ I) Ω x = pB ((1 : A) ⊗ₜ[R] x); simp [pB]).trans ?_
        refine (specHom_comp _ _).symm.trans ?_
        exact (congrArg (specHom pB.toRingHom ≫ ·)
          (pullbackSpecIso_inv_snd R A (R ⧸ I)).symm).trans (Category.assoc _ _ _).symm
    rw [hpB_eq]
    exact (specHom_comp _ _).trans (specHom_eq fun b ↦ AlgHom.congr_fun hpB_φ b)
  let sN : ((closedPointPushforward R I).obj G).obj.obj (op (nbhdToEtale N')) :=
    (G.obj.map hNM.op).hom sM
  refine ⟨(ΦR.toPresheafFiber (nbhdToEtale N') (nbhdFiberPt N')
    ((closedPointPushforward R I).obj G).obj).hom sN, ?_⟩
  rw [closedPointStalkMap_toPresheafFiber]
  have hw1 := ConcreteCategory.congr_hom (ΦQ.toPresheafFiber_w (P := G.obj) hNM
    (closedPointFiberPt R I Ω (nbhdToEtale N') (nbhdFiberPt N'))) sM
  simp only [ConcreteCategory.comp_apply] at hw1; rw [hhNM_pt] at hw1
  have hw2 := ConcreteCategory.congr_hom (ΦQ.toPresheafFiber_w (P := G.obj) fMU (nbhdFiberPt M)) s
  simp only [ConcreteCategory.comp_apply] at hw2; rw [hfMU] at hw2
  exact hw1.trans hw2

/-- For `x : PrimeSpectrum R` with `I ≤ x.asIdeal`, the stalk comparison
`closedPointStalkMap R I (ptSepClos R x) G` is an isomorphism. -/
theorem isIso_closedPointStalkMap (R : Type u) [CommRing R] (I : Ideal R) (x : PrimeSpectrum R)
    (hI : I ≤ x.asIdeal) (G : EtSh (R ⧸ I)) :
    let _ : Algebra (R ⧸ I) (ptSepClos R x) := RingHom.toAlgebra <|
      Ideal.Quotient.lift I (algebraMap R (ptSepClos R x)) fun _ ha ↦
        RingHom.mem_ker.mp ((ker_algebraMap_ptSepClos R x).symm ▸ hI ha)
    have _ : IsScalarTower R (R ⧸ I) (ptSepClos R x) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ (Ideal.Quotient.lift_mk I _ _).symm
    IsIso (closedPointStalkMap R I (ptSepClos R x) G) := by
  intro _ _
  exact isIso_of_bijective_addCommGrp _
    ⟨injective_closedPointStalkMap R I (ptSepClos R x) G,
      surjective_closedPointStalkMap R I (ptSepClos R x) (toTarget_surjective_ptSepClos R x) G⟩

/-- For every ideal `I ⊆ R`, `closedPointPushforward R I` preserves epimorphisms. -/
instance closedPointPushforward_preservesEpimorphisms (R : Type u) [CommRing R] (I : Ideal R) :
    (closedPointPushforward R I).PreservesEpimorphisms where
  preserves {G₁ G₂} f _ := by
    have hC : Limits.IsZero (cokernel ((closedPointPushforward R I).map f)) :=
      isZero_of_forall_ptGeomHom fun x ↦ by
        let fib := (shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})
        by_cases hI : I ≤ x.asIdeal
        · let _ : Algebra (R ⧸ I) (ptSepClos R x) := RingHom.toAlgebra <|
            Ideal.Quotient.lift I (algebraMap R (ptSepClos R x)) fun _ ha ↦
              RingHom.mem_ker.mp ((ker_algebraMap_ptSepClos R x).symm ▸ hI ha)
          have _ : IsScalarTower R (R ⧸ I) (ptSepClos R x) :=
            IsScalarTower.of_algebraMap_eq fun _ ↦ (Ideal.Quotient.lift_mk I _ _).symm
          have _ : IsIso (closedPointStalkMap R I (ptSepClos R x) G₁) :=
            isIso_closedPointStalkMap R I x hI G₁
          have _ : IsIso (closedPointStalkMap R I (ptSepClos R x) G₂) :=
            isIso_closedPointStalkMap R I x hI G₂
          let fibQ := (shSitePoint (R ⧸ I) (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})
          have hsq : fib.map ((closedPointPushforward R I).map f) ≫
              closedPointStalkMap R I (ptSepClos R x) G₂ =
              closedPointStalkMap R I (ptSepClos R x) G₁ ≫ fibQ.map f := by
            apply (shSitePoint R (ptSepClos R x)).presheafFiber_hom_ext
            intro U u; ext s
            have hnatR := ConcreteCategory.congr_hom
              ((shSitePoint R (ptSepClos R x)).toPresheafFiber_naturality
                ((closedPointPushforward R I).map f).hom U u) s
            have hnatQ := ConcreteCategory.congr_hom
              ((shSitePoint (R ⧸ I) (ptSepClos R x)).toPresheafFiber_naturality f.hom
                ((closedPointBaseChange R I).obj U)
                (closedPointFiberPt R I (ptSepClos R x) U u)) s
            simp only [ConcreteCategory.comp_apply] at hnatR hnatQ
            have h1 := congrArg (closedPointStalkMap R I (ptSepClos R x) G₂).hom hnatR
            have h2 := closedPointStalkMap_toPresheafFiber R I (ptSepClos R x) G₂ U u
              ((((closedPointPushforward R I).map f).hom.app (op U)).hom s)
            have h3 := congrArg (fibQ.map f).hom
              (closedPointStalkMap_toPresheafFiber R I (ptSepClos R x) G₁ U u s).symm
            exact h1.trans (h2.trans (hnatQ.symm.trans h3))
          have hEpiComp : Epi (fib.map ((closedPointPushforward R I).map f) ≫
              closedPointStalkMap R I (ptSepClos R x) G₂) := by
            rw [hsq]; exact epi_comp _ _
          have hEpi : Epi (fib.map ((closedPointPushforward R I).map f)) := by
            have hfac : (fib.map ((closedPointPushforward R I).map f) ≫
                closedPointStalkMap R I (ptSepClos R x) G₂) ≫
                inv (closedPointStalkMap R I (ptSepClos R x) G₂) =
                fib.map ((closedPointPushforward R I).map f) := by simp
            rw [← hfac]; exact epi_comp _ _
          exact AddCommGrpCat.isZero_iff_subsingleton.mp ((Limits.isZero_zero _).of_iso
            ((PreservesCokernel.iso fib ((closedPointPushforward R I).map f)).trans
              (cokernel.ofEpi (fib.map ((closedPointPushforward R I).map f)))))
        · have hnot : ¬ I ≤ RingHom.ker (algebraMap R (ptSepClos R x)) := by
            rwa [ker_algebraMap_ptSepClos R x]
          have _ : Subsingleton (fib.obj ((closedPointPushforward R I).obj G₂)) :=
            AddCommGrpCat.isZero_iff_subsingleton.mp
              (isZero_stalk_closedPointPushforward_of_ne R I G₂ (ptSepClos R x) hnot)
          have hEpi : Epi (fib.map ((closedPointPushforward R I).map f)) := by
            rw [AddCommGrpCat.epi_iff_surjective]
            intro y; exact ⟨0, Subsingleton.elim _ _⟩
          exact AddCommGrpCat.isZero_iff_subsingleton.mp ((Limits.isZero_zero _).of_iso
            ((PreservesCokernel.iso fib ((closedPointPushforward R I).map f)).trans
              (cokernel.ofEpi (fib.map ((closedPointPushforward R I).map f)))))
    exact Preadditive.epi_of_cokernel_zero (hC.eq_of_tgt _ _)

/-- For ANY ring homomorphism `φ : R →+* S` whose small étale pushforward `(specHom φ)_*`
preserves epimorphisms, étale cohomology is preserved in ALL degrees `p ≥ 0`:
`H^p(Spec R, (specHom φ)_* G) ≃+ H^p(Spec S, G)`. -/
@[expose] def exactPushforwardCohomologyAddEquiv {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) [((specHom φ).smallEtalePushforward AddCommGrpCat.{u}).PreservesEpimorphisms]
    (G : EtSh S) (p : ℕ) :
    Sheaf.H (((specHom φ).smallEtalePushforward AddCommGrpCat.{u}).obj G) p ≃+ Sheaf.H G p :=
  let f := specHom φ
  let adj := f.smallEtaleAdjunction AddCommGrpCat.{u}
  let _ : (f.smallEtalePushforward AddCommGrpCat.{u}).Additive :=
    Functor.additive_of_preserves_binary_products _
  let _ : (f.smallEtalePullback AddCommGrpCat.{u}).Additive :=
    Functor.additive_of_preserves_binary_products _
  let _ : (f.smallEtalePushforward AddCommGrpCat.{u}).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  let _ : PreservesFiniteColimits (f.smallEtalePushforward AddCommGrpCat.{u}) :=
    Functor.preservesFiniteColimits_of_preservesHomology _
  let eConst : (f.smallEtalePullback AddCommGrpCat.{u}).obj (constInt R) ≅ constInt S :=
    have _ : f.smallEtaleBaseChange.Final := final_of_representablyFlat _
    have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
        (specScheme R).smallEtaleTopology (specScheme S).smallEtaleTopology).IsRightAdjoint :=
      f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
    f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (specScheme R).smallEtaleTopology (specScheme S).smallEtaleTopology
      (AddCommGrpCat.of (ULift.{u} ℤ))
  let ePre : Abelian.Ext ((f.smallEtalePullback AddCommGrpCat.{u}).obj (constInt R)) G p ≃+
      Abelian.Ext (constInt S) G p :=
    { toFun := fun x ↦ (Abelian.Ext.mk₀ eConst.inv).comp x (zero_add p)
      invFun := fun y ↦ (Abelian.Ext.mk₀ eConst.hom).comp y (zero_add p)
      left_inv := fun x ↦ by
        dsimp only
        rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add p) (zero_add p),
          Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Abelian.Ext.mk₀_id_comp]
      right_inv := fun y ↦ by
        dsimp only
        rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add p) (zero_add p),
          Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.mk₀_id_comp]
      map_add' := fun x₁ x₂ ↦ Abelian.Ext.comp_add _ _ _ (zero_add p) }
  (adj.extEquiv (X := constInt R) (Y := G) (n := p)).symm.trans ePre

/-- Exactness of affine closed-immersion pushforward on small étale cohomology: for EVERY ideal
`I ⊆ R`, EVERY sheaf `G` on `Spec (R ⧸ I)`, and EVERY `p ≥ 0`,
`H^p(Spec R, i_{I,*} G) ≃+ H^p(Spec (R ⧸ I), G)`. -/
@[expose] def closedPointPushforwardCohomologyAddEquiv (R : Type u) [CommRing R] (I : Ideal R)
    (G : EtSh (R ⧸ I)) (p : ℕ) :
    Sheaf.H ((closedPointPushforward R I).obj G) p ≃+ Sheaf.H G p :=
  have _ : ((specHom (Ideal.Quotient.mk I)).smallEtalePushforward
      AddCommGrpCat.{u}).PreservesEpimorphisms :=
    closedPointPushforward_preservesEpimorphisms R I
  exactPushforwardCohomologyAddEquiv (Ideal.Quotient.mk I) G p

end ClosedImmersionExactness

end PaperLib.NumberTheory.Iwasawa.EtaleDim.ClosedImmersionExact
