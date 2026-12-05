/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.FiniteBaseChange
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.LineBaseChange
public import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.ExactSequence
public import PaperLib.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Polynomial.Basic
import PaperLib.AlgebraicGeometry.AffineSpace.PolynomialPicard.Picard
import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleAffineAcyclicity
import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleCurveAffine
import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleCurveBase
import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.SchemeHilbert90
import PaperLib.AlgebraicGeometry.Picard.Affine
import TauCeti.Algebra.Category.Grp.IsSheafFor
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.StrictHenselization.Field
import TauCeti.RingTheory.StrictHenselization.Henselian
import TauCeti.RingTheory.StrictHenselization.Local
import TauCeti.RingTheory.StrictHenselization.MaximalIdeal

/-!
# Curve Base Change, `𝔸¹`-Homotopy Invariance, and Unconditional Line-Cohomology Foundations

Unconditional small-étale curve cohomology and base-change results on `Scheme.smallEtaleTopology`
with `Sheaf.H`: (1) `ℓ`-torsion `𝔸¹`-homotopy invariance over fields and `0`-dimensional / Artinian
strictly Henselian local rings (SGA 4 XV 2.2); (2) punctured affine line `H^{q+2} = 0`; (3) Hilbert
90, curve Brauer vanishing, `h90A`/`h90k`/`hBrk` discharge in `LineBaseChange`, and
`H¹_ét(Spec A[X], μ_ℓ) = 0`; (4) ground witnesses (`ℚ`, `DualNumber ℂ`, `PowerSeries ℂ`) and
Artin–Schreier sharpness. Proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References
* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 3, Exposés XI, XII, XV, XVI (1973).
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Ch. VI §2 and §4.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open Category (assoc id_comp comp_id)
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open scoped AlgebraicGeometry.Scheme Polynomial

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

private abbrev Ab := AddCommGrpCat.{u}

private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

private abbrev crH := @CommRingCat.ofHom.{u}

private abbrev oMk := @MorphismProperty.Over.homMk

private abbrev etMk := @Scheme.Etale.mk.{u}

private abbrev ptEt := @Scheme.pointSmallEtale.{u}

private abbrev eB {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePullback Ab.{u}

private abbrev eF {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePushforward Ab.{u}

private abbrev eA {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleAdjunction Ab.{u}

private abbrev sbc {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleBaseChange

private abbrev sbcP {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f

private abbrev pbI {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f

private lemma eA_eq_cb {X Y : Scheme.{u}} (f : X ⟶ Y) :
    eA f = PaperLib.EtaleCohomology.smallEtaleAdjunction Ab.{u} f := f.smallEtaleAdjunction_def _

private lemma pbI_inv_fst_cb {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) {T : Scheme.{u}}
    (u : T ⟶ pullback f V.hom) :
    (u ≫ (pbI f V).inv) ≫ ((sbc f).obj V).hom = u ≫ pullback.fst f V.hom := by
  rw [assoc, ← PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_fst f V,
    Iso.inv_hom_id_assoc]

private lemma pbI_inv_snd_cb {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) {T : Scheme.{u}}
    (u : T ⟶ pullback f V.hom) : (u ≫ (pbI f V).inv) ≫ sbcP f V = u ≫ pullback.snd f V.hom := by
  dsimp only [sbcP]
  rw [assoc, ← PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_snd f V,
    Iso.inv_hom_id_assoc]

private lemma isUnit_nat_map_cb {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (hn : IsUnit (n : R)) : IsUnit (n : S) := by simpa only [map_natCast] using hn.map φ

private lemma neZero_of_isUnit_nat {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : IsUnit (n : R)) : n ≠ 0 := by rintro rfl; simp at hn

private def sheafHMapIsoEquiv {X : Scheme.{u}} {F G : EtSh.{u} X} (e : F ≅ G) (q : ℕ) :
    F.H q ≃+ G.H q := ((Sheaf.functorH X.smallEtaleTopology q).mapIso e).addCommGroupIsoToAddEquiv

private def polyTensorEquiv (K L : Type u) [CommRing K] [CommRing L] [Algebra K L] :
    (K[X] ⊗[K] L) ≃+* L[X] := by
  let f : (K[X] ⊗[K] L) →ₐ[K] L[X] :=
    Algebra.TensorProduct.lift (Polynomial.mapAlgHom (Algebra.ofId K L))
      ((Polynomial.CAlgHom (R := L)).restrictScalars K) (fun _ _ ↦ Commute.all _ _)
  let g : L[X] →+* (K[X] ⊗[K] L) :=
    Polynomial.eval₂RingHom
      (Algebra.TensorProduct.includeRight (R := K) (A := K[X]) (B := L)).toRingHom
      (Polynomial.X ⊗ₜ[K] (1 : L))
  refine RingEquiv.ofRingHom f.toRingHom g ?_ ?_
  · apply Polynomial.ringHom_ext
    · intro c; change f (Polynomial.eval₂ _ _ (Polynomial.C c)) = Polynomial.C c
      rw [Polynomial.eval₂_C]; change f ((1 : K[X]) ⊗ₜ[K] c) = Polynomial.C c
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
    · change f (Polynomial.eval₂ _ _ Polynomial.X) = Polynomial.X
      rw [Polynomial.eval₂_X, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      exact Polynomial.map_X (algebraMap K L)
  · apply RingHom.ext; intro z
    refine TensorProduct.inductionOn z (fun p a ↦ ?_) (fun u v hu hv ↦ by
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at hu hv ⊢; rw [hu, hv])
    have hp : ∀ q : K[X], g (Polynomial.map (algebraMap K L) q) = q ⊗ₜ[K] (1 : L) := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp [Polynomial.map_add, map_add, TensorProduct.add_tmul, h₁, h₂]
      | monomial m c =>
        simp only [Polynomial.map_monomial, g, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_monomial]
        change ((1 : K[X]) ⊗ₜ[K] algebraMap K L c) * (Polynomial.X ⊗ₜ[K] (1 : L)) ^ m =
          Polynomial.monomial m c ⊗ₜ[K] (1 : L)
        rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def,
          Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]
    change g (f (p ⊗ₜ[K] a)) = p ⊗ₜ[K] a; rw [Algebra.TensorProduct.lift_tmul]
    change g (Polynomial.map (algebraMap K L) p * Polynomial.C a) = p ⊗ₜ[K] a; rw [map_mul, hp p]
    change (p ⊗ₜ[K] (1 : L)) * Polynomial.eval₂ _ _ (Polynomial.C a) = p ⊗ₜ[K] a
    rw [Polynomial.eval₂_C]; change (p ⊗ₜ[K] (1 : L)) * ((1 : K[X]) ⊗ₜ[K] a) = p ⊗ₜ[K] a
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private def polyLocTensorEquiv (k L : Type u) [Field k] [Field L] [Algebra k L] (p : k[X]) :
    TensorProduct k L (Localization.Away p) ≃+* Localization.Away (p.map (algebraMap k L)) := by
  let R := Localization.Away p; let RL := Localization.Away (p.map (algebraMap k L))
  let f : TensorProduct k L R →ₐ[L] RL :=
    Algebra.TensorProduct.lift (Algebra.ofId L RL)
      (IsLocalization.Away.liftAlgHom (S := R) p
        (f := (IsScalarTower.toAlgHom k L[X] RL).comp (Polynomial.mapAlgHom (Algebra.ofId k L)))
        (by simpa using IsLocalization.Away.algebraMap_isUnit (p.map (algebraMap k L))))
      fun _ _ ↦ .all _ _
  let gP : L[X] →ₐ[L] TensorProduct k L R :=
    Polynomial.aeval ((1 : L) ⊗ₜ[k] algebraMap k[X] R Polynomial.X)
  have hgP_map (q : k[X]) :
      gP (q.map (algebraMap k L)) = (1 : L) ⊗ₜ[k] algebraMap k[X] R q := by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp [Polynomial.map_add, map_add, TensorProduct.tmul_add, h₁, h₂]
    | monomial m c =>
      simp only [Polynomial.map_monomial, gP, Polynomial.aeval_monomial]
      change (algebraMap k L c ⊗ₜ[k] (1 : R)) *
          ((1 : L) ⊗ₜ[k] algebraMap k[X] R Polynomial.X) ^ m =
        (1 : L) ⊗ₜ[k] algebraMap k[X] R (Polynomial.monomial m c)
      rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def,
        IsScalarTower.algebraMap_apply k k[X] R, Polynomial.algebraMap_eq, ← map_pow, ← map_mul,
        Polynomial.C_mul_X_pow_eq_monomial]
  let g : RL →ₐ[L] TensorProduct k L R :=
    IsLocalization.Away.liftAlgHom (p.map (algebraMap k L)) (f := gP) (by
      rw [hgP_map]; exact (IsLocalization.Away.algebraMap_isUnit (S := R) p).map
        (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := R)))
  refine (AlgEquiv.ofAlgHom f g ?_ ?_).toRingEquiv
  · exact AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers
      (p.map (algebraMap k L))) <| Polynomial.ringHom_ext' (RingHom.ext fun c ↦ by
        change f (g (algebraMap L[X] RL (Polynomial.C c))) = algebraMap L[X] RL (Polynomial.C c)
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply L L[X],
          g.commutes, f.commutes]) (by simp [f, g, gP])
  · exact Algebra.TensorProduct.ext (AlgHom.ext fun c ↦ by
        change g (f (algebraMap L _ c)) = algebraMap L _ c; rw [f.commutes, g.commutes]) <|
      AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers p) <|
        Polynomial.ringHom_ext' (RingHom.ext fun c ↦ by
          have hfC : f ((1 : L) ⊗ₜ[k] algebraMap k[X] R (Polynomial.C c)) =
              algebraMap L RL (algebraMap k L c) := by
            simp only [f, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
              IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
            exact (((IsScalarTower.toAlgHom k L[X] RL).comp
              (Polynomial.mapAlgHom (Algebra.ofId k L))).commutes c).trans
              (IsScalarTower.algebraMap_apply k L RL c)
          change g (f ((1 : L) ⊗ₜ[k] algebraMap k[X] R (Polynomial.C c))) =
            (1 : L) ⊗ₜ[k] algebraMap k[X] R (Polynomial.C c)
          rw [hfC, g.commutes]
          change algebraMap k L c ⊗ₜ[k] (1 : R) = (1 : L) ⊗ₜ[k] algebraMap k[X] R (Polynomial.C c)
          rw [← mul_one (algebraMap k L c), ← Algebra.smul_def, TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply k k[X] R,
            Polynomial.algebraMap_eq]) (by simp [f, g, gP])

/-! ### Section 1: `𝔸¹`-Homotopy Invariance and Base Change over Fields and `0`-Dim Local Rings -/

section AffineLineHomotopyInvariance

private lemma smallEtaleSection_eq_zero_of_stalks_eq_zero {X : Scheme.{u}} (H : EtSh.{u} X)
    (V : X.Etale) (δ : H.obj.obj (op V))
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (w : Spec (.of Ω) ⟶ V.left),
      (ptEt (w ≫ V.hom)).toPresheafFiber V (Over.homMk w rfl) H.obj δ = 0) : δ = 0 := by
  have hloc (x : V.left) :
      ∃ (W : X.Etale) (g : W ⟶ V), x ∈ Set.range g.left ∧ H.obj.map g.op δ = 0 := by
    let Ω := AlgebraicClosure (V.left.residueField x)
    let w : Spec (.of Ω) ⟶ V.left :=
      Spec.map (crH (algebraMap (V.left.residueField x) Ω)) ≫ V.left.fromSpecResidueField x
    have hw0 : w default = x := (Scheme.fromSpecResidueField_apply x _).trans rfl
    obtain ⟨W, g, v, hv, hzero⟩ := ((ptEt (w ≫ V.hom)).toPresheafFiber_eq_iff' V
      (Over.homMk w rfl) δ 0).mp ((h Ω w).trans (map_zero _).symm)
    let pt : Spec (.of Ω) := default
    refine ⟨W, g, ⟨v.left pt, ?_⟩, hzero.trans (map_zero _)⟩
    exact (cA (fun φ : Over.mk (w ≫ V.hom) ⟶ _ ↦ φ.left pt) hv).trans hw0
  choose W g hgx hg0 using hloc
  have hcov : ⋃ x : V.left, Set.range (g x).left = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hgx x⟩
  have hsh : Presieve.IsSheafFor (H.obj ⋙ forget Ab.{u}) (Presieve.ofArrows W g) :=
    (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff (Presieve.ofArrows W g) H.obj).mpr
      fun E ↦ (Presieve.isSheafFor_iff_generate _).2 (H.property E.unop _
        ((Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr hcov))
  obtain ⟨_, -, huniq⟩ := (Presieve.isSheafFor_arrows_iff (H.obj ⋙ forget Ab.{u}) g).mp hsh
    (fun _ ↦ (0 : H.obj.obj (op (W _))))
    (fun _ _ _ h₁ h₂ _ ↦ (map_zero (H.obj.map h₁.op).hom).trans
      (map_zero (H.obj.map h₂.op).hom).symm)
  exact (huniq δ hg0).trans (huniq 0 fun x ↦ map_zero (H.obj.map (g x).op).hom).symm

private lemma locallyConstant_eval_eq_zero_of_stalk_zero {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (M : Type u) [AddCommGroup M] (x : Spec (.of Ω) ⟶ X)
    (c : LocallyConstant X M)
    (h0 : (ptEt x).toPresheafFiber (etMk (𝟙 X)) (Over.homMk x (comp_id _))
      (X.smallEtaleLocallyConstantAb M).obj c = 0) :
    c (x default) = 0 := by
  obtain ⟨W, g, vW, hvW, hzero⟩ := ((ptEt x).toPresheafFiber_eq_iff' (etMk (𝟙 X))
    (Over.homMk x (comp_id _)) (P := (X.smallEtaleLocallyConstantAb M).obj) c 0).mp
    (by rw [h0, map_zero])
  let pt : Spec (.of Ω) := default
  have hpt : g.left (vW.left pt) = x pt := cA (fun φ : Over.mk x ⟶ _ ↦ φ.left pt) hvW
  have h1 := cA (fun f : LocallyConstant W.left M ↦ f (vW.left pt)) hzero
  change c (g.left (vW.left pt)) = 0 at h1; rwa [hpt] at h1

private lemma toPresheafFiber_eq_zero_of_eq {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {x y : Spec (.of Ω) ⟶ X} (hxy : x = y) (U : X.Etale) (u : (ptEt x).fiber.obj U)
    (v : (ptEt y).fiber.obj U) (huv : u.left = v.left) (P : X.Etaleᵒᵖ ⥤ Ab.{u}) (δ : P.obj (op U))
    (h0 : (ptEt y).toPresheafFiber U v P δ = 0) :
    (ptEt x).toPresheafFiber U u P δ = 0 := by
  subst hxy
  exact (cA (fun w ↦ (ptEt x).toPresheafFiber U w P δ) (Over.OverMorphism.ext huv)).trans h0

private lemma stalk_pullback_zero_at_section {U S : Scheme.{u}} (p : U ⟶ S) (s₀ : S ⟶ U)
    (hs₀ : s₀ ≫ p = 𝟙 S) (G : EtSh.{u} S) (V : S.Etale)
    (δ : ((eB p).obj G).obj.obj (op ((sbc p).obj V)))
    (hunit0 : ((eA s₀).unit.app ((eB p).obj G)).hom.app (op ((sbc p).obj V)) δ = 0)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (v : Spec (.of Ω) ⟶ V.left)
    (mV : etMk (𝟙 (pullback p (v ≫ V.hom))) ⟶
      (sbc (pullback.fst p (v ≫ V.hom))).obj ((sbc p).obj V))
    (stilde : Spec (.of Ω) ⟶ pullback p (v ≫ V.hom))
    (hsqU : stilde ≫ pullback.fst p (v ≫ V.hom) = (v ≫ V.hom) ≫ s₀)
    (hsV : (stilde ≫ mV.left) ≫ sbcP (pullback.fst p (v ≫ V.hom)) ((sbc p).obj V) =
      pullback.lift ((v ≫ V.hom) ≫ s₀) v
        ((assoc (v ≫ V.hom) s₀ p).trans <| (cA ((v ≫ V.hom) ≫ ·) hs₀).trans (comp_id _)) ≫
        (pbI p V).inv) :
    (ptEt stilde).toPresheafFiber (etMk (𝟙 (pullback p (v ≫ V.hom))))
      (Over.homMk stilde (comp_id _)) ((eB (pullback.fst p (v ≫ V.hom))).obj ((eB p).obj G)).obj
      (((eB (pullback.fst p (v ≫ V.hom))).obj ((eB p).obj G)).obj.map mV.op
        (((eA (pullback.fst p (v ≫ V.hom))).unit.app ((eB p).obj G)).hom.app
          (op ((sbc p).obj V)) δ)) = 0 := by
  let xbar : Spec (.of Ω) ⟶ S := v ≫ V.hom
  let qU : pullback p xbar ⟶ U := pullback.fst p xbar
  have hxbar_s : (xbar ≫ s₀) ≫ p = v ≫ V.hom :=
    (assoc xbar s₀ p).trans <| (cA (xbar ≫ ·) hs₀).trans (comp_id _)
  let sLift := pullback.lift (xbar ≫ s₀) v hxbar_s ≫ (pbI p V).inv
  let stQ := smallEtalePullbackStalkObjIso qU stilde ((eB p).obj G)
  apply (ConcreteCategory.bijective_of_isIso stQ.hom).1
  have hstep : stQ.hom ((ptEt stilde).toPresheafFiber (etMk (𝟙 (pullback p xbar)))
      (Over.homMk stilde (comp_id _)) ((eB qU).obj ((eB p).obj G)).obj
      (((eB qU).obj ((eB p).obj G)).obj.map mV.op
        (((eA qU).unit.app ((eB p).obj G)).hom.app (op ((sbc p).obj V)) δ))) =
      (ptEt (stilde ≫ qU)).toPresheafFiber ((sbc p).obj V) _ ((eB p).obj G).obj δ :=
    (cA stQ.hom (cH ((ptEt stilde).toPresheafFiber_w mV (Over.homMk stilde (comp_id _))
      ((eB qU).obj ((eB p).obj G)).obj)
      (((eA qU).unit.app ((eB p).obj G)).hom.app (op ((sbc p).obj V)) δ))).trans
      (smallEtalePullbackStalkObjIso_hom_toPresheafFiber qU stilde ((eB p).obj G)
        ((sbc p).obj V) _ δ)
  let stS0 := smallEtalePullbackStalkObjIso s₀ xbar ((eB p).obj G)
  let uS0 : (ptEt xbar).fiber.obj ((sbc s₀).obj ((sbc p).obj V)) :=
    Over.homMk (pullback.lift xbar sLift
      ((pbI_inv_fst_cb p V _).trans (pullback.lift_fst _ _ _)).symm ≫ (pbI s₀ ((sbc p).obj V)).inv)
      ((pbI_inv_fst_cb s₀ ((sbc p).obj V) _).trans (pullback.lift_fst _ _ _))
  have h0S0 : (ptEt (xbar ≫ s₀)).toPresheafFiber ((sbc p).obj V)
      (Over.homMk (uS0.left ≫ sbcP s₀ ((sbc p).obj V)) _) ((eB p).obj G).obj δ = 0 :=
    (smallEtalePullbackStalkObjIso_hom_toPresheafFiber s₀ xbar ((eB p).obj G)
      ((sbc p).obj V) uS0 δ).symm.trans <|
      (cA (stS0.hom ∘ (ptEt xbar).toPresheafFiber ((sbc s₀).obj ((sbc p).obj V)) uS0
        ((eB s₀).obj ((eB p).obj G)).obj) hunit0).trans <|
      (cA stS0.hom (map_zero ((ptEt xbar).toPresheafFiber ((sbc s₀).obj ((sbc p).obj V)) uS0
        ((eB s₀).obj ((eB p).obj G)).obj).hom)).trans (map_zero stS0.hom.hom)
  have h0S0' : (ptEt (xbar ≫ s₀)).toPresheafFiber ((sbc p).obj V)
      (Over.homMk sLift ((pbI_inv_fst_cb p V _).trans (pullback.lift_fst _ _ _)))
      ((eB p).obj G).obj δ = 0 :=
    (cA (fun u ↦ (ptEt (xbar ≫ s₀)).toPresheafFiber ((sbc p).obj V) u ((eB p).obj G).obj δ)
      (Over.OverMorphism.ext ((pbI_inv_snd_cb s₀ ((sbc p).obj V) _).trans
        (pullback.lift_snd _ _ _)).symm)).trans h0S0
  exact hstep.trans ((toPresheafFiber_eq_zero_of_eq hsqU ((sbc p).obj V) _ _ hsV
    ((eB p).obj G).obj δ h0S0').trans (map_zero stQ.hom.hom).symm)

private lemma unit_section_pullback_section_zero {U S : Scheme.{u}} (p : U ⟶ S) (s₀ : S ⟶ U)
    (hs₀ : s₀ ≫ p = 𝟙 S) (G : EtSh.{u} S) (V : S.Etale)
    (δ : ((eB p).obj G).obj.obj (op ((sbc p).obj V)))
    (hunit0 : ((eA s₀).unit.app ((eB p).obj G)).hom.app (op ((sbc p).obj V)) δ = 0)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (v : Spec (.of Ω) ⟶ V.left)
    [ConnectedSpace (pullback p (v ≫ V.hom) : Scheme.{u})]
    (mV : etMk (𝟙 (pullback p (v ≫ V.hom))) ⟶
      (sbc (pullback.fst p (v ≫ V.hom))).obj ((sbc p).obj V))
    (hmv : ∀ (t : Spec (.of Ω) ⟶ pullback p (v ≫ V.hom)),
      t ≫ pullback.snd p (v ≫ V.hom) = 𝟙 (Spec (.of Ω)) →
      ∀ (hg : (t ≫ pullback.fst p (v ≫ V.hom)) ≫ p = v ≫ V.hom),
        (t ≫ mV.left) ≫ sbcP (pullback.fst p (v ≫ V.hom)) ((sbc p).obj V) =
          pullback.lift (t ≫ pullback.fst p (v ≫ V.hom)) v hg ≫ (pbI p V).inv) :
    ((eB (pullback.fst p (v ≫ V.hom))).obj ((eB p).obj G)).obj.map mV.op
      (((eA (pullback.fst p (v ≫ V.hom))).unit.app ((eB p).obj G)).hom.app
        (op ((sbc p).obj V)) δ) = 0 := by
  let xbar : Spec (.of Ω) ⟶ S := v ≫ V.hom; let Ux : Scheme.{u} := pullback p xbar
  let qU : Ux ⟶ U := pullback.fst p xbar; let qx : Ux ⟶ Spec (.of Ω) := pullback.snd p xbar
  let δx : ((eB qU).obj ((eB p).obj G)).obj.obj (op (etMk (𝟙 Ux))) :=
    ((eB qU).obj ((eB p).obj G)).obj.map mV.op
      (((eA qU).unit.app ((eB p).obj G)).hom.app (op ((sbc p).obj V)) δ)
  let eP : (eB qU).obj ((eB p).obj G) ≅ (eB qx).obj ((eB xbar).obj G) :=
    (PaperLib.EtaleCohomology.smallEtalePullbackComp qU p).symm.app G ≪≫
    (PaperLib.EtaleCohomology.smallEtalePullbackEq (pullback.condition (f := p) (g := xbar))).app G
      ≪≫ (PaperLib.EtaleCohomology.smallEtalePullbackComp qx xbar).app G
  let M := ((eB xbar).obj G).obj.obj (op (etMk (𝟙 (Spec (.of Ω)))))
  let eLC : (eB qU).obj ((eB p).obj G) ≅ Ux.smallEtaleLocallyConstantAb M :=
    eP ≪≫ (eB qx).mapIso (smallEtaleSheafIsoLocallyConstantOfIsSepClosed Ω ((eB xbar).obj G)) ≪≫
      smallEtalePullbackLocallyConstantIso qx M
  let cδ : LocallyConstant Ux M := eLC.hom.hom.app (op (etMk (𝟙 Ux))) δx
  let stilde : Spec (.of Ω) ⟶ Ux :=
    pullback.lift (xbar ≫ s₀) (𝟙 (Spec (.of Ω))) (by rw [assoc, hs₀, comp_id, id_comp])
  have hstilde_zero : cδ (stilde default) = 0 := by
    refine locallyConstant_eval_eq_zero_of_stalk_zero M stilde cδ ?_
    have hnat : (ptEt stilde).presheafFiber.map eLC.hom.hom
        ((ptEt stilde).toPresheafFiber (etMk (𝟙 Ux)) (Over.homMk stilde (comp_id _))
          ((eB qU).obj ((eB p).obj G)).obj δx) =
        (ptEt stilde).toPresheafFiber (etMk (𝟙 Ux)) (Over.homMk stilde (comp_id _))
          (Ux.smallEtaleLocallyConstantAb M).obj cδ :=
      cH ((ptEt stilde).toPresheafFiber_naturality eLC.hom.hom (etMk (𝟙 Ux))
        (Over.homMk stilde (comp_id _))) δx
    have hsqU : stilde ≫ qU = xbar ≫ s₀ := pullback.lift_fst _ _ _
    have hxbar_s : (xbar ≫ s₀) ≫ p = v ≫ V.hom :=
      (assoc xbar s₀ p).trans <| (cA (xbar ≫ ·) hs₀).trans (comp_id _)
    have hsV : (stilde ≫ mV.left) ≫ sbcP qU ((sbc p).obj V) =
        pullback.lift (xbar ≫ s₀) v hxbar_s ≫ (pbI p V).inv :=
      (hmv stilde (pullback.lift_snd _ _ _) ((cA (· ≫ p) hsqU).trans hxbar_s)).trans <|
        cA (· ≫ (pbI p V).inv) (pullback.hom_ext
          ((pullback.lift_fst _ _ _).trans <| hsqU.trans (pullback.lift_fst _ _ _).symm)
          ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))
    have h0 := stalk_pullback_zero_at_section p s₀ hs₀ G V δ hunit0 v mV stilde hsqU hsV
    exact hnat.symm.trans <| (cA ((ptEt stilde).presheafFiber.map eLC.hom.hom) h0).trans
      (map_zero ((ptEt stilde).presheafFiber.map eLC.hom.hom).hom)
  have hc_zero : cδ = 0 := LocallyConstant.ext fun y ↦
    (congrFun (cδ.isLocallyConstant.eq_const (stilde default)) y).trans hstilde_zero
  exact (ConcreteCategory.bijective_of_isIso (eLC.hom.hom.app (op (etMk (𝟙 Ux))))).1
    (hc_zero.trans (map_zero _).symm)

private lemma stalk_zero_of_pullback_section_zero {U Y : Scheme.{u}} (qU : Y ⟶ U) (F : EtSh.{u} U)
    (U0 : U.Etale) (δ : F.obj.obj (op U0)) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (w : Spec (.of Ω) ⟶ U0.left) (mV : etMk (𝟙 Y) ⟶ (sbc qU).obj U0)
    (hδx_zero : ((eB qU).obj F).obj.map mV.op (((eA qU).unit.app F).hom.app (op U0) δ) = 0)
    (wtilde : Spec (.of Ω) ⟶ Y) (hwQ : wtilde ≫ qU = w ≫ U0.hom)
    (hwV : (wtilde ≫ mV.left) ≫ sbcP qU U0 = w) :
    (ptEt (w ≫ U0.hom)).toPresheafFiber U0 (Over.homMk w rfl) F.obj δ = 0 := by
  let stW := smallEtalePullbackStalkObjIso qU wtilde F
  let u0 : (ptEt wtilde).fiber.obj (etMk (𝟙 Y)) := Over.homMk wtilde (comp_id _)
  let uW := (ptEt wtilde).fiber.map mV u0
  have h1 : (ptEt wtilde).toPresheafFiber ((sbc qU).obj U0) uW ((eB qU).obj F).obj
      (((eA qU).unit.app F).hom.app (op U0) δ) =
      (ptEt wtilde).toPresheafFiber (etMk (𝟙 Y)) u0 ((eB qU).obj F).obj
        (((eB qU).obj F).obj.map mV.op (((eA qU).unit.app F).hom.app (op U0) δ)) :=
    (cH ((ptEt wtilde).toPresheafFiber_w mV u0 ((eB qU).obj F).obj) _).symm
  have h2 : (ptEt wtilde).toPresheafFiber ((sbc qU).obj U0) uW ((eB qU).obj F).obj
      (((eA qU).unit.app F).hom.app (op U0) δ) = 0 :=
    h1.trans <| (cA ((ptEt wtilde).toPresheafFiber (etMk (𝟙 Y)) u0 ((eB qU).obj F).obj)
      hδx_zero).trans (map_zero ((ptEt wtilde).toPresheafFiber (etMk (𝟙 Y)) u0
        ((eB qU).obj F).obj).hom)
  have h0W : (ptEt (wtilde ≫ qU)).toPresheafFiber U0 (Over.homMk (uW.left ≫ sbcP qU U0) _)
      F.obj δ = 0 :=
    (smallEtalePullbackStalkObjIso_hom_toPresheafFiber qU wtilde F U0 uW δ).symm.trans <|
      (cA stW.hom h2).trans (map_zero stW.hom.hom)
  exact toPresheafFiber_eq_zero_of_eq hwQ.symm U0 _ _ hwV.symm F.obj δ h0W

private lemma unit_section_stalk_zero_of_connected_fiber {U S : Scheme.{u}} (p : U ⟶ S) (s₀ : S ⟶ U)
    (hs₀ : s₀ ≫ p = 𝟙 S)
    (hconn : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (xbar : Spec (.of Ω) ⟶ S),
      ConnectedSpace (pullback p xbar : Scheme.{u}))
    (G : EtSh.{u} S) (V : S.Etale) (δ : ((eB p).obj G).obj.obj (op ((sbc p).obj V)))
    (hunit0 : ((eA s₀).unit.app ((eB p).obj G)).hom.app (op ((sbc p).obj V)) δ = 0)
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (w : Spec (.of Ω) ⟶ ((sbc p).obj V).left) :
    (ptEt (w ≫ ((sbc p).obj V).hom)).toPresheafFiber ((sbc p).obj V) (Over.homMk w rfl)
      ((eB p).obj G).obj δ = 0 := by
  let v : Spec (.of Ω) ⟶ V.left := w ≫ sbcP p V; let xbar : Spec (.of Ω) ⟶ S := v ≫ V.hom
  have hw_p : (w ≫ ((sbc p).obj V).hom) ≫ p = xbar :=
    (assoc w ((sbc p).obj V).hom p).trans <|
      (cA (w ≫ ·) (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom p V).symm).trans
        (assoc w (sbcP p V) V.hom).symm
  let Ux : Scheme.{u} := pullback p xbar; have : ConnectedSpace Ux := hconn Ω xbar
  let qU : Ux ⟶ U := pullback.fst p xbar; let qx : Ux ⟶ Spec (.of Ω) := pullback.snd p xbar
  let qV : Ux ⟶ ((sbc p).obj V).left :=
    pullback.lift qU (qx ≫ v) (by rw [pullback.condition, assoc]) ≫ (pbI p V).inv
  have hqV_hom : qV ≫ ((sbc p).obj V).hom = qU :=
    (pbI_inv_fst_cb p V _).trans (pullback.lift_fst _ _ _)
  let mV : etMk (𝟙 Ux) ⟶ (sbc qU).obj ((sbc p).obj V) :=
    oMk (pullback.lift (𝟙 Ux) qV ((id_comp qU).trans hqV_hom.symm) ≫ (pbI qU ((sbc p).obj V)).inv)
      ((pbI_inv_fst_cb qU ((sbc p).obj V) _).trans (pullback.lift_fst _ _ _)) trivial
  have hmv (t : Spec (.of Ω) ⟶ Ux) (ht : t ≫ qx = 𝟙 (Spec (.of Ω)))
      (hg : (t ≫ qU) ≫ p = v ≫ V.hom) :
      (t ≫ mV.left) ≫ sbcP qU ((sbc p).obj V) = pullback.lift (t ≫ qU) v hg ≫ (pbI p V).inv :=
    (assoc t mV.left _).trans <|
      (cA (t ≫ ·) ((pbI_inv_snd_cb qU ((sbc p).obj V) _).trans (pullback.lift_snd _ _ _))).trans <|
      (assoc t _ (pbI p V).inv).symm.trans <| cA (· ≫ (pbI p V).inv) <| pullback.hom_ext
        ((assoc t _ _).trans <| (cA (t ≫ ·) (pullback.lift_fst _ _ _)).trans
          (pullback.lift_fst _ _ _).symm)
        ((assoc t _ _).trans <| (cA (t ≫ ·) (pullback.lift_snd _ _ _)).trans <|
          (assoc t qx v).symm.trans <| (cA (· ≫ v) ht).trans <|
            (id_comp v).trans (pullback.lift_snd _ _ _).symm)
  have hδx_zero := unit_section_pullback_section_zero p s₀ hs₀ G V δ hunit0 v mV hmv
  let wtilde : Spec (.of Ω) ⟶ Ux :=
    pullback.lift (w ≫ ((sbc p).obj V).hom) (𝟙 (Spec (.of Ω))) (by rw [id_comp, hw_p])
  have hwQ : wtilde ≫ qU = w ≫ ((sbc p).obj V).hom := pullback.lift_fst _ _ _
  have hwV : (wtilde ≫ mV.left) ≫ sbcP qU ((sbc p).obj V) = w :=
    (hmv wtilde (pullback.lift_snd _ _ _) (by rw [hwQ, hw_p])).trans <|
      (cancel_mono (pbI p V).hom).mp <| (assoc _ (pbI p V).inv (pbI p V).hom).trans <|
      (cA (_ ≫ ·) (pbI p V).inv_hom_id).trans <| (comp_id _).trans <| pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans <| hwQ.trans <|
          (cA (w ≫ ·) (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_fst p
            V).symm).trans (assoc w (pbI p V).hom _).symm)
        ((pullback.lift_snd _ _ _).trans <|
          (cA (w ≫ ·) (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_snd p
            V).symm).trans (assoc w (pbI p V).hom _).symm)
  exact stalk_zero_of_pullback_section_zero qU ((eB p).obj G) ((sbc p).obj V) δ w mV hδx_zero
    wtilde hwQ hwV

/-- If `p : U ⟶ S` admits a section `s₀ : S ⟶ U` (`s₀ ≫ p = 𝟙 S`) and every geometric fiber of `p`
is connected, then the adjunction unit `G ⟶ p_* (p^* G)` is an isomorphism for every abelian
small-étale sheaf `G` on `S`. -/
theorem isIso_unit_of_section_geometricallyConnected {U S : Scheme.{u}} (p : U ⟶ S) (s₀ : S ⟶ U)
    (hs₀ : s₀ ≫ p = 𝟙 S)
    (hconn : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (xbar : Spec (.of Ω) ⟶ S),
      ConnectedSpace (pullback p xbar : Scheme.{u}))
    (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso ((p.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app G) := by
  let eS0 :=
    (PaperLib.EtaleCohomology.smallEtalePullbackComp s₀ p).symm.app G ≪≫
    (PaperLib.EtaleCohomology.smallEtalePullbackEq hs₀).app G ≪≫
    (PaperLib.EtaleCohomology.smallEtalePullbackId S).app G
  let ρ : (eF p).obj ((eB p).obj G) ⟶ G :=
    (eF p).map ((eA s₀).unit.app ((eB p).obj G) ≫ (eF s₀).map eS0.hom) ≫
    (PaperLib.EtaleCohomology.smallEtalePushforwardComp s₀ p).inv.app G ≫
    (PaperLib.EtaleCohomology.smallEtalePushforwardEq hs₀).hom.app G ≫
    (PaperLib.EtaleCohomology.smallEtalePushforwardId S).hom.app G
  have hleft : (eA p).unit.app G ≫ ρ = 𝟙 G := by
    dsimp only [ρ]; simp only [eA_eq_cb]
    let etA {X Y : Scheme.{u}} (f : X ⟶ Y) := PaperLib.EtaleCohomology.smallEtaleAdjunction Ab.{u} f
    have h1 := PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackComp s₀ p (ψ := eS0.hom)
    have h3 : (PaperLib.EtaleCohomology.smallEtalePullbackComp s₀ p).hom.app G ≫ eS0.hom =
        (PaperLib.EtaleCohomology.smallEtalePullbackEq hs₀).hom.app G ≫
          (PaperLib.EtaleCohomology.smallEtalePullbackId S).hom.app G :=
      (PaperLib.EtaleCohomology.smallEtalePullbackComp s₀ p).hom_inv_id_app_assoc G _
    rw [h3, PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackEq hs₀,
      ← comp_id ((PaperLib.EtaleCohomology.smallEtalePullbackId S).hom.app G)] at h1
    dsimp only [Functor.id_obj] at h1
    rw [PaperLib.EtaleCohomology.smallEtaleAdj_homEquiv_pullbackId (𝟙 G), id_comp] at h1
    have h4 : ((etA p).unit.app G ≫
        (eF p).map ((etA s₀).unit.app ((eB p).obj G) ≫ (eF s₀).map eS0.hom)) ≫
        (PaperLib.EtaleCohomology.smallEtalePushforwardComp s₀ p).inv.app G =
        (PaperLib.EtaleCohomology.smallEtalePushforwardId S).inv.app G ≫
          (PaperLib.EtaleCohomology.smallEtalePushforwardEq hs₀).inv.app G :=
      h1.symm
    exact (assoc ((etA p).unit.app G) _ _).symm.trans <|
      (cA (· ≫ (PaperLib.EtaleCohomology.smallEtalePushforwardEq hs₀).hom.app G ≫
        (PaperLib.EtaleCohomology.smallEtalePushforwardId S).hom.app G)
        ((assoc ((etA p).unit.app G) _ _).symm.trans h4)).trans <|
      (assoc ((PaperLib.EtaleCohomology.smallEtalePushforwardId S).inv.app G) _ _).trans <|
      (cA ((PaperLib.EtaleCohomology.smallEtalePushforwardId S).inv.app G ≫ ·)
        ((PaperLib.EtaleCohomology.smallEtalePushforwardEq hs₀).inv_hom_id_app_assoc G _)).trans
        ((PaperLib.EtaleCohomology.smallEtalePushforwardId S).inv_hom_id_app G)
  have hMonoρ : Mono ρ := by
    have hinj (V : S.Etale) : Function.Injective (ρ.hom.app (op V)) := by
      refine (injective_iff_map_eq_zero _).mpr fun δ hδ ↦ ?_
      have hunit0 : ((eA s₀).unit.app ((eB p).obj G)).hom.app (op ((sbc p).obj V)) δ = 0 := by
        let α := (PaperLib.EtaleCohomology.smallEtalePushforwardComp s₀ p).inv.app G ≫
          (PaperLib.EtaleCohomology.smallEtalePushforwardEq hs₀).hom.app G ≫
          (PaperLib.EtaleCohomology.smallEtalePushforwardId S).hom.app G
        have : IsIso (α.hom.app (op V)) :=
          (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)).map_isIso α
        have h1 : ((eF p).map ((eA s₀).unit.app ((eB p).obj G) ≫ (eF s₀).map eS0.hom)).hom.app
            (op V) δ = 0 :=
          (ConcreteCategory.bijective_of_isIso (α.hom.app (op V))).1 (hδ.trans (map_zero _).symm)
        have : IsIso (eS0.hom.hom.app (op ((sbc s₀).obj ((sbc p).obj V)))) :=
          (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj _).map_isIso eS0.hom
        exact (ConcreteCategory.bijective_of_isIso
          (eS0.hom.hom.app (op ((sbc s₀).obj ((sbc p).obj V))))).1 (h1.trans (map_zero _).symm)
      exact smallEtaleSection_eq_zero_of_stalks_eq_zero ((eB p).obj G) ((sbc p).obj V) δ
        (unit_section_stalk_zero_of_connected_fiber p s₀ hs₀ hconn G V δ hunit0)
    exact ⟨fun {Z} a b hab ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun V ↦
      AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun z ↦
        hinj V.unop <| (ConcreteCategory.comp_apply _ _ z).symm.trans <|
          (cH (cA (fun η : Z ⟶ G ↦ η.hom.app V) hab) z).trans (ConcreteCategory.comp_apply _ _ z)⟩
  exact ⟨ρ, hleft, (cancel_mono ρ).mp <| (assoc ρ ((eA p).unit.app G) ρ).trans <|
    (cA (ρ ≫ ·) hleft).trans <| (comp_id ρ).trans (id_comp ρ).symm⟩

private lemma subsingleton_H_pullback_of_isSepClosed_prime (k : Type u) [Field k] [IsSepClosed k]
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] (π : X ⟶ Spec (.of k))
    {ℓ : ℕ} (hℓ0 : ℓ ≠ 0) (q : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ ℓ →
      Subsingleton ((X.smallEtaleLocallyConstantAb (ULift.{u} (ZMod p))).H q))
    (G : EtSh.{u} (Spec (.of k))) (hG : IsNTorsionSheaf ℓ G) :
    Subsingleton (((eB π).obj G).H q) := by
  refine forall_isNTorsionSheaf_of_prime
    (fun H : EtSh.{u} (Spec (.of k)) ↦ Subsingleton (((eB π).obj H).H q))
    (fun H hH ↦ Sheaf.subsingleton_H_of_isZero ((eB π).map_isZero hH) q)
    (fun {S} hS h1 h3 ↦ subsingleton_of_forall_eq 0 fun x ↦ by
      have hSf := π.shortExact_map_smallEtalePullback hS
      obtain ⟨a, rfl⟩ := (Sheaf.H.exact_map_map hSf q x).mp (h3.elim _ 0)
      rw [h1.elim a 0, map_zero])
    ℓ hℓ0 (fun p hp hdvd H hH ↦ ?_) G hG
  have : Fact p.Prime := ⟨hp⟩
  let M := H.obj.obj (op (etMk (𝟙 (Spec (.of k)))))
  let eH : (eB π).obj H ≅ X.smallEtaleLocallyConstantAb M :=
    (eB π).mapIso (smallEtaleSheafIsoLocallyConstantOfIsSepClosed k H) ≪≫
      smallEtalePullbackLocallyConstantIso π M
  exact @Equiv.subsingleton _ _ (sheafHMapIsoEquiv eH q).toEquiv
    (subsingleton_H_locallyConstant_of_prime_torsion p q (hprime p hp hdvd) M
      fun m ↦ hH (etMk (𝟙 (Spec (.of k)))) m)

/-- **Affine-line acyclicity over a separably closed field (SGA 4 XV 2.2)**: for any separably
closed field `k`, `IsUnit (ℓ : k)`, and `ℓ`-torsion abelian small-étale sheaf `G` on `Spec k`,
`H^{q + 1}_ét(Spec k[X], π^* G) = 0` for all `q : ℕ`. -/
theorem subsingleton_affineLine_H_succ_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : k)) (G : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{u})
    (hG : IsNTorsionSheaf ℓ G) (q : ℕ) :
    Subsingleton
      ((((Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X]))).smallEtalePullback
        AddCommGrpCat.{u}).obj G).H (q + 1)) := by
  refine subsingleton_H_pullback_of_isSepClosed_prime k
    (Spec.map (crH (Polynomial.C : k →+* k[X]))) (neZero_of_isUnit_nat hℓ) (q + 1)
    (fun p hp hdvd ↦ ?_) G hG
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpU : IsUnit (p : k) := isUnit_of_dvd hdvd hℓ
  let e1 : MvPolynomial (Fin 1) k ≃ₐ[k] k[X] :=
    (MvPolynomial.finSuccEquiv k 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)))
  have hA1 := subsingleton_affineSpace_H_succ_muTwist_of_le_one k (le_refl 1) p hpU 0 q
  let eSch : Spec (.of k[X]) ≅ affineSpace k 1 :=
    Scheme.Spec.mapIso e1.toRingEquiv.toCommRingCatIso.op
  have hM0 : Subsingleton (((Spec (.of k[X])).smallEtaleLocallyConstantAb
      (muTensorPower k p 0)).H (q + 1)) :=
    @Equiv.subsingleton _ _ (smallEtaleLocallyConstantHAddEquivOfSchemeIso eSch
      (muTensorPower k p 0) (q + 1)).toEquiv hA1
  exact @Equiv.subsingleton _ _ (sheafHMapIsoEquiv
    (smallEtaleLocallyConstantAbIsoOfAddEquiv (Spec (.of k[X]))
      (AddEquiv.refl (ULift.{u} (ZMod p)))) (q + 1)).toEquiv hM0

private def strictHenselizationResidueEquiv (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] :
    TauCeti.StrictHenselization.algebra K Ω ≃+*
      IsLocalRing.ResidueField (TauCeti.StrictHenselization.algebra K Ω) := by
  let A := TauCeti.StrictHenselization.algebra K Ω
  have hMaxBot : IsLocalRing.maximalIdeal A = ⊥ := by
    rw [← TauCeti.StrictHenselization.ker_toTarget_eq_maximalIdeal K Ω]
    exact (RingHom.injective_iff_ker_eq_bot _).mp
      (TauCeti.StrictHenselization.toTarget_injective_of_field K Ω)
  exact RingEquiv.ofBijective (IsLocalRing.residue A)
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ((IsLocalRing.ker_residue (R := A)).trans hMaxBot),
      Ideal.Quotient.mk_surjective⟩

private lemma pullbackSpecIso_congr_ringEquiv_inv_snd {K R A B : Type u} [CommRing K]
    [CommRing R] [CommRing A] [CommRing B] [Algebra K R] [Algebra K A]
    (e : (R ⊗[K] A) ≃+* B) :
    let π : Spec (.of R) ⟶ Spec (.of K) := Spec.map (crH (algebraMap K R))
    let y : Spec (.of A) ⟶ Spec (.of K) := Spec.map (crH (algebraMap K A)) ≫ 𝟙 (Spec (.of K))
    (pullback.congrHom rfl (comp_id (Spec.map (crH (algebraMap K A)))) ≪≫
      pullbackSpecIso K R A ≪≫ Scheme.Spec.mapIso e.symm.toCommRingCatIso.op).inv ≫
        pullback.snd π y =
      Spec.map (crH (e.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := A)).toRingHom)) := by
  intro π y
  have hc : (pullback.congrHom (rfl : π = π)
      (comp_id (Spec.map (crH (algebraMap K A))))).inv ≫ pullback.snd π y =
      pullback.snd π (Spec.map (crH (algebraMap K A))) := by
    dsimp only [y]; rw [pullback.congrHom_inv, pullback.lift_snd, comp_id]
  dsimp only [Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv]
  rw [assoc, assoc, hc, pullbackSpecIso_inv_snd]
  change Spec.map e.symm.toCommRingCatIso.inv ≫
      Spec.map (crH (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := A)).toRingHom) = _
  rw [← Spec.map_comp]; rfl

/-- Over any field `K`, for `π : Spec K[X] ⟶ Spec K`, `IsUnit (ℓ : K)`, and any `ℓ`-torsion
abelian small-étale sheaf `G` on `Spec K`, all higher direct images vanish:
`R^{q + 1} π_* (π^* G) = 0` for all `q : ℕ`. -/
theorem isZero_higherDirectImage_succ_affineLine_of_field (K : Type u) [Field K] {ℓ : ℕ}
    (hℓ : IsUnit (ℓ : K)) (G : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (hG : IsNTorsionSheaf ℓ G) (q : ℕ) :
    IsZero
      (((Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))).smallEtaleHigherDirectImage
        (q + 1)).obj
        (((Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))).smallEtalePullback
          AddCommGrpCat.{u}).obj G)) := by
  let π : Spec (.of K[X]) ⟶ Spec (.of K) := Spec.map (crH (algebraMap K K[X]))
  refine isZero_of_stalks_isZero _ fun Ω _ _ x ↦ ?_
  let ψ : CommRingCat.of K ⟶ CommRingCat.of Ω := (Scheme.Spec.preimage x).unop
  let _ : Algebra K Ω := ψ.hom.toAlgebra
  have hx : Spec.map (crH (algebraMap K Ω)) ≫ 𝟙 (Spec (.of K)) = x := by
    rw [comp_id]; exact Scheme.Spec.map_preimage x
  let A := TauCeti.StrictHenselization.algebra K Ω; let kA := IsLocalRing.ResidueField A
  let eRes : A ≃+* kA := strictHenselizationResidueEquiv K Ω
  let ysh : Spec (.of A) ⟶ Spec (.of K) := Spec.map (crH (algebraMap K A)) ≫ 𝟙 (Spec (.of K))
  let yshK : Spec (.of kA) ⟶ Spec (.of K) := Spec.map (crH eRes.toRingHom) ≫ ysh
  have hSt := higherDirectImageStalkIsoStrictLocal (f := π) (ι := 𝟙 (Spec (.of K))) (Ω := Ω)
    ((eB π).obj G) (q + 1)
  have hSub : Subsingleton (((pullback.fst π ysh).smallEtalePullback Ab.{u}).obj
      ((eB π).obj G) |>.H (q + 1)) := by
    let pA : Spec (.of kA[X]) ⟶ Spec (.of kA) := Spec.map (crH (Polynomial.C : kA →+* kA[X]))
    let eRing : (K[X] ⊗[K] A) ≃+* kA[X] :=
      (polyTensorEquiv K A).trans (Polynomial.mapEquiv eRes)
    let ePb : pullback π ysh ≅ Spec (.of kA[X]) :=
      pullback.congrHom rfl (comp_id _) ≪≫ pullbackSpecIso K K[X] A ≪≫
        Scheme.Spec.mapIso eRing.symm.toCommRingCatIso.op
    have hSq : ePb.inv ≫ pullback.fst π ysh ≫ π = pA ≫ yshK := by
      refine ((cA (ePb.inv ≫ ·) pullback.condition).trans (assoc _ _ _).symm).trans <|
        (cA (· ≫ ysh) ?_).trans (assoc pA _ ysh)
      refine (pullbackSpecIso_congr_ringEquiv_inv_snd eRing).trans ?_
      dsimp only [pA]; rw [← Spec.map_comp]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      change eRing ((1 : K[X]) ⊗ₜ[K] a) = Polynomial.C (eRes a); simp [eRing, polyTensorEquiv]
    let eSh : (eB ePb.inv).obj ((eB (pullback.fst π ysh)).obj ((eB π).obj G)) ≅
        (eB pA).obj ((eB yshK).obj G) :=
      (PaperLib.EtaleCohomology.smallEtalePullbackComp ePb.inv (pullback.fst π ysh)).symm.app _ ≪≫
      (PaperLib.EtaleCohomology.smallEtalePullbackComp
        (ePb.inv ≫ pullback.fst π ysh) π).symm.app G ≪≫
      (PaperLib.EtaleCohomology.smallEtalePullbackEq (by rw [assoc, hSq])).app G ≪≫
      (PaperLib.EtaleCohomology.smallEtalePullbackComp pA yshK).app G
    have hV : Subsingleton (((eB pA).obj ((eB yshK).obj G)).H (q + 1)) :=
      subsingleton_affineLine_H_succ_of_isSepClosed kA
        (isUnit_nat_map_cb (eRes.toRingHom.comp (algebraMap K A)) hℓ)
        ((eB yshK).obj G) (isNTorsionSheaf_pullback yshK hG) q
    have h1 : Subsingleton (((eB ePb.inv).obj ((eB (pullback.fst π ysh)).obj ((eB π).obj G))).H
        (q + 1)) := @Equiv.subsingleton _ _ (sheafHMapIsoEquiv eSh (q + 1)).toEquiv hV
    exact @Equiv.subsingleton _ _
      (AddEquiv.ofBijective _ (ePb.inv.bijective_smallEtaleCohomologyPullback _ (q + 1))).toEquiv h1
  have hIsoSt :
      (ptEt x).sheafFiber.obj ((π.smallEtaleHigherDirectImage (q + 1)).obj ((eB π).obj G)) ≅
      AddCommGrpCat.of ((((pullback.fst π ysh).smallEtalePullback Ab.{u}).obj ((eB π).obj G)).H
        (q + 1)) :=
    eqToIso (congrArg (fun z ↦ (ptEt z).sheafFiber.obj _) hx.symm) ≪≫ hSt
  exact IsZero.of_iso (AddCommGrpCat.isZero_of_subsingleton _) hIsoSt

/-- **Full `𝔸¹`-homotopy invariance over any field `K` (SGA 4 XV 2.2)**: for every field `K`,
`IsUnit (ℓ : K)`, `ℓ`-torsion abelian small-étale sheaf `G` on `Spec K`, and every degree `q : ℕ`,
pullback along `π : Spec K[X] ⟶ Spec K` induces a bijection
`H^q_ét(Spec K, G) ≃+ H^q_ét(Spec K[X], π^* G)`. -/
theorem bijective_affineLinePullback_of_field (K : Type u) [Field K] {ℓ : ℕ}
    (hℓ : IsUnit (ℓ : K)) (G : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (hG : IsNTorsionSheaf ℓ G) (q : ℕ) :
    Function.Bijective
      ((Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))).smallEtaleCohomologyPullback
        G q) := by
  let π : Spec (.of K[X]) ⟶ Spec (.of K) := Spec.map (crH (Polynomial.C : K →+* K[X]))
  let s₀ : Spec (.of K) ⟶ Spec (.of K[X]) := Spec.map (crH (Polynomial.evalRingHom (0 : K)))
  have hs₀ : s₀ ≫ π = 𝟙 (Spec (.of K)) := by
    dsimp only [s₀, π]; rw [← Spec.map_comp, ← Spec.map_id]; congr 1
    apply CommRingCat.hom_ext; ext c; simp
  have hconn : ∀ (L : Type u) [Field L] [IsSepClosed L] (xbar : Spec (.of L) ⟶ Spec (.of K)),
      ConnectedSpace (pullback π xbar : Scheme.{u}) := fun L _ _ xbar ↦ by
    let ψ := (Scheme.Spec.preimage xbar).unop
    let _ : Algebra K L := ψ.hom.toAlgebra
    have hx : xbar = Spec.map (crH (algebraMap K L)) := (Scheme.Spec.map_preimage xbar).symm
    let e : pullback π xbar ≅ Spec (.of L[X]) :=
      pullback.congrHom rfl hx ≪≫ pullbackSpecIso K K[X] L ≪≫
        Scheme.Spec.mapIso (polyTensorEquiv K L).symm.toCommRingCatIso.op
    have : IrreducibleSpace (Spec (.of L[X])) :=
      inferInstanceAs (IrreducibleSpace (PrimeSpectrum L[X]))
    exact e.inv.homeomorph.connectedSpace_iff.mp inferInstance
  have : IsIso ((eA π).unit.app G) :=
    isIso_unit_of_section_geometricallyConnected π s₀ hs₀ hconn G
  have hLeray := smallEtaleLerayEdge_bijective_of_isZero_higherDirectImage π ((eB π).obj G) (n := q)
    fun r _ ↦ isZero_higherDirectImage_succ_affineLine_of_field K hℓ G hG r
  have hcomp : (π.smallEtaleCohomologyPullback G q : _ → _) =
      (π.smallEtaleLerayEdge ((eB π).obj G) q) ∘ (Sheaf.H.map ((eA π).unit.app G) q) :=
    funext fun x ↦ (π.smallEtaleLerayEdge_unit_apply G q x).symm
  rw [hcomp]
  exact hLeray.comp (sheafHMapIsoEquiv (asIso ((eA π).unit.app G)) q).bijective

/-- Over a local ring `A` whose maximal ideal is contained in its nilradical (i.e. `dim A = 0`),
the closed-point immersion `Spec (ResidueField A) ⟶ Spec A` is a thickening. -/
theorem isThickening_specMap_residue_of_le_nilradical (A : Type u) [CommRing A] [IsLocalRing A]
    (hNil : IsLocalRing.maximalIdeal A ≤ nilradical A) :
    TauCeti.AlgebraicGeometry.IsThickening
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) :=
  (TauCeti.AlgebraicGeometry.IsThickening.SpecMap_iff _ Ideal.Quotient.mk_surjective).mpr
    (by rw [CommRingCat.hom_ofHom, IsLocalRing.ker_residue]; exact hNil)

/-- Over an Artinian local ring `A`, `IsLocalRing.maximalIdeal A ≤ nilradical A`. -/
theorem maximalIdeal_le_nilradical_of_isArtinianRing (A : Type u) [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] : IsLocalRing.maximalIdeal A ≤ nilradical A := by
  rw [nilradical_eq_sInf]
  exact le_sInf fun P hP ↦ (IsLocalRing.eq_maximalIdeal
    ((IsArtinianRing.isPrime_iff_isMaximal P).mp hP)).ge

/-- **Universal closed-fiber base change over any `0`-dimensional local ring `A`**: for any
Cartesian square `IsPullback i₀ p₀ p (Spec (residue A))` with `maximalIdeal A ≤ nilradical A`,
the closed-fiber immersion `i₀ : X_k ⟶ X` is a thickening and induces a bijection
`H^q_ét(X, F) ≃+ H^q_ét(X_k, i₀^* F)` for every abelian sheaf `F` and every `q : ℕ`. -/
theorem closedFiberBaseChange_zeroDim_local_bijective (A : Type u) [CommRing A] [IsLocalRing A]
    (hNil : IsLocalRing.maximalIdeal A ≤ nilradical A) {X Xk : Scheme.{u}}
    {i₀ : Xk ⟶ X} {pk : Xk ⟶ Spec (.of (IsLocalRing.ResidueField A))} {p : X ⟶ Spec (.of A)}
    (hpb : IsPullback i₀ pk p (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    Function.Bijective (i₀.smallEtaleCohomologyPullback F q) := by
  have : TauCeti.AlgebraicGeometry.IsThickening
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) :=
    isThickening_specMap_residue_of_le_nilradical A hNil
  have : TauCeti.AlgebraicGeometry.IsThickening i₀ :=
    MorphismProperty.of_isPullback hpb.flip this
  exact i₀.bijective_smallEtaleCohomologyPullback F q

/-- **Affine-line base change over any `0`-dimensional local ring `A` (all degrees `q : ℕ`)**:
pullback along `Spec k[X] ⟶ Spec A[X]` is bijective on `H^q_ét` for every abelian sheaf `F`. -/
theorem affineLineBaseChange_zeroDim_bijective (A : Type u) [CommRing A] [IsLocalRing A]
    (hNil : IsLocalRing.maximalIdeal A ≤ nilradical A)
    (F : Sheaf (Spec (.of A[X])).smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    Function.Bijective
      ((Spec.map (CommRingCat.ofHom
        (Polynomial.mapRingHom (IsLocalRing.residue A)))).smallEtaleCohomologyPullback F q) := by
  let _ : Algebra A (IsLocalRing.ResidueField A) := (IsLocalRing.residue A).toAlgebra
  have hpb : IsPullback
      (Spec.map (crH (Polynomial.mapRingHom (IsLocalRing.residue A))))
      (Spec.map (crH (Polynomial.C :
        IsLocalRing.ResidueField A →+* (IsLocalRing.ResidueField A)[X])))
      (Spec.map (crH (Polynomial.C : A →+* A[X])))
      (Spec.map (crH (IsLocalRing.residue A))) := by
    refine isPullback_SpecMap_of_isPushout _ _ _ _ <|
      (CommRingCat.isPushout_tensorProduct A A[X] (IsLocalRing.ResidueField A)).of_iso
        (Iso.refl _) (Iso.refl _) (Iso.refl _) (polyTensorEquiv A _).toCommRingCatIso
        (by simp) (by simp)
        (CommRingCat.hom_ext <| RingHom.ext fun p ↦ by simp [polyTensorEquiv]; rfl)
        (CommRingCat.hom_ext <| RingHom.ext fun c ↦ by simp [polyTensorEquiv])
  exact closedFiberBaseChange_zeroDim_local_bijective A hNil hpb F q

/-- **Full `𝔸¹`-homotopy invariance over any `0`-dimensional strictly Henselian local ring `A`**
(including every Artinian strictly Henselian local ring): for every `ℓ` with `IsUnit (ℓ : A)`,
every `ℓ`-torsion sheaf `G` on `Spec A`, and every `q : ℕ`,
`H^q_ét(Spec A, G) ≃+ H^q_ét(Spec A[X], π^* G)`. -/
theorem bijective_affineLinePullback_zeroDim_strictHenselian (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    (hNil : IsLocalRing.maximalIdeal A ≤ nilradical A) {ℓ : ℕ} (hℓ : IsUnit (ℓ : A))
    (G : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u})
    (hG : IsNTorsionSheaf ℓ G) (q : ℕ) :
    Function.Bijective
      ((Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X]))).smallEtaleCohomologyPullback
        G q) := by
  cases q with
  | zero => exact bijective_affineLinePullback_zero A G
  | succ q =>
    let k := IsLocalRing.ResidueField A
    let πA : Spec (.of A[X]) ⟶ Spec (.of A) := Spec.map (crH (Polynomial.C : A →+* A[X]))
    let πk : Spec (.of k[X]) ⟶ Spec (.of k) := Spec.map (crH (Polynomial.C : k →+* k[X]))
    let iA : Spec (.of k) ⟶ Spec (.of A) := Spec.map (crH (IsLocalRing.residue A))
    let iX : Spec (.of k[X]) ⟶ Spec (.of A[X]) :=
      Spec.map (crH (Polynomial.mapRingHom (IsLocalRing.residue A)))
    have hsq : iX ≫ πA = πk ≫ iA := by
      dsimp only [iX, πA, πk, iA]; rw [← Spec.map_comp, ← Spec.map_comp]; congr 1
      apply CommRingCat.hom_ext; ext a; simp
    let eSh : (eB iX).obj ((eB πA).obj G) ≅ (eB πk).obj ((eB iA).obj G) :=
      (PaperLib.EtaleCohomology.smallEtalePullbackComp iX πA).symm.app G ≪≫
      (PaperLib.EtaleCohomology.smallEtalePullbackEq hsq).app G ≪≫
      (PaperLib.EtaleCohomology.smallEtalePullbackComp πk iA).app G
    have hsubK := subsingleton_affineLine_H_succ_of_isSepClosed k
      (isUnit_nat_map_cb (IsLocalRing.residue A) hℓ) ((eB iA).obj G)
      (isNTorsionSheaf_pullback iA hG) q
    have hsubAX : Subsingleton (((eB πA).obj G).H (q + 1)) :=
      @Equiv.subsingleton _ _
        ((AddEquiv.ofBijective _ (affineLineBaseChange_zeroDim_bijective A hNil ((eB πA).obj G)
          (q + 1))).trans (sheafHMapIsoEquiv eSh (q + 1))).toEquiv hsubK
    have : TauCeti.AlgebraicGeometry.IsThickening iA :=
      isThickening_specMap_residue_of_le_nilradical A hNil
    have hsubA : Subsingleton (G.H (q + 1)) :=
      @Equiv.subsingleton _ _ (iA.smallEtaleCohomologyPullbackAddEquiv G (q + 1)).toEquiv
        (Scheme.subsingleton_H_succ_of_isSepClosed k ((eB iA).obj G) q)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

end AffineLineHomotopyInvariance

/-! ### Section 2: Punctured Affine Line Vanishing `H^{q + 2} = 0` -/

section PuncturedAffineLineVanishing

/-- **Punctured affine line cohomological dimension over a separably closed field**: for any
separably closed field `k`, nonzero polynomial `f : k[X]`, `IsUnit (ℓ : k)`, and `ℓ`-torsion
abelian small-étale sheaf `G` on `Spec k`, `H^{q + 2}_ét(Spec k[X][1/f], π^* G) = 0` for all
`q : ℕ`. -/
theorem subsingleton_puncturedAffineLine_H_add_two_of_isSepClosed (k : Type u) [Field k]
    [IsSepClosed k] {f : k[X]} (hf : f ≠ 0) {ℓ : ℕ} (hℓ : IsUnit (ℓ : k))
    (G : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{u})
    (hG : IsNTorsionSheaf ℓ G) (q : ℕ) :
    Subsingleton
      ((((Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f)))).smallEtalePullback
        AddCommGrpCat.{u}).obj G).H (q + 2)) := by
  let R := Localization.Away f
  let π : Spec (.of R) ⟶ Spec (.of k) := Spec.map (crH (algebraMap k R))
  have : Nontrivial R :=
    (IsLocalization.injective R
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf))).nontrivial
  refine subsingleton_H_pullback_of_isSepClosed_prime k π (neZero_of_isUnit_nat hℓ) (q + 2)
    (fun p hp hdvd ↦ ?_) G hG
  have : NeZero p := ⟨hp.ne_zero⟩; have hpU : IsUnit (p : k) := isUnit_of_dvd hdvd hℓ
  let L := AlgebraicClosure k; let fL : L[X] := f.map (algebraMap k L)
  have hfL : fL ≠ 0 := fun h0 ↦ hf (Polynomial.map_injective (algebraMap k L)
    (algebraMap k L).injective (h0.trans (Polynomial.map_zero _).symm))
  let SL := Spec (.of (Localization.Away fL))
  have hGm (r : ℕ) := subsingleton_H_succ_smallEtaleGm_localization_away_polynomial (k := L) hfL r
  have hpL : IsUnit (p : L) := isUnit_nat_map_cb (algebraMap k L) hpU
  have hpSL : IsUnit (p : Γ(SL, ⊤)) := isUnit_nat_map_cb
    ((Scheme.ΓSpecIso (.of (Localization.Away fL))).inv.hom.comp
      (algebraMap L (Localization.Away fL))) hpL
  have hMuSL : Subsingleton ((SL.smallEtaleMu p).H (q + 2)) :=
    Sheaf.H.subsingleton_X₁ (Scheme.shortExact_smallEtaleKummerShortComplex SL p hpSL)
      (q + 1) (q + 2) rfl (hGm q) (hGm (q + 1))
  obtain ⟨eZ⟩ := exists_linearEquiv_rootsOfUnity L p hpL
  have hLC_SL : Subsingleton ((SL.smallEtaleLocallyConstantAb (ULift.{u} (ZMod p))).H (q + 2)) :=
    @Equiv.subsingleton _ _ (sheafHMapIsoEquiv
      ((smallEtaleLocallyConstantAbIsoOfAddEquiv SL eZ.toAddEquiv) ≪≫
        (smallEtaleMuIsoLocallyConstant (Spec.map (crH (algebraMap L (Localization.Away fL))))
          p hpL).symm) (q + 2)).toEquiv hMuSL
  exact @Equiv.subsingleton _ _
    (smallEtaleLocallyConstantBaseChangeAddEquiv (polyLocTensorEquiv k L f)
      (ULift.{u} (ZMod p)) (q + 2)).toEquiv hLC_SL

/-- Over any field `K`, for any nonzero polynomial `f : K[X]`, `IsUnit (ℓ : K)`, and `ℓ`-torsion
sheaf `G` on `Spec K`, `R^{q + 2} π_* (π^* G) = 0` for `π : Spec K[X][1/f] ⟶ Spec K`. -/
theorem isZero_higherDirectImage_add_two_puncturedAffineLine_of_field (K : Type u) [Field K]
    {f : K[X]} (hf : f ≠ 0) {ℓ : ℕ} (hℓ : IsUnit (ℓ : K))
    (G : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (hG : IsNTorsionSheaf ℓ G) (q : ℕ) :
    IsZero
      (((Spec.map (CommRingCat.ofHom
        (algebraMap K (Localization.Away f)))).smallEtaleHigherDirectImage (q + 2)).obj
        (((Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away f)))).smallEtalePullback
          AddCommGrpCat.{u}).obj G)) := by
  let R := Localization.Away f
  let π : Spec (.of R) ⟶ Spec (.of K) := Spec.map (crH (algebraMap K R))
  refine isZero_of_stalks_isZero _ fun Ω _ _ x ↦ ?_
  let ψ : CommRingCat.of K ⟶ CommRingCat.of Ω := (Scheme.Spec.preimage x).unop
  let _ : Algebra K Ω := ψ.hom.toAlgebra
  have hx : Spec.map (crH (algebraMap K Ω)) ≫ 𝟙 (Spec (.of K)) = x := by
    rw [comp_id]; exact Scheme.Spec.map_preimage x
  let A := TauCeti.StrictHenselization.algebra K Ω; let kA := IsLocalRing.ResidueField A
  let eRes : A ≃+* kA := strictHenselizationResidueEquiv K Ω
  let eResAlg : A ≃ₐ[K] kA := AlgEquiv.ofRingEquiv (f := eRes) fun _ ↦ rfl
  let ysh : Spec (.of A) ⟶ Spec (.of K) := Spec.map (crH (algebraMap K A)) ≫ 𝟙 (Spec (.of K))
  let yshK : Spec (.of kA) ⟶ Spec (.of K) := Spec.map (crH eRes.toRingHom) ≫ ysh
  have hSt := higherDirectImageStalkIsoStrictLocal (f := π) (ι := 𝟙 (Spec (.of K))) (Ω := Ω)
    ((eB π).obj G) (q + 2)
  have hSub : Subsingleton (((pullback.fst π ysh).smallEtalePullback Ab.{u}).obj
      ((eB π).obj G) |>.H (q + 2)) := by
    let fK : kA[X] := f.map (algebraMap K kA)
    have hfK : fK ≠ 0 := fun h0 ↦
      hf (Polynomial.map_injective (algebraMap K kA) (algebraMap K kA).injective
        (h0.trans (Polynomial.map_zero _).symm))
    let pA : Spec (.of (Localization.Away fK)) ⟶ Spec (.of kA) :=
      Spec.map (crH (algebraMap kA (Localization.Away fK)))
    let eComm : (R ⊗[K] A) ≃+* (kA ⊗[K] R) :=
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[K] R) eResAlg).trans
        (Algebra.TensorProduct.comm K R kA)).toRingEquiv
    let eRing : (R ⊗[K] A) ≃+* Localization.Away fK := eComm.trans (polyLocTensorEquiv K kA f)
    let ePb : pullback π ysh ≅ Spec (.of (Localization.Away fK)) :=
      pullback.congrHom rfl (comp_id _) ≪≫ pullbackSpecIso K R A ≪≫
        Scheme.Spec.mapIso eRing.symm.toCommRingCatIso.op
    have hSq : ePb.inv ≫ pullback.fst π ysh ≫ π = pA ≫ yshK := by
      refine ((cA (ePb.inv ≫ ·) pullback.condition).trans (assoc _ _ _).symm).trans <|
        (cA (· ≫ ysh) ?_).trans (assoc pA _ ysh)
      refine (pullbackSpecIso_congr_ringEquiv_inv_snd eRing).trans ?_
      dsimp only [pA]; rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext a
      change eRing ((1 : R) ⊗ₜ[K] a) = algebraMap kA (Localization.Away fK) (eRes a)
      simp [eRing, eComm, eResAlg, polyLocTensorEquiv]; rfl
    let eSh : (eB ePb.inv).obj ((eB (pullback.fst π ysh)).obj ((eB π).obj G)) ≅
        (eB pA).obj ((eB yshK).obj G) :=
      (PaperLib.EtaleCohomology.smallEtalePullbackComp ePb.inv (pullback.fst π ysh)).symm.app _ ≪≫
      (PaperLib.EtaleCohomology.smallEtalePullbackComp
        (ePb.inv ≫ pullback.fst π ysh) π).symm.app G ≪≫
      (PaperLib.EtaleCohomology.smallEtalePullbackEq (by rw [assoc, hSq])).app G ≪≫
      (PaperLib.EtaleCohomology.smallEtalePullbackComp pA yshK).app G
    have hV : Subsingleton (((eB pA).obj ((eB yshK).obj G)).H (q + 2)) :=
      subsingleton_puncturedAffineLine_H_add_two_of_isSepClosed kA hfK
        (isUnit_nat_map_cb (algebraMap K kA) hℓ) ((eB yshK).obj G)
        (isNTorsionSheaf_pullback yshK hG) q
    have h1 : Subsingleton (((eB ePb.inv).obj ((eB (pullback.fst π ysh)).obj ((eB π).obj G))).H
        (q + 2)) := @Equiv.subsingleton _ _ (sheafHMapIsoEquiv eSh (q + 2)).toEquiv hV
    exact @Equiv.subsingleton _ _
      (AddEquiv.ofBijective _ (ePb.inv.bijective_smallEtaleCohomologyPullback _ (q + 2))).toEquiv h1
  have hIsoSt :
      (ptEt x).sheafFiber.obj ((π.smallEtaleHigherDirectImage (q + 2)).obj ((eB π).obj G)) ≅
      AddCommGrpCat.of ((((pullback.fst π ysh).smallEtalePullback Ab.{u}).obj ((eB π).obj G)).H
        (q + 2)) :=
    eqToIso (congrArg (fun z ↦ (ptEt z).sheafFiber.obj _) hx.symm) ≪≫ hSt
  exact IsZero.of_iso (AddCommGrpCat.isZero_of_subsingleton _) hIsoSt

/-- Over any `0`-dimensional strictly Henselian local ring `A`, for any `f : A[X]` with nonzero
closed-fiber reduction, `IsUnit (ℓ : A)`, and `ℓ`-torsion `G` on `Spec A`,
`H^{q + 2}_ét(Spec A[X][1/f], π^* G) = 0`. -/
theorem subsingleton_puncturedAffineLine_H_add_two_zeroDim_strictHenselian (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    (hNil : IsLocalRing.maximalIdeal A ≤ nilradical A) {f : A[X]}
    (hf : f.map (IsLocalRing.residue A) ≠ 0) {ℓ : ℕ} (hℓ : IsUnit (ℓ : A))
    (G : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u})
    (hG : IsNTorsionSheaf ℓ G) (q : ℕ) :
    Subsingleton
      ((((Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))).smallEtalePullback
        AddCommGrpCat.{u}).obj G).H (q + 2)) := by
  let k := IsLocalRing.ResidueField A; let f0 : k[X] := f.map (IsLocalRing.residue A)
  let R := Localization.Away f; let R0 := Localization.Away f0
  let φ : R →+* R0 := IsLocalization.Away.lift f
    (g := (algebraMap k[X] R0).comp (Polynomial.mapRingHom (IsLocalRing.residue A)))
    (by change IsUnit (algebraMap k[X] R0 f0); exact IsLocalization.Away.algebraMap_isUnit f0)
  have hφ_eq (q : A[X]) : φ (algebraMap A[X] R q) =
      algebraMap k[X] R0 (q.map (IsLocalRing.residue A)) :=
    IsLocalization.Away.lift_eq (x := f) _ q
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨⟨q0, ⟨_, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f0) y
    obtain ⟨qA, hqA⟩ := Polynomial.map_surjective (IsLocalRing.residue A)
      Ideal.Quotient.mk_surjective q0
    let sf : Submonoid.powers f := ⟨f ^ m, m, rfl⟩
    refine ⟨IsLocalization.mk' R qA sf, ?_⟩
    dsimp only; rw [IsLocalization.eq_mk'_iff_mul_eq]
    have h1 := cA φ (IsLocalization.mk'_spec' R qA sf); rw [map_mul, hφ_eq, hφ_eq] at h1
    rw [Polynomial.map_pow, hqA, mul_comm] at h1; exact h1
  have hφ_ker : RingHom.ker φ ≤ nilradical R := fun x hx ↦ by
    obtain ⟨⟨qA, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) x
    rw [RingHom.mem_ker] at hx
    have h0 : algebraMap k[X] R0 (qA.map (IsLocalRing.residue A)) = 0 := by
      have h1 := cA φ (IsLocalization.mk'_spec' R qA s)
      rw [map_mul, hx, mul_zero, hφ_eq] at h1; exact h1.symm
    have hq0 : qA.map (IsLocalRing.residue A) = 0 :=
      IsLocalization.injective R0 (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf))
        (h0.trans (map_zero _).symm)
    have hqNil : IsNilpotent qA := by
      rw [Polynomial.as_sum_range_C_mul_X_pow qA]
      refine Finset.sum_induction (fun d ↦ Polynomial.C (qA.coeff d) * Polynomial.X ^ d)
        (fun x ↦ IsNilpotent x) (fun a b ha hb ↦ (Commute.all a b).isNilpotent_add ha hb)
        IsNilpotent.zero fun d _ ↦ ?_
      have hd : IsLocalRing.residue A (qA.coeff d) = 0 := by
        rw [← Polynomial.coeff_map, hq0, Polynomial.coeff_zero]
      obtain ⟨n, hn⟩ := hNil ((IsLocalRing.residue_eq_zero_iff _).mp hd)
      exact ⟨n, by rw [mul_pow, ← map_pow, hn, map_zero, zero_mul]⟩
    obtain ⟨N, hN⟩ := hqNil
    exact ⟨N, by change IsLocalization.mk' R qA s ^ N = 0
                 rw [← IsLocalization.mk'_pow, hN, IsLocalization.mk'_zero]⟩
  have : TauCeti.AlgebraicGeometry.IsThickening (Spec.map (crH φ)) :=
    (TauCeti.AlgebraicGeometry.IsThickening.SpecMap_iff _ hφ_surj).mpr hφ_ker
  let πA : Spec (.of R) ⟶ Spec (.of A) := Spec.map (crH (algebraMap A R))
  let πk : Spec (.of R0) ⟶ Spec (.of k) := Spec.map (crH (algebraMap k R0))
  let iA : Spec (.of k) ⟶ Spec (.of A) := Spec.map (crH (IsLocalRing.residue A))
  let iR : Spec (.of R0) ⟶ Spec (.of R) := Spec.map (crH φ)
  have hsq : iR ≫ πA = πk ≫ iA := by
    dsimp only [iR, πA, πk, iA]; rw [← Spec.map_comp, ← Spec.map_comp]; congr 1
    apply CommRingCat.hom_ext; ext a
    change φ (algebraMap A[X] R (Polynomial.C a)) = algebraMap k[X] R0 (Polynomial.C _)
    rw [hφ_eq, Polynomial.map_C]; rfl
  let eSh : (eB iR).obj ((eB πA).obj G) ≅ (eB πk).obj ((eB iA).obj G) :=
    (PaperLib.EtaleCohomology.smallEtalePullbackComp iR πA).symm.app G ≪≫
    (PaperLib.EtaleCohomology.smallEtalePullbackEq hsq).app G ≪≫
    (PaperLib.EtaleCohomology.smallEtalePullbackComp πk iA).app G
  have hsubK := subsingleton_puncturedAffineLine_H_add_two_of_isSepClosed k hf
    (isUnit_nat_map_cb (IsLocalRing.residue A) hℓ) ((eB iA).obj G)
    (isNTorsionSheaf_pullback iA hG) q
  exact @Equiv.subsingleton _ _
    ((iR.smallEtaleCohomologyPullbackAddEquiv ((eB πA).obj G) (q + 2)).trans
      (sheafHMapIsoEquiv eSh (q + 2))).toEquiv hsubK

end PuncturedAffineLineVanishing

/-! ### Section 3: Unconditional Discharge of `LineBaseChange` and `H¹_ét(𝔸¹_A, μ_ℓ) = 0` -/

section UnconditionalLineBaseChange

/-- **Unconditional Hilbert 90 surjectivity**: for every scheme `X`, the Zariski-to-étale Leray
edge map `H¹_Zar(X, ε_{X,*} 𝔾_m) →+ H¹_ét(X, 𝔾_m)` is surjective. -/
theorem surjective_zariskiToEtaleLerayEdge_one_gm (X : Scheme.{u}) :
    Function.Surjective (zariskiToEtaleLerayEdge X X.smallEtaleGm 1) :=
  (zariskiToEtaleLerayEdgeGmOneAddEquiv X).surjective

/-- **Unconditional `H¹_ét(ℙ¹_A, μ_n^{⊗ r}) = 0`** over every strictly Henselian local ring `A`
with `IsUnit (n : A)` and every `r : ℕ`. -/
theorem subsingleton_projectiveLine_H1_muTensor_uncond (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (r : ℕ) :
    Subsingleton ((smallEtaleMuTensor (projectiveLine A) n r).H 1) :=
  subsingleton_projectiveLine_H1_muTensor A hn r
    (surjective_zariskiToEtaleLerayEdge_one_gm (projectiveLine A))

/-- **Unconditional degree-`1` proper base change for `ℙ¹_A`**: for every strictly Henselian local
ring `A`, `IsUnit (n : A)`, and `r : ℕ`, closed-fiber restriction on `H¹_ét(ℙ¹_A, μ_n^{⊗ r})` is
bijective. -/
theorem properBaseChangeProjectiveLine_one_bijective_uncond (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (r : ℕ) :
    Function.Bijective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r 1) :=
  properBaseChangeProjectiveLine_one_bijective A hn r
    (surjective_zariskiToEtaleLerayEdge_one_gm (projectiveLine A))
    (surjective_zariskiToEtaleLerayEdge_one_gm (projectiveLine (IsLocalRing.ResidueField A)))

/-- **Unconditional curve-Brauer vanishing `H^{d + 2}_ét(ℙ¹_k, 𝔾_m) = 0`** for every algebraically
closed field `k` and every `d : ℕ` (discharging `hBrk` in `LineBaseChange`). -/
theorem subsingleton_projectiveLine_H_add_two_gm_algClosed (k : Type u) [Field k] [IsAlgClosed k]
    (d : ℕ) : Subsingleton ((projectiveLine k).smallEtaleGm.H (d + 2)) := by
  let P1 := projectiveLine k
  let mv := projLineMVSquare k
  have hX4T : IsTerminal mv.X₄ := Scheme.Etale.mkIdTerminal P1
  have hA1 (r : ℕ) : Subsingleton ((Spec (.of k[X])).smallEtaleGm.H (r + 1)) :=
    @Equiv.subsingleton _ _ (smallEtaleGmHAddEquivOfSchemeIso (Scheme.Spec.mapIso
      (IsLocalization.atUnits k[X] (Submonoid.powers (1 : k[X]))
        (S := Localization.Away (1 : k[X]))
        (by rintro _ ⟨_, rfl⟩; simp)).toRingEquiv.toCommRingCatIso.op)
      (r + 1)).symm.toEquiv
      (subsingleton_H_succ_smallEtaleGm_localization_away_polynomial (k := k) (f := 1)
        one_ne_zero r)
  have hChart {U : P1.Etale} {R : Type u} [CommRing R] (eU : Spec (.of R) ≅ U.left) (r : ℕ)
      (hR : Subsingleton ((Spec (.of R)).smallEtaleGm.H r)) :
      Subsingleton (P1.smallEtaleGm.H' r U) :=
    @Equiv.subsingleton _ _
      ((smallEtaleH'AddEquivSliceH P1 U P1.smallEtaleGm r).trans <|
        (sheafHMapIsoEquiv (smallEtaleSliceRestrictGmIso U) r).trans
          (smallEtaleGmHAddEquivOfSchemeIso eU r).symm).toEquiv hR
  have hX1 : Subsingleton (P1.smallEtaleGm.H' (d + 1) mv.X₁) :=
    hChart (projLineOverlapIso k) (d + 1)
      (subsingleton_H_succ_smallEtaleGm_localization_away_polynomial (k := k)
        Polynomial.X_ne_zero d)
  have hX2 : Subsingleton (P1.smallEtaleGm.H' (d + 2) mv.X₂) :=
    hChart (projectiveLine.polynomialChartι k 0).isoOpensRange (d + 2) (hA1 (d + 1))
  have hX3 : Subsingleton (P1.smallEtaleGm.H' (d + 2) mv.X₃) :=
    hChart (projectiveLine.polynomialChartι k 1).isoOpensRange (d + 2) (hA1 (d + 1))
  exact @Equiv.subsingleton _ _
    ((P1.smallEtaleGm.cohomologyPresheafObjIsoH (d + 2)
      hX4T).addCommGroupIsoToAddEquiv.symm.toEquiv)
    (mv.subsingleton_H'_X₄ P1.smallEtaleGm (d + 1) (d + 2) rfl hX1 hX2 hX3)

private lemma exists_addEquiv_muTensorGroup_zmod (k : Type u) [Field k] [IsSepClosed k]
    {n : ℕ} (hn : IsUnit (n : k)) :
    ∀ s : ℕ, Nonempty (ZMod n ≃+ muTensorGroup k n s) := by
  have : NeZero n := ⟨neZero_of_isUnit_nat hn⟩
  obtain ⟨e1⟩ := exists_linearEquiv_rootsOfUnity k n hn
  let e1' : ZMod n ≃+ Additive (rootsOfUnity n k) :=
    (ULift.ringEquiv (R := ZMod n)).symm.toAddEquiv.trans e1.toAddEquiv
  intro s; induction s with
  | zero => exact ⟨(ULift.ringEquiv (R := ZMod n)).symm.toAddEquiv⟩
  | succ s ih =>
    cases s with
    | zero => exact ⟨e1'⟩
    | succ s' =>
      obtain ⟨ePrev⟩ := ih
      let g : muTensorGroup k n (s' + 2) →+ ZMod n :=
        (TensorProduct.lift
          (LinearMap.mk₂ ℤ (fun a u ↦ ePrev.symm a * e1'.symm u)
            (fun _ _ _ ↦ by simp [add_mul])
            (fun c a u ↦ by simp [zsmul_eq_mul, mul_assoc])
            (fun _ _ _ ↦ by simp [mul_add])
            (fun c a u ↦ by simp [zsmul_eq_mul, mul_left_comm]))).toAddMonoidHom
      let f : ZMod n →+ muTensorGroup k n (s' + 2) :=
        { toFun c := ePrev c ⊗ₜ[ℤ] e1' 1, map_zero' := by simp
          map_add' _ _ := by simp [TensorProduct.add_tmul] }
      refine ⟨AddEquiv.ofBijective f
        (Function.bijective_iff_has_inverse.mpr ⟨g, fun c ↦ ?_, fun x ↦ ?_⟩)⟩
      · change ePrev.symm (ePrev c) * e1'.symm (e1' 1) = c; simp
      · refine TensorProduct.inductionOn x (fun a u ↦ ?_)
          fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]
        obtain ⟨m, hm⟩ := ZMod.intCast_surjective (e1'.symm u)
        have hu : u = m • e1' 1 := by
          rw [← e1'.apply_symm_apply u, ← hm, ← map_zsmul, zsmul_one]
        change ePrev (ePrev.symm a * e1'.symm u) ⊗ₜ[ℤ] e1' 1 = a ⊗ₜ[ℤ] u
        rw [← hm, show ePrev (ePrev.symm a * (m : ZMod n)) = m • a by
          rw [mul_comm, ← zsmul_eq_mul, map_zsmul, AddEquiv.apply_symm_apply],
          hu, TensorProduct.smul_tmul]

private lemma isSepClosed_residueField_of_field (F : Type u) [Field F] [IsSepClosed F] :
    IsSepClosed (IsLocalRing.ResidueField F) :=
  IsSepClosed.of_ringEquiv
    (RingEquiv.ofBijective (IsLocalRing.residue F)
      ⟨(IsLocalRing.residue F).injective, Ideal.Quotient.mk_surjective⟩)

private def muTensorZeroToOnePresheafCb {R : Type u} [CommRing R] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) {n : ℕ} (ζ : rootsOfUnity n R) :
    muTensorPresheaf X n 0 ⟶ muTensorPresheaf X n 1 where
  app U := AddCommGrpCat.ofHom ((muTensorPair Γ(U.unop.left, ⊤) n 0).flip
    ((restrictRootsOfUnity ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.unop.hom ≫ π).appTop).hom
      n).toAdditive (Additive.ofMul ζ)))
  naturality {U V} ψ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun c ↦ by
    let c₀ : ULift.{u} (ZMod n) := c
    change c₀.down • _ = (restrictRootsOfUnity ψ.unop.left.appTop.hom n).toAdditive (c₀.down • _)
    rw [ZMod.map_smul]; congr 1
    apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
    have hψ : ((Scheme.ΓSpecIso (.of R)).inv ≫ (V.unop.hom ≫ π).appTop).hom =
        ψ.unop.left.appTop.hom.comp
          ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.unop.hom ≫ π).appTop).hom :=
      cA CommRingCat.Hom.hom (by
        rw [← MorphismProperty.Over.w ψ.unop, assoc, Scheme.Hom.comp_appTop, ← assoc]; rfl)
    exact cA (fun g ↦ g ((ζ : Rˣ) : R)) hψ

private def muTensorZeroToOneCb {R : Type u} [CommRing R] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) {n : ℕ} (ζ : rootsOfUnity n R) :
    smallEtaleMuTensor X n 0 ⟶ smallEtaleMuTensor X n 1 :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (muTensorZeroToOnePresheafCb π ζ)

private lemma muTensorZeroToOneCb_pullback {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R))
    (hsq : f ≫ πY = πX ≫ Spec.map (crH φ)) {n : ℕ} (ζ : rootsOfUnity n R) (q : ℕ)
    (x : (smallEtaleMuTensor Y n 0).H q) :
    smallEtaleMuTensorCohomologyPullback f n 1 q (Sheaf.H.map (muTensorZeroToOneCb πY ζ) q x) =
      Sheaf.H.map (muTensorZeroToOneCb πX (restrictRootsOfUnity φ n ζ)) q
        (smallEtaleMuTensorCohomologyPullback f n 0 q x) := by
  refine smallEtaleSheafCohomologyPullback_naturality f _ _ ?_ q x
  let J := X.smallEtaleTopology; let adj := sheafificationAdjunction Y.smallEtaleTopology Ab.{u}
  apply (adj.homEquiv _ _).injective
  refine (adj.homEquiv_naturality_left (muTensorZeroToOnePresheafCb πY ζ) _).trans
    (Eq.trans ?_ (adj.homEquiv_naturality_right (smallEtaleMuTensorPushHom f n 0) _).symm)
  dsimp only [adj, muTensorZeroToOneCb]
  rw [homEquiv_smallEtaleMuTensorPushHom, homEquiv_smallEtaleMuTensorPushHom]
  apply NatTrans.ext; funext U; let V := f.smallEtaleBaseChange.op.obj U
  have hnat := (NatTrans.congr_app (toSheafify_naturality J
    (muTensorZeroToOnePresheafCb πX (restrictRootsOfUnity φ n ζ))) V).symm
  change ((muTensorZeroToOnePresheafCb πY ζ).app U ≫ (muTensorPresheafPushHom f n 1).app U) ≫
      (toSheafify J (muTensorPresheaf X n 1)).app V =
    (muTensorPresheafPushHom f n 0).app U ≫ ((toSheafify J (muTensorPresheaf X n 0)).app V ≫ _)
  refine (cA (· ≫ (toSheafify J (muTensorPresheaf X n 1)).app V) ?_).trans
    ((assoc _ _ _).trans (cA (_ ≫ ·) hnat.symm))
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro c; let c₀ : ULift.{u} (ZMod n) := c
  refine (ZMod.map_smul (restrictRootsOfUnity ((smallEtaleStructPushHom f).hom.app U).hom
    n).toAdditive c₀.down _).trans (cA (c₀.down • ·) ?_)
  apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
  let eU := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)
  have hscheme : (eU.hom ≫ pullback.fst U.unop.hom f) ≫ (U.unop.hom ≫ πY) =
      ((f.smallEtaleBaseChange.obj U.unop).hom ≫ πX) ≫ Spec.map (crH φ) :=
    (assoc _ _ _).trans <| (cA (eU.hom ≫ ·) (pullback.condition_assoc πY)).trans <|
      ((assoc _ _ _).symm.trans <| (cA (· ≫ f ≫ πY) (Over.w
        (f.smallEtaleBaseChangeCompForgetIso.hom.app U.unop)))).trans <|
      (cA (_ ≫ ·) hsq).trans (assoc _ _ _).symm
  have hinv : (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (crH φ)).appTop =
      crH φ ≫ (Scheme.ΓSpecIso (.of S)).inv := by
    rw [Iso.inv_comp_eq, ← assoc, Iso.eq_comp_inv]; exact Scheme.ΓSpecIso_naturality (crH φ)
  have hcomm : ((smallEtaleStructPushHom f).hom.app U).hom.comp
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.unop.hom ≫ πY).appTop).hom =
      ((Scheme.ΓSpecIso (.of S)).inv ≫
        ((f.smallEtaleBaseChange.obj U.unop).hom ≫ πX).appTop).hom.comp φ :=
    cA CommRingCat.Hom.hom <| (assoc _ _ _).trans <|
      (cA ((Scheme.ΓSpecIso (.of R)).inv ≫ ·)
        ((Scheme.Hom.comp_appTop _ _).symm.trans <|
          (cA Scheme.Hom.appTop hscheme).trans (Scheme.Hom.comp_appTop _ _))).trans <|
      (assoc _ _ _).symm.trans <| (cA (· ≫ _) hinv).trans (assoc _ _ _)
  exact cA (fun g ↦ g ((ζ : Rˣ) : R)) hcomm

private lemma isIso_muTensorZeroToOneCb {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))
    {n : ℕ} (hn : IsUnit (n : A)) (ζ : rootsOfUnity n A)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val))
    (hpow : ∀ u : rootsOfUnity n A, ∃ i : Fin n, u = ζ ^ i.val) :
    IsIso (muTensorZeroToOneCb π ζ) := by
  have : NeZero n := ⟨neZero_of_isUnit_nat hn⟩
  have : IsCyclic (rootsOfUnity n A) := ⟨⟨ζ, fun u ↦ let ⟨i, hi⟩ := hpow u; ⟨i.val, by simp [hi]⟩⟩⟩
  have hprim := isPrimitiveRoot_of_sep hn ζ hsep
  let e0 : muTensorGroup A n 0 ≃+ muTensorGroup A n 1 :=
    (ULift.ringEquiv (R := ZMod n)).toAddEquiv.trans hprim.zmodEquivRootsOfUnity
  have := isIso_smallEtaleMuTensorConstHom π hn 0; have := isIso_smallEtaleMuTensorConstHom π hn 1
  have hsq : smallEtaleMuTensorConstHom π n 0 ≫ muTensorZeroToOneCb π ζ =
      (constantSheaf X.smallEtaleTopology Ab.{u}).map e0.toAddCommGrpIso.hom ≫
        smallEtaleMuTensorConstHom π n 1 := by
    change (presheafToSheaf X.smallEtaleTopology Ab.{u}).map _ ≫
        (presheafToSheaf X.smallEtaleTopology Ab.{u}).map _ =
      (presheafToSheaf X.smallEtaleTopology Ab.{u}).map _ ≫
        (presheafToSheaf X.smallEtaleTopology Ab.{u}).map _
    rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
    apply NatTrans.ext; funext U; apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro c
    let ψ := ((Scheme.ΓSpecIso (.of A)).inv ≫ (U.unop.hom ≫ π).appTop).hom
    refine (ZMod.map_smul (restrictRootsOfUnity ψ n).toAdditive c.down
      (Additive.ofMul ζ)).symm.trans (cA (restrictRootsOfUnity ψ n).toAdditive ?_)
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective c.down
    change c.down • Additive.ofMul ζ = hprim.zmodEquivRootsOfUnity c.down
    rw [← hm, Int.cast_smul_eq_zsmul]
    exact Additive.toMul.injective <| Subtype.ext
      (hprim.coe_zmodEquivRootsOfUnity_apply_intCast m).symm
  rw [(IsIso.eq_inv_comp _).mpr hsq]; infer_instance

private def smallEtaleMuTensorProjLineIsoMu (k : Type u) [Field k] [IsSepClosed k] {n : ℕ}
    (hn : IsUnit (n : k)) (r : ℕ) :
    smallEtaleMuTensor (projectiveLine k) n r ≅ (projectiveLine k).smallEtaleMu n :=
  have := isSepClosed_residueField_of_field k
  let eCodM := (exists_addEquiv_muTensorGroup_zmod k hn r).some
  let eMuM := (exists_addEquiv_muTensorGroup_zmod k hn 1).some
  let π := projectiveLine k ↘ Spec (.of k)
  have := isIso_smallEtaleMuTensorConstHom π hn r; have := isIso_smallEtaleMuTensorConstHom π hn 1
  (asIso (smallEtaleMuTensorConstHom π n r)).symm ≪≫
    (constantSheaf (projectiveLine k).smallEtaleTopology Ab.{u}).mapIso
      (eCodM.symm.trans eMuM).toAddCommGrpIso ≪≫
    asIso (smallEtaleMuTensorConstHom π n 1) ≪≫ smallEtaleMuTensorOneIso (projectiveLine k) n

/-- **Unconditional bijectivity of `chernTwistMap` over every separably closed field `k`**:
no `IsAlgClosed` or curve-Brauer assumption is needed. -/
theorem chernTwistMap_bijective_sepClosed (k : Type u) [Field k] [IsSepClosed k] {n : ℕ}
    (hn : IsUnit (n : k)) (s : ℕ) :
    Function.Bijective (chernTwistMap k n (isUnit_nat_projectiveLine hn) s) := by
  have : NeZero n := ⟨neZero_of_isUnit_nat hn⟩; have := isSepClosed_residueField_of_field k
  have hinj : Function.Injective (chernTwistMap k n (isUnit_nat_projectiveLine hn) s) :=
    chernTwistMap_injective k hn s (surjective_zariskiToEtaleLerayEdge_one_gm (projectiveLine k))
  obtain ⟨eDom⟩ := exists_addEquiv_muTensorGroup_zmod k hn s
  let eCod : (smallEtaleMuTensor (projectiveLine k) n (s + 1)).H 2 ≃+ ZMod n :=
    (sheafHMapIsoEquiv (smallEtaleMuTensorProjLineIsoMu k hn (s + 1)) 2).trans
      (projLineH2MuAddEquiv k n hn)
  have hbijZ : Function.Bijective
      (eCod ∘ chernTwistMap k n (isUnit_nat_projectiveLine hn) s ∘ eDom) :=
    Finite.injective_iff_bijective.mp (eCod.injective.comp (hinj.comp eDom.injective))
  refine ⟨hinj, fun y ↦ ?_⟩; obtain ⟨a, ha⟩ := hbijZ.2 (eCod y); exact ⟨eDom a, eCod.injective ha⟩

/-- **Proper base change for `ℙ¹_A` discharging `h90A`, `h90k`, and `hBrk`** over EVERY strictly
Henselian local ring `A` (even with imperfect separably closed residue field `k`): only `hBrA`
remains. -/
theorem properBaseChangeProjectiveLine_bijective_of_brauerA (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (r q : ℕ)
    (hBrA : ∀ d : ℕ, Subsingleton ((projectiveLine A).smallEtaleGm.H (d + 2))) :
    Function.Bijective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r q) := by
  let k := IsLocalRing.ResidueField A
  have hnk : IsUnit (n : k) := isUnit_nat_map_cb (IsLocalRing.residue A) hn
  have : NeZero n := ⟨neZero_of_isUnit_nat hnk⟩
  have h90A := surjective_zariskiToEtaleLerayEdge_one_gm (projectiveLine A)
  match q with
  | 0 => exact properBaseChangeProjectiveLine_zero_bijective A hn r
  | 1 => exact properBaseChangeProjectiveLine_one_bijective_uncond A hn r
  | 2 =>
    have hsucc (s : ℕ) : Function.Bijective
        (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n (s + 1) 2) := by
      have heq :
          (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n (s + 1) 2) ∘
            (chernTwistMap A n (isUnit_nat_projectiveLine hn) s) =
          (chernTwistMap k n (isUnit_nat_projectiveLine hnk) s) ∘
            (muTensorGroupResidueEquiv A hn s) :=
        funext fun a ↦ chernTwistMap_pullback (IsLocalRing.residue A) n
          (isUnit_nat_projectiveLine hn) (isUnit_nat_projectiveLine hnk) s a
      have hL := chernTwistMap_bijective A hn s h90A (hBrA 0)
      have hR := (chernTwistMap_bijective_sepClosed k hnk s).comp
        (muTensorGroupResidueEquiv A hn s).bijective
      exact ⟨fun b₁ b₂ hb ↦ by
          obtain ⟨a₁, rfl⟩ := hL.2 b₁; obtain ⟨a₂, rfl⟩ := hL.2 b₂
          exact congrArg _ (hR.1 (by
            simpa only [Function.comp_apply] using
              (congrFun heq a₁).symm.trans (hb.trans (congrFun heq a₂)))),
        fun c ↦ let ⟨a, ha⟩ := hR.2 c
          ⟨chernTwistMap A n (isUnit_nat_projectiveLine hn) s a, (congrFun heq a).trans ha⟩⟩
    cases r with
    | succ s => exact hsucc s
    | zero =>
      have := isSepClosed_residueField_of_field k
      obtain ⟨ζ, hsep, hpow⟩ := exists_primitiveRoot_of_strictlyHenselian A hn
      let ζk := restrictRootsOfUnity (IsLocalRing.residue A) n ζ
      have hsepK : ∀ i j : Fin n, i ≠ j →
          IsUnit (((ζk : kˣ) : k) ^ i.val - ((ζk : kˣ) : k) ^ j.val) := fun i j hij ↦ by
        change IsUnit (IsLocalRing.residue A (((ζ : Aˣ) : A)) ^ i.val -
          IsLocalRing.residue A (((ζ : Aˣ) : A)) ^ j.val)
        rw [← map_pow, ← map_pow, ← map_sub]
        exact (hsep i j hij).map (IsLocalRing.residue A)
      have hpowK := rootsOfUnity_eq_pow_of_isLocalRing (IsLocalRing.residue A) hn ζ hsep
      have := isIso_muTensorZeroToOneCb (projectiveLine A ↘ Spec (.of A)) hn ζ hsep hpow
      have := isIso_muTensorZeroToOneCb (projectiveLine k ↘ Spec (.of k)) hnk ζk hsepK hpowK
      have hbiA : Function.Bijective
          (Sheaf.H.map (muTensorZeroToOneCb (projectiveLine A ↘ Spec (.of A)) ζ) 2) :=
        (sheafHMapIsoEquiv
          (asIso (muTensorZeroToOneCb (projectiveLine A ↘ Spec (.of A)) ζ)) 2).bijective
      have hbik : Function.Bijective
          (Sheaf.H.map (muTensorZeroToOneCb (projectiveLine k ↘ Spec (.of k)) ζk) 2) :=
        (sheafHMapIsoEquiv
          (asIso (muTensorZeroToOneCb (projectiveLine k ↘ Spec (.of k)) ζk)) 2).bijective
      have hcomp : Function.Bijective
          (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n 1 2 ∘
            Sheaf.H.map (muTensorZeroToOneCb (projectiveLine A ↘ Spec (.of A)) ζ) 2) :=
        (hsucc 0).comp hbiA
      have hcomm :
          (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n 1 2 ∘
            Sheaf.H.map (muTensorZeroToOneCb (projectiveLine A ↘ Spec (.of A)) ζ) 2) =
          (Sheaf.H.map (muTensorZeroToOneCb (projectiveLine k ↘ Spec (.of k)) ζk) 2 ∘
            smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n 0 2) :=
        funext fun x ↦ muTensorZeroToOneCb_pullback (IsLocalRing.residue A)
          (projectiveLineClosedFiber A) _ _ (projectiveLineMap_comp_over _) ζ 2 x
      rw [hcomm] at hcomp
      exact ⟨fun _ _ h ↦ hcomp.1 (cA (Sheaf.H.map (muTensorZeroToOneCb _ ζk) 2) h), fun y ↦
        let ⟨x, hx⟩ := hcomp.2 (Sheaf.H.map (muTensorZeroToOneCb _ ζk) 2 y); ⟨x, hbik.1 hx⟩⟩
  | d + 3 =>
    have := subsingleton_projectiveLine_H_add_three_muTensor A hn r d hBrA
    have : Subsingleton ((smallEtaleMuTensor (projectiveLine k) n r).H (d + 3)) :=
      @Equiv.subsingleton _ _
        (sheafHMapIsoEquiv (smallEtaleMuTensorProjLineIsoMu k hnk r) (d + 3)).toEquiv
        (subsingleton_projLine_H_mu_of_ne_zero_ne_two k n hnk (by omega) (by omega))
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- **Zero-hypothesis proper base change for `ℙ¹_A` over any `0`-dimensional local ring `A`**:
for every local ring `A` with `IsLocalRing.maximalIdeal A ≤ nilradical A` (including every Artinian
local ring), every abelian small-étale sheaf `F` on `ℙ¹_A`, and every degree `q : ℕ`,
`H^q_ét(ℙ¹_A, F) ≃+ H^q_ét(ℙ¹_k, i₀^* F)`. -/
theorem properBaseChangeProjectiveLine_zeroDim_bijective_uncond (A : Type u) [CommRing A]
    [IsLocalRing A] (hNil : IsLocalRing.maximalIdeal A ≤ nilradical A)
    (F : Sheaf (projectiveLine A).smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    Function.Bijective
      ((projectiveLineClosedFiber A).smallEtaleCohomologyPullback F q) :=
  closedFiberBaseChange_zeroDim_local_bijective A hNil
    (isPullback_projectiveLineClosedFiber A) F q

/-- **Affine-line `H¹_ét(Spec A[X], μ_ℓ) = 0`** for every integrally closed domain strictly
Henselian local ring `A` and every `ℓ : ℕ` invertible in `A`. -/
theorem subsingleton_affineLine_H1_mu_of_isIntegrallyClosed_strictHenselian (A : Type u)
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {ℓ : ℕ} (hℓ : IsUnit (ℓ : A)) :
    Subsingleton (((Spec (.of A[X])).smallEtaleMu ℓ).H 1) := by
  let S := Spec (.of A[X])
  have hℓS : IsUnit (ℓ : Γ(S, ⊤)) := isUnit_nat_map_cb
    ((Scheme.ΓSpecIso (.of A[X])).inv.hom.comp Polynomial.C) hℓ
  have : IsLocalRing Γ(Spec (.of A), ⊤) :=
    (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv.isLocalRing
  have hPicA : Subsingleton (CommRing.Pic A) :=
    @Equiv.subsingleton _ _ (TauCeti.AlgebraicGeometry.specPicMulEquiv (.of A)).toEquiv
      (TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_of_isAffine_of_isLocalRing _)
  have hPicAX : Subsingleton (TauCeti.AlgebraicGeometry.LineBundleClass S) :=
    @Equiv.subsingleton _ _ ((CommRing.Pic.polynomialMulEquiv A).trans
      (TauCeti.AlgebraicGeometry.specPicMulEquiv (.of A[X]))).symm.toEquiv hPicA
  have hGm1 : Subsingleton (S.smallEtaleGm.H 1) := (schemeHilbert90 S).injective.subsingleton
  have : Subsingleton ((S.smallEtaleKummerShortComplex ℓ).X₂.H 1) := hGm1
  have hsc := Scheme.shortExact_smallEtaleKummerShortComplex S ℓ hℓS
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := Sheaf.H.longSequence_exact₁ hsc x (Subsingleton.elim _ _) rfl
  rw [← S.smallEtaleGmH0AddEquiv.symm_apply_apply y, ← S.kummerDelta_apply ℓ hℓS,
    S.kummerDelta_eq_zero_iff]
  let uP : (A[X])ˣ := Units.map (Scheme.ΓSpecIso (.of A[X])).hom.hom.toMonoidHom
    (S.smallEtaleGmH0AddEquiv y).toMul
  obtain ⟨c, hcU, hcEq⟩ := Polynomial.isUnit_iff.mp uP.isUnit
  have hℓ0 : ℓ ≠ 0 := neZero_of_isUnit_nat hℓ
  have : NeZero (ℓ : IsLocalRing.ResidueField A) :=
    ⟨(isUnit_nat_map_cb (IsLocalRing.residue A) hℓ).ne_zero⟩
  obtain ⟨z₀, hz₀⟩ := IsSepClosed.exists_pow_nat_eq (IsLocalRing.residue A c) ℓ
  obtain ⟨x₀, hx₀⟩ := IsLocalRing.residue_surjective z₀
  have hx₀u : IsUnit x₀ := (IsLocalRing.residue_ne_zero_iff_isUnit x₀).mp fun h0 ↦ by
    rw [hx₀] at h0; rw [h0, zero_pow hℓ0] at hz₀
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit c).mpr hcU) hz₀.symm
  obtain ⟨r, hr, _⟩ := TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq hℓ hx₀u (u := c)
    (by rw [hx₀, hz₀])
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ0
  have hru : IsUnit r := isUnit_of_mul_isUnit_left (by rw [← pow_succ', hr]; exact hcU)
  refine ⟨Units.map ((Scheme.ΓSpecIso (.of A[X])).inv.hom.comp Polynomial.C).toMonoidHom hru.unit,
    Units.ext <| (Scheme.ΓSpecIso (.of A[X])).commRingCatIsoToRingEquiv.injective ?_⟩
  change (Scheme.ΓSpecIso (.of A[X])).hom
      (((Scheme.ΓSpecIso (.of A[X])).inv (Polynomial.C r)) ^ (m + 1)) = (uP : A[X])
  rw [map_pow, (Scheme.ΓSpecIso (.of A[X])).inv_hom_id_apply, ← map_pow, hr, hcEq]

end UnconditionalLineBaseChange

/-! ### Section 4: Closed Ground Witnesses and Sharpness Counterexamples -/

section GroundWitnessesAndSharpness

/-- **`Spec ℚ` homotopy invariance**: `H^q_ét(Spec ℚ, G) ≃+ H^q_ét(Spec ℚ[X], π^* G)` for every
`2`-torsion small-étale sheaf `G` on `Spec ℚ` in every degree `q : ℕ`. -/
theorem bijective_affineLinePullback_rat (G : Sheaf (Spec (.of ℚ)).smallEtaleTopology AddCommGrpCat)
    (hG : IsNTorsionSheaf 2 G) (q : ℕ) :
    Function.Bijective
      ((Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* ℚ[X]))).smallEtaleCohomologyPullback
        G q) :=
  bijective_affineLinePullback_of_field ℚ
    (isUnit_iff_ne_zero.mpr (by norm_num) : IsUnit ((2 : ℕ) : ℚ)) G hG q

/-- **`DualNumber ℂ` base change**: unconditional `𝔸¹` and `ℙ¹` closed-fiber base change over the
Artinian strictly Henselian local ring `DualNumber ℂ` in every degree `q : ℕ`. -/
theorem bijective_dualNumber_complex_baseChange
    (F : Sheaf (projectiveLine (DualNumber ℂ)).smallEtaleTopology AddCommGrpCat)
    (G : Sheaf (Spec (.of (DualNumber ℂ))).smallEtaleTopology AddCommGrpCat)
    (hG : IsNTorsionSheaf 2 G) (q : ℕ) :
    Function.Bijective
        ((projectiveLineClosedFiber (DualNumber ℂ)).smallEtaleCohomologyPullback F q) ∧
      Function.Bijective
        ((Spec.map (CommRingCat.ofHom (R := DualNumber ℂ) (S := (DualNumber ℂ)[X])
          Polynomial.C)).smallEtaleCohomologyPullback G q) := by
  have : HenselianLocalRing (DualNumber ℂ) := TauCeti.HenselianLocalRing.of_finite ℂ (DualNumber ℂ)
  have hker : RingHom.ker (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom =
      IsLocalRing.maximalIdeal (DualNumber ℂ) := by
    ext x; rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, not_not]; rfl
  have : IsAlgClosed (IsLocalRing.ResidueField (DualNumber ℂ)) :=
    IsAlgClosed.of_ringEquiv ℂ (IsLocalRing.ResidueField (DualNumber ℂ))
      ((Ideal.quotEquivOfEq hker.symm).trans
        (RingHom.quotientKerEquivOfSurjective fun c ↦ ⟨TrivSqZeroExt.inl c, rfl⟩)).symm
  have hNil : IsLocalRing.maximalIdeal (DualNumber ℂ) ≤ nilradical (DualNumber ℂ) := fun x hx ↦ by
    have hfst : x.fst = 0 := by rw [← hker, RingHom.mem_ker] at hx; exact hx
    exact ⟨2, by ext <;> simp [pow_two, hfst]⟩
  have h2 : IsUnit ((2 : ℕ) : DualNumber ℂ) := isUnit_nat_map_cb (algebraMap ℂ (DualNumber ℂ))
    (isUnit_iff_ne_zero.mpr (by norm_num) : IsUnit ((2 : ℕ) : ℂ))
  exact ⟨properBaseChangeProjectiveLine_zeroDim_bijective_uncond (DualNumber ℂ) hNil F q,
    bijective_affineLinePullback_zeroDim_strictHenselian (DualNumber ℂ) hNil h2 G hG q⟩

/-- **`PowerSeries ℂ` Kummer vanishing**: `H¹_ét(Spec ℂ⟦π⟧[X], μ_2) = 0`. -/
theorem subsingleton_affineLine_H1_mu2_powerSeries_complex :
    Subsingleton (((Spec (.of (PowerSeries ℂ)[X])).smallEtaleMu 2).H 1) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries ℂ)) (PowerSeries ℂ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  have : HenselianLocalRing (PowerSeries ℂ) := inferInstance
  have : IsAlgClosed (IsLocalRing.ResidueField (PowerSeries ℂ)) :=
    IsAlgClosed.of_ringEquiv ℂ (IsLocalRing.ResidueField (PowerSeries ℂ))
      PowerSeries.residueFieldOfPowerSeries.symm
  have h2 : IsUnit ((2 : ℕ) : PowerSeries ℂ) :=
    isUnit_nat_map_cb PowerSeries.C (isUnit_iff_ne_zero.mpr (by norm_num) : IsUnit ((2 : ℕ) : ℂ))
  exact subsingleton_affineLine_H1_mu_of_isIntegrallyClosed_strictHenselian (PowerSeries ℂ) h2

/-- **Sharpness counterexample (`Artin–Schreier` in characteristic `p = ℓ`)**: dropping
`IsUnit (ℓ : k)` causes `𝔸¹`-homotopy invariance to fail even over an algebraically closed field
`k = AlgebraicClosure (ZMod p)` — `H¹_ét(Spec k[X], ℤ/p)` is nontrivial (witnessed by
`artinSchreierDelta X ≠ 0`), whereas `H¹_ét(Spec k, ℤ/p) = 0`. -/
theorem sharpness_affineLine_artinSchreier_H1_nontrivial (p : ℕ) [Fact p.Prime] :
    let k := AlgebraicClosure (ZMod p)
    Nontrivial (((Spec (.of k[X])).smallEtaleZMod p).H 1) ∧
      Subsingleton (((Spec (.of k)).smallEtaleZMod p).H 1) := by
  intro k; let S := Spec (.of k[X]); have hp : p.Prime := Fact.out
  have hpk : ((p : ℕ) : k) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) k) p, ZMod.natCast_self, map_zero]
  have hpS : ((p : ℕ) : Γ(S, ⊤)) = 0 := by
    rw [← map_natCast ((Scheme.ΓSpecIso (.of k[X])).inv.hom.comp Polynomial.C) p, hpk, map_zero]
  refine ⟨⟨S.artinSchreierDelta p hpS ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X), 0,
    fun h0 ↦ ?_⟩, Scheme.subsingleton_H_succ_of_isSepClosed k _ 0⟩
  obtain ⟨b, hb⟩ := (S.artinSchreierDelta_eq_zero_iff p hpS _).mp h0
  let g : k[X] := (Scheme.ΓSpecIso (.of k[X])).hom b
  have hg : g ^ p - g = Polynomial.X := by
    have h1 := cA (Scheme.ΓSpecIso (.of k[X])).hom hb
    rwa [map_sub, map_pow, (Scheme.ΓSpecIso (.of k[X])).inv_hom_id_apply] at h1
  by_cases hdeg : g.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, ← map_pow, ← map_sub] at hg
    have h1 := cA (fun q : k[X] ↦ q.coeff 1) hg
    simp only [Polynomial.coeff_C, Polynomial.coeff_X_one, one_ne_zero, ↓reduceIte] at h1
    exact zero_ne_one h1
  · have hgp : (g ^ p).natDegree = p * g.natDegree := Polynomial.natDegree_pow g p
    have hlt : g.natDegree < (g ^ p).natDegree :=
      hgp ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hdeg) hp.one_lt
    have h1 := cA Polynomial.natDegree hg
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hgp, Polynomial.natDegree_X] at h1
    exact hp.one_lt.not_ge (h1 ▸ Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hdeg))

end GroundWitnessesAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale
