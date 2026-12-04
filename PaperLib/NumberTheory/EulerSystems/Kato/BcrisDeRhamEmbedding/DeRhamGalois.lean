/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.FontaineCrystalline
import all PaperLib.NumberTheory.EulerSystems.Kato.FontaineCrystalline
public import PaperLib.RingTheory.Perfectoid.DeRhamPeriod
public import TauCeti.RingTheory.Perfectoid.Padic

import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.Padics.AlgebraicClosure
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.Perfectoid.Pair

/-!
# $\mathbb{Q}_p$-Algebra Structure and $G_{\mathbb{Q}_p}$-Action on $B_{\mathrm{dR}}^+$ and
$B_{\mathrm{dR}}$

Constructs the $\mathbb{Q}_p$-algebra structures, continuous Galois actions, $\theta_{\mathrm{dR}}$
equivariance, and Galois stability of $B_{\mathrm{dR}}^+ \subset B_{\mathrm{dR}}$ for every
prime $p$.
-/

public section

noncomputable section

open Ideal Submodule TauCeti TauCeti.Huber TauCeti.Perfectoid PadicHodge
open scoped nonZeroDivisors Pointwise Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding

/-! ### 1. $\mathbb{Q}_p$-Algebra Structure and $G_{\mathbb{Q}_p}$-Action on $B_{\mathrm{dR}}^+$
and $B_{\mathrm{dR}}$ -/

section DeRhamGaloisAction

variable (p : ℕ) [hp : Fact p.Prime]

/-- Fontaine's positive de Rham period ring $B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_p})$. -/
abbrev BdRPlus : Type := BDeRhamPlus (powerBoundedSubring ℂ_[p]) p

/-- Fontaine's de Rham period field $B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_p})$. -/
abbrev BdR : Type := BDeRham (powerBoundedSubring ℂ_[p]) p

/-- The valuation ring $\mathcal{O}_{\mathbb{C}_p}$ of power-bounded elements of $\mathbb{C}_p$. -/
abbrev OCp (p : ℕ) [Fact p.Prime] : Type := powerBoundedSubring ℂ_[p]

/-- The localization $A_{\inf}(\mathcal{O}_{\mathbb{C}_p})[1/p]$. -/
abbrev WInvP (p : ℕ) [Fact p.Prime] : Type :=
  Localization.Away (p : Ainf p (OCp p))

/-- The kernel of $\theta[1/p] : A_{\inf}(\mathcal{O}_{\mathbb{C}_p})[1/p] \to \mathbb{C}_p$. -/
abbrev kerThetaInvP (p : ℕ) [Fact p.Prime] : Ideal (WInvP p) :=
  RingHom.ker (fontaineThetaInvertP (OCp p) p)

private lemma padicAlgCl_norm_apply_eq
    (σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) (x : AlgebraicClosure ℚ_[p]) :
    ‖σ x‖ = ‖x‖ :=
  AlgEquiv.norm_apply σ x

private lemma continuous_padicAlgCl_gal_hom (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    Continuous (σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])).toRingEquiv.toRingHom :=
  (AddMonoidHomClass.isometry_of_norm _
    (padicAlgCl_norm_apply_eq p (σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])))).continuous

/-- Continuous isometric ring endomorphism of $\mathbb{C}_p$ induced by
$\sigma \in G_{\mathbb{Q}_p}$. -/
def padicComplexGalRingHom (σ : Field.absoluteGaloisGroup ℚ_[p]) : ℂ_[p] →+* ℂ_[p] :=
  UniformSpace.Completion.mapRingHom
    (σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])).toRingEquiv.toRingHom
    (continuous_padicAlgCl_gal_hom p σ)

theorem padicComplexGalRingHom_coe (σ : Field.absoluteGaloisGroup ℚ_[p]) (x : PadicAlgCl p) :
    padicComplexGalRingHom p σ (x : ℂ_[p]) = ((σ.toRingEquiv x : PadicAlgCl p) : ℂ_[p]) :=
  UniformSpace.Completion.mapRingHom_coe (continuous_padicAlgCl_gal_hom p σ) x

theorem norm_padicComplexGalRingHom (σ : Field.absoluteGaloisGroup ℚ_[p]) (x : ℂ_[p]) :
    ‖padicComplexGalRingHom p σ x‖ = ‖x‖ := by
  let σG : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]) := σ
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_map) continuous_norm)
    fun a ↦ ?_
  rw [padicComplexGalRingHom_coe, PadicComplex.norm_extends, PadicComplex.norm_extends]
  exact padicAlgCl_norm_apply_eq p σG a

theorem padicComplexGalRingHom_one (x : ℂ_[p]) : padicComplexGalRingHom p 1 x = x := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq UniformSpace.Completion.continuous_map continuous_id) fun a ↦ ?_
  rw [padicComplexGalRingHom_coe]; rfl

theorem padicComplexGalRingHom_mul (σ τ : Field.absoluteGaloisGroup ℚ_[p]) (x : ℂ_[p]) :
    padicComplexGalRingHom p (σ * τ) x =
      padicComplexGalRingHom p σ (padicComplexGalRingHom p τ x) := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq UniformSpace.Completion.continuous_map
      (UniformSpace.Completion.continuous_map.comp UniformSpace.Completion.continuous_map))
    fun a ↦ ?_
  rw [padicComplexGalRingHom_coe, padicComplexGalRingHom_coe, padicComplexGalRingHom_coe]; rfl

@[simp]
theorem padicComplexGalRingHom_algebraMap (σ : Field.absoluteGaloisGroup ℚ_[p]) (q : ℚ_[p]) :
    padicComplexGalRingHom p σ (algebraMap ℚ_[p] ℂ_[p] q) = algebraMap ℚ_[p] ℂ_[p] q := by
  let σG : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]) := σ
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], ← PadicComplex.coe_eq,
    padicComplexGalRingHom_coe]
  exact congrArg ((↑) : PadicAlgCl p → ℂ_[p]) (σG.commutes q)

private lemma padicComplexGalRingHom_coe_powerBounded (σ : Field.absoluteGaloisGroup ℚ_[p])
    (x : OCp p) :
    padicComplexGalRingHom p σ (x : ℂ_[p]) =
      ((_root_.Iwasawa.padicComplexPowerBoundedGalHom p σ x : OCp p) : ℂ_[p]) := rfl

private lemma isUnit_padicInt_in_wInvP {z : ℤ_[p]} (hz : z ≠ 0) :
    IsUnit ((algebraMap (Ainf p (OCp p)) (WInvP p)).comp (padicIntToAinf p (OCp p)) z) := by
  let f : ℤ_[p] →+* WInvP p :=
    (algebraMap (Ainf p (OCp p)) (WInvP p)).comp (padicIntToAinf p (OCp p))
  change IsUnit (f z)
  rw [PadicInt.unitCoeff_spec hz, map_mul, map_pow, map_natCast]
  refine IsUnit.mul ((PadicInt.unitCoeff hz).isUnit.map f) (IsUnit.pow _ ?_)
  simpa [f] using IsLocalization.Away.algebraMap_isUnit (S := WInvP p) (p : Ainf p (OCp p))

/-- Canonical ring embedding $\mathbb{Q}_p \to A_{\inf}(\mathcal{O}_{\mathbb{C}_p})[1/p]$. -/
def padicToWInvP : ℚ_[p] →+* WInvP p :=
  IsLocalization.lift (M := ℤ_[p]⁰)
    (g := (algebraMap (Ainf p (OCp p)) (WInvP p)).comp (padicIntToAinf p (OCp p)))
    fun z ↦ isUnit_padicInt_in_wInvP p (nonZeroDivisors.ne_zero z.2)

theorem padicToWInvP_padicInt (z : ℤ_[p]) :
    padicToWInvP p (algebraMap ℤ_[p] ℚ_[p] z) =
      algebraMap (Ainf p (OCp p)) (WInvP p) (padicIntToAinf p (OCp p) z) :=
  IsLocalization.lift_eq _ z

/-- Canonical $\mathbb{Q}_p$-algebra homomorphism into `BdRPlus p`. -/
def padicToBdRPlus : ℚ_[p] →+* BdRPlus p :=
  (algebraMap (WInvP p) (BdRPlus p)).comp (padicToWInvP p)

theorem padicToBdRPlus_apply (q : ℚ_[p]) :
    padicToBdRPlus p q = AdicCompletion.of (kerThetaInvP p) (WInvP p) (padicToWInvP p q) := by
  rfl

/-- Canonical $\mathbb{Q}_p$-algebra structure on `BdRPlus p`. -/
instance instAlgebraPadicBdRPlus : Algebra ℚ_[p] (BdRPlus p) := (padicToBdRPlus p).toAlgebra

/-- Canonical $\mathbb{Z}_p$-algebra structure on `BdRPlus p`. -/
instance instAlgebraPadicIntBdRPlus : Algebra ℤ_[p] (BdRPlus p) :=
  ((padicToBdRPlus p).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

/-- Scalar tower $\mathbb{Z}_p \to \mathbb{Q}_p \to B_{\mathrm{dR}}^+$. -/
instance instIsScalarTowerPadicIntPadicBdRPlus : IsScalarTower ℤ_[p] ℚ_[p] (BdRPlus p) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- Canonical $\mathbb{Q}_p$-algebra structure on `BdR p`. -/
instance instAlgebraPadicBdR : Algebra ℚ_[p] (BdR p) :=
  ((algebraMap (BdRPlus p) (BdR p)).comp (padicToBdRPlus p)).toAlgebra

/-- Scalar tower $\mathbb{Q}_p \to B_{\mathrm{dR}}^+ \to B_{\mathrm{dR}}$. -/
instance instIsScalarTowerPadicBdRPlusBdR : IsScalarTower ℚ_[p] (BdRPlus p) (BdR p) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The positive de Rham subalgebra $B_{\mathrm{dR}}^+ \subseteq B_{\mathrm{dR}}$ over
$\mathbb{Q}_p$. -/
def bdrPlusSubalgebra : Subalgebra ℚ_[p] (BdR p) :=
  ((Algebra.ofId (BdRPlus p) (BdR p)).restrictScalars ℚ_[p]).range

@[simp]
theorem mem_bdrPlusSubalgebra_iff (x : BdR p) :
    x ∈ bdrPlusSubalgebra p ↔ ∃ y : BdRPlus p, algebraMap (BdRPlus p) (BdR p) y = x := Iff.rfl

private lemma ainfGal_commutes_padicInt (g : Field.absoluteGaloisGroup ℚ_[p]) (z : ℤ_[p]) :
    ainfGaloisEquiv p (Field.absoluteGaloisGroup ℚ_[p]) (OCp p) g (padicIntToAinf p (OCp p) z) =
      padicIntToAinf p (OCp p) z := by
  have hcomp :
      (WittVector.map (p := p) (periodTiltMap p (MulSemiringAction.toRingHom _ _ g))).comp
        (WittVector.map (ZMod.castHom dvd_rfl (PeriodTilt p (OCp p)))) =
      WittVector.map
        ((periodTiltMap p (MulSemiringAction.toRingHom _ _ g)).comp
          (ZMod.castHom dvd_rfl (PeriodTilt p (OCp p)))) :=
    RingHom.ext fun _ ↦ WittVector.ext fun _ ↦ by simp
  have hzmod :
      (periodTiltMap p (MulSemiringAction.toRingHom _ _ g)).comp
        (ZMod.castHom dvd_rfl (PeriodTilt p (OCp p))) =
      ZMod.castHom dvd_rfl (PeriodTilt p (OCp p)) := Subsingleton.elim _ _
  exact RingHom.congr_fun (hcomp.trans (congrArg WittVector.map hzmod)) _

private lemma mem_powers_p_comap_ainfGal (g : Field.absoluteGaloisGroup ℚ_[p]) :
    Submonoid.powers (p : Ainf p (OCp p)) ≤
      (Submonoid.powers (p : Ainf p (OCp p))).comap
        (ainfGaloisEquiv p (Field.absoluteGaloisGroup ℚ_[p]) (OCp p) g :
          Ainf p (OCp p) →+* Ainf p (OCp p)) :=
  Submonoid.powers_le.mpr (by
    rw [Submonoid.mem_comap, map_natCast]; exact Submonoid.mem_powers (p : Ainf p (OCp p)))

/-- Galois action of $g \in G_{\mathbb{Q}_p}$ on $A_{\inf}(\mathcal{O}_{\mathbb{C}_p})[1/p]$ as a
ring endomorphism. -/
def wInvPGalHom (g : Field.absoluteGaloisGroup ℚ_[p]) : WInvP p →+* WInvP p :=
  IsLocalization.map (M := Submonoid.powers (p : Ainf p (OCp p)))
    (T := Submonoid.powers (p : Ainf p (OCp p))) (WInvP p)
    (ainfGaloisEquiv p (Field.absoluteGaloisGroup ℚ_[p]) (OCp p) g :
      Ainf p (OCp p) →+* Ainf p (OCp p))
    (mem_powers_p_comap_ainfGal p g)

theorem wInvPGalHom_algebraMap (g : Field.absoluteGaloisGroup ℚ_[p]) (x : Ainf p (OCp p)) :
    wInvPGalHom p g (algebraMap (Ainf p (OCp p)) (WInvP p) x) =
      algebraMap (Ainf p (OCp p)) (WInvP p)
        (ainfGaloisEquiv p (Field.absoluteGaloisGroup ℚ_[p]) (OCp p) g x) :=
  IsLocalization.map_eq _ x

private lemma wInvPGalHom_one : wInvPGalHom p 1 = RingHom.id (WInvP p) :=
  IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p (OCp p)))
    (by ext x; simp [wInvPGalHom_algebraMap, ainfGaloisEquiv_one])

private lemma wInvPGalHom_mul (g h : Field.absoluteGaloisGroup ℚ_[p]) :
    wInvPGalHom p (g * h) = (wInvPGalHom p g).comp (wInvPGalHom p h) :=
  IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p (OCp p)))
    (by ext x; simp [wInvPGalHom_algebraMap, ainfGaloisEquiv_mul])

private lemma wInvPGalHom_padicToWInvP (g : Field.absoluteGaloisGroup ℚ_[p]) (q : ℚ_[p]) :
    wInvPGalHom p g (padicToWInvP p q) = padicToWInvP p q := by
  have hcomp : (wInvPGalHom p g).comp (padicToWInvP p) = padicToWInvP p := by
    refine IsLocalization.ringHom_ext ℤ_[p]⁰ ?_
    ext z
    simp only [RingHom.comp_apply, padicToWInvP_padicInt, wInvPGalHom_algebraMap,
      ainfGal_commutes_padicInt]
  exact RingHom.congr_fun hcomp q

private lemma fontaineThetaInvertP_wInvPGalHom (g : Field.absoluteGaloisGroup ℚ_[p])
    (x : WInvP p) :
    IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := p) (K := ℂ_[p])
        (fontaineThetaInvertP (OCp p) p (wInvPGalHom p g x)) =
      padicComplexGalRingHom p g
        (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := p) (K := ℂ_[p])
          (fontaineThetaInvertP (OCp p) p x)) := by
  let e := IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := p) (K := ℂ_[p])
  have hcomp :
      (e.toRingHom.comp (fontaineThetaInvertP (OCp p) p)).comp (wInvPGalHom p g) =
        (padicComplexGalRingHom p g).comp (e.toRingHom.comp (fontaineThetaInvertP (OCp p) p)) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p (OCp p))) ?_
    ext w
    simp only [RingHom.comp_apply, wInvPGalHom_algebraMap, fontaineThetaInvertP_algebraMap,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, fontaineTheta_ainfGaloisEquiv]
    change e (algebraMap (OCp p) _ _) = padicComplexGalRingHom p g (e (algebraMap (OCp p) _ _))
    rw [IsPerfectoidField.powerBoundedSubringInvertPEquiv_algebraMap,
      IsPerfectoidField.powerBoundedSubringInvertPEquiv_algebraMap]
    exact (padicComplexGalRingHom_coe_powerBounded p g _).symm
  exact RingHom.congr_fun hcomp x

theorem kerThetaInvP_le_comap_wInvPGalHom (g : Field.absoluteGaloisGroup ℚ_[p]) :
    kerThetaInvP p ≤ (kerThetaInvP p).comap (wInvPGalHom p g) := fun x hx ↦ by
  rw [Ideal.mem_comap, RingHom.mem_ker]
  apply (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := p) (K := ℂ_[p])).injective
  rw [map_zero, fontaineThetaInvertP_wInvPGalHom, RingHom.mem_ker.mp hx, map_zero, map_zero]

/-- Galois action of $g \in G_{\mathbb{Q}_p}$ on $A_{\inf}(\mathcal{O}_{\mathbb{C}_p})[1/p]$ as a
$\mathbb{Z}$-algebra endomorphism. -/
def wInvPGalIntAlgHom (g : Field.absoluteGaloisGroup ℚ_[p]) : WInvP p →ₐ[ℤ] WInvP p :=
  { wInvPGalHom p g with
    commutes' := fun n ↦ by
      change wInvPGalHom p g (algebraMap ℤ (WInvP p) n) = algebraMap ℤ (WInvP p) n
      rw [eq_intCast, map_intCast] }

theorem kerThetaInvP_le_comap_wInvPGalIntAlgHom (g : Field.absoluteGaloisGroup ℚ_[p]) :
    kerThetaInvP p ≤ (kerThetaInvP p).comap (wInvPGalIntAlgHom p g) :=
  kerThetaInvP_le_comap_wInvPGalHom p g

/-- Functorial Galois ring endomorphism on `BdRPlus p`. -/
def bdrPlusGalHom (g : Field.absoluteGaloisGroup ℚ_[p]) : BdRPlus p →+* BdRPlus p :=
  (AdicCompletion.mapₐ (R := ℤ) (wInvPGalIntAlgHom p g)
    (kerThetaInvP_le_comap_wInvPGalIntAlgHom p g)).toRingHom

theorem bdrPlusGalHom_of (g : Field.absoluteGaloisGroup ℚ_[p]) (x : WInvP p) :
    bdrPlusGalHom p g (AdicCompletion.of (kerThetaInvP p) (WInvP p) x) =
      AdicCompletion.of (kerThetaInvP p) (WInvP p) (wInvPGalHom p g x) :=
  AdicCompletion.mapₐ_of (wInvPGalIntAlgHom p g) (kerThetaInvP_le_comap_wInvPGalIntAlgHom p g) x

private lemma bdrPlusGalHom_algebraMap (g : Field.absoluteGaloisGroup ℚ_[p]) (x : WInvP p) :
    bdrPlusGalHom p g (algebraMap (WInvP p) (BdRPlus p) x) =
      algebraMap (WInvP p) (BdRPlus p) (wInvPGalHom p g x) :=
  bdrPlusGalHom_of p g x

theorem bdrPlusGalHom_one : bdrPlusGalHom p 1 = RingHom.id (BdRPlus p) := by
  refine RingHom.ext fun x ↦ ?_
  let xA : AdicCompletion (kerThetaInvP p) (WInvP p) := x
  refine AdicCompletion.ext_evalₐ (I := kerThetaInvP p) (x := bdrPlusGalHom p 1 xA) (y := xA)
    fun n ↦ ?_
  change AdicCompletion.evalₐ (kerThetaInvP p) n
    (AdicCompletion.mapₐ (R := ℤ) (wInvPGalIntAlgHom p 1)
      (kerThetaInvP_le_comap_wInvPGalIntAlgHom p 1) xA) = _
  rw [AdicCompletion.evalₐ_mapₐ]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (kerThetaInvP p) n xA)
  rw [← ha]
  change Ideal.Quotient.mk _ (wInvPGalHom p 1 a) = Ideal.Quotient.mk _ a
  rw [wInvPGalHom_one, RingHom.id_apply]

theorem bdrPlusGalHom_mul (g h : Field.absoluteGaloisGroup ℚ_[p]) :
    bdrPlusGalHom p (g * h) = (bdrPlusGalHom p g).comp (bdrPlusGalHom p h) := by
  refine RingHom.ext fun x ↦ ?_
  let xA : AdicCompletion (kerThetaInvP p) (WInvP p) := x
  refine AdicCompletion.ext_evalₐ (I := kerThetaInvP p)
    (x := bdrPlusGalHom p (g * h) xA) (y := bdrPlusGalHom p g (bdrPlusGalHom p h xA)) fun n ↦ ?_
  change AdicCompletion.evalₐ (kerThetaInvP p) n
    (AdicCompletion.mapₐ (R := ℤ) (wInvPGalIntAlgHom p (g * h))
      (kerThetaInvP_le_comap_wInvPGalIntAlgHom p (g * h)) xA) =
    AdicCompletion.evalₐ (kerThetaInvP p) n
      (AdicCompletion.mapₐ (R := ℤ) (wInvPGalIntAlgHom p g)
        (kerThetaInvP_le_comap_wInvPGalIntAlgHom p g)
        (AdicCompletion.mapₐ (R := ℤ) (wInvPGalIntAlgHom p h)
          (kerThetaInvP_le_comap_wInvPGalIntAlgHom p h) xA))
  rw [AdicCompletion.evalₐ_mapₐ, AdicCompletion.evalₐ_mapₐ, AdicCompletion.evalₐ_mapₐ]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (kerThetaInvP p) n xA)
  rw [← ha]
  change Ideal.Quotient.mk _ (wInvPGalHom p (g * h) a) =
    Ideal.Quotient.mk _ (wInvPGalHom p g (wInvPGalHom p h a))
  rw [wInvPGalHom_mul, RingHom.comp_apply]

theorem evalₐ_bdrPlusGalHom (g : Field.absoluteGaloisGroup ℚ_[p]) (m : ℕ) (x : BdRPlus p) :
    AdicCompletion.evalₐ (kerThetaInvP p) m (bdrPlusGalHom p g x) =
      Ideal.quotientMap ((kerThetaInvP p) ^ m) (wInvPGalHom p g)
        ((Ideal.pow_right_mono (kerThetaInvP_le_comap_wInvPGalHom p g) m).trans
          (Ideal.le_comap_pow _ m))
        (AdicCompletion.evalₐ (kerThetaInvP p) m x) := by
  let xA : AdicCompletion (kerThetaInvP p) (WInvP p) := x
  change AdicCompletion.evalₐ (kerThetaInvP p) m
    (AdicCompletion.mapₐ (R := ℤ) (wInvPGalIntAlgHom p g)
      (kerThetaInvP_le_comap_wInvPGalIntAlgHom p g) xA) = _
  rw [AdicCompletion.evalₐ_mapₐ]; rfl

/-- Canonical semiring action of $G_{\mathbb{Q}_p}$ on `BdRPlus p`. -/
instance instMulSemiringActionBdRPlus :
    MulSemiringAction (Field.absoluteGaloisGroup ℚ_[p]) (BdRPlus p) where
  smul g x := bdrPlusGalHom p g x
  one_smul x := RingHom.congr_fun (bdrPlusGalHom_one p) x
  mul_smul g h x := RingHom.congr_fun (bdrPlusGalHom_mul p g h) x
  smul_zero g := map_zero (bdrPlusGalHom p g)
  smul_add g x y := map_add (bdrPlusGalHom p g) x y
  smul_one g := map_one (bdrPlusGalHom p g)
  smul_mul g x y := map_mul (bdrPlusGalHom p g) x y

/-- The $G_{\mathbb{Q}_p}$-action on `BdRPlus p` fixes $\mathbb{Q}_p$-scalars. -/
instance instSMulCommPadicBdRPlus :
    SMulCommClass (Field.absoluteGaloisGroup ℚ_[p]) ℚ_[p] (BdRPlus p) where
  smul_comm g q x := by
    change bdrPlusGalHom p g (padicToBdRPlus p q * x) =
      padicToBdRPlus p q * bdrPlusGalHom p g x
    rw [map_mul, padicToBdRPlus, RingHom.comp_apply, bdrPlusGalHom_algebraMap,
      wInvPGalHom_padicToWInvP]

/-- Galois equivariance of Fontaine's $\theta_{\mathrm{dR}} : B_{\mathrm{dR}}^+ \to \mathbb{C}_p$.
-/
theorem fontaineThetaDeRhamField_smul (g : Field.absoluteGaloisGroup ℚ_[p]) (x : BdRPlus p) :
    IsPerfectoidField.fontaineThetaDeRhamField (p := p) (K := ℂ_[p]) (g • x) =
      padicComplexGalRingHom p g
        (IsPerfectoidField.fontaineThetaDeRhamField (p := p) (K := ℂ_[p]) x) := by
  let xA : AdicCompletion (kerThetaInvP p) (WInvP p) := x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (kerThetaInvP p) 1 xA)
  have hev1 : AdicCompletion.evalOneₐ (kerThetaInvP p) xA =
      Ideal.Quotient.mk (kerThetaInvP p) y := by
    have h := congrArg (Ideal.Quotient.factorₐ (WInvP p) (le_of_eq (pow_one (kerThetaInvP p))))
      hy.symm
    exact h
  have hgev1 : AdicCompletion.evalOneₐ (kerThetaInvP p) (bdrPlusGalHom p g xA) =
      Ideal.Quotient.mk (kerThetaInvP p) (wInvPGalHom p g y) := by
    have hmap : AdicCompletion.evalₐ (kerThetaInvP p) 1 (bdrPlusGalHom p g xA) =
        Ideal.quotientMap (kerThetaInvP p ^ 1) (wInvPGalIntAlgHom p g)
          ((Ideal.pow_right_mono (kerThetaInvP_le_comap_wInvPGalIntAlgHom p g) 1).trans
            (Ideal.le_comap_pow _ 1)) (AdicCompletion.evalₐ (kerThetaInvP p) 1 xA) :=
      AdicCompletion.evalₐ_mapₐ (wInvPGalIntAlgHom p g)
        (kerThetaInvP_le_comap_wInvPGalIntAlgHom p g) 1 xA
    rw [← hy] at hmap
    have h1 : AdicCompletion.evalₐ (kerThetaInvP p) 1 (bdrPlusGalHom p g xA) =
        Ideal.Quotient.mk (kerThetaInvP p ^ 1) (wInvPGalHom p g y) := hmap.trans rfl
    exact congrArg (Ideal.Quotient.factorₐ (WInvP p) (le_of_eq (pow_one (kerThetaInvP p)))) h1
  rw [IsPerfectoidField.fontaineThetaDeRhamField_apply,
    IsPerfectoidField.fontaineThetaDeRhamField_apply, fontaineThetaDeRham_def]
  change IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := p) (K := ℂ_[p])
      (RingHom.kerLift (fontaineThetaInvertP (OCp p) p)
        (AdicCompletion.evalOneₐ (kerThetaInvP p) (bdrPlusGalHom p g xA))) =
    padicComplexGalRingHom p g
      (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := p) (K := ℂ_[p])
        (RingHom.kerLift (fontaineThetaInvertP (OCp p) p)
          (AdicCompletion.evalOneₐ (kerThetaInvP p) xA)))
  rw [hgev1, hev1, RingHom.kerLift_mk, RingHom.kerLift_mk]
  exact fontaineThetaInvertP_wInvPGalHom p g y

/-- Fontaine's $\theta_{\mathrm{dR}}$ is a $\mathbb{Q}_p$-algebra homomorphism. -/
theorem fontaineThetaDeRhamField_padicToBdRPlus (q : ℚ_[p]) :
    IsPerfectoidField.fontaineThetaDeRhamField (p := p) (K := ℂ_[p]) (padicToBdRPlus p q) =
      algebraMap ℚ_[p] ℂ_[p] q := by
  have hcomp :
      (IsPerfectoidField.fontaineThetaDeRhamField (p := p) (K := ℂ_[p])).comp (padicToBdRPlus p) =
        algebraMap ℚ_[p] ℂ_[p] := by
    refine IsLocalization.ringHom_ext ℤ_[p]⁰ ?_
    ext z
    simp only [RingHom.comp_apply, padicToBdRPlus, padicToWInvP_padicInt]
    change IsPerfectoidField.fontaineThetaDeRhamField (p := p) (K := ℂ_[p])
      (AdicCompletion.of _ _ (algebraMap (Ainf p (OCp p)) (WInvP p) (padicIntToAinf p (OCp p) z))) =
      algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] z)
    rw [IsPerfectoidField.fontaineThetaDeRhamField_of, fontaineThetaInvertP_algebraMap,
      IsPerfectoidField.powerBoundedSubringInvertPEquiv_algebraMap]
    have hz_eq : WittVector.fontaineTheta (OCp p) p (padicIntToAinf p (OCp p) z) =
        ⟨algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p]), by
          rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one, norm_algebraMap']
          exact z.norm_le_one⟩ := by
      refine sub_eq_zero.mp (IsHausdorff.haus' (I := Ideal.span {(p : OCp p)}) _ fun k ↦ ?_)
      let n : ℕ := (PadicInt.toZModPow k z).val
      have hn : z - (n : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
        rw [← PadicInt.ker_toZModPow k, RingHom.mem_ker, map_sub, map_natCast,
          ZMod.natCast_zmod_val, sub_self]
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hn
      have h1 : WittVector.fontaineTheta (OCp p) p (padicIntToAinf p (OCp p) z) -
          (n : OCp p) = (p : OCp p) ^ k *
            WittVector.fontaineTheta (OCp p) p (padicIntToAinf p (OCp p) w) := by
        have h' := congrArg (fun u ↦ WittVector.fontaineTheta (OCp p) p
          (padicIntToAinf p (OCp p) u)) hw
        simpa [map_sub, map_mul, map_pow, map_natCast] using h'
      let wOCp : OCp p := ⟨algebraMap ℚ_[p] ℂ_[p] (w : ℚ_[p]), by
        rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one, norm_algebraMap']
        exact w.norm_le_one⟩
      have h2 : (⟨algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p]), by
          rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one, norm_algebraMap']
          exact z.norm_le_one⟩ : OCp p) - (n : OCp p) = (p : OCp p) ^ k * wOCp := by
        apply Subtype.ext
        have h' : (z : ℚ_[p]) - (n : ℚ_[p]) = (p : ℚ_[p]) ^ k * (w : ℚ_[p]) := by
          simpa using congrArg PadicInt.Coe.ringHom hw
        simpa [wOCp, map_sub, map_mul, map_pow, map_natCast] using
          congrArg (algebraMap ℚ_[p] ℂ_[p]) h'
      rw [SModEq.zero, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top,
        Ideal.mem_span_singleton]
      refine ⟨WittVector.fontaineTheta (OCp p) p (padicIntToAinf p (OCp p) w) - wOCp, ?_⟩
      linear_combination h1 - h2
    exact congrArg Subtype.val hz_eq
  exact RingHom.congr_fun hcomp q

private lemma bdrPlusGalHom_mem_nonZeroDivisors (g : Field.absoluteGaloisGroup ℚ_[p]) :
    (BdRPlus p)⁰ ≤ (BdRPlus p)⁰.comap (bdrPlusGalHom p g) := by
  intro x hx
  refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero hx ?_
  have h1 := congrArg (bdrPlusGalHom p g⁻¹) h0
  rw [map_zero, ← RingHom.comp_apply, ← bdrPlusGalHom_mul, inv_mul_cancel, bdrPlusGalHom_one,
    RingHom.id_apply] at h1
  exact h1

/-- Functorial Galois ring endomorphism on `BdR p`. -/
def bdrGalHom (g : Field.absoluteGaloisGroup ℚ_[p]) : BdR p →+* BdR p :=
  IsLocalization.map (M := (BdRPlus p)⁰) (T := (BdRPlus p)⁰) (BdR p) (bdrPlusGalHom p g)
    (bdrPlusGalHom_mem_nonZeroDivisors p g)

theorem bdrGalHom_algebraMap (g : Field.absoluteGaloisGroup ℚ_[p]) (x : BdRPlus p) :
    bdrGalHom p g (algebraMap (BdRPlus p) (BdR p) x) =
      algebraMap (BdRPlus p) (BdR p) (bdrPlusGalHom p g x) :=
  IsLocalization.map_eq _ x

theorem bdrGalHom_one : bdrGalHom p 1 = RingHom.id (BdR p) :=
  IsLocalization.ringHom_ext (BdRPlus p)⁰
    (by ext x; simp [bdrGalHom_algebraMap, bdrPlusGalHom_one])

theorem bdrGalHom_mul (g h : Field.absoluteGaloisGroup ℚ_[p]) :
    bdrGalHom p (g * h) = (bdrGalHom p g).comp (bdrGalHom p h) :=
  IsLocalization.ringHom_ext (BdRPlus p)⁰
    (by ext x; simp [bdrGalHom_algebraMap, bdrPlusGalHom_mul])

/-- Concrete semiring action of `Field.absoluteGaloisGroup ℚ_[p]` on `BdR p`. -/
instance instMulSemiringActionBdR :
    MulSemiringAction (Field.absoluteGaloisGroup ℚ_[p]) (BdR p) where
  smul g x := bdrGalHom p g x
  one_smul x := RingHom.congr_fun (bdrGalHom_one p) x
  mul_smul g h x := RingHom.congr_fun (bdrGalHom_mul p g h) x
  smul_zero g := map_zero (bdrGalHom p g)
  smul_add g x y := map_add (bdrGalHom p g) x y
  smul_one g := map_one (bdrGalHom p g)
  smul_mul g x y := map_mul (bdrGalHom p g) x y

/-- The $G_{\mathbb{Q}_p}$-action on `BdR p` commutes with $\mathbb{Q}_p$-scalars. -/
instance instSMulCommPadicBdR :
    SMulCommClass (Field.absoluteGaloisGroup ℚ_[p]) ℚ_[p] (BdR p) where
  smul_comm g q x := by
    change bdrGalHom p g (algebraMap (BdRPlus p) (BdR p) (padicToBdRPlus p q) * x) =
      algebraMap (BdRPlus p) (BdR p) (padicToBdRPlus p q) * bdrGalHom p g x
    rw [map_mul, bdrGalHom_algebraMap]
    congr 2
    have h := smul_comm g q (1 : BdRPlus p)
    rw [Algebra.smul_def, mul_one, smul_one, Algebra.smul_def, mul_one] at h
    exact h

/-- Galois stability of $B_{\mathrm{dR}}^+ \subseteq B_{\mathrm{dR}}$. -/
theorem hBdRPlus_gal (g : Field.absoluteGaloisGroup ℚ_[p]) {b : BdR p}
    (hb : b ∈ bdrPlusSubalgebra p) : g • b ∈ bdrPlusSubalgebra p := by
  rcases hb with ⟨y, rfl⟩
  exact ⟨bdrPlusGalHom p g y, (bdrGalHom_algebraMap p g y).symm⟩

end DeRhamGaloisAction

end PaperLib.NumberTheory.EulerSystems.Kato.BcrisDeRhamEmbedding
