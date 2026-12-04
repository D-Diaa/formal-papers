/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicLayerEquiv

import PaperLib.NumberTheory.Iwasawa.ClassGroupTower
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Cyclotomic $\mathbb{Z}_p$-Tower Shafarevich–Tate Bounds from $\mu = 0$ and Soulé Finiteness

Following K. Iwasawa (*Ann. of Math.* (2) **98** (1973), 246–326), B. Ferrero and
L. C. Washington (*Ann. of Math.* (2) **109** (1979), 377–395), and C. Soulé (*Invent. Math.*
**55** (1979), 251–295, §§II–III), this module combines `TateShafarevichEnlarge`,
`WeierstrassCenterAvoid`, `CyclotomicShaTower`, `CyclotomicLayerEquiv`, and
`FerreroWashington.exists_padicValNat_classNumber_cyclotomicZpLayer_le_linear_of_abelian` under
standard Lean axioms to prove the cyclotomic $\mathbb{Z}_p$-tower bound for locally trivial
divisible negative Tate-twist Shafarevich–Tate groups:

1. **Hilbert mod-$p$ rank control and unconditional $\mu = 0$ descent on `CyclotomicShaTower`**:
   `natCard_shaTower_mod_p_le` and `module_finite_dual_shaTower`.
2. **Main cyclotomic $\mathbb{Z}_p$-tower $\mathrm{Sha}^1$ growth bounds**:
   `cyclotomic_sRamifiedSha_bound` and `cyclotomic_outsideSha_bound`.
3. **Unconditional cyclotomic ground realizations at $p = 3$ and $p = 5$**:
   `IsTowerBase`, `isTowerBase_three_and_five`, `not_isTowerBase_two_and_rat`,
   `cyclotomic_three_tower_bound`, and `cyclotomic_five_tower_bound`.
-/

public noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField IsLocalRing
open NumberField PowerSeries
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology Iwasawa
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.FerreroWashington
open PaperLib.Iwasawa.CoatesLichtenbaumTorsion PaperLib.Iwasawa.LambdaTorsionFiniteness
open PaperLib.Iwasawa.PontryaginIwasawa PaperLib.Iwasawa.ProcyclicBase
open PaperLib.Iwasawa.ProcyclicDescent PaperLib.Iwasawa.ZpCohomology
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.WeierstrassCenterAvoid
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicShaTower
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicLayerEquiv
open scoped AdicCompletionExtension IsMulCommutative PaperLib.Iwasawa.PontryaginIwasawa
  NumberField PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicLayerEquiv
  PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicShaTower
  PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge Pointwise Polynomial
  PowerSeries TensorProduct Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicTowerBound

attribute [local instance]
  DivisibleTateTwist.instAddCommGroup DivisibleTateTwist.instTopologicalSpace
  DivisibleTateTwist.instDiscreteTopology DivisibleTateTwist.instIsTopologicalAddGroup
  DivisibleTateTwist.instSMulG DivisibleTateTwist.instDistribMulActionG
  DivisibleTateTwist.instContinuousSMulG
  instRingHomInvPairTwist instRingHomInvPairTwistInv

universe u

/-! ### 1. Hilbert Mod-$p$ Control and Unconditional $\mu = 0$ Descent on `CyclotomicShaTower` -/

section ModPShaTowerDescent

private theorem shaTower_val_zero {p : ℕ} [Fact p.Prime] {L : Type u} [Field L] [NumberField L] :
    (0 : discreteShaTower p L).val = 0 := rfl

private theorem shaTower_val_smul {p : ℕ} [Fact p.Prime] {L : Type u} [Field L] [NumberField L]
    (r : ℤ_[p]) (x : discreteShaTower p L) : (r • x).val = r • x.val := rfl

private theorem coe_gamma_shaTower_pow (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    [NumberField L] (k : ℕ) (x : discreteShaTower p L) :
    (((DiscreteIwasawaTowerModule.gamma (p := p) (M := discreteShaTower p L)) ^ k) x).1 =
      Additive.ofMul ((Additive.toMul x.1).comp
        ((absCyclotomicZpChar p L).ker.inverseConjugationHom ((cyclotomicGen p L) ^ k))) :=
  shaGammaEquiv_pow_val p L k x

private theorem finite_card_le_of_addMonoidHom {A B K : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : f.ker → K) (hg : Injective g) [Finite K] [Finite B] :
    Finite A ∧ Nat.card A ≤ Nat.card K * Nat.card B := by
  classical
  have _ : Finite f.ker := Finite.of_injective g hg
  have _ : Finite f.range := Subtype.finite
  choose sec hsec using fun r : f.range ↦ r.2
  let e : A ≃ f.ker × f.range :=
    { toFun := fun a ↦
        (⟨a - sec (f.rangeRestrict a), by
            rw [AddMonoidHom.mem_ker, map_sub, hsec]
            exact sub_self (f a)⟩,
          f.rangeRestrict a)
      invFun := fun qr ↦ qr.1.1 + sec qr.2
      left_inv := fun a ↦ sub_add_cancel a _
      right_inv := fun ⟨k, r⟩ ↦ by
        have hrr : f.rangeRestrict (k.1 + sec r) = r := Subtype.ext <| by
          change f (k.1 + sec r) = r.1
          rw [map_add, k.2, zero_add, hsec]
        refine Prod.ext (Subtype.ext ?_) hrr
        dsimp only
        rw [hrr, add_sub_cancel_right] }
  have _ : Finite A := Finite.of_equiv _ e.symm
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_congr e, Nat.card_prod]
  exact Nat.mul_le_mul (Nat.card_le_card_of_injective g hg)
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

private def localKerSub (p : ℕ) [Fact p.Prime] (E : Type u) [Field E] [NumberField E] :
    AddSubgroup (Additive (Field.absoluteGaloisGroup E →ₜ* Multiplicative (ZMod p))) where
  carrier := {ψ | ∀ (w : HeightOneSpectrum (𝓞 E))
      (σ : Field.absoluteGaloisGroup (w.adicCompletion E)),
      σ ∈ (absCyclotomicZpChar p (w.adicCompletion E)).ker →
        (Additive.toMul ψ)
          (Field.absoluteGaloisGroup.map (algebraMap E (w.adicCompletion E)) σ) = 1}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := fun {a b} ha hb w σ hσ ↦ by
    change (Additive.toMul a) _ * (Additive.toMul b) _ = 1
    rw [ha w σ hσ, hb w σ hσ, mul_one]
  neg_mem' := fun {a} ha w σ hσ ↦ by
    change ((Additive.toMul a) _)⁻¹ = 1
    rw [ha w σ hσ, inv_one]

private theorem natCard_localKer_le {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (E : Type u) [Field E] [NumberField E] (hζE : ∃ ζ : E, IsPrimitiveRoot ζ p) :
    Finite (localKerSub p E) ∧
      Nat.card (localKerSub p E) ≤
        p ^ (padicValNat p (NumberField.classNumber E) + (primesAboveSet E p).ncard) := by
  let W_sub := localKerSub p E
  classical
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨ζ₀, hζ₀⟩ := hζE
  let P_set : Finset (HeightOneSpectrum (𝓞 E)) := (finite_primesAboveSet E hp.out.ne_zero).toFinset
  let QLoc (w : P_set) :=
    (Field.absoluteGaloisGroup (w.1.adicCompletion E) ⧸
      (absCyclotomicZpChar p (w.1.adicCompletion E)).ker) →ₜ* Multiplicative (ZMod p)
  let locHom : W_sub →+ (∀ w : P_set, Additive (QLoc w)) :=
    { toFun := fun ψ w ↦
        let f_w := (Additive.toMul ψ.1).comp
          (Field.absoluteGaloisGroup.map (algebraMap E (w.1.adicCompletion E)))
        Additive.ofMul ⟨QuotientGroup.lift _ f_w.toMonoidHom (fun σ hσ ↦ ψ.2 w.1 σ hσ),
          (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr f_w.continuous⟩
      map_zero' := funext fun _ ↦ Additive.toMul.injective (ContinuousMonoidHom.ext fun q ↦ by
        obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
        rfl)
      map_add' := fun a b ↦ funext fun _ ↦ Additive.toMul.injective
        (ContinuousMonoidHom.ext fun q ↦ by
          obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
          rfl) }
  let S_unr := {ψ : Field.absoluteGaloisGroup E →ₜ* Multiplicative (ZMod p) //
    ∀ v : HeightOneSpectrum (𝓞 E), ∀ σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion E),
      ψ (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) σ) = 1}
  obtain ⟨hfin_unr, hcard_unr⟩ := natCard_inertiaModP_le p hp2 E ⟨ζ₀, hζ₀⟩
  have _ : Finite S_unr := hfin_unr
  let kerToUnr : locHom.ker → S_unr := fun ψk ↦
    ⟨Additive.toMul ψk.1.1, fun w σ hσ ↦ by
      by_cases hw : w ∈ primesAboveSet E p
      · have hwP : w ∈ P_set := (finite_primesAboveSet E hp.out.ne_zero).mem_toFinset.mpr hw
        exact DFunLike.congr_fun (congrArg Additive.toMul (congrFun ψk.2 ⟨w, hwP⟩))
          (QuotientGroup.mk σ)
      · let gE : Gal(AlgebraicClosure E/E) :=
          Field.absoluteGaloisGroup.map (algebraMap E (w.adicCompletion E)) σ
        have hfix_S : gE ∈ (ramifiedMaxField E (primesAboveSet E p)).fixingSubgroup := by
          rw [ramifiedMaxField_def, sSup_eq_iSup', IntermediateField.fixingSubgroup_iSup,
            Subgroup.mem_iInf]
          intro F
          let _ : FiniteDimensional E F.1 := F.2.1
          let _ : IsGalois E F.1 := F.2.2.1
          exact (isUnramifiedIn_iff_inertia_le F.1 w).mp (F.2.2.2 w hw) σ hσ
        have hres1 :
            AlgEquiv.restrictNormalHom (ramifiedMaxField E (primesAboveSet E p)) gE = 1 :=
          AlgEquiv.ext fun z ↦ Subtype.ext
            ((AlgEquiv.restrictNormal_commutes _ _ z).trans (hfix_S z))
        have hchar1 : localCyclotomicCharacter p (w.adicCompletion E) σ = 1 := by
          rw [← localCyclotomicCharacter_map p (algebraMap E (w.adicCompletion E)) σ,
            ← ramifiedCycChar_mk p E (primesAboveSet E p) Set.Subset.rfl, hres1, map_one]
        have hσ_ker : σ ∈ (absCyclotomicZpChar p (w.adicCompletion E)).ker := by
          rw [MonoidHom.mem_ker]
          change absCyclotomicZpChar p (w.adicCompletion E) σ = 1
          rw [absCyclotomicZpChar_apply, hchar1, map_one]
          rfl
        exact ψk.1.2 w σ hσ_ker⟩
  have hinj_ker : Injective kerToUnr := fun a b hab ↦
    Subtype.ext (Subtype.ext (Additive.toMul.injective
      (congrArg (Subtype.val : S_unr → _) hab)))
  have hfin_Qw : ∀ w : P_set, Finite (Additive (QLoc w)) ∧ Nat.card (Additive (QLoc w)) ≤ p :=
    fun w ↦ (res_ker_and_quotHom_of_odd_zeta hp2 (w.1.adicCompletion E)
      ⟨algebraMap E (w.1.adicCompletion E) ζ₀,
        hζ₀.map_of_injective (algebraMap E (w.1.adicCompletion E)).injective⟩).2
  have _ (w : P_set) : Finite (Additive (QLoc w)) := (hfin_Qw w).1
  obtain ⟨hfin_W, hcard_W⟩ := finite_card_le_of_addMonoidHom locHom kerToUnr hinj_ker
  have _ : Finite W_sub := hfin_W
  have hcard_pi : Nat.card (∀ w : P_set, Additive (QLoc w)) ≤ p ^ (primesAboveSet E p).ncard := by
    rw [Nat.card_pi]
    have hle_prod : (∏ w : P_set, Nat.card (Additive (QLoc w))) ≤ ∏ _w : P_set, p :=
      Finset.prod_le_prod fun w _ ↦ (hfin_Qw w).2
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hle_prod
    have hcard_eq : P_set.card = (primesAboveSet E p).ncard :=
      (Set.ncard_eq_toFinset_card _ (finite_primesAboveSet E hp.out.ne_zero)).symm
    exact hcard_eq ▸ hle_prod
  refine ⟨hfin_W, ?_⟩
  calc Nat.card W_sub
      ≤ Nat.card S_unr * Nat.card (∀ w : P_set, Additive (QLoc w)) := hcard_W
    _ ≤ p ^ padicValNat p (NumberField.classNumber E) * p ^ (primesAboveSet E p).ncard :=
        Nat.mul_le_mul hcard_unr hcard_pi
    _ = p ^ (padicValNat p (NumberField.classNumber E) + (primesAboveSet E p).ncard) :=
        (pow_add _ _ _).symm

private theorem abstract_mod_p_bound {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (L E : Type u)
    [Field L] [NumberField L] [Field E] [NumberField E] [Algebra L E]
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ p) (n : ℕ)
    (toUn : Field.absoluteGaloisGroup E ≃ₜ* layerSubgroup p L n)
    (htoUn_val : ∀ σ : Field.absoluteGaloisGroup E,
      (toUn σ : Field.absoluteGaloisGroup L) =
        Field.absoluteGaloisGroup.map (algebraMap L E) σ) :
    Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]
      (layerInvariants p (discreteShaTower p L) n) (p : ℤ_[p]))) ∧
    Nat.card (LinearMap.ker (LinearMap.lsmul ℤ_[p]
      (layerInvariants p (discreteShaTower p L) n) (p : ℤ_[p]))) ≤
      p ^ (padicValNat p (NumberField.classNumber E) + (primesAboveSet E p).ncard) := by
  classical
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let U_n := layerSubgroup p L n
  let H := (absCyclotomicZpChar p L).ker
  let H_n := H.subgroupOf U_n
  let _ : H_n.Normal := Subgroup.normal_subgroupOf
  have _ : CompactSpace (Field.absoluteGaloisGroup L) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure L/L))
  have _ : TotallyDisconnectedSpace (Field.absoluteGaloisGroup L) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure L/L))
  have _ : CompactSpace U_n :=
    isCompact_iff_compactSpace.mp (isClosed_layerSubgroup p L n).isCompact
  have _ : TotallyDisconnectedSpace U_n := inferInstance
  have hHn_cl : IsClosed (H_n : Set U_n) :=
    (instKerClosed p L).preimage continuous_subtype_val
  have hZN : IsZpTopologicalGroup p (U_n ⧸ H_n) :=
    IsZpTopologicalGroup.of_continuousMulEquiv (layerQuotEquiv p L n)
      (isZpTopologicalGroup_padicInt p)
  let A_n := TrivialDiscreteModule U_n (ZMod p)
  have hCardA : Nat.card A_n = p :=
    (Nat.card_congr
      ⟨TrivialDiscreteModule.val, TrivialDiscreteModule.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
      (Nat.card_zmod p)
  have hA_pg : IsAddPGroup p A_n := IsAddPGroup.of_card (n := 1) (by rw [hCardA, pow_one])
  have htriv_Un : ∀ (g : U_n) (a : A_n), g • a = a := fun _ _ ↦ rfl
  have htriv_Hn : ∀ (k : H_n) (a : A_n), k • a = a := fun _ _ ↦ rfl
  let γ_n : U_n := ⟨(cyclotomicGen p L) ^ (p ^ n), pow_gen_mem_layerSubgroup p L n⟩
  have hinvA_iff_gen := fun z ↦
    mem_conjInvariants_iff_gen H_n hHn_cl (layerQuotEquiv p L n) (layerQuotEquiv_gen p L n)
      (M := A_n) z
  let T_n := LinearMap.ker (LinearMap.lsmul ℤ_[p]
    (layerInvariants p (discreteShaTower p L) n) (p : ℤ_[p]))
  have hp_kill : ∀ (x : T_n) (h : H),
      (Multiplicative.toAdd (Additive.toMul x.1.1.1 h)).val ∈
        LinearMap.ker (LinearMap.lsmul ℤ_[p] (PadicQuotientZ p) (p : ℤ_[p])) :=
    fun x h ↦ by
      rw [LinearMap.mem_ker, LinearMap.lsmul_apply]
      have hx0 : (p : ℤ_[p]) • x.1.1.1 = 0 :=
        (shaTower_val_smul (p : ℤ_[p]) x.1.1).symm.trans
          ((congrArg Subtype.val
            (congrArg Subtype.val (show (p : ℤ_[p]) • x.1 = 0 from x.2))).trans shaTower_val_zero)
      change (Multiplicative.toAdd (Additive.toMul ((p : ℤ_[p]) • x.1.1.1) h)).val = 0
      rw [hx0]
      rfl
  let toHomHn (x : T_n) : H_n →ₜ* Multiplicative A_n :=
    let fk : H_n → Multiplicative
        (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter p L) 0) :=
      fun k ↦ Additive.toMul x.1.1.1 (hnSubgroupEquiv p L n k)
    let scX : Set.range fk → Multiplicative A_n := fun q ↦
      Multiplicative.ofAdd (TrivialDiscreteModule.mk ((zmodQuotientEquiv p).symm
        ⟨(Multiplicative.toAdd q.1).val, by
          obtain ⟨k, hk⟩ := q.2
          exact hk ▸ hp_kill x (hnSubgroupEquiv p L n k)⟩))
    { toFun := scX ∘ Set.rangeFactorization fk
      map_one' := by
        have h0 : (⟨(Multiplicative.toAdd (fk 1)).val, hp_kill x (hnSubgroupEquiv p L n 1)⟩ :
            LinearMap.ker (LinearMap.lsmul ℤ_[p] (PadicQuotientZ p) (p : ℤ_[p]))) = 0 := by
          apply Subtype.ext
          change (Multiplicative.toAdd (Additive.toMul x.1.1.1 1)).val = 0
          rw [map_one]
          rfl
        change Multiplicative.ofAdd (TrivialDiscreteModule.mk ((zmodQuotientEquiv p).symm
          ⟨(Multiplicative.toAdd (fk 1)).val, _⟩)) = 1
        rw [h0, map_zero]
        rfl
      map_mul' := fun k₁ k₂ ↦ by
        change Multiplicative.ofAdd (TrivialDiscreteModule.mk _) =
          Multiplicative.ofAdd (TrivialDiscreteModule.mk _) *
            Multiplicative.ofAdd (TrivialDiscreteModule.mk _)
        rw [← ofAdd_add]
        refine congrArg Multiplicative.ofAdd (congrArg TrivialDiscreteModule.mk ?_)
        change (zmodQuotientEquiv p).symm _ = _ + _
        rw [← map_add]
        refine congrArg (zmodQuotientEquiv p).symm (Subtype.ext ?_)
        change (Multiplicative.toAdd
          (Additive.toMul x.1.1.1 (hnSubgroupEquiv p L n (k₁ * k₂)))).val = _
        rw [map_mul, map_mul, toAdd_mul]
        rfl
      continuous_toFun := by
        let _ : DiscreteTopology
            (Multiplicative (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter p L) 0)) :=
          (Multiplicative.toAdd
            (α := DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter p L)
              0)).toHomeomorphOfDiscrete.symm.discreteTopology
        have hcont_fk : Continuous fk :=
          (Additive.toMul x.1.1.1).continuous.comp (hnSubgroupEquiv p L n).continuous
        exact Continuous.comp (g := scX) continuous_of_discreteTopology
          (hcont_fk.subtype_mk _) }
  let toConjA (x : T_n) : H1ConjInvariants U_n A_n H_n :=
    let c_x : H1 H_n A_n := (H1EquivOfSmulEqSelf htriv_Hn).symm (Additive.ofMul (toHomHn x))
    ⟨c_x, (hinvA_iff_gen c_x).mpr <| by
      apply (H1EquivOfSmulEqSelf htriv_Hn).injective
      apply Additive.toMul.injective
      dsimp only [c_x]
      rw [H1EquivOfSmulEqSelf_symm_apply, explicitConj1_eq_explicitMap1 H_n γ_n
        continuous_of_discreteTopology (H_n.inverseConjugationHom_smul γ_n), explicitMap1_mk,
        H1EquivOfSmulEqSelf_mk, H1EquivOfSmulEqSelf_mk, AddEquiv.apply_symm_apply]
      refine ContinuousMonoidHom.ext fun k ↦ ?_
      rw [Z1EquivOfSmulEqSelf_apply, cocyclesMap1_apply]
      change Multiplicative.ofAdd (γ_n •
          (((Z1EquivOfSmulEqSelf htriv_Hn).symm (Additive.ofMul (toHomHn x)) : Z1 H_n A_n) :
            H_n → A_n) (H_n.inverseConjugationHom γ_n k)) = toHomHn x k
      rw [htriv_Un, Z1EquivOfSmulEqSelf_symm_apply, ofAdd_toAdd, toMul_ofMul]
      have hinv_x :
          ((DiscreteIwasawaTowerModule.gamma (p := p)
            (M := discreteShaTower p L)) ^ (p ^ n)) x.1.1 = x.1.1 :=
        mem_layerInvariants_iff.mp x.1.2
      have hconj_f := DFunLike.congr_fun
        (congrArg Additive.toMul
          ((coe_gamma_shaTower_pow p L (p ^ n) x.1.1).symm.trans
            (congrArg Subtype.val hinv_x)))
        (hnSubgroupEquiv p L n k)
      have hhn_conj : hnSubgroupEquiv p L n (H_n.inverseConjugationHom γ_n k) =
          H.inverseConjugationHom ((cyclotomicGen p L) ^ (p ^ n)) (hnSubgroupEquiv p L n k) := by
        apply Subtype.ext
        rw [hnSubgroupEquiv_val, Subgroup.inverseConjugationHom_apply,
          Subgroup.inverseConjugationHom_apply]
        rfl
      dsimp only [toHomHn]
      refine congrArg (fun z ↦ Multiplicative.ofAdd
        (TrivialDiscreteModule.mk ((zmodQuotientEquiv p).symm z))) (Subtype.ext ?_)
      change (Multiplicative.toAdd (Additive.toMul x.1.1.1
        (hnSubgroupEquiv p L n (H_n.inverseConjugationHom γ_n k)))).val =
        (Multiplicative.toAdd (Additive.toMul x.1.1.1 (hnSubgroupEquiv p L n k))).val
      rw [hhn_conj]
      exact congrArg DivisiblePadicTateTwist.val (congrArg Multiplicative.toAdd hconj_f)⟩
  choose liftU hliftU using fun x : T_n ↦
    surjective_explicitResConj1_of_isZpQuotient hHn_cl hZN hA_pg (toConjA x)
  let valHom : Multiplicative A_n →ₜ* Multiplicative (ZMod p) :=
    { toFun := fun a ↦ Multiplicative.ofAdd (Multiplicative.toAdd a).val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_of_discreteTopology }
  have hval_toHom : ∀ (x : T_n) (k : H_n),
      valHom (toHomHn x k) =
        Multiplicative.ofAdd ((zmodQuotientEquiv p).symm
          ⟨(Multiplicative.toAdd (Additive.toMul x.1.1.1 (hnSubgroupEquiv p L n k))).val,
            hp_kill x (hnSubgroupEquiv p L n k)⟩) := fun _ _ ↦ rfl
  let W_sub : AddSubgroup (Additive (Field.absoluteGaloisGroup E →ₜ* Multiplicative (ZMod p))) :=
    { carrier := {ψ | ∀ (w : HeightOneSpectrum (𝓞 E))
        (σ : Field.absoluteGaloisGroup (w.adicCompletion E)),
        σ ∈ (absCyclotomicZpChar p (w.adicCompletion E)).ker →
          (Additive.toMul ψ) (Field.absoluteGaloisGroup.map (algebraMap E (w.adicCompletion E)) σ) =
            1}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun {a b} ha hb w σ hσ ↦ by
        change (Additive.toMul a) _ * (Additive.toMul b) _ = 1
        rw [ha w σ hσ, hb w σ hσ, mul_one]
      neg_mem' := fun {a} ha w σ hσ ↦ by
        change ((Additive.toMul a) _)⁻¹ = 1
        rw [ha w σ hσ, inv_one] }
  let φU (x : T_n) : U_n →ₜ* Multiplicative A_n :=
    Additive.toMul (H1EquivOfSmulEqSelf htriv_Un (liftU x))
  let ψOf (x : T_n) : Field.absoluteGaloisGroup E →ₜ* Multiplicative (ZMod p) :=
    valHom.comp ((φU x).comp (toUn : Field.absoluteGaloisGroup E →ₜ* U_n))
  have hφ_on_Hn : ∀ (x : T_n) (k : H_n), φU x k.1 = toHomHn x k := fun x k ↦ by
    obtain ⟨cb, hcb⟩ := QuotientAddGroup.mk_surjective (liftU x)
    have hlhs : φU x k.1 = Multiplicative.ofAdd (cb.1 k.1) := by
      dsimp only [φU]
      rw [← hcb, H1EquivOfSmulEqSelf_mk, Z1EquivOfSmulEqSelf_apply]
    have hres : explicitRes1 U_n A_n H_n (liftU x) =
        (H1EquivOfSmulEqSelf htriv_Hn).symm (Additive.ofMul (toHomHn x)) :=
      (coe_explicitResConj1 U_n A_n H_n (liftU x)).symm.trans (congrArg Subtype.val (hliftU x))
    have h1 := congrArg (fun z ↦ Additive.toMul (H1EquivOfSmulEqSelf htriv_Hn z) k) hres
    rw [AddEquiv.apply_symm_apply, toMul_ofMul, ← hcb, explicitRes1_mk,
      H1EquivOfSmulEqSelf_mk, Z1EquivOfSmulEqSelf_apply, cocyclesMap1_apply] at h1
    exact hlhs.trans h1
  let embW : T_n → W_sub := fun x ↦
    ⟨Additive.ofMul (ψOf x), fun w σ hσ ↦ by
      let g := Field.absoluteGaloisGroup.map (algebraMap E (w.adicCompletion E)) σ
      obtain ⟨v, σ_v, hσ_v, τ₀, hmap_eq⟩ := local_ker_conj_forward p L E w hσ
      have hg_H : (toUn g).1 ∈ H := by
        rw [htoUn_val g, hmap_eq]
        exact locConj_mem_ker p L v hσ_v τ₀
      let k : H_n := ⟨toUn g, hg_H⟩
      change valHom (φU x k.1) = 1
      rw [hφ_on_Hn x k, hval_toHom x k]
      have hsub : hnSubgroupEquiv p L n k = ⟨_, locConj_mem_ker p L v hσ_v τ₀⟩ :=
        Subtype.ext ((htoUn_val g).trans hmap_eq)
      have hval0 : (⟨(Multiplicative.toAdd (Additive.toMul x.1.1.1 (hnSubgroupEquiv p L n k))).val,
          hp_kill x (hnSubgroupEquiv p L n k)⟩ :
          LinearMap.ker (LinearMap.lsmul ℤ_[p] (PadicQuotientZ p) (p : ℤ_[p]))) = 0 :=
        Subtype.ext (hsub ▸ x.1.1.2 v σ_v hσ_v τ₀)
      rw [hval0, map_zero, ofAdd_zero]⟩
  have hinj_W : Injective embW := fun x₁ x₂ heq ↦ by
    refine Subtype.ext <| Subtype.ext <| discreteShaTower_ext <| Additive.toMul.injective <|
      ContinuousMonoidHom.ext fun h ↦ Multiplicative.toAdd.injective <|
        DivisiblePadicTateTwist.ext ?_
    let k : H_n := (hnSubgroupEquiv p L n).symm h
    let g := toUn.symm k.1
    have hψ_eq : ψOf x₁ g = ψOf x₂ g :=
      DFunLike.congr_fun (congrArg (fun w : W_sub ↦ Additive.toMul w.1) heq) g
    have hev_i : ∀ x : T_n, ψOf x g =
        Multiplicative.ofAdd ((zmodQuotientEquiv p).symm
          ⟨(Multiplicative.toAdd (Additive.toMul x.1.1.1 h)).val, hp_kill x h⟩) :=
      fun x ↦ by
        change valHom (φU x (toUn g)) = _
        rw [toUn.apply_symm_apply, hφ_on_Hn x k, hval_toHom x k]
        refine congrArg (fun z ↦ Multiplicative.ofAdd
          ((zmodQuotientEquiv p).symm z)) (Subtype.ext ?_)
        exact congrArg (fun u ↦ (Multiplicative.toAdd (Additive.toMul x.1.1.1 u)).val)
          ((hnSubgroupEquiv p L n).apply_symm_apply h)
    rw [hev_i x₁, hev_i x₂] at hψ_eq
    exact congrArg Subtype.val
      ((zmodQuotientEquiv p).symm.injective (Multiplicative.ofAdd.injective hψ_eq))
  obtain ⟨ζ₀, hζ₀⟩ := hζ
  have hζ_E : ∃ ζ' : E, IsPrimitiveRoot ζ' p :=
    ⟨algebraMap L E ζ₀, hζ₀.map_of_injective (algebraMap L E).injective⟩
  obtain ⟨hfin_W, hcard_W⟩ := natCard_localKer_le hp2 E hζ_E
  have _ : Finite W_sub := hfin_W
  exact ⟨Finite.of_injective embW hinj_W,
    (Nat.card_le_card_of_injective embW hinj_W).trans hcard_W⟩

/-- **Hilbert class field mod-$p$ rank bound on `CyclotomicShaTower`**
(`\label{thm:svt-ctb-modp-bound}`): for odd $p \ne 2$ and $\zeta_p \in L$, the mod-$p$ torsion of
`layerInvariants p (discreteShaTower p L) n` is finite of cardinality at most
$p^{v_p(h(L_n)) + |S_p(L_n)|}$. -/
theorem natCard_shaTower_mod_p_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (L : Type u)
    [Field L] [NumberField L] (hζ : ∃ ζ : L, IsPrimitiveRoot ζ p) (n : ℕ) :
    Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]
      (layerInvariants p (discreteShaTower p L) n) (p : ℤ_[p]))) ∧
    Nat.card (LinearMap.ker (LinearMap.lsmul ℤ_[p]
      (layerInvariants p (discreteShaTower p L) n) (p : ℤ_[p]))) ≤
      p ^ (padicValNat p (NumberField.classNumber (cyclotomicZpLayer p L n)) +
        (primesAboveSet (cyclotomicZpLayer p L n) p).ncard) := by
  obtain ⟨toUn, htoUn_val⟩ := exists_layerGalEquiv p L n
  exact abstract_mod_p_bound hp2 L (cyclotomicZpLayer p L n) hζ n toUn htoUn_val

private theorem linear_mod_p_shaTower_bound {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (L : Type u) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ p) :
    ∃ C : ℕ, ∀ n : ℕ,
      Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]
        (layerInvariants p (discreteShaTower p L) n) (p : ℤ_[p]))) ∧
      Nat.card (LinearMap.ker (LinearMap.lsmul ℤ_[p]
        (layerInvariants p (discreteShaTower p L) n) (p : ℤ_[p]))) ≤ p ^ (C * n + C) := by
  obtain ⟨lam_cl, nu_cl, hC_cl⟩ :=
    exists_padicValNat_classNumber_cyclotomicZpLayer_le_linear_of_abelian p (K := L)
  obtain ⟨s_max, hs_max⟩ := exists_primesAbove_bound p L
  let C_cl : ℕ := max lam_cl nu_cl
  refine ⟨C_cl + s_max, fun n ↦ ?_⟩
  obtain ⟨hfin, hbd⟩ := natCard_shaTower_mod_p_le hp2 L hζ n
  refine ⟨hfin, hbd.trans (Nat.pow_le_pow_right hp.out.pos ?_)⟩
  have h1 : padicValNat p (NumberField.classNumber (cyclotomicZpLayer p L n)) ≤
      C_cl * n + C_cl :=
    (hC_cl n).trans (Nat.add_le_add (Nat.mul_le_mul_right n (le_max_left _ _)) (le_max_right _ _))
  have h2 := hs_max n
  have hexp : (C_cl + s_max) * n + (C_cl + s_max) = C_cl * n + C_cl + (s_max * n + s_max) := by
    ring
  omega

/-- **Unconditional $\mu_{\mathbb{Z}_p} = 0$ and $\mathbb{Z}_p$-finite generation of the dual Sha
tower** (`\label{thm:svt-ctb-mu-zero-sha}`): for odd $p \ne 2$ and abelian $L / \mathbb{Q}$ with
$\zeta_p \in L$, the Pontryagin dual of `discreteShaTower p L` has $\mu_{\mathbb{Z}_p} = 0$ and
is finitely generated over $\mathbb{Z}_p$. -/
theorem module_finite_dual_shaTower {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (L : Type u)
    [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ p) :
    TauCeti.Iwasawa.muInvariant ℤ_[p] (PadicPontryaginDual p (discreteShaTower p L)) = 0 ∧
      Module.Finite ℤ_[p] (PadicPontryaginDual p (discreteShaTower p L)) := by
  obtain ⟨C, hC⟩ := linear_mod_p_shaTower_bound hp2 L hζ
  exact muZero_of_linear_mod_p_invariants hC

end ModPShaTowerDescent

/-! ### 2. Main Cyclotomic $\mathbb{Z}_p$-Tower $\mathrm{Sha}^1$ Bounds -/

section MainTheoremAndRealizations

private theorem ramifiedSha_card_le_of_algHom {p : ℕ} [Fact p.Prime]
    {E₁ E₂ : Type u} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (φ : E₁ →ₐ[ℚ] E₂) {d : ℕ}
    (hdeg : Module.finrank ℚ E₂ = Module.finrank ℚ E₁ * d) (hcop : d.Coprime p)
    {S : Set (HeightOneSpectrum (𝓞 E₁))} (hSp : primesAboveSet E₁ p ⊆ S)
    {j : ℤ} (hj : j ≠ 0)
    (hfin : Finite (ramifiedShaGroup p E₂ (primesAboveSet E₂ p) Set.Subset.rfl j)) :
    Finite (ramifiedShaGroup p E₁ S hSp j) ∧
      Nat.card (ramifiedShaGroup p E₁ S hSp j) ≤
        Nat.card (ramifiedShaGroup p E₂ (primesAboveSet E₂ p) Set.Subset.rfl j) := by
  let _ : Algebra E₁ E₂ := φ.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ E₁ E₂ := IsScalarTower.of_algebraMap_eq fun q ↦ (φ.commutes q).symm
  have _ : FiniteDimensional E₁ E₂ := FiniteDimensional.right ℚ E₁ E₂
  have hdeg_eq : Module.finrank E₁ E₂ = d :=
    Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := E₁))
      ((Module.finrank_mul_finrank ℚ E₁ E₂).trans hdeg)
  exact natCard_ramifiedSha_le_coprime (hdeg_eq ▸ hcop) hSp Set.Subset.rfl hj hfin

private theorem exists_layer_algHom_and_finrank (p : ℕ) [Fact p.Prime]
    (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsScalarTower ℚ K L] [FiniteDimensional K L] (n : ℕ) :
    ∃ _ : cyclotomicZpLayer p K n →ₐ[ℚ] cyclotomicZpLayer p L n,
      Module.finrank ℚ (cyclotomicZpLayer p L n) =
        Module.finrank ℚ (cyclotomicZpLayer p K n) * Module.finrank K L := by
  obtain ⟨φ_zp, _, _⟩ := nonempty_algHom_cyclotomicZpLayer_of_algHom p
    (IsScalarTower.toAlgHom ℚ K L) (mem_fixing_cyclotomicZpExt p K)
    (mem_fixing_cyclotomicZpExt p L) n
  let eK : cyclotomicZpLayer p K n ≃ₐ[K] zpLayer p K (cyclotomicZpExtension p K) n :=
    IntermediateField.equivOfEq rfl
  let eL : zpLayer p L (cyclotomicZpExtension p L) n ≃ₐ[L] cyclotomicZpLayer p L n :=
    IntermediateField.equivOfEq rfl
  refine ⟨(eL.toAlgHom.restrictScalars ℚ).comp (φ_zp.comp (eK.toAlgHom.restrictScalars ℚ)), ?_⟩
  have h2 : Module.finrank ℚ (cyclotomicZpLayer p K n) = Module.finrank ℚ K * p ^ n := by
    rw [← Module.finrank_mul_finrank ℚ K (cyclotomicZpLayer p K n), finrank_cyclotomicZpLayer]
  have h3 : Module.finrank ℚ (cyclotomicZpLayer p L n) =
      (Module.finrank ℚ K * p ^ n) * Module.finrank K L := by
    rw [← Module.finrank_mul_finrank ℚ L (cyclotomicZpLayer p L n), finrank_cyclotomicZpLayer,
      ← Module.finrank_mul_finrank ℚ K L]
    ring
  exact h2 ▸ h3

private theorem real_log_le_of_le_pow {M p B : ℕ} (hpos : 0 < M) (hle : M ≤ p ^ B) :
    Real.log (M : ℝ) ≤ (B : ℝ) * Real.log (p : ℝ) := by
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle)
  rwa [Nat.cast_pow, Real.log_pow] at hlog

private theorem ramifiedSha_layer_card_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsScalarTower ℚ K L] [FiniteDimensional K L] (hcopKL : (Module.finrank K L).Coprime p)
    (hζL : ∃ ζ : L, IsPrimitiveRoot ζ p) {n e B : ℕ} (he : 1 ≤ e)
    (hfin_Ln : Finite (ramifiedShaGroup p (cyclotomicZpLayer p L n)
      (primesAboveSet (cyclotomicZpLayer p L n) p) Set.Subset.rfl (-(e : ℤ))))
    (hcard_Q : Nat.card (QuotSMulTop
      (twistRingEquiv ((cyclotomicBaseUnit p L hζL) ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n))
      (PadicPontryaginDual p (discreteShaTower p L))) ≤ p ^ B)
    {S : Set (HeightOneSpectrum (𝓞 (cyclotomicZpLayer p K n)))}
    (hSp : primesAboveSet (cyclotomicZpLayer p K n) p ⊆ S) :
    Real.log (Nat.card
      (ramifiedShaGroup p (cyclotomicZpLayer p K n) S hSp (-(e : ℤ))) : ℝ) ≤
      (B : ℝ) * Real.log (p : ℝ) :=
  let hj : (-(e : ℤ)) ≠ 0 :=
    neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp he))
  let Ln := cyclotomicZpLayer p L n
  have _ := hfin_Ln
  have _ : Finite (absTateShafarevich p Ln (-(e : ℤ))) :=
    Finite.of_equiv _ (ramifiedAbsEquiv p (primesAboveSet Ln p) Set.Subset.rfl hj).toEquiv
  have _ : Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (discreteShaTower p L)
      (twistRingEquiv ((cyclotomicBaseUnit p L hζL) ^ (-(e : ℤ))).2
        (omegaSeries p ℤ_[p] n)))) :=
    Finite.of_equiv _ (shaLayerEquiv hp2 L hζL n he).toEquiv
  have hcard_Ln : Nat.card (ramifiedShaGroup p Ln (primesAboveSet Ln p)
      Set.Subset.rfl (-(e : ℤ))) ≤ p ^ B :=
    (((finite_natCard_ramified_abs p (primesAboveSet Ln p) Set.Subset.rfl hj).2.1).trans
      ((Nat.card_congr (shaLayerEquiv hp2 L hζL n he).toEquiv).trans
        ((natCard_padicPontryaginDual_eq p _).symm.trans
          (Nat.card_congr
            (quotSMulTopDualKerEquiv (M := discreteShaTower p L) _).symm.toEquiv)))).trans_le
      hcard_Q
  (exists_layer_algHom_and_finrank p K L n).elim fun φ_n hdeg ↦
    let hKn := ramifiedSha_card_le_of_algHom φ_n hdeg hcopKL hSp hj hfin_Ln
    real_log_le_of_le_pow (@Nat.card_pos _ ⟨0⟩ hKn.1) (hKn.2.trans hcard_Ln)

/-- **Cyclotomic $\mathbb{Z}_p$-tower Shafarevich–Tate bound on `ramifiedShaGroup`**
(`\label{thm:svt-ctb-main-bound}`): for odd $p \ne 2$ and abelian $K / \mathbb{Q}$, qualitative
Soulé finiteness at $S_p$ implies the uniform linear-in-$(n, \varrho)$ bound on
$\log |\mathrm{Sha}^1(\mathcal{O}_{K_{n, p}, S}, \mathbb{Q}_p / \mathbb{Z}_p(-e))|$ away from
finitely many $p$-adic centers disjoint from $\{e \ge 1\}$. -/
theorem cyclotomic_sRamifiedSha_bound {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type u) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (hfin_sha : ∀ (F : Type u) [Field F] [NumberField F] {e : ℕ}, 1 ≤ e →
      Finite (ramifiedShaGroup p F (primesAboveSet F p) Set.Subset.rfl (-(e : ℤ)))) :
    ∃ (centers : Finset ℤ_[p]) (lam C_p : ℕ), 1 ≤ C_p ∧
      (∀ s ∈ centers, ∀ e : ℕ, 1 ≤ e → (e : ℤ_[p]) ≠ s) ∧
      ∀ (n e : ℕ), 1 ≤ e →
        ∀ {S : Set (HeightOneSpectrum (𝓞 (cyclotomicZpLayer p K n)))}, S.Finite →
          ∀ (hSp : primesAboveSet (cyclotomicZpLayer p K n) p ⊆ S) {varrho : ℕ},
            1 ≤ varrho →
            (∀ s ∈ centers, ¬ ((p : ℤ_[p]) ^ varrho ∣ (e : ℤ_[p]) - s)) →
            Real.log (Nat.card
              (ramifiedShaGroup p (cyclotomicZpLayer p K n) S hSp
                (-(e : ℤ))) : ℝ) ≤
              ((lam * n + C_p * varrho + C_p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let jC : CyclotomicField p ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  let ζ : AlgebraicClosure K := jC (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ))
  have hζ : IsPrimitiveRoot ζ p :=
    (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).map_of_injective jC.injective
  let L := IntermediateField.adjoin K {ζ}
  have hAb := isAbelianGalois_adjoin_zeta K hζ
  let _ := hAb.1
  have hcopKL := hAb.2.1
  let _ := hAb.2.2
  have _ : NumberField L := NumberField.of_module_finite K L
  have hζL : ∃ ζ' : L, IsPrimitiveRoot ζ' p :=
    ⟨⟨ζ, mem_adjoin_simple_self K ζ⟩,
      IsPrimitiveRoot.of_map_of_injective (f := L.val.toRingHom) hζ L.val.injective⟩
  let _ := (module_finite_dual_shaTower hp2 L hζL).2
  let u₀ := cyclotomicBaseUnit p L hζL
  let X_dual := PadicPontryaginDual p (discreteShaTower p L)
  have hfin_quot_aux : ∀ (E : Type u) [Field E] [NumberField E] (n e : ℕ), 1 ≤ e →
      Nonempty (absTateShafarevich p E (-(e : ℤ)) ≃+
        LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (discreteShaTower p L)
          (twistRingEquiv (u₀ ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n)))) →
      Finite (QuotSMulTop (twistRingEquiv (u₀ ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n)) X_dual) :=
    fun E _ _ n e he heEq ↦ heEq.elim fun eEq ↦ by
      have hj : (-(e : ℤ)) ≠ 0 :=
        neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp he))
      have _ := hfin_sha E he
      have _ : Finite (absTateShafarevich p E (-(e : ℤ))) :=
        Finite.of_equiv _ (ramifiedAbsEquiv p (primesAboveSet E p) Set.Subset.rfl hj).toEquiv
      have _ : Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (discreteShaTower p L)
          (twistRingEquiv (u₀ ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n)))) :=
        Finite.of_equiv _ eEq.toEquiv
      exact Finite.of_equiv _
        (quotSMulTopDualKerEquiv (M := discreteShaTower p L)
          (twistRingEquiv (u₀ ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n))).symm.toEquiv
  have hfin_quot : ∀ (n e : ℕ), 1 ≤ e →
      Finite (QuotSMulTop (twistRingEquiv (u₀ ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n)) X_dual) :=
    fun n e he ↦ hfin_quot_aux (cyclotomicZpLayer p L n) n e he
      (nonempty_shaLayerEquiv hp2 L hζL n he)
  exact (muZero_center_avoid_bound hp2 u₀ (cyclotomicBaseUnit_ne_one p hp2 L hζL)
      X_dual hfin_quot).elim fun centers h1 ↦ h1.elim fun C₀ h2 ↦
    let lam := TauCeti.Iwasawa.lambdaInvariant ℤ_[p] X_dual
    let C_p := C₀ + 1
    ⟨centers, lam, C_p, Nat.le_add_left 1 C₀,
      fun s hs e he h_eq ↦ h2.1 e he (h_eq ▸ hs),
      fun n e he {_} _ hSp {varrho} hvarrho hndvd ↦ by
        have _ := hvarrho
        have hval_le : ∀ c ∈ centers, ((e : ℤ_[p]) - c).valuation ≤ varrho := fun c hc ↦ by
          have hne0 : (e : ℤ_[p]) - c ≠ 0 := fun h0 ↦ hndvd c hc (h0 ▸ dvd_zero _)
          by_contra hlt
          exact hndvd c hc <| Ideal.mem_span_singleton.mp <|
            (PadicInt.mem_span_pow_iff_le_valuation ((e : ℤ_[p]) - c) hne0 varrho).mpr
              (by exact_mod_cast (not_le.mp hlt).le)
        have hcard_Q : Nat.card (QuotSMulTop
            (twistRingEquiv (u₀ ^ (-(e : ℤ))).2 (omegaSeries p ℤ_[p] n)) X_dual) ≤
            p ^ (lam * n + C_p * varrho + C_p) :=
          (h2.2 n e varrho he hval_le).trans (Nat.pow_le_pow_right hp.out.pos (by
            dsimp only [C_p]
            nlinarith))
        exact ramifiedSha_layer_card_le hp2 K L hcopKL hζL he
          (hfin_sha (cyclotomicZpLayer p L n) he) hcard_Q hSp⟩

private theorem natCard_outsideSha_eq {p : ℕ} [Fact p.Prime] (F : Type u) [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSp : primesAboveSet F p ⊆ S) {j : ℤ} (hj : j ≠ 0)
    (hM : unramifiedOutsideMaximalField F S = ramifiedMaxField F S)
    (hSha : ∀ x, x ∈ unramifiedOutsideTateShafarevich p F S hSp j ↔
      ∀ v : S, ramifiedLocalRes (unramifiedOutsideCyclotomicChar p F S hSp)
        (unramifiedOutsideChar_mk p F S hSp) j v.1 x = 0) :
    (Finite (unramifiedOutsideTateShafarevich p F S hSp j) →
      Finite (ramifiedShaGroup p F S hSp j)) ∧
    Nat.card (unramifiedOutsideTateShafarevich p F S hSp j) =
      Nat.card (ramifiedShaGroup p F S hSp j) :=
  let eqv := outsideShaEquiv p F hSp hj hM hSha
  ⟨fun hfin ↦ @Finite.of_equiv _ _ hfin eqv.toEquiv, Nat.card_congr eqv.toEquiv⟩

/-- **Cyclotomic $\mathbb{Z}_p$-tower Shafarevich–Tate bound on
`Iwasawa.unramifiedOutsideTateShafarevich`** (`\label{thm:svt-ctb-main-bound}`): establishes the
uniform linear-in-$(n, \varrho)$ cyclotomic tower bound from qualitative Soulé finiteness
and the definitional unfolding bridges of `unramifiedOutsideMaximalField` and
`unramifiedOutsideTateShafarevich`. -/
theorem cyclotomic_outsideSha_bound {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type u) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (hM : ∀ (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))),
      unramifiedOutsideMaximalField F S = ramifiedMaxField F S)
    (hSha : ∀ (F : Type u) [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
      (hSp : primesAboveSet F p ⊆ S) (j : ℤ) (x),
      x ∈ unramifiedOutsideTateShafarevich p F S hSp j ↔
        ∀ v : S, ramifiedLocalRes (unramifiedOutsideCyclotomicChar p F S hSp)
          (unramifiedOutsideChar_mk p F S hSp) j v.1 x = 0)
    (hfin_sha : ∀ (F : Type u) [Field F] [NumberField F] {e : ℕ}, 1 ≤ e →
      Finite (unramifiedOutsideTateShafarevich p F (primesAboveSet F p)
        Set.Subset.rfl (-(e : ℤ)))) :
    ∃ (centers : Finset ℤ_[p]) (lam C_p : ℕ), 1 ≤ C_p ∧
      (∀ s ∈ centers, ∀ e : ℕ, 1 ≤ e → (e : ℤ_[p]) ≠ s) ∧
      ∀ (n e : ℕ), 1 ≤ e →
        ∀ {S : Set (HeightOneSpectrum (𝓞 (cyclotomicZpLayer p K n)))}, S.Finite →
          ∀ (hSp : primesAboveSet (cyclotomicZpLayer p K n) p ⊆ S) {varrho : ℕ},
            1 ≤ varrho →
            (∀ s ∈ centers, ¬ ((p : ℤ_[p]) ^ varrho ∣ (e : ℤ_[p]) - s)) →
            Real.log (Nat.card
              (unramifiedOutsideTateShafarevich p (cyclotomicZpLayer p K n) S hSp
                (-(e : ℤ))) : ℝ) ≤
              ((lam * n + C_p * varrho + C_p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hfin_sram : ∀ (F : Type u) [Field F] [NumberField F] {e : ℕ}, 1 ≤ e →
      Finite (ramifiedShaGroup p F (primesAboveSet F p) Set.Subset.rfl (-(e : ℤ))) :=
    fun F _ _ {e} he ↦
      (natCard_outsideSha_eq F Set.Subset.rfl
        (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp he)))
        (hM F (primesAboveSet F p)) (hSha F Set.Subset.rfl (-(e : ℤ)))).1 (hfin_sha F he)
  exact (cyclotomic_sRamifiedSha_bound hp2 K hfin_sram).elim fun centers h1 ↦
    h1.elim fun lam h2 ↦ h2.elim fun C_p h3 ↦
      ⟨centers, lam, C_p, h3.1, h3.2.1, fun n e he {S} hSfin hSp {_} hvarrho hndvd ↦
        le_of_eq_of_le
          (congrArg (fun k : ℕ ↦ Real.log (k : ℝ))
            ((natCard_outsideSha_eq (cyclotomicZpLayer p K n) hSp
              (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp he)))
              (hM (cyclotomicZpLayer p K n) S)
              (hSha (cyclotomicZpLayer p K n) hSp (-(e : ℤ)))).2))
          (h3.2.2 n e he hSfin hSp hvarrho hndvd)⟩

/-! ### 3. Unconditional Cyclotomic Ground Realizations at $p = 3$ and $p = 5$ -/

/-- Admissibility predicate for an odd-prime cyclotomic Shafarevich–Tate tower base field of degree
at least $2$ containing $\zeta_p$ (`\label{prop:svt-ctb-realizations}`). -/
@[expose]
def IsTowerBase (p : ℕ) (K : Type u) [Field K] [NumberField K] : Prop :=
  3 ≤ p ∧ 2 ≤ Module.finrank ℚ K ∧ ∃ ζ : K, IsPrimitiveRoot ζ p

/-- **Closed positive `IsTowerBase` realizations at $p = 3$ and $p = 5$**
(`\label{prop:svt-ctb-realizations}`). -/
theorem isTowerBase_three_and_five :
    IsTowerBase 3 (CyclotomicField 3 ℚ) ∧ IsTowerBase 5 (CyclotomicField 5 ℚ) := by
  have hdeg3 : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 :=
    (IsCyclotomicExtension.finrank (CyclotomicField 3 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 3))).trans
      (Nat.totient_prime Nat.prime_three)
  have hdeg5 : Module.finrank ℚ (CyclotomicField 5 ℚ) = 4 :=
    (IsCyclotomicExtension.finrank (CyclotomicField 5 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 5))).trans
      (Nat.totient_prime Nat.prime_five)
  exact ⟨⟨le_rfl, hdeg3.symm ▸ le_rfl,
      IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ),
      IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)⟩,
    ⟨by decide, by omega,
      IsCyclotomicExtension.zeta 5 ℚ (CyclotomicField 5 ℚ),
      IsCyclotomicExtension.zeta_spec 5 ℚ (CyclotomicField 5 ℚ)⟩⟩

/-- **Closed negative `IsTowerBase` witnesses at $p = 2$ and over $\mathbb{Q}$**
(`\label{prop:svt-ctb-realizations}`). -/
theorem not_isTowerBase_two_and_rat :
    ¬ IsTowerBase 2 (CyclotomicField 3 ℚ) ∧ ¬ IsTowerBase 3 ℚ := by
  refine ⟨fun h ↦ absurd h.1 (by decide), fun h ↦ ?_⟩
  have hQ : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  exact absurd (hQ ▸ h.2.1) (by decide)

/-- **Unconditional ground realization at $p = 3$ on $\mathbb{Q}(\zeta_3)$**
(`\label{prop:svt-ctb-realizations}`): establishes $\mu_{\mathbb{Z}_3} = 0$ and
$\mathbb{Z}_3$-finite generation of the dual Shafarevich–Tate tower. -/
theorem cyclotomic_three_tower_bound :
    TauCeti.Iwasawa.muInvariant ℤ_[3]
        (PadicPontryaginDual 3 (discreteShaTower 3 (CyclotomicField 3 ℚ))) = 0 ∧
      Module.Finite ℤ_[3]
        (PadicPontryaginDual 3 (discreteShaTower 3 (CyclotomicField 3 ℚ))) := by
  have _ : IsAbelianGalois ℚ (CyclotomicField 3 ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {3} ℚ (CyclotomicField 3 ℚ)
  have hζ : ∃ ζ : CyclotomicField 3 ℚ, IsPrimitiveRoot ζ 3 :=
    ⟨IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ),
      IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)⟩
  exact module_finite_dual_shaTower (by decide : (3 : ℕ) ≠ 2) (CyclotomicField 3 ℚ) hζ

/-- **Unconditional degree-$4$ ground realization at $p = 5$ on $\mathbb{Q}(\zeta_5)$**
(`\label{prop:svt-ctb-realizations}`): establishes $\mu_{\mathbb{Z}_5} = 0$ and
$\mathbb{Z}_5$-finite generation of the dual Shafarevich–Tate tower. -/
theorem cyclotomic_five_tower_bound :
    TauCeti.Iwasawa.muInvariant ℤ_[5]
        (PadicPontryaginDual 5 (discreteShaTower 5 (CyclotomicField 5 ℚ))) = 0 ∧
      Module.Finite ℤ_[5]
        (PadicPontryaginDual 5 (discreteShaTower 5 (CyclotomicField 5 ℚ))) := by
  have _ : IsAbelianGalois ℚ (CyclotomicField 5 ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {5} ℚ (CyclotomicField 5 ℚ)
  have hζ : ∃ ζ : CyclotomicField 5 ℚ, IsPrimitiveRoot ζ 5 :=
    ⟨IsCyclotomicExtension.zeta 5 ℚ (CyclotomicField 5 ℚ),
      IsCyclotomicExtension.zeta_spec 5 ℚ (CyclotomicField 5 ℚ)⟩
  exact module_finite_dual_shaTower (by decide : (5 : ℕ) ≠ 2) (CyclotomicField 5 ℚ) hζ

end MainTheoremAndRealizations

end PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicTowerBound
