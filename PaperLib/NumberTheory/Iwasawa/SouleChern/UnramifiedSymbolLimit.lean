/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent

import PaperLib.NumberTheory.GaloisCohomology.BrauerTorsionSequence
import PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection.DwyerFriedlanderChern
import PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection.TameKernelLocalization
import PaperLib.NumberTheory.Iwasawa.SouleChernMap.NumberFieldChern
import PaperLib.NumberTheory.Iwasawa.SouleChern.LocalTamePower
import PaperLib.NumberTheory.Iwasawa.SouleChern.PrincipalLocusSymbol
import PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl
import PaperLib.NumberTheory.Iwasawa.UnramifiedCohomologicalDimension
import PaperLib.NumberTheory.Iwasawa.TameKernelFinite.FinitenessSynthesis
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Projective-Limit Unramified Galois Symbol Surjection onto Minimal-Locus Étale $H^2$

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`,
`0` megatheorems) that for every number field `F : Type u` and odd prime `ℓ ≠ 2`, there exists
a surjective additive group homomorphism
`Φ₀ : (ℤ_[ℓ] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F) →+ MinLocusPadicH2 F ℓ 2`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
open IsLocalRing ValuativeRel TauCeti.ClassFieldTheory TauCeti.ContCohomology
open PaperLib.Algebra.KTheory.DedekindTame PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection
open PaperLib.NumberTheory.Iwasawa.DedekindTameFiniteness PaperLib.Iwasawa.TateTwistTower
  PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open PaperLib.NumberTheory.Iwasawa.SouleChernStability.RepresentationChernControl
open PaperLib.NumberTheory.Iwasawa.SouleChern
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
open scoped PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport BigOperators DirectSum
  NumberField
open scoped TensorProduct Topology
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama

open PaperLib
open PaperLib.NumberTheory.Iwasawa.TameKernelFinite
open PaperLib.NumberTheory.Iwasawa.TameKernelSequence
open PaperLib.Iwasawa

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.UnramifiedSymbolLimit
open PaperLib.Algebra.KTheory (AlgebraicK2)

attribute [local instance]
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instTopologicalSpace
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDiscreteTopology
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instFinite
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDistribMulActionG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulG
  Iwasawa.CyclotomicTwist.PadicTateLine.instAddCommGroup
  Iwasawa.CyclotomicTwist.PadicTateLine.instSMulPadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instModulePadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instTopologicalSpace
  Iwasawa.CyclotomicTwist.PadicTateLine.instT2Space
  Iwasawa.CyclotomicTwist.PadicTateLine.instCompactSpace
  Iwasawa.CyclotomicTwist.PadicTateLine.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.PadicTateLine.instContinuousSMulPadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instSMulG
  Iwasawa.CyclotomicTwist.PadicTateLine.instDistribMulActionG
  Iwasawa.CyclotomicTwist.PadicTateLine.instSMulCommClassGPadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instContinuousSMulG

universe u v

private theorem nonempty_finiteEquivChar (A : Type*) [AddCommGroup A] [Finite A] :
    Nonempty (A ≃+ CharacterModule A) := by
  classical
  obtain ⟨ι, fι, p, hp, e, ⟨eA⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite A
  let _ : Fintype ι := fι
  let n : ι → ℕ := fun i ↦ p i ^ e i
  have _ : ∀ i : ι, NeZero (n i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  let eZ : ∀ i : ι, ZMod (n i) ≃+ CharacterModule (ZMod (n i)) :=
    fun i ↦ GaloisCohomology.BrauerTorsion.zmodEquivCharZMod (n i)
  let P := ∀ i : ι, ZMod (n i)
  let eDP : (⨁ i : ι, ZMod (n i)) ≃+ P :=
    { DFinsupp.equivFunOnFintype with
      map_add' := fun a b ↦ funext fun i ↦ DFinsupp.add_apply a b i }
  let eAP : A ≃+ P := eA.trans eDP
  let singleHom : ∀ i : ι, ZMod (n i) →+ P := fun i ↦
    { toFun := fun z : ZMod (n i) ↦ Pi.single (M := fun j ↦ ZMod (n j)) i z
      map_zero' := Pi.single_zero (M := fun j ↦ ZMod (n j)) i
      map_add' := fun x y ↦ Pi.single_add (f := fun j ↦ ZMod (n j)) i x y }
  let toCharP : P →+ CharacterModule P :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ∑ i : ι, eZ i (x i) (y i)
          map_zero' := by
            change (∑ i : ι, eZ i (x i) 0) = 0
            exact Finset.sum_eq_zero fun i _ ↦ map_zero (eZ i (x i))
          map_add' := fun y₁ y₂ ↦ by
            change (∑ i : ι, eZ i (x i) (y₁ i + y₂ i)) =
              (∑ i : ι, eZ i (x i) (y₁ i)) + ∑ i : ι, eZ i (x i) (y₂ i)
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ map_add (eZ i (x i)) (y₁ i) (y₂ i) }
      map_zero' := by
        ext y
        change (∑ i : ι, eZ i 0 (y i)) = 0
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_zero]
        rfl
      map_add' := fun x₁ x₂ ↦ by
        ext y
        change (∑ i : ι, eZ i (x₁ i + x₂ i) (y i)) =
          (∑ i : ι, eZ i (x₁ i) (y i)) + (∑ i : ι, eZ i (x₂ i) (y i))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_add]
        rfl }
  let pull : ∀ i : ι, CharacterModule P →+ CharacterModule (ZMod (n i)) :=
    fun i ↦ (CharacterModule.dual (singleHom i).toIntLinearMap).toAddMonoidHom
  let fromCharP : CharacterModule P →+ P :=
    { toFun := fun χ i ↦ (eZ i).symm (pull i χ)
      map_zero' := funext fun i ↦ by rw [map_zero, map_zero, Pi.zero_apply]
      map_add' := fun χ₁ χ₂ ↦ funext fun i ↦ by rw [map_add, map_add, Pi.add_apply] }
  let eP : P ≃+ CharacterModule P :=
    AddMonoidHom.toAddEquiv toCharP fromCharP
      (AddMonoidHom.ext fun x ↦ by
        funext i
        change (eZ i).symm (pull i (toCharP x)) = x i
        have hev : pull i (toCharP x) = eZ i (x i) := by
          ext z
          change (∑ j : ι, eZ j (x j) (singleHom i z j)) = eZ i (x i) z
          rw [Finset.sum_eq_single i]
          · change eZ i (x i) (Pi.single (M := fun k ↦ ZMod (n k)) i z i) = eZ i (x i) z
            rw [Pi.single_eq_same]
          · intro j _ hji
            change eZ j (x j) (Pi.single (M := fun k ↦ ZMod (n k)) i z j) = 0
            rw [Pi.single_eq_of_ne hji, map_zero]
          · exact fun h ↦ False.elim (h (Finset.mem_univ i))
        rw [hev, AddEquiv.symm_apply_apply])
      (AddMonoidHom.ext fun χ ↦ by
        ext y
        change (∑ i : ι, eZ i ((eZ i).symm (pull i χ)) (y i)) = χ y
        have hterm : ∀ i : ι, eZ i ((eZ i).symm (pull i χ)) (y i) = χ (singleHom i (y i)) :=
          fun i ↦ by
            rw [AddEquiv.apply_symm_apply]
            rfl
        simp_rw [hterm]
        rw [← map_sum χ]
        exact congrArg χ (Finset.univ_sum_single y))
  let eCharPA : CharacterModule P ≃+ CharacterModule A :=
    AddMonoidHom.toAddEquiv
      (CharacterModule.dual eAP.toAddMonoidHom.toIntLinearMap).toAddMonoidHom
      (CharacterModule.dual eAP.symm.toAddMonoidHom.toIntLinearMap).toAddMonoidHom
      (AddMonoidHom.ext fun χ ↦ by
        ext a
        change χ (eAP (eAP.symm a)) = χ a
        rw [eAP.apply_symm_apply])
      (AddMonoidHom.ext fun χ ↦ by
        ext p
        change χ (eAP.symm (eAP p)) = χ p
        rw [eAP.symm_apply_apply])
  exact ⟨eAP.trans (eP.trans eCharPA)⟩

private theorem padicSubmoduleSurj (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {B : Type u} [AddCommGroup B] [Module ℤ_[ℓ] B] [Module.Finite ℤ_[ℓ] B]
    (M N : Submodule ℤ_[ℓ] B) (hNM : N ≤ M) :
    ∃ π : M →+ N, Function.Surjective π := by
  have hNoeth : IsNoetherian ℤ_[ℓ] B := isNoetherian_of_isNoetherianRing_of_finite ℤ_[ℓ] B
  have _ : Module.Finite ℤ_[ℓ] M := Module.Finite.iff_fg.mpr (hNoeth.noetherian M)
  have _ : Module.Finite ℤ_[ℓ] N := Module.Finite.iff_fg.mpr (hNoeth.noetherian N)
  obtain ⟨rM, ιM, fιM, pM, hpM, eM, ⟨isoM⟩⟩ := Module.equiv_free_prod_directSum ℤ_[ℓ] M
  obtain ⟨rN, ιN, fιN, pN, hpN, eN, ⟨isoN⟩⟩ := Module.equiv_free_prod_directSum ℤ_[ℓ] N
  let _ : Fintype ιM := fιM
  let _ : Fintype ιN := fιN
  let FM := Fin rM →₀ ℤ_[ℓ]
  let FN := Fin rN →₀ ℤ_[ℓ]
  let TM := ⨁ i : ιM, ℤ_[ℓ] ⧸ Ideal.span ({pM i ^ eM i} : Set ℤ_[ℓ])
  let TN := ⨁ j : ιN, ℤ_[ℓ] ⧸ Ideal.span ({pN j ^ eN j} : Set ℤ_[ℓ])
  have hFinTM : Finite TM := PrincipalLocusSymbol.finite_padic_torsion ℓ ιM pM hpM eM
  have hFinTN : Finite TN := PrincipalLocusSymbol.finite_padic_torsion ℓ ιN pN hpN eN
  let _ : Finite TM := hFinTM
  let _ : Finite TN := hFinTN
  obtain ⟨eCharTM⟩ := nonempty_finiteEquivChar TM
  obtain ⟨eCharTN⟩ := nonempty_finiteEquivChar TN
  let emb : FN × TN →ₗ[ℤ_[ℓ]] FM × TM :=
    isoM.toLinearMap.comp ((Submodule.inclusion hNM).comp isoN.symm.toLinearMap)
  have hemb_inj : Function.Injective emb :=
    isoM.injective.comp ((Submodule.inclusion_injective hNM).comp isoN.symm.injective)
  let tMap : TN →+ TM :=
    { toFun := fun t ↦ (emb (0, t)).2
      map_zero' := by
        change (emb 0).2 = 0
        rw [map_zero]
        rfl
      map_add' := fun a b ↦ by
        have h : (0, a + b) = ((0 : FN), a) + (0, b) := Prod.ext (zero_add 0).symm rfl
        rw [h, map_add, Prod.snd_add] }
  have htMap_inj : Function.Injective tMap := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro t ht
    rw [AddMonoidHom.mem_ker] at ht
    let _ : Fintype TN := Fintype.ofFinite TN
    have hcard_pos : 0 < Fintype.card TN := Fintype.card_pos
    have hkill : Fintype.card TN • t = 0 := card_nsmul_eq_zero
    have hfst0 : (emb (0, t)).1 = 0 := by
      have hsm : Fintype.card TN • (emb (0, t)).1 = 0 := by
        have h1 : Fintype.card TN • emb (0, t) = emb (0, Fintype.card TN • t) := by
          rw [← map_nsmul emb]
          exact congrArg emb (Prod.ext (smul_zero _) rfl)
        rw [hkill, Prod.mk_zero_zero, map_zero] at h1
        exact congrArg Prod.fst h1
      refine Finsupp.ext fun k ↦ ?_
      have hk : Fintype.card TN • ((emb (0, t)).1 k) = 0 := by
        have hk0 := congrArg (fun f : FM ↦ f k) hsm
        rwa [Finsupp.smul_apply, Finsupp.zero_apply] at hk0
      rw [Finsupp.zero_apply]
      exact (smul_eq_zero.mp hk).resolve_left hcard_pos.ne'
    have hemb0 : emb (0, t) = 0 := Prod.ext hfst0 ht
    exact congrArg Prod.snd (hemb_inj (hemb0.trans emb.map_zero.symm))
  have hsurj_dual : Function.Surjective (CharacterModule.dual tMap.toIntLinearMap) :=
    CharacterModule.dual_surjective_of_injective tMap.toIntLinearMap htMap_inj
  let surjT : TM →+ TN :=
    eCharTN.symm.toAddMonoidHom.comp
      ((CharacterModule.dual tMap.toIntLinearMap).toAddMonoidHom.comp
        eCharTM.toAddMonoidHom)
  have hsurjT : Function.Surjective surjT :=
    eCharTN.symm.surjective.comp (hsurj_dual.comp eCharTM.surjective)
  let _ : Fintype TM := Fintype.ofFinite TM
  let E : ℕ := Fintype.card TM
  have hE_pos : 0 < E := Fintype.card_pos
  let fMap : (Fin rN → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (Fin rM → ℤ_[ℓ]) :=
    (Finsupp.linearEquivFunOnFinite ℤ_[ℓ] ℤ_[ℓ] (Fin rM)).toLinearMap.comp
      ((LinearMap.fst ℤ_[ℓ] FM TM).comp
        (emb.comp ((LinearMap.inl ℤ_[ℓ] FN TN).comp
          (Finsupp.linearEquivFunOnFinite ℤ_[ℓ] ℤ_[ℓ] (Fin rN)).symm.toLinearMap)))
  have hfMap_inj : Function.Injective fMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    let v0 : FN := (Finsupp.linearEquivFunOnFinite ℤ_[ℓ] ℤ_[ℓ] (Fin rN)).symm v
    have hfst0 : (emb (v0, 0)).1 = 0 :=
      (Finsupp.linearEquivFunOnFinite ℤ_[ℓ] ℤ_[ℓ] (Fin rM)).injective
        (hv.trans (map_zero _).symm)
    have hsndE : E • (emb (v0, 0)).2 = 0 := card_nsmul_eq_zero
    have hembE : emb (E • v0, 0) = 0 := by
      have h1 : emb (E • v0, 0) = E • emb (v0, 0) := by
        rw [← map_nsmul emb]
        exact congrArg emb (Prod.ext rfl (smul_zero E).symm)
      rw [h1]
      exact Prod.ext
        (by
          rw [Prod.smul_fst, hfst0, smul_zero]
          rfl)
        (by
          rw [Prod.smul_snd, hsndE]
          rfl)
    have hv0E : E • v0 = 0 :=
      congrArg Prod.fst (hemb_inj (hembE.trans emb.map_zero.symm))
    have hvE : E • v = 0 := by
      let eLin := Finsupp.linearEquivFunOnFinite ℤ_[ℓ] ℤ_[ℓ] (Fin rN)
      have happ := congrArg eLin hv0E
      rw [map_nsmul, map_zero] at happ
      exact (congrArg (E • ·) (eLin.apply_symm_apply v)).symm.trans happ
    funext k
    have hk : E • v k = 0 := congrFun hvE k
    exact (smul_eq_zero.mp hk).resolve_left hE_pos.ne'
  have hr_le : rN ≤ rM := _root_.le_of_fin_injective ℤ_[ℓ] fMap hfMap_inj
  let projFun : (Fin rM → ℤ_[ℓ]) →+ (Fin rN → ℤ_[ℓ]) :=
    { toFun := fun f k ↦ f (Fin.castLE hr_le k)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hprojFun : Function.Surjective projFun := fun g ↦ by
    classical
    refine ⟨fun j ↦ if hj : j.1 < rN then g ⟨j.1, hj⟩ else 0, ?_⟩
    funext k
    change (if hj : (Fin.castLE hr_le k).1 < rN then
      g ⟨(Fin.castLE hr_le k).1, hj⟩ else 0) = g k
    simp [k.isLt]
  let eFM := (Finsupp.linearEquivFunOnFinite ℤ_[ℓ] ℤ_[ℓ] (Fin rM)).toAddEquiv
  let eFN := (Finsupp.linearEquivFunOnFinite ℤ_[ℓ] ℤ_[ℓ] (Fin rN)).toAddEquiv
  let surjF : FM →+ FN :=
    eFN.symm.toAddMonoidHom.comp (projFun.comp eFM.toAddMonoidHom)
  have hsurjF : Function.Surjective surjF :=
    eFN.symm.surjective.comp (hprojFun.comp eFM.surjective)
  let prodSurj : FM × TM →+ FN × TN := surjF.prodMap surjT
  have hprodSurj : Function.Surjective prodSurj := hsurjF.prodMap hsurjT
  refine ⟨isoN.symm.toAddEquiv.toAddMonoidHom.comp (prodSurj.comp isoM.toAddEquiv.toAddMonoidHom),
    isoN.symm.surjective.comp (hprodSurj.comp isoM.surjective)⟩


private theorem ideal_map_of_comap {R₀ : Type u} {R : Type v} [CommRing R₀] [CommRing R]
    (eInt : R₀ ≃+* R) {I₀ : Ideal R₀} {I : Ideal R} (hI : I₀ = Ideal.comap eInt.toRingHom I) :
    I = Ideal.map eInt I₀ := by
  ext r
  rw [hI, Ideal.mem_map_iff_of_surjective _ eInt.surjective]
  refine ⟨fun hm ↦ ⟨eInt.symm r, ?_, eInt.apply_symm_apply r⟩, ?_⟩
  · change eInt (eInt.symm r) ∈ I
    rwa [eInt.apply_symm_apply]
  · rintro ⟨r₀, hr₀, rfl⟩
    exact hr₀

private theorem intValuation_ringEquiv_dedekind
    {R₀ : Type u} [CommRing R₀] [IsDedekindDomain R₀]
    (F₀ : Type u) [Field F₀] [Algebra R₀ F₀] [IsFractionRing R₀ F₀]
    {R : Type v} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (eInt : R₀ ≃+* R) {v₀ : HeightOneSpectrum R₀} {v : HeightOneSpectrum R}
    (hv : v₀.asIdeal = Ideal.comap eInt.toRingHom v.asIdeal) (r₀ : R₀) :
    v.intValuation (eInt r₀) = v₀.intValuation r₀ := by
  have halg : (IsFractionRing.ringEquivOfRingEquiv eInt : F₀ ≃+* F)
      (algebraMap R₀ F₀ r₀) = algebraMap R F (eInt r₀) := by
    simp
  have hval := valuation_ringEquivOfRingEquiv (K := F₀) (K' := F) eInt
    (ideal_map_of_comap eInt hv) (algebraMap R₀ F₀ r₀)
  rw [halg] at hval
  exact (v.valuation_of_algebraMap (K := F) (eInt r₀)).symm.trans
    (hval.trans (v₀.valuation_of_algebraMap (K := F₀) r₀))

private theorem units_hom_eq_of_dvr_generators {R₀ : Type u} [CommRing R₀] [IsDedekindDomain R₀]
    (F₀ : Type u) [Field F₀] [Algebra R₀ F₀] [IsFractionRing R₀ F₀]
    (v₀ : HeightOneSpectrum R₀) {ϖ₀ : R₀} (hϖ₀ : v₀.intValuation ϖ₀ = WithZero.exp (-1 : ℤ))
    (hϖ₀F : algebraMap R₀ F₀ ϖ₀ ≠ 0) {G : Type*} [CommGroup G] (g₁ g₂ : F₀ˣ →* G)
    (hu : ∀ {r₀ : R₀} (hr₀ : r₀ ∉ v₀.asIdeal),
      g₁ (Units.mk0 (algebraMap R₀ F₀ r₀)
        ((map_ne_zero_iff (algebraMap R₀ F₀) (IsFractionRing.injective R₀ F₀)).mpr
          fun h0 ↦ hr₀ (h0 ▸ v₀.asIdeal.zero_mem))) =
      g₂ (Units.mk0 (algebraMap R₀ F₀ r₀)
        ((map_ne_zero_iff (algebraMap R₀ F₀) (IsFractionRing.injective R₀ F₀)).mpr
          fun h0 ↦ hr₀ (h0 ▸ v₀.asIdeal.zero_mem))))
    (hp : g₁ (Units.mk0 (algebraMap R₀ F₀ ϖ₀) hϖ₀F) =
      g₂ (Units.mk0 (algebraMap R₀ F₀ ϖ₀) hϖ₀F))
    (b : F₀ˣ) : g₁ b = g₂ b := by
  obtain ⟨r₀, s₀, hr₀, hs₀, k, rfl⟩ := LocalTamePower.dvr_unit_decomp F₀ v₀ hϖ₀ hϖ₀F b
  rw [map_mul, map_mul, map_inv, map_zpow, map_mul, map_mul, map_inv, map_zpow,
    hu hr₀, hu hs₀, hp]

private theorem primeTameSymbol_map_opaque
    {R₀ : Type u} [CommRing R₀] [IsDedekindDomain R₀]
    (F₀ : Type u) [Field F₀] [Algebra R₀ F₀] [IsFractionRing R₀ F₀]
    {R : Type v} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (eInt : R₀ ≃+* R) (eF : F₀ ≃+* F)
    (v₀ : HeightOneSpectrum R₀) (v : HeightOneSpectrum R)
    (eQuot : (R₀ ⧸ v₀.asIdeal) ≃+* (R ⧸ v.asIdeal))
    (hv : v₀.asIdeal = Ideal.comap eInt.toRingHom v.asIdeal)
    (halg : ∀ r₀ : R₀, algebraMap R F (eInt r₀) = eF (algebraMap R₀ F₀ r₀))
    (hquot : ∀ r₀ : R₀, eQuot (Ideal.Quotient.mk v₀.asIdeal r₀) =
      Ideal.Quotient.mk v.asIdeal (eInt r₀))
    (hintVal : ∀ r₀ : R₀, v.intValuation (eInt r₀) = v₀.intValuation r₀)
    (c₀ d₀ : F₀ˣ) :
    primeTameSymbol R F v
        (Units.map eF.toRingHom.toMonoidHom c₀)
        (Units.map eF.toRingHom.toMonoidHom d₀) =
      Units.mapEquiv eQuot.toMulEquiv (primeTameSymbol R₀ F₀ v₀ c₀ d₀) := by
  let eRes : (R₀ ⧸ v₀.asIdeal)ˣ ≃* (R ⧸ v.asIdeal)ˣ := Units.mapEquiv eQuot.toMulEquiv
  have hnotMem : ∀ {r₀ : R₀}, r₀ ∉ v₀.asIdeal → eInt r₀ ∉ v.asIdeal := fun {r₀} hr₀ hm ↦
    hr₀ (hv ▸ hm)
  obtain ⟨ϖ₀, hϖ₀⟩ := v₀.intValuation_exists_uniformizer
  let ϖ : R := eInt ϖ₀
  have hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ) := (hintVal ϖ₀).trans hϖ₀
  have hϖ₀_ne0 : ϖ₀ ≠ 0 := fun h0 ↦
    WithZero.coe_ne_zero ((Valuation.map_zero v₀.intValuation ▸ h0 ▸ hϖ₀).symm)
  have hϖ₀F : algebraMap R₀ F₀ ϖ₀ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R₀ F₀) (IsFractionRing.injective R₀ F₀)).mpr hϖ₀_ne0
  have hϖF : algebraMap R F ϖ ≠ 0 := by
    rw [halg]
    exact (map_ne_zero_iff eF eF.injective).mpr hϖ₀F
  let π₀ : F₀ˣ := Units.mk0 (algebraMap R₀ F₀ ϖ₀) hϖ₀F
  let π : Fˣ := Units.mk0 (algebraMap R F ϖ) hϖF
  have hmap_π : Units.map eF.toRingHom.toMonoidHom π₀ = π := Units.ext (halg ϖ₀).symm
  have hmk0_ne : ∀ {r₀ : R₀}, r₀ ∉ v₀.asIdeal → algebraMap R₀ F₀ r₀ ≠ 0 := fun hr₀ ↦
    (map_ne_zero_iff (algebraMap R₀ F₀) (IsFractionRing.injective R₀ F₀)).mpr
      fun h0 ↦ hr₀ (h0 ▸ v₀.asIdeal.zero_mem)
  have hmk0_neF : ∀ {r : R}, r ∉ v.asIdeal → algebraMap R F r ≠ 0 := fun hr ↦
    (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr
      fun h0 ↦ hr (h0 ▸ v.asIdeal.zero_mem)
  have hmap_u : ∀ {r₀ : R₀} (hr₀ : r₀ ∉ v₀.asIdeal),
      Units.map eF.toRingHom.toMonoidHom (Units.mk0 (algebraMap R₀ F₀ r₀) (hmk0_ne hr₀)) =
        Units.mk0 (algebraMap R F (eInt r₀)) (hmk0_neF (hnotMem hr₀)) :=
    fun {r₀} _ ↦ Units.ext (halg r₀).symm
  have heRes_unit : ∀ {r₀ : R₀} (hr₀ : r₀ ∉ v₀.asIdeal),
      eRes (residueUnitOfNotMem R₀ v₀ hr₀) = residueUnitOfNotMem R v (hnotMem hr₀) :=
    fun {r₀} hr₀ ↦ Units.ext <| by
      change eQuot ((residueUnitOfNotMem R₀ v₀ hr₀ : (R₀ ⧸ v₀.asIdeal)ˣ) : _) = _
      rw [coe_residueUnitOfNotMem, coe_residueUnitOfNotMem]
      exact hquot r₀
  let fL_right : F₀ˣ → (F₀ˣ →* (R ⧸ v.asIdeal)ˣ) := fun a ↦
    { toFun := fun b ↦ primeTameSymbol R F v
        (Units.map eF.toRingHom.toMonoidHom a) (Units.map eF.toRingHom.toMonoidHom b)
      map_one' := by rw [map_one, primeTameSymbol_one_right]
      map_mul' := fun b₁ b₂ ↦ by rw [map_mul, primeTameSymbol_mul_right] }
  let fR_right : F₀ˣ → (F₀ˣ →* (R ⧸ v.asIdeal)ˣ) := fun a ↦
    { toFun := fun b ↦ eRes (primeTameSymbol R₀ F₀ v₀ a b)
      map_one' := by rw [primeTameSymbol_one_right, map_one]
      map_mul' := fun b₁ b₂ ↦ by rw [primeTameSymbol_mul_right, map_mul] }
  have hu_all : ∀ {r₀ : R₀} (hr₀ : r₀ ∉ v₀.asIdeal) (b : F₀ˣ),
      fL_right (Units.mk0 (algebraMap R₀ F₀ r₀) (hmk0_ne hr₀)) b =
        fR_right (Units.mk0 (algebraMap R₀ F₀ r₀) (hmk0_ne hr₀)) b := fun {r₀} hr₀ ↦
    units_hom_eq_of_dvr_generators F₀ v₀ hϖ₀ hϖ₀F _ _
      (fun {s₀} hs₀ ↦ by
        change primeTameSymbol R F v _ _ = eRes (primeTameSymbol R₀ F₀ v₀ _ _)
        rw [hmap_u hr₀, hmap_u hs₀,
          primeTameSymbol_of_notMem R F v (hnotMem hr₀) (hnotMem hs₀),
          primeTameSymbol_of_notMem R₀ F₀ v₀ hr₀ hs₀, map_one])
      (by
        change primeTameSymbol R F v _ _ = eRes (primeTameSymbol R₀ F₀ v₀ _ _)
        rw [hmap_u hr₀, hmap_π,
          primeTameSymbol_notMem_uniformizer R F v (hnotMem hr₀) hϖ _ hϖF,
          primeTameSymbol_notMem_uniformizer R₀ F₀ v₀ hr₀ hϖ₀ _ hϖ₀F, heRes_unit hr₀])
  have hp_all : ∀ b : F₀ˣ, fL_right π₀ b = fR_right π₀ b :=
    units_hom_eq_of_dvr_generators F₀ v₀ hϖ₀ hϖ₀F _ _
      (fun {s₀} hs₀ ↦ by
        change primeTameSymbol R F v _ _ = eRes (primeTameSymbol R₀ F₀ v₀ _ _)
        rw [hmap_π, hmap_u hs₀,
          primeTameSymbol_uniformizer_notMem R F v hϖ (hnotMem hs₀) hϖF _,
          primeTameSymbol_uniformizer_notMem R₀ F₀ v₀ hϖ₀ hs₀ hϖ₀F _,
          map_inv, heRes_unit hs₀])
      (by
        change primeTameSymbol R F v _ _ = eRes (primeTameSymbol R₀ F₀ v₀ _ _)
        rw [hmap_π, primeTameSymbol_uniformizer_self R F v hϖ hϖF,
          primeTameSymbol_uniformizer_self R₀ F₀ v₀ hϖ₀ hϖ₀F]
        apply Units.ext
        change (-1 : R ⧸ v.asIdeal) = eQuot (-1 : R₀ ⧸ v₀.asIdeal)
        rw [map_neg, map_one])
  let fL_left : F₀ˣ →* (R ⧸ v.asIdeal)ˣ :=
    { toFun := fun a ↦ fL_right a d₀
      map_one' := by
        change primeTameSymbol R F v (Units.map _ 1) _ = 1
        rw [map_one, primeTameSymbol_one_left]
      map_mul' := fun a₁ a₂ ↦ by
        change primeTameSymbol R F v (Units.map _ (a₁ * a₂)) _ = _
        rw [map_mul, primeTameSymbol_mul_left]
        rfl }
  let fR_left : F₀ˣ →* (R ⧸ v.asIdeal)ˣ :=
    { toFun := fun a ↦ fR_right a d₀
      map_one' := by
        change eRes (primeTameSymbol R₀ F₀ v₀ 1 d₀) = 1
        rw [primeTameSymbol_one_left, map_one]
      map_mul' := fun a₁ a₂ ↦ by
        change eRes (primeTameSymbol R₀ F₀ v₀ (a₁ * a₂) d₀) = _
        rw [primeTameSymbol_mul_left, map_mul]
        rfl }
  exact units_hom_eq_of_dvr_generators F₀ v₀ hϖ₀ hϖ₀F fL_left fR_left
    (fun {r₀} hr₀ ↦ hu_all hr₀ d₀) (hp_all d₀) c₀

private theorem mapK2_milnorSym {F₀ : Type u} {F : Type v} [Field F₀] [Field F]
    (φ : F₀ →+* F) (c₀ d₀ : F₀ˣ) :
    MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map φ)
        (Additive.ofMul (Algebra.KTheory.milnorSym c₀ d₀)) =
      Additive.ofMul (Algebra.KTheory.milnorSym
        (Units.map φ.toMonoidHom c₀) (Units.map φ.toMonoidHom d₀)) := by
  apply (algebraicK2FieldAddEquivMilnor F).injective
  rw [algebraicK2FieldAddEquivMilnor_map, algebraicK2FieldAddEquivMilnor_milnorSym,
    algebraicK2FieldAddEquivMilnor_milnorSym,
    SteinbergSymbolBridge.milnorKTwoMap_milnorSymbolTwo]
  rfl

private def algebraicK2TameKernelMapOfRingEquiv {F₀ : Type u} {F : Type v}
    [Field F₀] [NumberField F₀] [Field F] [NumberField F] (eF : F₀ ≃+* F) :
    algebraicK2TameKernel (𝓞 F₀) F₀ →+ algebraicK2TameKernel (𝓞 F) F where
  toFun z := ⟨MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map eF.toRingHom) z.1, by
    rw [mem_algebraicK2TameKernel_iff]
    intro v
    let eInt : 𝓞 F₀ ≃+* 𝓞 F := RingOfIntegers.mapRingEquiv eF
    let v₀ := Iwasawa.comapPlaceOfRingEquiv eF v
    let eQuot := Ideal.quotientEquiv v₀.asIdeal v.asIdeal eInt (ideal_map_of_comap eInt rfl)
    let eRes : Additive (𝓞 F₀ ⧸ v₀.asIdeal)ˣ ≃+ Additive (𝓞 F ⧸ v.asIdeal)ˣ :=
      (Units.mapEquiv eQuot.toMulEquiv).toAdditive
    have hcomm : (algebraicK2LocalTameHom (𝓞 F) F v).comp
        (MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map eF.toRingHom)) =
        eRes.toAddMonoidHom.comp (algebraicK2LocalTameHom (𝓞 F₀) F₀ v₀) :=
      additiveAlgebraicK2_hom_ext fun c₀ d₀ ↦ Additive.toMul.injective <| by
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, mapK2_milnorSym,
          LocalTamePower.local_tame_milnor,
          AddEquiv.coe_toAddMonoidHom]
        change _ = Units.mapEquiv eQuot.toMulEquiv (algebraicK2LocalTameHom (𝓞 F₀) F₀ v₀ _).toMul
        rw [LocalTamePower.local_tame_milnor]
        exact primeTameSymbol_map_opaque F₀ F eInt eF v₀ v eQuot rfl (fun _ ↦ rfl)
          (fun _ ↦ rfl) (intValuation_ringEquiv_dedekind F₀ F eInt rfl) c₀ d₀
    have hz₀ : algebraicK2LocalTameHom (𝓞 F₀) F₀ v₀ z.1 = 0 :=
      (mem_algebraicK2TameKernel_iff.mp z.2) v₀
    have hv := DFunLike.congr_fun hcomm z.1
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hz₀, map_zero] at hv
    exact hv⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

private def algebraicK2TameKernelEquivOfRingEquiv {F₀ : Type u} {F : Type v}
    [Field F₀] [NumberField F₀] [Field F] [NumberField F] (eF : F₀ ≃+* F) :
    algebraicK2TameKernel (𝓞 F₀) F₀ ≃+ algebraicK2TameKernel (𝓞 F) F :=
  AddMonoidHom.toAddEquiv
    (algebraicK2TameKernelMapOfRingEquiv eF)
    (algebraicK2TameKernelMapOfRingEquiv eF.symm)
    (AddMonoidHom.ext fun z ↦ Subtype.ext <| by
      have hid : (MonoidHom.toAdditive (AlgebraicK2.map eF.symm.toRingHom)).comp
          (MonoidHom.toAdditive (AlgebraicK2.map eF.toRingHom)) = AddMonoidHom.id _ :=
        additiveAlgebraicK2_hom_ext fun a b ↦ by
          rw [AddMonoidHom.comp_apply, mapK2_milnorSym, mapK2_milnorSym, AddMonoidHom.id_apply]
          have ha : Units.map eF.symm.toRingHom.toMonoidHom
              (Units.map eF.toRingHom.toMonoidHom a) = a :=
            Units.ext (eF.symm_apply_apply a.1)
          have hb : Units.map eF.symm.toRingHom.toMonoidHom
              (Units.map eF.toRingHom.toMonoidHom b) = b :=
            Units.ext (eF.symm_apply_apply b.1)
          rw [ha, hb]
      exact DFunLike.congr_fun hid z.1)
    (AddMonoidHom.ext fun z ↦ Subtype.ext <| by
      have hid : (MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map eF.toRingHom)).comp
          (MonoidHom.toAdditive (AlgebraicK2.map eF.symm.toRingHom)) = AddMonoidHom.id _ :=
        additiveAlgebraicK2_hom_ext fun a b ↦ by
          rw [AddMonoidHom.comp_apply, mapK2_milnorSym, mapK2_milnorSym, AddMonoidHom.id_apply]
          have ha : Units.map eF.toRingHom.toMonoidHom
              (Units.map eF.symm.toRingHom.toMonoidHom a) = a :=
            Units.ext (eF.apply_symm_apply a.1)
          have hb : Units.map eF.toRingHom.toMonoidHom
              (Units.map eF.symm.toRingHom.toMonoidHom b) = b :=
            Units.ext (eF.apply_symm_apply b.1)
          rw [ha, hb]
      exact DFunLike.congr_fun hid z.1)

private def padicTwistValEquiv {ℓ : ℕ} [Fact ℓ.Prime]
    {G₁ : Type*} [Group G₁] [TopologicalSpace G₁]
    {G₂ : Type*} [Group G₂] [TopologicalSpace G₂]
    (χ₁ : G₁ →ₜ* ℤ_[ℓ]ˣ) (r₁ : ℤ) (χ₂ : G₂ →ₜ* ℤ_[ℓ]ˣ) (r₂ : ℤ) :
    Iwasawa.PadicTateTwist χ₁ r₁ ≃+ Iwasawa.PadicTateTwist χ₂ r₂ where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem padicTwistValEquiv_val {ℓ : ℕ} [Fact ℓ.Prime]
    {G₁ : Type*} [Group G₁] [TopologicalSpace G₁]
    {G₂ : Type*} [Group G₂] [TopologicalSpace G₂]
    (χ₁ : G₁ →ₜ* ℤ_[ℓ]ˣ) (r₁ : ℤ) (χ₂ : G₂ →ₜ* ℤ_[ℓ]ˣ) (r₂ : ℤ)
    (x : Iwasawa.PadicTateTwist χ₁ r₁) :
    (padicTwistValEquiv χ₁ r₁ χ₂ r₂ x).val = x.val := rfl

private theorem exists_shrink_tame_and_minLocus
    (F : Type u) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀),
      Nonempty (algebraicK2TameKernel (𝓞 F₀) F₀ ≃+ algebraicK2TameKernel (𝓞 F) F) ∧
      Nonempty (MinLocusPadicH2 F₀ ℓ 2 ≃+
        MinLocusPadicH2 F ℓ 2) := by
  obtain ⟨F₀, instF, instNF, eF, -, S₀, hS₀ℓ, eG, -, hS_bwd, -, -, hχ_eq⟩ :=
    Iwasawa.exists_shrink_unramifiedOutsideEquiv F (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl
  have hS₀_eq : S₀ = Iwasawa.primesAboveSet F₀ ℓ := by
    ext v₀
    rw [hS_bwd v₀, Iwasawa.mem_primesAboveSet_iff, Iwasawa.mem_primesAboveSet_iff]
    change (RingOfIntegers.mapRingEquiv eF.symm) (ℓ : 𝓞 F) ∈ v₀.asIdeal ↔
      (ℓ : 𝓞 F₀) ∈ v₀.asIdeal
    rw [map_natCast]
  subst hS₀_eq
  let χ₀ :=
    Iwasawa.unramifiedOutsideCyclotomicChar ℓ F₀ (Iwasawa.primesAboveSet F₀ ℓ) Set.Subset.rfl
  let χ := Iwasawa.unramifiedOutsideCyclotomicChar ℓ F (Iwasawa.primesAboveSet F ℓ) Set.Subset.rfl
  let eCoeff : Iwasawa.PadicTateTwist χ₀ 2 ≃+ Iwasawa.PadicTateTwist χ 2 :=
    padicTwistValEquiv χ₀ 2 χ 2
  have hcont : Continuous eCoeff :=
    (Iwasawa.PadicTateTwist.isInducing_val χ 2).continuous_iff.mpr
      (Iwasawa.PadicTateTwist.isInducing_val χ₀ 2).continuous
  have hcont_symm : Continuous eCoeff.symm :=
    (Iwasawa.PadicTateTwist.isInducing_val χ₀ 2).continuous_iff.mpr
      (Iwasawa.PadicTateTwist.isInducing_val χ 2).continuous
  let eH2 : MinLocusPadicH2 F₀ ℓ 2 ≃+
      MinLocusPadicH2 F ℓ 2 :=
    explicitMap2Equiv _ (Iwasawa.PadicTateTwist χ₀ 2) _ (Iwasawa.PadicTateTwist χ 2)
      eG.symm eCoeff hcont hcont_symm (fun g x ↦ Iwasawa.PadicTateTwist.ext <| by
        change (eG.symm g • x).val = (g • eCoeff x).val
        have hev : (eCoeff x).val = x.val := padicTwistValEquiv_val χ₀ 2 χ 2 x
        rw [Iwasawa.PadicTateTwist.val_smul, Iwasawa.PadicTateTwist.val_smul, hev]
        have hχg : χ g = χ₀ (eG.symm g) :=
          (congrArg χ (eG.apply_symm_apply g).symm).trans (hχ_eq (eG.symm g))
        rw [hχg])
  exact ⟨F₀, instF, instNF, ⟨algebraicK2TameKernelEquivOfRingEquiv eF⟩, ⟨eH2⟩⟩

private theorem algebraicK2TameKernelEquivOfRingEquiv_apply {F₀ : Type u} {F : Type v}
    [Field F₀] [NumberField F₀] [Field F] [NumberField F] (eF : F₀ ≃+* F)
    (z : algebraicK2TameKernel (𝓞 F₀) F₀) :
    algebraicK2TameKernelEquivOfRingEquiv eF z =
      algebraicK2TameKernelMapOfRingEquiv eF z := rfl

private def padicTwistEquivLine {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    H2 G (Iwasawa.PadicTateTwist χ r) ≃+ H2 G (Iwasawa.CyclotomicTwist.PadicTateLine χ r) :=
  let e : Iwasawa.PadicTateTwist χ r ≃+ Iwasawa.CyclotomicTwist.PadicTateLine χ r :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  explicitCoeff2Equiv G (Iwasawa.PadicTateTwist χ r) e
    ((Iwasawa.CyclotomicTwist.PadicTateLine.isInducing_val χ r).continuous_iff.mpr
      (Iwasawa.PadicTateTwist.isInducing_val χ r).continuous)
    ((Iwasawa.PadicTateTwist.isInducing_val χ r).continuous_iff.mpr
      (Iwasawa.CyclotomicTwist.PadicTateLine.isInducing_val χ r).continuous)
    (fun g x ↦ Iwasawa.CyclotomicTwist.PadicTateLine.ext <| by simp [e])

private theorem padicLineH2LevelProj_twistEquiv {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (y : H2 G (Iwasawa.PadicTateTwist χ r)) :
    Iwasawa.ProjectiveLimitComparison.padicLineH2LevelProj χ r n
        (padicTwistEquivLine χ r y) =
      cohomModProj χ r n y := by
  refine QuotientAddGroup.induction_on y fun c ↦ ?_
  let e : Iwasawa.PadicTateTwist χ r ≃+ Iwasawa.CyclotomicTwist.PadicTateLine χ r :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let f_eqv : Iwasawa.PadicTateTwist χ r →+[G] Iwasawa.CyclotomicTwist.PadicTateLine χ r :=
    { e.toAddMonoidHom with
      map_smul' := fun g x ↦ Iwasawa.CyclotomicTwist.PadicTateLine.ext <| by simp [e] }
  have hf_cont : Continuous f_eqv :=
    (Iwasawa.CyclotomicTwist.PadicTateLine.isInducing_val χ r).continuous_iff.mpr
      (Iwasawa.PadicTateTwist.isInducing_val χ r).continuous
  have h1 : padicTwistEquivLine χ r (c : H2 G _) =
      explicitCoeff2 G (Iwasawa.PadicTateTwist χ r) f_eqv hf_cont (c : H2 G _) :=
    explicitCoeff2Equiv_apply G (Iwasawa.PadicTateTwist χ r) e hf_cont _ _ (c : H2 G _)
  have h2 := explicitCoeff2_mk G (Iwasawa.PadicTateTwist χ r) f_eqv hf_cont c
  let c₁ := cocyclesMap2 G (Iwasawa.PadicTateTwist χ r) G
    (Iwasawa.CyclotomicTwist.PadicTateLine χ r) (ContinuousMonoidHom.id G) f_eqv.toAddMonoidHom
    hf_cont (fun g m ↦ f_eqv.map_smul g m) c
  obtain ⟨c', hc'_eq, hc'_val⟩ :=
    Iwasawa.ProjectiveLimitComparison.exists_rep_padicLineH2LevelProj_mk χ r n c₁
  have h3 := explicitCoeff2_mk G (Iwasawa.PadicTateTwist χ r) (padicTwistProj χ r n)
    (continuous_padicTwistProj χ r n) c
  have hc₁_val : ∀ g h : G,
      Iwasawa.CyclotomicTwist.padicProjModPow χ r n (c₁.1 (g, h)) =
        padicTwistProj χ r n (c.1 (g, h)) := fun g h ↦ by
    have hm1 := cocyclesMap2_apply G (Iwasawa.PadicTateTwist χ r) G
      (Iwasawa.CyclotomicTwist.PadicTateLine χ r) (ContinuousMonoidHom.id G) f_eqv.toAddMonoidHom
      hf_cont (fun g₀ m ↦ f_eqv.map_smul g₀ m) c g h
    exact (congrArg (Iwasawa.CyclotomicTwist.padicProjModPow χ r n) hm1).trans rfl
  have hc'_eq2 : c' = cocyclesMap2 G (Iwasawa.PadicTateTwist χ r) G
      (Iwasawa.CyclotomicTwist.ModPowTateTwist χ r n) (ContinuousMonoidHom.id G)
      (padicTwistProj χ r n).toAddMonoidHom (continuous_padicTwistProj χ r n)
      (fun g m ↦ (padicTwistProj χ r n).map_smul g m) c :=
    Subtype.ext (funext fun ⟨g, h⟩ ↦
      (hc'_val g h).trans ((hc₁_val g h).trans
        (cocyclesMap2_apply G (Iwasawa.PadicTateTwist χ r) G
          (Iwasawa.CyclotomicTwist.ModPowTateTwist χ r n) (ContinuousMonoidHom.id G)
          (padicTwistProj χ r n).toAddMonoidHom (continuous_padicTwistProj χ r n)
          (fun g₀ m ↦ (padicTwistProj χ r n).map_smul g₀ m) c g h).symm))
  exact (congrArg (Iwasawa.ProjectiveLimitComparison.padicLineH2LevelProj χ r n)
    (h1.trans h2)).trans (hc'_eq.trans ((congrArg QuotientAddGroup.mk hc'_eq2).trans h3.symm))

private theorem eq_zero_of_forall_cohomModProj_eq_zero {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hbij : Function.Bijective (Iwasawa.ProjectiveLimitComparison.padicLineH2ToProjLim χ r))
    {d : H2 G (Iwasawa.PadicTateTwist χ r)}
    (hmod : ∀ n : ℕ, cohomModProj χ r n d = 0) : d = 0 := by
  apply (padicTwistEquivLine χ r).injective
  apply hbij.1
  rw [map_zero, map_zero]
  refine Iwasawa.ChernTwistDescent.ProjLim.ext fun n ↦ ?_
  change Iwasawa.ProjectiveLimitComparison.padicLineH2LevelProj χ r n
    (padicTwistEquivLine χ r d) = 0
  rw [padicLineH2LevelProj_twistEquiv]
  exact hmod n

private theorem padicCast_smul_cohom_eq {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (y : H2 G (Iwasawa.PadicTateTwist χ r)) :
    ∀ m : ℕ, (m : ℤ_[ℓ]) • y = m • y
  | 0 => by
      let instMod := instModuleCohomPadicTwist χ r
      exact (congrArg (· • y) Nat.cast_zero).trans
        ((instMod.zero_smul y).trans (zero_nsmul y).symm)
  | m + 1 => by
      let instMod := instModuleCohomPadicTwist χ r
      calc ((m + 1 : ℕ) : ℤ_[ℓ]) • y
          = ((m : ℤ_[ℓ]) + 1) • y := congrArg (· • y) (Nat.cast_succ m)
        _ = (m : ℤ_[ℓ]) • y + (1 : ℤ_[ℓ]) • y := instMod.add_smul (m : ℤ_[ℓ]) 1 y
        _ = m • y + y :=
            congrArg₂ (· + ·) (padicCast_smul_cohom_eq χ r y m) (instMod.one_smul y)
        _ = (m + 1) • y := (succ_nsmul y m).symm

private def padicLinearOfAddMonoidHom {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hbij : Function.Bijective (Iwasawa.ProjectiveLimitComparison.padicLineH2ToProjLim χ r))
    {M₁ : Type*} [AddCommGroup M₁] [Module ℤ_[ℓ] M₁]
    (f : M₁ →+ H2 G (Iwasawa.PadicTateTwist χ r)) :
    M₁ →ₗ[ℤ_[ℓ]] H2 G (Iwasawa.PadicTateTwist χ r) :=
  let instMod := instModuleCohomPadicTwist χ r
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun a x ↦ by
      rw [RingHom.id_apply]
      let d : H2 G (Iwasawa.PadicTateTwist χ r) := f (a • x) - a • f x
      suffices hd0 : d = 0 from sub_eq_zero.mp hd0
      refine eq_zero_of_forall_cohomModProj_eq_zero χ r hbij fun n ↦ ?_
      have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
      let k : ℕ := (PadicInt.toZModPow n a).val
      have hmod_eq : PadicInt.toZModPow n (k : ℤ_[ℓ]) = PadicInt.toZModPow n a := by
        dsimp only [k]
        rw [map_natCast, ZMod.natCast_val, ZMod.cast_id', id_eq]
      obtain ⟨b, hb⟩ := (PadicInt.toZModPow_eq_iff_dvd_sub n).mp hmod_eq
      have ha_eq : a = (k : ℤ_[ℓ]) + ((ℓ ^ n : ℕ) : ℤ_[ℓ]) * b := by
        rw [Nat.cast_pow]
        linear_combination hb
      have hax : a • x = k • x + (ℓ ^ n) • (b • x) := by
        rw [ha_eq, add_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      have hafx : a • f x = k • f x + (ℓ ^ n) • (b • f x) :=
        (congrArg (· • f x) ha_eq).trans
          ((instMod.add_smul (k : ℤ_[ℓ]) (((ℓ ^ n : ℕ) : ℤ_[ℓ]) * b) (f x)).trans
            (congrArg₂ (· + ·) (padicCast_smul_cohom_eq χ r (f x) k)
              ((instMod.mul_smul ((ℓ ^ n : ℕ) : ℤ_[ℓ]) b (f x)).trans
                (padicCast_smul_cohom_eq χ r (b • f x) (ℓ ^ n)))))
      have hd_pow : d = (ℓ ^ n) • (f (b • x) - b • f x) := by
        dsimp only [d]
        rw [hax, hafx, map_add, map_nsmul, map_nsmul, nsmul_sub]
        abel
      rw [hd_pow, map_nsmul]
      refine QuotientAddGroup.induction_on (cohomModProj χ r n (f (b • x) - b • f x)) fun cz ↦ ?_
      rw [← QuotientAddGroup.mk_nsmul]
      have hcz0 : (ℓ ^ n) • cz = 0 := Subtype.ext (funext fun q ↦ by
        apply Iwasawa.CyclotomicTwist.ModPowTateTwist.ext
        change ((ℓ ^ n) • (cz.1 q).val) = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
      rw [hcz0, QuotientAddGroup.mk_zero] }


private theorem padicLinearOfAddMonoidHom_apply {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hbij : Function.Bijective (Iwasawa.ProjectiveLimitComparison.padicLineH2ToProjLim χ r))
    {M₁ : Type*} [AddCommGroup M₁] [Module ℤ_[ℓ] M₁]
    (f : M₁ →+ H2 G (Iwasawa.PadicTateTwist χ r)) (x : M₁) :
    padicLinearOfAddMonoidHom χ r hbij f x = f x := rfl

private theorem exists_stame_lift_mod_ell
    (F₀ : Type) [Field F₀] [NumberField F₀] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S_star : Finset (HeightOneSpectrum (𝓞 F₀)))
    (hBoundary : Function.Surjective (algebraicK2STameBoundary (𝓞 F₀) F₀
      (S_star : Set (HeightOneSpectrum (𝓞 F₀)))))
    (hS_div : primeDivisorsSet F₀ ℓ ⊆ (S_star : Set (HeightOneSpectrum (𝓞 F₀))))
    (hm1F : IsUnit ((ℓ ^ 1 : ℕ) : F₀))
    (y_mod : H2 Gal(↥(sSup (unramifiedGenSet F₀ (S_star : Set (HeightOneSpectrum (𝓞 F₀)))))/F₀)
      (Iwasawa.CyclotomicTwist.ModPowTateTwist (sSupCyclotomicChar ℓ F₀ _ hS_div) 2 1)) :
    ∃ z : algebraicK2STameKernel (𝓞 F₀) F₀ (S_star : Set (HeightOneSpectrum (𝓞 F₀))),
      algebraicK2GaloisSymbolUnmod F₀ (ℓ ^ 1) hm1F z.1 =
        Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀
          (S_star : Set (HeightOneSpectrum (𝓞 F₀))) hS_div 1 y_mod := by
  classical
  let S : Set (HeightOneSpectrum (𝓞 F₀)) := (S_star : Set (HeightOneSpectrum (𝓞 F₀)))
  let y₁ := Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀ S hS_div 1 y_mod
  have hl_ne : ℓ ≠ 0 := hℓ.out.ne_zero
  obtain ⟨q, hq_sym⟩ := (surjective_algebraicK2ModGaloisSymbol_oddPrimePow F₀ hℓ2 1 hm1F).1 y₁
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hx_sym : algebraicK2GaloisSymbolUnmod F₀ (ℓ ^ 1) hm1F x = y₁ := by
    rwa [algebraicK2ModGaloisSymbol_mk] at hq_sym
  have hdiv_all : ∀ w : {v : HeightOneSpectrum (𝓞 F₀) // v ∉ S},
      ∃ rw : Additive (𝓞 F₀ ⧸ w.1.asIdeal)ˣ,
        algebraicK2LocalTameHom (𝓞 F₀) F₀ w.1 x = ℓ • rw := fun w ↦ by
    have _ : w.1.asIdeal.IsMaximal := w.1.isMaximal
    let _ : Field (𝓞 F₀ ⧸ w.1.asIdeal) := Ideal.Quotient.field w.1.asIdeal
    have _ : Finite (𝓞 F₀ ⧸ w.1.asIdeal) :=
      MinkowskiReduction.finite_quotient_asIdeal F₀ w.1
    by_cases hdvd : ℓ ^ 1 ∣ Nat.card (𝓞 F₀ ⧸ w.1.asIdeal)ˣ
    · have hmem := LocalTamePower.local_tame_pow F₀ hℓ2 hS_div w.2 le_rfl hdvd hm1F x y_mod hx_sym
      obtain ⟨u, hu⟩ := (TauCeti.mem_powerSubgroup_iff (ℓ ^ 1)).mp hmem
      rw [pow_one] at hu
      refine ⟨Additive.ofMul u, Additive.toMul.injective ?_⟩
      rw [toMul_nsmul, toMul_ofMul]
      exact hu.symm
    · rw [pow_one] at hdvd
      have hcop : Nat.Coprime ℓ (Nat.card (𝓞 F₀ ⧸ w.1.asIdeal)ˣ) :=
        hℓ.out.coprime_iff_not_dvd.mpr hdvd
      let Nw := Nat.card (𝓞 F₀ ⧸ w.1.asIdeal)ˣ
      let u0 := (algebraicK2LocalTameHom (𝓞 F₀) F₀ w.1 x).toMul
      let _ : Fintype (𝓞 F₀ ⧸ w.1.asIdeal)ˣ := Fintype.ofFinite (𝓞 F₀ ⧸ w.1.asIdeal)ˣ
      have hu0_Nw : u0 ^ (Nw : ℤ) = 1 :=
        (zpow_natCast u0 Nw).trans
          ((congrArg (u0 ^ ·) (Nat.card_eq_fintype_card (α := (𝓞 F₀ ⧸ w.1.asIdeal)ˣ))).trans
            pow_card_eq_one)
      have hbez := Nat.gcd_eq_gcd_ab ℓ Nw
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      have hu0_eq : (u0 ^ Nat.gcdA ℓ Nw) ^ ℓ = u0 := by
        calc
          (u0 ^ Nat.gcdA ℓ Nw) ^ ℓ = u0 ^ (Nat.gcdA ℓ Nw * (ℓ : ℤ)) :=
            (zpow_natCast (u0 ^ Nat.gcdA ℓ Nw) ℓ).symm.trans
              (zpow_mul u0 (Nat.gcdA ℓ Nw) (ℓ : ℤ)).symm
          _ = u0 ^ ((ℓ : ℤ) * Nat.gcdA ℓ Nw + (Nw : ℤ) * Nat.gcdB ℓ Nw) := by
            rw [mul_comm (Nat.gcdA ℓ Nw), zpow_add, zpow_mul u0 (Nw : ℤ) (Nat.gcdB ℓ Nw),
              hu0_Nw, one_zpow, mul_one]
          _ = u0 := by rw [← hbez, zpow_one]
      refine ⟨Additive.ofMul (u0 ^ Nat.gcdA ℓ Nw), Additive.toMul.injective ?_⟩
      rw [toMul_nsmul, toMul_ofMul]
      exact hu0_eq.symm
  choose rFun hrFun using hdiv_all
  let dSx := algebraicK2STameBoundary (𝓞 F₀) F₀ S x
  let rSum : ⨁ w : {v : HeightOneSpectrum (𝓞 F₀) // v ∉ S}, Additive (𝓞 F₀ ⧸ w.1.asIdeal)ˣ :=
    ∑ w ∈ dSx.support,
      DirectSum.of (fun w : {v : HeightOneSpectrum (𝓞 F₀) // v ∉ S} ↦
        Additive (𝓞 F₀ ⧸ w.1.asIdeal)ˣ) w (rFun w)
  have hrSum_mul : ℓ • rSum = dSx := by
    refine DirectSum.ext fun w ↦ ?_
    change DFinsupp.evalAddMonoidHom w (ℓ • rSum) = dSx w
    rw [map_nsmul]
    dsimp only [rSum]
    rw [map_sum]
    have hsum : ∑ x₀ ∈ dSx.support,
        DFinsupp.evalAddMonoidHom w
          (DirectSum.of (fun u : {v : HeightOneSpectrum (𝓞 F₀) // v ∉ S} ↦
            Additive (𝓞 F₀ ⧸ u.1.asIdeal)ˣ) x₀ (rFun x₀)) =
        if w ∈ dSx.support then rFun w else 0 := by
      split_ifs with hw
      · refine (Finset.sum_eq_single w (fun w' _ hne ↦ ?_)
          (fun hnot ↦ False.elim (hnot hw))).trans ?_
        · change (DirectSum.of (fun u : {v : HeightOneSpectrum (𝓞 F₀) // v ∉ S} ↦
            Additive (𝓞 F₀ ⧸ u.1.asIdeal)ˣ) w' (rFun w')) w = 0
          exact DirectSum.of_eq_of_ne
            (β := fun u : {v : HeightOneSpectrum (𝓞 F₀) // v ∉ S} ↦
              Additive (𝓞 F₀ ⧸ u.1.asIdeal)ˣ) w' w (rFun w') hne.symm
        · change (DirectSum.of (fun u : {v : HeightOneSpectrum (𝓞 F₀) // v ∉ S} ↦
            Additive (𝓞 F₀ ⧸ u.1.asIdeal)ˣ) w (rFun w)) w = rFun w
          exact DirectSum.of_eq_same
            (β := fun u : {v : HeightOneSpectrum (𝓞 F₀) // v ∉ S} ↦
              Additive (𝓞 F₀ ⧸ u.1.asIdeal)ˣ) w (rFun w)
      · refine Finset.sum_eq_zero fun w' hw' ↦ ?_
        change (DirectSum.of (fun u : {v : HeightOneSpectrum (𝓞 F₀) // v ∉ S} ↦
          Additive (𝓞 F₀ ⧸ u.1.asIdeal)ˣ) w' (rFun w')) w = 0
        exact DirectSum.of_eq_of_ne
          (β := fun u : {v : HeightOneSpectrum (𝓞 F₀) // v ∉ S} ↦
            Additive (𝓞 F₀ ⧸ u.1.asIdeal)ˣ) w' w (rFun w')
          (fun h ↦ hw (h ▸ hw'))
    rw [hsum]
    split_ifs with hw
    · rw [← hrFun w]
      exact (algebraicK2STameBoundary_apply (𝓞 F₀) F₀ S x w).symm
    · rw [smul_zero, DFinsupp.notMem_support_iff.mp hw]
  obtain ⟨x', hx'⟩ := hBoundary rSum
  let z₀ : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F₀) := x - ℓ • x'
  have hz₀_mem : z₀ ∈ algebraicK2STameKernel (𝓞 F₀) F₀ S := by
    rw [mem_algebraicK2STameKernel_iff]
    intro v hv
    have hd : algebraicK2STameBoundary (𝓞 F₀) F₀ S z₀ = 0 := by
      dsimp only [z₀]
      rw [map_sub, map_nsmul, hx', hrSum_mul]
      exact sub_self dSx
    have hv0 := DFunLike.congr_fun hd ⟨v, hv⟩
    rwa [algebraicK2STameBoundary_apply, DirectSum.zero_apply] at hv0
  refine ⟨⟨z₀, hz₀_mem⟩, ?_⟩
  dsimp only [z₀]
  rw [map_sub, map_nsmul, hx_sym]
  have hℓ_kill : ℓ • algebraicK2GaloisSymbolUnmod F₀ (ℓ ^ 1) hm1F x' = 0 := by
    let _ := Iwasawa.ProjectiveGaloisSymbol.instAddCommGroupKummerTensorSquare F₀ (ℓ ^ 1)
    let _ := Iwasawa.ProjectiveGaloisSymbol.instModuleZModKummerTensorSquare F₀ (ℓ ^ 1)
    have _ : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hl_ne⟩
    refine QuotientAddGroup.induction_on (algebraicK2GaloisSymbolUnmod F₀ (ℓ ^ 1) hm1F x')
      fun c' ↦ ?_
    rw [← QuotientAddGroup.mk_nsmul]
    have hc'0 : ℓ • c' = 0 := Subtype.ext (funext fun q ↦ by
      change ℓ • (c'.1 q) = 0
      have h1 : ((ℓ : ZMod (ℓ ^ 1)) • (c'.1 q)) = ℓ • (c'.1 q) :=
        Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ 1)) ℓ (c'.1 q)
      have h2 : (ℓ : ZMod (ℓ ^ 1)) = 0 :=
        ((ZMod.charP (ℓ ^ 1)).cast_eq_zero_iff ℓ).mpr (dvd_of_eq (pow_one ℓ))
      rw [← h1, h2, zero_smul])
    rw [hc'0, QuotientAddGroup.mk_zero]
  rw [hℓ_kill, sub_zero]

private theorem surjective_principal_locus_padic_pullback
    (F₀ : Type) [Field F₀] [NumberField F₀] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S_star : Finset (HeightOneSpectrum (𝓞 F₀)))
    (hBoundary : Function.Surjective (algebraicK2STameBoundary (𝓞 F₀) F₀
      (S_star : Set (HeightOneSpectrum (𝓞 F₀)))))
    (hS_div : primeDivisorsSet F₀ ℓ ⊆ (S_star : Set (HeightOneSpectrum (𝓞 F₀))))
    (hinj_lvl1 : Function.Injective
      (Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀
        (S_star : Set (HeightOneSpectrum (𝓞 F₀))) hS_div 1))
    {H_star : Type} [AddCommGroup H_star] [Module ℤ_[ℓ] H_star] [Module.Finite ℤ_[ℓ] H_star]
    (eH : H_star ≃+ H2 Gal(↥(sSup (unramifiedGenSet F₀
        (S_star : Set (HeightOneSpectrum (𝓞 F₀)))))/F₀)
      (Iwasawa.PadicTateTwist (sSupCyclotomicChar ℓ F₀ _ hS_div) 2))
    (hsmul_eH : ∀ (a : ℤ_[ℓ]) (d : H_star),
      eH (a • d) = @HSMul.hSMul ℤ_[ℓ] _ _ (@instHSMul _ _ (instSMulCohomPadicTwist _ 2)) a (eH d))
    (ψ_star : algebraicK2STameKernel (𝓞 F₀) F₀
        (S_star : Set (HeightOneSpectrum (𝓞 F₀))) →+ H_star)
    (hψ_star : ∀ z, sSupToAbsPadicLineH2 ℓ hS_div 2
        (padicTwistEquivLine (sSupCyclotomicChar ℓ F₀ _ hS_div) 2 (eH (ψ_star z))) =
      Iwasawa.NumberFieldChern.algebraicK2PadicSymbol ℓ F₀ z.1) :
    Function.Surjective (LinearMap.liftBaseChange ℤ_[ℓ] ψ_star.toIntLinearMap) := by
  let S : Set (HeightOneSpectrum (𝓞 F₀)) := (S_star : Set (HeightOneSpectrum (𝓞 F₀)))
  let χS := sSupCyclotomicChar ℓ F₀ S hS_div
  let eLine := padicTwistEquivLine χS 2
  have hl_ne : ℓ ≠ 0 := hℓ.out.ne_zero
  let Ψ_star : (ℤ_[ℓ] ⊗[ℤ] algebraicK2STameKernel (𝓞 F₀) F₀ S) →ₗ[ℤ_[ℓ]] H_star :=
    LinearMap.liftBaseChange ℤ_[ℓ] ψ_star.toIntLinearMap
  have hΨ_tmul_one : ∀ z : algebraicK2STameKernel (𝓞 F₀) F₀ S,
      Ψ_star ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] z) = ψ_star z := fun z ↦ by
    dsimp only [Ψ_star]
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  have hm1F : IsUnit ((ℓ ^ 1 : ℕ) : F₀) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (pow_ne_zero 1 hl_ne))
  refine PrincipalLocusSymbol.surjective_mod_decomp Ψ_star fun y ↦ ?_
  let y_mod := Iwasawa.ProjectiveLimitComparison.padicLineH2LevelProj χS 2 1 (eLine (eH y))
  obtain ⟨z, hz_sym⟩ := exists_stame_lift_mod_ell F₀ hℓ2 S_star hBoundary hS_div hm1F y_mod
  have hproj_eq : Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀ S hS_div 1
      (Iwasawa.ProjectiveLimitComparison.padicLineH2LevelProj χS 2 1 (eLine (eH (ψ_star z)))) =
      Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀ S hS_div 1 y_mod :=
    (Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel_levelProj
      ℓ F₀ S hS_div 1 (eLine (eH (ψ_star z)))).trans
      ((congrArg (Iwasawa.InverseLimitSymbol.cohomInverseLimitProj F₀ ℓ 1)
        (congrArg (Iwasawa.ProjectiveLimitComparison.absPadicLineH2ToCohomLim ℓ F₀)
          (hψ_star z))).trans
        ((LocalTamePower.limit_proj_symbol ℓ F₀ 1 hm1F z.1).trans hz_sym))
  have hlevel_eq := hinj_lvl1 hproj_eq
  have hmod_eq : cohomModProj χS 2 1 (eH (ψ_star z)) = cohomModProj χS 2 1 (eH y) :=
    (padicLineH2LevelProj_twistEquiv χS 2 1 (eH (ψ_star z))).symm.trans
      (hlevel_eq.trans (padicLineH2LevelProj_twistEquiv χS 2 1 (eH y)))
  have hker : eH y - eH (ψ_star z) ∈ (cohomModProj χS 2 1).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hmod_eq, sub_self]
  obtain ⟨d₀, hd₀⟩ := (mem_ker_cohomModProj_iff χS 2 1 (eH y - eH (ψ_star z))).mp hker
  have hd₀' : @HSMul.hSMul ℤ_[ℓ] _ _ (@instHSMul _ _ (instSMulCohomPadicTwist χS 2))
      (ℓ : ℤ_[ℓ]) d₀ = eH y - eH (ψ_star z) :=
    (congrArg (fun a : ℤ_[ℓ] ↦
      @HSMul.hSMul ℤ_[ℓ] _ _ (@instHSMul _ _ (instSMulCohomPadicTwist χS 2)) a d₀)
      (pow_one (ℓ : ℤ_[ℓ])).symm).trans hd₀
  refine ⟨z, eH.symm d₀, eH.injective ?_⟩
  have he1 : eH (Ψ_star ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] z) + (ℓ : ℤ_[ℓ]) • eH.symm d₀) =
      eH (ψ_star z) + eH ((ℓ : ℤ_[ℓ]) • eH.symm d₀) :=
    (eH.map_add _ _).trans (congrArg (· + eH ((ℓ : ℤ_[ℓ]) • eH.symm d₀))
      (congrArg eH (hΨ_tmul_one z)))
  have he2 : eH ((ℓ : ℤ_[ℓ]) • eH.symm d₀) = eH y - eH (ψ_star z) :=
    (hsmul_eH (ℓ : ℤ_[ℓ]) (eH.symm d₀)).trans
      ((congrArg (@HSMul.hSMul ℤ_[ℓ] _ _ (@instHSMul _ _ (instSMulCohomPadicTwist χS 2))
        (ℓ : ℤ_[ℓ])) (eH.apply_symm_apply d₀)).trans hd₀')
  exact ((add_sub_cancel (eH (ψ_star z)) (eH y)).symm.trans
    (congrArg (eH (ψ_star z) + ·) he2.symm)).trans he1.symm

private theorem galoisSymbol_eq_sSupLevel_of_mod_enl
    (F₀ : Type) [Field F₀] [NumberField F₀] {ℓ : ℕ} [Fact ℓ.Prime]
    (S_star : Finset (HeightOneSpectrum (𝓞 F₀)))
    (hS_above : Iwasawa.primesAboveSet F₀ ℓ ⊆ (S_star : Set (HeightOneSpectrum (𝓞 F₀))))
    (hS_div : primeDivisorsSet F₀ ℓ ⊆ (S_star : Set (HeightOneSpectrum (𝓞 F₀))))
    (hS_ℓ_div : primeDivisorsSet F₀ ℓ ⊆ Iwasawa.primesAboveSet F₀ ℓ)
    {H_star : Type} [AddCommGroup H_star] [Module ℤ_[ℓ] H_star]
    (eH : H_star ≃+ H2 Gal(↥(sSup (unramifiedGenSet F₀
        (S_star : Set (HeightOneSpectrum (𝓞 F₀)))))/F₀)
      (Iwasawa.PadicTateTwist (sSupCyclotomicChar ℓ F₀ _ hS_div) 2))
    (hsmul_eH : ∀ (a : ℤ_[ℓ]) (d : H_star),
      eH (a • d) = @HSMul.hSMul ℤ_[ℓ] _ _ (@instHSMul _ _ (instSMulCohomPadicTwist _ 2)) a (eH d))
    (ψ_star : algebraicK2STameKernel (𝓞 F₀) F₀
        (S_star : Set (HeightOneSpectrum (𝓞 F₀))) →+ H_star)
    (hψ_star : ∀ z, sSupToAbsPadicLineH2 ℓ hS_div 2
        (padicTwistEquivLine (sSupCyclotomicChar ℓ F₀ _ hS_div) 2 (eH (ψ_star z))) =
      Iwasawa.NumberFieldChern.algebraicK2PadicSymbol ℓ F₀ z.1)
    (y_line_ℓ : H2 Gal(↥(sSup (unramifiedGenSet F₀ (Iwasawa.primesAboveSet F₀ ℓ)))/F₀)
      (Iwasawa.CyclotomicTwist.PadicTateLine (sSupCyclotomicChar ℓ F₀ _ hS_ℓ_div) 2))
    (x_star : ℤ_[ℓ] ⊗[ℤ] algebraicK2STameKernel (𝓞 F₀) F₀
      (S_star : Set (HeightOneSpectrum (𝓞 F₀))))
    (hx_star : padicTwistEquivLine (sSupCyclotomicChar ℓ F₀ _ hS_div) 2
        (eH (LinearMap.liftBaseChange ℤ_[ℓ] ψ_star.toIntLinearMap x_star)) =
      sSupEnlargePadicLineH2 ℓ hS_ℓ_div hS_above 2 y_line_ℓ)
    (ew : ℕ) (hmewF : IsUnit ((ℓ ^ ew : ℕ) : F₀))
    (zw : algebraicK2STameKernel (𝓞 F₀) F₀ (S_star : Set (HeightOneSpectrum (𝓞 F₀))))
    (rw_rem : ℤ_[ℓ] ⊗[ℤ] algebraicK2STameKernel (𝓞 F₀) F₀
      (S_star : Set (HeightOneSpectrum (𝓞 F₀))))
    (hx_decomp : x_star = (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] zw + ((ℓ ^ ew : ℕ) : ℤ_[ℓ]) • rw_rem) :
    algebraicK2GaloisSymbolUnmod F₀ (ℓ ^ ew) hmewF zw.1 =
      Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀
        (Iwasawa.primesAboveSet F₀ ℓ) hS_ℓ_div ew
        (Iwasawa.ProjectiveLimitComparison.padicLineH2LevelProj
          (sSupCyclotomicChar ℓ F₀ _ hS_ℓ_div) 2 ew y_line_ℓ) := by
  let S : Set (HeightOneSpectrum (𝓞 F₀)) := (S_star : Set (HeightOneSpectrum (𝓞 F₀)))
  let S_ℓ : Set (HeightOneSpectrum (𝓞 F₀)) := Iwasawa.primesAboveSet F₀ ℓ
  let χS := sSupCyclotomicChar ℓ F₀ S hS_div
  let eLine := padicTwistEquivLine χS 2
  let Ψ_star : (ℤ_[ℓ] ⊗[ℤ] algebraicK2STameKernel (𝓞 F₀) F₀ S) →ₗ[ℤ_[ℓ]] H_star :=
    LinearMap.liftBaseChange ℤ_[ℓ] ψ_star.toIntLinearMap
  have hΨ_tmul_one : Ψ_star ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] zw) = ψ_star zw := by
    dsimp only [Ψ_star]
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  have hΨ_eq : eH (ψ_star zw) =
      eH (Ψ_star x_star) -
        @HSMul.hSMul ℤ_[ℓ] _ _ (@instHSMul _ _ (instSMulCohomPadicTwist χS 2))
          ((ℓ ^ ew : ℕ) : ℤ_[ℓ]) (eH (Ψ_star rw_rem)) := by
    have h1 : Ψ_star ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] zw) + ((ℓ ^ ew : ℕ) : ℤ_[ℓ]) • Ψ_star rw_rem =
        Ψ_star x_star := by
      rw [← map_smul, ← map_add, ← hx_decomp]
    have h2 : eH (ψ_star zw) +
        @HSMul.hSMul ℤ_[ℓ] _ _ (@instHSMul _ _ (instSMulCohomPadicTwist χS 2))
          ((ℓ ^ ew : ℕ) : ℤ_[ℓ]) (eH (Ψ_star rw_rem)) = eH (Ψ_star x_star) :=
      (congrArg₂ (· + ·) (congrArg eH hΨ_tmul_one).symm
        (hsmul_eH ((ℓ ^ ew : ℕ) : ℤ_[ℓ]) (Ψ_star rw_rem)).symm).trans
        ((eH.map_add _ _).symm.trans (congrArg eH h1))
    exact eq_sub_of_add_eq h2
  have hmod_zw : Iwasawa.ProjectiveLimitComparison.padicLineH2LevelProj χS 2 ew
      (eLine (eH (ψ_star zw))) =
      Iwasawa.ProjectiveLimitComparison.padicLineH2LevelProj χS 2 ew
        (sSupEnlargePadicLineH2 ℓ hS_ℓ_div hS_above 2 y_line_ℓ) := by
    have hkill_rem : cohomModProj χS 2 ew
        (@HSMul.hSMul ℤ_[ℓ] _ _ (@instHSMul _ _ (instSMulCohomPadicTwist χS 2))
          ((ℓ ^ ew : ℕ) : ℤ_[ℓ]) (eH (Ψ_star rw_rem))) = 0 := by
      have hp : ((ℓ ^ ew : ℕ) : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) ^ ew := Nat.cast_pow ℓ ew
      exact (congrArg (fun a : ℤ_[ℓ] ↦ cohomModProj χS 2 ew
        (@HSMul.hSMul ℤ_[ℓ] _ _ (@instHSMul _ _ (instSMulCohomPadicTwist χS 2))
          a (eH (Ψ_star rw_rem)))) hp).trans
        (AddMonoidHom.mem_ker.mp
          ((mem_ker_cohomModProj_iff χS 2 ew _).mpr ⟨eH (Ψ_star rw_rem), rfl⟩))
    have hmod_eq : cohomModProj χS 2 ew (eH (ψ_star zw)) =
        cohomModProj χS 2 ew (eH (Ψ_star x_star)) :=
      (congrArg (cohomModProj χS 2 ew) hΨ_eq).trans
        (((cohomModProj χS 2 ew).map_sub _ _).trans
          ((congrArg (cohomModProj χS 2 ew (eH (Ψ_star x_star)) - ·) hkill_rem).trans
            (sub_zero _)))
    exact (padicLineH2LevelProj_twistEquiv χS 2 ew (eH (ψ_star zw))).trans
      (hmod_eq.trans
        ((padicLineH2LevelProj_twistEquiv χS 2 ew (eH (Ψ_star x_star))).symm.trans
          (congrArg (Iwasawa.ProjectiveLimitComparison.padicLineH2LevelProj χS 2 ew) hx_star)))
  have h1 := Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel_levelProj
    ℓ F₀ S hS_div ew (eLine (eH (ψ_star zw)))
  have hcomp_enl : sSupToAbsPadicLineH2 ℓ hS_div 2
      (sSupEnlargePadicLineH2 ℓ hS_ℓ_div hS_above 2 y_line_ℓ) =
      sSupToAbsPadicLineH2 ℓ hS_ℓ_div 2 y_line_ℓ :=
    DFunLike.congr_fun (sSupToAbsPadicLineH2_comp_enlarge ℓ hS_ℓ_div hS_above 2) y_line_ℓ
  have h2 := Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel_levelProj
    ℓ F₀ S_ℓ hS_ℓ_div ew y_line_ℓ
  have h3 : Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀ S hS_div ew
      (Iwasawa.ProjectiveLimitComparison.padicLineH2LevelProj χS 2 ew (eLine (eH (ψ_star zw)))) =
      algebraicK2GaloisSymbolUnmod F₀ (ℓ ^ ew) hmewF zw.1 :=
    h1.trans ((congrArg (Iwasawa.InverseLimitSymbol.cohomInverseLimitProj F₀ ℓ ew)
      (congrArg (Iwasawa.ProjectiveLimitComparison.absPadicLineH2ToCohomLim ℓ F₀)
        (hψ_star zw))).trans
      (LocalTamePower.limit_proj_symbol ℓ F₀ ew hmewF zw.1))
  exact h3.symm.trans
    ((congrArg (Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀ S hS_div ew)
        hmod_zw).trans
      ((Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel_levelProj ℓ F₀ S hS_div ew
          (sSupEnlargePadicLineH2 ℓ hS_ℓ_div hS_above 2 y_line_ℓ)).trans
        ((congrArg (Iwasawa.InverseLimitSymbol.cohomInverseLimitProj F₀ ℓ ew)
          (congrArg (Iwasawa.ProjectiveLimitComparison.absPadicLineH2ToCohomLim ℓ F₀)
            hcomp_enl)).trans h2.symm)))

private theorem relTameBoundary_lTensor_eq_zero
    (F₀ : Type) [Field F₀] [NumberField F₀] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S_star : Finset (HeightOneSpectrum (𝓞 F₀)))
    (hS_above : Iwasawa.primesAboveSet F₀ ℓ ⊆
      (S_star : Set (HeightOneSpectrum (𝓞 F₀))))
    (hS_div : primeDivisorsSet F₀ ℓ ⊆
      (S_star : Set (HeightOneSpectrum (𝓞 F₀))))
    (hS_ℓ_div : primeDivisorsSet F₀ ℓ ⊆ Iwasawa.primesAboveSet F₀ ℓ)
    {H_star : Type} [AddCommGroup H_star] [Module ℤ_[ℓ] H_star]
    (eH : H_star ≃+ H2 Gal(↥(sSup (unramifiedGenSet F₀
        (S_star : Set (HeightOneSpectrum (𝓞 F₀)))))/F₀)
      (Iwasawa.PadicTateTwist (sSupCyclotomicChar ℓ F₀ _ hS_div) 2))
    (hsmul_eH : ∀ (a : ℤ_[ℓ]) (d : H_star),
      eH (a • d) = @HSMul.hSMul ℤ_[ℓ] _ _ (@instHSMul _ _ (instSMulCohomPadicTwist _ 2)) a (eH d))
    (ψ_star : algebraicK2STameKernel (𝓞 F₀) F₀
        (S_star : Set (HeightOneSpectrum (𝓞 F₀))) →+ H_star)
    (hψ_star : ∀ z, sSupToAbsPadicLineH2 ℓ hS_div 2
        (padicTwistEquivLine (sSupCyclotomicChar ℓ F₀ _ hS_div) 2 (eH (ψ_star z))) =
      Iwasawa.NumberFieldChern.algebraicK2PadicSymbol ℓ F₀ z.1)
    (y_line_ℓ : H2 Gal(↥(sSup (unramifiedGenSet F₀ (Iwasawa.primesAboveSet F₀ ℓ)))/F₀)
      (Iwasawa.CyclotomicTwist.PadicTateLine (sSupCyclotomicChar ℓ F₀ _ hS_ℓ_div) 2))
    (x_star : ℤ_[ℓ] ⊗[ℤ] algebraicK2STameKernel (𝓞 F₀) F₀
      (S_star : Set (HeightOneSpectrum (𝓞 F₀))))
    (hx_star : padicTwistEquivLine (sSupCyclotomicChar ℓ F₀ _ hS_div) 2
        (eH (LinearMap.liftBaseChange ℤ_[ℓ] ψ_star.toIntLinearMap x_star)) =
      sSupEnlargePadicLineH2 ℓ hS_ℓ_div hS_above 2 y_line_ℓ) :
    LinearMap.lTensor ℤ_[ℓ]
      (algebraicK2RelTameBoundary (𝓞 F₀) F₀ (primesAbovePrimeSet F₀ ℓ)
        (S_star : Set (HeightOneSpectrum (𝓞 F₀)))).toIntLinearMap x_star = 0 := by
  classical
  have hl_ne : ℓ ≠ 0 := hℓ.out.ne_zero
  let S : Set (HeightOneSpectrum (𝓞 F₀)) := (S_star : Set (HeightOneSpectrum (𝓞 F₀)))
  let S_ℓ : Set (HeightOneSpectrum (𝓞 F₀)) := Iwasawa.primesAboveSet F₀ ℓ
  let S_p : Set (HeightOneSpectrum (𝓞 F₀)) := primesAbovePrimeSet F₀ ℓ
  have hS_ℓ_eq_Sp : S_ℓ = S_p := (primesAboveSet_eq_carriers F₀ ℓ).1
  let χ_ℓ := sSupCyclotomicChar ℓ F₀ S_ℓ hS_ℓ_div
  let relBd := algebraicK2RelTameBoundary (𝓞 F₀) F₀ S_p S
  let J := {v : HeightOneSpectrum (𝓞 F₀) // v ∈ S \ S_p}
  have hJ_fin : Finite J :=
    (S_star.finite_toSet.subset (fun _ (hv : _ ∈ S \ S_p) ↦ hv.1)).to_subtype
  let _ : Fintype J := Fintype.ofFinite J
  let R_rel := ⨁ v : J, Additive (𝓞 F₀ ⧸ v.1.asIdeal)ˣ
  let inclJ : ∀ w : J, Additive (𝓞 F₀ ⧸ w.1.asIdeal)ˣ →+ R_rel :=
    fun w ↦ DirectSum.of (fun v : J ↦ Additive (𝓞 F₀ ⧸ v.1.asIdeal)ˣ) w
  let projJ : ∀ w : J, R_rel →+ Additive (𝓞 F₀ ⧸ w.1.asIdeal)ˣ :=
    fun w ↦ DFinsupp.evalAddMonoidHom w
  let L_rel := ℤ_[ℓ] ⊗[ℤ] R_rel
  let coordHom : J → L_rel →+ L_rel := fun w ↦
    (LinearMap.lTensor ℤ_[ℓ] (inclJ w).toIntLinearMap).toAddMonoidHom.comp
      (LinearMap.lTensor ℤ_[ℓ] (projJ w).toIntLinearMap).toAddMonoidHom
  have hdecomp : ∀ u : L_rel, u = ∑ w : J, coordHom w u := fun u ↦
    TensorProduct.inductionOn (motive := fun u₀ ↦ u₀ = ∑ w : J, coordHom w u₀) u
      (fun c d ↦ by
        have hstep : ∀ w : J, coordHom w (c ⊗ₜ[ℤ] d) =
            (TensorProduct.mk ℤ ℤ_[ℓ] R_rel c).toAddMonoidHom (inclJ w (projJ w d)) := fun _ ↦ rfl
        simp_rw [hstep, ← map_sum]
        refine congrArg (TensorProduct.mk ℤ ℤ_[ℓ] R_rel c) (DirectSum.ext fun w₀ ↦ ?_)
        change d w₀ = DFinsupp.evalAddMonoidHom w₀ (∑ w : J, inclJ w (d w))
        rw [map_sum, Finset.sum_eq_single w₀
          (fun w' _ hne ↦ by
            change (DirectSum.of (fun v : J ↦ Additive (𝓞 F₀ ⧸ v.1.asIdeal)ˣ) w' (d w')) w₀ = 0
            exact DirectSum.of_eq_of_ne
              (β := fun v : J ↦ Additive (𝓞 F₀ ⧸ v.1.asIdeal)ˣ) w' w₀ (d w') hne.symm)
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ w₀)))]
        change d w₀ = (DirectSum.of (fun v : J ↦ Additive (𝓞 F₀ ⧸ v.1.asIdeal)ˣ) w₀ (d w₀)) w₀
        exact (DirectSum.of_eq_same
          (β := fun v : J ↦ Additive (𝓞 F₀ ⧸ v.1.asIdeal)ˣ) w₀ (d w₀)).symm)
      (fun u₁ u₂ hx hy ↦ by
        simp_rw [map_add, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) hx hy)
  rw [hdecomp (LinearMap.lTensor ℤ_[ℓ] relBd.toIntLinearMap x_star)]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  suffices hcoord0 : LinearMap.lTensor ℤ_[ℓ] (projJ w).toIntLinearMap
      (LinearMap.lTensor ℤ_[ℓ] relBd.toIntLinearMap x_star) = 0 by
    change LinearMap.lTensor ℤ_[ℓ] (inclJ w).toIntLinearMap
      (LinearMap.lTensor ℤ_[ℓ] (projJ w).toIntLinearMap
        (LinearMap.lTensor ℤ_[ℓ] relBd.toIntLinearMap x_star)) = 0
    rw [hcoord0, map_zero]
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  let dwHom : algebraicK2STameKernel (𝓞 F₀) F₀ S →+ Additive (𝓞 F₀ ⧸ w.1.asIdeal)ˣ :=
    (algebraicK2LocalTameHom (𝓞 F₀) F₀ w.1).comp (algebraicK2STameKernel (𝓞 F₀) F₀ S).subtype
  have hcomp_dw : (projJ w).toIntLinearMap.comp relBd.toIntLinearMap = dwHom.toIntLinearMap :=
    LinearMap.ext fun z ↦ algebraicK2RelTameBoundary_apply (𝓞 F₀) F₀ S_p S z w
  rw [hcomp_dw]
  change (dwHom.toIntLinearMap.baseChange ℤ_[ℓ]) x_star = 0
  have _ : w.1.asIdeal.IsMaximal := w.1.isMaximal
  let _ : Field (𝓞 F₀ ⧸ w.1.asIdeal) := Ideal.Quotient.field w.1.asIdeal
  have _ : Finite (𝓞 F₀ ⧸ w.1.asIdeal) := MinkowskiReduction.finite_quotient_asIdeal F₀ w.1
  let Aw := Additive (𝓞 F₀ ⧸ w.1.asIdeal)ˣ
  let ew : ℕ := (Nat.card Aw).factorization ℓ
  have hew_card : (Nat.card (𝓞 F₀ ⧸ w.1.asIdeal)ˣ).factorization ℓ = ew := rfl
  obtain ⟨zw, rw_rem, hx_decomp⟩ := PrincipalLocusSymbol.padic_tensor_decomp ew x_star
  rw [hx_decomp, map_add, map_smul, PrincipalLocusSymbol.padic_tensor_annihilate, add_zero,
    LinearMap.baseChange_tmul]
  rcases Nat.eq_zero_or_pos ew with hew0 | hew_pos
  · have hkill1 := PrincipalLocusSymbol.padic_tensor_annihilate (ℓ := ℓ)
      ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] (dwHom.toIntLinearMap zw))
    rwa [show (Nat.card Aw).factorization ℓ = 0 from hew0, pow_zero, Nat.cast_one,
      one_smul] at hkill1
  · have hdvd_Nw : ℓ ^ ew ∣ Nat.card (𝓞 F₀ ⧸ w.1.asIdeal)ˣ := by
      rw [← hew_card]
      exact Nat.ordProj_dvd _ ℓ
    have hmewF : IsUnit ((ℓ ^ ew : ℕ) : F₀) :=
      IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (pow_ne_zero ew hl_ne))
    have hw_not_Sℓ : w.1 ∉ S_ℓ := hS_ℓ_eq_Sp.symm ▸ w.2.2
    let y_Sℓ := Iwasawa.ProjectiveLimitComparison.padicLineH2LevelProj χ_ℓ 2 ew y_line_ℓ
    have hzw_sym : algebraicK2GaloisSymbolUnmod F₀ (ℓ ^ ew) hmewF zw.1 =
        Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀ S_ℓ hS_ℓ_div ew y_Sℓ :=
      galoisSymbol_eq_sSupLevel_of_mod_enl F₀ S_star hS_above hS_div hS_ℓ_div eH hsmul_eH
        ψ_star hψ_star y_line_ℓ x_star hx_star ew hmewF zw rw_rem hx_decomp
    have hmem_pow := LocalTamePower.local_tame_pow F₀ hℓ2 hS_ℓ_div hw_not_Sℓ hew_pos hdvd_Nw
        hmewF zw.1 y_Sℓ hzw_sym
    obtain ⟨u_pow, hu_pow⟩ := (TauCeti.mem_powerSubgroup_iff (ℓ ^ ew)).mp hmem_pow
    have hdw_pow : dwHom.toIntLinearMap zw = (ℓ ^ ew) • Additive.ofMul u_pow := by
      apply Additive.toMul.injective
      rw [toMul_nsmul, toMul_ofMul]
      exact hu_pow.symm
    have htm_pow : (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] ((ℓ ^ ew) • (Additive.ofMul u_pow : Aw)) =
        (((ℓ ^ ew : ℕ) : ℤ_[ℓ]) • ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] (Additive.ofMul u_pow : Aw))) := by
      have hmk := map_nsmul (TensorProduct.mk ℤ ℤ_[ℓ] Aw 1) (ℓ ^ ew) (Additive.ofMul u_pow)
      change (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] ((ℓ ^ ew) • (Additive.ofMul u_pow : Aw)) =
        (ℓ ^ ew) • ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] (Additive.ofMul u_pow : Aw)) at hmk
      rw [hmk, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ]]
    rw [hdw_pow, htm_pow]
    exact PrincipalLocusSymbol.padic_tensor_annihilate (ℓ := ℓ)
      ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] (Additive.ofMul u_pow : Aw))

private theorem exists_minLocus_to_sSupLine
    (F₀ : Type) [Field F₀] [NumberField F₀] {ℓ : ℕ} [Fact ℓ.Prime]
    (hS_ℓ_div : primeDivisorsSet F₀ ℓ ⊆ Iwasawa.primesAboveSet F₀ ℓ) :
    ∃ φ : MinLocusPadicH2 F₀ ℓ 2 →+
        H2 Gal(↥(sSup (unramifiedGenSet F₀ (Iwasawa.primesAboveSet F₀ ℓ)))/F₀)
          (Iwasawa.CyclotomicTwist.PadicTateLine (sSupCyclotomicChar ℓ F₀ _ hS_ℓ_div) 2),
      Function.Injective φ := by
  let S_ℓ : Set (HeightOneSpectrum (𝓞 F₀)) := Iwasawa.primesAboveSet F₀ ℓ
  let χ_ℓ := sSupCyclotomicChar ℓ F₀ S_ℓ hS_ℓ_div
  let eGen := unramifiedGenEquiv F₀ S_ℓ
  let χ_min := Iwasawa.unramifiedOutsideCyclotomicChar ℓ F₀ S_ℓ Set.Subset.rfl
  let eCoeffMin : Iwasawa.PadicTateTwist χ_min 2 ≃+ Iwasawa.PadicTateTwist χ_ℓ 2 :=
    padicTwistValEquiv χ_min 2 χ_ℓ 2
  have hcont_f : Continuous eCoeffMin :=
    (Iwasawa.PadicTateTwist.isInducing_val χ_ℓ 2).continuous_iff.mpr
      (Iwasawa.PadicTateTwist.isInducing_val χ_min 2).continuous
  have hcont_b : Continuous eCoeffMin.symm :=
    (Iwasawa.PadicTateTwist.isInducing_val χ_min 2).continuous_iff.mpr
      (Iwasawa.PadicTateTwist.isInducing_val χ_ℓ 2).continuous
  have heCoeffMin_smul : ∀ (g : Gal(↥(sSup (unramifiedGenSet F₀ S_ℓ))/F₀))
      (x : Iwasawa.PadicTateTwist χ_min 2), eCoeffMin (eGen.symm g • x) = g • eCoeffMin x :=
    fun g x ↦ Iwasawa.PadicTateTwist.ext <| by
      change (eGen.symm g • x).val = (g • eCoeffMin x).val
      have hev : (eCoeffMin x).val = x.val := padicTwistValEquiv_val χ_min 2 χ_ℓ 2 x
      rw [Iwasawa.PadicTateTwist.val_smul, Iwasawa.PadicTateTwist.val_smul, hev,
        ← unramifiedGenEquiv_cyclotomic ℓ F₀ S_ℓ Set.Subset.rfl (hSdiv := hS_ℓ_div) (eGen.symm g),
        eGen.apply_symm_apply]
  let eMinSSup : MinLocusPadicH2 F₀ ℓ 2 ≃+
      H2 Gal(↥(sSup (unramifiedGenSet F₀ S_ℓ))/F₀) (Iwasawa.PadicTateTwist χ_ℓ 2) :=
    explicitMap2Equiv (Iwasawa.unramifiedOutsideGaloisGroup F₀ S_ℓ)
      (Iwasawa.PadicTateTwist χ_min 2) Gal(↥(sSup (unramifiedGenSet F₀ S_ℓ))/F₀)
      (Iwasawa.PadicTateTwist χ_ℓ 2) eGen.symm eCoeffMin hcont_f hcont_b heCoeffMin_smul
  let eLine_ℓ := padicTwistEquivLine χ_ℓ 2
  exact ⟨eLine_ℓ.toAddMonoidHom.comp eMinSSup.toAddMonoidHom,
    eLine_ℓ.injective.comp eMinSSup.injective⟩


private theorem exists_principal_locus_padic_factorization
    (F₀ : Type) [Field F₀] [NumberField F₀] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S_star : Finset (HeightOneSpectrum (𝓞 F₀)))
    (hBoundary : Function.Surjective (algebraicK2STameBoundary (𝓞 F₀) F₀
      (S_star : Set (HeightOneSpectrum (𝓞 F₀)))))
    (hS_above : Iwasawa.primesAboveSet F₀ ℓ ⊆
      (S_star : Set (HeightOneSpectrum (𝓞 F₀))))
    (hS_div : primeDivisorsSet F₀ ℓ ⊆
      (S_star : Set (HeightOneSpectrum (𝓞 F₀))))
    (hstab : DedekindBoundary.tameKernel (𝓞 F₀) F₀
        (S_star : Set (HeightOneSpectrum (𝓞 F₀))) =
      NormFiltration.sUnitSymbolSubgroup F₀ S_star)
    (hinj_lvl1 : Function.Injective
      (Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀
        (S_star : Set (HeightOneSpectrum (𝓞 F₀))) hS_div 1)) :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Module ℤ_[ℓ] B) (_ : Module.Finite ℤ_[ℓ] B)
      (M N : Submodule ℤ_[ℓ] B)
      (_ : N ≃+ MinLocusPadicH2 F₀ ℓ 2)
      (Ψ₀ : (ℤ_[ℓ] ⊗[ℤ] algebraicK2TameKernel (𝓞 F₀) F₀) →+ M),
      N ≤ M ∧ Function.Surjective Ψ₀ := by
  let S : Set (HeightOneSpectrum (𝓞 F₀)) := (S_star : Set (HeightOneSpectrum (𝓞 F₀)))
  let χS := sSupCyclotomicChar ℓ F₀ S hS_div
  let H_star := H2 Gal(↥(sSup (unramifiedGenSet F₀ S))/F₀) (Iwasawa.PadicTateTwist χS 2)
  let _ : SMul ℤ_[ℓ] H_star := instSMulCohomPadicTwist χS 2
  let _ : Module ℤ_[ℓ] H_star := instModuleCohomPadicTwist χS 2
  have hfin_bij_S := Iwasawa.NumberFieldChern.finite_and_bijective_sSup_tate_cohomology
    ℓ F₀ S_star.finite_toSet hS_div
  have _ : Module.Finite ℤ_[ℓ] H_star := moduleFinite_h2_of_finite_mod χS 2 (hfin_bij_S.1 2 1).2
  let eLine := padicTwistEquivLine χS 2
  let hrange := LocalTamePower.padic_symbol_range ℓ F₀ S_star hS_div hstab
  let ψ_line := Iwasawa.NumberFieldChern.sSupPadicChernPullback ℓ hS_div
    ((Iwasawa.NumberFieldChern.algebraicK2PadicSymbol ℓ F₀).comp
      (algebraicK2STameKernel (𝓞 F₀) F₀ S).subtype) hrange
  let ψ_star : algebraicK2STameKernel (𝓞 F₀) F₀ S →+ H_star :=
    eLine.symm.toAddMonoidHom.comp ψ_line
  have hψ_star_eq : ∀ z : algebraicK2STameKernel (𝓞 F₀) F₀ S,
      sSupToAbsPadicLineH2 ℓ hS_div 2 (eLine (ψ_star z)) =
        Iwasawa.NumberFieldChern.algebraicK2PadicSymbol ℓ F₀ z.1 := fun z ↦
    (congrArg (sSupToAbsPadicLineH2 ℓ hS_div 2) (eLine.apply_symm_apply (ψ_line z))).trans
      (Iwasawa.NumberFieldChern.sSupToAbsPadicLineH2_sSupPadicChernPullback
        ℓ hS_div ((Iwasawa.NumberFieldChern.algebraicK2PadicSymbol ℓ F₀).comp
          (algebraicK2STameKernel (𝓞 F₀) F₀ S).subtype) hrange z)
  have hΨ_surj : Function.Surjective (LinearMap.liftBaseChange ℤ_[ℓ] ψ_star.toIntLinearMap) :=
    surjective_principal_locus_padic_pullback F₀ hℓ2 S_star hBoundary
      hS_div hinj_lvl1 (AddEquiv.refl H_star) (fun _ _ ↦ rfl) ψ_star hψ_star_eq
  have hS_ℓ_div : primeDivisorsSet F₀ ℓ ⊆ Iwasawa.primesAboveSet F₀ ℓ :=
    fun _ hv ↦ Iwasawa.mem_primesAboveSet_iff.mpr (mem_primeDivisorsSet_iff.mp hv)
  obtain ⟨φ_min, hinj_φ⟩ := exists_minLocus_to_sSupLine F₀ hS_ℓ_div
  let enl := sSupEnlargePadicLineH2 ℓ hS_ℓ_div hS_above 2
  have hinj_enl : Function.Injective enl := fun a b hab ↦
    injective_sSupToAbsPadicLineH2_of_ne_one ℓ hS_ℓ_div (by norm_num : (2 : ℤ) ≠ 1) <|
      (DFunLike.congr_fun (sSupToAbsPadicLineH2_comp_enlarge ℓ hS_ℓ_div hS_above 2) a).symm.trans
        ((congrArg (sSupToAbsPadicLineH2 ℓ hS_div 2) hab).trans
          (DFunLike.congr_fun (sSupToAbsPadicLineH2_comp_enlarge ℓ hS_ℓ_div hS_above 2) b))
  let ι_add : MinLocusPadicH2 F₀ ℓ 2 →+ H_star :=
    eLine.symm.toAddMonoidHom.comp (enl.comp φ_min)
  have hinj_ι : Function.Injective ι_add :=
    eLine.symm.injective.comp (hinj_enl.comp hinj_φ)
  let ι : MinLocusPadicH2 F₀ ℓ 2 →ₗ[ℤ_[ℓ]] H_star :=
    padicLinearOfAddMonoidHom χS 2 (hfin_bij_S.2.1 2) ι_add
  have hSp_sub : primesAbovePrimeSet F₀ ℓ ⊆ S :=
    (primesAboveSet_eq_carriers F₀ ℓ).1 ▸ hS_above
  exact PrincipalLocusSymbol.assemble_locus_submodules
    (algebraicK2TameKernelPadicTensorEquivSPrime F₀ ℓ)
    (AddSubgroup.inclusion (algebraicK2STameKernel_mono (𝓞 F₀) F₀ hSp_sub))
    (algebraicK2RelTameBoundary (𝓞 F₀) F₀ (primesAbovePrimeSet F₀ ℓ) S)
    (exact_inclusion_algebraicK2RelTameBoundary (𝓞 F₀) F₀ hSp_sub)
    ψ_star hΨ_surj ι hinj_ι
    (fun y₀ x_star hx_star ↦
      relTameBoundary_lTensor_eq_zero F₀ hℓ2 S_star hS_above hS_div hS_ℓ_div
        (AddEquiv.refl H_star) (fun _ _ ↦ rfl) ψ_star hψ_star_eq (φ_min y₀) x_star
        ((congrArg eLine hx_star).trans (eLine.apply_symm_apply (enl (φ_min y₀)))))


/-- **Odd-Prime Unramified Galois Symbol Surjection onto Minimal-Locus Étale $H^2$**
(`\label{thm:sc-usl-main}`): for every number field `F : Type u` and odd prime `ℓ ≠ 2`, there
exists a surjective additive homomorphism from `ℤ_[ℓ] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F` onto
`MinLocusPadicH2 F ℓ 2`. -/
theorem unramified_symbol_limit
    (F : Type u) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ_odd : ℓ ≠ 2) :
    ∃ Φ₀ : (ℤ_[ℓ] ⊗[ℤ] QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) →+
        MinLocusPadicH2 F ℓ 2,
      Function.Surjective Φ₀ := by
  obtain ⟨F₀, instF₀, instNF₀, ⟨eK⟩, ⟨eH⟩⟩ := exists_shrink_tame_and_minLocus F ℓ
  let _ : Field F₀ := instF₀
  let _ : NumberField F₀ := instNF₀
  obtain ⟨M_star, hS_above, hS_div, hM_bound, hstab, hinj_lvl1⟩ :=
    PrincipalLocusSymbol.exists_locus_injective (ℓ := ℓ) F₀
  obtain ⟨B₀, instAddB₀, instModB₀, instFinB₀, M₀, N₀, eN₀, Ψ₀, hNM₀, hsurj_Ψ₀⟩ :=
    exists_principal_locus_padic_factorization F₀ hℓ_odd
      (Iwasawa.primeNormFinset F₀ M_star)
      (LocalTamePower.surjective_norm_boundary F₀ hM_bound)
      hS_above hS_div hstab hinj_lvl1
  let _ : AddCommGroup B₀ := instAddB₀
  let _ : Module ℤ_[ℓ] B₀ := instModB₀
  let _ : Module.Finite ℤ_[ℓ] B₀ := instFinB₀
  let eUL : B₀ ≃ₗ[ℤ_[ℓ]] ULift.{u} B₀ :=
    { toFun := ULift.up
      invFun := ULift.down
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : Module.Finite ℤ_[ℓ] (ULift.{u} B₀) := Module.Finite.equiv eUL
  let MU : Submodule ℤ_[ℓ] (ULift.{u} B₀) := M₀.map eUL.toLinearMap
  let NU : Submodule ℤ_[ℓ] (ULift.{u} B₀) := N₀.map eUL.toLinearMap
  have hNMU : NU ≤ MU := Submodule.map_mono hNM₀
  obtain ⟨πU, hsurj_πU⟩ := padicSubmoduleSurj ℓ MU NU hNMU
  let toMU : M₀ →+ MU :=
    { toFun := fun m ↦ ⟨eUL m.1, m.1, m.2, rfl⟩
      map_zero' := Subtype.ext (map_zero eUL)
      map_add' := fun a b ↦ Subtype.ext (map_add eUL a.1 b.1) }
  have hsurj_toMU : Function.Surjective toMU := by
    rintro ⟨_, m, hm, rfl⟩
    exact ⟨⟨m, hm⟩, rfl⟩
  let fromNU : NU →+ N₀ :=
    { toFun := fun n ↦ ⟨eUL.symm n.1, by
        rcases n.2 with ⟨x, hx, hxeq⟩
        change eUL x = n.1 at hxeq
        rw [← hxeq, eUL.symm_apply_apply]
        exact hx⟩
      map_zero' := Subtype.ext (map_zero eUL.symm)
      map_add' := fun a b ↦ Subtype.ext (map_add eUL.symm a.1 b.1) }
  have hsurj_fromNU : Function.Surjective fromNU := fun n ↦
    ⟨⟨eUL n.1, n.1, n.2, rfl⟩, Subtype.ext (eUL.symm_apply_apply n.1)⟩
  let fK : algebraicK2TameKernel (𝓞 F) F →ₗ[ℤ] algebraicK2TameKernel (𝓞 F₀) F₀ :=
    eK.symm.toAddMonoidHom.toIntLinearMap
  let eK_lin : (ℤ_[ℓ] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F) →ₗ[ℤ]
      (ℤ_[ℓ] ⊗[ℤ] algebraicK2TameKernel (𝓞 F₀) F₀) :=
    LinearMap.lTensor ℤ_[ℓ] fK
  have hfK_surj : Function.Surjective fK := eK.symm.surjective
  have hsurj_eK : Function.Surjective eK_lin.toAddMonoidHom :=
    LinearMap.lTensor_surjective ℤ_[ℓ] hfK_surj
  refine ⟨eH.toAddMonoidHom.comp (eN₀.toAddMonoidHom.comp
    (fromNU.comp (πU.comp (toMU.comp (Ψ₀.comp eK_lin.toAddMonoidHom))))), ?_⟩
  exact eH.surjective.comp (eN₀.surjective.comp
    (hsurj_fromNU.comp (hsurj_πU.comp (hsurj_toMU.comp (hsurj_Ψ₀.comp hsurj_eK)))))

end PaperLib.NumberTheory.Iwasawa.SouleChern.UnramifiedSymbolLimit
