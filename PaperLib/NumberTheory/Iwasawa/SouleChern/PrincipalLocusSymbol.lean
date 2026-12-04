/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.NumberFieldChern
public import PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
public import Mathlib.LinearAlgebra.TensorProduct.Tower

import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.KummerBrauerDescent
import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.ShafarevichEnlargementInvariance
import PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection.DwyerFriedlanderChern
import PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup

/-!
# Principalizing Cyclotomic Prime Locus and $\mathbb{Z}_\ell$-Tensor Nakayama Criteria

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`,
`0` megatheorems):

1. **Norm-Bounded Principalizing Cyclotomic Locus (`exists_locus_injective`)**:
   constructs a finite norm locus `primeNormFinset F₀ M_star` above
   `bassTatePrimeBound F₀` containing all primes above `ℓ` on which the Dedekind tame kernel equals
   `sUnitSymbolSubgroup` and `sSupH2ToKummerLevel ℓ F₀ _ hS_div 1` is injective.
2. **Primary $\mathbb{Z}_\ell$-Tensor Decomposition and Mod-$\ell$ Nakayama Surjectivity
   (`padic_tensor_decomp`, `padic_tensor_annihilate`, `surjective_mod_decomp`)**.
3. **Flat Relative-Boundary Submodule Factorization (`assemble_locus_submodules`)**.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
open IsLocalRing ValuativeRel TauCeti.ClassFieldTheory TauCeti.ContCohomology
open PaperLib.Algebra.KTheory.DedekindTame PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection
open PaperLib.NumberTheory.Iwasawa.DedekindTameFiniteness PaperLib.Iwasawa.TateTwistTower
  PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open PaperLib.NumberTheory.Iwasawa.SouleChernStability.RepresentationChernControl
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
open scoped PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
  PaperLib.NumberTheory.Iwasawa.EtaleSelmer BigOperators DirectSum
open scoped NumberField TensorProduct Topology
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama

open PaperLib
open PaperLib.NumberTheory.Iwasawa.TameKernelFinite
open PaperLib.NumberTheory.Iwasawa.TameKernelSequence
open PaperLib.Iwasawa

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.PrincipalLocusSymbol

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
  Iwasawa.ProjectiveGaloisSymbol.instAddCommGroupKummerTensorSquare
  Iwasawa.ProjectiveGaloisSymbol.instModuleZModKummerTensorSquare
  Iwasawa.ProjectiveGaloisSymbol.instTopologicalSpaceKummerTensorSquare
  Iwasawa.ProjectiveGaloisSymbol.discreteTopology_kummerTensorSquare
  Iwasawa.ProjectiveGaloisSymbol.instDistribMulActionKummerTensorSquare
  Iwasawa.ProjectiveGaloisSymbol.continuousSMul_kummerTensorSquare
  Iwasawa.CyclotomicTwist.PadicTateLine.instSMulCommClassGPadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instContinuousSMulG

universe u

private theorem subsingleton_sClassGroup_of_subset {E : Type} [Field E] [NumberField E]
    {T₀ T₁ : Set (HeightOneSpectrum (𝓞 E))} (hsub : T₀ ⊆ T₁)
    [Subsingleton (ClassGroup (T₀.integer E))] :
    Subsingleton (ClassGroup (T₁.integer E)) :=
  subsingleton_of_forall_eq 1 fun y ↦ by
    obtain ⟨c, rfl⟩ := IsDedekindDomain.integer_extendedHom_surjective E T₁ y
    have hc0 : c ∈ (ClassGroup.extendedHom (𝓞 E) (T₀.integer E)).ker :=
      MonoidHom.mem_ker.mpr (Subsingleton.elim _ 1)
    rw [ker_integer_extendedHom E T₀] at hc0
    have hc1 : c ∈ (ClassGroup.extendedHom (𝓞 E) (T₁.integer E)).ker := by
      rw [ker_integer_extendedHom E T₁]
      exact Subgroup.closure_mono (Set.image_mono hsub) hc0
    exact MonoidHom.mem_ker.mp hc1

private theorem sSup_unramifiedGenSet_eq_maximalUnramifiedField (F₀ : Type) [Field F₀]
    (S : Set (HeightOneSpectrum (𝓞 F₀))) :
    sSup (unramifiedGenSet F₀ S) = Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S :=
  (Iwasawa.EtaleSelmer.unramifiedOutsideMaximalField_eq_sSup F₀ S).symm

private def galoisEquivOfEq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {L₁ L₂ : IntermediateField K Ω} (h : L₁ = L₂) : Gal(↥L₂/K) ≃ₜ* Gal(↥L₁/K) :=
  h ▸ ContinuousMulEquiv.refl Gal(↥L₁/K)

private theorem coe_galoisEquivOfEq_apply {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {L₁ L₂ : IntermediateField K Ω} (h : L₁ = L₂) (g : Gal(↥L₂/K)) (x : ↥L₁) :
    ((galoisEquivOfEq h g x : ↥L₁) : Ω) = (g ⟨x.1, h ▸ x.2⟩ : Ω) := by
  subst h
  rfl

private def sRamifiedGaloisEquivOfEq {K : Type} [Field K]
    {A₁ A₂ : Set (HeightOneSpectrum (𝓞 K))} (h : A₁ = A₂) :
    Iwasawa.EtaleSelmer.sRamifiedGaloisGroup K A₁ ≃ₜ*
      Iwasawa.EtaleSelmer.sRamifiedGaloisGroup K A₂ :=
  h ▸ ContinuousMulEquiv.refl (Iwasawa.EtaleSelmer.sRamifiedGaloisGroup K A₁)

private theorem coe_sRamifiedGaloisEquivOfEq_apply {K : Type} [Field K]
    {A₁ A₂ : Set (HeightOneSpectrum (𝓞 K))} (h : A₁ = A₂)
    (g : Iwasawa.EtaleSelmer.sRamifiedGaloisGroup K A₁)
    (x : Iwasawa.EtaleSelmer.maximalUnramifiedField K A₂) :
    ((sRamifiedGaloisEquivOfEq h g x :
      Iwasawa.EtaleSelmer.maximalUnramifiedField K A₂) : AlgebraicClosure K) =
      (g ⟨x.1, h ▸ x.2⟩ : AlgebraicClosure K) := by
  subst h
  rfl

private theorem sRamifiedGaloisEquivOfEq_mk {K : Type} [Field K]
    {A₁ A₂ : Set (HeightOneSpectrum (𝓞 K))} (h : A₁ = A₂)
    (σ : Field.absoluteGaloisGroup K) :
    sRamifiedGaloisEquivOfEq h (Iwasawa.EtaleSelmer.sRamifiedMk K A₁ σ) =
      Iwasawa.EtaleSelmer.sRamifiedMk K A₂ σ := by
  subst h
  rfl

private theorem isPrimitiveRoot_of_pow_prime {M : Type*} [CommMonoid M] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {ζ : M} (hpow : ζ ^ (ℓ ^ 1) = 1) (hne1 : ζ ≠ 1) :
    IsPrimitiveRoot ζ (ℓ ^ 1) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  have hdvd : orderOf ζ ∣ ℓ := by
    rw [← pow_one ℓ]
    exact orderOf_dvd_of_pow_eq_one hpow
  rcases (Nat.dvd_prime hℓ.out).mp hdvd with h1 | hℓ_eq
  · exact False.elim (hne1 (orderOf_eq_one_iff.mp h1))
  · rw [pow_one]
    exact hℓ_eq

private theorem adjoin_primRoot_finrank_dvd_totient (F₀ : Type) [Field F₀] [NumberField F₀]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ζ : AlgebraicClosure F₀} (hζ : IsPrimitiveRoot ζ ℓ) :
    Module.finrank F₀ ↥(IntermediateField.adjoin F₀ {ζ}) ∣ Nat.totient ℓ := by
  have hl_ne : ℓ ≠ 0 := hℓ.out.ne_zero
  have _ : NeZero ℓ := ⟨hl_ne⟩
  let E_alg : IntermediateField F₀ (AlgebraicClosure F₀) := IntermediateField.adjoin F₀ {ζ}
  let E : Type := ↥E_alg
  have _ : FiniteDimensional F₀ E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  let ζE : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self F₀ ζ⟩
  have hζE : IsPrimitiveRoot ζE ℓ :=
    ⟨Subtype.ext (by
      change ζ ^ ℓ = 1
      exact hζ.pow_eq_one),
     fun l hl ↦ hζ.dvd_of_pow_eq_one l (by
      have hval := congrArg (algebraMap E (AlgebraicClosure F₀)) hl
      rw [map_pow, map_one] at hval
      exact hval)⟩
  have hnormE : E_alg.fixingSubgroup.Normal :=
    ⟨fun σ hσ τ ⟨x, hx⟩ ↦ by
      have hmap : E_alg.map τ⁻¹.toAlgHom ≤ E_alg := by
        rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
          Set.singleton_subset_iff]
        have hpow : (τ⁻¹ ζ) ^ ℓ = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
        obtain ⟨k, _, hk⟩ := (hζ.isUnit_unit hl_ne).eq_pow_of_mem_rootsOfUnity
          (rootsOfUnity.mkOfPowEq (τ⁻¹ ζ) hpow).2
        rw [show τ⁻¹.toAlgHom ζ = ζ ^ k by simpa using congrArg Units.val hk.symm]
        exact pow_mem (IntermediateField.mem_adjoin_simple_self F₀ ζ) k
      have h1 : σ (τ⁻¹ x) = τ⁻¹ x := hσ ⟨τ⁻¹ x, hmap ⟨x, hx, rfl⟩⟩
      change τ (σ (τ⁻¹ x)) = x
      rw [h1]
      exact τ.apply_symm_apply x⟩
  have _ : E_alg.fixingSubgroup.Normal := hnormE
  have _ : IsGalois F₀ E := (InfiniteGalois.normal_iff_isGalois E_alg).mp hnormE
  let autHom : Gal(E/F₀) →* (ZMod ℓ)ˣ := hζE.autToPow F₀
  have haut_inj : Function.Injective autHom := fun σ₁ σ₂ h ↦ by
    have hpow : σ₁ ζE = σ₂ ζE := by
      rw [← hζE.autToPow_spec F₀ σ₁, ← hζE.autToPow_spec F₀ σ₂]
      exact congrArg (fun u : (ZMod ℓ)ˣ ↦ ζE ^ (u : ZMod ℓ).val) h
    let eqF : IntermediateField F₀ E :=
      { carrier := {x : E | σ₁ x = σ₂ x}
        add_mem' := fun {a b} ha hb ↦ by
          change σ₁ (a + b) = σ₂ (a + b)
          rw [map_add, map_add, ha, hb]
        zero_mem' := by
          change σ₁ 0 = σ₂ 0
          rw [map_zero, map_zero]
        mul_mem' := fun {a b} ha hb ↦ by
          change σ₁ (a * b) = σ₂ (a * b)
          rw [map_mul, map_mul, ha, hb]
        one_mem' := by
          change σ₁ 1 = σ₂ 1
          rw [map_one, map_one]
        inv_mem' := fun {a} ha ↦ by
          change σ₁ a⁻¹ = σ₂ a⁻¹
          rw [map_inv₀, map_inv₀, ha]
        algebraMap_mem' := fun c ↦ (σ₁.commutes c).trans (σ₂.commutes c).symm }
    have hle : E_alg ≤ eqF.map E_alg.val := by
      dsimp only [E_alg]
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨ζE, hpow, rfl⟩
    refine AlgEquiv.ext fun x ↦ ?_
    obtain ⟨y, hy, hyx⟩ := hle x.2
    exact (Subtype.ext hyx : y = x) ▸ hy
  rw [← IsGalois.card_aut_eq_finrank F₀ E]
  have hdvd_units : Nat.card autHom.range ∣ Nat.card (ZMod ℓ)ˣ :=
    Subgroup.card_subgroup_dvd_card autHom.range
  have hrange : Nat.card Gal(E/F₀) = Nat.card autHom.range :=
    Nat.card_congr (Equiv.ofInjective autHom haut_inj)
  have hunits : Nat.card (ZMod ℓ)ˣ = Nat.totient ℓ := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rwa [← hrange, hunits] at hdvd_units

private theorem kummerCoeff_smul_eq_self_of_primRoot (E : Type) [Field E]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [NeZero (ℓ ^ 1)] {ζE : E} (hζE : IsPrimitiveRoot ζE ℓ)
    (g : AbsoluteGaloisGroup E) (x : KummerCoeff E (ℓ ^ 1)) :
    g • x = x := by
  have hl_ne : ℓ ≠ 0 := hℓ.out.ne_zero
  let ζSepE : SeparableClosure E := algebraMap E (SeparableClosure E) ζE
  have hζSepE_ne0 : ζSepE ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective (algebraMap E (SeparableClosure E)))).mpr
      (hζE.ne_zero hl_ne)
  let uSepE : (SeparableClosure E)ˣ := Units.mk0 ζSepE hζSepE_ne0
  have huSepE_pow : uSepE ^ (ℓ ^ 1) = 1 := Units.ext <| by
    rw [pow_one, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hζE.pow_eq_one, map_one,
      Units.val_one]
  have huSepE_ne1 : uSepE ≠ 1 := fun h1 ↦
    hζE.ne_one hℓ.out.one_lt
      ((RingHom.injective (algebraMap E (SeparableClosure E))) (congrArg Units.val h1))
  have huSepE_prim : IsPrimitiveRoot uSepE (ℓ ^ 1) :=
    isPrimitiveRoot_of_pow_prime huSepE_pow huSepE_ne1
  obtain ⟨k, _, hk⟩ := huSepE_prim.eq_pow_of_mem_rootsOfUnity x.toMul.2
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change g ((x.toMul : (SeparableClosure E)ˣ) : SeparableClosure E) = _
  have hxk : ((x.toMul : (SeparableClosure E)ˣ) : SeparableClosure E) = ζSepE ^ k := by
    simpa [uSepE] using congrArg Units.val hk.symm
  rw [hxk, map_pow, g.commutes ζE]

private theorem exists_kummer_contraction_cyclotomic (E : Type) [Field E] [NumberField E]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [NeZero (ℓ ^ 1)] [Fact (1 < ℓ ^ 1)]
    {ζE : E} (hζE : IsPrimitiveRoot ζE ℓ)
    (wE : KummerCoeff E (ℓ ^ 1)) (hwE_ne : wE ≠ 0) :
    ∃ (_ : IsPrimitiveRoot (wE.toMul : (SeparableClosure E)ˣ) (ℓ ^ 1))
      (π_eqv : Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1) →+[AbsoluteGaloisGroup E]
        KummerCoeff E (ℓ ^ 1)),
      π_eqv (Iwasawa.ProjectiveGaloisSymbol.tmul E (ℓ ^ 1) wE wE) = wE := by
  let ζu_E : (SeparableClosure E)ˣ := (wE.toMul : (SeparableClosure E)ˣ)
  have hζu_prim : IsPrimitiveRoot ζu_E (ℓ ^ 1) :=
    isPrimitiveRoot_of_pow_prime ((mem_rootsOfUnity (ℓ ^ 1) ζu_E).mp wE.toMul.2)
      (fun h1 ↦ hwE_ne (Additive.toMul.injective (Subtype.ext h1)))
  have hGE_triv_sq : ∀ (g : AbsoluteGaloisGroup E)
      (t : Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1)), g • t = t :=
    fun g t ↦
      Iwasawa.ProjectiveGaloisSymbol.inductionOn E (ℓ ^ 1) (motive := fun w ↦ g • w = w) t
        (fun x y ↦ by
          rw [Iwasawa.ProjectiveGaloisSymbol.smul_tmul,
            kummerCoeff_smul_eq_self_of_primRoot E hζE,
            kummerCoeff_smul_eq_self_of_primRoot E hζE])
        (fun a b ha hb ↦ by rw [smul_add, ha, hb])
  have _ : Fact (Nat.Prime (ℓ ^ 1)) := ⟨(pow_one ℓ).symm ▸ hℓ.out⟩
  let eZ : ZMod (ℓ ^ 1) ≃+ KummerCoeff E (ℓ ^ 1) := hζu_prim.zmodEquivRootsOfUnity
  have heZ_one : eZ 1 = wE := by
    apply Additive.toMul.injective
    apply Subtype.ext
    have h1 := IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_natCast hζu_prim 1
    rw [Nat.cast_one] at h1
    exact h1.trans (pow_one ζu_E)
  let eSqZ : Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1) ≃+ ZMod (ℓ ^ 1) :=
    (Iwasawa.ProjectiveLimitComparison.modPowTwoEquivKummerTensorSquare ℓ E 1).symm.trans
      (Iwasawa.CyclotomicTwist.ModPowTateTwist.toZModAddEquiv
        (continuousLocalCyclotomicCharacter ℓ E) 2 1)
  let t₀ : Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1) :=
    Iwasawa.ProjectiveGaloisSymbol.tmul E (ℓ ^ 1) wE wE
  have ht₀_ne : t₀ ≠ 0 := fun ht0 ↦ by
    let ζE_gen := Iwasawa.ProjectiveLimitComparison.coherentKummerGen ℓ E 1
    obtain ⟨m, _, hm⟩ := hζu_prim.eq_pow_of_mem_rootsOfUnity ζE_gen.toMul.2
    have hm_wE : (m : ZMod (ℓ ^ 1)) • wE = ζE_gen := by
      rw [Nat.cast_smul_eq_nsmul]
      apply Additive.toMul.injective
      apply Subtype.ext
      rw [toMul_nsmul]
      exact hm
    have hgen_tmul0 : Iwasawa.ProjectiveGaloisSymbol.tmul E (ℓ ^ 1) ζE_gen ζE_gen = 0 := by
      rw [← hm_wE, Iwasawa.ProjectiveGaloisSymbol.smul_tmul_left_zmod,
        Iwasawa.ProjectiveGaloisSymbol.tmul_smul_right_zmod]
      change (m : ZMod (ℓ ^ 1)) • (m : ZMod (ℓ ^ 1)) • t₀ = 0
      rw [ht0, smul_zero, smul_zero]
    have h1_eq := Iwasawa.ProjectiveLimitComparison.modPowTwoEquivKummerTensorSquare_apply
      ℓ E 1 ⟨(1 : ZMod (ℓ ^ 1))⟩
    change Iwasawa.ProjectiveLimitComparison.modPowTwoEquivKummerTensorSquare ℓ E 1
      ⟨(1 : ZMod (ℓ ^ 1))⟩ = (1 : ZMod (ℓ ^ 1)) •
        Iwasawa.ProjectiveGaloisSymbol.tmul E (ℓ ^ 1) ζE_gen ζE_gen at h1_eq
    rw [hgen_tmul0, smul_zero] at h1_eq
    have hmk0 :=
      (Iwasawa.ProjectiveLimitComparison.modPowTwoEquivKummerTensorSquare ℓ E 1).map_eq_zero_iff.mp
        h1_eq
    exact one_ne_zero (congrArg Iwasawa.CyclotomicTwist.ModPowTateTwist.val hmk0)
  let c₀ : ZMod (ℓ ^ 1) := eSqZ t₀
  have hc₀_ne : c₀ ≠ 0 := fun hc0 ↦ ht₀_ne (eSqZ.map_eq_zero_iff.mp hc0)
  let π_add : Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1) →+
      KummerCoeff E (ℓ ^ 1) :=
    { toFun := fun t ↦ eZ (c₀⁻¹ * eSqZ t)
      map_zero' := by rw [map_zero, mul_zero, map_zero]
      map_add' := fun a b ↦ by rw [map_add, mul_add, map_add] }
  let π_eqv : Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1) →+[AbsoluteGaloisGroup E]
      KummerCoeff E (ℓ ^ 1) :=
    { π_add with
      map_smul' := fun g t ↦ by
        change π_add (g • t) = g • π_add t
        rw [hGE_triv_sq, kummerCoeff_smul_eq_self_of_primRoot E hζE] }
  refine ⟨hζu_prim, π_eqv, ?_⟩
  change eZ (c₀⁻¹ * c₀) = wE
  rw [inv_mul_cancel₀ hc₀_ne, heZ_one]

private def baseChangeSepClosureHom {F₀ : Type} [Field F₀] [NumberField F₀]
    {S : Set (HeightOneSpectrum (𝓞 F₀))} {E : Type} [Field E] [NumberField E] [Algebra F₀ E]
    (ι_MF : E →ₐ[F₀] ↥(Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S)) :
    SeparableClosure F₀ →ₐ[F₀] SeparableClosure E :=
  let eAlg := Iwasawa.EtaleSelmer.baseChangeAlgClosureEquiv ι_MF
  have _ : Algebra.IsSeparable E (AlgebraicClosure E) :=
    Algebra.IsSeparable.of_integral E (AlgebraicClosure E)
  { toFun := fun z ↦ ⟨eAlg.symm z.1, Algebra.IsSeparable.isSeparable E (eAlg.symm z.1)⟩
    map_one' := Subtype.ext (map_one eAlg.symm)
    map_mul' := fun a b ↦ Subtype.ext (map_mul eAlg.symm a.1 b.1)
    map_zero' := Subtype.ext (map_zero eAlg.symm)
    map_add' := fun a b ↦ Subtype.ext (map_add eAlg.symm a.1 b.1)
    commutes' := fun c₀ ↦ Subtype.ext <| eAlg.injective <| by
      rw [eAlg.apply_symm_apply]
      change algebraMap F₀ (AlgebraicClosure F₀) c₀ =
        eAlg (algebraMap E (AlgebraicClosure E) (algebraMap F₀ E c₀))
      rw [Iwasawa.EtaleSelmer.baseChangeAlgClosureEquiv_algebraMap, ι_MF.commutes]
      rfl }

private theorem coherentKummerBaseChange_ne_zero (F₀ : Type) [Field F₀] [NumberField F₀]
    {ℓ : ℕ} [Fact ℓ.Prime] [Fact (1 < ℓ ^ 1)]
    {S : Set (HeightOneSpectrum (𝓞 F₀))} {E : Type} [Field E] [NumberField E] [Algebra F₀ E]
    (ι_MF : E →ₐ[F₀] ↥(Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S)) :
    kummerCoeffBaseChange (ℓ ^ 1) (baseChangeSepClosureHom ι_MF)
      (Iwasawa.ProjectiveLimitComparison.coherentKummerGen ℓ F₀ 1) ≠ 0 := by
  intro hw0
  let eAlg := Iwasawa.EtaleSelmer.baseChangeAlgClosureEquiv ι_MF
  let ζc := Iwasawa.ProjectiveLimitComparison.coherentKummerGen ℓ F₀ 1
  have hval1 : (((ζc.toMul : (SeparableClosure F₀)ˣ) : SeparableClosure F₀) :
      AlgebraicClosure F₀) = 1 := by
    have hmul0 : ((kummerCoeffBaseChange (ℓ ^ 1) (baseChangeSepClosureHom ι_MF) ζc).toMul :
        (SeparableClosure E)ˣ) = 1 :=
      congrArg (fun u : KummerCoeff E (ℓ ^ 1) ↦ (u.toMul : (SeparableClosure E)ˣ)) hw0
    have hcoe0 := congrArg (fun u : (SeparableClosure E)ˣ ↦
      eAlg ((u : SeparableClosure E) : AlgebraicClosure E)) hmul0
    rw [Units.val_one, OneMemClass.coe_one, map_one, toMul_kummerCoeffBaseChange] at hcoe0
    change eAlg (eAlg.symm _) = 1 at hcoe0
    rwa [eAlg.apply_symm_apply] at hcoe0
  have hζc0 : ζc = 0 :=
    Additive.toMul.injective (Subtype.ext (Units.ext (Subtype.ext hval1)))
  have htm0 : Iwasawa.ProjectiveGaloisSymbol.tmul F₀ (ℓ ^ 1) ζc ζc = 0 := by
    apply (Iwasawa.ProjectiveGaloisSymbol.equivTensorProduct F₀ (ℓ ^ 1)).injective
    rw [map_zero]
    change ζc ⊗ₜ[ZMod (ℓ ^ 1)] ζc = 0
    rw [hζc0, TensorProduct.tmul_zero]
  have h1_eq := Iwasawa.ProjectiveLimitComparison.modPowTwoEquivKummerTensorSquare_apply
    ℓ F₀ 1 ⟨(1 : ZMod (ℓ ^ 1))⟩
  change Iwasawa.ProjectiveLimitComparison.modPowTwoEquivKummerTensorSquare ℓ F₀ 1
    ⟨(1 : ZMod (ℓ ^ 1))⟩ = (1 : ZMod (ℓ ^ 1)) • Iwasawa.ProjectiveGaloisSymbol.tmul F₀ (ℓ ^ 1)
      ζc ζc at h1_eq
  rw [htm0, smul_zero] at h1_eq
  have hmk0 : (⟨(1 : ZMod (ℓ ^ 1))⟩ :
      Iwasawa.CyclotomicTwist.ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ F₀) 2 1) = 0 :=
    (Iwasawa.ProjectiveLimitComparison.modPowTwoEquivKummerTensorSquare ℓ F₀ 1).map_eq_zero_iff.mp
      h1_eq
  exact one_ne_zero (congrArg Iwasawa.CyclotomicTwist.ModPowTateTwist.val hmk0)

private theorem galoisEquivOfEq_sRamifiedMk (F₀ : Type) [Field F₀]
    (S : Set (HeightOneSpectrum (𝓞 F₀))) (σ : Field.absoluteGaloisGroup F₀) :
    galoisEquivOfEq (sSup_unramifiedGenSet_eq_maximalUnramifiedField F₀ S)
        (Iwasawa.EtaleSelmer.sRamifiedMk F₀ S σ) =
      sSupMk F₀ S σ := by
  let σ_alg : Gal(AlgebraicClosure F₀/F₀) := σ
  let hFS_eq_MF := sSup_unramifiedGenSet_eq_maximalUnramifiedField F₀ S
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  rw [coe_galoisEquivOfEq_apply, sSupMk_apply]
  have hx_MF : x.1 ∈ Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S := hFS_eq_MF.le x.2
  have hsub_eq : (⟨x.1, hFS_eq_MF ▸ x.2⟩ :
      ↥(Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S)) = ⟨x.1, hx_MF⟩ := rfl
  rw [hsub_eq]
  have h1 : ((Iwasawa.EtaleSelmer.sRamifiedMk F₀ S σ ⟨x.1, hx_MF⟩ :
      ↥(Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S)) :
      AlgebraicClosure F₀) = σ_alg x.1 :=
    σ_alg.restrictNormal_commutes ↥(Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S) ⟨x.1, hx_MF⟩
  have h2 : (((AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet F₀ S))) σ_alg x :
      ↥(sSup (unramifiedGenSet F₀ S))) : AlgebraicClosure F₀) = σ_alg x.1 :=
    σ_alg.restrictNormal_commutes ↥(sSup (unramifiedGenSet F₀ S)) x
  exact h1.trans h2.symm

private theorem sRamified_modPow_trivial_on_fixingSubgroup
    (F₀ : Type) [Field F₀] [NumberField F₀] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ ^ 1)]
    (S : Set (HeightOneSpectrum (𝓞 F₀)))
    (hS_above : Iwasawa.primesAboveSet F₀ ℓ ⊆ S)
    (E : Type) [Field E] [NumberField E] [Algebra F₀ E]
    [Algebra.IsIntegral (𝓞 F₀) (𝓞 E)]
    (ι_MF : E →ₐ[F₀] ↥(Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S))
    {ζE : E} (hζE : IsPrimitiveRoot ζE ℓ)
    (T_star : Finset (HeightOneSpectrum (𝓞 E)))
    (hT_coe : (T_star : Set (HeightOneSpectrum (𝓞 E))) =
      HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S)
    (hTEℓ : Iwasawa.primesAboveSet E ℓ ⊆ (T_star : Set (HeightOneSpectrum (𝓞 E))))
    {wE : KummerCoeff E (ℓ ^ 1)}
    (hζu_prim : IsPrimitiveRoot (wE.toMul : (SeparableClosure E)ˣ) (ℓ ^ 1)) :
    (∀ (g : Iwasawa.EtaleSelmer.sRamifiedGaloisGroup E (T_star : Set (HeightOneSpectrum (𝓞 E))))
        (x : Iwasawa.CyclotomicTwist.ModPowTateTwist
          (Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar ℓ E
            (T_star : Set (HeightOneSpectrum (𝓞 E))) hTEℓ) 1 1),
      g • x = x) ∧
    (∀ (u : ι_MF.fieldRange.fixingSubgroup)
        (x : Iwasawa.CyclotomicTwist.ModPowTateTwist
          (Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar ℓ F₀ S hS_above) 2 1),
      u • x = x) := by
  let χ_E := Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar ℓ E
    (T_star : Set (HeightOneSpectrum (𝓞 E))) hTEℓ
  let χ_MF := Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar ℓ F₀ S hS_above
  have hTEℓ_raw : Iwasawa.primesAboveSet E ℓ ⊆ HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S := by
    rwa [← hT_coe]
  have hχE_triv :
      ∀ (g : Iwasawa.EtaleSelmer.sRamifiedGaloisGroup E (T_star : Set (HeightOneSpectrum (𝓞 E))))
        (x : Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1), g • x = x := fun g x ↦ by
    let eQ := Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E
      (T_star : Set (HeightOneSpectrum (𝓞 E)))
    obtain ⟨gE, hgE⟩ := QuotientGroup.mk_surjective (eQ.symm g)
    have hg_eq : eQ (gE : AbsoluteGaloisGroup E ⧸ _) = g := by
      rw [hgE, eQ.apply_symm_apply]
    rw [← hg_eq]
    apply (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζu_prim).injective
    rw [Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff_smul]
    have hq_eq : (gE : AbsoluteGaloisGroup E ⧸ _) =
        (Iwasawa.EtaleSelmer.separableUnramifiedFixingSubgroup E
          (T_star : Set (HeightOneSpectrum (𝓞 E)))).quotientMkContinuousMonoidHom gE :=
      (Subgroup.quotientMkContinuousMonoidHom_apply _ gE).symm
    rw [hq_eq]
    exact Subtype.ext
      (((Iwasawa.EtaleSelmer.separableUnramifiedFixingSubgroup E
          (T_star : Set (HeightOneSpectrum (𝓞 E)))).fixedPoints_subtype_quotientMk_smul gE _).trans
        (kummerCoeff_smul_eq_self_of_primRoot E hζE gE _))
  refine ⟨hχE_triv, fun u x ↦ ?_⟩
  have hχE_val_one :
      ∀ g : Iwasawa.EtaleSelmer.sRamifiedGaloisGroup E (T_star : Set (HeightOneSpectrum (𝓞 E))),
        (χ_E g : ℤ_[ℓ]).toZModPow 1 = 1 := fun g ↦ by
    have h1 := congrArg Iwasawa.CyclotomicTwist.ModPowTateTwist.val
      (hχE_triv g ⟨(1 : ZMod (ℓ ^ 1))⟩)
    rw [Iwasawa.CyclotomicTwist.ModPowTateTwist.val_smul,
      charScalar_apply, Iwasawa.CyclotomicTwist.charPow_apply, zpow_one, mul_one] at h1
    exact h1
  have hχU_val_one : (χ_MF u.1 : ℤ_[ℓ]).toZModPow 1 = 1 := by
    have hc := Iwasawa.EtaleSelmer.unramifiedOutsideBaseChangeEquiv_cyclotomicChar
      hS_above ι_MF hTEℓ_raw u
    let g_raw := Iwasawa.EtaleSelmer.unramifiedOutsideBaseChangeEquiv ι_MF u
    obtain ⟨σE, hσE⟩ := Iwasawa.EtaleSelmer.surjective_sRamifiedMk E
      (HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S) g_raw
    have hmk_eq : sRamifiedGaloisEquivOfEq hT_coe.symm g_raw =
        Iwasawa.EtaleSelmer.sRamifiedMk E (T_star : Set (HeightOneSpectrum (𝓞 E))) σE :=
      (congrArg (sRamifiedGaloisEquivOfEq hT_coe.symm) hσE.symm).trans
        (sRamifiedGaloisEquivOfEq_mk hT_coe.symm σE)
    have h1 := hχE_val_one (sRamifiedGaloisEquivOfEq hT_coe.symm g_raw)
    have hchr : χ_E (sRamifiedGaloisEquivOfEq hT_coe.symm g_raw) =
        Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar ℓ E _ hTEℓ_raw g_raw :=
      (congrArg χ_E hmk_eq).trans
        ((Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar_mk ℓ E _ hTEℓ σE).trans
          ((Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar_mk ℓ E _ hTEℓ_raw σE).symm.trans
            (congrArg (Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar ℓ E _ hTEℓ_raw) hσE)))
    exact (congrArg (fun u₀ : ℤ_[ℓ]ˣ ↦ (u₀ : ℤ_[ℓ]).toZModPow 1) (hc.symm.trans hchr.symm)).trans h1
  apply Iwasawa.CyclotomicTwist.ModPowTateTwist.ext
  change (u.1 • x).val = x.val
  rw [Iwasawa.CyclotomicTwist.ModPowTateTwist.val_smul,
    charScalar_apply, Iwasawa.CyclotomicTwist.charPow_apply,
    zpow_two, Units.val_mul, map_mul, hχU_val_one, one_mul, one_mul]

private theorem galoisEquiv_baseChange_action_link
    (F₀ : Type) [Field F₀] [NumberField F₀] (S : Set (HeightOneSpectrum (𝓞 F₀)))
    (E : Type) [Field E] [NumberField E] [Algebra F₀ E]
    [Algebra.IsIntegral (𝓞 F₀) (𝓞 E)]
    (ι_MF : E →ₐ[F₀] ↥(Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S))
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (hT_coe : T = HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S)
    (gE : AbsoluteGaloisGroup E) :
    galoisEquivOfEq (sSup_unramifiedGenSet_eq_maximalUnramifiedField F₀ S)
      ((((Iwasawa.EtaleSelmer.unramifiedOutsideBaseChangeEquiv ι_MF).trans
          (sRamifiedGaloisEquivOfEq hT_coe.symm)).symm
        (Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E T
          (gE : AbsoluteGaloisGroup E ⧸
            Iwasawa.EtaleSelmer.separableUnramifiedFixingSubgroup E T))).1) =
    sSupMk F₀ S ((absoluteGaloisGroupRestrictEquiv F₀).symm
      (absoluteGaloisGroupMap (baseChangeSepClosureHom ι_MF) gE)) := by
  subst hT_coe
  have _ : Algebra.IsSeparable F₀ (AlgebraicClosure F₀) :=
    Algebra.IsSeparable.of_integral F₀ (AlgebraicClosure F₀)
  let eAlg := Iwasawa.EtaleSelmer.baseChangeAlgClosureEquiv ι_MF
  let τ_EF := baseChangeSepClosureHom ι_MF
  let hFS_eq_MF := sSup_unramifiedGenSet_eq_maximalUnramifiedField F₀ S
  apply AlgEquiv.ext
  intro z
  apply Subtype.ext
  rw [Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv_mk]
  let σE : Gal(AlgebraicClosure E/E) := (absoluteGaloisGroupRestrictEquiv E).symm gE
  have hsymm_coe : ∀ m : ↥(Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S),
      (((((Iwasawa.EtaleSelmer.unramifiedOutsideBaseChangeEquiv ι_MF).symm
        (Iwasawa.EtaleSelmer.sRamifiedMk E
          (HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S)
          ((absoluteGaloisGroupRestrictEquiv E).symm gE))).1 m :
        ↥(Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S)) : AlgebraicClosure F₀)) =
      eAlg (σE (eAlg.symm m.1)) := fun m ↦ by
    change ((Iwasawa.EtaleSelmer.baseChangeMaximalFieldEquiv ι_MF
      (Iwasawa.EtaleSelmer.sRamifiedMk E (HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S)
        ((absoluteGaloisGroupRestrictEquiv E).symm gE)
        ((Iwasawa.EtaleSelmer.baseChangeMaximalFieldEquiv ι_MF).symm m)) : _) :
        AlgebraicClosure F₀) = _
    rw [Iwasawa.EtaleSelmer.baseChangeMaximalFieldEquiv_coe]
    exact congrArg eAlg (σE.restrictNormal_commutes
      (Iwasawa.EtaleSelmer.maximalUnramifiedField E
        (HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S)) _)
  change (((galoisEquivOfEq hFS_eq_MF
      (((Iwasawa.EtaleSelmer.unramifiedOutsideBaseChangeEquiv ι_MF).symm
        (Iwasawa.EtaleSelmer.sRamifiedMk E
          (HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S)
          ((absoluteGaloisGroupRestrictEquiv E).symm gE))).1)) z : _) :
      AlgebraicClosure F₀) = _
  rw [coe_galoisEquivOfEq_apply, hsymm_coe ⟨z.1, hFS_eq_MF ▸ z.2⟩]
  let gF_sep := absoluteGaloisGroupMap τ_EF gE
  let gF_alg : Gal(AlgebraicClosure F₀/F₀) :=
    (absoluteGaloisGroupRestrictEquiv F₀).symm gF_sep
  have hrhs : ((sSupMk F₀ S ((absoluteGaloisGroupRestrictEquiv F₀).symm gF_sep) z :
      ↥(sSup (unramifiedGenSet F₀ S))) : AlgebraicClosure F₀) = gF_alg z.1 :=
    gF_alg.restrictNormal_commutes ↥(sSup (unramifiedGenSet F₀ S)) z
  rw [hrhs]
  have hgF_coe : gF_alg z.1 =
      (gF_sep ⟨z.1, Algebra.IsSeparable.isSeparable F₀ z.1⟩ : AlgebraicClosure F₀) :=
    absoluteGaloisGroupRestrictEquiv_symm_apply_coe F₀ gF_sep
      ⟨z.1, Algebra.IsSeparable.isSeparable F₀ z.1⟩
  rw [hgF_coe]
  have hcomm := congrArg (fun u : SeparableClosure E ↦ eAlg (u : AlgebraicClosure E))
    (absoluteGaloisGroupMap_commutes τ_EF gE ⟨z.1, Algebra.IsSeparable.isSeparable F₀ z.1⟩)
  have hτ_lhs : eAlg ((τ_EF (gF_sep ⟨z.1, Algebra.IsSeparable.isSeparable F₀ z.1⟩) :
      SeparableClosure E) : AlgebraicClosure E) =
      (gF_sep ⟨z.1, Algebra.IsSeparable.isSeparable F₀ z.1⟩ : AlgebraicClosure F₀) :=
    eAlg.apply_symm_apply _
  rw [hτ_lhs] at hcomm
  have hgE_coe : ((gE (τ_EF ⟨z.1, Algebra.IsSeparable.isSeparable F₀ z.1⟩) :
      SeparableClosure E) : AlgebraicClosure E) =
      σE (eAlg.symm z.1) :=
    (absoluteGaloisGroupRestrictEquiv_symm_apply_coe E gE
      (τ_EF ⟨z.1, Algebra.IsSeparable.isSeparable F₀ z.1⟩)).symm
  rw [hgE_coe] at hcomm
  exact hcomm.symm

private theorem eq_zero_of_map2_modPowOne_eq_zero
    {E : Type} [Field E] [NumberField E] {ℓ : ℕ} [Fact ℓ.Prime]
    (T_star : Finset (HeightOneSpectrum (𝓞 E)))
    (hTEℓ : Iwasawa.primesAboveSet E ℓ ⊆ (T_star : Set (HeightOneSpectrum (𝓞 E))))
    [Subsingleton (ClassGroup ((T_star : Set (HeightOneSpectrum (𝓞 E))).integer E))]
    {ζ : (SeparableClosure E)ˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ 1))
    (hsmul_comp : ∀ (g : AbsoluteGaloisGroup E)
      (x : Iwasawa.CyclotomicTwist.ModPowTateTwist
        (Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar ℓ E
          (T_star : Set (HeightOneSpectrum (𝓞 E))) hTEℓ) 1 1),
      ((FixedPoints.addSubgroup
          (Iwasawa.EtaleSelmer.separableUnramifiedFixingSubgroup E
            (T_star : Set (HeightOneSpectrum (𝓞 E))))
          (KummerCoeff E (ℓ ^ 1))).subtype.comp
        (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζ).toAddMonoidHom)
        (((Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E
            (T_star : Set (HeightOneSpectrum (𝓞 E))) :
            (AbsoluteGaloisGroup E ⧸
              Iwasawa.EtaleSelmer.separableUnramifiedFixingSubgroup E
                (T_star : Set (HeightOneSpectrum (𝓞 E)))) →ₜ*
              Iwasawa.EtaleSelmer.sRamifiedGaloisGroup E
                (T_star : Set (HeightOneSpectrum (𝓞 E)))).comp
          (Subgroup.quotientMkContinuousMonoidHom
            (Iwasawa.EtaleSelmer.separableUnramifiedFixingSubgroup E
              (T_star : Set (HeightOneSpectrum (𝓞 E)))))) g • x) =
      g • ((FixedPoints.addSubgroup
          (Iwasawa.EtaleSelmer.separableUnramifiedFixingSubgroup E
            (T_star : Set (HeightOneSpectrum (𝓞 E))))
          (KummerCoeff E (ℓ ^ 1))).subtype.comp
        (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζ).toAddMonoidHom) x)
    {w : H2 (Iwasawa.EtaleSelmer.sRamifiedGaloisGroup E
        (T_star : Set (HeightOneSpectrum (𝓞 E))))
      (Iwasawa.CyclotomicTwist.ModPowTateTwist
        (Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar ℓ E
          (T_star : Set (HeightOneSpectrum (𝓞 E))) hTEℓ) 1 1)}
    (hw : explicitMap2
      (Iwasawa.EtaleSelmer.sRamifiedGaloisGroup E (T_star : Set (HeightOneSpectrum (𝓞 E))))
      (Iwasawa.CyclotomicTwist.ModPowTateTwist
        (Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar ℓ E
          (T_star : Set (HeightOneSpectrum (𝓞 E))) hTEℓ) 1 1)
      (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
      ((Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E
          (T_star : Set (HeightOneSpectrum (𝓞 E))) :
          (AbsoluteGaloisGroup E ⧸
            Iwasawa.EtaleSelmer.separableUnramifiedFixingSubgroup E
              (T_star : Set (HeightOneSpectrum (𝓞 E)))) →ₜ*
            Iwasawa.EtaleSelmer.sRamifiedGaloisGroup E
              (T_star : Set (HeightOneSpectrum (𝓞 E)))).comp
        (Subgroup.quotientMkContinuousMonoidHom
          (Iwasawa.EtaleSelmer.separableUnramifiedFixingSubgroup E
            (T_star : Set (HeightOneSpectrum (𝓞 E))))))
      ((FixedPoints.addSubgroup
          (Iwasawa.EtaleSelmer.separableUnramifiedFixingSubgroup E
            (T_star : Set (HeightOneSpectrum (𝓞 E))))
          (KummerCoeff E (ℓ ^ 1))).subtype.comp
        (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζ).toAddMonoidHom)
      continuous_of_discreteTopology hsmul_comp w = 0) :
    w = 0 := by
  refine (Iwasawa.EtaleSelmer.h2ModPowOneToUnramifiedKummer_eq_zero_iff T_star hTEℓ 1 hζ w).mp
    (Subtype.ext ?_)
  refine QuotientAddGroup.induction_on w (fun c₃ hw3 ↦ ?_) hw
  let N_T := Iwasawa.EtaleSelmer.separableUnramifiedFixingSubgroup E
    (T_star : Set (HeightOneSpectrum (𝓞 E)))
  let M_fix := FixedPoints.addSubgroup N_T (KummerCoeff E (ℓ ^ 1))
  let c₄ := cocyclesMap2 _ _ (AbsoluteGaloisGroup E ⧸ N_T) M_fix
    (Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E
      (T_star : Set (HeightOneSpectrum (𝓞 E))))
    (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζ).toAddMonoidHom
    continuous_of_discreteTopology
    (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff_smul hTEℓ 1 hζ) c₃
  let c₅ := cocyclesMap2 (AbsoluteGaloisGroup E ⧸ N_T) M_fix
    (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
    (Subgroup.quotientMkContinuousMonoidHom N_T) M_fix.subtype
    (continuous_fixedPoints_addSubgroup_subtype _ _ N_T)
    N_T.fixedPoints_subtype_quotientMk_smul c₄
  let c₅' := cocyclesMap2 _ _ (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
    ((Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E
        (T_star : Set (HeightOneSpectrum (𝓞 E))) :
        (AbsoluteGaloisGroup E ⧸ N_T) →ₜ*
          Iwasawa.EtaleSelmer.sRamifiedGaloisGroup E
            (T_star : Set (HeightOneSpectrum (𝓞 E)))).comp
      (Subgroup.quotientMkContinuousMonoidHom N_T))
    (M_fix.subtype.comp
      (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζ).toAddMonoidHom)
    continuous_of_discreteTopology hsmul_comp c₃
  let G_E := Iwasawa.EtaleSelmer.sRamifiedGaloisGroup E (T_star : Set (HeightOneSpectrum (𝓞 E)))
  let χ_E := Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar ℓ E
    (T_star : Set (HeightOneSpectrum (𝓞 E))) hTEℓ
  have h1 : (Iwasawa.EtaleSelmer.h2ModPowOneToUnramifiedKummer T_star hTEℓ 1 hζ
      (c₃ : H2 G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1))).1 = (c₅ : H2 _ _) := by
    have hdef : (Iwasawa.EtaleSelmer.h2ModPowOneToUnramifiedKummer T_star hTEℓ 1 hζ
        (c₃ : H2 G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1))).1 =
      explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) N_T
        ((explicitMap2Equiv G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1)
          (AbsoluteGaloisGroup E ⧸ N_T) M_fix
          (Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E
            (T_star : Set (HeightOneSpectrum (𝓞 E))))
          (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζ)
          continuous_of_discreteTopology continuous_of_discreteTopology
          (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff_smul hTEℓ 1 hζ))
          (c₃ : H2 G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1))) := rfl
    exact hdef.trans ((congrArg (explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) N_T)
      ((explicitMap2Equiv_apply G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1)
        (AbsoluteGaloisGroup E ⧸ N_T) M_fix
        (Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E
          (T_star : Set (HeightOneSpectrum (𝓞 E))))
        (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζ)
        continuous_of_discreteTopology continuous_of_discreteTopology
        (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff_smul hTEℓ 1 hζ) (c₃ : H2 _ _)).trans
        (explicitMap2_mk G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1)
          (AbsoluteGaloisGroup E ⧸ N_T) M_fix
          (Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E
            (T_star : Set (HeightOneSpectrum (𝓞 E))))
          (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζ).toAddMonoidHom
          continuous_of_discreteTopology
          (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff_smul hTEℓ 1 hζ) c₃))).trans
      (explicitInfl2_mk _ _ N_T c₄))
  have h2 := explicitMap2_mk _ _ (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
    ((Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E
        (T_star : Set (HeightOneSpectrum (𝓞 E))) :
        (AbsoluteGaloisGroup E ⧸ N_T) →ₜ*
          Iwasawa.EtaleSelmer.sRamifiedGaloisGroup E
            (T_star : Set (HeightOneSpectrum (𝓞 E)))).comp
      (Subgroup.quotientMkContinuousMonoidHom N_T))
    (M_fix.subtype.comp
      (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζ).toAddMonoidHom)
    continuous_of_discreteTopology hsmul_comp c₃
  have hc_eq : c₅ = c₅' := Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦
    (cocyclesMap2_apply (AbsoluteGaloisGroup E ⧸ N_T) M_fix
      (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
      (Subgroup.quotientMkContinuousMonoidHom N_T) M_fix.subtype
      (continuous_fixedPoints_addSubgroup_subtype _ _ N_T)
      N_T.fixedPoints_subtype_quotientMk_smul c₄ g₁ g₂).trans
      ((congrArg M_fix.subtype (cocyclesMap2_apply G_E
        (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1)
        (AbsoluteGaloisGroup E ⧸ N_T) M_fix
        (Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E
          (T_star : Set (HeightOneSpectrum (𝓞 E))))
        (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζ).toAddMonoidHom
        continuous_of_discreteTopology
        (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff_smul hTEℓ 1 hζ) c₃
        (N_T.quotientMkContinuousMonoidHom g₁) (N_T.quotientMkContinuousMonoidHom g₂))).trans
        (cocyclesMap2_apply G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1)
          (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
          ((Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E
              (T_star : Set (HeightOneSpectrum (𝓞 E))) :
              (AbsoluteGaloisGroup E ⧸ N_T) →ₜ* G_E).comp
            (Subgroup.quotientMkContinuousMonoidHom N_T))
          (M_fix.subtype.comp
            (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζ).toAddMonoidHom)
          continuous_of_discreteTopology hsmul_comp c₃ g₁ g₂).symm))
  exact h1.trans ((congrArg (fun z : Z2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) ↦
    (z : H2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)))) hc_eq).trans (h2.symm.trans hw3))

private theorem h2ModPowOne_res_eq_zero_of_kummer_zero
    (F₀ : Type) [Field F₀] [NumberField F₀] {ℓ : ℕ} [Fact ℓ.Prime]
    [NeZero ℓ] [NeZero (ℓ ^ 1)] [Fact (Nat.Prime (ℓ ^ 1))]
    (S : Set (HeightOneSpectrum (𝓞 F₀))) (hS_div : primeDivisorsSet F₀ ℓ ⊆ S)
    {G_MF : Type} [Group G_MF] [TopologicalSpace G_MF] [IsTopologicalGroup G_MF]
    (χ_MF : G_MF →ₜ* ℤ_[ℓ]ˣ) (U : Subgroup G_MF)
    (eGMF : G_MF ≃ₜ* Gal(↥(sSup (unramifiedGenSet F₀ S))/F₀))
    (eCoeffMF : Iwasawa.CyclotomicTwist.ModPowTateTwist (sSupCyclotomicChar ℓ F₀ S hS_div) 2 1 ≃+
      Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1)
    (heCoeffMF_val : ∀ x, (eCoeffMF x).val = x.val)
    (heCoeffMF_smul : ∀ (g : G_MF)
      (x : Iwasawa.CyclotomicTwist.ModPowTateTwist (sSupCyclotomicChar ℓ F₀ S hS_div) 2 1),
      eCoeffMF (eGMF g • x) = g • eCoeffMF x)
    (E : Type) [Field E] [NumberField E] [Algebra F₀ E]
    {G_E : Type} [Group G_E] [TopologicalSpace G_E] [IsTopologicalGroup G_E]
    (χ_E : G_E →ₜ* ℤ_[ℓ]ˣ)
    (eG_UE : U ≃ₜ* G_E)
    (eCoeffUE : Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1 ≃+
      Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1)
    (heCoeffUE_val : ∀ x, (eCoeffUE x).val = x.val)
    (heCoeffUE_smul : ∀ (g : G_E) (x : Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1),
      eCoeffUE (eG_UE.symm g • x) = g • eCoeffUE x)
    (qE : AbsoluteGaloisGroup E →ₜ* G_E)
    (τ_EF : SeparableClosure F₀ →ₐ[F₀] SeparableClosure E)
    {wE : KummerCoeff E (ℓ ^ 1)}
    (hwE : wE = kummerCoeffBaseChange (ℓ ^ 1) τ_EF
      (Iwasawa.ProjectiveLimitComparison.coherentKummerGen ℓ F₀ 1))
    (hζu_prim : IsPrimitiveRoot (wE.toMul : (SeparableClosure E)ˣ) (ℓ ^ 1))
    (jE : Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1 →+ KummerCoeff E (ℓ ^ 1))
    (hjE_val : ∀ x, jE x = hζu_prim.zmodEquivRootsOfUnity x.val)
    (hjE_smul : ∀ (g : AbsoluteGaloisGroup E)
      (x : Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1),
      jE (qE g • x) = g • jE x)
    (π_eqv : Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1) →+[AbsoluteGaloisGroup E]
      KummerCoeff E (ℓ ^ 1))
    (hπ_tmul : π_eqv (Iwasawa.ProjectiveGaloisSymbol.tmul E (ℓ ^ 1) wE wE) = wE)
    (hact : ∀ gE : AbsoluteGaloisGroup E,
      eGMF (eG_UE.symm (qE gE)).1 =
      sSupMk F₀ S ((absoluteGaloisGroupRestrictEquiv F₀).symm (absoluteGaloisGroupMap τ_EF gE)))
    {y : H2 Gal(↥(sSup (unramifiedGenSet F₀ S))/F₀)
      (Iwasawa.CyclotomicTwist.ModPowTateTwist (sSupCyclotomicChar ℓ F₀ S hS_div) 2 1)}
    (hy : Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀ S hS_div 1 y = 0) :
    explicitMap2 G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1)
      (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
      qE jE continuous_of_discreteTopology hjE_smul
      (explicitMap2Equiv U (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1)
        G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1)
        eG_UE.symm eCoeffUE continuous_of_discreteTopology continuous_of_discreteTopology
        heCoeffUE_smul
        (explicitRes2 G_MF (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1) U
          (explicitMap2Equiv Gal(↥(sSup (unramifiedGenSet F₀ S))/F₀)
            (Iwasawa.CyclotomicTwist.ModPowTateTwist (sSupCyclotomicChar ℓ F₀ S hS_div) 2 1)
            G_MF (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1)
            eGMF eCoeffMF continuous_of_discreteTopology continuous_of_discreteTopology
            heCoeffMF_smul y))) = 0 := by
  let χ_FS := sSupCyclotomicChar ℓ F₀ S hS_div
  let eH2MF := explicitMap2Equiv Gal(↥(sSup (unramifiedGenSet F₀ S))/F₀)
    (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_FS 2 1) G_MF
    (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1) eGMF eCoeffMF
    continuous_of_discreteTopology continuous_of_discreteTopology heCoeffMF_smul
  let eH2UE := explicitMap2Equiv U (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1)
    G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1) eG_UE.symm eCoeffUE
    continuous_of_discreteTopology continuous_of_discreteTopology heCoeffUE_smul
  let eZ : ZMod (ℓ ^ 1) ≃+ KummerCoeff E (ℓ ^ 1) := hζu_prim.zmodEquivRootsOfUnity
  have heZ_one : eZ 1 = wE := by
    apply Additive.toMul.injective
    apply Subtype.ext
    have h1 := IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_natCast hζu_prim 1
    rw [Nat.cast_one] at h1
    exact h1.trans (pow_one (wE.toMul : (SeparableClosure E)ˣ))
  refine QuotientAddGroup.induction_on y (fun c hc0 ↦ ?_) hy
  obtain ⟨cK, hcK_eq, hcK_val⟩ :=
    Iwasawa.ProjectiveLimitComparison.exists_rep_sSupH2ToKummerLevel_mk ℓ F₀ S hS_div 1 c
  have hcK0 : (cK : H2 (AbsoluteGaloisGroup F₀)
      (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare F₀ (ℓ ^ 1))) = 0 := hcK_eq.symm.trans hc0
  have hpull0 : explicitCoeff2 (AbsoluteGaloisGroup E)
      (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1)) π_eqv
      continuous_of_discreteTopology
      (Iwasawa.ProjectiveGaloisSymbol.cohomBaseChange (ℓ ^ 1) τ_EF (cK : H2 _ _)) = 0 := by
    rw [hcK0, map_zero, map_zero]
  let c₁ := cocyclesMap2 Gal(↥(sSup (unramifiedGenSet F₀ S))/F₀)
    (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_FS 2 1)
    G_MF (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1)
    eGMF eCoeffMF.toAddMonoidHom continuous_of_discreteTopology heCoeffMF_smul c
  have he1 : eH2MF (c : H2 _ _) = (c₁ : H2 _ _) :=
    (explicitMap2Equiv_apply _ _ _ _ _ _ _ _ _ _).trans (explicitMap2_mk _ _ _ _ _ _ _ _ c)
  let c₂ := cocyclesMap2 G_MF (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1)
    U (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1)
    (ContinuousMonoidHom.subgroupSubtype U) (AddMonoidHom.id _)
    continuous_of_discreteTopology (fun _ _ ↦ rfl) c₁
  have he2 : explicitRes2 G_MF (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1) U
      (eH2MF (c : H2 _ _)) = (c₂ : H2 _ _) :=
    (congrArg _ he1).trans ((DFunLike.congr_fun
      (explicitRes2_eq_explicitMap2 G_MF
        (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1) U)
      (c₁ : H2 G_MF (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1))).trans
      (explicitMap2_mk _ _ _ _ _ _ _ _ c₁))
  let c₃ := cocyclesMap2 U (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1)
    G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1)
    eG_UE.symm eCoeffUE.toAddMonoidHom continuous_of_discreteTopology heCoeffUE_smul c₂
  have he3 : eH2UE (explicitRes2 G_MF (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1) U
      (eH2MF (c : H2 _ _))) = (c₃ : H2 _ _) :=
    (congrArg _ he2).trans ((explicitMap2Equiv_apply _ _ _ _ _ _ _ _ _ _).trans
      (explicitMap2_mk _ _ _ _ _ _ _ _ c₂))
  let c₅ := cocyclesMap2 G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1)
    (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
    qE jE continuous_of_discreteTopology hjE_smul c₃
  have heL : explicitMap2 G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1)
      (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
      qE jE continuous_of_discreteTopology hjE_smul
      (eH2UE (explicitRes2 G_MF (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1) U
        (eH2MF (c : H2 _ _)))) = (c₅ : H2 _ _) :=
    (congrArg _ he3).trans (explicitMap2_mk _ _ _ _ _ _ _ _ c₃)
  let cR₁ := cocyclesMap2 (AbsoluteGaloisGroup F₀)
    (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare F₀ (ℓ ^ 1))
    (AbsoluteGaloisGroup E)
    (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1))
    (absoluteGaloisGroupMap τ_EF)
    (Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange (ℓ ^ 1) τ_EF)
    continuous_of_discreteTopology
    (Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange_smul (ℓ ^ 1) τ_EF) cK
  let cR₂ := cocyclesMap2 (AbsoluteGaloisGroup E)
    (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1))
    (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
    (ContinuousMonoidHom.id _) π_eqv.toAddMonoidHom continuous_of_discreteTopology
    (fun g t ↦ π_eqv.map_smul g t) cR₁
  have heR : explicitCoeff2 (AbsoluteGaloisGroup E)
      (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1)) π_eqv
      continuous_of_discreteTopology
      (Iwasawa.ProjectiveGaloisSymbol.cohomBaseChange (ℓ ^ 1) τ_EF (cK : H2 _ _)) =
      (cR₂ : H2 _ _) := by
    have hs1 := congrArg (explicitCoeff2 (AbsoluteGaloisGroup E)
      (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1)) π_eqv
      continuous_of_discreteTopology)
      ((DFunLike.congr_fun (Iwasawa.ProjectiveGaloisSymbol.cohomBaseChange_def (ℓ ^ 1) τ_EF)
        (cK : H2 _ _)).trans (explicitMap2_mk _ _ _ _ _ _ _ _ cK))
    exact hs1.trans (explicitCoeff2_mk _ _ π_eqv continuous_of_discreteTopology cR₁)
  have hc5_eq_cR2 : (c₅ : H2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))) =
      (cR₂ : H2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))) := by
    refine congrArg (fun z : Z2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) ↦
      (z : H2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))))
      (Subtype.ext (funext fun ⟨gE, hE⟩ ↦ ?_))
    have hl_eval : c₅.1 (gE, hE) =
        eZ (c.1 (eGMF (eG_UE.symm (qE gE)).1, eGMF (eG_UE.symm (qE hE)).1)).val := by
      have s4 := cocyclesMap2_apply G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1)
        (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
        qE jE continuous_of_discreteTopology hjE_smul c₃ gE hE
      have s3 := cocyclesMap2_apply U (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1)
        G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1)
        eG_UE.symm eCoeffUE.toAddMonoidHom continuous_of_discreteTopology heCoeffUE_smul c₂
        (qE gE) (qE hE)
      have s2 := cocyclesMap2_apply G_MF (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1)
        U (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1)
        (ContinuousMonoidHom.subgroupSubtype U) (AddMonoidHom.id _)
        continuous_of_discreteTopology (fun _ _ ↦ rfl) c₁ (eG_UE.symm (qE gE)) (eG_UE.symm (qE hE))
      have s1 := cocyclesMap2_apply Gal(↥(sSup (unramifiedGenSet F₀ S))/F₀)
        (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_FS 2 1)
        G_MF (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1)
        eGMF eCoeffMF.toAddMonoidHom continuous_of_discreteTopology heCoeffMF_smul c
        (eG_UE.symm (qE gE)).1 (eG_UE.symm (qE hE)).1
      exact s4.trans
        ((hjE_val _).trans (congrArg eZ
          ((congrArg Iwasawa.CyclotomicTwist.ModPowTateTwist.val s3).trans
            ((heCoeffUE_val _).trans
              ((congrArg Iwasawa.CyclotomicTwist.ModPowTateTwist.val s2).trans
                ((congrArg Iwasawa.CyclotomicTwist.ModPowTateTwist.val s1).trans
                  (heCoeffMF_val _)))))))
    have hr_eval : cR₂.1 (gE, hE) =
        π_eqv (Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange (ℓ ^ 1) τ_EF
          (cK.1 (absoluteGaloisGroupMap τ_EF gE, absoluteGaloisGroupMap τ_EF hE))) :=
      (cocyclesMap2_apply (AbsoluteGaloisGroup E)
        (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1))
        (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
        (ContinuousMonoidHom.id _) π_eqv.toAddMonoidHom continuous_of_discreteTopology
        (fun g t ↦ π_eqv.map_smul g t) cR₁ gE hE).trans
        (congrArg π_eqv (cocyclesMap2_apply (AbsoluteGaloisGroup F₀)
          (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare F₀ (ℓ ^ 1))
          (AbsoluteGaloisGroup E)
          (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare E (ℓ ^ 1))
          (absoluteGaloisGroupMap τ_EF)
          (Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange (ℓ ^ 1) τ_EF)
          continuous_of_discreteTopology
          (Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange_smul (ℓ ^ 1) τ_EF) cK gE hE))
    let sg := sSupMk F₀ S
      ((absoluteGaloisGroupRestrictEquiv F₀).symm (absoluteGaloisGroupMap τ_EF gE))
    let sh := sSupMk F₀ S
      ((absoluteGaloisGroupRestrictEquiv F₀).symm (absoluteGaloisGroupMap τ_EF hE))
    let s : ZMod (ℓ ^ 1) := (c.1 (sg, sh)).val
    have hs_zmod : ∀ (m : Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare F₀ (ℓ ^ 1)),
        s • m = s.val • m := fun m ↦ by
      conv_lhs => rw [← ZMod.natCast_zmod_val s]
      exact Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ 1)) s.val m
    have hlhs : eZ s = s.val • wE := by
      have h1 : s = s.val • (1 : ZMod (ℓ ^ 1)) := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ 1)), smul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      conv_lhs => rw [h1]
      rw [map_nsmul, heZ_one]
    have hbc_tmul : Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange (ℓ ^ 1) τ_EF
        (s • Iwasawa.ProjectiveGaloisSymbol.tmul F₀ (ℓ ^ 1)
          (Iwasawa.ProjectiveLimitComparison.coherentKummerGen ℓ F₀ 1)
          (Iwasawa.ProjectiveLimitComparison.coherentKummerGen ℓ F₀ 1)) =
        s.val • Iwasawa.ProjectiveGaloisSymbol.tmul E (ℓ ^ 1) wE wE := by
      rw [hs_zmod, map_nsmul, Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange_tmul, ← hwE]
    have hπ_smul : π_eqv (s.val • Iwasawa.ProjectiveGaloisSymbol.tmul E (ℓ ^ 1) wE wE) =
        s.val • wE :=
      (map_nsmul π_eqv.toAddMonoidHom s.val
        (Iwasawa.ProjectiveGaloisSymbol.tmul E (ℓ ^ 1) wE wE)).trans
        (congrArg (s.val • ·) hπ_tmul)
    have harg_eq : (eGMF (eG_UE.symm (qE gE)).1, eGMF (eG_UE.symm (qE hE)).1) = (sg, sh) :=
      Prod.ext (hact gE) (hact hE)
    exact hl_eval.trans
      ((congrArg (fun p ↦ eZ (c.1 p).val) harg_eq).trans
        (hlhs.trans (hπ_smul.symm.trans
          ((congrArg π_eqv (hbc_tmul.symm.trans
            (congrArg (Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange (ℓ ^ 1) τ_EF)
              (hcK_val _ _).symm))).trans hr_eval.symm))))
  exact heL.trans (hc5_eq_cR2.trans (heR.symm.trans hpull0))

private theorem injective_sSupH2ToKummerLevel_of_principal
    (F₀ : Type) [Field F₀] [NumberField F₀] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (S : Set (HeightOneSpectrum (𝓞 F₀)))
    (hS_above : Iwasawa.primesAboveSet F₀ ℓ ⊆ S)
    (hS_div : primeDivisorsSet F₀ ℓ ⊆ S)
    (E : Type) [Field E] [NumberField E] [Algebra F₀ E] [FiniteDimensional F₀ E]
    [Algebra.IsIntegral (𝓞 F₀) (𝓞 E)]
    (ι_MF : E →ₐ[F₀] ↥(Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S))
    {ζE : E} (hζE : IsPrimitiveRoot ζE ℓ)
    (hdvd_finrank : Module.finrank F₀ E ∣ Nat.totient ℓ)
    (T_star : Finset (HeightOneSpectrum (𝓞 E)))
    (hT_coe : (T_star : Set (HeightOneSpectrum (𝓞 E))) =
      HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S)
    (hTEℓ : Iwasawa.primesAboveSet E ℓ ⊆ (T_star : Set (HeightOneSpectrum (𝓞 E))))
    [Subsingleton (ClassGroup ((T_star : Set (HeightOneSpectrum (𝓞 E))).integer E))] :
    Function.Injective
      (Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀ S hS_div 1) := by
  classical
  have hl_ne : ℓ ≠ 0 := hℓ.out.ne_zero
  have _ : NeZero ℓ := ⟨hl_ne⟩
  have _ : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hl_ne⟩
  have _ : Fact (1 < ℓ ^ 1) := ⟨(pow_one ℓ).symm ▸ hℓ.out.one_lt⟩
  have _ : Fact (Nat.Prime (ℓ ^ 1)) := ⟨(pow_one ℓ).symm ▸ hℓ.out⟩
  let G_MF := Iwasawa.EtaleSelmer.sRamifiedGaloisGroup F₀ S
  let χ_FS := sSupCyclotomicChar ℓ F₀ S hS_div
  let χ_MF := Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar ℓ F₀ S hS_above
  let U : Subgroup G_MF := ι_MF.fieldRange.fixingSubgroup
  have _ : FiniteDimensional F₀ ι_MF.fieldRange :=
    Module.Finite.equiv ι_MF.equivFieldRange.toLinearEquiv
  have hU_open : IsOpen (U : Set G_MF) := ι_MF.fieldRange.fixingSubgroup_isOpen
  have _ : DiscreteTopology (G_MF ⧸ U) := QuotientGroup.discreteTopology hU_open
  have hU_comp : IsCompact (Set.univ : Set (G_MF ⧸ U)) :=
    Set.range_eq_univ.mpr (QuotientGroup.mk_surjective (s := U)) ▸
      isCompact_range QuotientGroup.continuous_mk
  have _ : U.FiniteIndex :=
    Subgroup.finiteIndex_iff_finite_quotient.mpr (Set.finite_univ_iff.mp hU_comp.finite_of_discrete)
  have hcop : Nat.Coprime U.index ℓ := by
    have hU_idx : U.index = Module.finrank F₀ E :=
      ι_MF.fieldRange.finrank_eq_fixingSubgroup_index.symm.trans
        ι_MF.equivFieldRange.symm.toLinearEquiv.finrank_eq
    rw [hU_idx, Nat.coprime_comm, hℓ.out.coprime_iff_not_dvd]
    intro hdvd_ℓ
    have htot : Nat.totient ℓ = ℓ - 1 := Nat.totient_prime hℓ.out
    have hle : ℓ ≤ ℓ - 1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hℓ.out.one_lt) (dvd_trans hdvd_ℓ (htot ▸ hdvd_finrank))
    exact (Nat.sub_lt hℓ.out.pos zero_lt_one).not_ge hle
  let eGMF := galoisEquivOfEq (sSup_unramifiedGenSet_eq_maximalUnramifiedField F₀ S)
  let eCoeffMF : Iwasawa.CyclotomicTwist.ModPowTateTwist χ_FS 2 1 ≃+
      Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1 :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have heCoeffMF_smul : ∀ (g : G_MF) (x : Iwasawa.CyclotomicTwist.ModPowTateTwist χ_FS 2 1),
      eCoeffMF (eGMF g • x) = g • eCoeffMF x := fun g x ↦ by
    have hχ : χ_FS (eGMF g) = χ_MF g := by
      obtain ⟨σ, rfl⟩ := Iwasawa.EtaleSelmer.surjective_sRamifiedMk F₀ S g
      rw [galoisEquivOfEq_sRamifiedMk F₀ S σ, sSupCyclotomicChar_mk,
        Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar_mk]
    apply Iwasawa.CyclotomicTwist.ModPowTateTwist.ext
    change (eGMF g • x).val = (g • eCoeffMF x).val
    rw [Iwasawa.CyclotomicTwist.ModPowTateTwist.val_smul,
      Iwasawa.CyclotomicTwist.ModPowTateTwist.val_smul,
      charScalar_apply, charScalar_apply,
      Iwasawa.CyclotomicTwist.charPow_apply, Iwasawa.CyclotomicTwist.charPow_apply, hχ]
    rfl
  let eH2MF := explicitMap2Equiv Gal(↥(sSup (unramifiedGenSet F₀ S))/F₀)
    (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_FS 2 1) G_MF
    (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1) eGMF eCoeffMF
    continuous_of_discreteTopology continuous_of_discreteTopology heCoeffMF_smul
  let τ_EF := baseChangeSepClosureHom ι_MF
  let wE : KummerCoeff E (ℓ ^ 1) :=
    kummerCoeffBaseChange (ℓ ^ 1) τ_EF (Iwasawa.ProjectiveLimitComparison.coherentKummerGen ℓ F₀ 1)
  obtain ⟨hζu_prim, π_eqv, hπ_tmul⟩ :=
    exists_kummer_contraction_cyclotomic E hζE wE (coherentKummerBaseChange_ne_zero F₀ ι_MF)
  let G_E := Iwasawa.EtaleSelmer.sRamifiedGaloisGroup E (T_star : Set (HeightOneSpectrum (𝓞 E)))
  let χ_E := Iwasawa.EtaleSelmer.sRamifiedCyclotomicChar ℓ E
    (T_star : Set (HeightOneSpectrum (𝓞 E))) hTEℓ
  obtain ⟨hχE_triv, hχU_triv⟩ :=
    sRamified_modPow_trivial_on_fixingSubgroup F₀ S hS_above E ι_MF hζE T_star hT_coe hTEℓ hζu_prim
  let eG_UE : U ≃ₜ* G_E :=
    (Iwasawa.EtaleSelmer.unramifiedOutsideBaseChangeEquiv ι_MF).trans
      (sRamifiedGaloisEquivOfEq hT_coe.symm)
  let eCoeffUE : Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1 ≃+
      Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1 :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have heCoeffUE_smul : ∀ (g : G_E) (x : Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1),
      eCoeffUE (eG_UE.symm g • x) = g • eCoeffUE x := fun g x ↦ by
    rw [hχU_triv, hχE_triv]
  let eH2UE := explicitMap2Equiv U (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1)
    G_E (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1) eG_UE.symm eCoeffUE
    continuous_of_discreteTopology continuous_of_discreteTopology heCoeffUE_smul
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro y hy
  rw [AddMonoidHom.mem_ker] at hy
  suffices hy_MF0 : eH2MF y = 0 from eH2MF.injective (hy_MF0.trans eH2MF.map_zero.symm)
  suffices hres0 : explicitRes2 G_MF (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1) U
      (eH2MF y) = 0 from
    injective_res2_modPow_coprime χ_MF 2 1 U hU_open hcop (hres0.trans (map_zero _).symm)
  suffices hzE0 : eH2UE (explicitRes2 G_MF (Iwasawa.CyclotomicTwist.ModPowTateTwist χ_MF 2 1) U
      (eH2MF y)) = 0 from
    eH2UE.injective (hzE0.trans eH2UE.map_zero.symm)
  let N_T := Iwasawa.EtaleSelmer.separableUnramifiedFixingSubgroup E
    (T_star : Set (HeightOneSpectrum (𝓞 E)))
  let qE : AbsoluteGaloisGroup E →ₜ* G_E :=
    (Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E
      (T_star : Set (HeightOneSpectrum (𝓞 E))) :
      (AbsoluteGaloisGroup E ⧸ N_T) →ₜ* G_E).comp
      (Subgroup.quotientMkContinuousMonoidHom N_T)
  have hjE_smul : ∀ (g : AbsoluteGaloisGroup E)
      (x : Iwasawa.CyclotomicTwist.ModPowTateTwist χ_E 1 1),
      ((FixedPoints.addSubgroup N_T (KummerCoeff E (ℓ ^ 1))).subtype.comp
        (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζu_prim).toAddMonoidHom)
        (qE g • x) =
      g • ((FixedPoints.addSubgroup N_T (KummerCoeff E (ℓ ^ 1))).subtype.comp
        (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζu_prim).toAddMonoidHom) x :=
    fun g x ↦ by
      change (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζu_prim
        (Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E _
          (N_T.quotientMkContinuousMonoidHom g) • x)).1 = _
      rw [Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff_smul]
      exact N_T.fixedPoints_subtype_quotientMk_smul g _
  exact eq_zero_of_map2_modPowOne_eq_zero T_star hTEℓ hζu_prim hjE_smul
    (h2ModPowOne_res_eq_zero_of_kummer_zero F₀ S hS_div χ_MF U eGMF eCoeffMF (fun _ ↦ rfl)
      heCoeffMF_smul E χ_E eG_UE eCoeffUE (fun _ ↦ rfl) heCoeffUE_smul qE
      τ_EF rfl hζu_prim
      ((FixedPoints.addSubgroup N_T (KummerCoeff E (ℓ ^ 1))).subtype.comp
        (Iwasawa.EtaleSelmer.modPowOneEquivFixedKummerCoeff hTEℓ 1 hζu_prim).toAddMonoidHom)
      (fun _ ↦ rfl) hjE_smul
      π_eqv hπ_tmul
      (fun gE ↦ by
        have hq : qE gE = Iwasawa.EtaleSelmer.separableUnramifiedQuotientEquiv E
            (T_star : Set (HeightOneSpectrum (𝓞 E))) (N_T.quotientMkContinuousMonoidHom gE) := rfl
        rw [hq, Subgroup.quotientMkContinuousMonoidHom_apply]
        exact galoisEquiv_baseChange_action_link F₀ S E ι_MF hT_coe gE) hy)

/-- **Existence of a Norm-Bounded Principalizing Locus with Level-`1` Kummer Injectivity**:
there exists `M_star ≥ bassTatePrimeBound F₀` such that
`primeNormFinset F₀ M_star` contains `primesAboveSet F₀ ℓ` and `primeDivisorsSet F₀ ℓ`, stabilizes
the Dedekind tame kernel to `sUnitSymbolSubgroup`, and makes `sSupH2ToKummerLevel` at level `1`
injective (`\label{thm:sc-pls-locus-injective}`). -/
theorem exists_locus_injective (F₀ : Type) [Field F₀] [NumberField F₀]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] :
    ∃ (M_star : ℕ)
      (_ : Iwasawa.primesAboveSet F₀ ℓ ⊆
        (Iwasawa.primeNormFinset F₀ M_star : Set (HeightOneSpectrum (𝓞 F₀))))
      (hS_div : primeDivisorsSet F₀ ℓ ⊆
        (Iwasawa.primeNormFinset F₀ M_star : Set (HeightOneSpectrum (𝓞 F₀)))),
      Iwasawa.bassTatePrimeBound F₀ ≤ M_star ∧
      DedekindBoundary.tameKernel (𝓞 F₀) F₀
          (Iwasawa.primeNormFinset F₀ M_star : Set (HeightOneSpectrum (𝓞 F₀))) =
        NormFiltration.sUnitSymbolSubgroup F₀ (Iwasawa.primeNormFinset F₀ M_star) ∧
      Function.Injective
        (Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀
          (Iwasawa.primeNormFinset F₀ M_star : Set (HeightOneSpectrum (𝓞 F₀))) hS_div 1) := by
  classical
  have hl_ne : ℓ ≠ 0 := hℓ.out.ne_zero
  have _ : NeZero ℓ := ⟨hl_ne⟩
  have _ : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hl_ne⟩
  obtain ⟨M_bt, _, hstab_bt⟩ := Iwasawa.exists_finset_tameKernel_eq_sUnitSymbolSubgroup F₀
  have hfin_above : (Iwasawa.primesAboveSet F₀ ℓ).Finite := by
    rw [← primeAboveLocus_eq_primesAboveSet F₀ ℓ]
    exact (primeAboveLocus_finite_and_card_le F₀ ℓ).1
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F₀) ℓ
  let E_alg : IntermediateField F₀ (AlgebraicClosure F₀) := IntermediateField.adjoin F₀ {ζ}
  let E : Type := ↥E_alg
  have _ : FiniteDimensional F₀ E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  have _ : NumberField E := NumberField.of_module_finite F₀ E
  have _ : Algebra.IsIntegral (𝓞 F₀) (𝓞 E) := Algebra.IsIntegral.tower_top ℤ
  have _ : FaithfulSMul (𝓞 F₀) (𝓞 E) := FaithfulSMul.of_field_isFractionRing (𝓞 F₀) (𝓞 E) F₀ E
  let ζE : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self F₀ ζ⟩
  have hζE : IsPrimitiveRoot ζE ℓ :=
    ⟨Subtype.ext (by
      change ζ ^ ℓ = 1
      exact hζ.pow_eq_one),
     fun l hl ↦ hζ.dvd_of_pow_eq_one l (by
      have hval := congrArg (algebraMap E (AlgebraicClosure F₀)) hl
      rw [map_pow, map_one] at hval
      exact hval)⟩
  let T_ℓ : Finset (HeightOneSpectrum (𝓞 E)) := (Iwasawa.finite_primesAboveSet E hl_ne).toFinset
  obtain ⟨T₀, hTℓ_sub, hpir_T₀⟩ :=
    IsDedekindDomain.exists_finset_superset_isPrincipalIdealRing_integer E T_ℓ
  have _ : Subsingleton (ClassGroup ((T₀ : Set (HeightOneSpectrum (𝓞 E))).integer E)) :=
    TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp hpir_T₀
  let M_star : ℕ := max (max M_bt (Iwasawa.bassTatePrimeBound F₀))
    (max (hfin_above.toFinset.sup fun v ↦ v.asIdeal.absNorm)
      ((T₀.image fun w ↦ w.under (𝓞 F₀)).sup fun v ↦ v.asIdeal.absNorm))
  let S_star : Finset (HeightOneSpectrum (𝓞 F₀)) := Iwasawa.primeNormFinset F₀ M_star
  let S : Set (HeightOneSpectrum (𝓞 F₀)) := (S_star : Set (HeightOneSpectrum (𝓞 F₀)))
  have hM_bt : M_bt ≤ M_star := (le_max_left _ _).trans (le_max_left _ _)
  have hM_bound : Iwasawa.bassTatePrimeBound F₀ ≤ M_star :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hS_above : Iwasawa.primesAboveSet F₀ ℓ ⊆ S := fun v hv ↦ by
    have hmem : v ∈ hfin_above.toFinset := hfin_above.mem_toFinset.mpr hv
    have hle : v.asIdeal.absNorm ≤ M_star :=
      (Finset.le_sup (f := fun u : HeightOneSpectrum (𝓞 F₀) ↦ u.asIdeal.absNorm) hmem).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    exact Finset.mem_coe.mpr (Iwasawa.mem_primeNormFinset_iff.mpr hle)
  have hS_div : primeDivisorsSet F₀ ℓ ⊆ S :=
    fun v hv ↦ hS_above (Iwasawa.mem_primesAboveSet_iff.mpr (mem_primeDivisorsSet_iff.mp hv))
  have hζ_mem : ζ ∈ sSup (unramifiedGenSet F₀ S) :=
    kummer_unit_mem_sSup_unramifiedGenSet hS_div 1 1 (by simpa using hζ.pow_eq_one)
  have hE_le_MF : E_alg ≤ Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact sSup_unramifiedGenSet_eq_maximalUnramifiedField F₀ S ▸ hζ_mem
  let ι_MF : E →ₐ[F₀] ↥(Iwasawa.EtaleSelmer.maximalUnramifiedField F₀ S) :=
    IntermediateField.inclusion hE_le_MF
  have hT_fin : (HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S).Finite :=
    HeightOneSpectrum.primesAbove_finite (𝓞 F₀) (𝓞 E) S_star.finite_toSet
  let T_star : Finset (HeightOneSpectrum (𝓞 E)) := hT_fin.toFinset
  have hT_coe : (T_star : Set (HeightOneSpectrum (𝓞 E))) =
      HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S := hT_fin.coe_toFinset
  have hT₀_sub : (T₀ : Set (HeightOneSpectrum (𝓞 E))) ⊆ (T_star : Set (HeightOneSpectrum (𝓞 E))) :=
    fun w hw ↦ by
      rw [hT_coe, HeightOneSpectrum.mem_primesAbove_iff]
      have hw_img : w.under (𝓞 F₀) ∈ T₀.image (fun u ↦ u.under (𝓞 F₀)) :=
        Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw)
      have hle : (w.under (𝓞 F₀)).asIdeal.absNorm ≤ M_star :=
        (Finset.le_sup (f := fun u : HeightOneSpectrum (𝓞 F₀) ↦ u.asIdeal.absNorm) hw_img).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      exact Finset.mem_coe.mpr (Iwasawa.mem_primeNormFinset_iff.mpr hle)
  have _ : Subsingleton (ClassGroup ((T_star : Set (HeightOneSpectrum (𝓞 E))).integer E)) :=
    subsingleton_sClassGroup_of_subset hT₀_sub
  have hTEℓ : Iwasawa.primesAboveSet E ℓ ⊆ (T_star : Set (HeightOneSpectrum (𝓞 E))) :=
    fun w hw ↦ hT₀_sub (Finset.mem_coe.mpr
      (hTℓ_sub ((Iwasawa.finite_primesAboveSet E hl_ne).mem_toFinset.mpr hw)))
  exact ⟨M_star, hS_above, hS_div, hM_bound, hstab_bt M_star hM_bt,
    injective_sSupH2ToKummerLevel_of_principal F₀ S hS_above hS_div E ι_MF hζE
      (adjoin_primRoot_finrank_dvd_totient F₀ hζ) T_star hT_coe hTEℓ⟩


/-- **Finiteness of Finite Direct Sums of Primary `ℤ_[ℓ]` Quotients**:
proves that `⨁ i, ℤ_[ℓ] ⧸ Ideal.span {p i ^ e i}` is finite
(`\label{thm:sc-pls-nakayama-tensor}`). -/
theorem finite_padic_torsion (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (ι : Type) [Finite ι] (p : ι → ℤ_[ℓ]) (hp : ∀ i, Irreducible (p i)) (e : ι → ℕ) :
    Finite (⨁ i : ι, ℤ_[ℓ] ⧸ Ideal.span ({p i ^ e i} : Set ℤ_[ℓ])) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let Q : ι → Type := fun i ↦ ℤ_[ℓ] ⧸ Ideal.span ({p i ^ e i} : Set ℤ_[ℓ])
  let T : Type := ⨁ i : ι, Q i
  let TU : Type := ULift.{0} T
  let eTU : T ≃+ TU :=
    { toFun := ULift.up
      invFun := ULift.down
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hspan : ∀ i : ι, Ideal.span ({p i ^ e i} : Set ℤ_[ℓ]) =
      Ideal.span ({((ℓ ^ e i : ℕ) : ℤ_[ℓ])} : Set ℤ_[ℓ]) := fun i ↦ by
    have hmax : Ideal.span ({p i} : Set ℤ_[ℓ]) = IsLocalRing.maximalIdeal ℤ_[ℓ] :=
      IsLocalRing.eq_maximalIdeal (PrincipalIdealRing.isMaximal_of_irreducible (hp i))
    rw [← Ideal.span_singleton_pow, hmax, PadicInt.maximalIdeal_eq_span_p,
      Ideal.span_singleton_pow, Nat.cast_pow]
  have hann_Q : ∀ (i : ι) (q : Q i), (ℓ ^ e i) • q = 0 := fun i q ↦ by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _ ((ℓ ^ e i) • c) = 0
    rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem, hspan i,
      Ideal.mem_span_singleton]
    exact dvd_mul_right _ c
  have hsmul_Q : ∀ (i : ι) (c : ℤ_[ℓ]),
      ∃ n : ℕ, Ideal.Quotient.mk (Ideal.span ({p i ^ e i} : Set ℤ_[ℓ])) c =
        n • Ideal.Quotient.mk _ (1 : ℤ_[ℓ]) := fun i c ↦ by
    have _ : NeZero (ℓ ^ e i) := ⟨pow_ne_zero (e i) hℓ.out.ne_zero⟩
    let n : ℕ := (PadicInt.toZModPow (e i) c).val
    have hmod : PadicInt.toZModPow (e i) (n : ℤ_[ℓ]) = PadicInt.toZModPow (e i) c := by
      dsimp only [n]
      rw [map_natCast, ZMod.natCast_val, ZMod.cast_id', id_eq]
    obtain ⟨d, hd⟩ := (PadicInt.toZModPow_eq_iff_dvd_sub (e i)).mp hmod
    refine ⟨n, ?_⟩
    rw [← sub_eq_zero, ← map_nsmul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hspan i,
      Ideal.mem_span_singleton]
    refine ⟨d, ?_⟩
    rw [nsmul_one]
    simpa only [Nat.cast_pow] using hd
  have hfg_TU : AddGroup.FG TU := by
    let gens : Finset TU := Finset.univ.image fun i : ι ↦
      eTU (DirectSum.of Q i (Ideal.Quotient.mk _ (1 : ℤ_[ℓ])))
    refine AddGroup.fg_iff.mpr ⟨(gens : Set TU), ?_, gens.finite_toSet⟩
    rw [eq_top_iff]
    intro tu _
    obtain ⟨t, rfl⟩ := eTU.surjective tu
    refine DirectSum.induction_on t
      (by
        rw [map_zero]
        exact AddSubgroup.zero_mem _)
      (fun i q ↦ ?_)
      (fun _ _ hx hy ↦ by
        rw [map_add]
        exact AddSubgroup.add_mem _ hx hy)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨n, hn⟩ := hsmul_Q i c
    rw [hn, map_nsmul, map_nsmul]
    exact AddSubgroup.nsmul_mem _
      (AddSubgroup.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) n
  have htor_TU : ∀ tu : TU,
      tu ∈ addTorsionSubgroup TU := fun tu ↦ by
    obtain ⟨t, rfl⟩ := eTU.surjective tu
    refine DirectSum.induction_on t
      (by
        rw [map_zero]
        exact (addTorsionSubgroup TU).zero_mem)
      (fun i q ↦ ?_)
      (fun _ _ hx hy ↦ by
        rw [map_add]
        exact (addTorsionSubgroup TU).add_mem hx hy)
    refine mem_addTorsionSubgroup_iff.mpr
      ⟨ℓ ^ e i, pow_pos hℓ.out.pos (e i), ?_⟩
    rw [← map_nsmul, ← map_nsmul, hann_Q i q, map_zero, map_zero]
  have _ : Finite TU := finite_of_fg_torsion TU hfg_TU htor_TU
  exact Finite.of_equiv TU eTU.symm.toEquiv


/-- **Modulo-`ℓ^e` Representative Decomposition in `ℤ_[ℓ] ⊗[ℤ] K`**: every element of `ℤ_[ℓ] ⊗[ℤ] K`
writes as `(1 : ℤ_[ℓ]) ⊗ₜ z + (ℓ ^ e) • r` (`\label{thm:sc-pls-nakayama-tensor}`). -/
theorem padic_tensor_decomp {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {K : Type*} [AddCommGroup K] (e : ℕ) (x : ℤ_[ℓ] ⊗[ℤ] K) :
    ∃ (z : K) (r : ℤ_[ℓ] ⊗[ℤ] K),
      x = (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] z + ((ℓ ^ e : ℕ) : ℤ_[ℓ]) • r := by
  have _ : NeZero (ℓ ^ e) := ⟨pow_ne_zero e hℓ.out.ne_zero⟩
  refine TensorProduct.inductionOn
    (motive := fun w ↦ ∃ (z : K) (r : ℤ_[ℓ] ⊗[ℤ] K),
      w = (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] z + ((ℓ ^ e : ℕ) : ℤ_[ℓ]) • r) x
    (fun c k ↦ ?_)
    (fun _ _ ⟨z₁, r₁, h₁⟩ ⟨z₂, r₂, h₂⟩ ↦ ⟨z₁ + z₂, r₁ + r₂, by
      rw [h₁, h₂, TensorProduct.tmul_add, smul_add]
      abel⟩)
  let a : ℕ := (PadicInt.toZModPow e c).val
  have hmod_eq : PadicInt.toZModPow e (a : ℤ_[ℓ]) = PadicInt.toZModPow e c := by
    dsimp only [a]
    rw [map_natCast, ZMod.natCast_val, ZMod.cast_id', id_eq]
  obtain ⟨b, hb⟩ := (PadicInt.toZModPow_eq_iff_dvd_sub e).mp hmod_eq
  have hc_eq : c = (a : ℤ_[ℓ]) + ((ℓ ^ e : ℕ) : ℤ_[ℓ]) * b := by
    rw [Nat.cast_pow]
    linear_combination hb
  refine ⟨a • k, b ⊗ₜ[ℤ] k, ?_⟩
  have ha1 : (a : ℤ_[ℓ]) ⊗ₜ[ℤ] k = (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] (a • k) := by
    have hflip := map_nsmul ((TensorProduct.mk ℤ ℤ_[ℓ] K).flip k) a (1 : ℤ_[ℓ])
    have hmk := map_nsmul (TensorProduct.mk ℤ ℤ_[ℓ] K 1) a k
    change (a • (1 : ℤ_[ℓ])) ⊗ₜ[ℤ] k = a • ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] k) at hflip
    change (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] (a • k) = a • ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] k) at hmk
    rw [nsmul_one] at hflip
    exact hflip.trans hmk.symm
  rw [hc_eq, TensorProduct.add_tmul, ha1, TensorProduct.smul_tmul', smul_eq_mul]

/-- **Primary Annihilation of `ℤ_[ℓ] ⊗[ℤ] A` for Finite Abelian `A`**: multiplication by the
`ℓ`-adic valuation power `ℓ ^ ((Nat.card A).factorization ℓ)` kills `ℤ_[ℓ] ⊗[ℤ] A`
(`\label{thm:sc-pls-nakayama-tensor}`). -/
theorem padic_tensor_annihilate {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {A : Type*} [AddCommGroup A] [Finite A] (t : ℤ_[ℓ] ⊗[ℤ] A) :
    (((ℓ ^ ((Nat.card A).factorization ℓ) : ℕ) : ℤ_[ℓ]) • t) = 0 := by
  let N : ℕ := Nat.card A
  have hN_pos : 0 < N := Nat.card_pos
  let e : ℕ := N.factorization ℓ
  let d : ℕ := N / ℓ ^ e
  have hN_eq : ℓ ^ e * d = N := Nat.ordProj_mul_ordCompl_eq_self N ℓ
  have hd_cop : Nat.Coprime ℓ d := Nat.coprime_ordCompl hℓ.out hN_pos.ne'
  obtain ⟨u, hu⟩ := PadicInt.isUnit_natCast_of_coprime hd_cop
  let _ : Fintype A := Fintype.ofFinite A
  have hcard_zero : ∀ a : A, N • a = 0 := fun a ↦ by
    rw [show N = Fintype.card A from Nat.card_eq_fintype_card]
    have hcard : Fintype.card (Multiplicative A) = Fintype.card A :=
      Fintype.card_congr Multiplicative.toAdd
    have hpow : (Multiplicative.ofAdd a) ^ Fintype.card (Multiplicative A) = 1 :=
      pow_card_eq_one
    rw [hcard, ← ofAdd_nsmul] at hpow
    exact Multiplicative.ofAdd.injective (hpow.trans ofAdd_zero.symm)
  refine TensorProduct.inductionOn
    (motive := fun w ↦ (((ℓ ^ e : ℕ) : ℤ_[ℓ]) • w) = 0) t
    (fun c a ↦ ?_) (fun _ _ hx hy ↦ by rw [smul_add, hx, hy, add_zero])
  have hc : ((ℓ ^ e : ℕ) : ℤ_[ℓ]) * c = (N : ℤ_[ℓ]) * (↑u⁻¹ * c) := by
    rw [← hN_eq, Nat.cast_mul, ← hu, mul_assoc, ← mul_assoc (u : ℤ_[ℓ]),
      Units.mul_inv, one_mul]
  have hN_kill : N • ((↑u⁻¹ * c) ⊗ₜ[ℤ] a) = 0 := by
    have hmk := map_nsmul (TensorProduct.mk ℤ ℤ_[ℓ] A (↑u⁻¹ * c)) N a
    change (↑u⁻¹ * c) ⊗ₜ[ℤ] (N • a) = N • ((↑u⁻¹ * c) ⊗ₜ[ℤ] a) at hmk
    rw [← hmk, hcard_zero a, TensorProduct.tmul_zero]
  rw [TensorProduct.smul_tmul', smul_eq_mul, hc, ← smul_eq_mul,
    ← TensorProduct.smul_tmul', Nat.cast_smul_eq_nsmul, hN_kill]

/-- **Modulo-`ℓ` Nakayama Surjectivity Criterion on `ℤ_[ℓ] ⊗[ℤ] K →ₗ[ℤ_[ℓ]] H`**: if every element
of a finitely generated `ℤ_[ℓ]`-module `H` decomposes as `Ψ (1 ⊗ₜ z) + ℓ • d`, then `Ψ` is
surjective (`\label{thm:sc-pls-nakayama-tensor}`). -/
theorem surjective_mod_decomp {ℓ : ℕ} [Fact ℓ.Prime]
    {K H : Type*} [AddCommGroup K] [AddCommGroup H] [Module ℤ_[ℓ] H] [Module.Finite ℤ_[ℓ] H]
    (Ψ : (ℤ_[ℓ] ⊗[ℤ] K) →ₗ[ℤ_[ℓ]] H)
    (hmod : ∀ y : H, ∃ (z : K) (d : H), y = Ψ ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] z) + (ℓ : ℤ_[ℓ]) • d) :
    Function.Surjective Ψ := by
  let Q := H ⧸ LinearMap.range Ψ
  let mkQ := Submodule.mkQ (LinearMap.range Ψ)
  have _ : Module.Finite ℤ_[ℓ] Q :=
    Module.Finite.of_surjective mkQ (Submodule.mkQ_surjective _)
  have htop_le : (⊤ : Submodule ℤ_[ℓ] Q) ≤
      (IsLocalRing.maximalIdeal ℤ_[ℓ]) • (⊤ : Submodule ℤ_[ℓ] Q) := fun q _ ↦ by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨z, d, hy⟩ := hmod y
    have hmkz : mkQ (Ψ ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] z)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨(1 : ℤ_[ℓ]) ⊗ₜ[ℤ] z, rfl⟩
    have hmk_eq : mkQ y = (ℓ : ℤ_[ℓ]) • mkQ d := by
      rw [hy, map_add, hmkz, zero_add, map_smul]
    rw [hmk_eq]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self (ℓ : ℤ_[ℓ])
  have hbot : (⊤ : Submodule ℤ_[ℓ] Q) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal ℤ_[ℓ])
      (⊤ : Submodule ℤ_[ℓ] Q) Module.Finite.fg_top htop_le
      (by rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  intro y
  have hmk0 : mkQ y = 0 := (Submodule.mem_bot ℤ_[ℓ]).mp (hbot ▸ Submodule.mem_top)
  exact (Submodule.Quotient.mk_eq_zero _).mp hmk0


/-- **Flat Relative-Boundary Submodule Factorization**: combines `ℤ_[ℓ]`-flatness on an exact
relative boundary sequence with surjectivity at an enlarged locus `H_star` to realize `H_min` as a
`ℤ_[ℓ]`-submodule `N ≤ M` inside `H_star` (`\label{thm:sc-pls-submodule-factor}`). -/
theorem assemble_locus_submodules {ℓ : ℕ} [Fact ℓ.Prime]
    {K_tame K_p K_S H_min H_star R_rel : Type}
    [AddCommGroup K_tame] [AddCommGroup K_p] [AddCommGroup K_S]
    [AddCommGroup H_min] [Module ℤ_[ℓ] H_min]
    [AddCommGroup H_star] [Module ℤ_[ℓ] H_star] [Module.Finite ℤ_[ℓ] H_star]
    [AddCommGroup R_rel]
    (eK : (ℤ_[ℓ] ⊗[ℤ] K_tame) ≃ₗ[ℤ_[ℓ]] (ℤ_[ℓ] ⊗[ℤ] K_p))
    (incl : K_p →+ K_S) (relBd : K_S →+ R_rel)
    (hexact_Z : Function.Exact incl.toIntLinearMap relBd.toIntLinearMap)
    (ψ_star : K_S →+ H_star)
    (hΨ_surj : Function.Surjective (LinearMap.liftBaseChange ℤ_[ℓ] ψ_star.toIntLinearMap))
    (ι : H_min →ₗ[ℤ_[ℓ]] H_star) (hinj_ι : Function.Injective ι)
    (hrel_kill : ∀ (y₀ : H_min) (x_star : ℤ_[ℓ] ⊗[ℤ] K_S),
      LinearMap.liftBaseChange ℤ_[ℓ] ψ_star.toIntLinearMap x_star = ι y₀ →
      LinearMap.lTensor ℤ_[ℓ] relBd.toIntLinearMap x_star = 0) :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Module ℤ_[ℓ] B) (_ : Module.Finite ℤ_[ℓ] B)
      (M N : Submodule ℤ_[ℓ] B)
      (_ : N ≃+ H_min)
      (Ψ₀ : (ℤ_[ℓ] ⊗[ℤ] K_tame) →+ M),
      N ≤ M ∧ Function.Surjective Ψ₀ := by
  let Ψ_star : (ℤ_[ℓ] ⊗[ℤ] K_S) →ₗ[ℤ_[ℓ]] H_star :=
    LinearMap.liftBaseChange ℤ_[ℓ] ψ_star.toIntLinearMap
  have hexact_padic : Function.Exact (LinearMap.lTensor ℤ_[ℓ] incl.toIntLinearMap)
      (LinearMap.lTensor ℤ_[ℓ] relBd.toIntLinearMap) :=
    Module.Flat.lTensor_exact ℤ_[ℓ] hexact_Z
  let Ψ : (ℤ_[ℓ] ⊗[ℤ] K_tame) →ₗ[ℤ_[ℓ]] H_star :=
    Ψ_star.comp ((incl.toIntLinearMap.baseChange ℤ_[ℓ]).comp eK.toLinearMap)
  refine ⟨H_star, inferInstance, inferInstance, inferInstance,
    LinearMap.range Ψ, LinearMap.range ι,
    (LinearEquiv.ofInjective ι hinj_ι).symm.toAddEquiv,
    Ψ.rangeRestrict.toAddMonoidHom, ?_, LinearMap.surjective_rangeRestrict Ψ⟩
  rintro _ ⟨y₀, rfl⟩
  obtain ⟨x_star, hx_star⟩ := hΨ_surj (ι y₀)
  obtain ⟨x_p, hx_p⟩ := (hexact_padic x_star).mp (hrel_kill y₀ x_star hx_star)
  exact ⟨eK.symm x_p, by
    dsimp only [Ψ]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    change Ψ_star (LinearMap.lTensor ℤ_[ℓ] incl.toIntLinearMap x_p) = ι y₀
    rw [hx_p, hx_star]⟩


end PaperLib.NumberTheory.Iwasawa.SouleChern.PrincipalLocusSymbol
