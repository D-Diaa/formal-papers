/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.CompletionLift
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.FiniteEtale.Completion
public import TauCeti.AlgebraicGeometry.FiniteEtale.Purity

import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Regular.Flat
import TauCeti.AlgebraicGeometry.FiniteEtale.FiniteNormal
import TauCeti.AlgebraicGeometry.Modules.Tilde.Hartogs
import TauCeti.AlgebraicGeometry.PuncturedSpectrum.Sections
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Limit
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.CohenMacaulay.Normal
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.Etale.Localization
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.FiniteEtale
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Normal

/-!
# Purity for Regular Local Rings of Arbitrary Dimension

This module proves Grothendieck's purity theorem for regular local rings of dimension at least two
(`IsLocalRing.PurityHolds R`, Stacks 0BMA): every finite étale cover of the punctured spectrum of a
regular local ring `R` of Krull dimension at least two extends to a finite étale scheme over
`Spec R`.

## Main results

- `AlgebraicGeometry.purityHolds_of_isRegularLocalRing`: `TauCeti.IsLocalRing.PurityHolds R` for any
  regular local ring `R` with `2 ≤ ringKrullDim R`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct nonZeroDivisors Pointwise

universe u

namespace AlgebraicGeometry

noncomputable section

section PurityHelpers

/-- A normal `R`-torsion-free integral extension `C` captures every `R`-integral element of
`FractionRing R ⊗[R] C`. -/
private lemma mem_range_algebraMap_tensorProduct_of_isIntegral
    {R C : Type u} [CommRing R] [CommRing C] [Algebra R C]
    [Module.IsTorsionFree R C]
    (hnormal : ∀ (𝔮 : Ideal C) [𝔮.IsPrime],
      IsDomain (Localization.AtPrime 𝔮) ∧
        IsIntegrallyClosed (Localization.AtPrime 𝔮))
    {x : FractionRing R ⊗[R] C} (hx : _root_.IsIntegral R x) :
    x ∈ Set.range
      (Algebra.TensorProduct.includeRight (R := R) (A := FractionRing R) (B := C)) := by
  let K := FractionRing R
  let E := K ⊗[R] C
  let _ : Algebra C E := Algebra.TensorProduct.rightAlgebra
  have hT : IsLocalization (Algebra.algebraMapSubmonoid C R⁰) E :=
    IsLocalization.tensorRight (S := C) K R⁰
  obtain ⟨⟨c, s⟩, hxc⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid C R⁰) x
  obtain ⟨r, hr, hsr⟩ := s.2
  have hxc' : x * algebraMap C E (algebraMap R C r) = algebraMap C E c := by
    dsimp only at hxc
    rwa [← hsr] at hxc
  have hc_div : c ∈ Ideal.span {algebraMap R C r} := by
    let I : Ideal C :=
      { carrier := {d : C | d * c ∈ Ideal.span {algebraMap R C r}}
        add_mem' := fun {a b} ha hb ↦ by
          change (a + b) * c ∈ Ideal.span {algebraMap R C r}
          rw [add_mul]
          exact Ideal.add_mem _ ha hb
        zero_mem' := by
          change (0 : C) * c ∈ Ideal.span {algebraMap R C r}
          rw [zero_mul]
          exact Ideal.zero_mem _
        smul_mem' := fun s {d} hd ↦ by
          change (s * d) * c ∈ Ideal.span {algebraMap R C r}
          rw [mul_assoc]
          exact Ideal.mul_mem_left _ s hd }
    suffices htop : I = ⊤ by
      have h1 : (1 : C) ∈ I := htop ▸ Submodule.mem_top
      simpa [I] using h1
    rw [Ideal.eq_top_iff_one]
    by_contra h1
    obtain ⟨𝔮, h𝔮_max, hI𝔮⟩ :=
      Ideal.exists_le_maximal I (by rwa [Ne, Ideal.eq_top_iff_one])
    have h𝔮_prime : 𝔮.IsPrime := h𝔮_max.isPrime
    obtain ⟨hdom, hic⟩ := hnormal 𝔮
    let C𝔮 := Localization.AtPrime 𝔮
    let L := FractionRing C𝔮
    let toL : E →ₐ[R] L :=
      { IsLocalization.lift (M := Algebra.algebraMapSubmonoid C R⁰) (S := E)
          (g := algebraMap C L) (by
            rintro ⟨_, a, ha, rfl⟩
            simp only [IsScalarTower.algebraMap_eq C C𝔮 L, RingHom.comp_apply]
            rw [isUnit_iff_ne_zero, ne_eq, IsFractionRing.to_map_eq_zero_iff]
            intro h0
            obtain ⟨⟨u, hu⟩, hua⟩ :=
              (IsLocalization.map_eq_zero_iff 𝔮.primeCompl C𝔮 _).mp h0
            have hua' : a • u = 0 := by
              rw [Algebra.smul_def, mul_comm]
              exact hua
            have hu0 : u = 0 := by
              apply Module.IsTorsionFree.isSMulRegular
                (isRegular_iff_mem_nonZeroDivisors.mpr ha)
              simpa [Algebra.smul_def, mul_comm] using hua
            exact hu (hu0 ▸ 𝔮.zero_mem)) with
        commutes' := fun r ↦ by
          change IsLocalization.lift (M := Algebra.algebraMapSubmonoid C R⁰) (S := E)
            (g := algebraMap C L) _ (algebraMap R E r) = algebraMap R L r
          rw [IsScalarTower.algebraMap_apply R C E r, IsLocalization.lift_eq,
            ← IsScalarTower.algebraMap_apply R C L r] }
    have hxL_int : _root_.IsIntegral C𝔮 (toL x) :=
      IsIntegral.tower_top (IsIntegral.map toL hx)
    obtain ⟨a, ha⟩ := hic.isIntegral_iff.mp hxL_int
    obtain ⟨⟨b, ⟨u, hu⟩⟩, hab⟩ := IsLocalization.surj 𝔮.primeCompl a
    have hEqL : algebraMap C C𝔮 c * algebraMap C C𝔮 u =
        algebraMap C C𝔮 b * algebraMap C C𝔮 (algebraMap R C r) := by
      apply IsFractionRing.injective C𝔮 L
      have hmul := congrArg toL hxc'
      have h_toL (z : C) : toL (algebraMap C E z) = algebraMap C𝔮 L (algebraMap C C𝔮 z) := by
        change IsLocalization.lift (M := Algebra.algebraMapSubmonoid C R⁰) (S := E)
          (g := algebraMap C L) _ (algebraMap C E z) = _
        rw [IsLocalization.lift_eq, IsScalarTower.algebraMap_apply C C𝔮 L z]
      have h_toL_r := h_toL (algebraMap R C r)
      have h_toL_c := h_toL c
      have hxcL : toL x * algebraMap C𝔮 L (algebraMap C C𝔮 (algebraMap R C r)) =
          algebraMap C𝔮 L (algebraMap C C𝔮 c) := by
        have h1 : toL (x * algebraMap C E (algebraMap R C r)) = toL (algebraMap C E c) :=
          hmul
        simpa [map_mul, h_toL_r, h_toL_c] using h1
      have haL : toL x = algebraMap C𝔮 L a := ha.symm
      have habL : algebraMap C𝔮 L (a * algebraMap C C𝔮 u) =
          algebraMap C𝔮 L (algebraMap C C𝔮 b) :=
        congrArg (algebraMap C𝔮 L) hab
      rw [map_mul, ← haL] at habL
      calc algebraMap C𝔮 L (algebraMap C C𝔮 c * algebraMap C C𝔮 u)
          = algebraMap C𝔮 L (algebraMap C C𝔮 c) * algebraMap C𝔮 L (algebraMap C C𝔮 u) :=
            map_mul _ _ _
        _ = (toL x * algebraMap C𝔮 L (algebraMap C C𝔮 (algebraMap R C r))) *
              algebraMap C𝔮 L (algebraMap C C𝔮 u) := by rw [hxcL]
        _ = (toL x * algebraMap C𝔮 L (algebraMap C C𝔮 u)) *
              algebraMap C𝔮 L (algebraMap C C𝔮 (algebraMap R C r)) := by ring
        _ = algebraMap C𝔮 L (algebraMap C C𝔮 b) *
              algebraMap C𝔮 L (algebraMap C C𝔮 (algebraMap R C r)) := by rw [habL]
        _ = algebraMap C𝔮 L (algebraMap C C𝔮 b * algebraMap C C𝔮 (algebraMap R C r)) :=
            (map_mul _ _ _).symm
    have hEqL' : algebraMap C C𝔮 (c * u) = algebraMap C C𝔮 (b * algebraMap R C r) := by
      simpa [map_mul] using hEqL
    obtain ⟨⟨w, hw⟩, hwu⟩ :=
      (IsLocalization.eq_iff_exists (M := 𝔮.primeCompl) (S := C𝔮)).mp hEqL'
    have hwu_mem : w * u ∈ I := by
      change (w * u) * c ∈ Ideal.span {algebraMap R C r}
      have heq : ↑(⟨w, hw⟩ : 𝔮.primeCompl) * (c * u) =
          ↑(⟨w, hw⟩ : 𝔮.primeCompl) * (b * algebraMap R C r) := hwu
      have heq2 : (w * u) * c = (w * b) * algebraMap R C r := by linear_combination heq
      rw [heq2]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    exact h𝔮_prime.mul_notMem hw hu (hI𝔮 hwu_mem)
  obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_singleton.mp hc_div
  refine ⟨c₀, ?_⟩
  have hreg_r : IsRegular (algebraMap C E (algebraMap R C r)) := by
    rw [← IsScalarTower.algebraMap_apply R C E r, IsScalarTower.algebraMap_apply R K E r]
    exact ((IsLocalization.map_units K ⟨r, hr⟩).map
      (Algebra.TensorProduct.includeLeftRingHom : K →+* E)).isRegular
  have h1 : x * algebraMap C E (algebraMap R C r) =
      algebraMap C E c₀ * algebraMap C E (algebraMap R C r) := by
    rw [hxc', hc₀, map_mul, mul_comm (algebraMap C E c₀)]
  exact hreg_r.right h1 |>.symm

private lemma injective_includeRight_fractionRing (R M : Type u) [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] :
    Function.Injective (TensorProduct.mk R (FractionRing R) M 1) := by
  let F := FractionRing R
  let ι : M →ₗ[R] F ⊗[R] M := TensorProduct.mk R F M 1
  have : IsLocalizedModule R⁰ ι :=
    (isLocalizedModule_iff_isBaseChange R⁰ F ι).2 (TensorProduct.isBaseChange R M F)
  exact (IsLocalizedModule.injective_iff_isRegular R⁰ ι).2 fun s ↦
    IsSMulRegular.of_ne_zero (nonZeroDivisors.ne_zero s.2)

/-- If `(R, 𝔪)` is a regular local ring of dimension at least 3, `f ∈ 𝔪 \ 𝔪²`, `C` is finite
normal torsion-free étale away from `𝔪`, `B` is finite étale over `R`, and `ψ : C →ₐ[R] B`
induces an isomorphism over the residue field `k𝔭` of `R_{(f)}`, then `C` is étale over `R`. -/
private lemma algEquiv_of_baseChange_fractionRingQuot_bijective
    {R C B : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : 3 ≤ ringKrullDim R)
    [CommRing C] [Algebra R C] [Module.Finite R C] [Module.IsTorsionFree R C]
    (hnormal : ∀ (𝔮 : Ideal C) [𝔮.IsPrime],
      IsDomain (Localization.AtPrime 𝔮) ∧
        IsIntegrallyClosed (Localization.AtPrime 𝔮))
    (het : ∀ (𝔮 : Ideal C) [𝔮.IsPrime],
      𝔮.under R ≠ maximalIdeal R → Algebra.IsEtaleAt R 𝔮)
    [CommRing B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    {f : R} (_hf_mem : f ∈ maximalIdeal R) (_hf_not_sq : f ∉ maximalIdeal R ^ 2)
    [(Ideal.span {f}).IsPrime]
    (ψ : C →ₐ[R] B)
    (ekQuot :
      (Localization.AtPrime (Ideal.span {f}) ⧸
          maximalIdeal (Localization.AtPrime (Ideal.span {f}))) ⊗[R] C
        ≃ₐ[Localization.AtPrime (Ideal.span {f}) ⧸
            maximalIdeal (Localization.AtPrime (Ideal.span {f}))]
      (Localization.AtPrime (Ideal.span {f}) ⧸
          maximalIdeal (Localization.AtPrime (Ideal.span {f}))) ⊗[R] B)
    (hekQuot : ∀ c : C, ekQuot (1 ⊗ₜ[R] c) = 1 ⊗ₜ[R] (ψ c)) :
    Algebra.Etale R C := by
  let 𝔭 : Ideal R := Ideal.span {f}
  have h𝔭_prime : 𝔭.IsPrime := inferInstance
  have h𝔭_ne_max : 𝔭 ≠ maximalIdeal R := by
    intro h
    have hfin : (maximalIdeal R).spanFinrank ≤ 1 := by
      rw [← h]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton f)).trans
        (by simp)
    have hkr : ringKrullDim R ≤ 1 := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)]
      exact_mod_cast hfin
    exact absurd (hdim.trans hkr) (by decide)
  let R𝔭 := Localization.AtPrime 𝔭
  let C𝔭 := R𝔭 ⊗[R] C
  let B𝔭 := R𝔭 ⊗[R] B
  let ψ𝔭 : C𝔭 →ₐ[R𝔭] B𝔭 := Algebra.TensorProduct.map (AlgHom.id R𝔭 R𝔭) ψ
  let U := TauCeti.IsLocalRing.puncturedSpectrum R
  let g := Spec.map (CommRingCat.ofHom (algebraMap R C))
  have _ : Algebra.FinitePresentation R C :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have het_U : Etale (pullback.snd g U.ι) :=
    TauCeti.IsLocalRing.etale_pullback_snd_puncturedSpectrum het
  let j := Spec.map (CommRingCat.ofHom (algebraMap R R𝔭))
  have hj : Set.range j ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine (TauCeti.IsLocalRing.mem_puncturedSpectrum_iff R _).2 fun hx ↦ h𝔭_ne_max ?_
    have hle : x.asIdeal.comap (algebraMap R R𝔭) ≤ 𝔭 :=
      (Ideal.comap_mono (IsLocalRing.le_maximalIdeal x.2.ne_top)).trans_eq
        Localization.AtPrime.under_maximalIdeal
    have hx' : x.asIdeal.comap (algebraMap R R𝔭) = maximalIdeal R :=
      congrArg PrimeSpectrum.asIdeal hx
    exact ((maximalIdeal.isMaximal R).eq_of_le h𝔭_prime.ne_top (hx' ▸ hle)).symm
  let j' := IsOpenImmersion.lift U.ι j hj
  have hj' : j' ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  have sq : IsPullback (pullback.snd (pullback.snd g U.ι) j')
      (pullback.fst (pullback.snd g U.ι) j' ≫ pullback.fst g U.ι) j g := by
    have := (IsPullback.of_hasPullback (pullback.snd g U.ι) j').paste_horiz
      (IsPullback.of_hasPullback g U.ι)
    rw [← hj']
    exact this.flip
  let ePb := sq.isoPullback ≪≫ pullbackSpecIso R R𝔭 C
  have hePb : Spec.map (CommRingCat.ofHom (algebraMap R𝔭 C𝔭)) =
      ePb.inv ≫ pullback.snd (pullback.snd g U.ι) j' := by
    simp only [ePb, Iso.trans_inv, Category.assoc, IsPullback.isoPullback_inv_fst]
    exact (pullbackSpecIso_inv_fst' R R𝔭 C).symm
  have het_Pb : Etale (Spec.map (CommRingCat.ofHom (algebraMap R𝔭 C𝔭))) := by
    rw [hePb]
    infer_instance
  have hC𝔭_et : Algebra.Etale R𝔭 C𝔭 :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 het_Pb)
  have _ : Algebra.Etale R𝔭 B𝔭 := inferInstance
  have _ : Module.Finite R𝔭 C𝔭 := inferInstance
  have _ : Module.Finite R𝔭 B𝔭 := inferInstance
  have _ : Module.FinitePresentation R𝔭 B𝔭 :=
    Module.finitePresentation_of_finite R𝔭 B𝔭
  have _ : Module.Flat R𝔭 B𝔭 := inferInstance
  have _ : Module.Projective R𝔭 B𝔭 := Module.Flat.projective_of_finitePresentation
  let k𝔭 := R𝔭 ⧸ maximalIdeal R𝔭
  let ekC : k𝔭 ⊗[R𝔭] C𝔭 ≃ₐ[k𝔭] k𝔭 ⊗[R] C :=
    Algebra.TensorProduct.cancelBaseChange R R𝔭 k𝔭 k𝔭 C
  let ekB : k𝔭 ⊗[R𝔭] B𝔭 ≃ₐ[k𝔭] k𝔭 ⊗[R] B :=
    Algebra.TensorProduct.cancelBaseChange R R𝔭 k𝔭 k𝔭 B
  let ek : k𝔭 ⊗[R𝔭] C𝔭 ≃ₐ[k𝔭] k𝔭 ⊗[R𝔭] B𝔭 := ekC.trans (ekQuot.trans ekB.symm)
  have hek : (ek : k𝔭 ⊗[R𝔭] C𝔭 →ₐ[k𝔭] k𝔭 ⊗[R𝔭] B𝔭) =
      Algebra.TensorProduct.map (AlgHom.id k𝔭 k𝔭) ψ𝔭 := by
    apply Algebra.TensorProduct.ext'
    intro a x
    induction x using TensorProduct.inductionOn with
    | tmul s c =>
      have ha : a ⊗ₜ[R𝔭] (s ⊗ₜ[R] c) =
          (a * algebraMap R𝔭 k𝔭 s) • ((1 : k𝔭) ⊗ₜ[R𝔭] ((1 : R𝔭) ⊗ₜ[R] c)) := by
        calc a ⊗ₜ[R𝔭] (s ⊗ₜ[R] c)
            = a ⊗ₜ[R𝔭] (s • ((1 : R𝔭) ⊗ₜ[R] c)) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          _ = (s • a) ⊗ₜ[R𝔭] ((1 : R𝔭) ⊗ₜ[R] c) :=
              (TensorProduct.smul_tmul s a ((1 : R𝔭) ⊗ₜ[R] c)).symm
          _ = (a * algebraMap R𝔭 k𝔭 s) ⊗ₜ[R𝔭] ((1 : R𝔭) ⊗ₜ[R] c) := by
              rw [Algebra.smul_def, mul_comm]
          _ = (a * algebraMap R𝔭 k𝔭 s) • ((1 : k𝔭) ⊗ₜ[R𝔭] ((1 : R𝔭) ⊗ₜ[R] c)) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ha, map_smul, map_smul]
      congr 1
      change ekB.symm (ekQuot (ekC (1 ⊗ₜ[R𝔭] (1 ⊗ₜ[R] c)))) = 1 ⊗ₜ[R𝔭] ψ𝔭 (1 ⊗ₜ[R] c)
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul, hekQuot,
        Algebra.TensorProduct.cancelBaseChange_symm_tmul]
      rfl
    | add x₁ x₂ hx₁ hx₂ => simp only [TensorProduct.tmul_add, map_add, hx₁, hx₂]
  let qC := TensorProduct.quotTensorEquivQuotSMul C𝔭 (maximalIdeal R𝔭)
  let qB := TensorProduct.quotTensorEquivQuotSMul B𝔭 (maximalIdeal R𝔭)
  have hψ𝔭_surj : Function.Surjective ψ𝔭 := by
    rw [← AlgHom.coe_toLinearMap, ← LinearMap.range_eq_top]
    apply top_le_iff.mp
    refine Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal R𝔭)
      Module.Finite.fg_top (IsLocalRing.ringJacobson_eq_maximalIdeal R𝔭).ge fun b _ ↦ ?_
    obtain ⟨y, hy⟩ := ek.surjective (1 ⊗ₜ[R𝔭] b)
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (qC y)
    have hyc : y = 1 ⊗ₜ[R𝔭] c := by
      rw [← qC.symm_apply_apply y, ← hc, TensorProduct.quotTensorEquivQuotSMul_symm_mk]
    have hbc : (1 : k𝔭) ⊗ₜ[R𝔭] b = 1 ⊗ₜ[R𝔭] ψ𝔭 c := by
      rw [← hy, hyc]
      exact DFunLike.congr_fun hek (1 ⊗ₜ[R𝔭] c)
    have hqeq : (Submodule.Quotient.mk b : B𝔭 ⧸ (maximalIdeal R𝔭 • (⊤ : Submodule R𝔭 B𝔭))) =
        Submodule.Quotient.mk (ψ𝔭 c) := by
      rw [← qB.apply_symm_apply (Submodule.Quotient.mk b),
        ← qB.apply_symm_apply (Submodule.Quotient.mk (ψ𝔭 c)),
        TensorProduct.quotTensorEquivQuotSMul_symm_mk,
        TensorProduct.quotTensorEquivQuotSMul_symm_mk, hbc]
    have hdiff : b - ψ𝔭 c ∈ (maximalIdeal R𝔭 • (⊤ : Submodule R𝔭 B𝔭)) :=
      (Submodule.Quotient.eq _).mp hqeq
    exact Submodule.mem_sup.mpr ⟨ψ𝔭 c, ⟨c, rfl⟩, b - ψ𝔭 c, hdiff, add_sub_cancel _ _⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property ψ𝔭.toLinearMap LinearMap.id hψ𝔭_surj
  let K := LinearMap.ker ψ𝔭.toLinearMap
  let p : C𝔭 →ₗ[R𝔭] K :=
    { toFun := fun c ↦ ⟨c - s (ψ𝔭 c), by
        rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, sub_eq_zero]
        exact (LinearMap.congr_fun hs (ψ𝔭 c)).symm⟩
      map_add' := fun x y ↦ by ext; simp [map_add]; abel
      map_smul' := fun r x ↦ by ext; simp [map_smul, smul_sub] }
  have hp_surj : Function.Surjective p := fun ⟨x, hx⟩ ↦ ⟨x, by
    have hx0 : ψ𝔭 x = 0 := hx
    ext
    simp [p, hx0]⟩
  have _ : Module.Finite R𝔭 K := Module.Finite.of_surjective p hp_surj
  have hKbot : (⊤ : Submodule R𝔭 K) = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R𝔭) ⊤
      Module.Finite.fg_top (fun ⟨x, hx⟩ _ ↦ ?_)
      (IsLocalRing.ringJacobson_eq_maximalIdeal R𝔭).ge
    have hx0 : ψ𝔭 x = 0 := hx
    have hkx : ek (1 ⊗ₜ[R𝔭] x) = 0 :=
      (DFunLike.congr_fun hek (1 ⊗ₜ[R𝔭] x)).trans (by simp [hx0])
    have h1x : (1 : k𝔭) ⊗ₜ[R𝔭] x = 0 := ek.injective (by simpa using hkx)
    have hx_smul : x ∈ maximalIdeal R𝔭 • (⊤ : Submodule R𝔭 C𝔭) := by
      refine (Submodule.Quotient.mk_eq_zero (maximalIdeal R𝔭 • (⊤ : Submodule R𝔭 C𝔭))).mp ?_
      rw [← qC.apply_symm_apply (Submodule.Quotient.mk x),
        TensorProduct.quotTensorEquivQuotSMul_symm_mk, h1x, map_zero]
    have hpx : p x = ⟨x, hx⟩ := by
      ext
      simp [p, hx0]
    rw [← hpx]
    have hmap : Submodule.map p (maximalIdeal R𝔭 • (⊤ : Submodule R𝔭 C𝔭)) ≤
        maximalIdeal R𝔭 • (⊤ : Submodule R𝔭 K) := by
      rw [Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top
    exact hmap (Submodule.mem_map_of_mem hx_smul)
  have hψ𝔭_inj : Function.Injective ψ𝔭 := by
    rw [← AlgHom.coe_toLinearMap, injective_iff_map_eq_zero]
    intro x hx
    exact congrArg Subtype.val ((Submodule.eq_bot_iff _).mp hKbot ⟨x, hx⟩ trivial)
  let e𝔭 : C𝔭 ≃ₐ[R𝔭] B𝔭 := AlgEquiv.ofBijective ψ𝔭 ⟨hψ𝔭_inj, hψ𝔭_surj⟩
  have he𝔭 : ∀ x : C𝔭, e𝔭 x = ψ𝔭 x := fun _ ↦ rfl
  let F := FractionRing R
  let _ : Algebra R𝔭 F :=
    (IsLocalization.lift (M := 𝔭.primeCompl) (S := R𝔭) (g := algebraMap R F) fun ⟨u, hu⟩ ↦
      isUnit_iff_ne_zero.mpr ((IsFractionRing.to_map_eq_zero_iff (K := F)).not.mpr
        fun h0 ↦ hu (by
          change u ∈ 𝔭
          have hu0 : u = 0 := h0
          rw [hu0]
          exact 𝔭.zero_mem))).toAlgebra
  have _ : IsScalarTower R R𝔭 F :=
    .of_algebraMap_eq fun r ↦ (IsLocalization.lift_eq _ r).symm
  let eFC : F ⊗[R𝔭] C𝔭 ≃ₐ[F] F ⊗[R] C :=
    Algebra.TensorProduct.cancelBaseChange R R𝔭 F F C
  let eFB : F ⊗[R𝔭] B𝔭 ≃ₐ[F] F ⊗[R] B :=
    Algebra.TensorProduct.cancelBaseChange R R𝔭 F F B
  let eF : F ⊗[R] C ≃ₐ[F] F ⊗[R] B :=
    eFC.symm.trans ((Algebra.TensorProduct.congr AlgEquiv.refl e𝔭).trans eFB)
  have heF : ∀ c : C, eF (1 ⊗ₜ[R] c) = 1 ⊗ₜ[R] ψ c := by
    intro c
    change eFB (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) e𝔭
      (eFC.symm (1 ⊗ₜ[R] c))) = 1 ⊗ₜ[R] ψ c
    rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, map_one]
    change eFB (1 ⊗ₜ[R𝔭] Algebra.TensorProduct.map (AlgHom.id R𝔭 R𝔭) ψ (1 ⊗ₜ[R] c)) =
      1 ⊗ₜ[R] ψ c
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  have hincC :
      Function.Injective (Algebra.TensorProduct.includeRight (R := R) (A := F) (B := C)) :=
    injective_includeRight_fractionRing R C
  have hincB :
      Function.Injective (Algebra.TensorProduct.includeRight (R := R) (A := F) (B := B)) :=
    injective_includeRight_fractionRing R B
  have hψ_inj : Function.Injective ψ := by
    intro c₁ c₂ hc
    apply hincC
    apply eF.injective
    change eF (1 ⊗ₜ[R] c₁) = eF (1 ⊗ₜ[R] c₂)
    rw [heF c₁, heF c₂, hc]
  have hψ_surj : Function.Surjective ψ := by
    intro b
    obtain ⟨x, hx⟩ := eF.surjective (1 ⊗ₜ[R] b)
    have hb_int : _root_.IsIntegral R b := Algebra.IsIntegral.isIntegral b
    have h1b_int : _root_.IsIntegral R ((1 : F) ⊗ₜ[R] b) :=
      hb_int.map (Algebra.TensorProduct.includeRight (R := R) (A := F) (B := B))
    have hx_eq : x = eF.symm ((1 : F) ⊗ₜ[R] b) := (eF.symm_apply_eq.mpr hx.symm).symm
    have hx_int : _root_.IsIntegral R x := by
      rw [hx_eq]
      exact h1b_int.map (eF.symm.toAlgHom.restrictScalars R)
    obtain ⟨c, hc⟩ := mem_range_algebraMap_tensorProduct_of_isIntegral hnormal hx_int
    refine ⟨c, hincB ?_⟩
    change (1 : F) ⊗ₜ[R] ψ c = 1 ⊗ₜ[R] b
    rw [← heF c, ← hx]
    exact congrArg eF hc
  let e : C ≃ₐ[R] B := AlgEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  exact Algebra.Etale.of_equiv e.symm

/-- Inductive step for purity on a complete regular local ring `R` of dimension at least 3,
assuming purity holds for every regular local ring of dimension one smaller. -/
private lemma purityHolds_of_isAdicComplete_step
    {R : Type u} [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (hdim : 3 ≤ ringKrullDim R)
    (IH : ∀ {S : Type u} [CommRing S] [IsRegularLocalRing S],
      (maximalIdeal S).spanFinrank + 1 = (maximalIdeal R).spanFinrank →
        TauCeti.IsLocalRing.PurityHolds S) :
    TauCeti.IsLocalRing.PurityHolds R := by
  have hdim2 : 2 ≤ ringKrullDim R := le_trans (by decide) hdim
  rw [TauCeti.IsLocalRing.purityHolds_iff_forall_etale hdim2]
  intro C_alg
  obtain ⟨hC_fin, hC_tf, hnormal, het⟩ :=
    (TauCeti.IsLocalRing.finiteNormalPuncturedEtale_iff R _).mp C_alg.property
  let C : Type u := C_alg.obj
  have hdim_pos : 0 < ringKrullDim R := lt_of_lt_of_le (by decide) hdim
  obtain ⟨f, hf_mem, hf_not_sq, _⟩ :=
    TauCeti.IsLocalRing.exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes hdim_pos
  have hf0 : f ≠ 0 := fun h ↦ hf_not_sq (h ▸ Ideal.zero_mem _)
  let 𝔭 : Ideal R := Ideal.span {f}
  have _ : 𝔭.IsPrime :=
    TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hf_mem hf_not_sq
  let R₀ := R ⧸ 𝔭
  have _ : IsRegularLocalRing R₀ :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton hf_mem hf_not_sq
  have hrank₀ : (maximalIdeal R₀).spanFinrank + 1 = (maximalIdeal R).spanFinrank :=
    TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one hf0
  have hpurity₀ : TauCeti.IsLocalRing.PurityHolds R₀ := IH hrank₀
  have hdim₀ : 2 ≤ ringKrullDim R₀ := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R₀)]
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)] at hdim
    have hrank_ge : 3 ≤ (maximalIdeal R).spanFinrank := by exact_mod_cast hdim
    have hrank₀_ge : 2 ≤ (maximalIdeal R₀).spanFinrank := by omega
    exact_mod_cast hrank₀_ge
  have hdepth₀ : 2 ≤ depth (ModuleCat.of R₀ R₀) := by
    have hd := TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim (R := R₀)
    have h2 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ depth (ModuleCat.of R₀ R₀) := hd ▸ hdim₀
    exact_mod_cast h2
  let C₀ := R₀ ⊗[R] C
  let g := Spec.map (CommRingCat.ofHom (algebraMap R C))
  let g₀ := Spec.map (CommRingCat.ofHom (algebraMap R₀ C₀))
  let U := TauCeti.IsLocalRing.puncturedSpectrum R
  let U₀ := TauCeti.IsLocalRing.puncturedSpectrum R₀
  let qR := Spec.map (CommRingCat.ofHom (algebraMap R R₀))
  have h_inc : Set.range (U₀.ι ≫ qR) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine (TauCeti.IsLocalRing.mem_puncturedSpectrum_iff R _).2 fun hx ↦ ?_
    have hcomap : (U₀.ι x).asIdeal.comap (algebraMap R R₀) = maximalIdeal R :=
      congrArg PrimeSpectrum.asIdeal hx
    have hmap : maximalIdeal R₀ = (maximalIdeal R).map (algebraMap R R₀) :=
      (IsLocalRing.map_maximalIdeal_of_surjective (R := R) (S := R₀) _
        Ideal.Quotient.mk_surjective).symm
    have hle : maximalIdeal R₀ ≤ (U₀.ι x).asIdeal := by
      rw [hmap, Ideal.map_le_iff_le_comap, hcomap]
    have heq : (U₀.ι x).asIdeal = maximalIdeal R₀ :=
      (maximalIdeal.isMaximal R₀).eq_of_le (U₀.ι x).2.ne_top hle |>.symm
    exact (TauCeti.IsLocalRing.mem_puncturedSpectrum_iff R₀ (U₀.ι x)).1 x.2 (PrimeSpectrum.ext heq)
  let qU : U₀.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (U₀.ι ≫ qR) h_inc
  have hqU : qU ≫ U.ι = U₀.ι ≫ qR := IsOpenImmersion.lift_fac _ _ _
  have _ : Algebra.FinitePresentation R C :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have het_U : Etale (pullback.snd g U.ι) :=
    TauCeti.IsLocalRing.etale_pullback_snd_puncturedSpectrum het
  let eC₀ : pullback qR g ≅ Spec (.of C₀) := pullbackSpecIso R R₀ C
  have hpb_C₀ : IsPullback g₀ (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := R) (A := R₀) (B := C)).toRingHom)) qR g := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback qR g) eC₀ (Iso.refl _)
      (Iso.refl _) (Iso.refl _) ?_ ?_ (Category.id_comp _).symm (Category.comp_id _)
    · simp only [Iso.refl_hom, Category.comp_id]
      rw [← Iso.inv_comp_eq]
      exact pullbackSpecIso_inv_fst' R R₀ C
    · simp only [Iso.refl_hom, Category.comp_id]
      rw [← Iso.inv_comp_eq]
      exact pullbackSpecIso_inv_snd R R₀ C
  have hpb_U₀ : IsPullback (pullback.fst g₀ U₀.ι) (pullback.snd g₀ U₀.ι) g₀ U₀.ι :=
    IsPullback.of_hasPullback g₀ U₀.ι
  have hpb_g₀U : IsPullback
      (pullback.fst g₀ U₀.ι ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R) (A := R₀) (B := C)).toRingHom))
      (pullback.snd g₀ U₀.ι) g (qU ≫ U.ι) := by
    rw [hqU]
    exact hpb_U₀.paste_horiz hpb_C₀.flip
  have hpb_V₀ : IsPullback
      ((IsPullback.of_hasPullback g U.ι).lift
        (pullback.fst g₀ U₀.ι ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := R) (A := R₀) (B := C)).toRingHom))
        (pullback.snd g₀ U₀.ι ≫ qU) (by simpa [Category.assoc] using hpb_g₀U.w))
      (pullback.snd g₀ U₀.ι) (pullback.snd g U.ι) qU :=
    IsPullback.of_right' (by simpa [Category.assoc] using hpb_g₀U) (IsPullback.of_hasPullback g U.ι)
  have het_V₀ : Etale (pullback.snd g₀ U₀.ι) :=
    MorphismProperty.of_isPullback hpb_V₀ het_U
  have _ : IsFinite g₀ :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hfin_V₀ : IsFinite (pullback.snd g₀ U₀.ι) :=
    MorphismProperty.of_isPullback hpb_U₀ inferInstance
  let V₀ : TauCeti.FiniteEtaleScheme U₀.toScheme :=
    ⟨Over.mk (pullback.snd g₀ U₀.ι),
      (TauCeti.finiteEtaleSchemeProperty_iff _).mpr ⟨hfin_V₀, het_V₀⟩⟩
  have hV₀_ext : ∃ Y : TauCeti.FiniteEtaleScheme (Spec (.of R₀)),
      Nonempty ((TauCeti.IsLocalRing.restrictPunctured R₀).obj Y ≅ V₀) :=
    (TauCeti.IsLocalRing.purityHolds_iff R₀).mp hpurity₀ V₀
  have hB₀_fe :=
    (TauCeti.IsLocalRing.extends_iff_sections_finiteEtale R₀ hdepth₀ V₀).mp hV₀_ext
  let φ₀ := (Scheme.ΓSpecIso (.of R₀)).inv ≫ (V₀.obj.hom ≫ U₀.ι).appTop
  let B₀ := Γ(V₀.obj.left, ⊤)
  let _ : Algebra R₀ B₀ := φ₀.hom.toAlgebra
  have _ : Module.Finite R₀ B₀ := hB₀_fe.1
  have _ : Algebra.Etale R₀ B₀ := hB₀_fe.2
  let ψ₀_ring : C₀ →+* B₀ :=
    ((Scheme.ΓSpecIso (.of C₀)).inv ≫ (pullback.fst g₀ U₀.ι).appTop).hom
  let ψ₀_Quot : C₀ →ₐ[R₀] B₀ :=
    { ψ₀_ring with
      commutes' := fun r ↦ by
        have hnat : (Scheme.ΓSpecIso (.of R₀)).inv ≫ g₀.appTop =
            CommRingCat.ofHom (algebraMap R₀ C₀) ≫ (Scheme.ΓSpecIso (.of C₀)).inv :=
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R₀ C₀))).symm
        have h1 : ((Scheme.ΓSpecIso (.of C₀)).inv ≫ (pullback.fst g₀ U₀.ι).appTop).hom
            (algebraMap R₀ C₀ r) =
            ((Scheme.ΓSpecIso (.of R₀)).inv ≫ (pullback.fst g₀ U₀.ι ≫ g₀).appTop).hom r := by
          rw [Scheme.Hom.comp_appTop, ← Category.assoc, hnat, Category.assoc]
          rfl
        have hcon := congrArg (fun k : V₀.obj.left ⟶ Spec (.of R₀) ↦
          ((Scheme.ΓSpecIso (.of R₀)).inv ≫ k.appTop).hom r) (pullback.condition (f := g₀)
            (g := U₀.ι))
        dsimp only [φ₀, ψ₀_ring, V₀]
        exact h1.trans hcon }
  let F₀ := FractionRing R₀
  let j₀ := Spec.map (CommRingCat.ofHom (algebraMap R₀ F₀))
  have hj₀_sub : Set.range j₀ ⊆ Set.range U₀.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine (TauCeti.IsLocalRing.mem_puncturedSpectrum_iff R₀ _).2 fun hx ↦ ?_
    have hbot : (x.asIdeal.comap (algebraMap R₀ F₀)) = ⊥ := by
      rw [(Ideal.eq_bot_or_top x.asIdeal).resolve_right x.2.ne_top,
        Ideal.comap_bot_of_injective _ (IsFractionRing.injective R₀ F₀)]
    have hmax : (⊥ : Ideal R₀) = maximalIdeal R₀ :=
      hbot.symm.trans (congrArg PrimeSpectrum.asIdeal hx)
    have hpos₀ : 0 < ringKrullDim R₀ := lt_of_lt_of_le (by decide) hdim₀
    have h0ht : ((maximalIdeal R₀).height : WithBot ℕ∞) = 0 := by
      have h0 : (maximalIdeal R₀).height = 0 := by
        rw [← hmax, Ideal.height_bot]
      exact_mod_cast h0
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at h0ht
    rw [h0ht] at hpos₀
    exact hpos₀.false
  let j₀' : Spec (.of F₀) ⟶ U₀.toScheme := IsOpenImmersion.lift U₀.ι j₀ hj₀_sub
  have hj₀' : j₀' ≫ U₀.ι = j₀ := IsOpenImmersion.lift_fac _ _ _
  have _ : IsFinite V₀.obj.hom := ((TauCeti.finiteEtaleSchemeProperty_iff _).mp V₀.property).1
  have hpb_V₀_Spec : IsPullback V₀.obj.hom V₀.obj.left.toSpecΓ U₀.ι
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ B₀))) :=
    TauCeti.IsLocalRing.isPullback_puncturedSpectrum_toSpecΓ R₀ hdepth₀ V₀.obj.hom
  have hspec_psi : V₀.obj.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ₀_ring) =
      pullback.fst g₀ U₀.ι := by
    have hnat := Scheme.toSpecΓ_naturality (pullback.fst g₀ U₀.ι)
    have hiso : (Spec (.of C₀)).toSpecΓ ≫
        Spec.map (Scheme.ΓSpecIso (.of C₀)).inv = 𝟙 (Spec (.of C₀)) :=
      ΓSpec.adjunction.right_triangle_components (Opposite.op (CommRingCat.of C₀))
    change (pullback g₀ U₀.ι).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ₀_ring) =
      pullback.fst g₀ U₀.ι
    calc (pullback g₀ U₀.ι).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ₀_ring)
        = (pullback g₀ U₀.ι).toSpecΓ ≫ Spec.map (pullback.fst g₀ U₀.ι).appTop ≫
            Spec.map (Scheme.ΓSpecIso (.of C₀)).inv := by
          simp [ψ₀_ring]
      _ = ((pullback g₀ U₀.ι).toSpecΓ ≫ Spec.map (pullback.fst g₀ U₀.ι).appTop) ≫
            Spec.map (Scheme.ΓSpecIso (.of C₀)).inv := by rw [Category.assoc]
      _ = (pullback.fst g₀ U₀.ι ≫ (Spec (.of C₀)).toSpecΓ) ≫
            Spec.map (Scheme.ΓSpecIso (.of C₀)).inv := by rw [hnat]
      _ = pullback.fst g₀ U₀.ι ≫ ((Spec (.of C₀)).toSpecΓ ≫
            Spec.map (Scheme.ΓSpecIso (.of C₀)).inv) := by rw [Category.assoc]
      _ = pullback.fst g₀ U₀.ι := by rw [hiso, Category.comp_id]
  have hpb_F₀B₀ : IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap F₀ (F₀ ⊗[R₀] B₀))))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R₀) (A := F₀)
        (B := B₀)).toRingHom))
      j₀ (Spec.map (CommRingCat.ofHom (algebraMap R₀ B₀))) := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback j₀
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ B₀))))
      (pullbackSpecIso R₀ F₀ B₀) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (Category.id_comp _).symm (Category.comp_id _)
    · simp only [Iso.refl_hom, Category.comp_id]
      rw [← Iso.inv_comp_eq]; exact pullbackSpecIso_inv_fst' R₀ F₀ B₀
    · simp only [Iso.refl_hom, Category.comp_id]
      rw [← Iso.inv_comp_eq]; exact pullbackSpecIso_inv_snd R₀ F₀ B₀
  have hpb_F₀C₀ : IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap F₀ (F₀ ⊗[R₀] C₀))))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R₀) (A := F₀)
        (B := C₀)).toRingHom))
      j₀ g₀ := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback j₀ g₀)
      (pullbackSpecIso R₀ F₀ C₀) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (Category.id_comp _).symm (Category.comp_id _)
    · simp only [Iso.refl_hom, Category.comp_id]
      rw [← Iso.inv_comp_eq]; exact pullbackSpecIso_inv_fst' R₀ F₀ C₀
    · simp only [Iso.refl_hom, Category.comp_id]
      rw [← Iso.inv_comp_eq]; exact pullbackSpecIso_inv_snd R₀ F₀ C₀
  have hpb_j₀V₀_B : IsPullback
      (pullback.fst j₀' V₀.obj.hom)
      (pullback.snd j₀' V₀.obj.hom ≫ V₀.obj.left.toSpecΓ)
      (j₀' ≫ U₀.ι) (Spec.map (CommRingCat.ofHom (algebraMap R₀ B₀))) :=
    (IsPullback.of_hasPullback j₀' V₀.obj.hom).paste_vert hpb_V₀_Spec
  have hpb_j₀V₀_C : IsPullback
      (pullback.fst j₀' V₀.obj.hom)
      (pullback.snd j₀' V₀.obj.hom ≫ pullback.fst g₀ U₀.ι)
      (j₀' ≫ U₀.ι) g₀ :=
    (IsPullback.of_hasPullback j₀' V₀.obj.hom).paste_vert hpb_U₀.flip
  rw [hj₀'] at hpb_j₀V₀_B hpb_j₀V₀_C
  let eB_j := hpb_F₀B₀.isoIsPullback _ _ hpb_j₀V₀_B
  let eC_j := hpb_F₀C₀.isoIsPullback _ _ hpb_j₀V₀_C
  let eF₀_scheme : Spec (.of (F₀ ⊗[R₀] B₀)) ≅ Spec (.of (F₀ ⊗[R₀] C₀)) :=
    eB_j ≪≫ eC_j.symm
  have heF₀_map : eF₀_scheme.hom = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id F₀ F₀) ψ₀_Quot).toRingHom) := by
    apply hpb_F₀C₀.hom_ext
    · have h1 : eF₀_scheme.hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap F₀ (F₀ ⊗[R₀] C₀))) =
          Spec.map (CommRingCat.ofHom (algebraMap F₀ (F₀ ⊗[R₀] B₀))) := by
        calc eF₀_scheme.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap F₀ (F₀ ⊗[R₀] C₀)))
            = eB_j.hom ≫ (eC_j.inv ≫
                Spec.map (CommRingCat.ofHom (algebraMap F₀ (F₀ ⊗[R₀] C₀)))) := by
              simp [eF₀_scheme, Category.assoc]
          _ = eB_j.hom ≫ pullback.fst j₀' V₀.obj.hom := by
              rw [hpb_F₀C₀.isoIsPullback_inv_fst _ _ hpb_j₀V₀_C]
          _ = Spec.map (CommRingCat.ofHom (algebraMap F₀ (F₀ ⊗[R₀] B₀))) :=
              hpb_F₀B₀.isoIsPullback_hom_fst _ _ hpb_j₀V₀_B
      rw [h1, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      ext a
      simp
    · have h2 : eF₀_scheme.hom ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
          (R := R₀) (A := F₀) (B := C₀)).toRingHom) =
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R₀) (A := F₀)
            (B := B₀)).toRingHom) ≫ Spec.map (CommRingCat.ofHom ψ₀_ring) := by
        calc eF₀_scheme.hom ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
                (R := R₀) (A := F₀) (B := C₀)).toRingHom)
            = eB_j.hom ≫ (eC_j.inv ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
                (R := R₀) (A := F₀) (B := C₀)).toRingHom)) := by
              simp [eF₀_scheme, Category.assoc]
          _ = eB_j.hom ≫ (pullback.snd j₀' V₀.obj.hom ≫ pullback.fst g₀ U₀.ι) := by
              rw [hpb_F₀C₀.isoIsPullback_inv_snd _ _ hpb_j₀V₀_C]
          _ = (eB_j.hom ≫ pullback.snd j₀' V₀.obj.hom ≫ V₀.obj.left.toSpecΓ) ≫
                Spec.map (CommRingCat.ofHom ψ₀_ring) := by
              simp [Category.assoc, hspec_psi]
          _ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R₀) (A := F₀)
                (B := B₀)).toRingHom) ≫ Spec.map (CommRingCat.ofHom ψ₀_ring) := by
              rw [hpb_F₀B₀.isoIsPullback_hom_snd _ _ hpb_j₀V₀_B]
      rw [h2, ← Spec.map_comp, ← Spec.map_comp]
      refine congrArg (fun f : CommRingCat.of C₀ ⟶ CommRingCat.of (F₀ ⊗[R₀] B₀) ↦ Spec.map f) ?_
      exact CommRingCat.hom_ext (RingHom.ext fun x ↦ by simp [ψ₀_Quot, ψ₀_ring])
  have hiso_map : IsIso (Scheme.Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id F₀ F₀) ψ₀_Quot).toRingHom).op) := by
    change IsIso (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id F₀ F₀) ψ₀_Quot).toRingHom))
    rw [← heF₀_map]; infer_instance
  have hiso_op : IsIso (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id F₀ F₀) ψ₀_Quot).toRingHom).op :=
    isIso_of_fully_faithful Scheme.Spec _
  have hiso_ring : IsIso (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id F₀ F₀) ψ₀_Quot).toRingHom) :=
    isIso_of_op _
  have hbij_F₀ : Function.Bijective
      (Algebra.TensorProduct.map (AlgHom.id F₀ F₀) ψ₀_Quot) :=
    (ConcreteCategory.isIso_iff_bijective _).mp hiso_ring
  let eF₀ : F₀ ⊗[R₀] C₀ ≃ₐ[F₀] F₀ ⊗[R₀] B₀ :=
    AlgEquiv.ofBijective _ hbij_F₀
  have _ : IsAdicComplete 𝔭 R := IsAdicComplete.span_singleton_of_mem hf_mem
  obtain ⟨B, _, _, _, _, ⟨eB₀⟩⟩ :=
    TauCeti.HenselianRing.exists_etale_and_finite_and_tensorProduct_algEquiv 𝔭 B₀
  let qB_eq : (B ⧸ 𝔭.map (algebraMap R B)) ≃ₐ[R₀] R₀ ⊗[R] B :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor B 𝔭
  let _ : Algebra R B₀ := RingHom.toAlgebra (φ₀.hom.comp (algebraMap R R₀))
  have _ : IsScalarTower R R₀ B₀ := IsScalarTower.of_algebraMap_eq' rfl
  let ψ₀ : C →ₐ[R] B ⧸ 𝔭.map (algebraMap R B) :=
    (qB_eq.symm.toAlgHom.restrictScalars R).comp
      ((eB₀.symm.toAlgHom.restrictScalars R).comp
        ((ψ₀_Quot.restrictScalars R).comp
          (Algebra.TensorProduct.includeRight (R := R) (A := R₀) (B := C))))
  obtain ⟨ψ, hψ⟩ := lift_algHom_to_completion hdim het hf_mem hf0 ψ₀
  let k𝔭 := 𝔭.ResidueField
  let ek_F₀ : F₀ ≃ₐ[R₀] k𝔭 := IsLocalization.algEquiv (nonZeroDivisors R₀) F₀ k𝔭
  let _ : Algebra F₀ k𝔭 := ek_F₀.toAlgHom.toRingHom.toAlgebra
  have _ : IsScalarTower R₀ F₀ k𝔭 :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (ek_F₀.commutes r).symm
  let ekQuot : k𝔭 ⊗[R] C ≃ₐ[k𝔭] k𝔭 ⊗[R] B :=
    (Algebra.TensorProduct.cancelBaseChange R R₀ k𝔭 k𝔭 C).symm.trans
      (((Algebra.TensorProduct.cancelBaseChange R₀ F₀ k𝔭 k𝔭 C₀).symm.trans
        ((Algebra.TensorProduct.congr AlgEquiv.refl
          (eF₀.trans (Algebra.TensorProduct.congr AlgEquiv.refl eB₀.symm))).trans
          (Algebra.TensorProduct.cancelBaseChange R₀ F₀ k𝔭 k𝔭 (R₀ ⊗[R] B)))).trans
        (Algebra.TensorProduct.cancelBaseChange R R₀ k𝔭 k𝔭 B))
  have hekQuot : ∀ c : C, ekQuot (1 ⊗ₜ[R] c) = 1 ⊗ₜ[R] ψ c := by
    intro c
    have hc₀ : qB_eq (Ideal.Quotient.mk (𝔭.map (algebraMap R B)) (ψ c)) =
        eB₀.symm (ψ₀_Quot (1 ⊗ₜ[R] c)) := by
      rw [hψ c]
      exact qB_eq.apply_symm_apply _
    have hc₁ : qB_eq (Ideal.Quotient.mk (𝔭.map (algebraMap R B)) (ψ c)) =
        (1 : R₀) ⊗ₜ[R] ψ c := rfl
    have hc₀' : eB₀.symm (ψ₀_Quot (1 ⊗ₜ[R] c)) = (1 : R₀) ⊗ₜ[R] ψ c :=
      hc₀.symm.trans hc₁
    have heB_eq : (eF₀.trans (Algebra.TensorProduct.congr AlgEquiv.refl eB₀.symm))
        ((1 : F₀) ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[R] c)) = (1 : F₀) ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[R] ψ c) := by
      change (Algebra.TensorProduct.congr (AlgEquiv.refl : F₀ ≃ₐ[F₀] F₀) eB₀.symm)
        (eF₀ ((1 : F₀) ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[R] c))) = _
      have heF₀_c : eF₀ ((1 : F₀) ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[R] c)) = 1 ⊗ₜ[R₀] ψ₀_Quot (1 ⊗ₜ[R] c) := by
        change (Algebra.TensorProduct.map (AlgHom.id F₀ F₀) ψ₀_Quot)
          ((1 : F₀) ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[R] c)) = _
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rw [heF₀_c, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
      exact congrArg ((1 : F₀) ⊗ₜ[R₀] ·) hc₀'
    dsimp only [ekQuot, AlgEquiv.trans_apply]
    rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
    change (Algebra.TensorProduct.cancelBaseChange R R₀ k𝔭 k𝔭 B)
      ((Algebra.TensorProduct.cancelBaseChange R₀ F₀ k𝔭 k𝔭 (R₀ ⊗[R] B))
        (1 ⊗ₜ[F₀] (eF₀.trans (Algebra.TensorProduct.congr AlgEquiv.refl eB₀.symm))
          ((1 : F₀) ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[R] c)))) = _
    rw [heB_eq, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul,
      Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  exact algEquiv_of_baseChange_fractionRingQuot_bijective hdim hnormal het
    hf_mem hf_not_sq ψ ekQuot hekQuot

/-- Purity holds for every regular local ring of dimension `n ≥ 2`, proved by induction on `n`. -/
private lemma purityHolds_of_spanFinrank_eq :
    ∀ (n : ℕ) {R : Type u} [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = n → 2 ≤ ringKrullDim R → TauCeti.IsLocalRing.PurityHolds R
  | 0, R, _, _, hr, hdim => by
    have h0 : ringKrullDim R = 0 := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hr]; rfl
    rw [h0] at hdim
    exact absurd hdim (by decide)
  | 1, R, _, _, hr, hdim => by
    have h1 : ringKrullDim R = 1 := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hr]; rfl
    rw [h1] at hdim
    exact absurd hdim (by decide)
  | 2, R, _, _, hr, _ =>
    TauCeti.IsLocalRing.purityHolds_of_ringKrullDim_eq_two (by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hr]; rfl)
  | d + 3, R, _, _, hr, hdim => by
    have hdepth : 2 ≤ depth (ModuleCat.of R R) := by
      have hd := TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim (R := R)
      have h2 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ depth (ModuleCat.of R R) := hd ▸ hdim
      exact_mod_cast h2
    rw [TauCeti.IsLocalRing.purityHolds_iff]
    intro V
    rw [TauCeti.IsLocalRing.extends_iff_completion_extends_of_two_le_depth hdepth V]
    let Rhat := AdicCompletion (maximalIdeal R) R
    have hdim_hat : 3 ≤ ringKrullDim Rhat := by
      rw [TauCeti.AdicCompletion.ringKrullDim_eq,
        ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hr]
      exact_mod_cast (by omega : 3 ≤ d + 3)
    have hr_hat : (maximalIdeal Rhat).spanFinrank = d + 3 := by
      have heq := TauCeti.AdicCompletion.ringKrullDim_eq (R := R)
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := Rhat),
        ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hr] at heq
      exact_mod_cast heq
    have hpurity_hat : TauCeti.IsLocalRing.PurityHolds Rhat :=
      purityHolds_of_isAdicComplete_step hdim_hat fun {S} _ _ hs ↦
        purityHolds_of_spanFinrank_eq (d + 2)
          (by have := hs.trans hr_hat; omega)
          (by
            have := hs.trans hr_hat
            rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)]
            exact_mod_cast (by omega : 2 ≤ (maximalIdeal S).spanFinrank))
    exact (TauCeti.IsLocalRing.purityHolds_iff Rhat).mp hpurity_hat _

end PurityHelpers

/-- **Grothendieck's Purity Theorem for Regular Local Rings (Stacks 0BMA)**:
Every finite étale cover of the punctured spectrum of a regular local ring `R` of Krull dimension
at least two extends to a finite étale scheme over `Spec R`. -/
theorem purityHolds_of_isRegularLocalRing
    {R : Type u} [CommRing R] [IsRegularLocalRing R] (hdim : 2 ≤ ringKrullDim R) :
    TauCeti.IsLocalRing.PurityHolds R :=
  purityHolds_of_spanFinrank_eq (maximalIdeal R).spanFinrank rfl hdim

end

end AlgebraicGeometry
