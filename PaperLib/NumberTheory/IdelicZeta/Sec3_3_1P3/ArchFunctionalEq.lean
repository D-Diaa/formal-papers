/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.ArchEulerStrip

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Circle
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Archimedean Product Zeta Functional Equation, Entire Continuation, and Strip Bounds

For a number field `F` and a unitary `S`-local character `χ : SLocalUnitaryChar F S_f`, this
module establishes Tate's Fubini pairing symmetry, the local functional equation on `0 < s.re < 1`,
entire continuation `archZetaDivEuler` of `archProductZeta χ φ s / archEulerFactor χ s` to `ℂ`,
the global functional equation on `ℂ`, and vertical strip derivative bounds against
`exp (-(d * π / 4) * |t|)`.

## Main definitions

* `IdelicZeta.archZetaDivEuler`: entire continuation of
  `archProductZeta χ φ s / archEulerFactor χ s` to all of `ℂ`.

## Main results

* `IdelicZeta.archProductZeta_mul_fourier_eq`: Tate's Fubini pairing symmetry on `0 < s.re < 1`.
* `IdelicZeta.archProductZeta_div_euler_eq_functional_eq` and
  `IdelicZeta.archProductZeta_eq_rho_mul_fourier`: local functional equation on `0 < s.re < 1`.
* `IdelicZeta.differentiable_archZetaDivEuler` and `IdelicZeta.analyticOnNhd_archZetaDivEuler`:
  `archZetaDivEuler χ φ` is entire on `ℂ`.
* `IdelicZeta.archZetaDivEuler_functional_eq`: global functional equation
  `archZetaDivEuler χ φ s = archLocalEpsilon χ * archZetaDivEuler χ⁻¹ (archFourier φ) (1 - s)`.
* `IdelicZeta.exists_strip_schwartz_mul_exp_archZetaDivEuler`: uniform vertical strip derivative
  bounds against `(1 + |t|) ^ (-N) * exp ((d * π / 4) * |t|)`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding SchwartzMap Set
open scoped BigOperators FourierTransform NNReal Real Topology

namespace IdelicZeta

attribute [local instance] Classical.propDecidable

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}

/-! ### 1. Tate's Fubini Pairing Symmetry and Functional Equation on `0 < Re s < 1` -/

section FunctionalEqStrip

private def mixedMul (x u : mixedSpace F) : mixedSpace F :=
  (fun w ↦ x.1 w * u.1 w, fun w ↦ x.2 w * u.2 w)

private def mixedMulHomeomorph {x : mixedSpace F}
    (hxR : ∀ w : {w : InfinitePlace F // w.IsReal}, x.1 w ≠ 0)
    (hxC : ∀ w : {w : InfinitePlace F // w.IsComplex}, x.2 w ≠ 0) :
    mixedSpace F ≃ₜ mixedSpace F where
  toFun := mixedMul x
  invFun := mixedMul (fun w ↦ (x.1 w)⁻¹, fun w ↦ (x.2 w)⁻¹)
  left_inv := fun u ↦ by
    ext w
    · simp [mixedMul, inv_mul_cancel_left₀ (hxR w)]
    · simp [mixedMul, inv_mul_cancel_left₀ (hxC w)]
  right_inv := fun u ↦ by
    ext w
    · simp [mixedMul, mul_inv_cancel_left₀ (hxR w)]
    · simp [mixedMul, mul_inv_cancel_left₀ (hxC w)]
  continuous_toFun := by
    unfold mixedMul
    fun_prop
  continuous_invFun := by
    unfold mixedMul
    fun_prop

private def archJac (x : mixedSpace F) : ℝ :=
  (∏ w : {w : InfinitePlace F // w.IsReal}, |x.1 w|) *
    (∏ w : {w : InfinitePlace F // w.IsComplex}, ‖x.2 w‖ ^ 2)

private lemma archJac_pos {x : mixedSpace F}
    (hxR : ∀ w : {w : InfinitePlace F // w.IsReal}, x.1 w ≠ 0)
    (hxC : ∀ w : {w : InfinitePlace F // w.IsComplex}, x.2 w ≠ 0) :
    0 < archJac x :=
  mul_pos
    (Finset.prod_pos fun w _ ↦ abs_pos.mpr (hxR w))
    (Finset.prod_pos fun w _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hxC w)))

private lemma ae_pi_apply_ne_zero {ι K : Type*} [Fintype ι]
    [MeasureSpace K] [SigmaFinite (volume : Measure K)] [Zero K]
    (hzero : (volume : Measure K) {0} = 0)
    (w : ι) :
    ∀ᵐ x : ι → K, x w ≠ 0 := by
  classical
  rw [ae_iff]
  let f : ι → Set K := Function.update (fun _ ↦ Set.univ) w {0}
  have hpre : {x : ι → K | ¬x w ≠ 0} = Set.univ.pi f := by
    ext x
    simp only [Set.mem_ofPred_eq, Classical.not_not, Set.mem_pi, Set.mem_univ, forall_true_left, f]
    constructor
    · intro hx i
      by_cases hi : i = w
      · subst hi; simpa using hx
      · simp [hi]
    · intro h
      simpa using h w
  rw [hpre, MeasureTheory.volume_pi_pi f]
  exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [f, hzero])

private lemma ae_pi_forall_ne_zero {ι K : Type*} [Fintype ι]
    [MeasureSpace K] [SigmaFinite (volume : Measure K)] [Zero K]
    (hzero : (volume : Measure K) {0} = 0) :
    ∀ᵐ x : ι → K, ∀ w : ι, x w ≠ 0 := by
  have hfin : ∀ s : Finset ι, ∀ᵐ x : ι → K, ∀ w ∈ s, x w ≠ 0 := by
    intro s
    induction s using Finset.induction with
    | empty => exact .of_forall fun _ _ hw ↦ absurd hw (Finset.notMem_empty _)
    | @insert a s _ ih =>
      filter_upwards [ae_pi_apply_ne_zero hzero a, ih] with x ha hs w hw
      rcases Finset.mem_insert.mp hw with rfl | hws
      · exact ha
      · exact hs w hws
  filter_upwards [hfin Finset.univ] with x hx w
  exact hx w (Finset.mem_univ w)

private lemma ae_archCoordsNonzero :
    ∀ᵐ x : mixedSpace F,
      (∀ w : {w : InfinitePlace F // w.IsReal}, x.1 w ≠ 0) ∧
      (∀ w : {w : InfinitePlace F // w.IsComplex}, x.2 w ≠ 0) := by
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae]
  · filter_upwards [ae_pi_forall_ne_zero (by simp : (volume : Measure ℝ) {0} = 0)] with x₁ hx₁
    filter_upwards [ae_pi_forall_ne_zero (by simp : (volume : Measure ℂ) {0} = 0)] with x₂ hx₂
    exact ⟨hx₁, hx₂⟩
  · have hmeasR : MeasurableSet {x₁ : {w : InfinitePlace F // w.IsReal} → ℝ | ∀ w, x₁ w ≠ 0} := by
      have h1 : MeasurableSet
          (⋂ w : {w : InfinitePlace F // w.IsReal},
            (fun x₁ : {w : InfinitePlace F // w.IsReal} → ℝ ↦ x₁ w) ⁻¹' {0}ᶜ) :=
        MeasurableSet.iInter fun w ↦ (isOpen_ne.preimage (continuous_apply w)).measurableSet
      have hset : {x₁ : {w : InfinitePlace F // w.IsReal} → ℝ | ∀ w, x₁ w ≠ 0} =
          ⋂ w : {w : InfinitePlace F // w.IsReal},
            (fun x₁ : {w : InfinitePlace F // w.IsReal} → ℝ ↦ x₁ w) ⁻¹' {0}ᶜ :=
        Set.ext fun x₁ ↦ by simp
      rw [hset]
      exact h1
    have hmeasC : MeasurableSet
        {x₂ : {w : InfinitePlace F // w.IsComplex} → ℂ | ∀ w, x₂ w ≠ 0} := by
      have h1 : MeasurableSet
          (⋂ w : {w : InfinitePlace F // w.IsComplex},
            (fun x₂ : {w : InfinitePlace F // w.IsComplex} → ℂ ↦ x₂ w) ⁻¹' {0}ᶜ) :=
        MeasurableSet.iInter fun w ↦ (isOpen_ne.preimage (continuous_apply w)).measurableSet
      have hset : {x₂ : {w : InfinitePlace F // w.IsComplex} → ℂ | ∀ w, x₂ w ≠ 0} =
          ⋂ w : {w : InfinitePlace F // w.IsComplex},
            (fun x₂ : {w : InfinitePlace F // w.IsComplex} → ℂ ↦ x₂ w) ⁻¹' {0}ᶜ :=
        Set.ext fun x₂ ↦ by simp
      rw [hset]
      exact h1
    exact hmeasR.prod hmeasC

private def complexRotLIE {z : ℂ} (hz : z ≠ 0) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun := fun w ↦ (z / (‖z‖ : ℂ)) * w
  invFun := fun w ↦ ((‖z‖ : ℂ) / z) * w
  left_inv := fun w ↦ by
    dsimp only
    have h1 : ((‖z‖ : ℂ) / z) * (z / (‖z‖ : ℂ)) = 1 := by
      field_simp [hz, Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]
    rw [← mul_assoc, h1, one_mul]
  right_inv := fun w ↦ by
    dsimp only
    have h1 : (z / (‖z‖ : ℂ)) * ((‖z‖ : ℂ) / z) = 1 := by
      field_simp [hz, Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]
    rw [← mul_assoc, h1, one_mul]
  map_add' := fun _ _ ↦ mul_add _ _ _
  map_smul' := fun r w ↦ by simp [Complex.real_smul]; ring
  norm_map' := fun w ↦ by
    change ‖(z / (‖z‖ : ℂ)) * w‖ = ‖w‖
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hz), one_mul]

private lemma mul_eq_norm_smul_complexRotLIE {z : ℂ} (hz : z ≠ 0) (u : ℂ) :
    z * u = ‖z‖ • complexRotLIE hz u := by
  change z * u = ‖z‖ • ((z / (‖z‖ : ℂ)) * u)
  rw [Complex.real_smul]
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]

private lemma measurePreserving_fin_pi_mul_left {K : Type*} [MeasureSpace K]
    [SigmaFinite (volume : Measure K)] [Mul K] [Zero K] {jac : K → ℝ}
    (hjac_nn : ∀ c : K, 0 ≤ jac c)
    (h1d_mp : ∀ {c : K}, c ≠ 0 →
      MeasurePreserving (fun u : K ↦ c * u) volume (ENNReal.ofReal (jac c) • volume)) :
    ∀ {n : ℕ} (c : Fin n → K) (_hc : ∀ i, c i ≠ 0),
      MeasurePreserving (fun u : Fin n → K ↦ fun i ↦ c i * u i) volume
        (ENNReal.ofReal (∏ i : Fin n, jac (c i)) • volume) := by
  intro n
  induction n with
  | zero =>
    intro c _
    have hid : (fun u : Fin 0 → K ↦ fun i ↦ c i * u i) = id := by
      ext u i; exact Fin.elim0 i
    simp only [Fin.prod_univ_zero, ENNReal.ofReal_one, one_smul, hid]
    exact MeasurePreserving.id volume
  | succ n ih =>
    intro c hc
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ K) 0
    have he_mp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ K) 0
    have hstep : MeasurePreserving
        (fun p : K × (Fin n → K) ↦ (c 0 * p.1, fun j : Fin n ↦ c j.succ * p.2 j))
        (volume.prod volume)
        ((ENNReal.ofReal (jac (c 0)) • volume).prod
          (ENNReal.ofReal (∏ j : Fin n, jac (c j.succ)) • volume)) :=
      (h1d_mp (hc 0)).prod (ih (fun j ↦ c j.succ) (fun j ↦ hc j.succ))
    have hsmul_prod :
        ((ENNReal.ofReal (jac (c 0)) • (volume : Measure K)).prod
          (ENNReal.ofReal (∏ j : Fin n, jac (c j.succ)) • (volume : Measure (Fin n → K)))) =
        ENNReal.ofReal (∏ i : Fin (n + 1), jac (c i)) • (volume.prod volume) := by
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        ← ENNReal.ofReal_mul (hjac_nn (c 0)), Fin.prod_univ_succ]
    rw [hsmul_prod] at hstep
    have hconj : (fun u : Fin (n + 1) → K ↦ fun i ↦ c i * u i) =
        e.symm ∘ (fun p : K × (Fin n → K) ↦ (c 0 * p.1, fun j : Fin n ↦ c j.succ * p.2 j)) ∘ e := by
      ext u i
      refine Fin.cases ?_ ?_ i
      · simp [e]
      · intro j
        rfl
    rw [hconj]
    have he_symm_smul : MeasurePreserving e.symm
        (ENNReal.ofReal (∏ i : Fin (n + 1), jac (c i)) • (volume.prod volume))
        (ENNReal.ofReal (∏ i : Fin (n + 1), jac (c i)) • volume) :=
      he_mp.symm.smul_measure _
    exact he_symm_smul.comp (hstep.comp he_mp)

private lemma measurePreserving_mixedMul {x : mixedSpace F}
    (hxR : ∀ w : {w : InfinitePlace F // w.IsReal}, x.1 w ≠ 0)
    (hxC : ∀ w : {w : InfinitePlace F // w.IsComplex}, x.2 w ≠ 0) :
    MeasurePreserving (mixedMul x) volume (ENNReal.ofReal (archJac x)⁻¹ • volume) := by
  have h1dR : ∀ {c : ℝ}, c ≠ 0 →
      MeasurePreserving (fun u : ℝ ↦ c * u) volume (ENNReal.ofReal |c|⁻¹ • volume) :=
    fun {c} hc ↦ by
      refine ⟨measurable_const_mul c, ?_⟩
      rw [Real.map_volume_mul_left hc, abs_inv]
  have h1dC : ∀ {z : ℂ}, z ≠ 0 →
      MeasurePreserving (fun u : ℂ ↦ z * u) volume (ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) • volume) :=
    fun {z} hz ↦ by
      have hfun : (fun u : ℂ ↦ z * u) = (fun v : ℂ ↦ ‖z‖ • v) ∘ complexRotLIE hz :=
        funext (mul_eq_norm_smul_complexRotLIE hz)
      rw [hfun]
      have hsmul : MeasurePreserving (fun v : ℂ ↦ ‖z‖ • v) volume
          (ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) • volume) := by
        refine ⟨measurable_const_smul ‖z‖, ?_⟩
        rw [Measure.map_addHaar_smul _ (norm_ne_zero_iff.mpr hz), Complex.finrank_real_complex,
          abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖z‖))]
      exact hsmul.comp (complexRotLIE hz).measurePreserving
  let eR := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
    (Fintype.equivFin {w : InfinitePlace F // w.IsReal})
  let eC := MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ)
    (Fintype.equivFin {w : InfinitePlace F // w.IsComplex})
  have heR_mp : MeasurePreserving eR volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ)) _
  have heC_mp : MeasurePreserving eC volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℂ)) _
  have hmpR_fin := measurePreserving_fin_pi_mul_left (jac := fun c : ℝ ↦ |c|⁻¹)
    (fun c ↦ inv_nonneg.mpr (abs_nonneg c)) h1dR
    (fun k ↦ x.1 ((Fintype.equivFin _).symm k)) (fun k ↦ hxR _)
  have hmpC_fin := measurePreserving_fin_pi_mul_left (jac := fun z : ℂ ↦ (‖z‖ ^ 2)⁻¹)
    (fun z ↦ inv_nonneg.mpr (sq_nonneg ‖z‖)) h1dC
    (fun k ↦ x.2 ((Fintype.equivFin _).symm k)) (fun k ↦ hxC _)
  have hprodR_eq : (∏ k : Fin (Fintype.card {w : InfinitePlace F // w.IsReal}),
      |x.1 ((Fintype.equivFin _).symm k)|⁻¹) =
      (∏ w : {w : InfinitePlace F // w.IsReal}, |x.1 w|)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Fintype.prod_equiv (Fintype.equivFin _).symm _ _ fun _ ↦ rfl
  have hprodC_eq : (∏ k : Fin (Fintype.card {w : InfinitePlace F // w.IsComplex}),
      (‖x.2 ((Fintype.equivFin _).symm k)‖ ^ 2)⁻¹) =
      (∏ w : {w : InfinitePlace F // w.IsComplex}, ‖x.2 w‖ ^ 2)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Fintype.prod_equiv (Fintype.equivFin _).symm _ _ fun _ ↦ rfl
  rw [hprodR_eq] at hmpR_fin
  rw [hprodC_eq] at hmpC_fin
  have hconjR : (fun u₁ : {w : InfinitePlace F // w.IsReal} → ℝ ↦ fun w ↦ x.1 w * u₁ w) =
      eR.symm ∘ (fun v (k : Fin _) ↦ x.1 ((Fintype.equivFin _).symm k) * v k) ∘ eR := by
    ext u₁ w
    change x.1 w * u₁ w = (Equiv.piCongrLeft (fun _ ↦ ℝ) (Fintype.equivFin _)).symm
      (fun k ↦ x.1 ((Fintype.equivFin _).symm k) *
        (Equiv.piCongrLeft (fun _ ↦ ℝ) (Fintype.equivFin _)) u₁ k) w
    simp
  have hconjC : (fun u₂ : {w : InfinitePlace F // w.IsComplex} → ℂ ↦ fun w ↦ x.2 w * u₂ w) =
      eC.symm ∘ (fun v (k : Fin _) ↦ x.2 ((Fintype.equivFin _).symm k) * v k) ∘ eC := by
    ext u₂ w
    change x.2 w * u₂ w = (Equiv.piCongrLeft (fun _ ↦ ℂ) (Fintype.equivFin _)).symm
      (fun k ↦ x.2 ((Fintype.equivFin _).symm k) *
        (Equiv.piCongrLeft (fun _ ↦ ℂ) (Fintype.equivFin _)) u₂ k) w
    simp
  have hmpR : MeasurePreserving
      (fun u₁ : {w : InfinitePlace F // w.IsReal} → ℝ ↦ fun w ↦ x.1 w * u₁ w) volume
      (ENNReal.ofReal (∏ w : {w : InfinitePlace F // w.IsReal}, |x.1 w|)⁻¹ • volume) := by
    rw [hconjR]
    exact (heR_mp.symm.smul_measure _).comp (hmpR_fin.comp heR_mp)
  have hmpC : MeasurePreserving
      (fun u₂ : {w : InfinitePlace F // w.IsComplex} → ℂ ↦ fun w ↦ x.2 w * u₂ w) volume
      (ENNReal.ofReal (∏ w : {w : InfinitePlace F // w.IsComplex}, ‖x.2 w‖ ^ 2)⁻¹ • volume) := by
    rw [hconjC]
    exact (heC_mp.symm.smul_measure _).comp (hmpC_fin.comp heC_mp)
  rw [Measure.volume_eq_prod]
  have hprod := hmpR.prod hmpC
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)),
    ← mul_inv] at hprod
  exact hprod

private lemma integral_mixedMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : mixedSpace F}
    (hxR : ∀ w : {w : InfinitePlace F // w.IsReal}, x.1 w ≠ 0)
    (hxC : ∀ w : {w : InfinitePlace F // w.IsComplex}, x.2 w ≠ 0)
    (H : mixedSpace F → E) :
    ∫ u : mixedSpace F, H (mixedMul x u) = (archJac x)⁻¹ • ∫ y : mixedSpace F, H y := by
  have hmp := measurePreserving_mixedMul hxR hxC
  have hemb : MeasurableEmbedding (mixedMul x) := (mixedMulHomeomorph hxR hxC).measurableEmbedding
  have h1 := hmp.integral_comp hemb H
  rw [integral_smul_measure] at h1
  have hpos : 0 < (archJac x)⁻¹ := inv_pos.mpr (archJac_pos hxR hxC)
  have htoReal : (ENNReal.ofReal (archJac x)⁻¹).toReal = (archJac x)⁻¹ :=
    ENNReal.toReal_ofReal hpos.le
  rw [htoReal] at h1
  exact h1

private lemma integrable_mixedMul {x : mixedSpace F}
    (hxR : ∀ w : {w : InfinitePlace F // w.IsReal}, x.1 w ≠ 0)
    (hxC : ∀ w : {w : InfinitePlace F // w.IsComplex}, x.2 w ≠ 0)
    {H : mixedSpace F → ℝ} (hH : Integrable H volume) :
    Integrable (fun u : mixedSpace F ↦ H (mixedMul x u)) volume := by
  have hmp := measurePreserving_mixedMul hxR hxC
  have hemb : MeasurableEmbedding (mixedMul x) := (mixedMulHomeomorph hxR hxC).measurableEmbedding
  have hneTop : ENNReal.ofReal (archJac x)⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (hmp.integrable_comp_emb hemb).2 (hH.smul_measure hneTop)

private lemma archZetaWeight_mixedMul (χ : SLocalUnitaryChar F S_f) (s : ℂ)
    {x u : mixedSpace F}
    (hxR : ∀ w : {w : InfinitePlace F // w.IsReal}, x.1 w ≠ 0)
    (hxC : ∀ w : {w : InfinitePlace F // w.IsComplex}, x.2 w ≠ 0) :
    archZetaWeight χ s x * archZetaWeight χ⁻¹ (1 - s) (mixedMul x u) * (archJac x : ℂ) =
      archZetaWeight χ⁻¹ (1 - s) u := by
  rw [archZetaWeight_def, archZetaWeight_def, archZetaWeight_def, archJac,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
  simp_rw [Complex.ofReal_pow]
  have hR : (∏ w : {w : InfinitePlace F // w.IsReal}, archZetaRealWeight χ w s (x.1 w)) *
      (∏ w : {w : InfinitePlace F // w.IsReal},
        archZetaRealWeight χ⁻¹ w (1 - s) (x.1 w * u.1 w)) *
      (∏ w : {w : InfinitePlace F // w.IsReal}, ((|x.1 w| : ℝ) : ℂ)) =
      ∏ w : {w : InfinitePlace F // w.IsReal}, archZetaRealWeight χ⁻¹ w (1 - s) (u.1 w) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [archZetaRealWeight_def, archZetaRealWeight_def, archZetaRealWeight_def,
      SLocalUnitaryChar.realParity_inv, SLocalUnitaryChar.realImagShift_inv,
      sign_mul, SignType.coe_mul, mul_pow, abs_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _), Complex.ofReal_neg]
    have hx_ne : ((|x.1 w| : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (hxR w))
    have hpow : ((|x.1 w| : ℝ) : ℂ) ^ (s + (χ.realImagShift w : ℂ) * I - 1) *
        ((|x.1 w| : ℝ) : ℂ) ^ (1 - s + -(χ.realImagShift w : ℂ) * I - 1) *
        ((|x.1 w| : ℝ) : ℂ) = 1 := by
      nth_rw 3 [← Complex.cpow_one ((|x.1 w| : ℝ) : ℂ)]
      rw [← Complex.cpow_add _ _ hx_ne, ← Complex.cpow_add _ _ hx_ne,
        show s + (χ.realImagShift w : ℂ) * I - 1 +
          (1 - s + -(χ.realImagShift w : ℂ) * I - 1) + 1 = 0 by ring, Complex.cpow_zero]
    have hsgn : ((SignType.sign (x.1 w) : ℂ) ^ (χ.realParity w).val) *
        ((SignType.sign (x.1 w) : ℂ) ^ (χ.realParity w).val) = 1 := by
      rcases lt_trichotomy 0 (x.1 w) with h | h | h
      · simp [h]
      · exact absurd h.symm (hxR w)
      · simp [h, ← mul_pow]
    linear_combination
      ((SignType.sign (u.1 w) : ℂ) ^ (χ.realParity w).val *
        ((|u.1 w| : ℝ) : ℂ) ^ (1 - s + -(χ.realImagShift w : ℂ) * I - 1)) *
        (((SignType.sign (x.1 w) : ℂ) ^ (χ.realParity w).val) ^ 2 * hpow + hsgn)
  have hC : (∏ w : {w : InfinitePlace F // w.IsComplex}, archZetaComplexWeight χ w s (x.2 w)) *
      (∏ w : {w : InfinitePlace F // w.IsComplex},
        archZetaComplexWeight χ⁻¹ w (1 - s) (x.2 w * u.2 w)) *
      (∏ w : {w : InfinitePlace F // w.IsComplex}, ((‖x.2 w‖ : ℂ) ^ 2)) =
      ∏ w : {w : InfinitePlace F // w.IsComplex}, archZetaComplexWeight χ⁻¹ w (1 - s) (u.2 w) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [archZetaComplexWeight_def, archZetaComplexWeight_def, archZetaComplexWeight_def,
      SLocalUnitaryChar.complexAngularFreq_inv, SLocalUnitaryChar.complexImagShift_inv,
      norm_mul, Complex.ofReal_mul, mul_div_mul_comm, mul_zpow, zpow_neg, zpow_neg,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), Complex.ofReal_neg]
    have hx_ne : ((‖x.2 w‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hxC w))
    have hpow : ((‖x.2 w‖ : ℝ) : ℂ) ^ (2 * (s + (χ.complexImagShift w : ℂ) * I) - 2) *
        ((‖x.2 w‖ : ℝ) : ℂ) ^ (2 * (1 - s + -(χ.complexImagShift w : ℂ) * I) - 2) *
        ((‖x.2 w‖ : ℝ) : ℂ) ^ 2 = 1 := by
      have hsq : ((‖x.2 w‖ : ℝ) : ℂ) ^ 2 = ((‖x.2 w‖ : ℝ) : ℂ) ^ (2 : ℂ) :=
        (Complex.cpow_natCast _ 2).symm
      rw [hsq, ← Complex.cpow_add _ _ hx_ne, ← Complex.cpow_add _ _ hx_ne,
        show 2 * (s + (χ.complexImagShift w : ℂ) * I) - 2 +
          (2 * (1 - s + -(χ.complexImagShift w : ℂ) * I) - 2) + 2 = 0 by ring, Complex.cpow_zero]
    have hang : ((x.2 w / (‖x.2 w‖ : ℂ)) ^ χ.complexAngularFreq w) *
        (((x.2 w / (‖x.2 w‖ : ℂ)) ^ χ.complexAngularFreq w)⁻¹) = 1 :=
      mul_inv_cancel₀ (zpow_ne_zero _ (div_ne_zero (hxC w) hx_ne))
    linear_combination
      (((u.2 w / (‖u.2 w‖ : ℂ)) ^ χ.complexAngularFreq w)⁻¹ *
        ((‖u.2 w‖ : ℝ) : ℂ) ^ (2 * (1 - s + -(χ.complexImagShift w : ℂ) * I) - 2)) *
        (hpow + hang * ((‖x.2 w‖ : ℝ) : ℂ) ^ (2 * (s + (χ.complexImagShift w : ℂ) * I) - 2) *
          ((‖x.2 w‖ : ℝ) : ℂ) ^ (2 * (1 - s + -(χ.complexImagShift w : ℂ) * I) - 2) *
          ((‖x.2 w‖ : ℝ) : ℂ) ^ 2)
  calc ((∏ w, archZetaRealWeight χ w s (x.1 w)) * ∏ w, archZetaComplexWeight χ w s (x.2 w)) *
        ((∏ w, archZetaRealWeight χ⁻¹ w (1 - s) (x.1 w * u.1 w)) *
          ∏ w, archZetaComplexWeight χ⁻¹ w (1 - s) (x.2 w * u.2 w)) *
        ((∏ w, ((|x.1 w| : ℝ) : ℂ)) * ∏ w, ((‖x.2 w‖ : ℂ) ^ 2))
      = ((∏ w, archZetaRealWeight χ w s (x.1 w)) *
          (∏ w, archZetaRealWeight χ⁻¹ w (1 - s) (x.1 w * u.1 w)) *
          (∏ w, ((|x.1 w| : ℝ) : ℂ))) *
        ((∏ w, archZetaComplexWeight χ w s (x.2 w)) *
          (∏ w, archZetaComplexWeight χ⁻¹ w (1 - s) (x.2 w * u.2 w)) *
          (∏ w, ((‖x.2 w‖ : ℂ) ^ 2))) := by ring
    _ = _ := by rw [hR, hC]

private lemma integral_mul_archFourier_mixedMul (φ ψ : ArchSLocalTestFn F) (u : mixedSpace F) :
    ∫ x : mixedSpace F, φ x * archFourier ψ (mixedMul x u) =
      ∫ z : mixedSpace F, ψ z * archFourier φ (mixedMul z u) := by
  let K : mixedSpace F → mixedSpace F → ℂ := fun x z ↦
    (2 : ℂ) ^ InfinitePlace.nrComplexPlaces F *
      Complex.exp ((-2 : ℂ) * Real.pi * Complex.I *
        (((∑ w : {w : InfinitePlace F // w.IsReal}, x.1 w * z.1 w * u.1 w) +
          (∑ w : {w : InfinitePlace F // w.IsComplex},
            2 * (x.2 w * z.2 w * u.2 w).re) : ℝ) : ℂ)) *
      (φ x * ψ z)
  have hint : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine ((φ.integrable.norm.mul_prod ψ.integrable.norm).const_mul
      ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F)).mono'
      (by fun_prop : Continuous (Function.uncurry K)).aestronglyMeasurable
      (.of_forall fun ⟨x, z⟩ ↦ ?_)
    have hexp : ‖Complex.exp ((-2 : ℂ) * Real.pi * Complex.I *
        (((∑ w : {w : InfinitePlace F // w.IsReal}, x.1 w * z.1 w * u.1 w) +
          (∑ w : {w : InfinitePlace F // w.IsComplex},
            2 * (x.2 w * z.2 w * u.2 w).re) : ℝ) : ℂ))‖ = 1 := by
      rw [show (-2 : ℂ) * Real.pi * Complex.I *
          (((∑ w : {w : InfinitePlace F // w.IsReal}, x.1 w * z.1 w * u.1 w) +
            (∑ w : {w : InfinitePlace F // w.IsComplex},
              2 * (x.2 w * z.2 w * u.2 w).re) : ℝ) : ℂ) =
          (((-2 * Real.pi * ((∑ w : {w : InfinitePlace F // w.IsReal}, x.1 w * z.1 w * u.1 w) +
            (∑ w : {w : InfinitePlace F // w.IsComplex},
              2 * (x.2 w * z.2 w * u.2 w).re)) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    dsimp only [Function.uncurry_apply_pair, K]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, hexp, mul_one, norm_mul]
  have h1 : ∀ x : mixedSpace F, φ x * archFourier ψ (mixedMul x u) = ∫ z : mixedSpace F, K x z :=
    fun x ↦ by
      rw [archFourier_eq_integral, ← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only [K, mixedMul]
      have harg : (∑ w : {w : InfinitePlace F // w.IsReal}, z.1 w * (x.1 w * u.1 w)) +
          (∑ w : {w : InfinitePlace F // w.IsComplex}, 2 * (z.2 w * (x.2 w * u.2 w)).re) =
          (∑ w : {w : InfinitePlace F // w.IsReal}, x.1 w * z.1 w * u.1 w) +
          (∑ w : {w : InfinitePlace F // w.IsComplex}, 2 * (x.2 w * z.2 w * u.2 w).re) := by
        congr 1
        · refine Finset.sum_congr rfl fun w _ ↦ by ring
        · refine Finset.sum_congr rfl fun w _ ↦ by congr 2; ring
      rw [harg]; ring
  have h2 : ∀ z : mixedSpace F, ψ z * archFourier φ (mixedMul z u) = ∫ x : mixedSpace F, K x z :=
    fun z ↦ by
      rw [archFourier_eq_integral, ← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [K, mixedMul]
      have harg : (∑ w : {w : InfinitePlace F // w.IsReal}, x.1 w * (z.1 w * u.1 w)) +
          (∑ w : {w : InfinitePlace F // w.IsComplex}, 2 * (x.2 w * (z.2 w * u.2 w)).re) =
          (∑ w : {w : InfinitePlace F // w.IsReal}, x.1 w * z.1 w * u.1 w) +
          (∑ w : {w : InfinitePlace F // w.IsComplex}, 2 * (x.2 w * z.2 w * u.2 w).re) := by
        congr 1
        · refine Finset.sum_congr rfl fun w _ ↦ by ring
        · refine Finset.sum_congr rfl fun w _ ↦ by congr 2; ring
      rw [harg]; ring
  simp_rw [h1, h2]
  exact integral_integral_swap hint

private lemma archProductZeta_mul_fourier_eq_pairing (χ : SLocalUnitaryChar F S_f)
    (φ ψ : ArchSLocalTestFn F) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    archProductZeta χ φ s * archProductZeta χ⁻¹ (archFourier ψ) (1 - s) =
      ((2 / Real.pi : ℝ) : ℂ) ^ (2 * InfinitePlace.nrComplexPlaces F) *
        ∫ u : mixedSpace F, archZetaWeight χ⁻¹ (1 - s) u *
          (∫ x : mixedSpace F, φ x * archFourier ψ (mixedMul x u)) := by
  have hs' : 0 < (1 - s).re := by simp; linarith
  have hF_int : Integrable (fun x : mixedSpace F ↦ φ x * archZetaWeight χ s x) volume :=
    integrable_archZetaIntegrand χ φ hs₀
  have hG_int : Integrable
      (fun y : mixedSpace F ↦ archFourier ψ y * archZetaWeight χ⁻¹ (1 - s) y) volume :=
    integrable_archZetaIntegrand χ⁻¹ (archFourier ψ) hs'
  let M : mixedSpace F → mixedSpace F → ℂ := fun x u ↦
    φ x * archFourier ψ (mixedMul x u) * archZetaWeight χ⁻¹ (1 - s) u
  have hM_meas_strict : Measurable (Function.uncurry M) := by
    have hsgn_meas : Measurable (fun y : ℝ ↦ (SignType.sign y : ℂ)) := by
      have heq : (fun y : ℝ ↦ (SignType.sign y : ℂ)) =
          fun y ↦ if 0 < y then 1 else if y < 0 then -1 else 0 := by
        ext y
        by_cases h1 : 0 < y
        · simp [h1]
        · by_cases h2 : y < 0
          · simp [h1, h2]
          · have hy0 : y = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
            subst hy0; simp
      rw [heq]
      exact measurable_const.ite measurableSet_Ioi
        (measurable_const.ite measurableSet_Iio measurable_const)
    have hmeas_w : Measurable (fun x : mixedSpace F ↦ archZetaWeight χ⁻¹ (1 - s) x) := by
      have h1 : Measurable (fun x : mixedSpace F ↦
          ∏ w : {w : InfinitePlace F // w.IsReal}, archZetaRealWeight χ⁻¹ w (1 - s) (x.1 w)) :=
        Finset.measurable_prod _ fun w _ ↦ by
          have hw : Measurable (fun x : mixedSpace F ↦ x.1 w) :=
            ((continuous_apply w).comp continuous_fst).measurable
          have hsgn_pow : Measurable (fun x : mixedSpace F ↦
              (SignType.sign (x.1 w) : ℂ) ^ (χ⁻¹.realParity w).val) :=
            (hsgn_meas.comp hw).pow_const _
          have habs_pow : Measurable (fun x : mixedSpace F ↦
              ((|x.1 w| : ℝ) : ℂ) ^ (1 - s + (χ⁻¹.realImagShift w : ℂ) * I - 1)) :=
            (Complex.continuous_ofReal.measurable.comp
              (continuous_abs.measurable.comp hw)).pow_const _
          exact hsgn_pow.mul habs_pow
      have h2 : Measurable (fun x : mixedSpace F ↦
          ∏ w : {w : InfinitePlace F // w.IsComplex},
            archZetaComplexWeight χ⁻¹ w (1 - s) (x.2 w)) :=
        Finset.measurable_prod _ fun w _ ↦ by
          have hw : Measurable (fun x : mixedSpace F ↦ x.2 w) :=
            ((continuous_apply w).comp continuous_snd).measurable
          have hnorm : Measurable (fun x : mixedSpace F ↦ (‖x.2 w‖ : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hw)
          exact ((hw.div hnorm).pow_const _).mul (hnorm.pow_const _)
      have hprod_eq : (fun x : mixedSpace F ↦ archZetaWeight χ⁻¹ (1 - s) x) =
          fun x ↦
            (∏ w : {w : InfinitePlace F // w.IsReal},
              archZetaRealWeight χ⁻¹ w (1 - s) (x.1 w)) *
            (∏ w : {w : InfinitePlace F // w.IsComplex},
              archZetaComplexWeight χ⁻¹ w (1 - s) (x.2 w)) := by
        ext x
        rw [archZetaWeight_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
      rw [hprod_eq]
      exact h1.mul h2
    have hcont_mul : Continuous (fun p : mixedSpace F × mixedSpace F ↦ mixedMul p.1 p.2) := by
      unfold mixedMul
      fun_prop
    have hcont_fg : Continuous (fun p : mixedSpace F × mixedSpace F ↦
        φ p.1 * archFourier ψ (mixedMul p.1 p.2)) :=
      (φ.continuous.comp continuous_fst).mul ((archFourier ψ).continuous.comp hcont_mul)
    exact hcont_fg.measurable.mul (hmeas_w.comp measurable_snd)
  have hM_meas : AEStronglyMeasurable (Function.uncurry M) (volume.prod volume) :=
    hM_meas_strict.aestronglyMeasurable
  have hMx_meas : ∀ x : mixedSpace F, AEStronglyMeasurable (M x) volume := fun x ↦
    (hM_meas_strict.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hMx_norm_ae : ∀ x : mixedSpace F,
      (∀ w, x.1 w ≠ 0) → (∀ w, x.2 w ≠ 0) →
      (fun u : mixedSpace F ↦ ‖M x u‖) =ᵐ[volume] fun u : mixedSpace F ↦
        (‖φ x * archZetaWeight χ s x‖ * archJac x) *
          ‖archFourier ψ (mixedMul x u) * archZetaWeight χ⁻¹ (1 - s) (mixedMul x u)‖ :=
    fun x hxR hxC ↦
      ae_archCoordsNonzero.mono fun u _ ↦ by
        dsimp only [M]
        have hw := congrArg norm (archZetaWeight_mixedMul χ s (u := u) hxR hxC)
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (archJac_pos hxR hxC).le] at hw
        rw [norm_mul, norm_mul, norm_mul, norm_mul, ← hw]
        ring
  have hM_prod_int : Integrable (Function.uncurry M) (volume.prod volume) := by
    rw [integrable_prod_iff hM_meas]
    refine ⟨ae_archCoordsNonzero.mono fun x ⟨hxR, hxC⟩ ↦
      (integrable_norm_iff (hMx_meas x)).1
        (((integrable_mixedMul hxR hxC hG_int.norm).const_mul _).congr
          (hMx_norm_ae x hxR hxC).symm), ?_⟩
    set Cg : ℝ := ∫ y : mixedSpace F, ‖archFourier ψ y * archZetaWeight χ⁻¹ (1 - s) y‖
    refine (hF_int.norm.mul_const Cg).congr (ae_archCoordsNonzero.mono fun x ⟨hxR, hxC⟩ ↦ ?_)
    dsimp only [Function.uncurry_apply_pair]
    rw [integral_congr_ae (hMx_norm_ae x hxR hxC), integral_const_mul,
      integral_mixedMul hxR hxC (fun y ↦ ‖archFourier ψ y * archZetaWeight χ⁻¹ (1 - s) y‖),
      smul_eq_mul]
    have hjac : archJac x * (archJac x)⁻¹ = 1 := mul_inv_cancel₀ (archJac_pos hxR hxC).ne'
    linear_combination -(‖φ x * archZetaWeight χ s x‖ * Cg) * hjac
  have hinner : ∀ x : mixedSpace F, (∀ w, x.1 w ≠ 0) → (∀ w, x.2 w ≠ 0) →
      (φ x * archZetaWeight χ s x) *
        (∫ y : mixedSpace F, archFourier ψ y * archZetaWeight χ⁻¹ (1 - s) y) =
      ∫ u : mixedSpace F, M x u := fun x hxR hxC ↦ by
    have hsub := congrArg (fun z : ℂ ↦ (archJac x : ℝ) • z)
      (integral_mixedMul hxR hxC (fun y ↦ archFourier ψ y * archZetaWeight χ⁻¹ (1 - s) y))
    rw [smul_smul, mul_inv_cancel₀ (archJac_pos hxR hxC).ne', one_smul] at hsub
    rw [← hsub, Complex.real_smul, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (ae_archCoordsNonzero.mono fun u _ ↦ ?_)
    dsimp only [M]
    have hw := archZetaWeight_mixedMul χ s (u := u) hxR hxC
    linear_combination (φ x * archFourier ψ (mixedMul x u)) * hw
  have hcalc : (∫ x : mixedSpace F, φ x * archZetaWeight χ s x) *
      (∫ y : mixedSpace F, archFourier ψ y * archZetaWeight χ⁻¹ (1 - s) y) =
      ∫ u : mixedSpace F, archZetaWeight χ⁻¹ (1 - s) u *
        (∫ x : mixedSpace F, φ x * archFourier ψ (mixedMul x u)) := by
    rw [← integral_mul_const,
      integral_congr_ae (ae_archCoordsNonzero.mono fun x ⟨hxR, hxC⟩ ↦ hinner x hxR hxC),
      integral_integral_swap hM_prod_int]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [M]; rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [archProductZeta_def, archProductZeta_def, two_mul, pow_add]
  linear_combination (((2 / Real.pi : ℝ) : ℂ) ^ InfinitePlace.nrComplexPlaces F) ^ 2 * hcalc

/-- **Tate's Fubini pairing symmetry** on `0 < s.re < 1`:
`Z_{S_∞}(φ, χ, s) * Z_{S_∞}(𝓕 ψ, χ⁻¹, 1 - s) = Z_{S_∞}(ψ, χ, s) * Z_{S_∞}(𝓕 φ, χ⁻¹, 1 - s)`. -/
theorem archProductZeta_mul_fourier_eq (χ : SLocalUnitaryChar F S_f)
    (φ ψ : ArchSLocalTestFn F) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    archProductZeta χ φ s * archProductZeta χ⁻¹ (archFourier ψ) (1 - s) =
      archProductZeta χ ψ s * archProductZeta χ⁻¹ (archFourier φ) (1 - s) := by
  rw [archProductZeta_mul_fourier_eq_pairing χ φ ψ hs₀ hs₁,
    archProductZeta_mul_fourier_eq_pairing χ ψ φ hs₀ hs₁]
  refine congrArg _ (integral_congr_ae (.of_forall fun u : mixedSpace F ↦ ?_))
  dsimp only
  rw [integral_mul_archFourier_mixedMul φ ψ u]

/-- **Archimedean local functional equation** on `0 < s.re < 1`:
`Z_{S_∞}(φ, χ, s) / L_{S_∞}(χ, s) = ε_{S_∞}(χ) * (Z_{S_∞}(𝓕 φ, χ⁻¹, 1 - s) / L_{S_∞}(χ⁻¹, 1 - s))`.
-/
theorem archProductZeta_div_euler_eq_functional_eq (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    archProductZeta χ φ s / archEulerFactor χ s =
      archLocalEpsilon χ *
        (archProductZeta χ⁻¹ (archFourier φ) (1 - s) / archEulerFactor χ⁻¹ (1 - s)) := by
  have hs' : 0 < (1 - s).re := by simp; linarith
  have hLs := archEulerFactor_ne_zero_of_re_pos χ hs₀
  have hLs' := archEulerFactor_ne_zero_of_re_pos χ⁻¹ hs'
  have hpair := archProductZeta_mul_fourier_eq χ φ (archGaussian χ) hs₀ hs₁
  rw [archFourier_archGaussian, archProductZeta_smul, archProductZeta_archGaussian χ hs₀,
    archProductZeta_archGaussian χ⁻¹ hs'] at hpair
  have heps : archLocalEpsilon χ * (archLocalEpsilon χ)⁻¹ = 1 := by
    refine mul_inv_cancel₀ fun h0 ↦ ?_
    have h1 := archLocalEpsilon_mul_inv χ
    rw [h0, zero_mul] at h1
    exact Circle.coe_ne_zero _ h1.symm
  rw [← mul_div_assoc, div_eq_div_iff hLs hLs']
  linear_combination archLocalEpsilon χ * hpair -
    archProductZeta χ φ s * archEulerFactor χ⁻¹ (1 - s) * heps

/-- Tate's `ρ`-factor form of the archimedean functional equation on `0 < s.re < 1`. -/
theorem archProductZeta_eq_rho_mul_fourier (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    archProductZeta χ φ s =
      archLocalRho χ s * archProductZeta χ⁻¹ (archFourier φ) (1 - s) := by
  have hfe := archProductZeta_div_euler_eq_functional_eq χ φ hs₀ hs₁
  rw [div_eq_iff (archEulerFactor_ne_zero_of_re_pos χ hs₀)] at hfe
  rw [hfe, archLocalRho_def]; ring

end FunctionalEqStrip

/-! ### 2. Entire Continuation, Global Functional Equation, and Vertical Strip Bounds -/

section EntireAndStrip

/-- Entire normalized archimedean zeta quotient `Z_{S_∞}(φ, χ, s) / L_{S_∞}(χ, s)`, extended to
all of `ℂ` via the functional equation. -/
def archZetaDivEuler (χ : SLocalUnitaryChar F S_f) (φ : ArchSLocalTestFn F) (s : ℂ) : ℂ :=
  if 0 < s.re then archProductZeta χ φ s / archEulerFactor χ s
  else archLocalEpsilon χ *
    (archProductZeta χ⁻¹ (archFourier φ) (1 - s) / archEulerFactor χ⁻¹ (1 - s))

/-- On `{s | 0 < s.re}`, `archZetaDivEuler χ φ s` equals `Z_{S_∞}(φ, χ, s) / L_{S_∞}(χ, s)`. -/
theorem archZetaDivEuler_eq_div_of_re_pos (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) {s : ℂ} (hs : 0 < s.re) :
    archZetaDivEuler χ φ s = archProductZeta χ φ s / archEulerFactor χ s := by
  simp [archZetaDivEuler, hs]

/-- On `{s | s.re < 1}`, `archZetaDivEuler χ φ s` equals the reflected functional-equation
branch. -/
theorem archZetaDivEuler_eq_reflected_of_re_lt_one (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) {s : ℂ} (hs : s.re < 1) :
    archZetaDivEuler χ φ s =
      archLocalEpsilon χ *
        (archProductZeta χ⁻¹ (archFourier φ) (1 - s) / archEulerFactor χ⁻¹ (1 - s)) := by
  by_cases h0 : 0 < s.re
  · rw [archZetaDivEuler_eq_div_of_re_pos χ φ h0]
    exact archProductZeta_div_euler_eq_functional_eq χ φ h0 hs
  · simp [archZetaDivEuler, h0]

/-- **Entire continuation**: `archZetaDivEuler χ φ` is complex differentiable on all of `ℂ`. -/
theorem differentiable_archZetaDivEuler (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) :
    Differentiable ℂ (archZetaDivEuler χ φ) := by
  unfold archZetaDivEuler
  exact differentiable_piecewise_re_pos
    (fun s hs ↦ by
      simpa only [div_eq_mul_inv] using
        (analyticOnNhd_archProductZeta_re_pos χ φ s hs).differentiableAt.mul
          (differentiable_archEulerFactor_inv χ s))
    (fun s hs ↦ by
      simpa only [div_eq_mul_inv] using
        (analyticOnNhd_archProductZeta_re_pos χ⁻¹ (archFourier φ) s hs).differentiableAt.mul
          (differentiable_archEulerFactor_inv χ⁻¹ s))
    fun z hz₀ hz₁ ↦ archProductZeta_div_euler_eq_functional_eq χ φ hz₀ hz₁

/-- `archZetaDivEuler χ φ` is complex analytic on `Set.univ`. -/
theorem analyticOnNhd_archZetaDivEuler (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) :
    AnalyticOnNhd ℂ (archZetaDivEuler χ φ) Set.univ :=
  (differentiable_archZetaDivEuler χ φ).differentiableOn.analyticOnNhd isOpen_univ

private lemma archProductZeta_archFourier_archFourier (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) (s : ℂ) :
    archProductZeta χ (archFourier (archFourier φ)) s =
      ((∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (χ.realParity w).val) *
        ∏ w : {w : InfinitePlace F // w.IsComplex}, (-1 : ℂ) ^ (χ.complexAngularFreq w).natAbs) *
        archProductZeta χ φ s := by
  have hneg_eq : (archFourier (archFourier φ) : mixedSpace F → ℂ) = fun x ↦ φ (-x) :=
    funext (archFourier_archFourier_apply φ)
  let negOne : mixedSpace F := (fun _ ↦ -1, fun _ ↦ -1)
  have hmp_neg : MeasurePreserving (fun u : mixedSpace F ↦ -u) volume volume := by
    have hmp := measurePreserving_mixedMul (x := negOne)
      (fun _ ↦ neg_ne_zero.mpr one_ne_zero) (fun _ ↦ neg_ne_zero.mpr one_ne_zero)
    have hjac : archJac negOne = 1 := by
      simp [archJac, negOne]
    have hmul : mixedMul negOne = fun u : mixedSpace F ↦ -u := by
      ext u w <;> simp [mixedMul, negOne]
    simpa [hjac, hmul] using hmp
  have hneg_int :
      (∫ x : mixedSpace F, φ (-x) * archZetaWeight χ s (-x)) =
      ∫ y : mixedSpace F, φ y * archZetaWeight χ s y :=
    hmp_neg.integral_comp (Homeomorph.neg (mixedSpace F)).measurableEmbedding
      (fun y ↦ φ y * archZetaWeight χ s y)
  have h1 : (∫ x : mixedSpace F, (archFourier (archFourier φ)) x * archZetaWeight χ s x) =
      ((∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (χ.realParity w).val) *
        ∏ w : {w : InfinitePlace F // w.IsComplex}, (-1 : ℂ) ^ (χ.complexAngularFreq w).natAbs) *
        ∫ x : mixedSpace F, φ (-x) * archZetaWeight χ s (-x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_archCoordsNonzero.mono fun x ⟨hxR, hxC⟩ ↦ ?_)
    rw [hneg_eq]
    dsimp only
    rw [archZetaWeight_def, archZetaWeight_def,
      finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
      finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
    have hR : (∏ w : {w : InfinitePlace F // w.IsReal}, archZetaRealWeight χ w s ((-x).1 w)) =
        (∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (χ.realParity w).val) *
          ∏ w : {w : InfinitePlace F // w.IsReal}, archZetaRealWeight χ w s (x.1 w) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [archZetaRealWeight_def, archZetaRealWeight_def]
      have hx1w : (-x).1 w = -(x.1 w) := rfl
      rw [hx1w, abs_neg]
      rcases lt_trichotomy 0 (x.1 w) with h | h | h
      · have hneg : -(x.1 w) < 0 := neg_lt_zero.mpr h
        simp [h, hneg]
      · exact absurd h.symm (hxR w)
      · have hneg : 0 < -(x.1 w) := neg_pos.mpr h
        simp only [sign_neg h, sign_pos hneg, SignType.coe_neg, SignType.coe_one, one_pow, one_mul]
        rw [← mul_assoc, ← mul_pow]
        norm_num
    have hC : (∏ w : {w : InfinitePlace F // w.IsComplex}, archZetaComplexWeight χ w s ((-x).2 w)) =
        (∏ w : {w : InfinitePlace F // w.IsComplex}, (-1 : ℂ) ^ (χ.complexAngularFreq w).natAbs) *
          ∏ w : {w : InfinitePlace F // w.IsComplex}, archZetaComplexWeight χ w s (x.2 w) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [archZetaComplexWeight_def, archZetaComplexWeight_def]
      have hneg1 : (-1 : ℂ) ^ χ.complexAngularFreq w =
          (-1 : ℂ) ^ (χ.complexAngularFreq w).natAbs := by
        rcases Int.natAbs_eq (χ.complexAngularFreq w) with h | h
        · conv_lhs => rw [h]; rw [zpow_natCast]
        · conv_lhs => rw [h]; rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
      have hx2w : (-x).2 w = -(x.2 w) := rfl
      rw [hx2w, norm_neg, neg_div, neg_eq_neg_one_mul (_ / _), mul_zpow, hneg1]
      ring
    have hsqR :
        (∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (χ.realParity w).val) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun w _ ↦ by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsqC :
        (∏ w : {w : InfinitePlace F // w.IsComplex},
          (-1 : ℂ) ^ (χ.complexAngularFreq w).natAbs) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun w _ ↦ by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hR, hC]
    set P : ℂ := φ (-x) * ((∏ i, archZetaRealWeight χ i s (x.1 i)) *
      ∏ i, archZetaComplexWeight χ i s (x.2 i))
    set sR : ℂ := ∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (χ.realParity w).val
    set sC : ℂ :=
      ∏ w : {w : InfinitePlace F // w.IsComplex}, (-1 : ℂ) ^ (χ.complexAngularFreq w).natAbs
    calc P = P * 1 * 1 := by ring
      _ = P * sR ^ 2 * sC ^ 2 := by rw [hsqR, hsqC]
      _ = (sR * sC) * (φ (-x) *
            ((sR * ∏ w, archZetaRealWeight χ w s (x.1 w)) *
              (sC * ∏ w, archZetaComplexWeight χ w s (x.2 w)))) := by
          dsimp only [P]; ring
  rw [archProductZeta_def, archProductZeta_def, h1, hneg_int]; ring

/-- **Global functional equation on all of `ℂ`**:
`archZetaDivEuler χ φ s = archLocalEpsilon χ * archZetaDivEuler χ⁻¹ (archFourier φ) (1 - s)`. -/
theorem archZetaDivEuler_functional_eq (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) (s : ℂ) :
    archZetaDivEuler χ φ s =
      archLocalEpsilon χ * archZetaDivEuler χ⁻¹ (archFourier φ) (1 - s) := by
  by_cases hs1 : s.re < 1
  · rw [archZetaDivEuler_eq_reflected_of_re_lt_one χ φ hs1,
      archZetaDivEuler_eq_div_of_re_pos χ⁻¹ (archFourier φ) (by simp; linarith)]
  · push Not at hs1
    rw [archZetaDivEuler_eq_div_of_re_pos χ φ (lt_of_lt_of_le zero_lt_one hs1),
      archZetaDivEuler_eq_reflected_of_re_lt_one χ⁻¹ (archFourier φ) (by simp; linarith),
      inv_inv, sub_sub_cancel, archProductZeta_archFourier_archFourier, archLocalEpsilon_inv]
    have hsign : archLocalEpsilon χ * (archLocalEpsilon χ *
        ((∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (χ.realParity w).val) *
          ∏ w : {w : InfinitePlace F // w.IsComplex},
            (-1 : ℂ) ^ (χ.complexAngularFreq w).natAbs)) = 1 := by
      rw [archLocalEpsilon_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
      have hR : (∏ w : {w : InfinitePlace F // w.IsReal}, realLocalEpsilon (χ.realParity w)) *
          ((∏ w : {w : InfinitePlace F // w.IsReal}, realLocalEpsilon (χ.realParity w)) *
            ∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (χ.realParity w).val) = 1 := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun w _ ↦ ?_
        rw [← mul_assoc, realLocalEpsilon_mul_self, ← mul_pow]; norm_num
      have hC : (∏ w : {w : InfinitePlace F // w.IsComplex},
            complexLocalEpsilon (χ.complexAngularFreq w)) *
          ((∏ w : {w : InfinitePlace F // w.IsComplex},
              complexLocalEpsilon (χ.complexAngularFreq w)) *
            ∏ w : {w : InfinitePlace F // w.IsComplex},
              (-1 : ℂ) ^ (χ.complexAngularFreq w).natAbs) = 1 := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun w _ ↦ ?_
        rw [complexLocalEpsilon_def, ← mul_assoc, ← mul_pow, Complex.I_mul_I, ← mul_pow]
        norm_num
      linear_combination hR + ((∏ w : {w : InfinitePlace F // w.IsReal},
        realLocalEpsilon (χ.realParity w)) ^ 2 *
        ∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (χ.realParity w).val) * hC
    linear_combination -(archProductZeta χ φ s / archEulerFactor χ s) * hsign

private lemma exists_pos_strip_archZetaDivEuler_bound (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k N : ℕ) :
    ∃ C ≥ 0, ∀ σ ∈ Icc a b, ∀ t : ℝ,
      (1 + |t|) ^ N * Real.exp (-(((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|)) *
        ‖iteratedDeriv k (archZetaDivEuler χ φ) (σ + t * I)‖ ≤ C := by
  simp_rw [← neg_mul]
  refine exists_strip_iteratedDeriv_bound_of_zero
    ((analyticOnNhd_archZetaDivEuler χ φ).mono (Set.subset_univ _)) ha hab
    (by positivity : 0 ≤ (Module.finrank ℚ F : ℝ) * Real.pi / 4) k N ?_
  intro a' b' ha' hab'
  obtain ⟨C_γ, M, hC_γ_pos, hγ⟩ := exists_strip_inv_archEulerFactor_bound χ hab'
  obtain ⟨C_z, hC_z, hz⟩ := exists_strip_schwartz_archProductZeta χ φ ha' hab' 0 (N + M)
  refine ⟨C_z * C_γ, mul_nonneg hC_z hC_γ_pos.le, fun σ hσ t ↦ ?_⟩
  have hs_pos : 0 < ((σ : ℂ) + (t : ℂ) * I).re := by simp [lt_of_lt_of_le ha' hσ.1]
  have hdiv : ‖archProductZeta χ φ ((σ : ℂ) + (t : ℂ) * I) /
        archEulerFactor χ ((σ : ℂ) + (t : ℂ) * I)‖ =
      ‖archProductZeta χ φ ((σ : ℂ) + (t : ℂ) * I)‖ *
        ‖(archEulerFactor χ ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ := by
    rw [← norm_mul, ← div_eq_mul_inv]
  rw [archZetaDivEuler_eq_div_of_re_pos χ φ hs_pos, hdiv]
  have hz' : (1 + |t|) ^ (N + M) * ‖archProductZeta χ φ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_z := by
    simpa [iteratedDeriv_zero] using hz σ hσ t
  have hγ' : ‖(archEulerFactor χ ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤
      C_γ * (1 + |t|) ^ M * Real.exp (((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) :=
    hγ σ hσ t
  have hexp_cancel :
      Real.exp (-((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) *
        Real.exp (((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) = 1 := by
    rw [← Real.exp_add]; simp
  calc (1 + |t|) ^ N * Real.exp (-((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) *
        (‖archProductZeta χ φ ((σ : ℂ) + (t : ℂ) * I)‖ *
          ‖(archEulerFactor χ ((σ : ℂ) + (t : ℂ) * I))⁻¹‖)
      ≤ (1 + |t|) ^ N * Real.exp (-((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) *
          (‖archProductZeta χ φ ((σ : ℂ) + (t : ℂ) * I)‖ *
            (C_γ * (1 + |t|) ^ M *
              Real.exp (((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|))) := by gcongr
    _ = ((1 + |t|) ^ (N + M) * ‖archProductZeta χ φ ((σ : ℂ) + (t : ℂ) * I)‖) * C_γ *
          (Real.exp (-((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) *
            Real.exp (((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|)) := by rw [pow_add]; ring
    _ ≤ C_z * C_γ * 1 := by rw [hexp_cancel]; gcongr
    _ = C_z * C_γ := mul_one _

private lemma iteratedDeriv_one_sub {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) (s : ℂ) :
    iteratedDeriv k (fun z ↦ f (1 - z)) s = (-1 : ℂ) ^ k * iteratedDeriv k f (1 - s) := by
  induction k generalizing f s with
  | zero => simp
  | succ k ih =>
    have hderiv : deriv (fun z ↦ f (1 - z)) = fun z ↦ (-1 : ℂ) * deriv f (1 - z) := by
      ext z
      have hsub : HasDerivAt ((fun _ : ℂ ↦ (1 : ℂ)) - id) (-1 : ℂ) z := by
        simpa only [zero_sub] using (@hasDerivAt_const ℂ _ ℂ _ _ z (1 : ℂ)).sub (hasDerivAt_id z)
      have hd : HasDerivAt (fun w : ℂ ↦ f (1 - w)) (deriv f (1 - z) * (-1)) z :=
        (hf (1 - z)).hasDerivAt.comp z hsub
      rw [hd.deriv]; ring
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih hf.deriv s,
      ← iteratedDeriv_succ', pow_succ']; ring

/-- **Vertical-strip derivative bound on arbitrary strips `a ≤ Re s ≤ b`** for
`archZetaDivEuler χ φ`: for every `a ≤ b` in `ℝ` and `k N : ℕ`,
`(1 + |t|) ^ N * Real.exp (-(((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|)) *
  ‖iteratedDeriv k (archZetaDivEuler χ φ) (σ + t * I)‖` is uniformly bounded on `σ ∈ [a, b]`. -/
theorem exists_strip_schwartz_mul_exp_archZetaDivEuler (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) {a b : ℝ} (_hab : a ≤ b) (k N : ℕ) :
    ∃ C ≥ 0, ∀ σ ∈ Icc a b, ∀ t : ℝ,
      (1 + |t|) ^ N * Real.exp (-(((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|)) *
        ‖iteratedDeriv k (archZetaDivEuler χ φ) (σ + t * I)‖ ≤ C := by
  let a' : ℝ := min a (1 / 2)
  let b' : ℝ := max b (1 / 2)
  obtain ⟨C₁, hC₁, hpos_half⟩ := exists_pos_strip_archZetaDivEuler_bound χ φ
    (a := 1 / 2) (b := b') (by norm_num) (le_max_right b (1 / 2)) k N
  obtain ⟨C₂, hC₂, hneg_half⟩ := exists_pos_strip_archZetaDivEuler_bound χ⁻¹ (archFourier φ)
    (a := 1 / 2) (b := 1 - a') (by norm_num) (by dsimp [a']; linarith [min_le_right a (1 / 2)]) k N
  refine ⟨C₁ + ‖archLocalEpsilon χ‖ * C₂, by positivity, fun σ hσ t ↦ ?_⟩
  rcases le_total (1 / 2 : ℝ) σ with hge | hle
  · have hσ1 : σ ∈ Icc (1 / 2 : ℝ) b' := ⟨hge, hσ.2.trans (le_max_left b (1 / 2))⟩
    exact (hpos_half σ hσ1 t).trans (le_add_of_nonneg_right (by positivity))
  · have hfn : archZetaDivEuler χ φ =
        fun z ↦ archLocalEpsilon χ * archZetaDivEuler χ⁻¹ (archFourier φ) (1 - z) :=
      funext (archZetaDivEuler_functional_eq χ φ)
    rw [hfn, iteratedDeriv_const_mul_field,
      iteratedDeriv_one_sub (differentiable_archZetaDivEuler χ⁻¹ (archFourier φ)) k,
      norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      show 1 - ((σ : ℂ) + (t : ℂ) * I) = ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I by
        push_cast; ring]
    have hσ2 : 1 - σ ∈ Icc (1 / 2 : ℝ) (1 - a') :=
      ⟨by linarith, by dsimp [a']; linarith [(min_le_left a (1 / 2)).trans hσ.1]⟩
    have hbound2 := hneg_half (1 - σ) hσ2 (-t)
    rw [abs_neg] at hbound2
    calc (1 + |t|) ^ N *
          Real.exp (-(((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|)) *
          (‖archLocalEpsilon χ‖ *
            ‖iteratedDeriv k (archZetaDivEuler χ⁻¹ (archFourier φ))
              (((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)‖)
        = ‖archLocalEpsilon χ‖ *
            ((1 + |t|) ^ N *
              Real.exp (-(((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|)) *
              ‖iteratedDeriv k (archZetaDivEuler χ⁻¹ (archFourier φ))
                (((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)‖) := by ring
      _ ≤ ‖archLocalEpsilon χ‖ * C₂ :=
          mul_le_mul_of_nonneg_left hbound2 (norm_nonneg _)
      _ ≤ C₁ + ‖archLocalEpsilon χ‖ * C₂ := le_add_of_nonneg_left hC₁

end EntireAndStrip

end IdelicZeta
