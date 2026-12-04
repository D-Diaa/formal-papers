/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WeylPhaseSpace.WignerTransform

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Slice

/-!
# Coherent-State Transform and Creation/Annihilation Ladder Identities

This module develops coherent states, the coherent-state (Gabor / FBI) transform on vector-valued
Schwartz spaces, and creation and annihilation ladder identities:

1. **Normalized Gaussian ground state & coherent states**: `SchwartzMap.gaussianGroundState` and
   `SchwartzMap.coherentState` with explicit pointwise formulas and `L²` normalization.
2. **Coherent-state transform & Moyal isometry**: `SchwartzMap.coherentTransform` mapping
   `𝓢(ℝ^d, K) →L[ℂ] 𝓢(ℝ^{2d}, K)` with integral representation `coherentTransform_apply`,
   Moyal isometry `integral_inner_coherentTransform`, and non-vanishing on the Gaussian ground
   state (`coherentTransform_gaussianGroundState_zero_ne_zero`).
3. **Creation and annihilation ladder identities**: `SchwartzMap.annihilOpCLM` and
   `SchwartzMap.createOpCLM` with `annihilOpCLM_coherentState`, `coherentTransform_createOpCLM`,
   `coherentTransform_annihilOpCLM`, and `wirtinger_conj_coherentTransform`.

## Main declarations

- `SchwartzMap.gaussianGroundState`, `SchwartzMap.gaussianGroundState_apply`,
  `SchwartzMap.gaussianGroundState_apply_exp`, `SchwartzMap.conjCLE_gaussianGroundState`,
  `SchwartzMap.inner_toLp_gaussianGroundState`, `SchwartzMap.norm_toLp_gaussianGroundState`
- `SchwartzMap.coherentState`, `SchwartzMap.coherentState_apply`,
  `SchwartzMap.coherentState_zero`, `SchwartzMap.inner_toLp_coherentState`,
  `SchwartzMap.norm_toLp_coherentState`
- `SchwartzMap.coherentTransform`, `SchwartzMap.coherentTransform_apply`,
  `SchwartzMap.coherentTransform_smulVec`, `SchwartzMap.integral_inner_coherentTransform`,
  `SchwartzMap.coherentTransform_gaussianGroundState_zero`,
  `SchwartzMap.coherentTransform_gaussianGroundState_zero_ne_zero`
- `SchwartzMap.annihilOpCLM`, `SchwartzMap.createOpCLM`, `SchwartzMap.annihilOpCLM_apply`,
  `SchwartzMap.createOpCLM_apply`, `SchwartzMap.annihilOpCLM_gaussianGroundState`,
  `SchwartzMap.annihilOpCLM_coherentState`, `SchwartzMap.coherentTransform_createOpCLM`,
  `SchwartzMap.coherentTransform_annihilOpCLM`, `SchwartzMap.wirtinger_conj_coherentTransform`
-/

@[expose] public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Real Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace
  LineDeriv NNReal RealInnerProductSpace SchwartzMap

/-! ### 1. Normalized Gaussian ground state and coherent states -/

namespace SchwartzMap

section CoherentStates

/-- The normalized Gaussian ground state `Ω = ψ_0 ∈ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`. -/
def gaussianGroundState (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  hermitePiSchwartz d 0

@[simp, grind =]
theorem gaussianGroundState_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    gaussianGroundState d y =
      ∏ i : Fin d, ((TauCeti.hermiteFunction 0 (y i) : ℝ) : ℂ) :=
  hermitePiSchwartz_apply d 0 y

/-- Exponential formula for `SchwartzMap.gaussianGroundState`:
`Ω(y) = π^{-d/4} exp(-‖y‖² / 2)`. -/
theorem gaussianGroundState_apply_exp (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    gaussianGroundState d y =
      Complex.exp (-((‖y‖ ^ 2 / 2 : ℝ) : ℂ)) /
        ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) ^ d := by
  rw [gaussianGroundState_apply]
  have hprod : (∏ i : Fin d, ((TauCeti.hermiteFunction 0 (y i) : ℝ) : ℂ)) =
      (((∏ i : Fin d, Real.exp (-(y i ^ 2 / 2))) /
        Real.sqrt (Real.sqrt Real.pi) ^ d : ℝ) : ℂ) := by
    simp only [TauCeti.hermiteFunction_zero, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hexp : ∏ i : Fin d, Real.exp (-(y i ^ 2 / 2)) = Real.exp (-(‖y‖ ^ 2 / 2)) := by
    rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hprod, hexp, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]

@[simp, grind =]
theorem conjCLE_gaussianGroundState (d : ℕ) :
    conjCLE (EuclideanSpace ℝ (Fin d)) (gaussianGroundState d) = gaussianGroundState d :=
  conjCLE_hermitePiSchwartz d 0

private theorem inner_toLp_complex_eq_integral {d : ℕ}
    (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ⟪f.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      g.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))⟫_ℂ =
      ∫ x : EuclideanSpace ℝ (Fin d), star (f x) * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  rw [hf, hg, RCLike.inner_apply', Complex.star_def]

@[grind =]
theorem inner_toLp_gaussianGroundState (d : ℕ) :
    ⟪(gaussianGroundState d).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (gaussianGroundState d).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))⟫_ℂ = 1 := by
  rw [inner_toLp_complex_eq_integral]
  have hconj (x : EuclideanSpace ℝ (Fin d)) :
      star (gaussianGroundState d x) = gaussianGroundState d x := by
    rw [← conjCLE_apply, conjCLE_gaussianGroundState]
  simp_rw [hconj]
  have hc := hermiteCoeffCLM_hermitePiSchwartz d 0 0
  rw [hermiteCoeffCLM_apply] at hc
  simpa only [gaussianGroundState, ↓reduceIte] using hc

@[simp, grind =]
theorem norm_toLp_gaussianGroundState (d : ℕ) :
    ‖(gaussianGroundState d).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ = 1 := by
  have h := inner_toLp_gaussianGroundState d
  rw [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  have hsq : ‖(gaussianGroundState d).toLp 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ ^ 2 = 1 :=
    Complex.ofReal_eq_one.mp h
  nlinarith [norm_nonneg ((gaussianGroundState d).toLp 2
    (volume : Measure (EuclideanSpace ℝ (Fin d))))]

/-- The coherent state `Ω_z = W_z Ω` centered at `z = (x, ξ)` in phase space. -/
def coherentState (d : ℕ) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  weylOpCLE z (gaussianGroundState d)

@[simp, grind =]
theorem coherentState_apply (d : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    coherentState d z y =
      Complex.exp (-Complex.I * ((⟪y, z.2⟫_ℝ + (2 : ℝ)⁻¹ * ⟪z.1, z.2⟫_ℝ : ℝ) : ℂ)) *
        gaussianGroundState d (y + z.1) := by
  rw [coherentState, weylOpCLE_apply, weylOpFun_apply, smul_eq_mul]

@[simp, grind =]
theorem coherentState_zero (d : ℕ) : coherentState d 0 = gaussianGroundState d := by
  simp [coherentState]

@[grind =]
theorem inner_toLp_coherentState (d : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ⟪(coherentState d z).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (coherentState d z).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))⟫_ℂ = 1 := by
  rw [coherentState, ← MeasureTheory.Lp.weylOpLp_toLp, LinearIsometryEquiv.inner_map_map,
    inner_toLp_gaussianGroundState]

@[simp, grind =]
theorem norm_toLp_coherentState (d : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖(coherentState d z).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ = 1 := by
  rw [coherentState, ← MeasureTheory.Lp.weylOpLp_toLp, LinearIsometryEquiv.norm_map,
    norm_toLp_gaussianGroundState]

end CoherentStates

/-! ### 2. Coherent-state (Gabor / FBI) transform and Moyal isometry -/

section CoherentTransform

private def gaussianReal (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  postcompCLM (𝕜 := ℝ) Complex.reCLM
    (((Real.sqrt (Real.sqrt Real.pi))⁻¹ ^ d : ℝ) •
      SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin d)) (b := (1 / 2 : ℂ)) (by norm_num))

private theorem ofReal_gaussianReal (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    ((gaussianReal d y : ℝ) : ℂ) = gaussianGroundState d y := by
  rw [gaussianReal, postcompCLM_apply, smul_apply, gaussian_apply, gaussianGroundState_apply_exp]
  have hexp : -(1 / 2 : ℂ) * (‖y‖ : ℂ) ^ 2 = ((-((‖y‖ ^ 2 / 2 : ℝ)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp, Complex.reCLM_apply, Complex.smul_re, Complex.exp_ofReal_re, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_exp,
    div_eq_inv_mul, inv_pow, Complex.ofReal_neg]
  ring

private theorem seminorm_prodSMul_left_le {D E F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    (ψ : 𝓢(D, ℝ)) (u : 𝓢(E, F)) (k m : ℕ) :
    SchwartzMap.seminorm ℂ k m (prodSMul ψ u) ≤
      (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        (SchwartzMap.seminorm ℝ k i ψ + SchwartzMap.seminorm ℝ 0 i ψ)) *
        ((Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ E F)) u := by
  let f₁ := ContinuousLinearMap.fst ℝ D E
  let f₂ := ContinuousLinearMap.snd ℝ D E
  set S := ((Finset.Iic (k, m)).sup (schwartzSeminormFamily ℂ E F)) u
  refine (prodSMul ψ u).seminorm_le_bound ℂ k m (by positivity) fun z ↦ ?_
  have hz : ‖z‖ ^ k ≤ ‖z.1‖ ^ k + ‖z.2‖ ^ k := by
    rw [Prod.norm_def]
    rcases le_total ‖z.1‖ ‖z.2‖ with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  rw [coe_prodSMul]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le ((ψ.smooth ⊤).comp f₁.contDiff)
    ((u.smooth ⊤).comp f₂.contDiff) z (by exact_mod_cast le_top)) (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have him : m - i ≤ m := Nat.sub_le m i
  have h₁ := ((ContinuousLinearMap.fst ℝ D E).norm_iteratedFDeriv_comp_right_le (ψ.smooth ⊤) z
    (i := i) (WithTop.coe_le_coe.2 le_top)).trans (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ D E)))
  have h₂ := ((ContinuousLinearMap.snd ℝ D E).norm_iteratedFDeriv_comp_right_le (u.smooth ⊤) z
    (i := m - i) (WithTop.coe_le_coe.2 le_top)).trans (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ D E)))
  have a₁ := ψ.le_seminorm ℝ k i z.1
  have a₂ := ψ.le_seminorm ℝ 0 i z.1
  have b₁ : ‖iteratedFDeriv ℝ (m - i) u z.2‖ ≤ S := by
    simpa [schwartzSeminormFamily_apply] using (u.le_seminorm ℂ 0 (m - i) z.2).trans
      ((Finset.le_sup (f := schwartzSeminormFamily ℂ E F)
        (Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨Nat.zero_le k, him⟩))) u)
  have b₂ : ‖z.2‖ ^ k * ‖iteratedFDeriv ℝ (m - i) u z.2‖ ≤ S := by
    simpa [schwartzSeminormFamily_apply] using (u.le_seminorm ℂ k (m - i) z.2).trans
      ((Finset.le_sup (f := schwartzSeminormFamily ℂ E F)
        (Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨le_rfl, him⟩))) u)
  simp only [pow_zero, one_mul] at a₂
  calc ‖z‖ ^ k * ((m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (ψ ∘ f₁) z‖ * ‖iteratedFDeriv ℝ (m - i) (u ∘ f₂) z‖)
      ≤ (‖z.1‖ ^ k + ‖z.2‖ ^ k) * ((m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i ψ z.1‖ * ‖iteratedFDeriv ℝ (m - i) u z.2‖) := by
        gcongr ?_ * (_ * ?_ * ?_); exacts [h₁, h₂]
    _ = (m.choose i : ℝ) *
          ((‖z.1‖ ^ k * ‖iteratedFDeriv ℝ i ψ z.1‖) * ‖iteratedFDeriv ℝ (m - i) u z.2‖ +
            ‖iteratedFDeriv ℝ i ψ z.1‖ * (‖z.2‖ ^ k * ‖iteratedFDeriv ℝ (m - i) u z.2‖)) := by ring
    _ ≤ (m.choose i : ℝ) * (SchwartzMap.seminorm ℝ k i ψ * S +
          SchwartzMap.seminorm ℝ 0 i ψ * S) := by gcongr
    _ = (m.choose i : ℝ) * (SchwartzMap.seminorm ℝ k i ψ + SchwartzMap.seminorm ℝ 0 i ψ) * S := by
        ring

private def prodSMulLeftCLM {D E F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    (ψ : 𝓢(D, ℝ)) : 𝓢(E, F) →L[ℂ] 𝓢(D × E, F) :=
  ContinuousLinearMap.mk
    { toFun := prodSMul ψ
      map_add' := prodSMul_add ψ
      map_smul' := prodSMul_smul ψ }
    (WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ E F)
      (schwartz_withSeminorms ℂ (D × E) F) _ fun ⟨k, m⟩ ↦
      ⟨Finset.Iic (k, m),
        ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (SchwartzMap.seminorm ℝ k i ψ + SchwartzMap.seminorm ℝ 0 i ψ), by positivity⟩,
        Seminorm.le_def.2 fun u ↦ seminorm_prodSMul_left_le ψ u k m⟩)

private def cohShearCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) ≃L[ℝ] (E × E) where
  toFun p := (p.2 + p.1, p.2)
  invFun q := (q.1 - q.2, q.2)
  map_add' _ _ := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; module)
    (by simp only [Prod.snd_add])
  map_smul' _ _ := Prod.ext (by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]; module)
    (by simp only [RingHom.id_apply, Prod.smul_snd])
  left_inv p := Prod.ext (add_sub_cancel_left p.2 p.1) rfl
  right_inv q := Prod.ext (add_sub_cancel q.2 q.1) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def cohFreqScaleCLE (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : (E₁ × E₂) ≃L[ℝ] (E₁ × E₂) where
  toFun p := (p.1, (2 * π)⁻¹ • p.2)
  invFun q := (q.1, (2 * π) • q.2)
  map_add' _ _ := Prod.ext rfl (smul_add _ _ _)
  map_smul' _ _ := Prod.ext rfl (smul_comm _ _ _)
  left_inv p := Prod.ext rfl (smul_inv_smul₀ two_pi_pos.ne' p.2)
  right_inv q := Prod.ext rfl (inv_smul_smul₀ two_pi_pos.ne' q.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def cohProdCLM (d : ℕ) (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] :
    𝓢(EuclideanSpace ℝ (Fin d), K) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), K) :=
  (compCLMOfContinuousLinearEquiv ℂ (cohShearCLE (EuclideanSpace ℝ (Fin d)))).comp
    (prodSMulLeftCLM (gaussianReal d))

private theorem cohProdCLM_apply (d : ℕ) (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K]
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    cohProdCLM d K Ψ p = gaussianGroundState d (p.2 + p.1) • Ψ p.2 := by
  simp only [cohProdCLM, ContinuousLinearMap.comp_apply, compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, prodSMulLeftCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, coe_prodSMul, cohShearCLE, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk]
  rw [← Complex.coe_smul, ofReal_gaussianReal]

private theorem hasTemperateGrowth_cohHalfPhase (d : ℕ) :
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((Complex.I / 2) * (⟪p.1, p.2⟫_ℝ : ℂ))).HasTemperateGrowth := by
  have h : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((Complex.I / 2) * (⟪p.1, p.2⟫_ℝ : ℂ))) =
      fun p ↦ Complex.exp ((((2 : ℝ)⁻¹ * ⟪p.1, p.2⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
    ext p; congr 1; push_cast; ring
  have hinner : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (2 : ℝ)⁻¹ * ⟪p.1, p.2⟫_ℝ).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 : ℝ)⁻¹).mul
      ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
        ℝ).bilinear_hasTemperateGrowth
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))).hasTemperateGrowth
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))).hasTemperateGrowth)
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hinner

/-- The coherent-state (Gabor / FBI) transform `V_Ω : 𝓢(ℝ^d, K) →L[ℂ] 𝓢(ℝ^{2d}, K)` defined by
`(V_Ω Ψ)(z) = ∫ y, star (Ω_{phaseCoordCLE d z} y) • Ψ y`. -/
@[no_expose]
def coherentTransform (d : ℕ) (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] :
    𝓢(EuclideanSpace ℝ (Fin d), K) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin (2 * d)), K) :=
  let Eucl := EuclideanSpace ℝ (Fin d)
  (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d)).comp
    ((smulLeftCLM K (fun p : Eucl × Eucl ↦
        Complex.exp ((Complex.I / 2) * (⟪p.1, p.2⟫_ℝ : ℂ)))).comp
      ((compCLMOfContinuousLinearEquiv ℂ (cohFreqScaleCLE Eucl Eucl)).comp
        ((partialFourierInvSndCLM Eucl Eucl K).comp (cohProdCLM d K))))

/-- Integral representation of `SchwartzMap.coherentTransform`. -/
@[grind =]
theorem coherentTransform_apply {d : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) (z : EuclideanSpace ℝ (Fin (2 * d))) :
    coherentTransform d K Ψ z =
      ∫ y : EuclideanSpace ℝ (Fin d),
        star (coherentState d (phaseCoordCLE d z) y) • Ψ y := by
  let Eucl := EuclideanSpace ℝ (Fin d)
  let x := (phaseCoordCLE d z).1
  let ξ := (phaseCoordCLE d z).2
  change (smulLeftCLM K (fun p : Eucl × Eucl ↦
      Complex.exp ((Complex.I / 2) * (⟪p.1, p.2⟫_ℝ : ℂ)))
    (compCLMOfContinuousLinearEquiv ℂ (cohFreqScaleCLE Eucl Eucl)
      (partialFourierInvSndCLM Eucl Eucl K (cohProdCLM d K Ψ)))) (x, ξ) = _
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_cohHalfPhase d),
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, cohFreqScaleCLE,
    ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    partialFourierInvSndCLM_apply, Real.fourierInv_eq_fourier_neg, Real.fourier_eq']
  dsimp only
  simp_rw [cohProdCLM_apply d K Ψ]
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [coherentState_apply, star_mul, Complex.star_def, ← Complex.exp_conj]
  have hconjG : (starRingEnd ℂ) (gaussianGroundState d (y + x)) =
      gaussianGroundState d (y + x) := by
    rw [← Complex.star_def, ← conjCLE_apply, conjCLE_gaussianGroundState]
  rw [hconjG, smul_smul, smul_smul, ← Complex.exp_add, mul_comm (gaussianGroundState d (y + x))]
  congr 2
  have h2pi : (2 * π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
  dsimp only [x, ξ]
  simp only [inner_neg_right, real_inner_smul_right, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, neg_neg]
  push_cast
  field_simp [h2pi]
  ring_nf

/-- Action of `SchwartzMap.coherentTransform` on elementary tensors `smulVec ψ v`. -/
@[simp, grind =]
theorem coherentTransform_smulVec {d : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [CompleteSpace K] (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (v : K) :
    coherentTransform d K (smulVec ψ v) = smulVec (coherentTransform d ℂ ψ) v := by
  ext z
  rw [coherentTransform_apply, smulVec_apply, coherentTransform_apply]
  simp_rw [smulVec_apply, smul_smul, smul_eq_mul]
  exact integral_smul_const _ v

private theorem integrable_prod_schwartz_complex {d : ℕ}
    (G : 𝓢(EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable G (volume.prod volume) := by
  have h1 : Integrable (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d) G) volume :=
    (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d) G).integrable
  have h2 := ((measurePreserving_phaseCoordCLE_symm d).integrable_comp_emb
    (phaseCoordCLE d).symm.toHomeomorph.measurableEmbedding).mpr h1
  refine h2.congr (.of_forall fun p ↦ ?_)
  rw [Function.comp_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem integral_comp_inv_two_pi_coh {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℂ) :
    ((2 * π) ^ d : ℂ)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin d), F ((2 * π)⁻¹ • ξ) =
      ∫ ζ : EuclideanSpace ℝ (Fin d), F ζ := by
  have hcov := Measure.integral_comp_smul (E := EuclideanSpace ℝ (Fin d)) (μ := volume) F
    (2 * π)⁻¹
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have hpos : 0 < (2 * π)⁻¹ := inv_pos.mpr two_pi_pos
  rw [hdim, abs_inv, abs_of_pos (pow_pos hpos d), inv_pow, inv_inv, ← Complex.coe_smul,
    smul_eq_mul] at hcov
  have h2pi : ((2 : ℂ) * π) ^ d ≠ 0 :=
    pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
  rw [hcov]; push_cast; rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]

private def complexInnerBilinCoh (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    K →L[ℝ] K →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪u, v⟫_ℂ
          map_add' := fun v₁ v₂ ↦ inner_add_right u v₁ v₂
          map_smul' := fun r v ↦ by
            change ⟪u, r • v⟫_ℂ = r • ⟪u, v⟫_ℂ
            rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]; rfl }
      map_add' := fun u₁ u₂ ↦ by ext v; exact inner_add_left u₁ u₂ v
      map_smul' := fun r u ↦ by
        ext v; change ⟪r • u, v⟫_ℂ = r • ⟪u, v⟫_ℂ
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r u, inner_smul_left]
        simp [RCLike.real_smul_eq_coe_smul (K := ℂ)] }
    1 fun u v ↦ by simpa using norm_inner_le_norm u v

/-- **Moyal isometry** for the coherent-state transform:
`(2π)^{-d} ∫ ⟪V_Ω Φ(z), V_Ω Ψ(z)⟫_K dz = ⟪Φ, Ψ⟫_{L²(ℝ^d; K)}`. -/
theorem integral_inner_coherentTransform {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    ((2 * π) ^ d : ℂ)⁻¹ *
      ∫ z : EuclideanSpace ℝ (Fin (2 * d)),
        ⟪coherentTransform d K Φ z, coherentTransform d K Ψ z⟫_ℂ =
      ⟪Φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        Ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))⟫_ℂ := by
  let Eucl := EuclideanSpace ℝ (Fin d)
  let VΦ := coherentTransform d K Φ
  let VΨ := coherentTransform d K Ψ
  let W_prod : 𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) :=
    pairing (complexInnerBilinCoh K) VΦ VΨ
  have hint_prod : Integrable (fun p : Eucl × Eucl ↦
      ⟪VΦ ((phaseCoordCLE d).symm p), VΨ ((phaseCoordCLE d).symm p)⟫_ℂ) (volume.prod volume) :=
    integrable_prod_schwartz_complex
      (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d).symm W_prod)
  have hpull := (measurePreserving_phaseCoordCLE_symm d).integral_comp
    (phaseCoordCLE d).symm.toHomeomorph.measurableEmbedding
    (fun z ↦ ⟪VΦ z, VΨ z⟫_ℂ)
  rw [← hpull, integral_prod _ hint_prod]
  let PΦ := cohProdCLM d K Φ
  let PΨ := cohProdCLM d K Ψ
  have hxi (x : Eucl) :
      ((2 * π) ^ d : ℂ)⁻¹ *
        ∫ ξ : Eucl, ⟪VΦ ((phaseCoordCLE d).symm (x, ξ)), VΨ ((phaseCoordCLE d).symm (x, ξ))⟫_ℂ =
        ∫ y : Eucl, ⟪PΦ (x, y), PΨ (x, y)⟫_ℂ := by
    let FΦ : 𝓢(Eucl, K) := sliceRightCLM ℂ x PΦ
    let FΨ : 𝓢(Eucl, K) := sliceRightCLM ℂ x PΨ
    have hpt (ξ : Eucl) :
        ⟪VΦ ((phaseCoordCLE d).symm (x, ξ)), VΨ ((phaseCoordCLE d).symm (x, ξ))⟫_ℂ =
          ⟪(𝓕⁻ FΦ : 𝓢(Eucl, K)) ((2 * π)⁻¹ • ξ), (𝓕⁻ FΨ : 𝓢(Eucl, K)) ((2 * π)⁻¹ • ξ)⟫_ℂ := by
      let c : ℂ := Complex.exp ((Complex.I / 2) * (⟪x, ξ⟫_ℝ : ℂ))
      have hc1 : star c * c = 1 := by
        dsimp only [c]
        have h : (Complex.I / 2) * (⟪x, ξ⟫_ℝ : ℂ) =
            (((2 : ℝ)⁻¹ * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have h0 : (starRingEnd ℂ) ((((2 : ℝ)⁻¹ * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) +
            (((2 : ℝ)⁻¹ * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I = 0 := by
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_add_cancel]
        rw [h0, Complex.exp_zero]
      have hval (G : 𝓢(Eucl, K)) :
          coherentTransform d K G ((phaseCoordCLE d).symm (x, ξ)) =
            c • (𝓕⁻ (sliceRightCLM ℂ x (cohProdCLM d K G)) : 𝓢(Eucl, K)) ((2 * π)⁻¹ • ξ) := by
        change (smulLeftCLM K (fun p : Eucl × Eucl ↦
            Complex.exp ((Complex.I / 2) * (⟪p.1, p.2⟫_ℝ : ℂ)))
          (compCLMOfContinuousLinearEquiv ℂ (cohFreqScaleCLE Eucl Eucl)
            (partialFourierInvSndCLM Eucl Eucl K (cohProdCLM d K G))))
          ((phaseCoordCLE d) ((phaseCoordCLE d).symm (x, ξ))) = _
        rw [ContinuousLinearEquiv.apply_symm_apply,
          smulLeftCLM_apply_apply (hasTemperateGrowth_cohHalfPhase d),
          compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, cohFreqScaleCLE,
          ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          partialFourierInvSndCLM_apply]
        dsimp only
        rw [fourierInv_coe, ← coe_sliceRightCLM (𝕜 := ℂ) x (cohProdCLM d K G)]
      rw [show VΦ ((phaseCoordCLE d).symm (x, ξ)) = c • (𝓕⁻ FΦ : 𝓢(Eucl, K)) ((2 * π)⁻¹ • ξ) from
            hval Φ,
          show VΨ ((phaseCoordCLE d).symm (x, ξ)) = c • (𝓕⁻ FΨ : 𝓢(Eucl, K)) ((2 * π)⁻¹ • ξ) from
            hval Ψ,
          inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.star_def, hc1, one_mul]
    simp_rw [hpt]
    rw [integral_comp_inv_two_pi_coh (fun ζ ↦ ⟪(𝓕⁻ FΦ : 𝓢(Eucl, K)) ζ, (𝓕⁻ FΨ : 𝓢(Eucl, K)) ζ⟫_ℂ)]
    have hfourInv :
        ∫ ζ : Eucl, ⟪(𝓕⁻ FΦ : 𝓢(Eucl, K)) ζ, (𝓕⁻ FΨ : 𝓢(Eucl, K)) ζ⟫_ℂ =
          ∫ ζ : Eucl, ⟪(𝓕 FΦ : 𝓢(Eucl, K)) ζ, (𝓕 FΨ : 𝓢(Eucl, K)) ζ⟫_ℂ := by
      have hneg := integral_neg_eq_self
        (fun ζ : Eucl ↦ ⟪(𝓕 FΦ : 𝓢(Eucl, K)) ζ, (𝓕 FΨ : 𝓢(Eucl, K)) ζ⟫_ℂ) (volume : Measure Eucl)
      rw [← hneg]
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      dsimp only
      rw [fourierInv_coe, fourierInv_coe, Real.fourierInv_eq_fourier_neg,
        Real.fourierInv_eq_fourier_neg, fourier_coe, fourier_coe]
    rw [hfourInv, integral_inner_fourier_fourier]
    simp only [FΦ, FΨ, sliceRightCLM_apply]
  rw [← integral_const_mul]
  simp_rw [hxi]
  let Q : 𝓢(Eucl × Eucl, ℂ) := pairing (complexInnerBilinCoh K) PΦ PΨ
  have hQ_int : Integrable (fun p : Eucl × Eucl ↦ ⟪PΦ p, PΨ p⟫_ℂ) (volume.prod volume) :=
    integrable_prod_schwartz_complex Q
  rw [← integral_prod _ hQ_int, integral_prod_symm _ hQ_int]
  have hy (y : Eucl) :
      ∫ x : Eucl, ⟪PΦ (x, y), PΨ (x, y)⟫_ℂ = ⟪Φ y, Ψ y⟫_ℂ := by
    have hpt (x : Eucl) :
        ⟪PΦ (x, y), PΨ (x, y)⟫_ℂ =
          (star (gaussianGroundState d (y + x)) * gaussianGroundState d (y + x)) *
            ⟪Φ y, Ψ y⟫_ℂ := by
      dsimp only [PΦ, PΨ]
      rw [cohProdCLM_apply, cohProdCLM_apply, inner_smul_left, inner_smul_right,
        Complex.star_def]
      ring
    simp_rw [hpt]
    rw [integral_mul_const]
    have htr := integral_add_left_eq_self (μ := (volume : Measure Eucl))
      (fun u : Eucl ↦ star (gaussianGroundState d u) * gaussianGroundState d u) y
    have hnorm1 : ∫ u : Eucl, star (gaussianGroundState d u) * gaussianGroundState d u = 1 := by
      rw [← inner_toLp_complex_eq_integral, inner_toLp_gaussianGroundState]
    rw [htr, hnorm1, one_mul]
  simp_rw [hy, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Φ.coeFn_toLp 2 volume, Ψ.coeFn_toLp 2 volume] with y hΦ hΨ
  rw [hΦ, hΨ]

/-- Value of the coherent-state transform of `gaussianGroundState d` at the origin `0`. -/
@[simp, grind =]
theorem coherentTransform_gaussianGroundState_zero (d : ℕ) :
    coherentTransform d ℂ (gaussianGroundState d) 0 = 1 := by
  rw [coherentTransform_apply]
  simp only [map_zero, coherentState_zero, smul_eq_mul]
  rw [← inner_toLp_complex_eq_integral, inner_toLp_gaussianGroundState]

/-- Non-vacuity witness: the coherent-state transform of `gaussianGroundState d` is nonzero at
the origin `0` for every dimension `d`. -/
theorem coherentTransform_gaussianGroundState_zero_ne_zero (d : ℕ) :
    coherentTransform d ℂ (gaussianGroundState d) 0 ≠ 0 := by
  simp

end CoherentTransform

/-! ### 3. Creation and annihilation ladder identities -/

section Ladder

/-- The `j`-th annihilation operator `Q_j + i P_j` on `𝓢(EuclideanSpace ℝ (Fin d), F)`. -/
def annihilOpCLM {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin d) :
    𝓢(EuclideanSpace ℝ (Fin d), F) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), F) :=
  posOpCLM j + Complex.I • momOpCLM j

/-- The `j`-th creation operator `Q_j - i P_j` on `𝓢(EuclideanSpace ℝ (Fin d), F)`. -/
def createOpCLM {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin d) :
    𝓢(EuclideanSpace ℝ (Fin d), F) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), F) :=
  posOpCLM j - Complex.I • momOpCLM j

@[simp, grind =]
theorem annihilOpCLM_apply {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (j : Fin d) (f : 𝓢(EuclideanSpace ℝ (Fin d), F)) (y : EuclideanSpace ℝ (Fin d)) :
    annihilOpCLM j f y = (y j : ℂ) • f y + ∂_{EuclideanSpace.single j (1 : ℝ)} f y := by
  simp only [annihilOpCLM, add_apply, smul_apply, posOpCLM_apply, momOpCLM_apply, smul_smul,
    mul_neg, Complex.I_mul_I, neg_neg, one_smul]

@[simp, grind =]
theorem createOpCLM_apply {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (j : Fin d) (f : 𝓢(EuclideanSpace ℝ (Fin d), F)) (y : EuclideanSpace ℝ (Fin d)) :
    createOpCLM j f y = (y j : ℂ) • f y - ∂_{EuclideanSpace.single j (1 : ℝ)} f y := by
  simp only [createOpCLM, sub_apply, smul_apply, posOpCLM_apply, momOpCLM_apply, smul_smul,
    mul_neg, Complex.I_mul_I, neg_neg, one_smul]

private theorem lineDerivOp_gaussianGroundState (d : ℕ) (v y : EuclideanSpace ℝ (Fin d)) :
    ∂_{v} (gaussianGroundState d) y = -((⟪y, v⟫_ℝ : ℝ) : ℂ) * gaussianGroundState d y := by
  let c : ℂ := (((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) ^ d)⁻¹
  have hfn : (⇑(gaussianGroundState d) : EuclideanSpace ℝ (Fin d) → ℂ) =
      fun u ↦ c * Complex.exp (-((‖u‖ ^ 2 / 2 : ℝ) : ℂ)) := by
    funext u; rw [gaussianGroundState_apply_exp, div_eq_inv_mul]
  have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ -((‖u‖ ^ 2 / 2 : ℝ) : ℂ))
      (-(((2 : ℝ)⁻¹ : ℂ) • (Complex.ofRealCLM.comp (2 • innerSL ℝ y)))) y := by
    have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp y
      (((hasStrictFDerivAt_norm_sq y).hasFDerivAt).mul_const (2 : ℝ)⁻¹)).neg)
    refine (h1.congr_of_eventuallyEq (.of_forall fun u ↦ ?_)).congr_fderiv ?_
    · simp [div_eq_mul_inv]
    · ext w; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hfd : HasFDerivAt (⇑(gaussianGroundState d))
      (c • (Complex.exp (-((‖y‖ ^ 2 / 2 : ℝ) : ℂ)) •
        (-(((2 : ℝ)⁻¹ : ℂ) • (Complex.ofRealCLM.comp (2 • innerSL ℝ y)))))) y := by
    rw [hfn]
    exact (hsq.cexp).const_mul c
  rw [lineDerivOp_apply_eq_fderiv, hfd.fderiv]
  simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply ℝ, nsmul_eq_mul, smul_eq_mul]
  rw [gaussianGroundState_apply_exp, div_eq_inv_mul]
  dsimp only [c]
  push_cast
  ring

/-- The annihilation operators `Q_j + i P_j` annihilate `gaussianGroundState d`. -/
@[simp, grind =]
theorem annihilOpCLM_gaussianGroundState (d : ℕ) (j : Fin d) :
    annihilOpCLM j (gaussianGroundState d) = 0 := by
  ext y
  rw [annihilOpCLM_apply, zero_apply, lineDerivOp_gaussianGroundState,
    EuclideanSpace.inner_single_right]
  simp [smul_eq_mul]

/-- Eigenvalue equation `(Q_j + i P_j) Ω_{(x, ξ)} = -(x_j + i ξ_j) Ω_{(x, ξ)}`. -/
theorem annihilOpCLM_coherentState (d : ℕ) (j : Fin d)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    annihilOpCLM j (coherentState d (x, ξ)) =
      -((x j : ℂ) + Complex.I * (ξ j : ℂ)) • coherentState d (x, ξ) := by
  have hpos := weylOpCLE_posOpCLM_weylOpCLE_neg (x, ξ) j (coherentState d (x, ξ))
  have hmom := weylOpCLE_momOpCLM_weylOpCLE_neg (x, ξ) j (coherentState d (x, ξ))
  have hcancel : weylOpCLE (-(x, ξ)) (coherentState d (x, ξ)) = gaussianGroundState d := by
    rw [coherentState, weylOpCLE_apply_weylOpCLE]
    simp [PhaseSpace.sympForm_apply, show ((0 : EuclideanSpace ℝ (Fin d)),
      (0 : EuclideanSpace ℝ (Fin d))) = 0 from rfl, weylOpCLE_zero]
  rw [hcancel] at hpos hmom
  have h0 : weylOpCLE (x, ξ) (annihilOpCLM j (gaussianGroundState d)) = 0 := by
    rw [annihilOpCLM_gaussianGroundState, map_zero]
  rw [annihilOpCLM, add_apply, smul_apply, map_add, map_smul, hpos, hmom, smul_add, smul_smul] at h0
  have hcomb : annihilOpCLM j (coherentState d (x, ξ)) +
      ((x j : ℂ) + Complex.I * (ξ j : ℂ)) • coherentState d (x, ξ) = 0 := by
    rw [annihilOpCLM, add_apply, smul_apply, add_smul, mul_smul]
    calc posOpCLM j (coherentState d (x, ξ)) + Complex.I • momOpCLM j (coherentState d (x, ξ)) +
          ((x j : ℂ) • coherentState d (x, ξ) +
            Complex.I • ((ξ j : ℂ) • coherentState d (x, ξ)))
        = (posOpCLM j (coherentState d (x, ξ)) + (x j : ℂ) • coherentState d (x, ξ)) +
            (Complex.I • momOpCLM j (coherentState d (x, ξ)) +
              (Complex.I * (ξ j : ℂ)) • coherentState d (x, ξ)) := by
          rw [smul_smul]; abel
      _ = 0 := h0
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left hcomb

private theorem annihilOpCLM_conjCLE (d : ℕ) (j : Fin d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    annihilOpCLM j (conjCLE (EuclideanSpace ℝ (Fin d)) f) =
      conjCLE (EuclideanSpace ℝ (Fin d)) (annihilOpCLM j f) := by
  ext y
  rw [annihilOpCLM_apply, conjCLE_apply, conjCLE_apply, annihilOpCLM_apply, smul_eq_mul,
    smul_eq_mul, Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
  congr 1
  have hcomp : (⇑(conjCLE (EuclideanSpace ℝ (Fin d)) f) : EuclideanSpace ℝ (Fin d) → ℂ) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ⇑f := funext (conjCLE_apply f)
  rw [lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv, hcomp,
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp y
      (f.differentiableAt (x := y)).hasFDerivAt).fderiv]
  rfl

private def complexSmulBilin (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] :
    ℂ →L[ℝ] K →L[ℝ] K :=
  LinearMap.mkContinuous₂
    { toFun := fun c ↦
        { toFun := fun v ↦ c • v
          map_add' := fun v₁ v₂ ↦ smul_add c v₁ v₂
          map_smul' := fun r v ↦ by
            change c • (r • v) = r • (c • v)
            rw [smul_comm] }
      map_add' := fun c₁ c₂ ↦ by ext v; exact add_smul c₁ c₂ v
      map_smul' := fun r c ↦ by
        ext v; change (r • c) • v = r • (c • v)
        rw [smul_assoc] }
    1 fun c v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_smul]

private theorem integrable_pairing_smul {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (a : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (b : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    Integrable (fun y ↦ a y • b y) volume :=
  ((pairing (complexSmulBilin K) a b).integrable (μ := volume)).congr
    (.of_forall fun _ ↦ rfl)

/-- Creation ladder identity `V_Ω((Q_j - i P_j) Ψ)(z) = -(x_j - i ξ_j) V_Ω Ψ(z)` for
`(x, ξ) = phaseCoordCLE d z`. -/
theorem coherentTransform_createOpCLM {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (j : Fin d) (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) (z : EuclideanSpace ℝ (Fin (2 * d))) :
    coherentTransform d K (createOpCLM j Ψ) z =
      -(((phaseCoordCLE d z).1 j : ℂ) - Complex.I * ((phaseCoordCLE d z).2 j : ℂ)) •
        coherentTransform d K Ψ z := by
  let Eucl := EuclideanSpace ℝ (Fin d)
  let x := (phaseCoordCLE d z).1
  let ξ := (phaseCoordCLE d z).2
  let g : 𝓢(Eucl, ℂ) := conjCLE Eucl (coherentState d (x, ξ))
  have hibp := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure Eucl)) g Ψ (complexSmulBilin K) (EuclideanSpace.single j (1 : ℝ))
  change ∫ y : Eucl, g y • ∂_{EuclideanSpace.single j (1 : ℝ)} Ψ y =
    -∫ y : Eucl, ∂_{EuclideanSpace.single j (1 : ℝ)} g y • Ψ y at hibp
  have hint1 : Integrable (fun y : Eucl ↦ g y • ((y j : ℂ) • Ψ y)) volume :=
    (integrable_pairing_smul g (posOpCLM j Ψ)).congr
      (.of_forall fun y ↦ by simp only [posOpCLM_apply])
  have hint2 : Integrable (fun y : Eucl ↦ g y • ∂_{EuclideanSpace.single j (1 : ℝ)} Ψ y) volume :=
    integrable_pairing_smul g (∂_{EuclideanSpace.single j (1 : ℝ)} Ψ)
  have hint3 : Integrable (fun y : Eucl ↦ ∂_{EuclideanSpace.single j (1 : ℝ)} g y • Ψ y) volume :=
    integrable_pairing_smul (∂_{EuclideanSpace.single j (1 : ℝ)} g) Ψ
  rw [coherentTransform_apply, coherentTransform_apply]
  have hz : phaseCoordCLE d z = (x, ξ) := (Prod.eta (phaseCoordCLE d z)).symm
  rw [hz]
  have hsplit : (fun y : Eucl ↦ star (coherentState d (x, ξ) y) • createOpCLM j Ψ y) =
      (fun y : Eucl ↦ g y • ((y j : ℂ) • Ψ y)) -
        fun y : Eucl ↦ g y • ∂_{EuclideanSpace.single j (1 : ℝ)} Ψ y := by
    funext y; simp only [g, conjCLE_apply, createOpCLM_apply, smul_sub, Pi.sub_apply]
  rw [hsplit, Pi.sub_def, integral_sub hint1 hint2, hibp, sub_neg_eq_add,
    ← integral_add hint1 hint3]
  have hcomb : (fun y : Eucl ↦
      g y • ((y j : ℂ) • Ψ y) + ∂_{EuclideanSpace.single j (1 : ℝ)} g y • Ψ y) =
      fun y : Eucl ↦
        (-((x j : ℂ) - Complex.I * (ξ j : ℂ))) • (star (coherentState d (x, ξ) y) • Ψ y) := by
    funext y
    have hconj : annihilOpCLM j g y =
        -((x j : ℂ) - Complex.I * (ξ j : ℂ)) * star (coherentState d (x, ξ) y) := by
      dsimp only [g]
      rw [annihilOpCLM_conjCLE, conjCLE_apply, annihilOpCLM_coherentState, smul_apply,
        smul_eq_mul, star_mul, star_neg, star_add, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, neg_mul]
      ring
    rw [show g y • ((y j : ℂ) • Ψ y) = ((y j : ℂ) * g y) • Ψ y by
        rw [smul_smul, mul_comm],
      ← add_smul, ← smul_eq_mul (y j : ℂ) (g y), ← annihilOpCLM_apply, hconj, smul_smul]
  rw [hcomb, integral_smul]

private theorem lineDerivOp_coherentTransform {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) (z w : EuclideanSpace ℝ (Fin (2 * d))) :
    ∂_{w} (coherentTransform d K Ψ) z =
      ∫ y : EuclideanSpace ℝ (Fin d),
        ((Complex.I * ((⟪y, (phaseCoordCLE d w).2⟫_ℝ +
          (2 : ℝ)⁻¹ * (⟪(phaseCoordCLE d w).1, (phaseCoordCLE d z).2⟫_ℝ +
            ⟪(phaseCoordCLE d z).1, (phaseCoordCLE d w).2⟫_ℝ) : ℝ) : ℂ) -
          ((⟪y + (phaseCoordCLE d z).1, (phaseCoordCLE d w).1⟫_ℝ : ℝ) : ℂ)) *
          star (coherentState d (phaseCoordCLE d z) y)) • Ψ y := by
  let Eucl := EuclideanSpace ℝ (Fin d)
  let x := (phaseCoordCLE d z).1
  let ξ := (phaseCoordCLE d z).2
  let u := (phaseCoordCLE d w).1
  let η := (phaseCoordCLE d w).2
  let VΨ := coherentTransform d K Ψ
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ VΨ (z + t • w)) (∂_{w} VΨ z) 0 := by
    have haff : HasDerivAt (fun t : ℝ ↦ z + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    have hcomp := (VΨ.differentiableAt (x := z + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 haff
    simpa [Function.comp_def, lineDerivOp_apply_eq_fderiv] using hcomp
  let θ : ℝ → Eucl → ℝ := fun t y ↦
    ⟪y, ξ + t • η⟫_ℝ + (2 : ℝ)⁻¹ * ⟪x + t • u, ξ + t • η⟫_ℝ
  let θ' : ℝ → Eucl → ℝ := fun t y ↦
    ⟪y, η⟫_ℝ + (2 : ℝ)⁻¹ * (⟪u, ξ + t • η⟫_ℝ + ⟪x + t • u, η⟫_ℝ)
  let g : ℝ → Eucl → ℂ := fun t y ↦
    Complex.exp (Complex.I * (θ t y : ℂ)) * gaussianGroundState d (y + (x + t • u))
  let g' : ℝ → Eucl → ℂ := fun t y ↦
    (Complex.I * (θ' t y : ℂ) - ((⟪y + (x + t • u), u⟫_ℝ : ℝ) : ℂ)) * g t y
  have hg_eq (t : ℝ) (y : Eucl) :
      star (coherentState d (phaseCoordCLE d (z + t • w)) y) = g t y := by
    have hcoord : phaseCoordCLE d (z + t • w) = (x + t • u, ξ + t • η) := by
      rw [map_add, map_smul]; rfl
    rw [hcoord, coherentState_apply, star_mul, Complex.star_def, ← Complex.exp_conj]
    have hconjG : (starRingEnd ℂ) (gaussianGroundState d (y + (x + t • u))) =
        gaussianGroundState d (y + (x + t • u)) := by
      rw [← Complex.star_def, ← conjCLE_apply, conjCLE_gaussianGroundState]
    rw [hconjG]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, g, θ]
    ring
  have hθ_deriv (t : ℝ) (y : Eucl) : HasDerivAt (fun s ↦ θ s y) (θ' t y) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ⟪y, ξ + s • η⟫_ℝ) ⟪y, η⟫_ℝ t := by
      have hlin : (fun s : ℝ ↦ ⟪y, ξ + s • η⟫_ℝ) = fun s ↦ ⟪y, ξ⟫_ℝ + s * ⟪y, η⟫_ℝ := by
        funext s; rw [inner_add_right, real_inner_smul_right]
      rw [hlin]
      simpa using (((hasDerivAt_id t).mul_const ⟪y, η⟫_ℝ).const_add ⟪y, ξ⟫_ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ ⟪x + s • u, ξ + s • η⟫_ℝ)
        (⟪u, ξ + t • η⟫_ℝ + ⟪x + t • u, η⟫_ℝ) t := by
      have hpoly : (fun s : ℝ ↦ ⟪x + s • u, ξ + s • η⟫_ℝ) =
          fun s ↦ ⟪x, ξ⟫_ℝ + s * (⟪u, ξ⟫_ℝ + ⟪x, η⟫_ℝ) + s ^ 2 * ⟪u, η⟫_ℝ := by
        funext s
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hpoly]
      have hd := ((((hasDerivAt_id t).mul_const (⟪u, ξ⟫_ℝ + ⟪x, η⟫_ℝ)).const_add ⟪x, ξ⟫_ℝ).add
        (((hasDerivAt_id t).pow 2).mul_const ⟪u, η⟫_ℝ))
      refine hd.congr_deriv ?_
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        id_eq, one_mul, Nat.cast_ofNat]
      ring
    exact h1.add (h2.const_mul (2 : ℝ)⁻¹)
  have hg_deriv (t : ℝ) (y : Eucl) : HasDerivAt (fun s ↦ g s y) (g' t y) t := by
    have he1 : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (θ s y : ℂ)))
        (Complex.exp (Complex.I * (θ t y : ℂ)) * (Complex.I * (θ' t y : ℂ))) t :=
      ((hθ_deriv t y).ofReal_comp.const_mul Complex.I).cexp
    have haff : HasDerivAt (fun s : ℝ ↦ y + (x + s • u)) u t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
        simpa using ((hasDerivAt_id t).smul_const u).const_add x
      simpa using h1.const_add y
    have he2 : HasDerivAt (fun s ↦ gaussianGroundState d (y + (x + s • u)))
        (-((⟪y + (x + t • u), u⟫_ℝ : ℝ) : ℂ) * gaussianGroundState d (y + (x + t • u))) t := by
      have hc := ((gaussianGroundState d).differentiableAt
        (x := y + (x + t • u))).hasFDerivAt.comp_hasDerivAt t haff
      rwa [← lineDerivOp_apply_eq_fderiv, lineDerivOp_gaussianGroundState] at hc
    refine (he1.mul he2).congr_deriv ?_
    dsimp only [g', g]; ring
  set M := (volume : Measure Eucl).integrablePower
  set S := (Finset.Iic (M + 1, 0)).sup (schwartzSeminormFamily ℂ Eucl K) Ψ
  have hpi_ge : (1 : ℝ) ≤ Real.sqrt (Real.sqrt Real.pi) ^ d :=
    one_le_pow₀ (Real.one_le_sqrt.2 (Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])))
  have hg_norm (t : ℝ) (y : Eucl) : ‖g t y‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, gaussianGroundState_apply_exp,
      norm_div, ← Complex.ofReal_neg, Complex.norm_exp_ofReal, Complex.norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hexp1 : Real.exp (-(‖y + (x + t • u)‖ ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    exact div_le_one_of_le₀ (hexp1.trans hpi_ge) (by positivity)
  let C₀ : ℝ := ‖η‖ + (2 : ℝ)⁻¹ * (‖u‖ * (‖ξ‖ + ‖η‖) + (‖x‖ + ‖u‖) * ‖η‖) +
    (‖x‖ + ‖u‖) * ‖u‖ + ‖u‖
  let bd : Eucl → ℝ := fun y ↦ (C₀ * 2 ^ (M + 1) * S) * (1 + ‖y‖) ^ (-(M : ℝ))
  have hbd_int : Integrable bd volume :=
    (Measure.integrable_pow_neg_integrablePower (volume : Measure Eucl)).const_mul _
  have hF'_bound (y : Eucl) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) :
      ‖g' t y • Ψ y‖ ≤ bd y := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    have ht1 : |t| ≤ 1 := ht.le
    have hθ'_le : |θ' t y| ≤ ‖y‖ * ‖η‖ +
        (2 : ℝ)⁻¹ * (‖u‖ * (‖ξ‖ + ‖η‖) + (‖x‖ + ‖u‖) * ‖η‖) := by
      have h1 : |⟪y, η⟫_ℝ| ≤ ‖y‖ * ‖η‖ := abs_real_inner_le_norm _ _
      have h2 : |⟪u, ξ + t • η⟫_ℝ| ≤ ‖u‖ * (‖ξ‖ + ‖η‖) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg η]))
          (norm_nonneg u))
      have h3 : |⟪x + t • u, η⟫_ℝ| ≤ (‖x‖ + ‖u‖) * ‖η‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg u]))
          (norm_nonneg η))
      calc |θ' t y| ≤ |⟪y, η⟫_ℝ| + (2 : ℝ)⁻¹ * (|⟪u, ξ + t • η⟫_ℝ| + |⟪x + t • u, η⟫_ℝ|) := by
            dsimp only [θ']
            linarith [abs_add_le ⟪y, η⟫_ℝ ((2 : ℝ)⁻¹ * (⟪u, ξ + t • η⟫_ℝ + ⟪x + t • u, η⟫_ℝ)),
              abs_mul (2 : ℝ)⁻¹ (⟪u, ξ + t • η⟫_ℝ + ⟪x + t • u, η⟫_ℝ),
              abs_of_nonneg (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by positivity),
              abs_add_le ⟪u, ξ + t • η⟫_ℝ ⟪x + t • u, η⟫_ℝ]
        _ ≤ _ := by linarith
    have hyx_le : |⟪y + (x + t • u), u⟫_ℝ| ≤ (‖y‖ + (‖x‖ + ‖u‖)) * ‖u‖ := by
      have htu : ‖x + t • u‖ ≤ ‖x‖ + ‖u‖ :=
        (norm_add_le x (t • u)).trans (by
          rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg u])
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_add_le y (x + t • u)).trans (by gcongr)) (norm_nonneg u))
    have hc_le : ‖Complex.I * (θ' t y : ℂ) - ((⟪y + (x + t • u), u⟫_ℝ : ℝ) : ℂ)‖ ≤
        C₀ * (1 + ‖y‖) := by
      have hA : 0 ≤ (2 : ℝ)⁻¹ * (‖u‖ * (‖ξ‖ + ‖η‖) + (‖x‖ + ‖u‖) * ‖η‖) +
          (‖x‖ + ‖u‖) * ‖u‖ := by positivity
      calc ‖Complex.I * (θ' t y : ℂ) - ((⟪y + (x + t • u), u⟫_ℝ : ℝ) : ℂ)‖
          ≤ ‖Complex.I * (θ' t y : ℂ)‖ + ‖((⟪y + (x + t • u), u⟫_ℝ : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = |θ' t y| + |⟪y + (x + t • u), u⟫_ℝ| := by
            simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ C₀ * (1 + ‖y‖) := by
            dsimp only [C₀]
            linarith [hθ'_le, hyx_le, mul_nonneg (norm_nonneg y) hA, norm_nonneg η, norm_nonneg u]
    have hψ_bd : (1 + ‖y‖) * ‖Ψ y‖ ≤ (2 ^ (M + 1) * S) * (1 + ‖y‖) ^ (-(M : ℝ)) := by
      have h1y : 0 < 1 + ‖y‖ := by positivity
      have hsup := Ψ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M + 1, 0)) le_rfl le_rfl y
      rw [norm_iteratedFDeriv_zero] at hsup
      have hsp : (1 + ‖y‖) = (1 + ‖y‖) ^ (-(M : ℝ)) * (1 + ‖y‖) ^ (M + 1) := by
        rw [Real.rpow_neg h1y.le, Real.rpow_natCast, pow_succ,
          inv_mul_cancel_left₀ (pow_ne_zero M h1y.ne')]
      calc (1 + ‖y‖) * ‖Ψ y‖
          = (1 + ‖y‖) ^ (-(M : ℝ)) * ((1 + ‖y‖) ^ (M + 1) * ‖Ψ y‖) := by
            conv_lhs => rw [hsp]
            ring
        _ ≤ (1 + ‖y‖) ^ (-(M : ℝ)) * (2 ^ (M + 1) * S) :=
            mul_le_mul_of_nonneg_left hsup (by positivity)
        _ = (2 ^ (M + 1) * S) * (1 + ‖y‖) ^ (-(M : ℝ)) := mul_comm _ _
    dsimp only [g']
    rw [norm_smul, norm_mul]
    calc ‖Complex.I * (θ' t y : ℂ) - ((⟪y + (x + t • u), u⟫_ℝ : ℝ) : ℂ)‖ * ‖g t y‖ * ‖Ψ y‖
        ≤ (C₀ * (1 + ‖y‖)) * 1 * ‖Ψ y‖ := by gcongr; exact hg_norm t y
      _ = C₀ * ((1 + ‖y‖) * ‖Ψ y‖) := by ring
      _ ≤ C₀ * ((2 ^ (M + 1) * S) * (1 + ‖y‖) ^ (-(M : ℝ))) :=
          mul_le_mul_of_nonneg_left hψ_bd (by dsimp only [C₀]; positivity)
      _ = bd y := by dsimp only [bd]; ring
  have hint_F (t : ℝ) : Integrable (fun y : Eucl ↦ g t y • Ψ y) volume := by
    refine Ψ.integrable.norm.const_mul (1 : ℝ) |>.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
    rw [norm_smul, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg_norm t y)
  have hint_F' : Integrable (fun y : Eucl ↦ g' 0 y • Ψ y) volume :=
    hbd_int.mono' (by fun_prop)
      (.of_forall fun y ↦ hF'_bound y 0 (Metric.mem_ball_self zero_lt_one))
  have hd_rhs := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (.of_forall fun t ↦ (hint_F t).aestronglyMeasurable) (hint_F 0) hint_F'.aestronglyMeasurable
    (.of_forall fun y t ht ↦ hF'_bound y t ht) hbd_int
    (.of_forall fun y t _ ↦ (hg_deriv t y).smul_const (Ψ y))
  have hfun_eq : (fun t : ℝ ↦ VΨ (z + t • w)) = fun t : ℝ ↦ ∫ y : Eucl, g t y • Ψ y := by
    funext t; dsimp only [VΨ]; rw [coherentTransform_apply]; simp_rw [hg_eq]; rfl
  rw [hfun_eq] at hd_lhs
  have h0 := hd_lhs.unique hd_rhs.2
  rw [h0]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [g', θ', θ, u, η, x, ξ]
  simp only [zero_smul, add_zero]
  rw [← hg_eq 0 y, zero_smul, add_zero]

private theorem hasTemperateGrowth_coord_complex (d : ℕ) (j : Fin d) :
    (fun y : EuclideanSpace ℝ (Fin d) ↦ (y j : ℂ)).HasTemperateGrowth := by
  have h : (fun y : EuclideanSpace ℝ (Fin d) ↦ (y j : ℂ)) =
      fun y ↦ (⟪y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ) := by
    ext y; simp [EuclideanSpace.inner_single_right]
  rw [h]
  exact Complex.hasTemperateGrowth_ofReal.comp
    (Function.hasTemperateGrowth_inner_left (EuclideanSpace.single j (1 : ℝ)))

/-- Annihilation ladder identity
`V_Ω((Q_j + i P_j) Ψ)(z) = -((∂_{x_j} + i ∂_{ξ_j} + (x_j + i ξ_j)/2) V_Ω Ψ)(z)`. -/
theorem coherentTransform_annihilOpCLM {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (j : Fin d) (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) (z : EuclideanSpace ℝ (Fin (2 * d))) :
    coherentTransform d K (annihilOpCLM j Ψ) z =
      -((∂_{(phaseCoordCLE d).symm (EuclideanSpace.single j (1 : ℝ), 0)}
          (coherentTransform d K Ψ) z +
        Complex.I • ∂_{(phaseCoordCLE d).symm (0, EuclideanSpace.single j (1 : ℝ))}
          (coherentTransform d K Ψ) z) +
        ((((phaseCoordCLE d z).1 j : ℂ) + Complex.I * ((phaseCoordCLE d z).2 j : ℂ)) / 2) •
          coherentTransform d K Ψ z) := by
  let Eucl := EuclideanSpace ℝ (Fin d)
  let x := (phaseCoordCLE d z).1
  let ξ := (phaseCoordCLE d z).2
  let g : 𝓢(Eucl, ℂ) := conjCLE Eucl (coherentState d (x, ξ))
  have hibp := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure Eucl)) g Ψ (complexSmulBilin K) (EuclideanSpace.single j (1 : ℝ))
  change ∫ y : Eucl, g y • ∂_{EuclideanSpace.single j (1 : ℝ)} Ψ y =
    -∫ y : Eucl, ∂_{EuclideanSpace.single j (1 : ℝ)} g y • Ψ y at hibp
  have hint1 : Integrable (fun y : Eucl ↦ g y • ((y j : ℂ) • Ψ y)) volume :=
    (integrable_pairing_smul g (posOpCLM j Ψ)).congr
      (.of_forall fun y ↦ by simp only [posOpCLM_apply])
  have hint2 : Integrable (fun y : Eucl ↦ g y • ∂_{EuclideanSpace.single j (1 : ℝ)} Ψ y) volume :=
    integrable_pairing_smul g (∂_{EuclideanSpace.single j (1 : ℝ)} Ψ)
  have hint3 : Integrable (fun y : Eucl ↦ ∂_{EuclideanSpace.single j (1 : ℝ)} g y • Ψ y) volume :=
    integrable_pairing_smul (∂_{EuclideanSpace.single j (1 : ℝ)} g) Ψ
  have hdx := lineDerivOp_coherentTransform Ψ z
    ((phaseCoordCLE d).symm (EuclideanSpace.single j (1 : ℝ), 0))
  have hdξ := lineDerivOp_coherentTransform Ψ z
    ((phaseCoordCLE d).symm (0, EuclideanSpace.single j (1 : ℝ)))
  simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, inner_zero_left,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left, conj_trivial,
    one_mul, add_zero, zero_add, PiLp.add_apply] at hdx hdξ
  have htg_dx : (fun y : Eucl ↦
      Complex.I * ((2 : ℝ)⁻¹ * (ξ j : ℂ)) - ((y j : ℂ) + (x j : ℂ))).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).sub
      ((hasTemperateGrowth_coord_complex d j).add (Function.HasTemperateGrowth.const _))
  have htg_dξ : (fun y : Eucl ↦
      Complex.I * ((y j : ℂ) + (2 : ℝ)⁻¹ * (x j : ℂ))).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul
      ((hasTemperateGrowth_coord_complex d j).add (Function.HasTemperateGrowth.const _))
  have hint_dx : Integrable (fun y : Eucl ↦
      ((Complex.I * (((2 : ℝ)⁻¹ * ξ j : ℝ) : ℂ) - ((y j + x j : ℝ) : ℂ)) *
        star (coherentState d (x, ξ) y)) • Ψ y) volume := by
    let p : 𝓢(Eucl, ℂ) := smulLeftCLM ℂ (fun y : Eucl ↦
      Complex.I * ((2 : ℝ)⁻¹ * (ξ j : ℂ)) - ((y j : ℂ) + (x j : ℂ))) g
    refine ((pairing (complexSmulBilin K) p Ψ).integrable (μ := volume)).congr
      (.of_forall fun y ↦ ?_)
    change (p y) • Ψ y = _
    rw [smulLeftCLM_apply_apply htg_dx]
    dsimp only [g]
    rw [conjCLE_apply]
    push_cast
    rfl
  have hint_dξ : Integrable (fun y : Eucl ↦
      ((Complex.I * (((y j + (2 : ℝ)⁻¹ * x j : ℝ) : ℂ)) - ((0 : ℝ) : ℂ)) *
        star (coherentState d (x, ξ) y)) • Ψ y) volume := by
    let p : 𝓢(Eucl, ℂ) := smulLeftCLM ℂ (fun y : Eucl ↦
      Complex.I * ((y j : ℂ) + (2 : ℝ)⁻¹ * (x j : ℂ))) g
    refine ((pairing (complexSmulBilin K) p Ψ).integrable (μ := volume)).congr
      (.of_forall fun y ↦ ?_)
    change (p y) • Ψ y = _
    rw [smulLeftCLM_apply_apply htg_dξ]
    dsimp only [g]
    rw [conjCLE_apply, Complex.ofReal_zero, sub_zero]
    push_cast
    rfl
  have hint_Idξ : Integrable (fun y : Eucl ↦
      Complex.I • (((Complex.I * (((y j + (2 : ℝ)⁻¹ * x j : ℝ) : ℂ)) - ((0 : ℝ) : ℂ)) *
        star (coherentState d (x, ξ) y)) • Ψ y)) volume :=
    hint_dξ.smul Complex.I
  have hint_V : Integrable (fun y : Eucl ↦ star (coherentState d (x, ξ) y) • Ψ y) volume :=
    (integrable_pairing_smul g Ψ).congr
      (.of_forall fun y ↦ by dsimp only [g]; rw [conjCLE_apply])
  have hint_sum : Integrable (fun y : Eucl ↦
      ((Complex.I * (((2 : ℝ)⁻¹ * ξ j : ℝ) : ℂ) - ((y j + x j : ℝ) : ℂ)) *
        star (coherentState d (x, ξ) y)) • Ψ y +
      Complex.I • (((Complex.I * (((y j + (2 : ℝ)⁻¹ * x j : ℝ) : ℂ)) - ((0 : ℝ) : ℂ)) *
        star (coherentState d (x, ξ) y)) • Ψ y)) volume :=
    hint_dx.add hint_Idξ
  have hint_cV : Integrable (fun y : Eucl ↦
      (((x j : ℂ) + Complex.I * (ξ j : ℂ)) / 2) •
        (star (coherentState d (x, ξ) y) • Ψ y)) volume :=
    hint_V.smul _
  have hz : phaseCoordCLE d z = (x, ξ) := (Prod.eta (phaseCoordCLE d z)).symm
  rw [coherentTransform_apply, coherentTransform_apply, hdx, hdξ, hz]
  dsimp only
  rw [← integral_smul, ← integral_add hint_dx hint_Idξ, ← integral_smul,
    ← integral_add hint_sum hint_cV, ← integral_neg]
  have hsplit : (fun y : Eucl ↦ star (coherentState d (x, ξ) y) • annihilOpCLM j Ψ y) =
      (fun y : Eucl ↦ g y • ((y j : ℂ) • Ψ y)) +
        fun y : Eucl ↦ g y • ∂_{EuclideanSpace.single j (1 : ℝ)} Ψ y := by
    funext y; simp only [g, conjCLE_apply, annihilOpCLM_apply, smul_add, Pi.add_apply]
  rw [hsplit, Pi.add_def, integral_add hint1 hint2, hibp, ← sub_eq_add_neg,
    ← integral_sub hint1 hint3]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hdg : ∂_{EuclideanSpace.single j (1 : ℝ)} g y =
      (Complex.I * (ξ j : ℂ) - ((y j : ℂ) + (x j : ℂ))) * star (coherentState d (x, ξ) y) := by
    have hconj : annihilOpCLM j g y =
        -((x j : ℂ) - Complex.I * (ξ j : ℂ)) * star (coherentState d (x, ξ) y) := by
      dsimp only [g]
      rw [annihilOpCLM_conjCLE, conjCLE_apply, annihilOpCLM_coherentState, smul_apply,
        smul_eq_mul, star_mul, star_neg, star_add, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, neg_mul]
      ring
    rw [annihilOpCLM_apply, smul_eq_mul] at hconj
    dsimp only [g] at hconj ⊢
    rw [conjCLE_apply] at hconj
    calc ∂_{EuclideanSpace.single j (1 : ℝ)} (conjCLE Eucl (coherentState d (x, ξ))) y
        = -((x j : ℂ) - Complex.I * (ξ j : ℂ)) * star (coherentState d (x, ξ) y) -
            (y j : ℂ) * star (coherentState d (x, ξ) y) := eq_sub_of_add_eq' hconj
      _ = (Complex.I * (ξ j : ℂ) - ((y j : ℂ) + (x j : ℂ))) *
            star (coherentState d (x, ξ) y) := by ring
  dsimp only
  rw [hdg]
  dsimp only [g]
  rw [conjCLE_apply, smul_smul, ← sub_smul, smul_smul, smul_smul, ← add_smul, ← add_smul,
    ← neg_smul]
  congr 1
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Cauchy–Riemann / Wirtinger identity
`(∂_{x_j} - i ∂_{ξ_j}) V_Ω Ψ(z) = -((x_j - i ξ_j)/2) V_Ω Ψ(z)`. -/
theorem wirtinger_conj_coherentTransform {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (j : Fin d) (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) (z : EuclideanSpace ℝ (Fin (2 * d))) :
    ∂_{(phaseCoordCLE d).symm (EuclideanSpace.single j (1 : ℝ), 0)}
        (coherentTransform d K Ψ) z -
      Complex.I • ∂_{(phaseCoordCLE d).symm (0, EuclideanSpace.single j (1 : ℝ))}
        (coherentTransform d K Ψ) z =
      -((((phaseCoordCLE d z).1 j : ℂ) - Complex.I * ((phaseCoordCLE d z).2 j : ℂ)) / 2) •
        coherentTransform d K Ψ z := by
  let Eucl := EuclideanSpace ℝ (Fin d)
  let x := (phaseCoordCLE d z).1
  let ξ := (phaseCoordCLE d z).2
  let g : 𝓢(Eucl, ℂ) := conjCLE Eucl (coherentState d (x, ξ))
  have hdx := lineDerivOp_coherentTransform Ψ z
    ((phaseCoordCLE d).symm (EuclideanSpace.single j (1 : ℝ), 0))
  have hdξ := lineDerivOp_coherentTransform Ψ z
    ((phaseCoordCLE d).symm (0, EuclideanSpace.single j (1 : ℝ)))
  simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, inner_zero_left,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left, conj_trivial,
    one_mul, add_zero, zero_add, PiLp.add_apply] at hdx hdξ
  have htg_dx : (fun y : Eucl ↦
      Complex.I * ((2 : ℝ)⁻¹ * (ξ j : ℂ)) - ((y j : ℂ) + (x j : ℂ))).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).sub
      ((hasTemperateGrowth_coord_complex d j).add (Function.HasTemperateGrowth.const _))
  have htg_dξ : (fun y : Eucl ↦
      Complex.I * ((y j : ℂ) + (2 : ℝ)⁻¹ * (x j : ℂ))).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul
      ((hasTemperateGrowth_coord_complex d j).add (Function.HasTemperateGrowth.const _))
  have hint_dx : Integrable (fun y : Eucl ↦
      ((Complex.I * (((2 : ℝ)⁻¹ * ξ j : ℝ) : ℂ) - ((y j + x j : ℝ) : ℂ)) *
        star (coherentState d (x, ξ) y)) • Ψ y) volume := by
    let p : 𝓢(Eucl, ℂ) := smulLeftCLM ℂ (fun y : Eucl ↦
      Complex.I * ((2 : ℝ)⁻¹ * (ξ j : ℂ)) - ((y j : ℂ) + (x j : ℂ))) g
    refine ((pairing (complexSmulBilin K) p Ψ).integrable (μ := volume)).congr
      (.of_forall fun y ↦ ?_)
    change (p y) • Ψ y = _
    rw [smulLeftCLM_apply_apply htg_dx]
    dsimp only [g]
    rw [conjCLE_apply]
    push_cast
    rfl
  have hint_dξ : Integrable (fun y : Eucl ↦
      ((Complex.I * (((y j + (2 : ℝ)⁻¹ * x j : ℝ) : ℂ)) - ((0 : ℝ) : ℂ)) *
        star (coherentState d (x, ξ) y)) • Ψ y) volume := by
    let p : 𝓢(Eucl, ℂ) := smulLeftCLM ℂ (fun y : Eucl ↦
      Complex.I * ((y j : ℂ) + (2 : ℝ)⁻¹ * (x j : ℂ))) g
    refine ((pairing (complexSmulBilin K) p Ψ).integrable (μ := volume)).congr
      (.of_forall fun y ↦ ?_)
    change (p y) • Ψ y = _
    rw [smulLeftCLM_apply_apply htg_dξ]
    dsimp only [g]
    rw [conjCLE_apply, Complex.ofReal_zero, sub_zero]
    push_cast
    rfl
  have hint_Idξ : Integrable (fun y : Eucl ↦
      Complex.I • (((Complex.I * (((y j + (2 : ℝ)⁻¹ * x j : ℝ) : ℂ)) - ((0 : ℝ) : ℂ)) *
        star (coherentState d (x, ξ) y)) • Ψ y)) volume :=
    hint_dξ.smul Complex.I
  have hz : phaseCoordCLE d z = (x, ξ) := (Prod.eta (phaseCoordCLE d z)).symm
  rw [hdx, hdξ, coherentTransform_apply, hz]
  dsimp only
  rw [← integral_smul, ← integral_sub hint_dx hint_Idξ, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_smul, ← sub_smul, smul_smul]
  congr 1
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end Ladder

end SchwartzMap
