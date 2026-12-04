/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WeylPhaseSpace.SesquilinearForm
public import PaperLib.Analysis.WeylPhaseSpace.WeylGroup

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Slice

/-!
# Partial Fourier Transform and the Cross-Wigner Schwartz Transform

This module develops the partial Fourier transform in the second variable on product Schwartz
spaces and the cross-Wigner transform `SchwartzMap.wignerSchwartz` on phase space:

1. **Partial Fourier transform on product Schwartz spaces**: `SchwartzMap.partialFourierSndCLM` and
   `SchwartzMap.partialFourierInvSndCLM` on `𝓢(E₁ × E₂, F)` with mutual inversion when `F` is
   complete and tensor factorization `partialFourierSndCLM_prodMul`.
2. **Cross-Wigner Schwartz transform**: the midpoint-difference shear `SchwartzMap.wignerShear` and
   the cross-Wigner function `SchwartzMap.wignerSchwartz` mapping `𝓢(ℝ^d, ℂ) × 𝓢(ℝ^d, ℂ)` into
   `𝓢(ℝ^{2d}, ℂ)`, with explicit integral representation, sesquilinearity, joint Schwartz seminorm
   continuity, dense linear span (`continuousLinearMap_ext_wignerSchwartz`), conjugation symmetry,
   marginal integral, Moyal orthogonality, Weyl shift covariance, and the canonical symplectic
   commutator derivative identity.

## Main declarations

- `SchwartzMap.partialFourierSndCLM`, `SchwartzMap.partialFourierInvSndCLM` with
  `partialFourierSndCLM_apply`, `partialFourierInvSndCLM_apply`,
  `partialFourierInvSndCLM_comp_partialFourierSndCLM`,
  `partialFourierSndCLM_comp_partialFourierInvSndCLM`, `partialFourierSndCLM_prodMul`
- `SchwartzMap.wignerShear` (`wignerShear_apply`, `wignerShear_symm_apply`)
- `SchwartzMap.wignerSchwartz` with `wignerSchwartz_apply`, `wignerSchwartz_phaseCoordCLE_symm`,
  `wignerSchwartz_add_left`, `wignerSchwartz_smul_left`, `wignerSchwartz_sub_left`,
  `wignerSchwartz_neg_left`, `wignerSchwartz_zero_left`, `wignerSchwartz_add_right`,
  `wignerSchwartz_smul_right`, `wignerSchwartz_sub_right`, `wignerSchwartz_neg_right`,
  `wignerSchwartz_zero_right`, `exists_seminorm_wignerSchwartz_le`, `continuous_wignerSchwartz`,
  `continuousLinearMap_ext_wignerSchwartz`
- `SchwartzMap.conjCLE_wignerSchwartz`, `SchwartzMap.integral_wignerSchwartz`,
  `SchwartzMap.integral_conj_mul_wignerSchwartz`, `SchwartzMap.wignerSchwartz_weylOpCLE_neg`,
  `SchwartzMap.wignerSchwartz_sympOpCLM_comm`,
  `SchwartzMap.wignerSchwartz_hermitePiSchwartz_zero_ne_zero`
-/

@[expose] public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Module Real Set Topology
open scoped BigOperators ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv NNReal
  RealInnerProductSpace SchwartzMap

/-! ### 1. Partial Fourier transform on product Schwartz spaces -/

namespace SchwartzMap

section PartialFourier

section Controlled

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℂ F]

private def IsControlledSnd (Φ : 𝓢(E₁ × E₂, F) → E₁ × E₂ → ℝ) : Prop :=
  ∃ q : Seminorm ℂ 𝓢(E₁ × E₂, F), Continuous q ∧ ∀ f p, Φ f p ≤ q f

private theorem IsControlledSnd.mono {Φ Ψ : 𝓢(E₁ × E₂, F) → E₁ × E₂ → ℝ}
    (h : IsControlledSnd Ψ) (hle : ∀ f p, Φ f p ≤ Ψ f p) : IsControlledSnd Φ :=
  let ⟨q, hq, hΨ⟩ := h; ⟨q, hq, fun f p ↦ (hle f p).trans (hΨ f p)⟩

private theorem IsControlledSnd.add {Φ Ψ : 𝓢(E₁ × E₂, F) → E₁ × E₂ → ℝ}
    (hΦ : IsControlledSnd Φ) (hΨ : IsControlledSnd Ψ) :
    IsControlledSnd fun f p ↦ Φ f p + Ψ f p :=
  let ⟨q₁, hq₁, h₁⟩ := hΦ; let ⟨q₂, hq₂, h₂⟩ := hΨ
  ⟨q₁ + q₂, hq₁.add hq₂, fun f p ↦ add_le_add (h₁ f p) (h₂ f p)⟩

private theorem IsControlledSnd.sum {ι : Type*} (s : Finset ι)
    {Φ : ι → 𝓢(E₁ × E₂, F) → E₁ × E₂ → ℝ} (h : ∀ i ∈ s, IsControlledSnd (Φ i)) :
    IsControlledSnd fun f p ↦ ∑ i ∈ s, Φ i f p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, continuous_const, fun _ _ ↦ by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem IsControlledSnd.comp {Φ : 𝓢(E₁ × E₂, F) → E₁ × E₂ → ℝ} (h : IsControlledSnd Φ)
    (L : 𝓢(E₁ × E₂, F) →L[ℂ] 𝓢(E₁ × E₂, F)) : IsControlledSnd fun f p ↦ Φ (L f) p :=
  let ⟨q, hq, hΦ⟩ := h; ⟨q.comp L.toLinearMap, hq.comp L.continuous, fun f p ↦ hΦ (L f) p⟩

end Controlled

section InnerTG

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

private theorem hasTemperateGrowth_snd_inner (w₂ : E₂) :
    (fun q : E₁ × E₂ ↦ (⟪q.2, w₂⟫_ℝ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp ((Function.hasTemperateGrowth_inner_left w₂).comp
    (ContinuousLinearMap.snd ℝ E₁ E₂).hasTemperateGrowth)

private theorem hasTemperateGrowth_fst_inner (w₁ : E₁) :
    (fun q : E₁ × E₂ ↦ (⟪q.1, w₁⟫_ℝ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp ((Function.hasTemperateGrowth_inner_left w₁).comp
    (ContinuousLinearMap.fst ℝ E₁ E₂).hasTemperateGrowth)

private theorem norm_cexp_neg_two_pi_inner (v w : E₂) :
    ‖Complex.exp ((-2 * π * ⟪v, w⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
  have h : ((-2 * π * ⟪v, w⟫_ℝ : ℂ) * Complex.I) =
      (((-2 * π * ⟪v, w⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
  rw [h, Complex.norm_exp_ofReal_mul_I]

end InnerTG

section Aux

variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private def partialFourierSndFun (f : 𝓢(E₁ × E₂, F)) (p : E₁ × E₂) : F :=
  𝓕 (fun v ↦ f (p.1, v)) p.2

omit [FiniteDimensional ℝ E₁] in
private theorem partialFourierSndFun_eq_slice (f : 𝓢(E₁ × E₂, F)) (u : E₁) (ζ : E₂) :
    partialFourierSndFun f (u, ζ) = (𝓕 (sliceRightCLM ℂ u f) : 𝓢(E₂, F)) ζ := by
  rw [partialFourierSndFun, ← coe_sliceRightCLM (𝕜 := ℂ) u f, ← fourier_coe]

omit [FiniteDimensional ℝ E₁] in
private theorem norm_pow_snd_mul_iteratedFDeriv_le (f : 𝓢(E₁ × E₂, F)) (k m : ℕ)
    (u : E₁) (v : E₂) :
    ‖v‖ ^ k * ‖iteratedFDeriv ℝ m f (u, v)‖ ≤
      (2 ^ (k + (volume : Measure E₂).integrablePower) *
        ((Finset.Iic (k + (volume : Measure E₂).integrablePower, m)).sup
          (schwartzSeminormFamily ℂ (E₁ × E₂) F)) f) *
        (1 + ‖v‖) ^ (-((volume : Measure E₂).integrablePower : ℝ)) := by
  set M := (volume : Measure E₂).integrablePower
  set S := ((Finset.Iic (k + M, m)).sup (schwartzSeminormFamily ℂ (E₁ × E₂) F)) f
  have h1v : 0 < 1 + ‖v‖ := by positivity
  have hv_le : 1 + ‖v‖ ≤ 1 + ‖(u, v)‖ := add_le_add_right (norm_snd_le (u, v)) 1
  have hsup : (1 + ‖(u, v)‖) ^ (k + M) * ‖iteratedFDeriv ℝ m f (u, v)‖ ≤ 2 ^ (k + M) * S :=
    f.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k + M, m)) le_rfl le_rfl (u, v)
  have hsplit : (1 + ‖v‖) ^ k = (1 + ‖v‖) ^ (-(M : ℝ)) * (1 + ‖v‖) ^ (k + M) := by
    rw [Real.rpow_neg h1v.le, Real.rpow_natCast, pow_add]; field_simp
  calc ‖v‖ ^ k * ‖iteratedFDeriv ℝ m f (u, v)‖
      ≤ (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ m f (u, v)‖ := by gcongr; linarith
    _ = (1 + ‖v‖) ^ (-(M : ℝ)) * ((1 + ‖v‖) ^ (k + M) * ‖iteratedFDeriv ℝ m f (u, v)‖) := by
        rw [hsplit]; ring
    _ ≤ (1 + ‖v‖) ^ (-(M : ℝ)) * ((1 + ‖(u, v)‖) ^ (k + M) * ‖iteratedFDeriv ℝ m f (u, v)‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1v.le hv_le _) (norm_nonneg _))
          (by positivity)
    _ ≤ (1 + ‖v‖) ^ (-(M : ℝ)) * (2 ^ (k + M) * S) :=
        mul_le_mul_of_nonneg_left hsup (by positivity)
    _ = (2 ^ (k + M) * S) * (1 + ‖v‖) ^ (-(M : ℝ)) := mul_comm _ _

omit [FiniteDimensional ℝ E₁] in
private theorem continuous_partialFourierSndFun (f : 𝓢(E₁ × E₂, F)) :
    Continuous (partialFourierSndFun f) := by
  set M := (volume : Measure E₂).integrablePower
  set C := 2 ^ M * ((Finset.Iic (M, 0)).sup (schwartzSeminormFamily ℂ (E₁ × E₂) F)) f
  have heq : partialFourierSndFun f = fun p : E₁ × E₂ ↦
      ∫ v : E₂, Complex.exp ((-2 * π * ⟪v, p.2⟫_ℝ : ℂ) * Complex.I) • f (p.1, v) := by
    funext p; simp [partialFourierSndFun, Real.fourier_eq']
  rw [heq]
  refine continuous_of_dominated
    (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (fun p ↦ .of_forall fun v ↦ ?_)
    ((Measure.integrable_pow_neg_integrablePower (volume : Measure E₂)).const_mul C)
    (.of_forall fun _ ↦ by fun_prop)
  rw [norm_smul, norm_cexp_neg_two_pi_inner, one_mul]
  simpa [C] using norm_pow_snd_mul_iteratedFDeriv_le f 0 0 p.1 v

omit [FiniteDimensional ℝ E₁] in
private theorem hasFDerivAt_partialFourierSndFun (f : 𝓢(E₁ × E₂, F)) (p : E₁ × E₂) :
    ∃ f' : E₁ × E₂ →L[ℝ] F,
      HasFDerivAt (partialFourierSndFun f) f' p ∧
      ∀ w : E₁ × E₂, f' w = partialFourierSndFun
        (∂_{(w.1, (0 : E₂))} f -
          (2 * π * Complex.I) • smulLeftCLM F (fun q : E₁ × E₂ ↦ (⟪q.2, w.2⟫_ℝ : ℂ)) f) p := by
  let proj₁ : E₁ × E₂ →L[ℝ] E₁ × E₂ := (ContinuousLinearMap.inl ℝ E₁ E₂).comp (.fst ℝ E₁ E₂)
  have hproj₁_norm : ‖proj₁‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      simpa using mul_le_mul (ContinuousLinearMap.norm_inl_le_one ℝ E₁ E₂)
        (ContinuousLinearMap.norm_fst_le ℝ E₁ E₂) (norm_nonneg _) zero_le_one
  let c_clm : ℝ →L[ℝ] ℂ := (-2 * π * Complex.I) • Complex.ofRealCLM
  let ℓ₀ : E₂ → E₁ × E₂ →L[ℝ] ℝ := fun v ↦ (innerSL ℝ v).comp (.snd ℝ E₁ E₂)
  let ℓ : E₂ → E₁ × E₂ →L[ℝ] ℂ := fun v ↦ c_clm.comp (ℓ₀ v)
  let F₀ : (E₁ × E₂) → E₂ → F := fun q v ↦ Complex.exp (ℓ v q) • f (q.1, v)
  let F' : (E₁ × E₂) → E₂ → (E₁ × E₂ →L[ℝ] F) := fun q v ↦
    Complex.exp (ℓ v q) • ((fderiv ℝ f (q.1, v)).comp proj₁) +
      (ℓ₀ v).smulRight ((-2 * π * Complex.I * Complex.exp (ℓ v q)) • f (q.1, v))
  have hℓ_eq (v : E₂) (q : E₁ × E₂) : ℓ v q = (-2 * π * ⟪v, q.2⟫_ℝ : ℂ) * Complex.I := by
    simp only [ℓ, c_clm, ℓ₀, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply ℝ, ContinuousLinearMap.coe_snd',
      smul_eq_mul]; ring
  have hℓ₀_norm (v : E₂) : ‖ℓ₀ v‖ ≤ ‖v‖ :=
    ((innerSL ℝ v).opNorm_comp_le _).trans <| by
      rw [innerSL_apply_norm]
      exact mul_le_of_le_one_right (norm_nonneg v) (ContinuousLinearMap.norm_snd_le ℝ E₁ E₂)
  set M := (volume : Measure E₂).integrablePower
  set C₁ := 2 ^ (1 + M) * ((Finset.Iic (1 + M, 0)).sup (schwartzSeminormFamily ℂ (E₁ × E₂) F)) f
  set C₂ := 2 ^ M * ((Finset.Iic (M, 1)).sup (schwartzSeminormFamily ℂ (E₁ × E₂) F)) f
  let bd : E₂ → ℝ := fun v ↦ (C₂ + 2 * π * C₁) * (1 + ‖v‖) ^ (-(M : ℝ))
  have hbd_int : Integrable bd (volume : Measure E₂) :=
    (Measure.integrable_pow_neg_integrablePower (volume : Measure E₂)).const_mul _
  have hdiff : ∀ v : E₂, ∀ q : E₁ × E₂, HasFDerivAt (F₀ · v) (F' q v) q := fun v q ↦ by
    have haff : HasFDerivAt (fun r : E₁ × E₂ ↦ (r.1, v)) proj₁ q :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E₁) (F := E₂) (p := q)).prodMk (hasFDerivAt_const v q)
    refine ((ℓ v).hasFDerivAt.cexp.smul
      ((f.differentiableAt (x := (q.1, v))).hasFDerivAt.comp q haff)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    dsimp only [F']
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
    congr 1
    rw [← Complex.coe_smul (ℓ₀ v w), smul_smul]
    dsimp only [ℓ, c_clm]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, Complex.ofRealCLM_apply,
      smul_eq_mul]
    congr 1; ring
  have hnorm_F' : ∀ v : E₂, ∀ q : E₁ × E₂, ‖F' q v‖ ≤ bd v := fun v q ↦ by
    have hexp : ‖Complex.exp (ℓ v q)‖ = 1 := by rw [hℓ_eq, norm_cexp_neg_two_pi_inner]
    have h1 : ‖Complex.exp (ℓ v q) • ((fderiv ℝ f (q.1, v)).comp proj₁)‖ ≤
        ‖fderiv ℝ f (q.1, v)‖ := by
      rw [norm_smul, hexp, one_mul]
      exact ((fderiv ℝ f (q.1, v)).opNorm_comp_le proj₁).trans
        (mul_le_of_le_one_right (norm_nonneg _) hproj₁_norm)
    have hc : ‖(-2 * π * Complex.I * Complex.exp (ℓ v q) : ℂ)‖ = 2 * π := by
      rw [show (-2 * π * Complex.I * Complex.exp (ℓ v q) : ℂ) =
          -(2 * (π : ℂ) * Complex.I * Complex.exp (ℓ v q)) by ring,
        norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
        Real.norm_of_nonneg pi_pos.le, Complex.norm_I, hexp, mul_one, mul_one]
    have h2 : ‖(ℓ₀ v).smulRight ((-2 * π * Complex.I * Complex.exp (ℓ v q)) • f (q.1, v))‖ ≤
        2 * π * (‖v‖ * ‖f (q.1, v)‖) := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, hc]
      calc ‖ℓ₀ v‖ * (2 * π * ‖f (q.1, v)‖)
          ≤ ‖v‖ * (2 * π * ‖f (q.1, v)‖) :=
            mul_le_mul_of_nonneg_right (hℓ₀_norm v) (by positivity)
        _ = 2 * π * (‖v‖ * ‖f (q.1, v)‖) := by ring
    have hb1 := norm_pow_snd_mul_iteratedFDeriv_le f 1 0 q.1 v
    rw [pow_one, norm_iteratedFDeriv_zero] at hb1
    have hb2 := norm_pow_snd_mul_iteratedFDeriv_le f 0 1 q.1 v
    simp only [pow_zero, one_mul, zero_add, norm_iteratedFDeriv_one] at hb2
    calc ‖F' q v‖ ≤ ‖fderiv ℝ f (q.1, v)‖ + 2 * π * (‖v‖ * ‖f (q.1, v)‖) :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ C₂ * (1 + ‖v‖) ^ (-(M : ℝ)) + 2 * π * (C₁ * (1 + ‖v‖) ^ (-(M : ℝ))) :=
          add_le_add hb2 (mul_le_mul_of_nonneg_left hb1 (by positivity))
      _ = bd v := by dsimp only [bd, C₁, C₂, M]; ring
  have hℓ₀_cont : Continuous ℓ₀ :=
    ((ContinuousLinearMap.snd ℝ E₁ E₂).precomp ℝ).continuous.comp
      (innerSL ℝ (E := E₂)).continuous
  have hℓ_cont : Continuous ℓ := (c_clm.postcomp (E₁ × E₂)).continuous.comp hℓ₀_cont
  have hexp_cont (q : E₁ × E₂) : Continuous fun v : E₂ ↦ Complex.exp (ℓ v q) :=
    Complex.continuous_exp.comp (hℓ_cont.clm_apply continuous_const)
  have hF'_meas : AEStronglyMeasurable (F' p) (volume : Measure E₂) := by
    refine Continuous.aestronglyMeasurable (Continuous.add ?_ ?_)
    · exact (hexp_cont p).smul ((proj₁.precomp F).continuous.comp
        (((f.smooth ⊤).continuous_fderiv (by simp)).comp (by fun_prop)))
    · exact (ContinuousLinearMap.smulRightL ℝ (E₁ × E₂) F).continuous₂.comp₂ hℓ₀_cont
        (((continuous_const.mul (hexp_cont p)).smul (f.continuous.comp (by fun_prop))))
  have hF0_eq (q : E₁ × E₂) : F₀ q = fun v ↦ 𝐞 (-⟪v, q.2⟫_ℝ) • f (q.1, v) := by
    funext v; simp only [F₀, hℓ_eq, Circle.smul_def, Real.fourierChar_apply]
    congr 1; congr 1; push_cast; ring
  have hF0_int : Integrable (F₀ p) (volume : Measure E₂) := by
    rw [hF0_eq]
    exact ((Real.fourierIntegral_convergent_iff (μ := volume) p.2).2
      ((sliceRightCLM ℂ p.1 f).integrable (μ := volume))).congr
      (.of_forall fun v ↦ by dsimp only; rw [sliceRightCLM_apply])
  have hF'_int : Integrable (F' p) (volume : Measure E₂) :=
    hbd_int.mono' hF'_meas (.of_forall fun v ↦ hnorm_F' v p)
  have hfd : HasFDerivAt (fun q ↦ ∫ v : E₂, F₀ q v) (∫ v : E₂, F' p v) p :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
      (.of_forall fun q ↦ Continuous.aestronglyMeasurable
        ((hexp_cont q).smul (f.continuous.comp (by fun_prop)))) hF0_int hF'_meas
      (.of_forall fun v q _ ↦ hnorm_F' v q) hbd_int (.of_forall fun v q _ ↦ hdiff v q)
  have heq : partialFourierSndFun f = fun q ↦ ∫ v : E₂, F₀ q v := by
    funext q; simp only [partialFourierSndFun, Real.fourier_eq', F₀, hℓ_eq]; push_cast; rfl
  refine ⟨∫ v : E₂, F' p v, heq ▸ hfd, fun w ↦ ?_⟩
  rw [ContinuousLinearMap.integral_apply hF'_int]
  simp only [partialFourierSndFun, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only [F', proj₁]
  rw [hℓ_eq v p, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.coe_fst', sub_apply, smul_apply,
    smulLeftCLM_apply_apply (hasTemperateGrowth_snd_inner w.2), lineDerivOp_apply_eq_fderiv]
  dsimp only [ℓ₀]
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply ℝ, ContinuousLinearMap.coe_snd',
    ← Complex.coe_smul]
  simp only [smul_sub, smul_smul]
  push_cast; rw [sub_eq_add_neg, ← neg_smul]; congr 2; ring

omit [FiniteDimensional ℝ E₁] in
private theorem fderiv_partialFourierSndFun_apply (f : 𝓢(E₁ × E₂, F)) (p w : E₁ × E₂) :
    fderiv ℝ (partialFourierSndFun f) p w = partialFourierSndFun
      (∂_{(w.1, (0 : E₂))} f -
        (2 * π * Complex.I) • smulLeftCLM F (fun q : E₁ × E₂ ↦ (⟪q.2, w.2⟫_ℝ : ℂ)) f) p := by
  obtain ⟨f', hf', hval⟩ := hasFDerivAt_partialFourierSndFun f p
  rw [hf'.fderiv, hval]

private theorem contDiff_partialFourierSndFun (f : 𝓢(E₁ × E₂, F)) :
    ContDiff ℝ ∞ (partialFourierSndFun f) := by
  refine contDiff_infty.mpr fun m ↦ ?_
  induction m generalizing f with
  | zero => exact contDiff_zero.mpr (continuous_partialFourierSndFun f)
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun p ↦ (hasFDerivAt_partialFourierSndFun f p).choose_spec.1.differentiableAt,
      by simp, fun w ↦ ?_⟩
    simp_rw [fderiv_partialFourierSndFun_apply]; exact ih _

omit [FiniteDimensional ℝ E₁] in
private theorem fst_inner_smul_partialFourierSndFun (w₁ : E₁) (f : 𝓢(E₁ × E₂, F))
    (p : E₁ × E₂) :
    (⟪p.1, w₁⟫_ℝ : ℂ) • partialFourierSndFun f p =
      partialFourierSndFun (smulLeftCLM F (fun q : E₁ × E₂ ↦ (⟪q.1, w₁⟫_ℝ : ℂ)) f) p := by
  simp only [partialFourierSndFun, Real.fourier_eq',
    smulLeftCLM_apply_apply (hasTemperateGrowth_fst_inner w₁),
    smul_comm (_ : ℂ) (⟪p.1, w₁⟫_ℝ : ℂ), integral_smul]

omit [FiniteDimensional ℝ E₁] in
private theorem snd_inner_smul_partialFourierSndFun (w₂ : E₂) (f : 𝓢(E₁ × E₂, F))
    (p : E₁ × E₂) :
    (⟪p.2, w₂⟫_ℝ : ℂ) • partialFourierSndFun f p =
      (2 * π * Complex.I)⁻¹ • partialFourierSndFun (∂_{((0 : E₁), w₂)} f) p := by
  rcases p with ⟨u, ζ⟩
  have hslice : sliceRightCLM ℂ u (∂_{((0 : E₁), w₂)} f) = ∂_{w₂} (sliceRightCLM ℂ u f) := by
    ext v
    have hfd := ((f.differentiableAt (x := (u, v))).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right u v)).fderiv
    rw [sliceRightCLM_apply, lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv,
      coe_sliceRightCLM]
    exact (congrArg (fun L : E₂ →L[ℝ] F ↦ L w₂) hfd).symm
  have htg : (inner ℝ · w₂ : E₂ → ℝ).HasTemperateGrowth := ((innerSL ℝ).flip w₂).hasTemperateGrowth
  have hfour : partialFourierSndFun (∂_{((0 : E₁), w₂)} f) (u, ζ) =
      (2 * π * Complex.I) • ((⟪ζ, w₂⟫_ℝ : ℂ) • partialFourierSndFun f (u, ζ)) := by
    rw [partialFourierSndFun_eq_slice, hslice, fourier_lineDerivOp_eq, smul_apply,
      smulLeftCLM_apply_apply htg, RCLike.real_smul_eq_coe_smul (K := ℂ),
      ← partialFourierSndFun_eq_slice]
    rfl
  have hne : (2 * π * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero
  rw [hfour, smul_smul, inv_mul_cancel₀ hne, one_smul]

omit [FiniteDimensional ℝ E₁] in
private theorem isControlledSnd_norm :
    IsControlledSnd fun (f : 𝓢(E₁ × E₂, F)) p ↦ ‖partialFourierSndFun f p‖ := by
  set M := (volume : Measure E₂).integrablePower
  let I₀ : ℝ := ∫ v : E₂, (1 + ‖v‖) ^ (-(M : ℝ))
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  let p₀ : Seminorm ℂ 𝓢(E₁ × E₂, F) :=
    (Finset.Iic (M, 0)).sup (schwartzSeminormFamily ℂ (E₁ × E₂) F)
  have hp₀ : Continuous p₀ :=
    (schwartz_withSeminorms ℂ (E₁ × E₂) F).continuous_finsetSup_seminorm _
  let c₀ : ℝ≥0 := ⟨2 ^ M * I₀, by positivity⟩
  refine ⟨c₀ • p₀, hp₀.const_smul _, fun f p ↦ ?_⟩
  simp only [partialFourierSndFun, Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt (v : E₂) : ‖𝐞 (-⟪v, p.2⟫_ℝ) • f (p.1, v)‖ ≤
      (2 ^ M * p₀ f) * (1 + ‖v‖) ^ (-(M : ℝ)) := by
    rw [Circle.norm_smul]; simpa [p₀, M] using norm_pow_snd_mul_iteratedFDeriv_le f 0 0 p.1 v
  have hint : Integrable (fun v : E₂ ↦ ‖𝐞 (-⟪v, p.2⟫_ℝ) • f (p.1, v)‖) (volume : Measure E₂) :=
    ((sliceRightCLM ℂ p.1 f).integrable (μ := volume)).norm.congr
      (.of_forall fun v ↦ by dsimp only; rw [Circle.norm_smul, sliceRightCLM_apply])
  calc ∫ v : E₂, ‖𝐞 (-⟪v, p.2⟫_ℝ) • f (p.1, v)‖
      ≤ ∫ v : E₂, (2 ^ M * p₀ f) * (1 + ‖v‖) ^ (-(M : ℝ)) :=
        integral_mono hint ((Measure.integrable_pow_neg_integrablePower _).const_mul _) hpt
    _ = (2 ^ M * I₀) * p₀ f := by rw [integral_const_mul]; dsimp only [I₀]; ring
    _ = (c₀ • p₀) f := rfl

omit [MeasurableSpace E₂] [BorelSpace E₂] in
private theorem norm_iteratedFDeriv_succ_prod_le {g : E₁ × E₂ → F} {k : ℕ}
    (hg : ContDiff ℝ (k + 1) g) (p : E₁ × E₂) :
    ‖iteratedFDeriv ℝ (k + 1) g p‖ ≤
      (∑ i : Fin (finrank ℝ E₁),
          ‖iteratedFDeriv ℝ k (fun q ↦ fderiv ℝ g q (stdOrthonormalBasis ℝ E₁ i, 0)) p‖) +
        ∑ j : Fin (finrank ℝ E₂),
          ‖iteratedFDeriv ℝ k (fun q ↦ fderiv ℝ g q (0, stdOrthonormalBasis ℝ E₂ j)) p‖ := by
  let b₁ := stdOrthonormalBasis ℝ E₁
  let b₂ := stdOrthonormalBasis ℝ E₂
  let T₁ : Fin (finrank ℝ E₁) → F →L[ℝ] (E₁ × E₂ →L[ℝ] F) := fun i ↦
    ContinuousLinearMap.smulRightL ℝ (E₁ × E₂) F ((innerSL ℝ (b₁ i)).comp (.fst ℝ E₁ E₂))
  let T₂ : Fin (finrank ℝ E₂) → F →L[ℝ] (E₁ × E₂ →L[ℝ] F) := fun j ↦
    ContinuousLinearMap.smulRightL ℝ (E₁ × E₂) F ((innerSL ℝ (b₂ j)).comp (.snd ℝ E₁ E₂))
  have hT₁ (i : Fin (finrank ℝ E₁)) : ‖T₁ i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by simp) fun w ↦ by
        change ‖⟪b₁ i, w.1⟫_ℝ • v‖ ≤ 1 * ‖v‖ * ‖w‖
        rw [norm_smul, Real.norm_eq_abs, one_mul, mul_comm ‖v‖]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        exact (abs_real_inner_le_norm (b₁ i) w.1).trans
          (by rw [b₁.orthonormal.1 i, one_mul]; exact norm_fst_le w)
  have hT₂ (j : Fin (finrank ℝ E₂)) : ‖T₂ j‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by simp) fun w ↦ by
        change ‖⟪b₂ j, w.2⟫_ℝ • v‖ ≤ 1 * ‖v‖ * ‖w‖
        rw [norm_smul, Real.norm_eq_abs, one_mul, mul_comm ‖v‖]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        exact (abs_real_inner_le_norm (b₂ j) w.2).trans
          (by rw [b₂.orthonormal.1 j, one_mul]; exact norm_snd_le w)
  have hfd : fderiv ℝ g =
      (∑ i, T₁ i ∘ fun q ↦ fderiv ℝ g q (b₁ i, 0)) +
        ∑ j, T₂ j ∘ fun q ↦ fderiv ℝ g q (0, b₂ j) := by
    funext q; refine ContinuousLinearMap.ext fun ⟨w₁, w₂⟩ ↦ ?_
    have hw : (w₁, w₂) = (∑ i, ⟪b₁ i, w₁⟫_ℝ • (b₁ i, (0 : E₂))) +
        ∑ j, ⟪b₂ j, w₂⟫_ℝ • ((0 : E₁), b₂ j) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
          add_zero]; exact (b₁.sum_repr' w₁).symm
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
          zero_add]; exact (b₂.sum_repr' w₂).symm
    conv_lhs => rw [hw, map_add, map_sum, map_sum]
    simp only [T₁, T₂, Pi.add_apply, Finset.sum_apply, Function.comp_apply, map_smul,
      ContinuousLinearMap.smulRightL_apply_apply, _root_.add_apply, FunLike.coe_sum,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply ℝ, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hdf₁ (i : Fin (finrank ℝ E₁)) : ContDiff ℝ k (fun q ↦ fderiv ℝ g q (b₁ i, 0)) :=
    (hg.fderiv_right le_rfl).clm_apply contDiff_const
  have hdf₂ (j : Fin (finrank ℝ E₂)) : ContDiff ℝ k (fun q ↦ fderiv ℝ g q (0, b₂ j)) :=
    (hg.fderiv_right le_rfl).clm_apply contDiff_const
  have hsum₁ : ContDiff ℝ k (∑ i, T₁ i ∘ fun q ↦ fderiv ℝ g q (b₁ i, 0)) := by
    simpa only [Finset.sum_fn] using ContDiff.sum fun i _ ↦ (T₁ i).contDiff.comp (hdf₁ i)
  have hsum₂ : ContDiff ℝ k (∑ j, T₂ j ∘ fun q ↦ fderiv ℝ g q (0, b₂ j)) := by
    simpa only [Finset.sum_fn] using ContDiff.sum fun j _ ↦ (T₂ j).contDiff.comp (hdf₂ j)
  conv_lhs =>
    rw [← norm_iteratedFDeriv_fderiv, hfd,
      iteratedFDeriv_add_apply hsum₁.contDiffAt hsum₂.contDiffAt,
      iteratedFDeriv_sum_apply fun i _ ↦ ((T₁ i).contDiff.comp (hdf₁ i)).contDiffAt,
      iteratedFDeriv_sum_apply fun j _ ↦ ((T₂ j).contDiff.comp (hdf₂ j)).contDiffAt]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact ((T₁ i).norm_iteratedFDeriv_comp_left (hdf₁ i).contDiffAt le_rfl).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hT₁ i))
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact ((T₂ j).norm_iteratedFDeriv_comp_left (hdf₂ j).contDiffAt le_rfl).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hT₂ j))

omit [MeasurableSpace E₂] [BorelSpace E₂] in
private def prodBasisCoord :
    Fin (finrank ℝ E₁) ⊕ Fin (finrank ℝ E₂) → E₁ × E₂ → ℝ :=
  Sum.elim (fun i p ↦ ⟪p.1, stdOrthonormalBasis ℝ E₁ i⟫_ℝ)
    (fun j p ↦ ⟪p.2, stdOrthonormalBasis ℝ E₂ j⟫_ℝ)

private theorem isControlledSnd_prod_mul_iteratedFDeriv (N k : ℕ)
    (w : Fin k → Fin (finrank ℝ E₁) ⊕ Fin (finrank ℝ E₂)) :
    IsControlledSnd fun (f : 𝓢(E₁ × E₂, F)) p ↦
      |∏ r : Fin k, prodBasisCoord (w r) p| *
        ‖iteratedFDeriv ℝ N (partialFourierSndFun f) p‖ := by
  let b₁ := stdOrthonormalBasis ℝ E₁
  let b₂ := stdOrthonormalBasis ℝ E₂
  let mulOp : Fin (finrank ℝ E₁) ⊕ Fin (finrank ℝ E₂) → 𝓢(E₁ × E₂, F) →L[ℂ] 𝓢(E₁ × E₂, F)
    | .inl i => smulLeftCLM F (fun q : E₁ × E₂ ↦ (⟪q.1, b₁ i⟫_ℝ : ℂ))
    | .inr j => (2 * π * Complex.I)⁻¹ • LineDeriv.lineDerivOpCLM ℂ 𝓢(E₁ × E₂, F) ((0 : E₁), b₂ j)
  let derivOp : Fin (finrank ℝ E₁) ⊕ Fin (finrank ℝ E₂) → 𝓢(E₁ × E₂, F) →L[ℂ] 𝓢(E₁ × E₂, F)
    | .inl i => LineDeriv.lineDerivOpCLM ℂ 𝓢(E₁ × E₂, F) (b₁ i, (0 : E₂))
    | .inr j => -(2 * π * Complex.I) • smulLeftCLM F (fun q : E₁ × E₂ ↦ (⟪q.2, b₂ j⟫_ℝ : ℂ))
  have hmul : ∀ idx (f : 𝓢(E₁ × E₂, F)) (p : E₁ × E₂),
      (prodBasisCoord idx p : ℂ) • partialFourierSndFun f p =
        partialFourierSndFun (mulOp idx f) p := by
    rintro (i | j) f p
    · exact fst_inner_smul_partialFourierSndFun (b₁ i) f p
    · dsimp only [prodBasisCoord, Sum.elim_inr, mulOp]
      rw [snd_inner_smul_partialFourierSndFun (b₂ j) f p]
      rcases p with ⟨u, ζ⟩
      rw [partialFourierSndFun_eq_slice, partialFourierSndFun_eq_slice, smul_apply,
        LineDeriv.lineDerivOpCLM_apply, map_smul, FourierTransform.fourier_smul, smul_apply]
  have hderiv : ∀ idx (f : 𝓢(E₁ × E₂, F)) (p : E₁ × E₂),
      fderiv ℝ (partialFourierSndFun f) p
        (Sum.elim (fun i ↦ (b₁ i, (0 : E₂))) (fun j ↦ ((0 : E₁), b₂ j)) idx) =
        partialFourierSndFun (derivOp idx f) p := by
    rintro (i | j) f p
    · simp [fderiv_partialFourierSndFun_apply, derivOp]
    · rw [Sum.elim_inr, fderiv_partialFourierSndFun_apply]
      have h0 : ∂_{((0 : E₁), (0 : E₂))} f = 0 := by
        rw [Prod.mk_zero_zero, LineDeriv.lineDerivOp_left_zero]
      simp [h0, derivOp]
  induction N generalizing k with
  | zero =>
    induction k with
    | zero => simpa using isControlledSnd_norm (E₁ := E₁) (E₂ := E₂) (F := F)
    | succ k ih =>
      refine ((ih (w ∘ Fin.succ)).comp (mulOp (w 0))).mono fun f p ↦ ?_
      simp only [norm_iteratedFDeriv_zero, Fin.prod_univ_succ, abs_mul, Function.comp_apply]
      have hnorm_eq : |prodBasisCoord (w 0) p| * ‖partialFourierSndFun f p‖ =
          ‖partialFourierSndFun (mulOp (w 0) f) p‖ := by
        rw [← hmul (w 0) f p, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_comm |prodBasisCoord (w 0) p|, mul_assoc, hnorm_eq]
  | succ N ih =>
    refine ((IsControlledSnd.sum Finset.univ fun i _ ↦ (ih k w).comp (derivOp (.inl i))).add
      (IsControlledSnd.sum Finset.univ fun j _ ↦ (ih k w).comp (derivOp (.inr j)))).mono
      fun f p ↦ ?_
    have hcd : ContDiff ℝ (N + 1) (partialFourierSndFun f) :=
      (contDiff_partialFourierSndFun f).of_le (by simp)
    have hstep := norm_iteratedFDeriv_succ_prod_le hcd p
    have h1 (i) : (fun q ↦ fderiv ℝ (partialFourierSndFun f) q (stdOrthonormalBasis ℝ E₁ i, 0)) =
        partialFourierSndFun (derivOp (.inl i) f) := funext (hderiv (.inl i) f)
    have h2 (j) : (fun q ↦ fderiv ℝ (partialFourierSndFun f) q (0, stdOrthonormalBasis ℝ E₂ j)) =
        partialFourierSndFun (derivOp (.inr j) f) := funext (hderiv (.inr j) f)
    simp_rw [h1, h2] at hstep
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left hstep (abs_nonneg _)

private theorem exists_bound_partialFourierSndFun (k N : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓢(E₁ × E₂, F)) (p : E₁ × E₂),
      ‖p‖ ^ k * ‖iteratedFDeriv ℝ N (partialFourierSndFun f) p‖ ≤
        C * (s.sup (schwartzSeminormFamily ℂ (E₁ × E₂) F)) f := by
  let b₁ := stdOrthonormalBasis ℝ E₁; let b₂ := stdOrthonormalBasis ℝ E₂
  let ι := Fin (finrank ℝ E₁) ⊕ Fin (finrank ℝ E₂)
  obtain ⟨q, hq, hle⟩ := IsControlledSnd.sum (Finset.univ : Finset (Fin k → ι)) fun w _ ↦
    isControlledSnd_prod_mul_iteratedFDeriv (E₁ := E₁) (E₂ := E₂) (F := F) N k w
  obtain ⟨s, C, -, hqC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (E₁ × E₂) F) q hq
  refine ⟨s, C, C.2, fun f p ↦ ?_⟩
  have hp_norm : ‖p‖ ≤ ∑ idx : ι, |prodBasisCoord (E₁ := E₁) (E₂ := E₂) idx p| := by
    have h1 : ‖p.1‖ ≤ ∑ i : Fin (finrank ℝ E₁), |⟪p.1, b₁ i⟫_ℝ| := by
      calc ‖p.1‖ = ‖∑ i, ⟪b₁ i, p.1⟫_ℝ • b₁ i‖ := by rw [b₁.sum_repr']
        _ ≤ ∑ i, ‖⟪b₁ i, p.1⟫_ℝ • b₁ i‖ := norm_sum_le _ _
        _ = ∑ i, |⟪p.1, b₁ i⟫_ℝ| := by simp [norm_smul, b₁.orthonormal.1, real_inner_comm]
    have h2 : ‖p.2‖ ≤ ∑ j : Fin (finrank ℝ E₂), |⟪p.2, b₂ j⟫_ℝ| := by
      calc ‖p.2‖ = ‖∑ j, ⟪b₂ j, p.2⟫_ℝ • b₂ j‖ := by rw [b₂.sum_repr']
        _ ≤ ∑ j, ‖⟪b₂ j, p.2⟫_ℝ • b₂ j‖ := norm_sum_le _ _
        _ = ∑ j, |⟪p.2, b₂ j⟫_ℝ| := by simp [norm_smul, b₂.orthonormal.1, real_inner_comm]
    rw [Prod.norm_def, Fintype.sum_sum_type]
    exact max_le (h1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
      (h2.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
  calc ‖p‖ ^ k * ‖iteratedFDeriv ℝ N (partialFourierSndFun f) p‖
      ≤ (∑ idx : ι, |prodBasisCoord (E₁ := E₁) (E₂ := E₂) idx p|) ^ k *
          ‖iteratedFDeriv ℝ N (partialFourierSndFun f) p‖ := by gcongr
    _ = ∑ w : Fin k → ι,
          |∏ r : Fin k, prodBasisCoord (E₁ := E₁) (E₂ := E₂) (w r) p| *
            ‖iteratedFDeriv ℝ N (partialFourierSndFun f) p‖ := by
        simp [Fintype.sum_pow, Finset.sum_mul, Finset.abs_prod]
    _ ≤ q f := hle f p
    _ ≤ C * (s.sup (schwartzSeminormFamily ℂ (E₁ × E₂) F)) f := hqC f

end Aux

/-- Partial Fourier transform in the second variable on `𝓢(E₁ × E₂, F)`, sending `f` to
`(u, ζ) ↦ 𝓕 (fun v ↦ f (u, v)) ζ`. -/
@[no_expose]
def partialFourierSndCLM (E₁ E₂ F : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    𝓢(E₁ × E₂, F) →L[ℂ] 𝓢(E₁ × E₂, F) :=
  mkCLM partialFourierSndFun
    (fun f g ⟨u, ζ⟩ ↦ by
      rw [partialFourierSndFun_eq_slice, partialFourierSndFun_eq_slice,
        partialFourierSndFun_eq_slice, map_add, FourierTransform.fourier_add, add_apply])
    (fun c f ⟨u, ζ⟩ ↦ by
      rw [partialFourierSndFun_eq_slice, partialFourierSndFun_eq_slice, map_smul,
        FourierTransform.fourier_smul, smul_apply, RingHom.id_apply])
    contDiff_partialFourierSndFun
    (fun ⟨k, N⟩ ↦ exists_bound_partialFourierSndFun k N)

/-- Partial inverse Fourier transform in the second variable on `𝓢(E₁ × E₂, F)`, sending `f` to
`(u, ζ) ↦ 𝓕⁻ (fun v ↦ f (u, v)) ζ`. -/
@[no_expose]
def partialFourierInvSndCLM (E₁ E₂ F : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    𝓢(E₁ × E₂, F) →L[ℂ] 𝓢(E₁ × E₂, F) :=
  (compCLMOfContinuousLinearEquiv ℂ
    ((ContinuousLinearEquiv.refl ℝ E₁).prodCongr
      (LinearIsometryEquiv.neg ℝ (E := E₂)).toContinuousLinearEquiv)).comp
    (partialFourierSndCLM E₁ E₂ F)

section API

variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Pointwise evaluation of `SchwartzMap.partialFourierSndCLM`. -/
@[simp, grind =]
theorem partialFourierSndCLM_apply (f : 𝓢(E₁ × E₂, F)) (p : E₁ × E₂) :
    partialFourierSndCLM E₁ E₂ F f p = 𝓕 (fun v ↦ f (p.1, v)) p.2 := by
  rw [partialFourierSndCLM]; rfl

/-- Pointwise evaluation of `SchwartzMap.partialFourierInvSndCLM`. -/
@[simp, grind =]
theorem partialFourierInvSndCLM_apply (f : 𝓢(E₁ × E₂, F)) (p : E₁ × E₂) :
    partialFourierInvSndCLM E₁ E₂ F f p = 𝓕⁻ (fun v ↦ f (p.1, v)) p.2 := by
  rw [partialFourierInvSndCLM, ContinuousLinearMap.comp_apply,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  change partialFourierSndCLM E₁ E₂ F f (p.1, -p.2) = _
  rw [partialFourierSndCLM_apply, ← Real.fourierInv_eq_fourier_neg]

/-- `partialFourierInvSndCLM` is a left inverse to `partialFourierSndCLM` when `F` is complete. -/
@[simp, grind =]
theorem partialFourierInvSndCLM_comp_partialFourierSndCLM [CompleteSpace F] :
    (partialFourierInvSndCLM E₁ E₂ F).comp (partialFourierSndCLM E₁ E₂ F) =
      ContinuousLinearMap.id ℂ 𝓢(E₁ × E₂, F) := by
  ext f ⟨u, ζ⟩
  rw [ContinuousLinearMap.comp_apply, partialFourierInvSndCLM_apply]
  have hfun : (fun v ↦ partialFourierSndCLM E₁ E₂ F f (u, v)) =
      ⇑(𝓕 (sliceRightCLM ℂ u f) : 𝓢(E₂, F)) := by
    funext v; rw [partialFourierSndCLM_apply, ← coe_sliceRightCLM (𝕜 := ℂ) u f, ← fourier_coe]
  rw [hfun, ← fourierInv_coe, fourierInv_fourier_eq]; simp [sliceRightCLM_apply]

/-- `partialFourierInvSndCLM` is a right inverse to `partialFourierSndCLM` when `F` is complete. -/
@[simp, grind =]
theorem partialFourierSndCLM_comp_partialFourierInvSndCLM [CompleteSpace F] :
    (partialFourierSndCLM E₁ E₂ F).comp (partialFourierInvSndCLM E₁ E₂ F) =
      ContinuousLinearMap.id ℂ 𝓢(E₁ × E₂, F) := by
  ext f ⟨u, ζ⟩
  rw [ContinuousLinearMap.comp_apply, partialFourierSndCLM_apply]
  have hfun : (fun v ↦ partialFourierInvSndCLM E₁ E₂ F f (u, v)) =
      ⇑(𝓕⁻ (sliceRightCLM ℂ u f) : 𝓢(E₂, F)) := by
    funext v; rw [partialFourierInvSndCLM_apply, ← coe_sliceRightCLM (𝕜 := ℂ) u f, ← fourierInv_coe]
  rw [hfun, ← fourier_coe, fourier_fourierInv_eq]; simp [sliceRightCLM_apply]

/-- On an elementary product `prodMul φ ψ`, `partialFourierSndCLM` acts on the second factor by
`𝓕`. -/
@[simp, grind =]
theorem partialFourierSndCLM_prodMul (φ : 𝓢(E₁, ℂ)) (ψ : 𝓢(E₂, ℂ)) :
    partialFourierSndCLM E₁ E₂ ℂ (prodMul φ ψ) = prodMul φ (𝓕 ψ) := by
  ext ⟨u, ζ⟩
  rw [partialFourierSndCLM_apply, prodMul_apply]
  have hfun : (fun v : E₂ ↦ prodMul φ ψ (u, v)) = ⇑(φ u • ψ) := by funext v; simp [prodMul_apply]
  rw [hfun, ← fourier_coe, FourierTransform.fourier_smul, smul_apply, smul_eq_mul]

end API

end PartialFourier

/-! ### 2. Cross-Wigner Schwartz transform -/

section WignerSchwartz

/-- The Wigner midpoint-difference shear `(u, v) ↦ (u + 2⁻¹ • v, u - 2⁻¹ • v)` as a continuous
real-linear equivalence on `E × E`. -/
def wignerShear (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) ≃L[ℝ] (E × E) where
  toFun p := (p.1 + (2 : ℝ)⁻¹ • p.2, p.1 - (2 : ℝ)⁻¹ • p.2)
  invFun q := ((2 : ℝ)⁻¹ • (q.1 + q.2), q.1 - q.2)
  map_add' _ _ := by ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> module
  map_smul' _ _ := by ext <;> dsimp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd] <;> module
  left_inv p := by ext <;> dsimp only <;> module
  right_inv q := by ext <;> dsimp only <;> module
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Pointwise evaluation of `SchwartzMap.wignerShear`. -/
@[simp, grind =]
theorem wignerShear_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E × E) :
    wignerShear E p = (p.1 + (2 : ℝ)⁻¹ • p.2, p.1 - (2 : ℝ)⁻¹ • p.2) := rfl

/-- Pointwise evaluation of `(SchwartzMap.wignerShear E).symm`. -/
@[simp, grind =]
theorem wignerShear_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : E × E) :
    (wignerShear E).symm q = ((2 : ℝ)⁻¹ • (q.1 + q.2), q.1 - q.2) := rfl

private def freqScaleCLE (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : (E₁ × E₂) ≃L[ℝ] (E₁ × E₂) where
  toFun p := (p.1, (2 * π)⁻¹ • p.2)
  invFun q := (q.1, (2 * π) • q.2)
  map_add' _ _ := Prod.ext rfl (smul_add _ _ _)
  map_smul' _ _ := Prod.ext rfl (smul_comm _ _ _)
  left_inv p := Prod.ext rfl (smul_inv_smul₀ two_pi_pos.ne' p.2)
  right_inv q := Prod.ext rfl (inv_smul_smul₀ two_pi_pos.ne' q.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem seminorm_conjCLE_le' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : 𝓢(E, ℂ)) (k m : ℕ) :
    SchwartzMap.seminorm ℂ k m (conjCLE E ψ) ≤ SchwartzMap.seminorm ℂ k m ψ := by
  refine (conjCLE E ψ).seminorm_le_bound ℂ k m (apply_nonneg _ _) fun x ↦ ?_
  have hcomp : ⇑(conjCLE E ψ) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ⇑ψ := funext (conjCLE_apply ψ)
  have hnorm_conj : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
  rw [hcomp, (Complex.conjCLE : ℂ →L[ℝ] ℂ).iteratedFDeriv_comp_left
    (ψ.smooth ⊤).contDiffAt (mod_cast le_top)]
  calc ‖x‖ ^ k * ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousMultilinearMap
        (iteratedFDeriv ℝ m ψ x)‖
      ≤ ‖x‖ ^ k * (‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ * ‖iteratedFDeriv ℝ m ψ x‖) := by
        gcongr; exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ‖x‖ ^ k * (1 * ‖iteratedFDeriv ℝ m ψ x‖) := by gcongr
    _ = ‖x‖ ^ k * ‖iteratedFDeriv ℝ m ψ x‖ := by rw [one_mul]
    _ ≤ SchwartzMap.seminorm ℂ k m ψ := ψ.le_seminorm ℂ k m x

private theorem tendsto_slope_compSubConst_schwartz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (W : 𝓢(E, ℂ)) (z v : E) :
    Tendsto (fun t : ℝ ↦ (t⁻¹ • (compSubConstCLM ℂ (t • v) W - W)) z) (𝓝[≠] 0)
      (𝓝 ((-∂_{v} W) z)) := by
  let g_aff : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-v)
  have haff : HasDerivAt (fun t : ℝ ↦ z + g_aff t) (-v) 0 := by
    simpa [g_aff] using g_aff.hasDerivAt.const_add z
  have hcomp := (W.differentiableAt (x := z + g_aff 0)).hasFDerivAt.comp_hasDerivAt 0 haff
  have hfn : (⇑W ∘ fun t : ℝ ↦ z + g_aff t) = fun t : ℝ ↦ W (z - t • v) := by
    funext t; simp [g_aff, sub_eq_add_neg]
  rw [hfn, map_zero, add_zero, map_neg, ← lineDerivOp_apply_eq_fderiv] at hcomp
  refine hcomp.tendsto_slope_zero.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [zero_add, zero_smul, sub_zero, smul_apply, sub_apply, compSubConstCLM_apply]

section Dim

variable {d : ℕ}
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

private def wignerLiftCLE :
    𝓢(Eucl × Eucl, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) :=
  have h2pi : ((2 * π) ^ d : ℂ) ≠ 0 :=
    pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
  let F_cle : 𝓢(Eucl × Eucl, ℂ) ≃L[ℂ] 𝓢(Eucl × Eucl, ℂ) :=
    { toLinearMap := (partialFourierSndCLM Eucl Eucl ℂ).toLinearMap
      invFun := partialFourierInvSndCLM Eucl Eucl ℂ
      left_inv := fun f ↦ DFunLike.congr_fun partialFourierInvSndCLM_comp_partialFourierSndCLM f
      right_inv := fun f ↦ DFunLike.congr_fun partialFourierSndCLM_comp_partialFourierInvSndCLM f
      continuous_toFun := (partialFourierSndCLM Eucl Eucl ℂ).continuous
      continuous_invFun := (partialFourierInvSndCLM Eucl Eucl ℂ).continuous }
  let mkCLE {D₁ D₂ : Type} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
      [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] (e : D₁ ≃L[ℝ] D₂) :
      𝓢(D₂, ℂ) ≃L[ℂ] 𝓢(D₁, ℂ) :=
    { toLinearMap := (compCLMOfContinuousLinearEquiv ℂ e).toLinearMap
      invFun := compCLMOfContinuousLinearEquiv ℂ e.symm
      left_inv := fun f ↦ by ext x; simp [compCLMOfContinuousLinearEquiv_apply]
      right_inv := fun g ↦ by ext y; simp [compCLMOfContinuousLinearEquiv_apply]
      continuous_toFun := (compCLMOfContinuousLinearEquiv ℂ e).continuous
      continuous_invFun := (compCLMOfContinuousLinearEquiv ℂ e.symm).continuous }
  let S_cle : 𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) ≃L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) :=
    { toLinearMap := (((2 * π) ^ d : ℂ)⁻¹ •
        ContinuousLinearMap.id ℂ 𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ)).toLinearMap
      invFun := fun f ↦ ((2 * π) ^ d : ℂ) • f
      left_inv := fun f ↦ by
        change ((2 * π) ^ d : ℂ) • (((2 * π) ^ d : ℂ)⁻¹ • f) = f
        rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
      right_inv := fun f ↦ by
        change ((2 * π) ^ d : ℂ)⁻¹ • (((2 * π) ^ d : ℂ) • f) = f
        rw [smul_smul, inv_mul_cancel₀ h2pi, one_smul]
      continuous_toFun := (((2 * π) ^ d : ℂ)⁻¹ •
        ContinuousLinearMap.id ℂ 𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ)).continuous
      continuous_invFun := by fun_prop }
  ((((mkCLE (wignerShear Eucl)).trans F_cle).trans (mkCLE (freqScaleCLE Eucl Eucl))).trans
    (mkCLE (phaseCoordCLE d))).trans S_cle

/-- The cross-Wigner Schwartz function `W(φ, ψ) ∈ 𝓢(ℝ^{2d}, ℂ)` of `φ, ψ ∈ 𝓢(ℝ^d, ℂ)`, given at
`(u, ξ) = phaseCoordCLE d z` by
`(2π)^{-d} ∫ φ(u + v / 2) * star (ψ(u - v / 2)) * exp(-i ⟪v, ξ⟫_ℝ) dv`. -/
@[no_expose]
def wignerSchwartz (φ ψ : 𝓢(Eucl, ℂ)) : 𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) :=
  ((2 * π) ^ d : ℂ)⁻¹ •
    compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d)
      (compCLMOfContinuousLinearEquiv ℂ (freqScaleCLE Eucl Eucl)
        (partialFourierSndCLM Eucl Eucl ℂ
          (compCLMOfContinuousLinearEquiv ℂ (wignerShear Eucl)
            (prodMul φ (conjCLE Eucl ψ)))))

private theorem wignerSchwartz_eq_wignerLiftCLE (φ ψ : 𝓢(Eucl, ℂ)) :
    wignerSchwartz φ ψ = wignerLiftCLE (prodMul φ (conjCLE Eucl ψ)) := by
  ext z; rw [wignerSchwartz, wignerLiftCLE]; rfl

private theorem wignerSchwartz_phaseCoordCLE_symm_slice (φ ψ : 𝓢(Eucl, ℂ)) (u ξ : Eucl) :
    wignerSchwartz φ ψ ((phaseCoordCLE d).symm (u, ξ)) =
      ((2 * π) ^ d : ℂ)⁻¹ *
        (𝓕 (sliceRightCLM ℂ u
          (compCLMOfContinuousLinearEquiv ℂ (wignerShear Eucl)
            (prodMul φ (conjCLE Eucl ψ)))) : 𝓢(Eucl, ℂ)) ((2 * π)⁻¹ • ξ) := by
  let H := compCLMOfContinuousLinearEquiv ℂ (wignerShear Eucl) (prodMul φ (conjCLE Eucl ψ))
  rw [wignerSchwartz, smul_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply, compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, partialFourierSndCLM_apply]
  change ((2 * π) ^ d : ℂ)⁻¹ * 𝓕 (fun v ↦ H (u, v)) ((2 * π)⁻¹ • ξ) = _
  rw [← coe_sliceRightCLM (𝕜 := ℂ) u H, ← fourier_coe]

/-- Fourier-slice representation of `wignerSchwartz φ ψ ((phaseCoordCLE d).symm (u, ξ))`. -/
theorem wignerSchwartz_phaseCoordCLE_symm (φ ψ : 𝓢(Eucl, ℂ)) (u ξ : Eucl) :
    wignerSchwartz φ ψ ((phaseCoordCLE d).symm (u, ξ)) =
      ((2 * π) ^ d : ℂ)⁻¹ *
        𝓕 (fun v : Eucl ↦ φ (u + (2 : ℝ)⁻¹ • v) * star (ψ (u - (2 : ℝ)⁻¹ • v)))
          ((2 * π)⁻¹ • ξ) := by
  rw [wignerSchwartz_phaseCoordCLE_symm_slice, fourier_coe]
  congr 1
  have hfn : ⇑(sliceRightCLM ℂ u (compCLMOfContinuousLinearEquiv ℂ (wignerShear Eucl)
      (prodMul φ (conjCLE Eucl ψ)))) =
      fun v : Eucl ↦ φ (u + (2 : ℝ)⁻¹ • v) * star (ψ (u - (2 : ℝ)⁻¹ • v)) := by
    funext v; simp [sliceRightCLM_apply, compCLMOfContinuousLinearEquiv_apply, prodMul_apply]
  rw [hfn]

/-- Integral formula for `SchwartzMap.wignerSchwartz φ ψ z` in phase-space coordinates
`phaseCoordCLE d z = (u, ξ)`. -/
@[grind =]
theorem wignerSchwartz_apply (φ ψ : 𝓢(Eucl, ℂ)) (z : EuclideanSpace ℝ (Fin (2 * d))) :
    wignerSchwartz φ ψ z =
      ((2 * π) ^ d : ℂ)⁻¹ *
        ∫ v : Eucl, φ ((phaseCoordCLE d z).1 + (2 : ℝ)⁻¹ • v) *
          star (ψ ((phaseCoordCLE d z).1 - (2 : ℝ)⁻¹ • v)) *
          Complex.exp (-Complex.I * (⟪v, (phaseCoordCLE d z).2⟫_ℝ : ℂ)) := by
  rw [wignerSchwartz, smul_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, partialFourierSndCLM_apply]
  simp only [freqScaleCLE, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Real.fourier_eq', smul_eq_mul, compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, wignerShear_apply, prodMul_apply, conjCLE_apply]
  congr 1; refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only; rw [real_inner_smul_right]; push_cast
  have hphase : (-2 * π * ((2 * π : ℂ)⁻¹ * (⟪v, (phaseCoordCLE d z).2⟫_ℝ : ℂ))) * Complex.I =
      -Complex.I * (⟪v, (phaseCoordCLE d z).2⟫_ℝ : ℂ) := by
    have h2pi : (2 * π : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
    field_simp [h2pi]
  rw [hphase]; ring

/-- Additivity of `SchwartzMap.wignerSchwartz` in the first (linear) argument. -/
@[simp, grind =]
theorem wignerSchwartz_add_left (φ₁ φ₂ ψ : 𝓢(Eucl, ℂ)) :
    wignerSchwartz (φ₁ + φ₂) ψ = wignerSchwartz φ₁ ψ + wignerSchwartz φ₂ ψ := by
  have h : prodMul (φ₁ + φ₂) (conjCLE Eucl ψ) =
      prodMul φ₁ (conjCLE Eucl ψ) + prodMul φ₂ (conjCLE Eucl ψ) := by ext p; simp [add_mul]
  rw [wignerSchwartz_eq_wignerLiftCLE, wignerSchwartz_eq_wignerLiftCLE,
    wignerSchwartz_eq_wignerLiftCLE, h, map_add]

/-- Complex homogeneity of `SchwartzMap.wignerSchwartz` in the first (linear) argument. -/
@[simp, grind =]
theorem wignerSchwartz_smul_left (c : ℂ) (φ ψ : 𝓢(Eucl, ℂ)) :
    wignerSchwartz (c • φ) ψ = c • wignerSchwartz φ ψ := by
  have h : prodMul (c • φ) (conjCLE Eucl ψ) = c • prodMul φ (conjCLE Eucl ψ) := by
    ext p; simp [mul_assoc]
  rw [wignerSchwartz_eq_wignerLiftCLE, wignerSchwartz_eq_wignerLiftCLE, h, map_smul]

/-- `SchwartzMap.wignerSchwartz` vanishes when its first argument is zero. -/
@[simp, grind =]
theorem wignerSchwartz_zero_left (ψ : 𝓢(Eucl, ℂ)) : wignerSchwartz 0 ψ = 0 := by
  simpa using wignerSchwartz_smul_left 0 0 ψ

/-- Negation in the first argument of `SchwartzMap.wignerSchwartz`. -/
@[simp, grind =]
theorem wignerSchwartz_neg_left (φ ψ : 𝓢(Eucl, ℂ)) :
    wignerSchwartz (-φ) ψ = -wignerSchwartz φ ψ := by
  simpa using wignerSchwartz_smul_left (-1 : ℂ) φ ψ

/-- Subtraction in the first argument of `SchwartzMap.wignerSchwartz`. -/
@[simp, grind =]
theorem wignerSchwartz_sub_left (φ₁ φ₂ ψ : 𝓢(Eucl, ℂ)) :
    wignerSchwartz (φ₁ - φ₂) ψ = wignerSchwartz φ₁ ψ - wignerSchwartz φ₂ ψ := by
  rw [sub_eq_add_neg, wignerSchwartz_add_left, wignerSchwartz_neg_left, ← sub_eq_add_neg]

/-- Additivity of `SchwartzMap.wignerSchwartz` in the second (conjugate-linear) argument. -/
@[simp, grind =]
theorem wignerSchwartz_add_right (φ ψ₁ ψ₂ : 𝓢(Eucl, ℂ)) :
    wignerSchwartz φ (ψ₁ + ψ₂) = wignerSchwartz φ ψ₁ + wignerSchwartz φ ψ₂ := by
  have h : prodMul φ (conjCLE Eucl (ψ₁ + ψ₂)) =
      prodMul φ (conjCLE Eucl ψ₁) + prodMul φ (conjCLE Eucl ψ₂) := by ext p; simp [mul_add]
  rw [wignerSchwartz_eq_wignerLiftCLE, wignerSchwartz_eq_wignerLiftCLE,
    wignerSchwartz_eq_wignerLiftCLE, h, map_add]

/-- Conjugate-linear homogeneity of `SchwartzMap.wignerSchwartz` in the second argument. -/
@[simp, grind =]
theorem wignerSchwartz_smul_right (φ : 𝓢(Eucl, ℂ)) (c : ℂ) (ψ : 𝓢(Eucl, ℂ)) :
    wignerSchwartz φ (c • ψ) = star c • wignerSchwartz φ ψ := by
  have h : prodMul φ (conjCLE Eucl (c • ψ)) = star c • prodMul φ (conjCLE Eucl ψ) := by
    ext p; simp [mul_left_comm]
  rw [wignerSchwartz_eq_wignerLiftCLE, wignerSchwartz_eq_wignerLiftCLE, h, map_smul]

/-- `SchwartzMap.wignerSchwartz` vanishes when its second argument is zero. -/
@[simp, grind =]
theorem wignerSchwartz_zero_right (φ : 𝓢(Eucl, ℂ)) : wignerSchwartz φ 0 = 0 := by
  simpa using wignerSchwartz_smul_right φ 0 0

/-- Negation in the second argument of `SchwartzMap.wignerSchwartz`. -/
@[simp, grind =]
theorem wignerSchwartz_neg_right (φ ψ : 𝓢(Eucl, ℂ)) :
    wignerSchwartz φ (-ψ) = -wignerSchwartz φ ψ := by
  simpa using wignerSchwartz_smul_right φ (-1 : ℂ) ψ

/-- Subtraction in the second argument of `SchwartzMap.wignerSchwartz`. -/
@[simp, grind =]
theorem wignerSchwartz_sub_right (φ ψ₁ ψ₂ : 𝓢(Eucl, ℂ)) :
    wignerSchwartz φ (ψ₁ - ψ₂) = wignerSchwartz φ ψ₁ - wignerSchwartz φ ψ₂ := by
  rw [sub_eq_add_neg, wignerSchwartz_add_right, wignerSchwartz_neg_right, ← sub_eq_add_neg]

/-- Joint Schwartz seminorm bound for `SchwartzMap.wignerSchwartz`. -/
theorem exists_seminorm_wignerSchwartz_le (d k m : ℕ) :
    ∃ (s₁ s₂ : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        SchwartzMap.seminorm ℂ k m (wignerSchwartz φ ψ) ≤
          C * (s₁.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ *
            (s₂.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) ψ := by
  let L := (wignerLiftCLE (d := d)).toContinuousLinearMap
  obtain ⟨s, D, -, hs⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ℂ)
    ((SchwartzMap.seminorm ℂ k m).comp L.toLinearMap)
    (((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin (2 * d))) ℂ).continuous_seminorm
      (k, m)).comp L.continuous)
  let N : ℕ := s.sup fun p ↦ max p.1 p.2
  let s₀ : Finset (ℕ × ℕ) := Finset.Iic (N, N)
  refine ⟨s₀, s₀, (D : ℝ) * (2 * (2 : ℝ) ^ N), by positivity, fun φ ψ ↦ ?_⟩
  let pf := s₀.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
  have hmem : ∀ {a b : ℕ}, a ≤ N → b ≤ N → (a, b) ∈ s₀ := fun ha hb ↦
    Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨ha, hb⟩)
  have hsup : (s.sup (schwartzSeminormFamily ℂ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ℂ))
      (prodMul φ (conjCLE (EuclideanSpace ℝ (Fin d)) ψ)) ≤
      (2 * (2 : ℝ) ^ N) * (pf φ * pf ψ) := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun ⟨k', r'⟩ hp ↦ ?_
    have hk' : k' ≤ N :=
      (le_max_left k' r').trans (Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp)
    have hr' : r' ≤ N :=
      (le_max_right k' r').trans (Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp)
    refine (seminorm_prodMul_le φ (conjCLE (EuclideanSpace ℝ (Fin d)) ψ) k' r').trans ?_
    calc ∑ i ∈ Finset.range (r' + 1), (r'.choose i : ℝ) *
          (SchwartzMap.seminorm ℂ k' i φ *
              SchwartzMap.seminorm ℂ 0 (r' - i) (conjCLE (EuclideanSpace ℝ (Fin d)) ψ) +
            SchwartzMap.seminorm ℂ 0 i φ *
              SchwartzMap.seminorm ℂ k' (r' - i) (conjCLE (EuclideanSpace ℝ (Fin d)) ψ))
        ≤ ∑ i ∈ Finset.range (r' + 1), (r'.choose i : ℝ) * (pf φ * pf ψ + pf φ * pf ψ) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hiN : i ≤ N := (Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans hr'
          have hriN : r' - i ≤ N := (Nat.sub_le r' i).trans hr'
          have hf1 : SchwartzMap.seminorm ℂ k' i φ ≤ pf φ := by
            simpa only [schwartzSeminormFamily_apply] using
              (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) (hmem hk' hiN)) φ
          have hf2 : SchwartzMap.seminorm ℂ 0 i φ ≤ pf φ := by
            simpa only [schwartzSeminormFamily_apply] using
              (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) (hmem (Nat.zero_le N) hiN)) φ
          have hg1 : SchwartzMap.seminorm ℂ 0 (r' - i) (conjCLE _ ψ) ≤ pf ψ :=
            (seminorm_conjCLE_le' ψ 0 (r' - i)).trans
              ((Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) (hmem (Nat.zero_le N) hriN)) ψ)
          have hg2 : SchwartzMap.seminorm ℂ k' (r' - i) (conjCLE _ ψ) ≤ pf ψ :=
            (seminorm_conjCLE_le' ψ k' (r' - i)).trans
              ((Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) (hmem hk' hriN)) ψ)
          gcongr
      _ = ((2 : ℝ) ^ r') * (2 * (pf φ * pf ψ)) := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
      _ ≤ ((2 : ℝ) ^ N) * (2 * (pf φ * pf ψ)) := by gcongr; norm_num
      _ = (2 * (2 : ℝ) ^ N) * (pf φ * pf ψ) := by ring
  rw [wignerSchwartz_eq_wignerLiftCLE]
  exact ((hs (prodMul φ (conjCLE (EuclideanSpace ℝ (Fin d)) ψ))).trans
    (mul_le_mul_of_nonneg_left hsup D.coe_nonneg)).trans_eq (by ring)

/-- Joint continuity of `SchwartzMap.wignerSchwartz` in the Schwartz topology. -/
@[fun_prop]
theorem continuous_wignerSchwartz :
    Continuous fun p : 𝓢(Eucl, ℂ) × 𝓢(Eucl, ℂ) ↦ wignerSchwartz p.1 p.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨φ₀, ψ₀⟩; rw [ContinuousAt]
  rw [(schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin (2 * d))) ℂ).tendsto_nhds]
  rintro ⟨k, m⟩ ε hε
  obtain ⟨s₁, s₂, C, _, hbound⟩ := exists_seminorm_wignerSchwartz_le d k m
  let p := s₁.sup (schwartzSeminormFamily ℂ Eucl ℂ)
  let q := s₂.sup (schwartzSeminormFamily ℂ Eucl ℂ)
  have hp : Continuous p := (schwartz_withSeminorms ℂ Eucl ℂ).continuous_finsetSup_seminorm s₁
  have hq : Continuous q := (schwartz_withSeminorms ℂ Eucl ℂ).continuous_finsetSup_seminorm s₂
  have hrhs : Continuous fun z : 𝓢(Eucl, ℂ) × 𝓢(Eucl, ℂ) ↦
      C * p (z.1 - φ₀) * q (z.2 - ψ₀) + C * p (z.1 - φ₀) * q ψ₀ +
        C * p φ₀ * q (z.2 - ψ₀) := by fun_prop
  have h0 : C * p (φ₀ - φ₀) * q (ψ₀ - ψ₀) + C * p (φ₀ - φ₀) * q ψ₀ +
      C * p φ₀ * q (ψ₀ - ψ₀) < ε := by simpa using hε
  filter_upwards [hrhs.tendsto (φ₀, ψ₀) (Iio_mem_nhds h0)] with z hz
  have hdecomp : wignerSchwartz z.1 z.2 - wignerSchwartz φ₀ ψ₀ =
      wignerSchwartz (z.1 - φ₀) (z.2 - ψ₀) + wignerSchwartz (z.1 - φ₀) ψ₀ +
        wignerSchwartz φ₀ (z.2 - ψ₀) := by simp
  simp only [schwartzSeminormFamily_apply]; rw [hdecomp]
  calc SchwartzMap.seminorm ℂ k m (wignerSchwartz (z.1 - φ₀) (z.2 - ψ₀) +
        wignerSchwartz (z.1 - φ₀) ψ₀ + wignerSchwartz φ₀ (z.2 - ψ₀))
      ≤ SchwartzMap.seminorm ℂ k m (wignerSchwartz (z.1 - φ₀) (z.2 - ψ₀)) +
          SchwartzMap.seminorm ℂ k m (wignerSchwartz (z.1 - φ₀) ψ₀) +
          SchwartzMap.seminorm ℂ k m (wignerSchwartz φ₀ (z.2 - ψ₀)) := by
        grw [map_add_le_add, map_add_le_add]
    _ ≤ C * p (z.1 - φ₀) * q (z.2 - ψ₀) + C * p (z.1 - φ₀) * q ψ₀ +
          C * p φ₀ * q (z.2 - ψ₀) := by gcongr <;> exact hbound _ _
    _ < ε := hz

/-- Continuous linear maps out of `𝓢(ℝ^{2d}, ℂ)` into a Hausdorff topological vector space are
uniquely determined by their values on all cross-Wigner functions `wignerSchwartz φ ψ`. -/
theorem continuousLinearMap_ext_wignerSchwartz {G : Type*}
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G] [T2Space G]
    {L₁ L₂ : 𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) →L[ℂ] G}
    (h : ∀ φ ψ : 𝓢(Eucl, ℂ), L₁ (wignerSchwartz φ ψ) = L₂ (wignerSchwartz φ ψ)) :
    L₁ = L₂ := by
  let M : 𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) :=
    (wignerLiftCLE (d := d)).toContinuousLinearMap.comp
      (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d).symm)
  have hM_tmul (φ η : 𝓢(Eucl, ℂ)) :
      M (phaseTensorMul φ η) = wignerSchwartz φ (conjCLE Eucl η) := by
    have h1 : compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d).symm (phaseTensorMul φ η) =
        prodMul φ (conjCLE Eucl (conjCLE Eucl η)) := by
      ext ⟨u, ξ⟩
      rw [compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, phaseTensorMul_apply,
        ContinuousLinearEquiv.apply_symm_apply, prodMul_apply, conjCLE_conjCLE]
    change wignerLiftCLE (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d).symm
      (phaseTensorMul φ η)) = _
    rw [h1, ← wignerSchwartz_eq_wignerLiftCLE]
  have hcomp : L₁.comp M = L₂.comp M :=
    PhaseSpace.ContSesqForm.liftTensor_unique fun φ η ↦ by
      simp only [ContinuousLinearMap.comp_apply, hM_tmul]; exact h φ (conjCLE Eucl η)
  refine ContinuousLinearMap.ext fun Φ ↦ ?_
  let Ψ := compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d) ((wignerLiftCLE (d := d)).symm Φ)
  have hMΨ : M Ψ = Φ := by
    change wignerLiftCLE (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d).symm Ψ) = Φ
    have hsub : compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d).symm Ψ =
        (wignerLiftCLE (d := d)).symm Φ := by
      ext p
      dsimp only [Ψ]
      rw [compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    rw [hsub, ContinuousLinearEquiv.apply_symm_apply]
  simpa only [ContinuousLinearMap.comp_apply, hMΨ] using DFunLike.congr_fun hcomp Ψ

/-- Complex conjugation swaps the two arguments of `SchwartzMap.wignerSchwartz`. -/
@[simp, grind =]
theorem conjCLE_wignerSchwartz (φ ψ : 𝓢(Eucl, ℂ)) :
    conjCLE (EuclideanSpace ℝ (Fin (2 * d))) (wignerSchwartz φ ψ) = wignerSchwartz ψ φ := by
  ext z
  rw [conjCLE_apply, wignerSchwartz_apply, wignerSchwartz_apply, star_mul, star_inv₀, star_pow]
  have h2pi_star : star (2 * π : ℂ) = (2 * π : ℂ) := by simp
  rw [h2pi_star, mul_comm _ (((2 * π) ^ d : ℂ)⁻¹)]; congr 1
  let F_v : Eucl → ℂ := fun v ↦ φ ((phaseCoordCLE d z).1 + (2 : ℝ)⁻¹ • v) *
    star (ψ ((phaseCoordCLE d z).1 - (2 : ℝ)⁻¹ • v)) *
    Complex.exp (-Complex.I * (⟪v, (phaseCoordCLE d z).2⟫_ℝ : ℂ))
  change Complex.conjLIE (∫ v : Eucl, F_v v) = _
  have hconj : Complex.conjLIE (∫ v : Eucl, F_v v) = ∫ v : Eucl, Complex.conjLIE (F_v v) :=
    (Complex.conjLIE.toLinearIsometry.integral_comp_comm F_v).symm
  have hneg := integral_neg_eq_self (fun v : Eucl ↦ Complex.conjLIE (F_v v)) (volume : Measure Eucl)
  rw [hconj, ← hneg]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only [F_v]
  simp only [Complex.conjLIE_apply, Complex.star_def, ← Complex.exp_conj, map_mul,
    starRingEnd_self_apply, Complex.conj_I, neg_neg, smul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg, inner_neg_left, Complex.ofReal_neg, Complex.conj_ofReal, mul_neg, neg_mul]
  ring

private theorem inner_toLp_complex_eq_integral (f g : 𝓢(Eucl, ℂ)) :
    ⟪f.toLp 2 volume, g.toLp 2 volume⟫_ℂ = ∫ x : Eucl, star (f x) * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  rw [hf, hg, RCLike.inner_apply', Complex.star_def]

private theorem integrable_prod_of_schwartz (G : 𝓢(Eucl × Eucl, ℂ)) :
    Integrable G (volume.prod volume) := by
  have h1 : Integrable (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d) G) volume :=
    (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d) G).integrable
  have h2 := ((measurePreserving_phaseCoordCLE_symm d).integrable_comp_emb
    (phaseCoordCLE d).symm.toHomeomorph.measurableEmbedding).mpr h1
  refine h2.congr (.of_forall fun p ↦ ?_)
  rw [Function.comp_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem integral_comp_inv_two_pi (F : Eucl → ℂ) :
    ((2 * π) ^ d : ℂ)⁻¹ * ∫ ξ : Eucl, F ((2 * π)⁻¹ • ξ) = ∫ ζ : Eucl, F ζ := by
  have hcov := Measure.integral_comp_smul (E := Eucl) (μ := volume) F (2 * π)⁻¹
  have hdim : finrank ℝ Eucl = d := by simp
  have hpos : 0 < (2 * π)⁻¹ := inv_pos.mpr two_pi_pos
  rw [hdim, abs_inv, abs_of_pos (pow_pos hpos d), inv_pow, inv_inv, ← Complex.coe_smul,
    smul_eq_mul] at hcov
  have h2pi : ((2 : ℂ) * π) ^ d ≠ 0 :=
    pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
  rw [hcov]; push_cast; rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]

/-- Integrating `wignerSchwartz φ ψ` over phase space recovers the `L²` inner product `⟪ψ, φ⟫`. -/
@[simp, grind =]
theorem integral_wignerSchwartz (φ ψ : 𝓢(Eucl, ℂ)) :
    ∫ z, wignerSchwartz φ ψ z = ⟪ψ.toLp 2 volume, φ.toLp 2 volume⟫_ℂ := by
  let H : 𝓢(Eucl × Eucl, ℂ) :=
    compCLMOfContinuousLinearEquiv ℂ (wignerShear Eucl) (prodMul φ (conjCLE Eucl ψ))
  have hint_prod : Integrable (fun p : Eucl × Eucl ↦
      wignerSchwartz φ ψ ((phaseCoordCLE d).symm p)) (volume.prod volume) :=
    integrable_prod_of_schwartz (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d).symm
      (wignerSchwartz φ ψ))
  have hpull := (measurePreserving_phaseCoordCLE_symm d).integral_comp
    (phaseCoordCLE d).symm.toHomeomorph.measurableEmbedding (wignerSchwartz φ ψ)
  rw [← hpull, integral_prod _ hint_prod]
  have hslice_int (u : Eucl) :
      ∫ ξ : Eucl, wignerSchwartz φ ψ ((phaseCoordCLE d).symm (u, ξ)) = φ u * star (ψ u) := by
    simp_rw [wignerSchwartz_phaseCoordCLE_symm_slice]
    let g_u : 𝓢(Eucl, ℂ) := sliceRightCLM ℂ u H
    change ∫ ξ : Eucl, ((2 * π) ^ d : ℂ)⁻¹ * (𝓕 g_u : 𝓢(Eucl, ℂ)) ((2 * π)⁻¹ • ξ) = _
    rw [integral_const_mul, integral_comp_inv_two_pi]
    have hinv0 : ∫ ζ : Eucl, (𝓕 g_u : 𝓢(Eucl, ℂ)) ζ = (𝓕⁻ (𝓕 g_u : 𝓢(Eucl, ℂ)) : 𝓢(Eucl, ℂ)) 0 := by
      rw [fourierInv_coe, Real.fourierInv_eq]; simp
    rw [hinv0, fourierInv_fourier_eq]
    simp [g_u, H, sliceRightCLM_apply, compCLMOfContinuousLinearEquiv_apply, prodMul_apply]
  simp_rw [hslice_int, inner_toLp_complex_eq_integral, mul_comm (star _)]

private theorem integral_comp_wignerShear {G : Eucl × Eucl → ℂ}
    (hG_shear : Integrable (fun p : Eucl × Eucl ↦ G (wignerShear Eucl p)) (volume.prod volume))
    (hG_mid : Integrable (fun p : Eucl × Eucl ↦ G (p.1, p.1 - p.2)) (volume.prod volume)) :
    ∫ u : Eucl, ∫ v : Eucl, G (wignerShear Eucl (u, v)) = ∫ x : Eucl, ∫ y : Eucl, G (x, y) := by
  rw [← integral_prod _ hG_shear, integral_prod_symm _ hG_shear]
  have hstep1 (v : Eucl) : ∫ u : Eucl, G (wignerShear Eucl (u, v)) = ∫ x : Eucl, G (x, x - v) := by
    have htr := integral_add_right_eq_self (μ := (volume : Measure Eucl))
      (fun x : Eucl ↦ G (x, x - v)) ((2 : ℝ)⁻¹ • v)
    refine (integral_congr_ae (.of_forall fun u ↦ ?_)).trans htr
    dsimp only [wignerShear_apply]
    have hsub : u + (2 : ℝ)⁻¹ • v - v = u - (2 : ℝ)⁻¹ • v := by module
    rw [hsub]
  simp_rw [hstep1]
  rw [← integral_prod_symm _ hG_mid, integral_prod _ hG_mid]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact integral_sub_left_eq_self (fun y : Eucl ↦ G (x, y)) (volume : Measure Eucl) x

/-- **Moyal Wigner orthogonality**: the `L²(ℝ^{2d})` inner product of two cross-Wigner functions
equals `(2π)^{-d} ⟪h, φ⟫_{L²} ⟪ψ, g⟫_{L²}`. -/
theorem integral_conj_mul_wignerSchwartz (h g φ ψ : 𝓢(Eucl, ℂ)) :
    ∫ z, star (wignerSchwartz h g z) * wignerSchwartz φ ψ z =
      ((2 * π) ^ d : ℂ)⁻¹ * ⟪h.toLp 2 volume, φ.toLp 2 volume⟫_ℂ *
        ⟪ψ.toLp 2 volume, g.toLp 2 volume⟫_ℂ := by
  let mulBilin : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let W_prod : 𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ) :=
    pairing mulBilin (conjCLE _ (wignerSchwartz h g)) (wignerSchwartz φ ψ)
  have hint_prod : Integrable (fun p : Eucl × Eucl ↦
      star (wignerSchwartz h g ((phaseCoordCLE d).symm p)) *
        wignerSchwartz φ ψ ((phaseCoordCLE d).symm p)) (volume.prod volume) :=
    integrable_prod_of_schwartz (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE d).symm W_prod)
  have hpull := (measurePreserving_phaseCoordCLE_symm d).integral_comp
    (phaseCoordCLE d).symm.toHomeomorph.measurableEmbedding
    (fun z ↦ star (wignerSchwartz h g z) * wignerSchwartz φ ψ z)
  rw [← hpull, integral_prod _ hint_prod]
  let H₁ : 𝓢(Eucl × Eucl, ℂ) :=
    compCLMOfContinuousLinearEquiv ℂ (wignerShear Eucl) (prodMul h (conjCLE Eucl g))
  let H₂ : 𝓢(Eucl × Eucl, ℂ) :=
    compCLMOfContinuousLinearEquiv ℂ (wignerShear Eucl) (prodMul φ (conjCLE Eucl ψ))
  have hxi (u : Eucl) :
      ∫ ξ : Eucl, star (wignerSchwartz h g ((phaseCoordCLE d).symm (u, ξ))) *
          wignerSchwartz φ ψ ((phaseCoordCLE d).symm (u, ξ)) =
        ((2 * π) ^ d : ℂ)⁻¹ * ∫ v : Eucl, star (H₁ (u, v)) * H₂ (u, v) := by
    simp_rw [wignerSchwartz_phaseCoordCLE_symm_slice]
    let F₁ : 𝓢(Eucl, ℂ) := sliceRightCLM ℂ u H₁
    let F₂ : 𝓢(Eucl, ℂ) := sliceRightCLM ℂ u H₂
    have hrew (ξ : Eucl) :
        star (((2 * π) ^ d : ℂ)⁻¹ * (𝓕 F₁ : 𝓢(Eucl, ℂ)) ((2 * π)⁻¹ • ξ)) *
            (((2 * π) ^ d : ℂ)⁻¹ * (𝓕 F₂ : 𝓢(Eucl, ℂ)) ((2 * π)⁻¹ • ξ)) =
          ((2 * π) ^ d : ℂ)⁻¹ * (((2 * π) ^ d : ℂ)⁻¹ *
            ⟪(𝓕 F₁ : 𝓢(Eucl, ℂ)) ((2 * π)⁻¹ • ξ), (𝓕 F₂ : 𝓢(Eucl, ℂ)) ((2 * π)⁻¹ • ξ)⟫_ℂ) := by
      rw [star_mul, star_inv₀, star_pow, show star (2 * π : ℂ) = (2 * π : ℂ) by simp,
        RCLike.inner_apply', Complex.star_def]
      ring
    change ∫ ξ : Eucl,
        star (((2 * π) ^ d : ℂ)⁻¹ * (𝓕 F₁ : 𝓢(Eucl, ℂ)) ((2 * π)⁻¹ • ξ)) *
          (((2 * π) ^ d : ℂ)⁻¹ * (𝓕 F₂ : 𝓢(Eucl, ℂ)) ((2 * π)⁻¹ • ξ)) = _
    simp_rw [hrew]
    rw [integral_const_mul, integral_const_mul,
      integral_comp_inv_two_pi (fun ζ ↦ ⟪(𝓕 F₁ : 𝓢(Eucl, ℂ)) ζ, (𝓕 F₂ : 𝓢(Eucl, ℂ)) ζ⟫_ℂ),
      integral_inner_fourier_fourier]
    congr 1; refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only [F₁, F₂]
    rw [sliceRightCLM_apply, sliceRightCLM_apply, RCLike.inner_apply', Complex.star_def]
  simp_rw [hxi, integral_const_mul]
  let G_sch : 𝓢(Eucl × Eucl, ℂ) :=
    prodMul (pairing mulBilin (conjCLE Eucl h) φ) (pairing mulBilin g (conjCLE Eucl ψ))
  have hHG (u v : Eucl) : star (H₁ (u, v)) * H₂ (u, v) = G_sch (wignerShear Eucl (u, v)) := by
    simp only [H₁, H₂, G_sch, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      prodMul_apply, pairing_apply, mulBilin, ContinuousLinearMap.mul_apply', conjCLE_apply,
      star_mul, star_star]
    ring
  simp_rw [hHG]
  let midCLE : (Eucl × Eucl) ≃L[ℝ] (Eucl × Eucl) :=
    { toFun := fun p ↦ (p.1, p.1 - p.2), invFun := fun q ↦ (q.1, q.1 - q.2)
      map_add' := fun _ _ ↦ Prod.ext rfl (by dsimp only [Prod.fst_add, Prod.snd_add]; abel)
      map_smul' := fun _ _ ↦ Prod.ext rfl (by
        dsimp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]; rw [smul_sub])
      left_inv := fun p ↦ Prod.ext rfl (sub_sub_cancel p.1 p.2)
      right_inv := fun q ↦ Prod.ext rfl (sub_sub_cancel q.1 q.2)
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hG_shear : Integrable (fun p : Eucl × Eucl ↦ G_sch (wignerShear Eucl p))
      (volume.prod volume) :=
    integrable_prod_of_schwartz (compCLMOfContinuousLinearEquiv ℂ (wignerShear Eucl) G_sch)
  have hG_mid : Integrable (fun p : Eucl × Eucl ↦ G_sch (p.1, p.1 - p.2))
      (volume.prod volume) :=
    integrable_prod_of_schwartz (compCLMOfContinuousLinearEquiv ℂ midCLE G_sch)
  rw [integral_comp_wignerShear hG_shear hG_mid]
  have hfact : ∫ x : Eucl, ∫ y : Eucl, G_sch (x, y) =
      (∫ x : Eucl, star (h x) * φ x) * ∫ y : Eucl, star (ψ y) * g y := by
    simp only [G_sch, prodMul_apply, pairing_apply, mulBilin, ContinuousLinearMap.mul_apply',
      conjCLE_apply, mul_comm (g _), integral_const_mul, integral_mul_const]
  rw [hfact, inner_toLp_complex_eq_integral, inner_toLp_complex_eq_integral, mul_assoc]

/-- Weyl shift covariance of the cross-Wigner function:
`wignerSchwartz (weylOpCLE (-z) φ) (weylOpCLE (-z) ψ) =`
`compSubConstCLM ℂ ((phaseCoordCLE d).symm z) (wignerSchwartz φ ψ)`. -/
@[simp, grind =]
theorem wignerSchwartz_weylOpCLE_neg (z : Eucl × Eucl) (φ ψ : 𝓢(Eucl, ℂ)) :
    wignerSchwartz (weylOpCLE (-z) φ) (weylOpCLE (-z) ψ) =
      compSubConstCLM ℂ ((phaseCoordCLE d).symm z) (wignerSchwartz φ ψ) := by
  ext w
  rw [compSubConstCLM_apply, wignerSchwartz_apply, wignerSchwartz_apply]
  have hcoord : phaseCoordCLE d (w - (phaseCoordCLE d).symm z) = phaseCoordCLE d w - z := by
    rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
  rw [hcoord]; congr 1
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only
  rw [weylOpCLE_apply, weylOpCLE_apply, weylOpFun_apply, weylOpFun_apply]
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, star_mul,
    Complex.star_def, ← Complex.exp_conj]
  have hy1 : (phaseCoordCLE d w).1 + (2 : ℝ)⁻¹ • v + -z.1 =
      (phaseCoordCLE d w).1 - z.1 + (2 : ℝ)⁻¹ • v := by abel
  have hy2 : (phaseCoordCLE d w).1 - (2 : ℝ)⁻¹ • v + -z.1 =
      (phaseCoordCLE d w).1 - z.1 - (2 : ℝ)⁻¹ • v := by abel
  rw [hy1, hy2]
  have hexp_conj (r : ℝ) : (starRingEnd ℂ) (-Complex.I * (r : ℂ)) = Complex.I * (r : ℂ) := by
    simp
  rw [hexp_conj]
  set A := φ ((phaseCoordCLE d w).1 - z.1 + (2 : ℝ)⁻¹ • v)
  set B := (starRingEnd ℂ) (ψ ((phaseCoordCLE d w).1 - z.1 - (2 : ℝ)⁻¹ • v))
  set E₁ := Complex.exp (-Complex.I * ((⟪(phaseCoordCLE d w).1 + (2 : ℝ)⁻¹ • v, -z.2⟫_ℝ +
    (2 : ℝ)⁻¹ * ⟪-z.1, -z.2⟫_ℝ : ℝ) : ℂ))
  set E₂ := Complex.exp (Complex.I * ((⟪(phaseCoordCLE d w).1 - (2 : ℝ)⁻¹ • v, -z.2⟫_ℝ +
    (2 : ℝ)⁻¹ * ⟪-z.1, -z.2⟫_ℝ : ℝ) : ℂ))
  set E₃ := Complex.exp (-Complex.I * (⟪v, (phaseCoordCLE d w).2⟫_ℝ : ℂ))
  calc E₁ * A * (B * E₂) * E₃
      = A * B * (E₁ * E₂ * E₃) := by ring
    _ = A * B * Complex.exp (-Complex.I * (⟪v, (phaseCoordCLE d w).2 - z.2⟫_ℝ : ℂ)) := by
        dsimp only [E₁, E₂, E₃]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 2
        simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_neg_left,
          inner_neg_right, real_inner_smul_left]
        push_cast; ring

/-- Phase-space derivative / canonical commutator identity for the cross-Wigner function:
`i (W(φ, σ(w, R) ψ) - W(σ(w, R) φ, ψ)) = -∂_{(phaseCoordCLE d).symm w} W(φ, ψ)`. -/
theorem wignerSchwartz_sympOpCLM_comm (w : Eucl × Eucl) (φ ψ : 𝓢(Eucl, ℂ)) :
    Complex.I • (wignerSchwartz φ (sympOpCLM w ψ) - wignerSchwartz (sympOpCLM w φ) ψ) =
      -∂_{(phaseCoordCLE d).symm w} (wignerSchwartz φ ψ) := by
  ext z
  have hfz : Continuous (fun p : 𝓢(Eucl, ℂ) × 𝓢(Eucl, ℂ) ↦
      TemperedDistribution.delta z (wignerSchwartz p.1 p.2)) :=
    (TemperedDistribution.delta z).continuous.comp continuous_wignerSchwartz
  have hψ_tendsto : Tendsto (fun t : ℝ ↦ weylOpCLE (-(t • w)) ψ) (𝓝[≠] 0) (𝓝 ψ) := by
    have hc : Continuous fun t : ℝ ↦ weylOpCLE (-(t • w)) ψ :=
      (continuous_weylOpCLE_apply ψ).comp (by fun_prop)
    have h0 : weylOpCLE (-((0 : ℝ) • w)) ψ = ψ := by simp
    exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim₁ := (hfz.tendsto (-Complex.I • sympOpCLM w φ, ψ)).comp
    ((tendsto_slope_weylOpCLE_neg w φ).prodMk_nhds hψ_tendsto)
  have hlim₂ := (hfz.tendsto (φ, -Complex.I • sympOpCLM w ψ)).comp
    (tendsto_const_nhds.prodMk_nhds (tendsto_slope_weylOpCLE_neg w ψ))
  have hsum := hlim₁.add hlim₂
  simp only [Function.comp_def, TemperedDistribution.delta_apply] at hsum
  have hlim_lhs : Tendsto (fun t : ℝ ↦
      (t⁻¹ • (wignerSchwartz (weylOpCLE (-(t • w)) φ) (weylOpCLE (-(t • w)) ψ) -
        wignerSchwartz φ ψ)) z) (𝓝[≠] 0)
      (𝓝 ((Complex.I • (wignerSchwartz φ (sympOpCLM w ψ) -
        wignerSchwartz (sympOpCLM w φ) ψ)) z)) := by
    have htarget : wignerSchwartz (-Complex.I • sympOpCLM w φ) ψ z +
        wignerSchwartz φ (-Complex.I • sympOpCLM w ψ) z =
        (Complex.I • (wignerSchwartz φ (sympOpCLM w ψ) -
          wignerSchwartz (sympOpCLM w φ) ψ)) z := by
      rw [wignerSchwartz_smul_left, wignerSchwartz_smul_right]
      simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_smul, smul_sub,
        sub_apply, smul_apply, neg_apply, smul_eq_mul]
      ring
    rw [htarget] at hsum
    refine hsum.congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hpt : wignerSchwartz (t⁻¹ • (weylOpCLE (-(t • w)) φ - φ)) (weylOpCLE (-(t • w)) ψ) +
        wignerSchwartz φ (t⁻¹ • (weylOpCLE (-(t • w)) ψ - ψ)) =
        t⁻¹ • (wignerSchwartz (weylOpCLE (-(t • w)) φ) (weylOpCLE (-(t • w)) ψ) -
          wignerSchwartz φ ψ) := by
      rw [← Complex.coe_smul t⁻¹, ← Complex.coe_smul t⁻¹, ← Complex.coe_smul t⁻¹,
        wignerSchwartz_smul_left, wignerSchwartz_smul_right, Complex.star_def,
        Complex.conj_ofReal, wignerSchwartz_sub_left, wignerSchwartz_sub_right, ← smul_add]
      congr 1; abel
    rw [← add_apply, hpt]
  have hlim_rhs : Tendsto (fun t : ℝ ↦
      (t⁻¹ • (wignerSchwartz (weylOpCLE (-(t • w)) φ) (weylOpCLE (-(t • w)) ψ) -
        wignerSchwartz φ ψ)) z) (𝓝[≠] 0)
      (𝓝 ((-∂_{(phaseCoordCLE d).symm w} (wignerSchwartz φ ψ)) z)) := by
    refine (tendsto_slope_compSubConst_schwartz (wignerSchwartz φ ψ) z
      ((phaseCoordCLE d).symm w)).congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [wignerSchwartz_weylOpCLE_neg, map_smul]
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Non-vacuity witness: the diagonal Wigner function of the ground Hermite state
`hermitePiSchwartz d 0` is nonzero in `𝓢(ℝ^{2d}, ℂ)` for every dimension `d`. -/
theorem wignerSchwartz_hermitePiSchwartz_zero_ne_zero :
    wignerSchwartz (hermitePiSchwartz d 0) (hermitePiSchwartz d 0) ≠ 0 := by
  intro h0
  have hint := integral_wignerSchwartz (hermitePiSchwartz d 0) (hermitePiSchwartz d 0)
  rw [h0] at hint
  have hzero : ∫ z : EuclideanSpace ℝ (Fin (2 * d)),
      (0 : 𝓢(EuclideanSpace ℝ (Fin (2 * d)), ℂ)) z = 0 := by simp
  rw [hzero] at hint
  have h1 : ⟪(hermitePiSchwartz d 0).toLp 2 volume,
      (hermitePiSchwartz d 0).toLp 2 volume⟫_ℂ = 1 := by
    rw [inner_toLp_complex_eq_integral]
    have hconj (x : Eucl) : star (hermitePiSchwartz d 0 x) = hermitePiSchwartz d 0 x := by
      rw [← conjCLE_apply, conjCLE_hermitePiSchwartz]
    simp_rw [hconj]
    have hc := hermiteCoeffCLM_hermitePiSchwartz d 0 0
    rw [hermiteCoeffCLM_apply] at hc
    simpa only [↓reduceIte] using hc
  rw [h1] at hint
  exact zero_ne_one hint

end Dim

end WignerSchwartz

end SchwartzMap
