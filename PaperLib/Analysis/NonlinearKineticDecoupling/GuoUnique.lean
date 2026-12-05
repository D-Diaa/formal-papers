/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoGlobal
public import PaperLib.Analysis.NonlinearKineticDecoupling.VillaniGuoEquiv

/-!
# Preparatory Estimates for Weighted Characteristic $L^1$ Boltzmann Analysis

Provides kernel, characteristic, regularized-entropy, and collision-operator estimates used in
weighted characteristic $L^1$ arguments for periodic Boltzmann solutions:
- Kernel and exponential weight bounds (`abs_maxwellianPerturbation_le_exp_div_four`,
  `exists_symKernel_exp_bound`, and elastic collision symmetries of the symmetrized Grad cutoff
  kernel).
- Characteristic differentiation (`hasDerivWithinAt_charFlow`) and invariance of phase-space
  integrals under the free-transport shift (`integral_torus_vel_shift_eq`).
- Smooth regularizations `phiNeg` and `phiAbs` of the negative part and absolute value, with their
  derivatives (`phiNegDeriv`, `phiAbsDeriv`) and pointwise inequalities.
- Weighted integrability, measurability, and collision-operator bounds
  (`integral_triple_prod_kernel_le`, `aestronglyMeasurable_boltzmannGainOp`,
  `aestronglyMeasurable_boltzmannLossOp`, `boltzmannGainLoss_abs_le_of_exp`).
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section KernelAndWeightBounds

lemma abs_maxwellianPerturbation_le_exp_div_four {d : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} (hM : ∀ x v, |h x v| ≤ M)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    |maxwellianPerturbation h x v| ≤ (1 + max M 0) * Real.exp (-‖v‖ ^ 2 / 4) := by
  have hMnn : 0 ≤ max M 0 := le_max_right _ _
  have hsq_pos : 0 ≤ Real.sqrt (standardMaxwellian d v) := (sqrt_standardMaxwellian_pos v).le
  have hM_le : standardMaxwellian d v ≤ Real.exp (-‖v‖ ^ 2 / 4) := by
    have h1 : standardMaxwellian d v =
        Real.sqrt (standardMaxwellian d v) * Real.sqrt (standardMaxwellian d v) :=
      (Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos v).le).symm
    have h2 : Real.sqrt (standardMaxwellian d v) ≤ Real.exp (-‖v‖ ^ 2 / 4) := by
      rw [sqrt_standardMaxwellian_eq]
      have hpi : (2 * Real.pi) ^ (-(d : ℝ) / 4) ≤ 1 := by
        rw [Real.rpow_le_one_iff_of_pos (by positivity)]
        left
        exact ⟨by nlinarith [Real.two_le_pi], by linarith [Nat.cast_nonneg (α := ℝ) d]⟩
      exact mul_le_of_le_one_left (Real.exp_pos _).le hpi
    calc standardMaxwellian d v
        = Real.sqrt (standardMaxwellian d v) * Real.sqrt (standardMaxwellian d v) := h1
      _ ≤ 1 * Real.exp (-‖v‖ ^ 2 / 4) :=
          mul_le_mul (sqrt_standardMaxwellian_le_one v) h2 hsq_pos zero_le_one
      _ = Real.exp (-‖v‖ ^ 2 / 4) := one_mul _
  have hsqrt_le : Real.sqrt (standardMaxwellian d v) ≤ Real.exp (-‖v‖ ^ 2 / 4) := by
    rw [sqrt_standardMaxwellian_eq]
    have hpi : (2 * Real.pi) ^ (-(d : ℝ) / 4) ≤ 1 := by
      rw [Real.rpow_le_one_iff_of_pos (by positivity)]
      left
      exact ⟨by nlinarith [Real.two_le_pi], by linarith [Nat.cast_nonneg (α := ℝ) d]⟩
    exact mul_le_of_le_one_left (Real.exp_pos _).le hpi
  rw [maxwellianPerturbation_apply]
  calc |standardMaxwellian d v + Real.sqrt (standardMaxwellian d v) * h x v|
      ≤ |standardMaxwellian d v| + |Real.sqrt (standardMaxwellian d v) * h x v| :=
        abs_add_le _ _
    _ = standardMaxwellian d v + Real.sqrt (standardMaxwellian d v) * |h x v| := by
        have hsm_nn : 0 ≤ standardMaxwellian d v :=
          (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
        rw [abs_of_nonneg hsm_nn, abs_mul, abs_of_nonneg hsq_pos]
    _ ≤ Real.exp (-‖v‖ ^ 2 / 4) + Real.exp (-‖v‖ ^ 2 / 4) * max M 0 := by
        gcongr
        exact (hM x v).trans (le_max_left _ _)
    _ = (1 + max M 0) * Real.exp (-‖v‖ ^ 2 / 4) := by ring

lemma gradCutoffKernel_sym_nonneg {d : ℕ} (γ : ℝ) (b : ℝ → ℝ)
    (z u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gradCutoffKernel γ (symCutoffProfile b) z u :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg z) γ) (symCutoffProfile_nonneg b _)

lemma gradCutoffKernel_sym_comm {d : ℕ} (γ : ℝ) (b : ℝ → ℝ)
    (v w u : EuclideanSpace ℝ (Fin d)) :
    gradCutoffKernel γ (symCutoffProfile b) (w - v) u =
      gradCutoffKernel γ (symCutoffProfile b) (v - w) u := by
  simp only [gradCutoffKernel_apply, norm_sub_rev]
  congr 1
  rw [← neg_sub v w, inner_neg_left, neg_div, symCutoffProfile_neg]

lemma gradCutoffKernel_sym_elasticPostVel {d : ℕ} (γ : ℝ) (b : ℝ → ℝ)
    (v vStar uω : EuclideanSpace ℝ (Fin d)) (hω : ‖uω‖ = 1) :
    gradCutoffKernel γ (symCutoffProfile b)
        (elasticPostVel v vStar uω - elasticPostVelStar v vStar uω) uω =
      gradCutoffKernel γ (symCutoffProfile b) (v - vStar) uω := by
  simp only [gradCutoffKernel_apply, norm_elasticPostVel_sub_eq v vStar hω,
    inner_elasticPostVel_sub_eq_neg v vStar hω, neg_div, symCutoffProfile_neg]

lemma gradCutoffKernel_sym_elasticSwapPostVel {d : ℕ} (γ : ℝ) (b : ℝ → ℝ)
    (v vStar uω : EuclideanSpace ℝ (Fin d)) (hω : ‖uω‖ = 1) :
    gradCutoffKernel γ (symCutoffProfile b)
        (elasticPostVelStar v vStar uω - elasticPostVel v vStar uω) uω =
      gradCutoffKernel γ (symCutoffProfile b) (v - vStar) uω := by
  rw [gradCutoffKernel_sym_comm]
  exact gradCutoffKernel_sym_elasticPostVel γ b v vStar uω hω

private lemma one_add_norm_rpow_le {d : ℕ} {γ : ℝ} (_hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖v‖) ^ γ ≤ 2 * (1 + ‖v‖ ^ 2) := by
  have h1 : (1 + ‖v‖) ^ γ ≤ (1 + ‖v‖) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v]) hγ₁
  rw [Real.rpow_one] at h1
  have h2 : 1 + ‖v‖ ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - 1)]
  exact h1.trans h2

lemma exists_symKernel_exp_bound {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K_ker : ℝ, 0 < K_ker ∧
      ∀ vStar : EuclideanSpace ℝ (Fin d),
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
            Real.exp (-‖p.1‖ ^ 2 / 8)) (volume.prod (sphereSurfaceMeasure d)) ∧
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
              Real.exp (-‖p.1‖ ^ 2 / 8) ∂(volume.prod (sphereSurfaceMeasure d)) ≤
          K_ker * (1 + ‖vStar‖ ^ 2) := by
  let I₀ : ℝ := ∫ v : EuclideanSpace ℝ (Fin d),
    (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)
  have hI₀_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) volume :=
    integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by norm_num : (0 : ℝ) < 1 / 8) 1
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun v ↦ by positivity
  let K_ker : ℝ := gradCutoffConst d b * 4 * (I₀ + 1)
  have hcb_pos : 0 < gradCutoffConst d b := gradCutoffConst_pos hd hb
  have hK_pos : 0 < K_ker := by positivity
  refine ⟨K_ker, hK_pos, fun vStar ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
      Real.exp (-‖p.1‖ ^ 2 / 8)
  have hm_f : Measurable f := by
    refine (Measurable.mul ?_ ?_).mul ?_
    · exact ((continuous_norm.comp (continuous_const.sub continuous_fst)).measurable).pow_const γ
    · refine (measurable_symCutoffProfile b).comp ?_
      exact (((continuous_const.sub continuous_fst).inner continuous_snd).measurable).div
        (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable
    · exact (Real.continuous_exp.comp (by fun_prop)).measurable
  have hinner_int : ∀ᵐ v ∂volume,
      Integrable (fun uω ↦ f (v, uω)) (sphereSurfaceMeasure d) := by
    filter_upwards [ae_ne_volume hd vStar] with v hv
    have hne : vStar - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
    simpa [f] using
      (boltzmannAngularIntegral_gradCutoffKernel_sym (γ := γ) hd hb hne).1.mul_const
        (Real.exp (-‖v‖ ^ 2 / 8))
  have houter_eq : ∀ᵐ v ∂volume,
      (∫ uω, f (v, uω) ∂sphereSurfaceMeasure d) =
        ‖vStar - v‖ ^ γ * gradCutoffConst d b * Real.exp (-‖v‖ ^ 2 / 8) := by
    filter_upwards [ae_ne_volume hd vStar] with v hv
    have hne : vStar - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
    have hang := (boltzmannAngularIntegral_gradCutoffKernel_sym (γ := γ) hd hb hne).2
    rw [boltzmannAngularIntegral_apply] at hang
    dsimp only [f]
    rw [integral_mul_const, hang]
  have hnorm_outer : (fun v ↦ ∫ uω, ‖f (v, uω)‖ ∂sphereSurfaceMeasure d) =ᵐ[volume]
      fun v ↦ ‖vStar - v‖ ^ γ * gradCutoffConst d b * Real.exp (-‖v‖ ^ 2 / 8) := by
    filter_upwards [houter_eq] with v hv
    have heq : (fun uω ↦ ‖f (v, uω)‖) = fun uω ↦ f (v, uω) := by
      ext uω
      rw [Real.norm_of_nonneg (mul_nonneg (gradCutoffKernel_sym_nonneg γ b _ _)
        (Real.exp_pos _).le)]
    rw [heq, hv]
  have hdom_v : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (2 * (1 + ‖vStar‖ ^ 2) * gradCutoffConst d b * 2) *
        ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2))) volume :=
    hI₀_int.const_mul _
  have houter_int :
      Integrable (fun v ↦ ∫ uω, ‖f (v, uω)‖ ∂sphereSurfaceMeasure d) volume := by
    refine hdom_v.mono' ?_ ?_
    · refine ((Measurable.mul ?_ measurable_const).mul ?_).aestronglyMeasurable.congr
        hnorm_outer.symm
      · exact ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable).pow_const γ
      · exact (Real.continuous_exp.comp (by fun_prop)).measurable
    · filter_upwards [hnorm_outer] with v hv
      rw [hv, Real.norm_of_nonneg (by positivity)]
      have h1 := norm_sub_rpow_le_one_add hγ₀ vStar v
      have h2 := one_add_norm_rpow_le hγ₀ hγ₁ vStar
      have h3 := one_add_norm_rpow_le hγ₀ hγ₁ v
      have hexp : Real.exp (-‖v‖ ^ 2 / 8) = Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
        congr 1; ring
      rw [hexp]
      calc ‖vStar - v‖ ^ γ * gradCutoffConst d b * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)
          ≤ ((1 + ‖vStar‖) ^ γ * (1 + ‖v‖) ^ γ) * gradCutoffConst d b *
              Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by gcongr
        _ ≤ (2 * (1 + ‖vStar‖ ^ 2) * (2 * (1 + ‖v‖ ^ 2))) * gradCutoffConst d b *
              Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by gcongr
        _ = (2 * (1 + ‖vStar‖ ^ 2) * gradCutoffConst d b * 2) *
              ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) := by
            rw [Real.rpow_one]; ring
  have hint_f : Integrable f (volume.prod (sphereSurfaceMeasure d)) :=
    (integrable_prod_iff hm_f.aestronglyMeasurable).mpr ⟨hinner_int, houter_int⟩
  refine ⟨hint_f, ?_⟩
  rw [integral_prod f hint_f]
  have hle_dom : (fun v ↦ ∫ uω, f (v, uω) ∂sphereSurfaceMeasure d) ≤ᵐ[volume]
      fun v ↦ (2 * (1 + ‖vStar‖ ^ 2) * gradCutoffConst d b * 2) *
        ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) := by
    filter_upwards [houter_eq] with v hv
    rw [hv]
    have h1 := norm_sub_rpow_le_one_add hγ₀ vStar v
    have h2 := one_add_norm_rpow_le hγ₀ hγ₁ vStar
    have h3 := one_add_norm_rpow_le hγ₀ hγ₁ v
    have hexp : Real.exp (-‖v‖ ^ 2 / 8) = Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
      congr 1; ring
    rw [hexp]
    calc ‖vStar - v‖ ^ γ * gradCutoffConst d b * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)
        ≤ ((1 + ‖vStar‖) ^ γ * (1 + ‖v‖) ^ γ) * gradCutoffConst d b *
            Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by gcongr
      _ ≤ (2 * (1 + ‖vStar‖ ^ 2) * (2 * (1 + ‖v‖ ^ 2))) * gradCutoffConst d b *
            Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by gcongr
      _ = (2 * (1 + ‖vStar‖ ^ 2) * gradCutoffConst d b * 2) *
            ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) := by
          rw [Real.rpow_one]; ring
  have hint_out : Integrable (fun v ↦ ∫ uω, f (v, uω) ∂sphereSurfaceMeasure d) volume :=
    hint_f.integral_prod_left
  calc ∫ v, ∫ uω, f (v, uω) ∂sphereSurfaceMeasure d
      ≤ ∫ v, (2 * (1 + ‖vStar‖ ^ 2) * gradCutoffConst d b * 2) *
          ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) :=
        integral_mono_ae hint_out hdom_v hle_dom
    _ = (2 * (1 + ‖vStar‖ ^ 2) * gradCutoffConst d b * 2) * I₀ := integral_const_mul _ _
    _ ≤ K_ker * (1 + ‖vStar‖ ^ 2) := by
        dsimp only [K_ker]
        nlinarith [sq_nonneg ‖vStar‖]

private lemma psiWeight_le_mul {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (v vStar uω : EuclideanSpace ℝ (Fin d)) (hω : ‖uω‖ = 1) :
    Real.exp (c * (1 + ‖elasticPostVel v vStar uω‖ ^ 2)) ≤
      Real.exp (c * (1 + ‖v‖ ^ 2)) * Real.exp (c * (1 + ‖vStar‖ ^ 2)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hcons := norm_sq_elasticPostVel_add_norm_sq v vStar hω
  have hle : ‖elasticPostVel v vStar uω‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖vStar‖ ^ 2 := by
    linarith [sq_nonneg ‖elasticPostVelStar v vStar uω‖]
  nlinarith

private lemma psiWeightStar_le_mul {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (v vStar uω : EuclideanSpace ℝ (Fin d)) (hω : ‖uω‖ = 1) :
    Real.exp (c * (1 + ‖elasticPostVelStar v vStar uω‖ ^ 2)) ≤
      Real.exp (c * (1 + ‖v‖ ^ 2)) * Real.exp (c * (1 + ‖vStar‖ ^ 2)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hcons := norm_sq_elasticPostVel_add_norm_sq v vStar hω
  have hle : ‖elasticPostVelStar v vStar uω‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖vStar‖ ^ 2 := by
    linarith [sq_nonneg ‖elasticPostVel v vStar uω‖]
  nlinarith

end KernelAndWeightBounds

section CharacteristicAndShift

lemma hasDerivWithinAt_charFlow {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ x₀, DifferentiableOn ℝ
      (fun (⟨t, u, v⟩ : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        h t (x₀ + toUnitAddTorus u) v) (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hpde : ∀ t ≥ 0, ∀ x v,
      derivWithin (fun s ↦ maxwellianPerturbation (h s) x v) (Set.Ici 0) t +
        torusFDeriv (fun y ↦ maxwellianPerturbation (h t) y v) x v =
        boltzmannCollisionOp B (maxwellianPerturbation (h t) x) v)
    {t₀ Δt : ℝ} (ht₀ : 0 ≤ t₀) (_hΔt : 0 ≤ Δt)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) Δt) :
    HasDerivWithinAt
      (fun τ ↦ maxwellianPerturbation (h (t₀ + τ)) (x + toUnitAddTorus (τ • v)) v)
      (boltzmannCollisionOp B
        (maxwellianPerturbation (h (t₀ + s)) (x + toUnitAddTorus (s • v))) v)
      (Set.Icc (0 : ℝ) Δt) s := by
  let y : UnitAddTorus (Fin d) := x + toUnitAddTorus (s • v)
  let F : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun (⟨t, u, w⟩ : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      h t (x + toUnitAddTorus u) w
  have hts_nn : 0 ≤ t₀ + s := add_nonneg ht₀ hs.1
  have hmem : (t₀ + s, (s • v, v)) ∈ Set.Ici (0 : ℝ) ×ˢ Set.univ :=
    ⟨hts_nn, Set.mem_univ _⟩
  have hF_diff : DifferentiableWithinAt ℝ F (Set.Ici (0 : ℝ) ×ˢ Set.univ)
      (t₀ + s, (s • v, v)) :=
    hdiff x (t₀ + s, (s • v, v)) hmem
  let L : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fderivWithin ℝ F (Set.Ici (0 : ℝ) ×ˢ Set.univ) (t₀ + s, (s • v, v))
  have hF_fd : HasFDerivWithinAt F L (Set.Ici (0 : ℝ) ×ˢ Set.univ) (t₀ + s, (s • v, v)) :=
    hF_diff.hasFDerivWithinAt
  have hL_t : derivWithin (fun τ ↦ h τ y v) (Set.Ici 0) (t₀ + s) = L (1, (0, 0)) := by
    let g₁ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun τ ↦ (τ, (s • v, v))
    have hg₁_maps : Set.MapsTo g₁ (Set.Ici 0) (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
      fun τ hτ ↦ ⟨hτ, Set.mem_univ _⟩
    have hg₁_der : HasDerivWithinAt g₁ (1, (0, 0)) (Set.Ici 0) (t₀ + s) :=
      (hasDerivWithinAt_id (t₀ + s) (Set.Ici 0)).prodMk (hasDerivWithinAt_const _ _ _)
    have hcomp := hF_fd.comp_hasDerivWithinAt (t₀ + s) hg₁_der hg₁_maps
    exact hcomp.derivWithin (uniqueDiffOn_Ici 0 (t₀ + s) hts_nn)
  have hL_x : torusFDeriv (fun z ↦ h (t₀ + s) z v) y v = L (0, (v, 0)) := by
    let g₂ : EuclideanSpace ℝ (Fin d) →
        ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun u ↦ (t₀ + s, (s • v + u, v))
    have hg₂_maps : Set.MapsTo g₂ Set.univ (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
      fun u _ ↦ ⟨hts_nn, Set.mem_univ _⟩
    let inl₂ : EuclideanSpace ℝ (Fin d) →L[ℝ]
        ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      (ContinuousLinearMap.inr ℝ ℝ
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    have hg₂_fd : HasFDerivAt g₂ inl₂ 0 := by
      have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ t₀ + s)
          (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0 :=
        hasFDerivAt_const (t₀ + s) 0
      have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ s • v + u)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 :=
        (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin d))).const_add (s • v)
      have h3 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ v)
          (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 :=
        hasFDerivAt_const v 0
      have hprod := h1.prodMk (h2.prodMk h3)
      convert hprod using 1
      ext u <;> simp [inl₂]
    have hF_fd' : HasFDerivWithinAt F L (Set.Ici (0 : ℝ) ×ˢ Set.univ) (g₂ 0) := by
      simpa [g₂] using hF_fd
    have hcomp := hF_fd'.comp (0 : EuclideanSpace ℝ (Fin d)) hg₂_fd.hasFDerivWithinAt hg₂_maps
    rw [hasFDerivWithinAt_univ] at hcomp
    have hfun_eq : (F ∘ g₂) = fun u ↦ h (t₀ + s) (y + toUnitAddTorus u) v := by
      ext u
      dsimp only [Function.comp_def, F, g₂, y]
      rw [toUnitAddTorus_add, add_assoc]
    rw [hfun_eq] at hcomp
    rw [torusFDeriv_def, hcomp.fderiv]
    simp [inl₂]
  have hrhs_char : HasDerivWithinAt
      (fun τ ↦ h (t₀ + τ) (x + toUnitAddTorus (τ • v)) v)
      (L (1, (v, 0))) (Set.Icc (0 : ℝ) Δt) s := by
    let g₃ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun τ ↦ (t₀ + τ, (τ • v, v))
    have hg₃_maps : Set.MapsTo g₃ (Set.Icc (0 : ℝ) Δt) (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
      fun τ hτ ↦ ⟨add_nonneg ht₀ hτ.1, Set.mem_univ _⟩
    have hg₃_der : HasDerivWithinAt g₃ (1, (v, 0)) (Set.Icc (0 : ℝ) Δt) s := by
      have h1 : HasDerivWithinAt (fun τ ↦ t₀ + τ) 1 (Set.Icc (0 : ℝ) Δt) s :=
        (hasDerivWithinAt_id s (Set.Icc (0 : ℝ) Δt)).const_add t₀
      have h2 : HasDerivWithinAt (fun τ ↦ τ • v) v (Set.Icc (0 : ℝ) Δt) s := by
        simpa using ((hasDerivWithinAt_id s (Set.Icc (0 : ℝ) Δt)).smul_const v)
      have h3 : HasDerivWithinAt (fun _ : ℝ ↦ v) 0 (Set.Icc (0 : ℝ) Δt) s :=
        hasDerivWithinAt_const _ _ _
      exact h1.prodMk (h2.prodMk h3)
    exact hF_fd.comp_hasDerivWithinAt s hg₃_der hg₃_maps
  have hL_split : L (1, (v, 0)) = L (1, (0, 0)) + L (0, (v, 0)) := by
    rw [← map_add]
    congr 1; ext <;> simp
  have hchar_f : HasDerivWithinAt
      (fun τ ↦ maxwellianPerturbation (h (t₀ + τ)) (x + toUnitAddTorus (τ • v)) v)
      (Real.sqrt (standardMaxwellian d v) * L (1, (v, 0))) (Set.Icc (0 : ℝ) Δt) s := by
    have heq : (fun τ ↦ maxwellianPerturbation (h (t₀ + τ))
          (x + toUnitAddTorus (τ • v)) v) =
        fun τ ↦ standardMaxwellian d v +
          Real.sqrt (standardMaxwellian d v) *
            h (t₀ + τ) (x + toUnitAddTorus (τ • v)) v := rfl
    rw [heq]
    exact (hrhs_char.const_mul (Real.sqrt (standardMaxwellian d v))).const_add _
  have hdt_f : derivWithin (fun τ ↦ maxwellianPerturbation (h τ) y v) (Set.Ici 0) (t₀ + s) =
      Real.sqrt (standardMaxwellian d v) * L (1, (0, 0)) := by
    let f₁ : ℝ → ℝ := fun τ ↦ maxwellianPerturbation (h τ) y v
    have heq₁ : f₁ = fun τ ↦ standardMaxwellian d v +
        Real.sqrt (standardMaxwellian d v) * h τ y v := rfl
    have hh_der : HasDerivWithinAt (fun τ ↦ h τ y v) (L (1, (0, 0)))
        (Set.Ici 0) (t₀ + s) := by
      let g₁ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
        fun τ ↦ (τ, (s • v, v))
      have hg₁_maps : Set.MapsTo g₁ (Set.Ici 0) (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
        fun τ hτ ↦ ⟨hτ, Set.mem_univ _⟩
      have hg₁_der : HasDerivWithinAt g₁ (1, (0, 0)) (Set.Ici 0) (t₀ + s) :=
        (hasDerivWithinAt_id (t₀ + s) (Set.Ici 0)).prodMk (hasDerivWithinAt_const _ _ _)
      exact hF_fd.comp_hasDerivWithinAt (t₀ + s) hg₁_der hg₁_maps
    have hf_der : HasDerivWithinAt f₁
        (Real.sqrt (standardMaxwellian d v) * L (1, (0, 0))) (Set.Ici 0) (t₀ + s) := by
      rw [heq₁]
      exact (hh_der.const_mul _).const_add _
    exact hf_der.derivWithin (uniqueDiffOn_Ici 0 (t₀ + s) hts_nn)
  have htor_f : torusFDeriv (fun z ↦ maxwellianPerturbation (h (t₀ + s)) z v) y v =
      Real.sqrt (standardMaxwellian d v) * L (0, (v, 0)) := by
    rw [← hL_x]
    let g₂ : EuclideanSpace ℝ (Fin d) →
        ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun u ↦ (t₀ + s, (s • v + u, v))
    have hg₂_maps : Set.MapsTo g₂ Set.univ (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
      fun u _ ↦ ⟨hts_nn, Set.mem_univ _⟩
    let inl₂ : EuclideanSpace ℝ (Fin d) →L[ℝ]
        ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      (ContinuousLinearMap.inr ℝ ℝ
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    have hg₂_fd : HasFDerivAt g₂ inl₂ 0 := by
      have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ t₀ + s)
          (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0 :=
        hasFDerivAt_const (t₀ + s) 0
      have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ s • v + u)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 :=
        (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin d))).const_add (s • v)
      have h3 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ v)
          (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 :=
        hasFDerivAt_const v 0
      have hprod := h1.prodMk (h2.prodMk h3)
      convert hprod using 1
      ext u <;> simp [inl₂]
    have hF_fd' : HasFDerivWithinAt F L (Set.Ici (0 : ℝ) ×ˢ Set.univ) (g₂ 0) := by
      simpa [g₂] using hF_fd
    have hcomp := hF_fd'.comp (0 : EuclideanSpace ℝ (Fin d)) hg₂_fd.hasFDerivWithinAt hg₂_maps
    rw [hasFDerivWithinAt_univ] at hcomp
    have hfun_eq : (F ∘ g₂) = fun u ↦ h (t₀ + s) (y + toUnitAddTorus u) v := by
      ext u
      dsimp only [Function.comp_def, F, g₂, y]
      rw [toUnitAddTorus_add, add_assoc]
    rw [hfun_eq] at hcomp
    have hf_fd : HasFDerivAt
        (fun u ↦ maxwellianPerturbation (h (t₀ + s)) (y + toUnitAddTorus u) v)
        ((Real.sqrt (standardMaxwellian d v)) • L.comp inl₂) 0 := by
      have heq₂ : (fun u ↦ maxwellianPerturbation (h (t₀ + s)) (y + toUnitAddTorus u) v) =
          fun u ↦ standardMaxwellian d v +
            Real.sqrt (standardMaxwellian d v) * h (t₀ + s) (y + toUnitAddTorus u) v := rfl
      rw [heq₂]
      exact (hcomp.const_mul _).const_add _
    rw [torusFDeriv_def, torusFDeriv_def, hf_fd.fderiv, hcomp.fderiv]
    simp
  have hrhs_eq : Real.sqrt (standardMaxwellian d v) * L (1, (v, 0)) =
      boltzmannCollisionOp B (maxwellianPerturbation (h (t₀ + s)) y) v := by
    rw [hL_split, mul_add, ← hdt_f, ← htor_f]
    exact hpde (t₀ + s) hts_nn y v
  rwa [hrhs_eq] at hchar_f

lemma integral_torus_vel_shift_eq {d : ℕ}
    {G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : Integrable (Function.uncurry G) (volume.prod volume))
    (s : ℝ) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        G (q.1 + toUnitAddTorus (s • q.2)) q.2) =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), G q.1 q.2 := by
  have hshift : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      G (q.1 + toUnitAddTorus (s • q.2)) q.2) (volume.prod volume) := by
    let e : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) →
        UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun q ↦ (q.1 + toUnitAddTorus (s • q.2), q.2)
    have hcont : Continuous e :=
      (continuous_fst.add (continuous_toUnitAddTorus.comp
        (continuous_snd.const_smul s))).prodMk continuous_snd
    have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
      refine ⟨hcont.measurable, Measure.ext fun S hS ↦ ?_⟩
      rw [Measure.map_apply hcont.measurable hS,
        Measure.prod_apply_symm (hS.preimage hcont.measurable),
        Measure.prod_apply_symm hS]
      refine lintegral_congr fun v ↦ ?_
      have hpre : (fun x : UnitAddTorus (Fin d) ↦ (x, v)) ⁻¹' (e ⁻¹' S) =
          (fun x ↦ x + toUnitAddTorus (s • v)) ⁻¹'
            ((fun x : UnitAddTorus (Fin d) ↦ (x, v)) ⁻¹' S) := rfl
      rw [hpre]
      exact (measurePreserving_add_right (volume : Measure (UnitAddTorus (Fin d)))
        (toUnitAddTorus (s • v))).measure_preimage
        (hS.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
    exact hmp.integrable_comp_of_integrable hG
  have hG' : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      G q.1 q.2) (volume.prod volume) := hG
  rw [Measure.volume_eq_prod, integral_prod_symm _ hG', integral_prod_symm _ hshift]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  exact integral_add_right_eq_self (fun x ↦ G x v) (toUnitAddTorus (s • v))

end CharacteristicAndShift

section RegularizedEntropy

/-- Smooth regularization `(sqrt(r^2 + a^2) - r) / 2` of the negative part `max (-r) 0`. -/
noncomputable def phiNeg (a r : ℝ) : ℝ := (Real.sqrt (r ^ 2 + a ^ 2) - r) / 2

/-- Derivative of `phiNeg a` with respect to `r`. -/
noncomputable def phiNegDeriv (a r : ℝ) : ℝ := (r / Real.sqrt (r ^ 2 + a ^ 2) - 1) / 2

@[simp] lemma phiNeg_zero_right {a : ℝ} (ha : 0 ≤ a) : phiNeg a 0 = a / 2 := by
  dsimp only [phiNeg]
  simp [Real.sqrt_sq ha]

lemma continuous_phiNeg : Continuous (fun p : ℝ × ℝ ↦ phiNeg p.1 p.2) := by
  dsimp only [phiNeg]
  fun_prop

lemma hasDerivAt_phiNeg {a : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (phiNeg a) (phiNegDeriv a r) r := by
  have hpos : 0 < r ^ 2 + a ^ 2 := by positivity
  have hsq : HasDerivAt (fun x ↦ Real.sqrt (x ^ 2 + a ^ 2))
      ((2 * r) / (2 * Real.sqrt (r ^ 2 + a ^ 2))) r := by
    convert ((hasDerivAt_pow 2 r).add_const (a ^ 2)).sqrt hpos.ne' using 1
    norm_num
  have hsub := hsq.sub (hasDerivAt_id r)
  have hdiv := hsub.div_const 2
  have heq_fn : phiNeg a = fun x ↦ (Real.sqrt (x ^ 2 + a ^ 2) - x) / 2 := rfl
  have heq_der : phiNegDeriv a r =
      ((2 * r) / (2 * Real.sqrt (r ^ 2 + a ^ 2)) - 1) / 2 := by
    dsimp only [phiNegDeriv]
    field_simp [hpos.ne']
  rw [heq_fn, heq_der]
  exact hdiv

lemma negPart_le_phiNeg {a : ℝ} (_ha : 0 ≤ a) (r : ℝ) : max (-r) 0 ≤ phiNeg a r := by
  dsimp only [phiNeg]
  have h1 : |r| ≤ Real.sqrt (r ^ 2 + a ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
  rcases le_total r 0 with hr | hr
  · rw [max_eq_left (neg_nonneg.mpr hr)]
    rw [abs_of_nonpos hr] at h1
    linarith
  · rw [max_eq_right (neg_nonpos.mpr hr)]
    have : r ≤ Real.sqrt (r ^ 2 + a ^ 2) := (le_abs_self r).trans h1
    linarith

lemma phiNeg_nonneg {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : 0 ≤ phiNeg a r :=
  (le_max_right (-r) 0).trans (negPart_le_phiNeg ha r)

lemma phiNeg_le_negPart_add {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    phiNeg a r ≤ max (-r) 0 + a / 2 := by
  dsimp only [phiNeg]
  have h1 : Real.sqrt (r ^ 2 + a ^ 2) ≤ |r| + a := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_abs r, abs_nonneg r]
  rcases le_total r 0 with hr | hr
  · rw [max_eq_left (neg_nonneg.mpr hr)]
    rw [abs_of_nonpos hr] at h1
    linarith
  · rw [max_eq_right (neg_nonpos.mpr hr)]
    rw [abs_of_nonneg hr] at h1
    linarith

lemma phiNeg_le_abs_add {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    phiNeg a r ≤ |r| + a / 2 :=
  (phiNeg_le_negPart_add ha r).trans (by gcongr; exact max_le (neg_le_abs r) (abs_nonneg r))

lemma phiNegDeriv_le_zero {a : ℝ} (ha : 0 < a) (r : ℝ) : phiNegDeriv a r ≤ 0 := by
  dsimp only [phiNegDeriv]
  have hpos : 0 < Real.sqrt (r ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hle : r ≤ Real.sqrt (r ^ 2 + a ^ 2) := by
    calc r ≤ |r| := le_abs_self r
      _ = Real.sqrt (r ^ 2) := (Real.sqrt_sq_eq_abs r).symm
      _ ≤ Real.sqrt (r ^ 2 + a ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
  have : r / Real.sqrt (r ^ 2 + a ^ 2) ≤ 1 := (div_le_one hpos).mpr hle
  linarith

lemma neg_one_le_phiNegDeriv {a : ℝ} (ha : 0 < a) (r : ℝ) : -1 ≤ phiNegDeriv a r := by
  dsimp only [phiNegDeriv]
  have hpos : 0 < Real.sqrt (r ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hle : -Real.sqrt (r ^ 2 + a ^ 2) ≤ r := by
    have : -r ≤ Real.sqrt (r ^ 2 + a ^ 2) := by
      calc -r ≤ |r| := neg_le_abs r
        _ = Real.sqrt (r ^ 2) := (Real.sqrt_sq_eq_abs r).symm
        _ ≤ Real.sqrt (r ^ 2 + a ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
    linarith
  have : -1 ≤ r / Real.sqrt (r ^ 2 + a ^ 2) := (le_div_iff₀ hpos).mpr (by linarith)
  linarith

lemma neg_phiNegDeriv_mul_self_le {a : ℝ} (ha : 0 < a) (r₁ r₂ : ℝ) :
    -phiNegDeriv a r₁ * r₁ * r₂ ≤ (a / 2) * |r₂| + phiNeg a r₁ * |r₂| := by
  have hp0 : 0 ≤ -phiNegDeriv a r₁ := neg_nonneg.mpr (phiNegDeriv_le_zero ha r₁)
  have hp1 : -phiNegDeriv a r₁ ≤ 1 := by linarith [neg_one_le_phiNegDeriv ha r₁]
  rcases le_total 0 r₁ with hr₁ | hr₁
  · have hpos : 0 < Real.sqrt (r₁ ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hdiff : -phiNegDeriv a r₁ * r₁ ≤ a / 2 := by
      dsimp only [phiNegDeriv]
      have h1 : Real.sqrt (r₁ ^ 2 + a ^ 2) - r₁ =
          a ^ 2 / (Real.sqrt (r₁ ^ 2 + a ^ 2) + r₁) := by
        have hne : Real.sqrt (r₁ ^ 2 + a ^ 2) + r₁ ≠ 0 := by positivity
        field_simp [hne]
        nlinarith [Real.mul_self_sqrt (by positivity : 0 ≤ r₁ ^ 2 + a ^ 2)]
      have h2 : r₁ * (1 - r₁ / Real.sqrt (r₁ ^ 2 + a ^ 2)) =
          (r₁ / Real.sqrt (r₁ ^ 2 + a ^ 2)) * (Real.sqrt (r₁ ^ 2 + a ^ 2) - r₁) := by
        field_simp [hpos.ne']
      have h3 : r₁ / Real.sqrt (r₁ ^ 2 + a ^ 2) ≤ 1 := (div_le_one hpos).mpr (by
        calc r₁ = Real.sqrt (r₁ ^ 2) := (Real.sqrt_sq hr₁).symm
          _ ≤ Real.sqrt (r₁ ^ 2 + a ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg a]))
      have h4 : a ^ 2 / (Real.sqrt (r₁ ^ 2 + a ^ 2) + r₁) ≤ a := by
        rw [div_le_iff₀ (by positivity)]
        have ha_le : a ≤ Real.sqrt (r₁ ^ 2 + a ^ 2) := by
          calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
            _ ≤ Real.sqrt (r₁ ^ 2 + a ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg r₁])
        nlinarith
      have h5 : -( (r₁ / Real.sqrt (r₁ ^ 2 + a ^ 2) - 1) / 2 ) * r₁ =
          (r₁ * (1 - r₁ / Real.sqrt (r₁ ^ 2 + a ^ 2))) / 2 := by ring
      rw [h5, h2, h1]
      have h6 : (r₁ / Real.sqrt (r₁ ^ 2 + a ^ 2)) *
          (a ^ 2 / (Real.sqrt (r₁ ^ 2 + a ^ 2) + r₁)) ≤ 1 * a :=
        mul_le_mul h3 h4 (by positivity) zero_le_one
      linarith
    have hnn : 0 ≤ -phiNegDeriv a r₁ * r₁ := mul_nonneg hp0 hr₁
    calc -phiNegDeriv a r₁ * r₁ * r₂
        ≤ (-phiNegDeriv a r₁ * r₁) * |r₂| :=
          mul_le_mul_of_nonneg_left (le_abs_self r₂) hnn
      _ ≤ (a / 2) * |r₂| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg r₂)
      _ ≤ (a / 2) * |r₂| + phiNeg a r₁ * |r₂| :=
          le_add_of_nonneg_right (mul_nonneg (phiNeg_nonneg ha.le r₁) (abs_nonneg r₂))
  · have hneg : -r₁ = max (-r₁) 0 := (max_eq_left (neg_nonneg.mpr hr₁)).symm
    have h1 : -phiNegDeriv a r₁ * r₁ * r₂ ≤ (-phiNegDeriv a r₁) * (-r₁) * |r₂| := by
      have h2 : r₁ * r₂ ≤ (-r₁) * |r₂| := by
        calc r₁ * r₂ = (-r₁) * (-r₂) := by ring
          _ ≤ (-r₁) * |r₂| :=
              mul_le_mul_of_nonneg_left (neg_le_abs r₂) (neg_nonneg.mpr hr₁)
      nlinarith
    have hle2 : -r₁ ≤ phiNeg a r₁ := by
      rw [hneg]
      exact negPart_le_phiNeg ha.le r₁
    have h3 : (-phiNegDeriv a r₁) * (-r₁) * |r₂| ≤ 1 * phiNeg a r₁ * |r₂| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hp1 hle2 (neg_nonneg.mpr hr₁) zero_le_one) (abs_nonneg r₂)
    linarith [mul_nonneg (half_pos ha).le (abs_nonneg r₂)]

lemma phiNegDeriv_mul_prod_le {a : ℝ} (ha : 0 < a) (r s₁ s₂ : ℝ) :
    phiNegDeriv a r * (s₁ * s₂) ≤
      |s₁| * max (-s₂) 0 + max (-s₁) 0 * |s₂| := by
  have hp0 : 0 ≤ -phiNegDeriv a r := neg_nonneg.mpr (phiNegDeriv_le_zero ha r)
  have hp1 : -phiNegDeriv a r ≤ 1 := by linarith [neg_one_le_phiNegDeriv ha r]
  have hprod : -(s₁ * s₂) ≤ |s₁| * max (-s₂) 0 + max (-s₁) 0 * |s₂| := by
    have hs1 : s₁ = max s₁ 0 - max (-s₁) 0 := (max_zero_sub_max_neg_zero_eq_self s₁).symm
    have hs2 : s₂ = max s₂ 0 - max (-s₂) 0 := (max_zero_sub_max_neg_zero_eq_self s₂).symm
    have ha1 : max s₁ 0 ≤ |s₁| := max_le (le_abs_self s₁) (abs_nonneg s₁)
    have hb1 : max (-s₁) 0 ≤ |s₁| := max_le (neg_le_abs s₁) (abs_nonneg s₁)
    have ha2 : max s₂ 0 ≤ |s₂| := max_le (le_abs_self s₂) (abs_nonneg s₂)
    have hb2 : max (-s₂) 0 ≤ |s₂| := max_le (neg_le_abs s₂) (abs_nonneg s₂)
    have hmul : s₁ * s₂ = (max s₁ 0 * max s₂ 0 + max (-s₁) 0 * max (-s₂) 0) -
        (max s₁ 0 * max (-s₂) 0 + max (-s₁) 0 * max s₂ 0) := by
      conv_lhs => rw [hs1, hs2]
      ring
    have hnn1 : 0 ≤ max s₁ 0 * max s₂ 0 + max (-s₁) 0 * max (-s₂) 0 := by positivity
    have hle1 : max s₁ 0 * max (-s₂) 0 ≤ |s₁| * max (-s₂) 0 :=
      mul_le_mul_of_nonneg_right ha1 (le_max_right _ _)
    have hle2 : max (-s₁) 0 * max s₂ 0 ≤ max (-s₁) 0 * |s₂| :=
      mul_le_mul_of_nonneg_left ha2 (le_max_right _ _)
    linarith
  have hnn_rhs : 0 ≤ |s₁| * max (-s₂) 0 + max (-s₁) 0 * |s₂| := by positivity
  calc phiNegDeriv a r * (s₁ * s₂)
      = (-phiNegDeriv a r) * (-(s₁ * s₂)) := by ring
    _ ≤ (-phiNegDeriv a r) * (|s₁| * max (-s₂) 0 + max (-s₁) 0 * |s₂|) :=
        mul_le_mul_of_nonneg_left hprod hp0
    _ ≤ 1 * (|s₁| * max (-s₂) 0 + max (-s₁) 0 * |s₂|) :=
        mul_le_mul_of_nonneg_right hp1 hnn_rhs
    _ = |s₁| * max (-s₂) 0 + max (-s₁) 0 * |s₂| := one_mul _

/-- Smooth regularization `sqrt(r^2 + a^2) - a` of the absolute value `|r|`. -/
noncomputable def phiAbs (a r : ℝ) : ℝ := Real.sqrt (r ^ 2 + a ^ 2) - a

/-- Derivative of `phiAbs a` with respect to `r`. -/
noncomputable def phiAbsDeriv (a r : ℝ) : ℝ := r / Real.sqrt (r ^ 2 + a ^ 2)

@[simp] lemma phiAbs_zero_right {a : ℝ} (ha : 0 ≤ a) : phiAbs a 0 = 0 := by
  dsimp only [phiAbs]
  simp [Real.sqrt_sq ha]

lemma continuous_phiAbs : Continuous (fun p : ℝ × ℝ ↦ phiAbs p.1 p.2) := by
  dsimp only [phiAbs]
  fun_prop

lemma hasDerivAt_phiAbs {a : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (phiAbs a) (phiAbsDeriv a r) r := by
  have hpos : 0 < r ^ 2 + a ^ 2 := by positivity
  have hsq : HasDerivAt (fun x ↦ Real.sqrt (x ^ 2 + a ^ 2))
      ((2 * r) / (2 * Real.sqrt (r ^ 2 + a ^ 2))) r := by
    convert ((hasDerivAt_pow 2 r).add_const (a ^ 2)).sqrt hpos.ne' using 1
    norm_num
  have heq_fn : phiAbs a = fun x ↦ Real.sqrt (x ^ 2 + a ^ 2) - a := rfl
  have heq_der : phiAbsDeriv a r = (2 * r) / (2 * Real.sqrt (r ^ 2 + a ^ 2)) := by
    dsimp only [phiAbsDeriv]
    field_simp [hpos.ne']
  rw [heq_fn, heq_der]
  exact hsq.sub_const a

lemma phiAbs_nonneg {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : 0 ≤ phiAbs a r := by
  dsimp only [phiAbs]
  have h1 : a ≤ Real.sqrt (r ^ 2 + a ^ 2) := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
      _ ≤ Real.sqrt (r ^ 2 + a ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
  linarith

lemma phiAbs_le_abs {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : phiAbs a r ≤ |r| := by
  dsimp only [phiAbs]
  have h1 : Real.sqrt (r ^ 2 + a ^ 2) ≤ |r| + a := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_abs r, abs_nonneg r]
  linarith

lemma abs_le_phiAbs_add {a : ℝ} (_ha : 0 ≤ a) (r : ℝ) : |r| ≤ phiAbs a r + a := by
  dsimp only [phiAbs]
  have h1 : |r| ≤ Real.sqrt (r ^ 2 + a ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
  linarith

lemma abs_phiAbsDeriv_le_one {a : ℝ} (ha : 0 < a) (r : ℝ) :
    |phiAbsDeriv a r| ≤ 1 := by
  dsimp only [phiAbsDeriv]
  have hpos : 0 < Real.sqrt (r ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])

lemma phiAbsDeriv_mul_self_nonneg (a r : ℝ) : 0 ≤ phiAbsDeriv a r * r := by
  have h : phiAbsDeriv a r * r = r ^ 2 / Real.sqrt (r ^ 2 + a ^ 2) := by
    dsimp only [phiAbsDeriv]; ring
  rw [h]
  exact div_nonneg (sq_nonneg r) (Real.sqrt_nonneg _)

end RegularizedEntropy

section CollisionGronwall

lemma integrable_psi_exp_one_add_sq {d : ℕ} (c : ℝ) (hc : c ≤ 1 / 8) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (c * (1 + ‖q.2‖ ^ 2)) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 4))
      (volume.prod volume) := by
  have hbase : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (1 / 8) * ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)))
      volume :=
    (integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by norm_num : (0 : ℝ) < 1 / 8) 1).const_mul _
  have hprod : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 : ℝ) * (Real.exp (1 / 8) *
        ((1 + ‖q.2‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖q.2‖ ^ 2))))
      (volume.prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod hbase
  refine hprod.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp_le : Real.exp (c * (1 + ‖q.2‖ ^ 2)) ≤ Real.exp (1 / 8 * (1 + ‖q.2‖ ^ 2)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (by positivity))
  have hexp_eq : Real.exp (1 / 8 * (1 + ‖q.2‖ ^ 2)) * Real.exp (-‖q.2‖ ^ 2 / 4) =
      Real.exp (1 / 8) * Real.exp (-(1 / 8 : ℝ) * ‖q.2‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc Real.exp (c * (1 + ‖q.2‖ ^ 2)) * (1 + ‖q.2‖ ^ 2) * Real.exp (-‖q.2‖ ^ 2 / 4)
      ≤ Real.exp (1 / 8 * (1 + ‖q.2‖ ^ 2)) * (1 + ‖q.2‖ ^ 2) *
          Real.exp (-‖q.2‖ ^ 2 / 4) := by gcongr
    _ = (1 : ℝ) * (Real.exp (1 / 8) *
          ((1 + ‖q.2‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖q.2‖ ^ 2))) := by
        rw [Real.rpow_one]
        calc Real.exp (1 / 8 * (1 + ‖q.2‖ ^ 2)) * (1 + ‖q.2‖ ^ 2) *
              Real.exp (-‖q.2‖ ^ 2 / 4)
            = (1 + ‖q.2‖ ^ 2) *
                (Real.exp (1 / 8 * (1 + ‖q.2‖ ^ 2)) * Real.exp (-‖q.2‖ ^ 2 / 4)) := by ring
          _ = (1 + ‖q.2‖ ^ 2) *
                (Real.exp (1 / 8) * Real.exp (-(1 / 8 : ℝ) * ‖q.2‖ ^ 2)) := by rw [hexp_eq]
          _ = (1 : ℝ) * (Real.exp (1 / 8) *
                ((1 + ‖q.2‖ ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖q.2‖ ^ 2))) := by ring

private lemma measurable_triple_symKernel (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) :
    Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      gradCutoffKernel γ (symCutoffProfile b) (q.1.1 - q.1.2) q.2) := by
  refine Measurable.mul ?_ ?_
  · exact ((continuous_norm.comp
      ((continuous_fst.comp continuous_fst).sub
        (continuous_snd.comp continuous_fst))).measurable).pow_const γ
  · refine (measurable_symCutoffProfile b).comp ?_
    exact (((((continuous_fst.comp continuous_fst).sub
      (continuous_snd.comp continuous_fst)).inner continuous_snd).measurable).div
      (continuous_norm.comp ((continuous_fst.comp continuous_fst).sub
        (continuous_snd.comp continuous_fst))).measurable)

lemma integrable_triple_kernel_exp_mul {d : ℕ}
    {γ : ℝ} {b : ℝ → ℝ} {K_ker : ℝ}
    (hK_ker : ∀ vStar : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
          Real.exp (-‖p.1‖ ^ 2 / 8)) (volume.prod (sphereSurfaceMeasure d)) ∧
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
            Real.exp (-‖p.1‖ ^ 2 / 8) ∂(volume.prod (sphereSurfaceMeasure d)) ≤
        K_ker * (1 + ‖vStar‖ ^ 2)) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      gradCutoffKernel γ (symCutoffProfile b) (q.1.1 - q.1.2) q.2 *
        Real.exp (-‖q.1.1‖ ^ 2 / 8) * Real.exp (-‖q.1.2‖ ^ 2 / 8))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  let B := gradCutoffKernel (d := d) γ (symCutoffProfile b)
  let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦
      B (q.1.1 - q.1.2) q.2 * Real.exp (-‖q.1.1‖ ^ 2 / 8) * Real.exp (-‖q.1.2‖ ^ 2 / 8)
  have hmF : Measurable F :=
    ((measurable_triple_symKernel d γ b).mul
      (Real.continuous_exp.comp (by fun_prop)).measurable).mul
      (Real.continuous_exp.comp (by fun_prop)).measurable
  let hmp := measurePreserving_tripleAssoc d
  have hm_assoc : Measurable (F ∘ MeasurableEquiv.prodAssoc.symm) :=
    hmF.comp MeasurableEquiv.prodAssoc.symm.measurable
  have hinner_all : ∀ v : EuclideanSpace ℝ (Fin d), Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F (MeasurableEquiv.prodAssoc.symm (v, p)))
      (volume.prod (sphereSurfaceMeasure d)) := fun v ↦ by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          F (MeasurableEquiv.prodAssoc.symm (v, p))) =
        fun p ↦ Real.exp (-‖v‖ ^ 2 / 8) *
          (B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)) := by
      ext p
      change B (v - p.1) p.2 * Real.exp (-‖v‖ ^ 2 / 8) * Real.exp (-‖p.1‖ ^ 2 / 8) = _
      ring
    rw [heq]
    exact (hK_ker v).1.const_mul _
  have houter : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖F (MeasurableEquiv.prodAssoc.symm (v, p))‖
          ∂(volume.prod (sphereSurfaceMeasure d))) volume := by
    have hdom : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        max K_ker 0 * ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) *
          Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2))) volume :=
      (integrable_rpow_norm_rexp_neg_mul_sq
        (d := d) (by norm_num : (0 : ℝ) < 1 / 8) 1).const_mul _
    refine hdom.mono'
      (hm_assoc.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable)
      (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖F (MeasurableEquiv.prodAssoc.symm (v, p))‖) =
        fun p ↦ Real.exp (-‖v‖ ^ 2 / 8) *
          (B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)) := by
      ext p
      change ‖B (v - p.1) p.2 * Real.exp (-‖v‖ ^ 2 / 8) * Real.exp (-‖p.1‖ ^ 2 / 8)‖ = _
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (gradCutoffKernel_sym_nonneg γ b _ _)
        (Real.exp_pos _).le) (Real.exp_pos _).le)]
      ring
    rw [heq, integral_const_mul]
    calc Real.exp (-‖v‖ ^ 2 / 8) *
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)
            ∂(volume.prod (sphereSurfaceMeasure d))
        ≤ Real.exp (-‖v‖ ^ 2 / 8) * (K_ker * (1 + ‖v‖ ^ 2)) := by
          gcongr; exact (hK_ker v).2
      _ ≤ max K_ker 0 *
            ((1 + ‖v‖ ^ 2) ^ (1 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) := by
          rw [Real.rpow_one]
          have hexp : -(1 / 8 : ℝ) * ‖v‖ ^ 2 = -‖v‖ ^ 2 / 8 := by ring
          rw [hexp]
          have hle : K_ker ≤ max K_ker 0 := le_max_left _ _
          have hnn : 0 ≤ (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 8) := by positivity
          calc Real.exp (-‖v‖ ^ 2 / 8) * (K_ker * (1 + ‖v‖ ^ 2))
              = K_ker * ((1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 8)) := by ring
            _ ≤ max K_ker 0 * ((1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 8)) :=
                mul_le_mul_of_nonneg_right hle hnn
  have hint_assoc : Integrable (F ∘ MeasurableEquiv.prodAssoc.symm)
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    (integrable_prod_iff hm_assoc.aestronglyMeasurable).mpr
      ⟨.of_forall hinner_all, houter⟩
  exact (hmp.symm.integrable_comp_emb
    MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mp hint_assoc

lemma psi_exp_neg_div_four_le {d : ℕ} {c : ℝ} (hc : c ≤ 1 / 8)
    (v : EuclideanSpace ℝ (Fin d)) :
    Real.exp (c * (1 + ‖v‖ ^ 2)) * Real.exp (-‖v‖ ^ 2 / 4) ≤
      Real.exp (1 / 8) * Real.exp (-‖v‖ ^ 2 / 8) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : c * (1 + ‖v‖ ^ 2) ≤ (1 / 8) * (1 + ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  linarith

lemma psi_le_psi_elasticPostVel {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (v vStar uω : EuclideanSpace ℝ (Fin d)) (hω : ‖uω‖ = 1) :
    Real.exp (c * (1 + ‖v‖ ^ 2)) ≤
      Real.exp (c * (1 + ‖elasticPostVel v vStar uω‖ ^ 2)) *
        Real.exp (c * (1 + ‖elasticPostVelStar v vStar uω‖ ^ 2)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hcons := norm_sq_elasticPostVel_add_norm_sq v vStar hω
  have hle : 1 + ‖v‖ ^ 2 ≤
      (1 + ‖elasticPostVel v vStar uω‖ ^ 2) +
        (1 + ‖elasticPostVelStar v vStar uω‖ ^ 2) := by
    linarith [sq_nonneg ‖vStar‖]
  nlinarith

lemma integral_triple_prod_kernel_le {d : ℕ}
    {γ : ℝ} {b : ℝ → ℝ} {K_ker : ℝ}
    (hK_ker : ∀ vStar : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
          Real.exp (-‖p.1‖ ^ 2 / 8)) (volume.prod (sphereSurfaceMeasure d)) ∧
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
            Real.exp (-‖p.1‖ ^ 2 / 8) ∂(volume.prod (sphereSurfaceMeasure d)) ≤
        K_ker * (1 + ‖vStar‖ ^ 2))
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁_m : Measurable g₁) (hg₂_m : Measurable g₂)
    (hg₁_nn : ∀ u, 0 ≤ g₁ u) (hg₂_nn : ∀ u, 0 ≤ g₂ u)
    {C₁ C₂ : ℝ} (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hg₁_bd : ∀ u, g₁ u ≤ C₁ * Real.exp (-‖u‖ ^ 2 / 8))
    (hg₂_bd : ∀ u, g₂ u ≤ C₂ * Real.exp (-‖u‖ ^ 2 / 8)) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      gradCutoffKernel γ (symCutoffProfile b) (q.1.1 - q.1.2) q.2 *
        g₁ q.1.1 * g₂ q.1.2) ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖u‖ ^ 2) * g₁ u) volume ∧
    (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d),
      gradCutoffKernel γ (symCutoffProfile b) (q.1.1 - q.1.2) q.2 *
        g₁ q.1.1 * g₂ q.1.2 ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) ≤
      C₂ * K_ker * ∫ u : EuclideanSpace ℝ (Fin d), (1 + ‖u‖ ^ 2) * g₁ u := by
  let B := gradCutoffKernel (d := d) γ (symCutoffProfile b)
  let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ B (q.1.1 - q.1.2) q.2 * g₁ q.1.1 * g₂ q.1.2
  have hmF : Measurable F :=
    ((measurable_triple_symKernel d γ b).mul
      (hg₁_m.comp (measurable_fst.comp measurable_fst))).mul
      (hg₂_m.comp (measurable_snd.comp measurable_fst))
  have hbase_int := (integrable_triple_kernel_exp_mul hK_ker).const_mul (C₁ * C₂)
  have hF_int : Integrable F ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    refine hbase_int.mono' hmF.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (gradCutoffKernel_sym_nonneg γ b _ _)
      (hg₁_nn _)) (hg₂_nn _))]
    calc B (q.1.1 - q.1.2) q.2 * g₁ q.1.1 * g₂ q.1.2
        ≤ B (q.1.1 - q.1.2) q.2 * (C₁ * Real.exp (-‖q.1.1‖ ^ 2 / 8)) *
            (C₂ * Real.exp (-‖q.1.2‖ ^ 2 / 8)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hg₁_bd _)
            (gradCutoffKernel_sym_nonneg γ b _ _)) (hg₂_bd _) (hg₂_nn _) ?_
          exact mul_nonneg (gradCutoffKernel_sym_nonneg γ b _ _) (by positivity)
      _ = (C₁ * C₂) * (B (q.1.1 - q.1.2) q.2 * Real.exp (-‖q.1.1‖ ^ 2 / 8) *
            Real.exp (-‖q.1.2‖ ^ 2 / 8)) := by ring
  have hg₁_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖u‖ ^ 2) * g₁ u) volume := by
    have hdom : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        C₁ * ((1 + ‖u‖ ^ 2) ^ (1 : ℝ) *
          Real.exp (-(1 / 8 : ℝ) * ‖u‖ ^ 2))) volume :=
      (integrable_rpow_norm_rexp_neg_mul_sq
        (d := d) (by norm_num : (0 : ℝ) < 1 / 8) 1).const_mul _
    refine hdom.mono' ((continuous_const.add (continuous_norm.pow 2)).measurable.mul
      hg₁_m).aestronglyMeasurable (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hg₁_nn u)), Real.rpow_one]
    have hexp : -(1 / 8 : ℝ) * ‖u‖ ^ 2 = -‖u‖ ^ 2 / 8 := by ring
    rw [hexp]
    calc (1 + ‖u‖ ^ 2) * g₁ u
        ≤ (1 + ‖u‖ ^ 2) * (C₁ * Real.exp (-‖u‖ ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (hg₁_bd u) (by positivity)
      _ = C₁ * ((1 + ‖u‖ ^ 2) * Real.exp (-‖u‖ ^ 2 / 8)) := by ring
  refine ⟨hF_int, hg₁_int, ?_⟩
  let hmp := measurePreserving_tripleAssoc d
  have hF_assoc : Integrable (F ∘ MeasurableEquiv.prodAssoc.symm)
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    (hmp.symm.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hF_int
  have hcomp_eq : ∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d), F q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) =
      ∫ u : EuclideanSpace ℝ (Fin d),
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          F (MeasurableEquiv.prodAssoc.symm (u, p)) ∂(volume.prod (sphereSurfaceMeasure d)) := by
    rw [← hmp.symm.integral_comp' (g := F)]
    exact integral_prod (fun z ↦ F (MeasurableEquiv.prodAssoc.symm z)) hF_assoc
  rw [hcomp_eq]
  have hinner_le : ∀ u : EuclideanSpace ℝ (Fin d),
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F (MeasurableEquiv.prodAssoc.symm (u, p)) ∂(volume.prod (sphereSurfaceMeasure d))) ≤
      C₂ * K_ker * ((1 + ‖u‖ ^ 2) * g₁ u) := by
    intro u
    have heq_p : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          F (MeasurableEquiv.prodAssoc.symm (u, p))) =
        fun p ↦ g₁ u * (B (u - p.1) p.2 * g₂ p.1) := by
      ext p
      change B (u - p.1) p.2 * g₁ u * g₂ p.1 = _
      ring
    rw [heq_p, integral_const_mul]
    have hdom_p : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        C₂ * (B (u - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)))
        (volume.prod (sphereSurfaceMeasure d)) :=
      (hK_ker u).1.const_mul C₂
    have hm_p : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B (u - p.1) p.2 * g₂ p.1) := by
      refine (Measurable.mul ?_ ?_).mul (hg₂_m.comp measurable_fst)
      · exact ((continuous_norm.comp
          (continuous_const.sub continuous_fst)).measurable).pow_const γ
      · refine (measurable_symCutoffProfile b).comp ?_
        exact (((continuous_const.sub continuous_fst).inner continuous_snd).measurable).div
          (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable
    have hp_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B (u - p.1) p.2 * g₂ p.1) (volume.prod (sphereSurfaceMeasure d)) := by
      refine hdom_p.mono' hm_p.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (gradCutoffKernel_sym_nonneg γ b _ _) (hg₂_nn _))]
      calc B (u - p.1) p.2 * g₂ p.1
          ≤ B (u - p.1) p.2 * (C₂ * Real.exp (-‖p.1‖ ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left (hg₂_bd _) (gradCutoffKernel_sym_nonneg γ b _ _)
        _ = C₂ * (B (u - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)) := by ring
    have hint_p : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          B (u - p.1) p.2 * g₂ p.1 ∂(volume.prod (sphereSurfaceMeasure d))) ≤
        C₂ * (K_ker * (1 + ‖u‖ ^ 2)) := by
      calc (∫ p, B (u - p.1) p.2 * g₂ p.1 ∂(volume.prod (sphereSurfaceMeasure d)))
          ≤ ∫ p, C₂ * (B (u - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8))
              ∂(volume.prod (sphereSurfaceMeasure d)) := by
            refine integral_mono hp_int hdom_p fun p ↦ ?_
            calc B (u - p.1) p.2 * g₂ p.1
                ≤ B (u - p.1) p.2 * (C₂ * Real.exp (-‖p.1‖ ^ 2 / 8)) :=
                  mul_le_mul_of_nonneg_left (hg₂_bd _) (gradCutoffKernel_sym_nonneg γ b _ _)
              _ = C₂ * (B (u - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)) := by ring
        _ = C₂ * ∫ p, B (u - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)
              ∂(volume.prod (sphereSurfaceMeasure d)) := integral_const_mul _ _
        _ ≤ C₂ * (K_ker * (1 + ‖u‖ ^ 2)) := by gcongr; exact (hK_ker u).2
    calc g₁ u * ∫ p, B (u - p.1) p.2 * g₂ p.1 ∂(volume.prod (sphereSurfaceMeasure d))
        ≤ g₁ u * (C₂ * (K_ker * (1 + ‖u‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hint_p (hg₁_nn u)
      _ = C₂ * K_ker * ((1 + ‖u‖ ^ 2) * g₁ u) := by ring
  calc ∫ u : EuclideanSpace ℝ (Fin d),
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          F (MeasurableEquiv.prodAssoc.symm (u, p)) ∂(volume.prod (sphereSurfaceMeasure d))
      ≤ ∫ u : EuclideanSpace ℝ (Fin d), C₂ * K_ker * ((1 + ‖u‖ ^ 2) * g₁ u) :=
        integral_mono hF_assoc.integral_prod_left (hg₁_int.const_mul _) hinner_le
    _ = C₂ * K_ker * ∫ u : EuclideanSpace ℝ (Fin d), (1 + ‖u‖ ^ 2) * g₁ u :=
        integral_const_mul _ _

lemma aestronglyMeasurable_boltzmannGainOp {d : ℕ}
    {γ : ℝ} {b : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (hgain : ∀ v, Integrable
      (boltzmannGainInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b)) f v)
      (volume.prod (sphereSurfaceMeasure d))) :
    AEStronglyMeasurable
      (boltzmannGainOp (gradCutoffKernel γ (symCutoffProfile b)) f) volume := by
  let B := gradCutoffKernel (d := d) γ (symCutoffProfile b)
  let G : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v p ↦ boltzmannGainInnerIntegrand B f v p
  have hmG : Measurable (Function.uncurry G) := by
    have hm1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ B (q.1 - q.2.1) q.2.2) := by
      refine Measurable.mul ?_ ?_
      · exact ((continuous_norm.comp
          (continuous_fst.sub (continuous_fst.comp continuous_snd))).measurable).pow_const γ
      · refine (measurable_symCutoffProfile b).comp ?_
        exact ((((continuous_fst.sub (continuous_fst.comp continuous_snd)).inner
          (continuous_snd.comp continuous_snd)).measurable).div
          (continuous_norm.comp (continuous_fst.sub
            (continuous_fst.comp continuous_snd))).measurable)
    have hm2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVel q.1 q.2.1 q.2.2) := by
      have hc : Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          elasticPostVel q.1 q.2.1 q.2.2) := by
        simp only [elasticPostVel_apply]; fun_prop
      exact hc.measurable
    have hm3 : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVelStar q.1 q.2.1 q.2.2) := by
      have hc : Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          elasticPostVelStar q.1 q.2.1 q.2.2) := by
        simp only [elasticPostVelStar_apply]; fun_prop
      exact hc.measurable
    exact (hm1.mul (hf.comp hm2)).mul (hf.comp hm3)
  have hsm : StronglyMeasurable
      (fun v ↦ ∫ p, G v p ∂(volume.prod (sphereSurfaceMeasure d))) :=
    hmG.stronglyMeasurable.integral_prod_right
  have heq : boltzmannGainOp B f =
      fun v ↦ ∫ p, G v p ∂(volume.prod (sphereSurfaceMeasure d)) := by
    ext v
    rw [boltzmannGainOp_apply]
    exact (integral_prod (fun p ↦ G v p) (hgain v)).symm
  rw [heq]
  exact hsm.aestronglyMeasurable

lemma aestronglyMeasurable_boltzmannLossOp {d : ℕ}
    {γ : ℝ} {b : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable
      (boltzmannLossOp (gradCutoffKernel γ (symCutoffProfile b)) f) volume := by
  let B := gradCutoffKernel (d := d) γ (symCutoffProfile b)
  have hmB : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ B (q.1.1 - q.1.2) q.2) :=
    measurable_triple_symKernel d γ b
  have hm_ang : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      boltzmannAngularIntegral B (p.1 - p.2)) :=
    hmB.stronglyMeasurable.integral_prod_right.measurable
  have hm_ker : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      boltzmannLossInnerIntegrand B f p.1 p.2) :=
    hm_ang.mul (hf.comp measurable_snd)
  have hsm_int : StronglyMeasurable
      (fun v ↦ ∫ vStar, boltzmannLossInnerIntegrand B f v vStar) :=
    hm_ker.stronglyMeasurable.integral_prod_right
  have heq : boltzmannLossOp B f =
      fun v ↦ f v * ∫ vStar, boltzmannLossInnerIntegrand B f v vStar := by
    ext v; exact boltzmannLossOp_apply B f v
  rw [heq]
  exact (hf.aestronglyMeasurable).mul hsm_int.aestronglyMeasurable

lemma boltzmannGainLoss_abs_le_of_exp {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {K_ker : ℝ}
    (hK_ker : ∀ vStar : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
          Real.exp (-‖p.1‖ ^ 2 / 8)) (volume.prod (sphereSurfaceMeasure d)) ∧
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          gradCutoffKernel γ (symCutoffProfile b) (vStar - p.1) p.2 *
            Real.exp (-‖p.1‖ ^ 2 / 8) ∂(volume.prod (sphereSurfaceMeasure d)) ≤
        K_ker * (1 + ‖vStar‖ ^ 2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C_f : ℝ} (_hCf : 0 ≤ C_f)
    (hf_bd : ∀ w, |f w| ≤ C_f * Real.exp (-‖w‖ ^ 2 / 4))
    (v : EuclideanSpace ℝ (Fin d))
    (hgain : Integrable (boltzmannGainInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b)) f v)
      (volume.prod (sphereSurfaceMeasure d)))
    (hloss : Integrable (boltzmannLossInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b)) f v)
      volume) :
    |boltzmannGainOp (gradCutoffKernel γ (symCutoffProfile b)) f v| ≤
      C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) ∧
    |boltzmannLossOp (gradCutoffKernel γ (symCutoffProfile b)) f v| ≤
      C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) := by
  let B := gradCutoffKernel (d := d) γ (symCutoffProfile b)
  have hker_int := (hK_ker v).1
  have hker_le := (hK_ker v).2
  have hexp_le : ∀ w : EuclideanSpace ℝ (Fin d),
      Real.exp (-‖w‖ ^ 2 / 4) ≤ Real.exp (-‖w‖ ^ 2 / 8) := fun w ↦
    Real.exp_le_exp.mpr (by linarith [sq_nonneg ‖w‖])
  refine ⟨?_, ?_⟩
  · have heq_gain : boltzmannGainOp B f v =
        ∫ p, boltzmannGainInnerIntegrand B f v p ∂(volume.prod (sphereSurfaceMeasure d)) := by
      rw [boltzmannGainOp_apply]
      exact (integral_prod (fun p ↦ boltzmannGainInnerIntegrand B f v p) hgain).symm
    rw [heq_gain]
    have h1 : ‖∫ p, boltzmannGainInnerIntegrand B f v p
          ∂(volume.prod (sphereSurfaceMeasure d))‖ ≤
        ∫ p, ‖boltzmannGainInnerIntegrand B f v p‖
          ∂(volume.prod (sphereSurfaceMeasure d)) :=
      norm_integral_le_integral_norm _
    have hdom_g : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (C_f ^ 2 * Real.exp (-‖v‖ ^ 2 / 4)) *
          (B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)))
        (volume.prod (sphereSurfaceMeasure d)) :=
      hker_int.const_mul _
    have hpt_g : ∀ᵐ p ∂(volume.prod (sphereSurfaceMeasure d)),
        ‖boltzmannGainInnerIntegrand B f v p‖ ≤
          (C_f ^ 2 * Real.exp (-‖v‖ ^ 2 / 4)) *
            (B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)) := by
      filter_upwards [ae_norm_eq_one_prod_sphere] with p hp2
      dsimp only [boltzmannGainInnerIntegrand_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (gradCutoffKernel_sym_nonneg γ b _ _)]
      have hcons := norm_sq_elasticPostVel_add_norm_sq v p.1 hp2
      have hf1 := hf_bd (elasticPostVel v p.1 p.2)
      have hf2 := hf_bd (elasticPostVelStar v p.1 p.2)
      have hexp_prod : Real.exp (-‖elasticPostVel v p.1 p.2‖ ^ 2 / 4) *
            Real.exp (-‖elasticPostVelStar v p.1 p.2‖ ^ 2 / 4) =
          Real.exp (-‖v‖ ^ 2 / 4) * Real.exp (-‖p.1‖ ^ 2 / 4) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith
      calc B (v - p.1) p.2 * |f (elasticPostVel v p.1 p.2)| *
            |f (elasticPostVelStar v p.1 p.2)|
          ≤ B (v - p.1) p.2 * (C_f * Real.exp (-‖elasticPostVel v p.1 p.2‖ ^ 2 / 4)) *
              (C_f * Real.exp (-‖elasticPostVelStar v p.1 p.2‖ ^ 2 / 4)) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hf1 (gradCutoffKernel_sym_nonneg γ b _ _))
              hf2 (abs_nonneg _)
              (mul_nonneg (gradCutoffKernel_sym_nonneg γ b _ _) (by positivity))
        _ = (C_f ^ 2 * Real.exp (-‖v‖ ^ 2 / 4)) *
              (B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 4)) := by
            calc B (v - p.1) p.2 * (C_f * Real.exp (-‖elasticPostVel v p.1 p.2‖ ^ 2 / 4)) *
                  (C_f * Real.exp (-‖elasticPostVelStar v p.1 p.2‖ ^ 2 / 4))
                = C_f ^ 2 * B (v - p.1) p.2 *
                    (Real.exp (-‖elasticPostVel v p.1 p.2‖ ^ 2 / 4) *
                      Real.exp (-‖elasticPostVelStar v p.1 p.2‖ ^ 2 / 4)) := by ring
              _ = C_f ^ 2 * B (v - p.1) p.2 *
                    (Real.exp (-‖v‖ ^ 2 / 4) * Real.exp (-‖p.1‖ ^ 2 / 4)) := by
                  rw [hexp_prod]
              _ = (C_f ^ 2 * Real.exp (-‖v‖ ^ 2 / 4)) *
                    (B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 4)) := by ring
        _ ≤ (C_f ^ 2 * Real.exp (-‖v‖ ^ 2 / 4)) *
              (B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (hexp_le p.1) (gradCutoffKernel_sym_nonneg γ b _ _)
    rw [Real.norm_eq_abs] at h1
    calc |∫ p, boltzmannGainInnerIntegrand B f v p ∂(volume.prod (sphereSurfaceMeasure d))|
        ≤ ∫ p, ‖boltzmannGainInnerIntegrand B f v p‖
            ∂(volume.prod (sphereSurfaceMeasure d)) := h1
      _ ≤ ∫ p, (C_f ^ 2 * Real.exp (-‖v‖ ^ 2 / 4)) *
            (B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8))
            ∂(volume.prod (sphereSurfaceMeasure d)) :=
          integral_mono_ae hgain.norm hdom_g hpt_g
      _ = (C_f ^ 2 * Real.exp (-‖v‖ ^ 2 / 4)) *
            ∫ p, B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)
              ∂(volume.prod (sphereSurfaceMeasure d)) := integral_const_mul _ _
      _ ≤ (C_f ^ 2 * Real.exp (-‖v‖ ^ 2 / 4)) * (K_ker * (1 + ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hker_le (by positivity)
      _ = C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) := by ring
  · rw [boltzmannLossOp_apply, abs_mul]
    have hnorm_i : ‖∫ vStar, boltzmannLossInnerIntegrand B f v vStar‖ ≤
        ∫ vStar, ‖boltzmannLossInnerIntegrand B f v vStar‖ :=
      norm_integral_le_integral_norm _
    rw [Real.norm_eq_abs] at hnorm_i
    have hdom_l : Integrable (fun vStar ↦
        C_f * (∫ (uω : EuclideanSpace ℝ (Fin d)),
          B (v - vStar) uω * Real.exp (-‖vStar‖ ^ 2 / 8) ∂sphereSurfaceMeasure d))
        volume :=
      (hker_int.integral_prod_left).const_mul C_f
    have hpt_l : (fun vStar ↦ ‖boltzmannLossInnerIntegrand B f v vStar‖) ≤ᵐ[volume]
        fun vStar ↦
          C_f * (∫ (uω : EuclideanSpace ℝ (Fin d)),
            B (v - vStar) uω * Real.exp (-‖vStar‖ ^ 2 / 8) ∂sphereSurfaceMeasure d) := by
      filter_upwards [ae_ne_volume hd v] with vStar hv
      have hne : v - vStar ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      have hang := boltzmannAngularIntegral_gradCutoffKernel_sym (γ := γ) hd hb hne
      dsimp only [boltzmannLossInnerIntegrand_apply]
      rw [Real.norm_eq_abs, abs_mul, hang.2, abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _) (gradCutoffConst_pos hd hb).le), ← hang.2,
        boltzmannAngularIntegral_apply, ← integral_mul_const, ← integral_const_mul]
      refine le_of_eq_of_le (by ring) ?_
      refine integral_mono (hang.1.mul_const _) ((hang.1.mul_const _).const_mul _) fun uω ↦ ?_
      calc B (v - vStar) uω * |f vStar|
          ≤ B (v - vStar) uω * (C_f * Real.exp (-‖vStar‖ ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left (hf_bd vStar) (gradCutoffKernel_sym_nonneg γ b _ _)
        _ ≤ B (v - vStar) uω * (C_f * Real.exp (-‖vStar‖ ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hexp_le vStar) (by positivity))
              (gradCutoffKernel_sym_nonneg γ b _ _)
        _ = C_f * (B (v - vStar) uω * Real.exp (-‖vStar‖ ^ 2 / 8)) := by ring
    have hint_le : |∫ vStar, boltzmannLossInnerIntegrand B f v vStar| ≤
        C_f * K_ker * (1 + ‖v‖ ^ 2) := by
      calc |∫ vStar, boltzmannLossInnerIntegrand B f v vStar|
          ≤ ∫ vStar, ‖boltzmannLossInnerIntegrand B f v vStar‖ := hnorm_i
        _ ≤ ∫ vStar, C_f * (∫ (uω : EuclideanSpace ℝ (Fin d)),
              B (v - vStar) uω * Real.exp (-‖vStar‖ ^ 2 / 8)
                ∂sphereSurfaceMeasure d) := integral_mono_ae hloss.norm hdom_l hpt_l
        _ = C_f * ∫ p, B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)
              ∂(volume.prod (sphereSurfaceMeasure d)) := by
            rw [integral_const_mul,
              integral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                B (v - p.1) p.2 * Real.exp (-‖p.1‖ ^ 2 / 8)) hker_int]
        _ ≤ C_f * (K_ker * (1 + ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_left hker_le (by positivity)
        _ = C_f * K_ker * (1 + ‖v‖ ^ 2) := by ring
    calc |f v| * |∫ vStar, boltzmannLossInnerIntegrand B f v vStar|
        ≤ (C_f * Real.exp (-‖v‖ ^ 2 / 4)) * (C_f * K_ker * (1 + ‖v‖ ^ 2)) :=
          mul_le_mul (hf_bd v) hint_le (abs_nonneg _) (by positivity)
      _ = C_f ^ 2 * K_ker * (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖ ^ 2 / 4) := by ring

end CollisionGronwall

end MeasureTheory
