module

public import PaperLib.Analysis.CompressibleNavierStokes.HalfLineSpace
public import PaperLib.Analysis.CompressibleNavierStokes.ViscousShock.Profile

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exponential Tail Decay, Sobolev Regularity, and Spacetime Viscous Shock Waves

This module establishes explicit upstream and downstream exponential tail bounds for the smooth
viscous $1$-shock profile $(V, U)$, deduces half-line $L^2$ end-state matching
`MatchesHalfLineLp 2`, proves all-order whole-line $L^2(\mathbb{R}) \cap L^\infty(\mathbb{R})$
Sobolev regularity of every derivative $V^{(k)}, U^{(k)}$ ($k \ge 1$), and constructs the global
$C^\infty(\mathbb{R}^2)$ spacetime travelling wave $(v_{\mathrm{sh}}, u_{\mathrm{sh}})$ solving the
one-dimensional barotropic compressible Navier–Stokes equations in Lagrangian mass coordinates.

## Main declarations

- `viscousShockDecayLeft`, `viscousShockDecayLeft_pos`, `viscousShockDecayRight`,
  `viscousShockDecayRight_pos`, `viscousShockVolume_sub_left_le_exp`,
  `viscousShockVolume_sub_right_le_exp`
- `matchesHalfLineLp_two_viscousShockVolume`, `matchesHalfLineLp_two_viscousShockVelocity`,
  `memLp_iteratedDeriv_viscousShockVolume`, `exists_abs_iteratedDeriv_viscousShockVolume_le`,
  `memLp_iteratedDeriv_viscousShockVelocity`, `exists_abs_iteratedDeriv_viscousShockVelocity_le`
- `viscousShockWaveVolume`, `viscousShockWaveVelocity`, `viscousShockWaveVolume_mem_Ioo`,
  `contDiff_viscousShockWaveVolume`, `contDiff_viscousShockWaveVelocity`,
  `viscousShockWave_mass_pde`, `viscousShockWave_momentum_pde`
-/

@[expose] public section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

section ViscousShockWave

private lemma midpoint_mem_Ioo {v_minus v_plus : ℝ} (hvm : v_plus < v_minus) :
    (v_minus + v_plus) / 2 ∈ Ioo v_plus v_minus := ⟨by linarith, by linarith⟩

private lemma integral_inv_sub_left {a b v_minus : ℝ} (hab : a ≤ b) (hb : b < v_minus) :
    (∫ s in a..b, (v_minus - s)⁻¹) = Real.log ((v_minus - a) / (v_minus - b)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x ↦ x⁻¹) v_minus,
    integral_inv_of_pos (sub_pos.mpr hb) (sub_pos.mpr (lt_of_le_of_lt hab hb))]

private lemma integral_inv_sub_right {v_plus a b : ℝ} (ha : v_plus < a) (hab : a ≤ b) :
    (∫ s in a..b, (s - v_plus)⁻¹) = Real.log ((b - v_plus) / (a - v_plus)) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x⁻¹) v_plus,
    integral_inv_of_pos (sub_pos.mpr ha) (sub_pos.mpr (lt_of_lt_of_le ha hab))]

private lemma intervalIntegrable_const_mul_inv_sub_left {a b v_minus : ℝ} (c : ℝ) (hab : a ≤ b)
    (hb : b < v_minus) : IntervalIntegrable (fun s ↦ c * (v_minus - s)⁻¹) volume a b := by
  refine ((ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) ?_).const_mul c
    ).intervalIntegrable
  rw [uIcc_of_le hab]; exact fun s hs ↦ (sub_pos.mpr (lt_of_le_of_lt hs.2 hb)).ne'

private lemma intervalIntegrable_const_mul_inv_sub_right {v_plus a b : ℝ} (c : ℝ) (ha : v_plus < a)
    (hab : a ≤ b) : IntervalIntegrable (fun s ↦ c * (s - v_plus)⁻¹) volume a b := by
  refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_).const_mul c
    ).intervalIntegrable
  rw [uIcc_of_le hab]; exact fun s hs ↦ (sub_pos.mpr (lt_of_lt_of_le ha hs.1)).ne'

private lemma le_inv_mul_log_div_iff {c d₀ d y : ℝ} (hc : 0 < c) (hd₀ : 0 < d₀) (hd : 0 < d) :
    y ≤ c⁻¹ * Real.log (d₀ / d) ↔ d ≤ d₀ * Real.exp (-c * y) := by
  rw [← mul_le_mul_iff_right₀ hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
    Real.le_log_iff_exp_le (div_pos hd₀ hd), le_div_iff₀ hd, mul_comm (Real.exp _),
    ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, neg_mul]

/-- Upstream exponential decay rate $\kappa_- > 0$ as $\xi \to -\infty$. -/
noncomputable def viscousShockDecayLeft (γ α v_minus v_plus : ℝ) : ℝ :=
  (((v_minus + v_plus) / 2) ^ (α + 1) / (-lagrangianShockSpeed1 γ v_minus v_plus * γ)) *
    (-(lagrangianShockSpeed1 γ v_minus v_plus ^ 2 * ((v_minus + v_plus) / 2 - v_minus) +
      polytropicPressure γ ((v_minus + v_plus) / 2) - polytropicPressure γ v_minus) /
        (v_minus - (v_minus + v_plus) / 2))

/-- Pointwise evaluation of the upstream exponential decay rate `viscousShockDecayLeft`. -/
@[simp, grind =]
theorem viscousShockDecayLeft_apply (γ α v_minus v_plus : ℝ) :
    viscousShockDecayLeft γ α v_minus v_plus = (((v_minus + v_plus) / 2) ^ (α + 1) /
      (-lagrangianShockSpeed1 γ v_minus v_plus * γ)) * (-(lagrangianShockSpeed1 γ v_minus v_plus ^ 2
        * ((v_minus + v_plus) / 2 - v_minus) + polytropicPressure γ ((v_minus + v_plus) / 2) -
          polytropicPressure γ v_minus) / (v_minus - (v_minus + v_plus) / 2)) := rfl

/-- Strict positivity $\kappa_- > 0$ of `viscousShockDecayLeft` for $\gamma > 0$ and
$0 < v_+ < v_-$. -/
theorem viscousShockDecayLeft_pos {γ v_minus v_plus : ℝ} (α : ℝ) (hγ : 0 < γ) (hvp : 0 < v_plus)
    (hvm : v_plus < v_minus) :
    0 < viscousShockDecayLeft γ α v_minus v_plus := by
  have hmid := midpoint_mem_Ioo hvm
  rw [viscousShockDecayLeft_apply, lagrangianShockSpeed1_sq hγ hvp hvm]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos (hvp.trans hmid.1) _)
      (mul_pos (neg_pos.mpr (lagrangianShockSpeed1_neg hγ hvp hvm)) hγ))
    (div_pos (neg_pos.mpr (polytropicPressure_secant_defect_neg hγ hvp hmid)) (sub_pos.mpr hmid.2))

/-- Downstream exponential decay rate $\kappa_+ > 0$ as $\xi \to +\infty$. -/
noncomputable def viscousShockDecayRight (γ α v_minus v_plus : ℝ) : ℝ :=
  (v_plus ^ (α + 1) / (-lagrangianShockSpeed1 γ v_minus v_plus * γ)) *
    (-(lagrangianShockSpeed1 γ v_minus v_plus ^ 2 * ((v_minus + v_plus) / 2 - v_minus) +
        polytropicPressure γ ((v_minus + v_plus) / 2) - polytropicPressure γ v_minus) /
      ((v_minus + v_plus) / 2 - v_plus))

/-- Pointwise evaluation of the downstream exponential decay rate `viscousShockDecayRight`. -/
@[simp, grind =]
theorem viscousShockDecayRight_apply (γ α v_minus v_plus : ℝ) :
    viscousShockDecayRight γ α v_minus v_plus = (v_plus ^ (α + 1) /
      (-lagrangianShockSpeed1 γ v_minus v_plus * γ)) * (-(lagrangianShockSpeed1 γ v_minus v_plus ^ 2
        * ((v_minus + v_plus) / 2 - v_minus) + polytropicPressure γ ((v_minus + v_plus) / 2) -
          polytropicPressure γ v_minus) / ((v_minus + v_plus) / 2 - v_plus)) := rfl

/-- Strict positivity $\kappa_+ > 0$ of `viscousShockDecayRight` for $\gamma > 0$ and
$0 < v_+ < v_-$. -/
theorem viscousShockDecayRight_pos {γ v_minus v_plus : ℝ} (α : ℝ) (hγ : 0 < γ) (hvp : 0 < v_plus)
    (hvm : v_plus < v_minus) :
    0 < viscousShockDecayRight γ α v_minus v_plus := by
  have hmid := midpoint_mem_Ioo hvm
  rw [viscousShockDecayRight_apply, lagrangianShockSpeed1_sq hγ hvp hvm]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hvp _)
      (mul_pos (neg_pos.mpr (lagrangianShockSpeed1_neg hγ hvp hvm)) hγ))
    (div_pos (neg_pos.mpr (polytropicPressure_secant_defect_neg hγ hvp hmid)) (sub_pos.mpr hmid.1))

/-- Explicit upstream exponential tail bound: for $\xi \le 0$,
$v_- - V(\xi) \le \frac{v_- - v_+}{2} e^{\kappa_- \xi}$. -/
theorem viscousShockVolume_sub_left_le_exp {γ α v_minus v_plus ξ : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (hξ : ξ ≤ 0) :
    v_minus - viscousShockVolume γ α v_minus v_plus ξ ≤
      ((v_minus - v_plus) / 2) * Real.exp (viscousShockDecayLeft γ α v_minus v_plus * ξ) := by
  let v_mid := (v_minus + v_plus) / 2
  let v := viscousShockVolume γ α v_minus v_plus ξ
  let κ := viscousShockDecayLeft γ α v_minus v_plus
  have hκ_pos := viscousShockDecayLeft_pos α hγ hvp hvm
  have hmid := midpoint_mem_Ioo hvm
  have hv_Ioo := viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ
  have hv_ge : v_mid ≤ v := by
    dsimp only [v_mid, v]; rw [← viscousShockVolume_zero hγ hα hvp hvm]
    exact (strictAnti_viscousShockVolume hγ hα hvp hvm).antitone hξ
  have hden_pos : 0 < -lagrangianShockSpeed1 γ v_minus v_plus * γ :=
    mul_pos (neg_pos.mpr (lagrangianShockSpeed1_neg hγ hvp hvm)) hγ
  have hlower : ∀ s ∈ Icc v_mid v,
      κ * (v_minus - s) ≤ -viscousShockVectorField γ α v_minus v_plus s := fun s hs ↦ by
    have hs_Ico : s ∈ Ico v_mid v_minus := ⟨hs.1, lt_of_le_of_lt hs.2 hv_Ioo.2⟩
    have hpow := Real.rpow_le_rpow (hvp.trans hmid.1).le hs.1 (by linarith : 0 ≤ α + 1)
    have hsec := mul_le_mul_of_nonneg_right
      (polytropicPressure_secant_defect_div_le_left hγ hvp hmid.1 hs_Ico) (sub_pos.mpr hs_Ico.2).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hs_Ico.2).ne'] at hsec
    have hsec_nn := mul_nonneg (div_nonneg
      (neg_pos.mpr (polytropicPressure_secant_defect_neg hγ hvp hmid)).le (sub_pos.mpr hmid.2).le)
      (sub_pos.mpr hs_Ico.2).le
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hpow hden_pos.le) hsec hsec_nn
      (div_nonneg (Real.rpow_pos_of_pos (hvp.trans (lt_of_lt_of_le hmid.1 hs.1)) _).le hden_pos.le)
    dsimp only [κ, v_mid] at hmul ⊢
    rw [viscousShockDecayLeft_apply, viscousShockVectorField_apply,
      lagrangianShockSpeed1_sq hγ hvp hvm]
    linarith
  have hint_g := intervalIntegrable_inv_neg_viscousShockVectorField α hγ hvp hv_ge hmid.1 hv_Ioo.2
  have hint_rhs := intervalIntegrable_const_mul_inv_sub_left κ⁻¹ hv_ge hv_Ioo.2
  have hneg_ξ : -ξ = ∫ s in v_mid..v, (-viscousShockVectorField γ α v_minus v_plus s)⁻¹ := by
    rw [← viscousShockPhase_viscousShockVolume hγ hα hvp hvm ξ, viscousShockPhase_apply,
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ (inv_neg).symm
  have hint_le : -ξ ≤ κ⁻¹ * Real.log ((v_minus - v_mid) / (v_minus - v)) := by
    rw [hneg_ξ, ← integral_inv_sub_left hv_ge hv_Ioo.2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hv_ge hint_g hint_rhs fun s hs ↦ ?_
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hκ_pos (sub_pos.mpr (lt_of_le_of_lt hs.2 hv_Ioo.2))) (hlower s hs)
  have hb := (le_inv_mul_log_div_iff hκ_pos (sub_pos.mpr hmid.2) (sub_pos.mpr hv_Ioo.2)).mp hint_le
  rwa [show v_minus - (v_minus + v_plus) / 2 = (v_minus - v_plus) / 2 by ring,
    show -viscousShockDecayLeft γ α v_minus v_plus * -ξ =
      viscousShockDecayLeft γ α v_minus v_plus * ξ by ring] at hb

/-- Explicit downstream exponential tail bound: for $\xi \ge 0$,
$V(\xi) - v_+ \le \frac{v_- - v_+}{2} e^{-\kappa_+ \xi}$. -/
theorem viscousShockVolume_sub_right_le_exp {γ α v_minus v_plus ξ : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (hξ : 0 ≤ ξ) :
    viscousShockVolume γ α v_minus v_plus ξ - v_plus ≤
      ((v_minus - v_plus) / 2) * Real.exp (-viscousShockDecayRight γ α v_minus v_plus * ξ) := by
  let v_mid := (v_minus + v_plus) / 2
  let v := viscousShockVolume γ α v_minus v_plus ξ
  let κ := viscousShockDecayRight γ α v_minus v_plus
  have hκ_pos := viscousShockDecayRight_pos α hγ hvp hvm
  have hmid := midpoint_mem_Ioo hvm
  have hv_Ioo := viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ
  have hv_le : v ≤ v_mid := by
    dsimp only [v_mid, v]; rw [← viscousShockVolume_zero hγ hα hvp hvm]
    exact (strictAnti_viscousShockVolume hγ hα hvp hvm).antitone hξ
  have hden_pos : 0 < -lagrangianShockSpeed1 γ v_minus v_plus * γ :=
    mul_pos (neg_pos.mpr (lagrangianShockSpeed1_neg hγ hvp hvm)) hγ
  have hlower : ∀ s ∈ Icc v v_mid,
      κ * (s - v_plus) ≤ -viscousShockVectorField γ α v_minus v_plus s := fun s hs ↦ by
    have hs_Ioc : s ∈ Ioc v_plus v_mid := ⟨lt_of_lt_of_le hv_Ioo.1 hs.1, hs.2⟩
    have hpow := Real.rpow_le_rpow hvp.le hs_Ioc.1.le (by linarith : 0 ≤ α + 1)
    have hsec := mul_le_mul_of_nonneg_right
      (polytropicPressure_secant_defect_div_le_right hγ hvp hmid.2 hs_Ioc) (sub_pos.mpr hs_Ioc.1).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hs_Ioc.1).ne'] at hsec
    have hsec_nn := mul_nonneg (div_nonneg
      (neg_pos.mpr (polytropicPressure_secant_defect_neg hγ hvp hmid)).le (sub_pos.mpr hmid.1).le)
      (sub_pos.mpr hs_Ioc.1).le
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hpow hden_pos.le) hsec hsec_nn
      (div_nonneg (Real.rpow_pos_of_pos (hvp.trans hs_Ioc.1) _).le hden_pos.le)
    dsimp only [κ, v_mid] at hmul ⊢
    rw [viscousShockDecayRight_apply, viscousShockVectorField_apply,
      lagrangianShockSpeed1_sq hγ hvp hvm]
    linarith
  have hint_g := intervalIntegrable_inv_neg_viscousShockVectorField α hγ hvp hv_le hv_Ioo.1 hmid.2
  have hint_rhs := intervalIntegrable_const_mul_inv_sub_right κ⁻¹ hv_Ioo.1 hv_le
  have hpos_ξ : ξ = ∫ s in v..v_mid, (-viscousShockVectorField γ α v_minus v_plus s)⁻¹ := by
    rw [← viscousShockPhase_viscousShockVolume hγ hα hvp hvm ξ, viscousShockPhase_apply,
      intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ inv_neg.symm
  have hint_le : ξ ≤ κ⁻¹ * Real.log ((v_mid - v_plus) / (v - v_plus)) := by
    rw [hpos_ξ, ← integral_inv_sub_right hv_Ioo.1 hv_le, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hv_le hint_g hint_rhs fun s hs ↦ ?_
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hκ_pos (sub_pos.mpr (lt_of_lt_of_le hv_Ioo.1 hs.1))) (hlower s hs)
  have hb := (le_inv_mul_log_div_iff hκ_pos (sub_pos.mpr hmid.1) (sub_pos.mpr hv_Ioo.1)).mp hint_le
  rwa [show (v_minus + v_plus) / 2 - v_plus = (v_minus - v_plus) / 2 by ring] at hb

/-- Half-line $L^2$ end-state matching $V \in \mathcal{E}_2(v_-, v_+)$ of `viscousShockVolume`. -/
theorem matchesHalfLineLp_two_viscousShockVolume {γ α v_minus v_plus : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    MatchesHalfLineLp 2 v_minus v_plus (viscousShockVolume γ α v_minus v_plus) := by
  refine matchesHalfLineLp_two_of_exp_decay
    (C_minus := (v_minus - v_plus) / 2) (C_plus := (v_minus - v_plus) / 2)
    (continuous_viscousShockVolume hγ hα hvp hvm).aestronglyMeasurable
    (viscousShockDecayLeft_pos α hγ hvp hvm) (viscousShockDecayRight_pos α hγ hvp hvm)
    (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_)
  · have hmem := viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hmem.2)]
    exact viscousShockVolume_sub_left_le_exp hγ hα hvp hvm hξ
  · have hmem := viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ
    rw [abs_of_pos (sub_pos.mpr hmem.1)]
    exact viscousShockVolume_sub_right_le_exp hγ hα hvp hvm hξ

/-- Half-line $L^2$ end-state matching $U \in \mathcal{E}_2(u_-, u_{1,+}(\gamma, v_-, u_-, v_+))$
of `viscousShockVelocity`. -/
theorem matchesHalfLineLp_two_viscousShockVelocity {γ α v_minus v_plus : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (u_minus : ℝ) :
    MatchesHalfLineLp 2 u_minus (lagrangianShockVelocity1 γ v_minus u_minus v_plus)
      (viscousShockVelocity γ α v_minus u_minus v_plus) := by
  have hV := matchesHalfLineLp_two_viscousShockVolume hγ hα hvp hvm
  rw [matchesHalfLineLp_iff]
  constructor
  · refine (memLp_congr_ae ?_).mpr
      (hV.memLp_left.const_mul (-lagrangianShockSpeed1 γ v_minus v_plus))
    exact Eventually.of_forall fun ξ ↦ by simp only [viscousShockVelocity_apply]; ring
  · refine (memLp_congr_ae ?_).mpr
      (hV.memLp_right.const_mul (-lagrangianShockSpeed1 γ v_minus v_plus))
    exact Eventually.of_forall fun ξ ↦ by
      simp only [viscousShockVelocity_apply, lagrangianShockVelocity1_apply]; ring

private lemma memLp_and_bdd_deriv_viscousShockVolume {γ α v_minus v_plus : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    MemLp (deriv (viscousShockVolume γ α v_minus v_plus)) 2 volume ∧
      ∃ B > 0, ∀ ξ : ℝ, |deriv (viscousShockVolume γ α v_minus v_plus) ξ| ≤ B := by
  let Cm := shockEndpointRateLeft γ α v_minus v_plus
  let Cp := shockEndpointRateRight γ α v_minus v_plus
  let A := (v_minus - v_plus) / 2
  have hCm_pos : 0 < Cm := shockEndpointRateLeft_pos α hγ hvp hvm
  have hCp_pos : 0 < Cp := shockEndpointRateRight_pos α hγ hvp hvm
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hd_cont : Continuous (deriv (viscousShockVolume γ α v_minus v_plus)) :=
    (contDiff_viscousShockVolume hγ hα hvp hvm).continuous_deriv (by simp)
  have hleft_pt : ∀ ξ : ℝ, ξ ≤ 0 → |deriv (viscousShockVolume γ α v_minus v_plus) ξ| ≤
      (Cm * A) * Real.exp (viscousShockDecayLeft γ α v_minus v_plus * ξ) := by
    intro ξ hξ
    have hmem := viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ
    rw [deriv_viscousShockVolume hγ hα hvp hvm ξ,
      abs_of_neg (viscousShockVectorField_neg hγ hvp hmem), mul_assoc]
    exact (neg_viscousShockVectorField_le_left hγ hα hvp hmem).trans
      (mul_le_mul_of_nonneg_left (viscousShockVolume_sub_left_le_exp hγ hα hvp hvm hξ) hCm_pos.le)
  have hright_pt : ∀ ξ : ℝ, 0 ≤ ξ → |deriv (viscousShockVolume γ α v_minus v_plus) ξ| ≤
      (Cp * A) * Real.exp (-viscousShockDecayRight γ α v_minus v_plus * ξ) := by
    intro ξ hξ
    have hmem := viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ
    rw [deriv_viscousShockVolume hγ hα hvp hvm ξ,
      abs_of_neg (viscousShockVectorField_neg hγ hvp hmem), mul_assoc]
    exact (neg_viscousShockVectorField_le_right hγ hα hvp hmem).trans
      (mul_le_mul_of_nonneg_left (viscousShockVolume_sub_right_le_exp hγ hα hvp hvm hξ) hCp_pos.le)
  have hmatch := matchesHalfLineLp_two_of_exp_decay (a_minus := 0) (a_plus := 0)
    hd_cont.aestronglyMeasurable
    (viscousShockDecayLeft_pos α hγ hvp hvm) (viscousShockDecayRight_pos α hγ hvp hvm)
    (fun ξ hξ ↦ by simpa only [sub_zero] using hleft_pt ξ hξ)
    (fun ξ hξ ↦ by simpa only [sub_zero] using hright_pt ξ hξ)
  refine ⟨memLp_volume_of_memLp_Iic_Ici (by simpa only [sub_zero] using hmatch.memLp_left)
      (by simpa only [sub_zero] using hmatch.memLp_right),
    max (Cm * A) (Cp * A), lt_max_of_lt_left (mul_pos hCm_pos hA_pos), fun ξ ↦ ?_⟩
  rcases le_or_gt ξ 0 with hξ | hξ
  · exact (hleft_pt ξ hξ).trans ((mul_le_of_le_one_right (mul_pos hCm_pos hA_pos).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
        (viscousShockDecayLeft_pos α hγ hvp hvm).le hξ))).trans (le_max_left _ _))
  · exact (hright_pt ξ hξ.le).trans ((mul_le_of_le_one_right (mul_pos hCp_pos hA_pos).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (viscousShockDecayRight_pos α hγ hvp hvm).le) hξ.le))).trans
      (le_max_right _ _))

private noncomputable def viscousShockDerivFactor (γ α v_minus v_plus : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | m + 1 => fun v ↦
      deriv (viscousShockDerivFactor γ α v_minus v_plus m) v *
        viscousShockVectorField γ α v_minus v_plus v +
      viscousShockDerivFactor γ α v_minus v_plus m v *
        deriv (viscousShockVectorField γ α v_minus v_plus) v

private lemma contDiffOn_viscousShockDerivFactor (γ α v_minus v_plus : ℝ) (m : ℕ) :
    ContDiffOn ℝ ∞ (viscousShockDerivFactor γ α v_minus v_plus m) (Ioi 0) := by
  induction m with
  | zero => exact contDiffOn_const
  | succ m ih =>
    have hG : ContDiffOn ℝ ∞ (viscousShockVectorField γ α v_minus v_plus) (Ioi 0) :=
      contDiffOn_viscousShockVectorField γ α v_minus v_plus
    exact ((ih.deriv_of_isOpen isOpen_Ioi (by simp)).mul hG).add
      (ih.mul (hG.deriv_of_isOpen isOpen_Ioi (by simp)))

private lemma iteratedDeriv_succ_viscousShockVolume {γ α v_minus v_plus : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (m : ℕ) :
    iteratedDeriv (m + 1) (viscousShockVolume γ α v_minus v_plus) =
      fun ξ ↦ viscousShockDerivFactor γ α v_minus v_plus m
        (viscousShockVolume γ α v_minus v_plus ξ) *
        deriv (viscousShockVolume γ α v_minus v_plus) ξ := by
  induction m with
  | zero => ext ξ; simp [viscousShockDerivFactor, iteratedDeriv_succ, iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]; ext ξ
    let V := viscousShockVolume γ α v_minus v_plus
    let P := viscousShockDerivFactor γ α v_minus v_plus m
    let G := viscousShockVectorField γ α v_minus v_plus
    have hV_pos : V ξ ∈ Ioi (0 : ℝ) := hvp.trans (viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ).1
    have hdV : HasDerivAt V (deriv V ξ) ξ := by
      rw [deriv_viscousShockVolume hγ hα hvp hvm ξ]
      exact hasDerivAt_viscousShockVolume hγ hα hvp hvm ξ
    have hdP : HasDerivAt P (deriv P (V ξ)) (V ξ) :=
      ((contDiffOn_viscousShockDerivFactor γ α v_minus v_plus m).differentiableOn (by simp)
        |>.differentiableAt (Ioi_mem_nhds hV_pos)).hasDerivAt
    have hdG : HasDerivAt G (deriv G (V ξ)) (V ξ) :=
      ((contDiffOn_viscousShockVectorField γ α v_minus v_plus (n := ∞)).differentiableOn (by simp)
        |>.differentiableAt (Ioi_mem_nhds hV_pos)).hasDerivAt
    have hfun : (fun η ↦ P (V η) * deriv V η) = fun η ↦ P (V η) * G (V η) := by
      ext η; rw [deriv_viscousShockVolume hγ hα hvp hvm η]
    have hprod : HasDerivAt (fun η ↦ P (V η) * G (V η))
        ((deriv P (V ξ) * deriv V ξ) * G (V ξ) +
          P (V ξ) * (deriv G (V ξ) * deriv V ξ)) ξ :=
      (hdP.comp ξ hdV).mul (hdG.comp ξ hdV)
    rw [hfun, hprod.deriv, deriv_viscousShockVolume hγ hα hvp hvm ξ]
    simp only [viscousShockDerivFactor, P, G, V]; ring

private lemma exists_iteratedDeriv_viscousShockVolume_le_mul_deriv {γ α v_minus v_plus : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hvp : 0 < v_plus) (hvm : v_plus < v_minus) {k : ℕ} (hk : 1 ≤ k) :
    ∃ K > 0, ∀ ξ : ℝ,
      |iteratedDeriv k (viscousShockVolume γ α v_minus v_plus) ξ| ≤
        K * |deriv (viscousShockVolume γ α v_minus v_plus) ξ| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiffOn_viscousShockDerivFactor γ α v_minus v_plus m).continuousOn.mono
      fun _ hs ↦ lt_of_lt_of_le hvp hs.1)
  let K := max C 0 + 1
  refine ⟨K, by positivity, fun ξ ↦ ?_⟩
  rw [iteratedDeriv_succ_viscousShockVolume hγ hα hvp hvm m, abs_mul]
  have h1 := hC _ (Ioo_subset_Icc_self (viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ))
  rw [Real.norm_eq_abs] at h1
  exact mul_le_mul_of_nonneg_right (h1.trans ((le_max_left C 0).trans (by dsimp [K]; linarith)))
    (abs_nonneg _)

/-- All-order whole-line Sobolev regularity $V^{(k)} \in L^2(\mathbb{R}) \cap L^\infty(\mathbb{R})$
for every derivative order $k \ge 1$. -/
theorem memLp_iteratedDeriv_viscousShockVolume {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) {k : ℕ} (hk : 1 ≤ k) :
    MemLp (iteratedDeriv k (viscousShockVolume γ α v_minus v_plus)) 2 volume ∧
      MemLp (iteratedDeriv k (viscousShockVolume γ α v_minus v_plus)) ∞ volume := by
  obtain ⟨hd_lp, B, _, hd_bdd⟩ := memLp_and_bdd_deriv_viscousShockVolume hγ hα hvp hvm
  obtain ⟨K, hK_pos, hK⟩ := exists_iteratedDeriv_viscousShockVolume_le_mul_deriv hγ hα hvp hvm hk
  have hcont_k : Continuous (iteratedDeriv k (viscousShockVolume γ α v_minus v_plus)) :=
    (contDiff_viscousShockVolume hγ hα hvp hvm).continuous_iteratedDeriv k (by simp)
  refine ⟨(hd_lp.const_mul K).of_le hcont_k.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_),
    memLp_top_of_bound hcont_k.aestronglyMeasurable (K * B) (Eventually.of_forall fun ξ ↦ ?_)⟩
  · rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hK_pos]
    exact hK ξ
  · rw [Real.norm_eq_abs]
    exact (hK ξ).trans (mul_le_mul_of_nonneg_left (hd_bdd ξ) hK_pos.le)

/-- Uniform pointwise derivative bound $\sup_{\xi \in \mathbb{R}} |V^{(k)}(\xi)| \le B$ for every
order $k \ge 1$. -/
theorem exists_abs_iteratedDeriv_viscousShockVolume_le {γ α v_minus v_plus : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (hvp : 0 < v_plus) (hvm : v_plus < v_minus) {k : ℕ} (hk : 1 ≤ k) :
    ∃ B > 0, ∀ ξ : ℝ, |iteratedDeriv k (viscousShockVolume γ α v_minus v_plus) ξ| ≤ B := by
  obtain ⟨_, B, hB_pos, hd_bdd⟩ := memLp_and_bdd_deriv_viscousShockVolume hγ hα hvp hvm
  obtain ⟨K, hK_pos, hK⟩ := exists_iteratedDeriv_viscousShockVolume_le_mul_deriv hγ hα hvp hvm hk
  exact ⟨K * B, mul_pos hK_pos hB_pos, fun ξ ↦
    (hK ξ).trans (mul_le_mul_of_nonneg_left (hd_bdd ξ) hK_pos.le)⟩

private lemma iteratedDeriv_viscousShockVelocity_eq {γ α v_minus v_plus : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (u_minus : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (viscousShockVelocity γ α v_minus u_minus v_plus) =
      fun ξ ↦ -lagrangianShockSpeed1 γ v_minus v_plus *
        iteratedDeriv k (viscousShockVolume γ α v_minus v_plus) ξ := by
  have hfun : viscousShockVelocity γ α v_minus u_minus v_plus =
      fun ξ ↦ u_minus - lagrangianShockSpeed1 γ v_minus v_plus *
        (viscousShockVolume γ α v_minus v_plus ξ - v_minus) :=
    funext fun ξ ↦ viscousShockVelocity_apply γ α v_minus u_minus v_plus ξ
  rw [hfun]
  ext ξ
  have hcd : ContDiffAt ℝ k (viscousShockVolume γ α v_minus v_plus) ξ :=
    ((contDiff_viscousShockVolume hγ hα hvp hvm).of_le (by simp)).contDiffAt
  simp only [iteratedDeriv_const_sub hk, iteratedDeriv_neg, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sub hcd contDiffAt_const, iteratedDeriv_const, Nat.ne_zero_of_lt hk,
    ite_false, sub_zero, neg_mul]

/-- All-order whole-line Sobolev regularity $U^{(k)} \in L^2(\mathbb{R}) \cap L^\infty(\mathbb{R})$
for every derivative order $k \ge 1$. -/
theorem memLp_iteratedDeriv_viscousShockVelocity {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (u_minus : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    MemLp (iteratedDeriv k (viscousShockVelocity γ α v_minus u_minus v_plus)) 2 volume ∧
      MemLp (iteratedDeriv k (viscousShockVelocity γ α v_minus u_minus v_plus)) ∞ volume := by
  obtain ⟨h2, htop⟩ := memLp_iteratedDeriv_viscousShockVolume hγ hα hvp hvm hk
  rw [iteratedDeriv_viscousShockVelocity_eq hγ hα hvp hvm u_minus hk]
  exact ⟨h2.const_mul _, htop.const_mul _⟩

/-- Uniform pointwise derivative bound $\sup_{\xi \in \mathbb{R}} |U^{(k)}(\xi)| \le B$ for every
order $k \ge 1$. -/
theorem exists_abs_iteratedDeriv_viscousShockVelocity_le {γ α v_minus v_plus : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (u_minus : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ B > 0, ∀ ξ : ℝ,
      |iteratedDeriv k (viscousShockVelocity γ α v_minus u_minus v_plus) ξ| ≤ B := by
  obtain ⟨B, hB_pos, hB⟩ := exists_abs_iteratedDeriv_viscousShockVolume_le hγ hα hvp hvm hk
  have hσ_pos := neg_pos.mpr (lagrangianShockSpeed1_neg hγ hvp hvm)
  refine ⟨(-lagrangianShockSpeed1 γ v_minus v_plus) * B, mul_pos hσ_pos hB_pos, fun ξ ↦ ?_⟩
  rw [iteratedDeriv_viscousShockVelocity_eq hγ hα hvp hvm u_minus hk, abs_mul, abs_of_pos hσ_pos]
  exact mul_le_mul_of_nonneg_left (hB ξ) hσ_pos.le

/-- Spacetime viscous $1$-shock travelling-wave specific volume
$v_{\mathrm{sh}}(t, x) = V((x - \sigma_1 t)/\nu)$. -/
noncomputable def viscousShockWaveVolume (γ α ν v_minus v_plus : ℝ) (p : ℝ × ℝ) : ℝ :=
  viscousShockVolume γ α v_minus v_plus ((p.2 - lagrangianShockSpeed1 γ v_minus v_plus * p.1) / ν)

/-- Definitional equality for `viscousShockWaveVolume`. -/
theorem viscousShockWaveVolume_def (γ α ν v_minus v_plus : ℝ) :
    viscousShockWaveVolume γ α ν v_minus v_plus = fun p ↦ viscousShockVolume γ α v_minus v_plus
      ((p.2 - lagrangianShockSpeed1 γ v_minus v_plus * p.1) / ν) := rfl

/-- Pointwise evaluation of the spacetime viscous $1$-shock volume wave
`viscousShockWaveVolume`. -/
@[simp, grind =]
theorem viscousShockWaveVolume_apply (γ α ν v_minus v_plus : ℝ) (p : ℝ × ℝ) :
    viscousShockWaveVolume γ α ν v_minus v_plus p = viscousShockVolume γ α v_minus v_plus
      ((p.2 - lagrangianShockSpeed1 γ v_minus v_plus * p.1) / ν) := rfl

/-- Spacetime viscous $1$-shock travelling-wave fluid velocity
$u_{\mathrm{sh}}(t, x) = U((x - \sigma_1 t)/\nu)$. -/
noncomputable def viscousShockWaveVelocity (γ α ν v_minus u_minus v_plus : ℝ) (p : ℝ × ℝ) : ℝ :=
  viscousShockVelocity γ α v_minus u_minus v_plus
    ((p.2 - lagrangianShockSpeed1 γ v_minus v_plus * p.1) / ν)

/-- Definitional equality for `viscousShockWaveVelocity`. -/
theorem viscousShockWaveVelocity_def (γ α ν v_minus u_minus v_plus : ℝ) :
    viscousShockWaveVelocity γ α ν v_minus u_minus v_plus = fun p ↦
      viscousShockVelocity γ α v_minus u_minus v_plus
        ((p.2 - lagrangianShockSpeed1 γ v_minus v_plus * p.1) / ν) := rfl

/-- Pointwise evaluation of the spacetime viscous $1$-shock velocity wave
`viscousShockWaveVelocity`. -/
@[simp, grind =]
theorem viscousShockWaveVelocity_apply (γ α ν v_minus u_minus v_plus : ℝ) (p : ℝ × ℝ) :
    viscousShockWaveVelocity γ α ν v_minus u_minus v_plus p =
      viscousShockVelocity γ α v_minus u_minus v_plus
        ((p.2 - lagrangianShockSpeed1 γ v_minus v_plus * p.1) / ν) := rfl

/-- Strict two-sided specific-volume bounds $v_+ < v_{\mathrm{sh}}(t, x) < v_-$ across spacetime
$\mathbb{R}^2$. -/
theorem viscousShockWaveVolume_mem_Ioo {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (ν : ℝ) (p : ℝ × ℝ) :
    viscousShockWaveVolume γ α ν v_minus v_plus p ∈ Ioo v_plus v_minus :=
  viscousShockVolume_mem_Ioo hγ hα hvp hvm _

/-- Global spacetime smoothness $v_{\mathrm{sh}} \in C^\infty(\mathbb{R}^2)$ of
`viscousShockWaveVolume`. -/
theorem contDiff_viscousShockWaveVolume {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (ν : ℝ) :
    ContDiff ℝ ∞ (viscousShockWaveVolume γ α ν v_minus v_plus) :=
  (contDiff_viscousShockVolume hγ hα hvp hvm).comp
    ((contDiff_snd.sub (contDiff_const.mul contDiff_fst)).div_const ν)

/-- Global spacetime smoothness $u_{\mathrm{sh}} \in C^\infty(\mathbb{R}^2)$ of
`viscousShockWaveVelocity`. -/
theorem contDiff_viscousShockWaveVelocity {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (ν u_minus : ℝ) :
    ContDiff ℝ ∞ (viscousShockWaveVelocity γ α ν v_minus u_minus v_plus) :=
  (contDiff_viscousShockVelocity hγ hα hvp hvm u_minus).comp
    ((contDiff_snd.sub (contDiff_const.mul contDiff_fst)).div_const ν)

private lemma hasDerivAt_phase_time (γ ν v_minus v_plus x t : ℝ) :
    HasDerivAt (fun τ ↦ (x - lagrangianShockSpeed1 γ v_minus v_plus * τ) / ν)
      (-lagrangianShockSpeed1 γ v_minus v_plus / ν) t := by
  have h1 : HasDerivAt (fun τ ↦ x - lagrangianShockSpeed1 γ v_minus v_plus * τ)
      (0 - lagrangianShockSpeed1 γ v_minus v_plus * 1) t :=
    (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul _)
  exact (h1.div_const ν).congr_deriv (by ring)

private lemma hasDerivAt_phase_space (γ ν v_minus v_plus t x : ℝ) :
    HasDerivAt (fun y ↦ (y - lagrangianShockSpeed1 γ v_minus v_plus * t) / ν) (1 / ν) x :=
  ((hasDerivAt_id x).sub_const _).div_const ν

/-- Conservation of mass $\partial_t v_{\mathrm{sh}} - \partial_x u_{\mathrm{sh}} = 0$ on all of
$\mathbb{R}^2$ for the spacetime viscous $1$-shock travelling wave. -/
theorem viscousShockWave_mass_pde {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (ν u_minus : ℝ) (p : ℝ × ℝ) :
    deriv (fun t ↦ viscousShockWaveVolume γ α ν v_minus v_plus (t, p.2)) p.1 -
      deriv (fun x ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (p.1, x)) p.2 = 0 := by
  let ξ := (p.2 - lagrangianShockSpeed1 γ v_minus v_plus * p.1) / ν
  have hdV : HasDerivAt (fun t ↦ viscousShockWaveVolume γ α ν v_minus v_plus (t, p.2))
      (deriv (viscousShockVolume γ α v_minus v_plus) ξ *
        (-lagrangianShockSpeed1 γ v_minus v_plus / ν)) p.1 := by
    rw [deriv_viscousShockVolume hγ hα hvp hvm ξ]
    exact (hasDerivAt_viscousShockVolume hγ hα hvp hvm ξ).comp p.1
      (hasDerivAt_phase_time γ ν v_minus v_plus p.2 p.1)
  have hdU : HasDerivAt
      (fun x ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (p.1, x))
      (deriv (viscousShockVelocity γ α v_minus u_minus v_plus) ξ * (1 / ν)) p.2 := by
    rw [deriv_viscousShockVelocity hγ hα hvp hvm u_minus ξ]
    exact (hasDerivAt_viscousShockVelocity hγ hα hvp hvm u_minus ξ).comp p.2
      (hasDerivAt_phase_space γ ν v_minus v_plus p.1 p.2)
  rw [hdV.deriv, hdU.deriv, deriv_viscousShockVelocity hγ hα hvp hvm u_minus ξ]; ring

/-- Balance of momentum
$\partial_t u_{\mathrm{sh}} + \partial_x p_\gamma(v_{\mathrm{sh}}) =
\nu \partial_x \bigl(\frac{b_{\gamma,\alpha}(v_{\mathrm{sh}})}{v_{\mathrm{sh}}}
\partial_x u_{\mathrm{sh}}\bigr)$ on all of $\mathbb{R}^2$ for $\nu > 0$. -/
theorem viscousShockWave_momentum_pde {γ α ν v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hν : 0 < ν) (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (u_minus : ℝ) (p : ℝ × ℝ) :
    deriv (fun t ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (t, p.2)) p.1 +
      deriv (fun x ↦ polytropicPressure γ
        (viscousShockWaveVolume γ α ν v_minus v_plus (p.1, x))) p.2 =
    ν * deriv (fun x ↦
      (polytropicViscosity γ α (viscousShockWaveVolume γ α ν v_minus v_plus (p.1, x)) /
        viscousShockWaveVolume γ α ν v_minus v_plus (p.1, x)) *
      deriv (fun y ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (p.1, y)) x) p.2 := by
  let ξ := (p.2 - lagrangianShockSpeed1 γ v_minus v_plus * p.1) / ν
  let W : ℝ → ℝ := fun η ↦
    (polytropicViscosity γ α (viscousShockVolume γ α v_minus v_plus η) /
      viscousShockVolume γ α v_minus v_plus η) *
    deriv (viscousShockVelocity γ α v_minus u_minus v_plus) η
  have hdUt : HasDerivAt (fun t ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (t, p.2))
      (deriv (viscousShockVelocity γ α v_minus u_minus v_plus) ξ *
        (-lagrangianShockSpeed1 γ v_minus v_plus / ν)) p.1 := by
    rw [deriv_viscousShockVelocity hγ hα hvp hvm u_minus ξ]
    exact (hasDerivAt_viscousShockVelocity hγ hα hvp hvm u_minus ξ).comp p.1
      (hasDerivAt_phase_time γ ν v_minus v_plus p.2 p.1)
  have hV_pos := hvp.trans (viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ).1
  have hdpV_1d : HasDerivAt
      (fun η ↦ polytropicPressure γ (viscousShockVolume γ α v_minus v_plus η))
      (deriv (fun η ↦ polytropicPressure γ (viscousShockVolume γ α v_minus v_plus η)) ξ) ξ :=
    ((hasDerivAt_polytropicPressure γ hV_pos).comp ξ
      (hasDerivAt_viscousShockVolume hγ hα hvp hvm ξ)).differentiableAt.hasDerivAt
  have hdpx : HasDerivAt
      (fun x ↦ polytropicPressure γ (viscousShockWaveVolume γ α ν v_minus v_plus (p.1, x)))
      (deriv (fun η ↦ polytropicPressure γ (viscousShockVolume γ α v_minus v_plus η)) ξ *
        (1 / ν)) p.2 := by
    simp only [viscousShockWaveVolume_apply]
    exact hdpV_1d.comp p.2 (hasDerivAt_phase_space γ ν v_minus v_plus p.1 p.2)
  have hflux_eq : (fun x ↦
      (polytropicViscosity γ α (viscousShockWaveVolume γ α ν v_minus v_plus (p.1, x)) /
        viscousShockWaveVolume γ α ν v_minus v_plus (p.1, x)) *
      deriv (fun y ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (p.1, y)) x) =
      fun x ↦ (1 / ν) * W ((x - lagrangianShockSpeed1 γ v_minus v_plus * p.1) / ν) := by
    ext x
    let η := (x - lagrangianShockSpeed1 γ v_minus v_plus * p.1) / ν
    have hdUx : HasDerivAt
        (fun y ↦ viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (p.1, y))
        (deriv (viscousShockVelocity γ α v_minus u_minus v_plus) η * (1 / ν)) x := by
      rw [deriv_viscousShockVelocity hγ hα hvp hvm u_minus η]
      exact (hasDerivAt_viscousShockVelocity hγ hα hvp hvm u_minus η).comp x
        (hasDerivAt_phase_space γ ν v_minus v_plus p.1 x)
    rw [hdUx.deriv]; simp only [W, viscousShockWaveVolume_apply, η]; ring
  have hW_diff : DifferentiableAt ℝ W ξ := by
    dsimp only [W]; rw [viscousShockFlux_eq hγ hα hvp hvm u_minus]
    exact ((((hasDerivAt_viscousShockVolume hγ hα hvp hvm ξ).differentiableAt.sub_const
      v_minus).const_mul _).add hdpV_1d.differentiableAt).sub_const _
  have hdflux : HasDerivAt
      (fun x ↦ (1 / ν) * W ((x - lagrangianShockSpeed1 γ v_minus v_plus * p.1) / ν))
      ((1 / ν) * (deriv W ξ * (1 / ν))) p.2 :=
    (hW_diff.hasDerivAt.comp p.2 (hasDerivAt_phase_space γ ν v_minus v_plus p.1 p.2)).const_mul _
  rw [hdUt.deriv, hdpx.deriv, hflux_eq, hdflux.deriv]
  dsimp only [W]
  rw [(viscousShock_momentum_ode hγ hα hvp hvm u_minus ξ).symm]
  field_simp [hν.ne']

end ViscousShockWave

end CompressibleNavierStokes
