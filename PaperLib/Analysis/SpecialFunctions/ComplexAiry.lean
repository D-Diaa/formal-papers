module

public import PaperLib.Analysis.SpecialFunctions.Airy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rotated Complex Airy Functions, Langer Pullback Identities, and Ray Primitives

Complex-variable Airy function identities on top of `TauCeti.Analysis.SpecialFunctions.Airy.Basic`
and `PaperLib.Analysis.SpecialFunctions.Airy`: rotated Airy functions $z \mapsto
\mathrm{Ai}(\omega z)$ for cube roots of unity $\omega^3 = 1$, Abel–Liouville Wronskian formulas
via Euler's Gamma reflection formula, Langer coordinate pullback differential identities and pair
Wronskians along smooth complex curves $\eta : \mathbb{R} \to \mathbb{C}$, and canonical ray
primitives.

## Main declarations

- `ComplexAiry.airyAiRotated`, `ComplexAiry.differentiable_airyAiRotated`,
  `ComplexAiry.contDiff_airyAiRotated`, `ComplexAiry.deriv_airyAiRotated`,
  `ComplexAiry.deriv_deriv_airyAiRotated`: rotated complex Airy functions and Airy ODE.
- `ComplexAiry.wronskian_airyAi_rotated`, `ComplexAiry.airyAi_zero_mul_deriv_airyAi_zero`,
  `ComplexAiry.wronskian_airyAi_exp_two_pi_div_three`: rotated Airy Wronskian identities proved
  under standard Lean axioms.
- `ComplexAiry.langerAiry`, `ComplexAiry.deriv_langerAiry`, `ComplexAiry.deriv_deriv_langerAiry_eq`,
  `ComplexAiry.deriv_deriv_langerAiry`, `ComplexAiry.airy_langer_pullback_eq`,
  `ComplexAiry.wronskian_langerAiry_pair`, `ComplexAiry.wronskian_modifiedAiry_canonical`,
  `ComplexAiry.wronskian_modifiedAiry_canonical_symm`,
  `ComplexAiry.wronskian_modifiedAiry_canonical_pos`: Langer pullback identities and Wronskians.
- `ComplexAiry.airyRayA1`, `ComplexAiry.airyRayA2`, `ComplexAiry.airyIntA0`,
  `ComplexAiry.airyRayB1`, `ComplexAiry.airyRayB2`, `ComplexAiry.airyRayB1_zero`,
  `ComplexAiry.airyRayB2_zero`, `ComplexAiry.airyRayB1_ofReal`, `ComplexAiry.airyRayB2_ofReal`,
  `ComplexAiry.continuous_airyRayB1`, `ComplexAiry.continuous_airyRayB2`,
  `ComplexAiry.hasDerivAt_airyRayB1_ofReal`, `ComplexAiry.deriv_airyRayB1_ofReal`,
  `ComplexAiry.hasDerivAt_airyRayB2_ofReal`, `ComplexAiry.deriv_airyRayB2_ofReal`: canonical ray
  primitives and real-line integral and derivative formulas.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace ComplexAiry

/-! ### Private Helpers -/

private lemma differentiable_deriv_airyAi : Differentiable ℂ (deriv TauCeti.airyAi) :=
  ((contDiff_infty_iff_deriv.mp TauCeti.contDiff_airyAi).2).differentiable (by simp)

private lemma hasDerivAt_comp_real {f : ℂ → ℂ} {g : ℝ → ℂ} {x : ℝ} {f' g' : ℂ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ ↦ f (g t)) (f' * g') x := by
  refine ((hf.hasFDerivAt.restrictScalars ℝ).comp x hg.hasFDerivAt).hasDerivAt.congr_deriv ?_
  simp [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]

private lemma eventually_differentiableAt_of_deriv_ne_zero {g : ℝ → ℂ} {Y : ℝ}
    (hg' : DifferentiableAt ℝ (deriv g) Y) (h0 : deriv g Y ≠ 0) :
    ∀ᶠ t in 𝓝 Y, DifferentiableAt ℝ g t := by
  filter_upwards [hg'.continuousAt.eventually_ne h0] with t ht
  by_contra hnd
  exact ht (deriv_zero_of_not_differentiableAt hnd)

private lemma eventually_differentiableAt_of_deriv_deriv_ne_zero {g : ℝ → ℂ} {Y : ℝ}
    (hg : DifferentiableAt ℝ g Y) (hg' : DifferentiableAt ℝ (deriv g) Y)
    (h0 : deriv g Y = 0) (h1 : deriv (deriv g) Y ≠ 0) :
    ∀ᶠ t in 𝓝 Y, DifferentiableAt ℝ g t := by
  have htend : Tendsto (fun t : ℝ ↦ ((t - Y : ℝ) : ℂ)⁻¹ * deriv g t) (𝓝[≠] Y)
      (𝓝 (deriv (deriv g) Y)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hg'.hasDerivAt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope, h0, Complex.real_smul]
  have hpunc : ∀ᶠ t in 𝓝[≠] Y, DifferentiableAt ℝ g t := by
    filter_upwards [htend.eventually_ne h1] with t ht
    by_contra hnd
    rw [deriv_zero_of_not_differentiableAt hnd, mul_zero] at ht
    exact ht rfl
  rw [eventually_nhdsWithin_iff] at hpunc
  filter_upwards [hpunc] with t ht
  by_cases hty : t = Y
  · exact hty ▸ hg
  · exact ht hty

private lemma quadratic_bound_of_deriv_zero {f : ℂ → ℂ} {w₀ : ℂ}
    (hf : Differentiable ℂ f) (hf' : ContDiff ℂ (⊤ : ℕ∞) f) (h0 : deriv f w₀ = 0) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 w₀, ‖f w - f w₀‖ ≤ C * ‖w - w₀‖ ^ 2 := by
  have hcd1 : ContDiffAt ℂ 1 (deriv f) w₀ :=
    ((contDiff_infty_iff_deriv.mp hf').2.contDiffAt).of_le (by simp)
  obtain ⟨K, U, hU, hlip⟩ := hcd1.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨(K : ℝ), ?_⟩
  filter_upwards [Metric.ball_mem_nhds w₀ hr] with w hw
  have hseg : segment ℝ w₀ w ⊆ Metric.ball w₀ r :=
    (convex_ball w₀ r).segment_subset (Metric.mem_ball_self hr) hw
  have hbound : ∀ x ∈ segment ℝ w₀ w, ‖fderiv ℝ f x‖ ≤ (K : ℝ) * ‖w - w₀‖ := by
    intro x hx
    rw [((hf x).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv,
      ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
    have hdist : ‖deriv f x - deriv f w₀‖ ≤ (K : ℝ) * ‖x - w₀‖ := by
      simpa [edist_dist, dist_eq_norm] using
        hlip.dist_le_mul x (hball (hseg hx)) w₀ (hball (Metric.mem_ball_self hr))
    rw [h0, sub_zero] at hdist
    have hxle : ‖x - w₀‖ ≤ ‖w - w₀‖ := by
      rcases hx with ⟨a, b, _, hb, hab, rfl⟩
      have heq : a • w₀ + b • w - w₀ = b • (w - w₀) := by
        rw [show a = 1 - b by linarith]; module
      rw [heq, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact hdist.trans (mul_le_mul_of_nonneg_left hxle K.coe_nonneg)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hf x).restrictScalars ℝ) hbound (convex_segment w₀ w)
    (left_mem_segment ℝ w₀ w) (right_mem_segment ℝ w₀ w)
  linarith [show ((K : ℝ) * ‖w - w₀‖) * ‖w - w₀‖ = (K : ℝ) * ‖w - w₀‖ ^ 2 by ring]

private lemma deriv_deriv_eq_zero_of_isLittleO_sq {f : ℝ → ℂ} {Y : ℝ}
    (hf : DifferentiableAt ℝ f Y) (hf' : DifferentiableAt ℝ (deriv f) Y)
    (h0 : deriv f Y = 0)
    (ho : ∀ ε > 0, ∀ᶠ t in 𝓝 Y, ‖f t - f Y‖ ≤ ε * (t - Y) ^ 2) :
    deriv (deriv f) Y = 0 := by
  by_contra hL
  set L : ℂ := deriv (deriv f) Y
  have hLpos : 0 < ‖L‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hL)
  have hfd_nhds := eventually_differentiableAt_of_deriv_deriv_ne_zero hf hf' h0 hL
  have htend_deriv : Tendsto (fun t : ℝ ↦ ((t - Y : ℝ) : ℂ)⁻¹ * deriv f t) (𝓝[≠] Y) (𝓝 L) :=
    (hasDerivAt_iff_tendsto_slope.mp hf'.hasDerivAt).congr'
      (Filter.Eventually.of_forall fun _ ↦ by simp [slope, h0, Complex.real_smul])
  have htend_re : Tendsto (fun t : ℝ ↦ (starRingEnd ℂ L * deriv f t).re / (t - Y))
      (𝓝[≠] Y) (𝓝 (‖L‖ ^ 2)) := by
    have h1 : Tendsto (fun t : ℝ ↦ (starRingEnd ℂ L * (((t - Y : ℝ) : ℂ)⁻¹ * deriv f t)).re)
        (𝓝[≠] Y) (𝓝 (starRingEnd ℂ L * L).re) :=
      (Complex.continuous_re.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
        htend_deriv
    rw [show (starRingEnd ℂ L * L).re = ‖L‖ ^ 2 by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]] at h1
    refine h1.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    have heq : starRingEnd ℂ L * (((t - Y : ℝ) : ℂ)⁻¹ * deriv f t) =
        ((t - Y : ℝ)⁻¹ : ℝ) • (starRingEnd ℂ L * deriv f t) := by
      rw [Complex.real_smul, Complex.ofReal_inv]; ring
    rw [heq, Complex.smul_re, smul_eq_mul, inv_mul_eq_div]
  have hre_pos : ∀ᶠ t in 𝓝 Y, t ≠ Y → ‖L‖ ^ 2 / 2 < (starRingEnd ℂ L * deriv f t).re / (t - Y) :=
    eventually_nhdsWithin_iff.mp (htend_re.eventually (Ioi_mem_nhds (by linarith)))
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp hfd_nhds
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp (ho (‖L‖ / 8) (by positivity))
  obtain ⟨δ₃, hδ₃, h3⟩ := Metric.eventually_nhds_iff.mp hre_pos
  let δ : ℝ := min δ₁ (min δ₂ δ₃) / 2
  have hδ : 0 < δ := by positivity
  have hδlt₁ : δ < δ₁ := by dsimp only [δ]; linarith [min_le_left δ₁ (min δ₂ δ₃)]
  have hδlt₂ : δ < δ₂ := by
    dsimp only [δ]; linarith [min_le_right δ₁ (min δ₂ δ₃), min_le_left δ₂ δ₃]
  have hδlt₃ : δ < δ₃ := by
    dsimp only [δ]; linarith [min_le_right δ₁ (min δ₂ δ₃), min_le_right δ₂ δ₃]
  set φ : ℝ → ℝ := fun t ↦ (starRingEnd ℂ L * (f t - f Y)).re - (‖L‖ ^ 2 / 4) * (t - Y) ^ 2
  have hdt_Icc : ∀ t ∈ Icc Y (Y + δ), DifferentiableAt ℝ f t := fun t ht ↦ h1 (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
  have hφ_cont : ContinuousOn φ (Icc Y (Y + δ)) := fun t ht ↦
    ((Complex.continuous_re.continuousAt.comp
      (continuousAt_const.mul ((hdt_Icc t ht).continuousAt.sub continuousAt_const))).sub
      (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2))).continuousWithinAt
  have hφ_deriv : ∀ t ∈ Ioo Y (Y + δ),
      HasDerivAt φ ((starRingEnd ℂ L * deriv f t).re - (‖L‖ ^ 2 / 2) * (t - Y)) t := fun t ht ↦ by
    have hd_sub : HasDerivAt (fun s ↦ starRingEnd ℂ L * (f s - f Y))
        (starRingEnd ℂ L * deriv f t) t := by
      simpa using ((hdt_Icc t (Ioo_subset_Icc_self ht)).hasDerivAt.sub_const (f Y)).const_mul
        (starRingEnd ℂ L)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_sub).sub
      (((((hasDerivAt_id t).sub_const Y).pow 2).const_mul (‖L‖ ^ 2 / 4)).congr_deriv
        (by dsimp only [id]; ring))
  have hmono : StrictMonoOn φ (Icc Y (Y + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hφ_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hφ_deriv t ht).deriv]
    have hlt := (lt_div_iff₀ (sub_pos.mpr ht.1)).mp (h3 (by
      rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith [ht.2]) (ne_of_gt ht.1))
    linarith
  have hφ_pos : 0 < φ (Y + δ) := by
    simpa [φ] using hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      (by linarith : Y < Y + δ)
  have h2d : ‖f (Y + δ) - f Y‖ ≤ (‖L‖ / 8) * δ ^ 2 := by
    have hdist : dist (Y + δ) Y < δ₂ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδlt₂
    simpa [add_sub_cancel_left] using h2 hdist
  have hre_ub : (starRingEnd ℂ L * (f (Y + δ) - f Y)).re ≤ (‖L‖ ^ 2 / 8) * δ ^ 2 :=
    calc (starRingEnd ℂ L * (f (Y + δ) - f Y)).re
        ≤ ‖starRingEnd ℂ L * (f (Y + δ) - f Y)‖ := Complex.re_le_norm _
      _ = ‖L‖ * ‖f (Y + δ) - f Y‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖L‖ * ((‖L‖ / 8) * δ ^ 2) := mul_le_mul_of_nonneg_left h2d (norm_nonneg _)
      _ = (‖L‖ ^ 2 / 8) * δ ^ 2 := by ring
  nlinarith [sq_pos_of_pos hδ,
    show φ (Y + δ) = (starRingEnd ℂ L * (f (Y + δ) - f Y)).re - (‖L‖ ^ 2 / 4) * δ ^ 2 by simp [φ]]

/-! ### Rotated Complex Airy Functions -/

/-- The rotated complex Airy function $z \mapsto \mathrm{Ai}(\omega z)$. -/
def airyAiRotated (ω z : ℂ) : ℂ := TauCeti.airyAi (ω * z)

/-- Function-level unfolding of `airyAiRotated`. -/
theorem airyAiRotated_def (ω : ℂ) : airyAiRotated ω = fun z ↦ TauCeti.airyAi (ω * z) := by rfl

@[simp]
theorem airyAiRotated_apply (ω z : ℂ) : airyAiRotated ω z = TauCeti.airyAi (ω * z) := by rfl

/-- Every rotated complex Airy function is entire (`ℂ`-differentiable on `ℂ`). -/
theorem differentiable_airyAiRotated (ω : ℂ) : Differentiable ℂ (airyAiRotated ω) := by
  rw [airyAiRotated_def]
  exact TauCeti.differentiable_airyAi.comp (differentiable_id.const_mul ω)

/-- Every rotated complex Airy function is smooth (`ContDiff ℂ ∞`) on `ℂ`. -/
theorem contDiff_airyAiRotated (ω : ℂ) : ContDiff ℂ (⊤ : ℕ∞) (airyAiRotated ω) := by
  rw [airyAiRotated_def]
  exact TauCeti.contDiff_airyAi.comp (contDiff_const.mul contDiff_id)

/-- First derivative formula for `airyAiRotated`: `(d/dz) Ai(ω z) = ω * Ai'(ω z)`. -/
theorem deriv_airyAiRotated (ω z : ℂ) :
    deriv (airyAiRotated ω) z = ω * deriv TauCeti.airyAi (ω * z) := by
  rw [airyAiRotated_def]
  have h1 : HasDerivAt (fun w : ℂ ↦ ω * w) ω z := by simpa using (hasDerivAt_id z).const_mul ω
  have h2 : HasDerivAt (fun w : ℂ ↦ TauCeti.airyAi (ω * w))
      (deriv TauCeti.airyAi (ω * z) * ω) z :=
    (TauCeti.differentiable_airyAi (ω * z)).hasDerivAt.comp z h1
  rw [h2.deriv, mul_comm]

/-- Second derivative formula (rotated Airy ODE): whenever `ω ^ 3 = 1`,
`(d²/dz²) Ai(ω z) = z * Ai(ω z)`. -/
theorem deriv_deriv_airyAiRotated {ω : ℂ} (hω : ω ^ 3 = 1) (z : ℂ) :
    deriv (deriv (airyAiRotated ω)) z = z * airyAiRotated ω z := by
  rw [show deriv (airyAiRotated ω) = fun w ↦ ω * deriv TauCeti.airyAi (ω * w) from
    funext (deriv_airyAiRotated ω)]
  have h1 : HasDerivAt (fun w : ℂ ↦ ω * w) ω z := by simpa using (hasDerivAt_id z).const_mul ω
  have h2 : HasDerivAt (fun w : ℂ ↦ ω * deriv TauCeti.airyAi (ω * w))
      (ω * (deriv (deriv TauCeti.airyAi) (ω * z) * ω)) z :=
    ((differentiable_deriv_airyAi (ω * z)).hasDerivAt.comp z h1).const_mul ω
  rw [h2.deriv, TauCeti.deriv_deriv_airyAi (ω * z), airyAiRotated_apply]
  calc ω * (ω * z * TauCeti.airyAi (ω * z) * ω)
      = ω ^ 3 * (z * TauCeti.airyAi (ω * z)) := by ring
    _ = z * TauCeti.airyAi (ω * z) := by rw [hω, one_mul]

/-! ### Rotated Airy Wronskian Theorems -/

/-- Constant Wronskian of `TauCeti.airyAi` and `airyAiRotated ω` for any cube root of unity
`ω ^ 3 = 1`: `Ai(z) * (Ai(ω ·))'(z) - Ai'(z) * Ai(ω z) = (ω - 1) * Ai(0) * Ai'(0)`. -/
theorem wronskian_airyAi_rotated {ω : ℂ} (hω : ω ^ 3 = 1) (z : ℂ) :
    TauCeti.airyAi z * deriv (airyAiRotated ω) z -
        deriv TauCeti.airyAi z * airyAiRotated ω z =
      (ω - 1) * TauCeti.airyAi 0 * deriv TauCeti.airyAi 0 := by
  let W : ℂ → ℂ := fun w ↦
    TauCeti.airyAi w * deriv (airyAiRotated ω) w - deriv TauCeti.airyAi w * airyAiRotated ω w
  have hd_rot' : Differentiable ℂ (deriv (airyAiRotated ω)) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_airyAiRotated ω)).2).differentiable (by simp)
  have hW_hasDeriv : ∀ w : ℂ, HasDerivAt W 0 w := fun w ↦ by
    have h1 := (TauCeti.differentiable_airyAi w).hasDerivAt.mul (hd_rot' w).hasDerivAt
    have h2 := (differentiable_deriv_airyAi w).hasDerivAt.mul
      ((differentiable_airyAiRotated ω) w).hasDerivAt
    refine (h1.sub h2).congr_deriv ?_
    rw [deriv_deriv_airyAiRotated hω w, TauCeti.deriv_deriv_airyAi w]
    ring
  have hconst : W z = W 0 := is_const_of_deriv_eq_zero
    (fun w ↦ (hW_hasDeriv w).differentiableAt) (fun w ↦ (hW_hasDeriv w).deriv) z 0
  change W z = _
  rw [hconst]
  simp only [W, airyAiRotated_apply, deriv_airyAiRotated, mul_zero]
  ring

/-- Product of the zero-value and zero-derivative of the Airy function:
`Ai(0) * Ai'(0) = -√3 / (6π)`. -/
theorem airyAi_zero_mul_deriv_airyAi_zero :
    TauCeti.airyAi 0 * deriv TauCeti.airyAi 0 = -(Real.sqrt 3 : ℂ) / (6 * Real.pi) := by
  rw [TauCeti.airyAi_zero, TauCeti.deriv_airyAi_zero]
  have hpow : (3 : ℂ) ^ (-2 / 3 : ℂ) * (3 : ℂ) ^ (-1 / 3 : ℂ) = (3 : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ (by norm_num : (3 : ℂ) ≠ 0),
      show (-2 / 3 : ℂ) + (-1 / 3 : ℂ) = (-1 : ℂ) by ring, Complex.cpow_neg_one]
  have hgamma : Complex.Gamma (1 / 3 : ℂ) * Complex.Gamma (2 / 3 : ℂ) =
      2 * (Real.pi : ℂ) / (Real.sqrt 3 : ℂ) := by
    have href := Complex.Gamma_mul_Gamma_one_sub (1 / 3 : ℂ)
    rw [show (1 : ℂ) - 1 / 3 = 2 / 3 by ring] at href
    rw [href, show (Real.pi : ℂ) * (1 / 3) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_three]
    push_cast; rw [div_div_eq_mul_div]; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  calc (3 : ℂ) ^ (-2 / 3 : ℂ) / Complex.Gamma (2 / 3) *
        (-(3 : ℂ) ^ (-1 / 3 : ℂ) / Complex.Gamma (1 / 3))
      = -((3 : ℂ) ^ (-2 / 3 : ℂ) * (3 : ℂ) ^ (-1 / 3 : ℂ)) /
          (Complex.Gamma (1 / 3) * Complex.Gamma (2 / 3)) := by ring
    _ = -((3 : ℂ)⁻¹) / (2 * (Real.pi : ℂ) / (Real.sqrt 3 : ℂ)) := by rw [hpow, hgamma]
    _ = -(Real.sqrt 3 : ℂ) / (6 * Real.pi) := by field_simp [hpi, hsq3]; ring

/-- Exact Wronskian between `Ai(z)` and `Ai(exp(2πi/3) z)`:
`Ai(z) * (d/dz)[Ai(exp(2πi/3) z)] - Ai'(z) * Ai(exp(2πi/3) z) = (2π)⁻¹ * exp(-iπ/6)`. -/
theorem wronskian_airyAi_exp_two_pi_div_three (z : ℂ) :
    TauCeti.airyAi z *
        deriv (fun w ↦ TauCeti.airyAi (Complex.exp (Complex.I * (2 * Real.pi / 3)) * w)) z -
      deriv TauCeti.airyAi z *
        TauCeti.airyAi (Complex.exp (Complex.I * (2 * Real.pi / 3)) * z) =
      (2 * Real.pi : ℂ)⁻¹ * Complex.exp (-Complex.I * (Real.pi / 6)) := by
  set ω : ℂ := Complex.exp (Complex.I * (2 * Real.pi / 3))
  have hω3 : ω ^ 3 = 1 := by
    simp only [ω, ← Complex.exp_nat_mul]
    rw [show (3 : ℕ) * (Complex.I * (2 * (Real.pi : ℂ) / 3)) = 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_two_pi_mul_I]
  have hW := wronskian_airyAi_rotated hω3 z
  rw [airyAiRotated_def] at hW
  rw [hW, mul_assoc, airyAi_zero_mul_deriv_airyAi_zero]
  have hω_val : ω = -(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
    have harg : Complex.I * (2 * (Real.pi : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [ω, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hexp_val : Complex.exp (-Complex.I * (Real.pi / 6)) =
      (Real.sqrt 3 : ℂ) / 2 - (1 / 2 : ℂ) * Complex.I := by
    rw [show -Complex.I * ((Real.pi : ℂ) / 6) = ((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hω_val, hexp_val]
  field_simp [hpi]
  linear_combination -2 * Complex.I * hsq3

/-! ### Langer-Type Coordinate Pullback Identities -/

/-- Langer-type scaled Airy function along a complex-valued coordinate map `η : ℝ → ℂ`:
`Y ↦ c₀ * Ai(ζ * κ * η Y)`. -/
def langerAiry (c₀ ζ κ : ℂ) (η : ℝ → ℂ) (Y : ℝ) : ℂ := c₀ * TauCeti.airyAi (ζ * κ * η Y)

/-- Function-level unfolding of `langerAiry`. -/
theorem langerAiry_def (c₀ ζ κ : ℂ) (η : ℝ → ℂ) :
    langerAiry c₀ ζ κ η = fun Y ↦ c₀ * TauCeti.airyAi (ζ * κ * η Y) := by rfl

@[simp]
theorem langerAiry_apply (c₀ ζ κ : ℂ) (η : ℝ → ℂ) (Y : ℝ) :
    langerAiry c₀ ζ κ η Y = c₀ * TauCeti.airyAi (ζ * κ * η Y) := by rfl

/-- Exact first derivative of `langerAiry c₀ ζ κ η` at `Y` when `η` is differentiable at `Y`. -/
theorem deriv_langerAiry (c₀ ζ κ : ℂ) {η : ℝ → ℂ} {Y : ℝ} (hη : DifferentiableAt ℝ η Y) :
    deriv (langerAiry c₀ ζ κ η) Y =
      c₀ * (ζ * κ) * deriv TauCeti.airyAi (ζ * κ * η Y) * deriv η Y := by
  rw [langerAiry_def]
  have h2 := (hasDerivAt_comp_real (TauCeti.differentiable_airyAi (ζ * κ * η Y)).hasDerivAt
    (hη.hasDerivAt.const_mul (ζ * κ))).const_mul c₀
  simpa [mul_assoc, mul_left_comm, mul_comm] using h2.deriv

private lemma deriv_deriv_langerAiry_of_eventually (c₀ ζ κ : ℂ) {η : ℝ → ℂ} {Y : ℝ}
    (hη_ev : ∀ᶠ t in 𝓝 Y, DifferentiableAt ℝ η t)
    (hη' : DifferentiableAt ℝ (deriv η) Y) :
    deriv (deriv (langerAiry c₀ ζ κ η)) Y =
      (ζ * κ) ^ 3 * η Y * (deriv η Y) ^ 2 * langerAiry c₀ ζ κ η Y +
        c₀ * (ζ * κ) * deriv TauCeti.airyAi (ζ * κ * η Y) * deriv (deriv η) Y := by
  have hη : DifferentiableAt ℝ η Y := hη_ev.self_of_nhds
  have heq : deriv (langerAiry c₀ ζ κ η) =ᶠ[𝓝 Y]
      fun t ↦ c₀ * (ζ * κ) * deriv TauCeti.airyAi (ζ * κ * η t) * deriv η t := by
    filter_upwards [hη_ev] with t ht
    exact deriv_langerAiry c₀ ζ κ ht
  rw [heq.deriv_eq]
  have h2 := hasDerivAt_comp_real (differentiable_deriv_airyAi (ζ * κ * η Y)).hasDerivAt
    (hη.hasDerivAt.const_mul (ζ * κ))
  have h3 := (h2.const_mul (c₀ * (ζ * κ))).mul hη'.hasDerivAt
  have hd : deriv (fun t ↦ c₀ * (ζ * κ) * deriv TauCeti.airyAi (ζ * κ * η t) * deriv η t) Y =
      c₀ * (ζ * κ) * (deriv (deriv TauCeti.airyAi) (ζ * κ * η Y) * (ζ * κ * deriv η Y)) *
        deriv η Y +
      c₀ * (ζ * κ) * deriv TauCeti.airyAi (ζ * κ * η Y) * deriv (deriv η) Y := h3.deriv
  rw [hd, TauCeti.deriv_deriv_airyAi (ζ * κ * η Y), langerAiry_apply]
  ring

/-- Division-free second derivative formula for `langerAiry c₀ ζ κ η` at `Y` assuming only
`DifferentiableAt ℝ η Y` and `DifferentiableAt ℝ (deriv η) Y`. -/
theorem deriv_deriv_langerAiry_eq (c₀ ζ κ : ℂ) {η : ℝ → ℂ} {Y : ℝ}
    (hη : DifferentiableAt ℝ η Y) (hη' : DifferentiableAt ℝ (deriv η) Y) :
    deriv (deriv (langerAiry c₀ ζ κ η)) Y =
      (ζ * κ) ^ 3 * η Y * (deriv η Y) ^ 2 * langerAiry c₀ ζ κ η Y +
        c₀ * (ζ * κ) * deriv TauCeti.airyAi (ζ * κ * η Y) * deriv (deriv η) Y := by
  by_cases h1 : deriv η Y ≠ 0
  · exact deriv_deriv_langerAiry_of_eventually c₀ ζ κ
      (eventually_differentiableAt_of_deriv_ne_zero hη' h1) hη'
  · push Not at h1
    by_cases h2 : deriv (deriv η) Y ≠ 0
    · exact deriv_deriv_langerAiry_of_eventually c₀ ζ κ
        (eventually_differentiableAt_of_deriv_deriv_ne_zero hη hη' h1 h2) hη'
    · push Not at h2
      rw [h1, h2]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
        add_zero]
      by_cases hc : c₀ = 0 ∨ ζ * κ = 0
      · rcases hc with rfl | hζκ
        · rw [show langerAiry 0 ζ κ η = fun _ ↦ 0 by ext; simp]; simp
        · rw [show langerAiry c₀ ζ κ η = fun _ ↦ c₀ * TauCeti.airyAi 0 by ext; simp [hζκ]]; simp
      · push Not at hc
        obtain ⟨hc₀, hζκ⟩ := hc
        by_cases hdf : DifferentiableAt ℝ (deriv (langerAiry c₀ ζ κ η)) Y
        · set w₀ : ℂ := ζ * κ * η Y
          have hf_diffY : DifferentiableAt ℝ (langerAiry c₀ ζ κ η) Y := by
            rw [langerAiry_def]
            exact (hasDerivAt_comp_real (TauCeti.differentiable_airyAi w₀).hasDerivAt
              (hη.hasDerivAt.const_mul (ζ * κ))).const_mul c₀ |>.differentiableAt
          have hf0 : deriv (langerAiry c₀ ζ κ η) Y = 0 := by
            rw [deriv_langerAiry c₀ ζ κ hη, h1, mul_zero]
          by_cases hAi' : deriv TauCeti.airyAi w₀ ≠ 0
          · have hana := TauCeti.analyticAt_airyAi w₀
            set g : ℂ → ℂ := hana.hasStrictDerivAt.localInverse TauCeti.airyAi _ w₀ hAi'
            by_contra hL
            have hf_ev := eventually_differentiableAt_of_deriv_deriv_ne_zero hf_diffY hdf hf0 hL
            have hinv_t : ∀ᶠ t in 𝓝 Y, g (TauCeti.airyAi (ζ * κ * η t)) = ζ * κ * η t :=
              (continuousAt_const.mul hη.continuousAt).eventually
                (hana.hasStrictDerivAt.eventually_left_inverse hAi')
            have hgd_t : ∀ᶠ t in 𝓝 Y, DifferentiableAt ℂ g (c₀⁻¹ * langerAiry c₀ ζ κ η t) := by
              have hgd : ∀ᶠ w in 𝓝 (c₀⁻¹ * langerAiry c₀ ζ κ η Y), DifferentiableAt ℂ g w := by
                rw [show c₀⁻¹ * langerAiry c₀ ζ κ η Y = TauCeti.airyAi w₀ by simp [w₀, hc₀]]
                exact (hana.analyticAt_localInverse hAi').eventually_analyticAt.mono
                  fun _ hw ↦ hw.differentiableAt
              exact (continuousAt_const.mul hf_diffY.continuousAt).eventually hgd
            have hη_ev : ∀ᶠ t in 𝓝 Y, DifferentiableAt ℝ η t := by
              filter_upwards [hf_ev.eventually_nhds, hinv_t.eventually_nhds,
                hgd_t.eventually_nhds] with t hft hinvt hgdt
              refine ((hasDerivAt_comp_real hgdt.self_of_nhds.hasDerivAt
                (hft.self_of_nhds.hasDerivAt.const_mul c₀⁻¹)).const_mul (ζ * κ)⁻¹
                |>.differentiableAt).congr_of_eventuallyEq (hinvt.mono fun s hs ↦ by
                  simp only [langerAiry_apply, inv_mul_cancel_left₀ hc₀, hs,
                    inv_mul_cancel_left₀ hζκ])
            have hval := deriv_deriv_langerAiry_of_eventually c₀ ζ κ hη_ev hη'
            rw [h1, h2] at hval
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
              zero_mul, add_zero] at hval
            exact hL hval
          · push Not at hAi'
            refine deriv_deriv_eq_zero_of_isLittleO_sq hf_diffY hdf hf0 fun ε hε ↦ ?_
            obtain ⟨C, hC⟩ := quadratic_bound_of_deriv_zero
              TauCeti.differentiable_airyAi TauCeti.contDiff_airyAi hAi'
            have hC_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
            have hC_t : ∀ᶠ t in 𝓝 Y, ‖TauCeti.airyAi (ζ * κ * η t) - TauCeti.airyAi w₀‖ ≤
                max C 1 * ‖ζ * κ * η t - w₀‖ ^ 2 :=
              ((continuousAt_const.mul hη.continuousAt).eventually hC).mono fun _ ht ↦
                ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
            have hdenom_pos : 0 < ‖c₀‖ * max C 1 * ‖ζ * κ‖ ^ 2 := by
              have h1' : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
              have h2' : 0 < ‖ζ * κ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hζκ)
              positivity
            set δ : ℝ := Real.sqrt (ε / (‖c₀‖ * max C 1 * ‖ζ * κ‖ ^ 2))
            have hη_lo : (fun t ↦ η t - η Y) =o[𝓝 Y] (fun t ↦ t - Y) := by
              simpa [h1] using hasDerivAt_iff_isLittleO.mp hη.hasDerivAt
            filter_upwards [hC_t, hη_lo.bound (Real.sqrt_pos.mpr (div_pos hε hdenom_pos))] with
              t hct hηt
            have harg : ‖ζ * κ * η t - w₀‖ = ‖ζ * κ‖ * ‖η t - η Y‖ := by
              rw [show ζ * κ * η t - w₀ = ζ * κ * (η t - η Y) by simp only [w₀]; ring, norm_mul]
            rw [show langerAiry c₀ ζ κ η t - langerAiry c₀ ζ κ η Y =
                c₀ * (TauCeti.airyAi (ζ * κ * η t) - TauCeti.airyAi w₀) by
              simp only [langerAiry_apply, w₀]; ring, norm_mul]
            calc ‖c₀‖ * ‖TauCeti.airyAi (ζ * κ * η t) - TauCeti.airyAi w₀‖
                ≤ ‖c₀‖ * (max C 1 * ‖ζ * κ * η t - w₀‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hct (norm_nonneg _)
              _ = ‖c₀‖ * max C 1 * ‖ζ * κ‖ ^ 2 * ‖η t - η Y‖ ^ 2 := by rw [harg]; ring
              _ ≤ ‖c₀‖ * max C 1 * ‖ζ * κ‖ ^ 2 * (δ * ‖t - Y‖) ^ 2 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hηt 2)
                    (le_of_lt hdenom_pos)
              _ = (‖c₀‖ * max C 1 * ‖ζ * κ‖ ^ 2 * δ ^ 2) * (t - Y) ^ 2 := by
                  rw [mul_pow, Real.norm_eq_abs, sq_abs]; ring
              _ = ε * (t - Y) ^ 2 := by
                  rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (ne_of_gt hdenom_pos)]
        · exact deriv_zero_of_not_differentiableAt hdf

/-- Exact second derivative formula for `langerAiry c₀ ζ κ η` when `deriv η Y ≠ 0`:
`f''(Y) = (ζ κ)³ η(Y) η'(Y)² f(Y) + (η''(Y) / η'(Y)) f'(Y)`. -/
theorem deriv_deriv_langerAiry (c₀ ζ κ : ℂ) {η : ℝ → ℂ} {Y : ℝ}
    (hη : DifferentiableAt ℝ η Y) (hη' : DifferentiableAt ℝ (deriv η) Y)
    (hη_ne : deriv η Y ≠ 0) :
    deriv (deriv (langerAiry c₀ ζ κ η)) Y =
      (ζ * κ) ^ 3 * η Y * (deriv η Y) ^ 2 * langerAiry c₀ ζ κ η Y +
        (deriv (deriv η) Y / deriv η Y) * deriv (langerAiry c₀ ζ κ η) Y := by
  rw [deriv_deriv_langerAiry_eq c₀ ζ κ hη hη', deriv_langerAiry c₀ ζ κ hη]
  field_simp [hη_ne]

/-- Langer pullback identity for a second-order Airy-type differential operator
`ε (f'' - α² f) - (U_Y - c) f` when `ε * (ζ * κ) ^ 3 = U'c` and `deriv η Y ≠ 0`. -/
theorem airy_langer_pullback_eq (c₀ ζ κ ε α c U_Y U'c : ℂ) {η : ℝ → ℂ} {Y : ℝ}
    (hη : DifferentiableAt ℝ η Y) (hη' : DifferentiableAt ℝ (deriv η) Y)
    (hη_ne : deriv η Y ≠ 0) (hκ : ε * (ζ * κ) ^ 3 = U'c) :
    let f := langerAiry c₀ ζ κ η
    ε * (deriv (deriv f) Y - α ^ 2 * f Y) - (U_Y - c) * f Y =
      (U'c * η Y * (deriv η Y) ^ 2 - ε * α ^ 2 - (U_Y - c)) * f Y +
        (ε * deriv (deriv η) Y / deriv η Y) * deriv f Y := by
  dsimp only
  rw [deriv_deriv_langerAiry c₀ ζ κ hη hη' hη_ne, ← hκ]
  ring

/-- Exact Wronskian of a pair of Langer-pulled-back Airy functions whose phase factors satisfy
`ζ₂ = exp(2πi/3) * ζ₁`. -/
theorem wronskian_langerAiry_pair (c₁ c₂ ζ₁ ζ₂ κ : ℂ) {η : ℝ → ℂ} {Y : ℝ}
    (hζ : ζ₂ = Complex.exp (Complex.I * (2 * Real.pi / 3)) * ζ₁)
    (hη : DifferentiableAt ℝ η Y) :
    langerAiry c₁ ζ₁ κ η Y * deriv (langerAiry c₂ ζ₂ κ η) Y -
        deriv (langerAiry c₁ ζ₁ κ η) Y * langerAiry c₂ ζ₂ κ η Y =
      c₁ * c₂ * ζ₁ * κ *
        ((2 * Real.pi : ℂ)⁻¹ * Complex.exp (-Complex.I * (Real.pi / 6))) * deriv η Y := by
  set ω : ℂ := Complex.exp (Complex.I * (2 * Real.pi / 3))
  set z : ℂ := ζ₁ * κ * η Y
  rw [deriv_langerAiry c₁ ζ₁ κ hη, deriv_langerAiry c₂ ζ₂ κ hη, langerAiry_apply, langerAiry_apply]
  have hz2 : ζ₂ * κ * η Y = ω * z := by simp only [hζ, ω, z]; ring
  have hrot : deriv (fun w ↦ TauCeti.airyAi (ω * w)) z = ω * deriv TauCeti.airyAi (ω * z) := by
    simpa [airyAiRotated_def] using deriv_airyAiRotated ω z
  have hW := wronskian_airyAi_exp_two_pi_div_three z
  rw [hrot] at hW
  rw [hz2, hζ]
  calc _ = c₁ * c₂ * ζ₁ * κ *
            (TauCeti.airyAi z * (ω * deriv TauCeti.airyAi (ω * z)) -
              deriv TauCeti.airyAi z * TauCeti.airyAi (ω * z)) * deriv η Y := by ring
    _ = _ := by rw [hW]

private lemma exp_five_pi_div_six_sub (θ₀ : ℝ) :
    Complex.exp (Complex.I * (5 * Real.pi / 6 - θ₀)) =
      Complex.exp (Complex.I * (2 * Real.pi / 3)) *
        Complex.exp (Complex.I * (Real.pi / 6 - θ₀)) := by
  rw [← Complex.exp_add]; congr 1; ring

private lemma canonical_wronskian_scalar (θ₀ : ℝ) {ε : ℂ} (hε : ε ≠ 0) {u' : ℝ} (hu' : 0 < u')
    (hε_polar : ε = (‖ε‖ : ℂ) * Complex.exp (Complex.I * (3 * θ₀ - Real.pi / 2))) :
    (-Complex.I * Complex.exp (-2 * θ₀ * Complex.I) *
        ((‖ε‖ ^ (-(2 : ℝ) / 3) * u' ^ (-(1 : ℝ) / 3) : ℝ) : ℂ)) *
      (2 * Real.pi : ℂ) * Complex.exp (Complex.I * (Real.pi / 6 - θ₀)) *
      ((‖ε‖ ^ (-(1 : ℝ) / 3) * u' ^ ((1 : ℝ) / 3) : ℝ) : ℂ) *
      ((2 * Real.pi : ℂ)⁻¹ * Complex.exp (-Complex.I * (Real.pi / 6))) = -ε⁻¹ := by
  have hnorm_pos : 0 < ‖ε‖ := norm_pos_iff.mpr hε
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hreal : (‖ε‖ ^ (-(2 : ℝ) / 3) * u' ^ (-(1 : ℝ) / 3)) *
      (‖ε‖ ^ (-(1 : ℝ) / 3) * u' ^ ((1 : ℝ) / 3)) = ‖ε‖⁻¹ := by
    calc _ = (‖ε‖ ^ (-(2 : ℝ) / 3) * ‖ε‖ ^ (-(1 : ℝ) / 3)) *
              (u' ^ (-(1 : ℝ) / 3) * u' ^ ((1 : ℝ) / 3)) := by ring
      _ = ‖ε‖ ^ (-(2 : ℝ) / 3 + -(1 : ℝ) / 3) * u' ^ (-(1 : ℝ) / 3 + (1 : ℝ) / 3) := by
          rw [← Real.rpow_add hnorm_pos, ← Real.rpow_add hu']
      _ = ‖ε‖ ^ (-1 : ℝ) * u' ^ (0 : ℝ) := by norm_num
      _ = ‖ε‖⁻¹ := by rw [Real.rpow_neg_one, Real.rpow_zero, mul_one]
  have hexp_prod : Complex.exp (-2 * (θ₀ : ℂ) * Complex.I) *
      Complex.exp (Complex.I * ((Real.pi : ℂ) / 6 - θ₀)) *
      Complex.exp (-Complex.I * ((Real.pi : ℂ) / 6)) =
      Complex.exp (-3 * (θ₀ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hε_inv : ε⁻¹ = (‖ε‖ : ℂ)⁻¹ * (Complex.I * Complex.exp (-3 * (θ₀ : ℂ) * Complex.I)) := by
    calc ε⁻¹ = ((‖ε‖ : ℂ) * Complex.exp (Complex.I * (3 * θ₀ - Real.pi / 2)))⁻¹ :=
          congrArg Inv.inv hε_polar
      _ = (‖ε‖ : ℂ)⁻¹ * Complex.exp (-(Complex.I * (3 * (θ₀ : ℂ) - Real.pi / 2))) := by
          rw [mul_inv, ← Complex.exp_neg]
      _ = (‖ε‖ : ℂ)⁻¹ * (Complex.I * Complex.exp (-3 * (θ₀ : ℂ) * Complex.I)) := by
          congr 1
          rw [show -(Complex.I * (3 * (θ₀ : ℂ) - Real.pi / 2)) =
              ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + (-3 * (θ₀ : ℂ) * Complex.I) by
            push_cast; ring, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos,
            ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hrealC : ((‖ε‖ ^ (-(2 : ℝ) / 3) * u' ^ (-(1 : ℝ) / 3) : ℝ) : ℂ) *
      ((‖ε‖ ^ (-(1 : ℝ) / 3) * u' ^ ((1 : ℝ) / 3) : ℝ) : ℂ) = (‖ε‖ : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, hreal, Complex.ofReal_inv]
  calc _ = -Complex.I * ((2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)⁻¹) *
            (Complex.exp (-2 * (θ₀ : ℂ) * Complex.I) *
              Complex.exp (Complex.I * ((Real.pi : ℂ) / 6 - θ₀)) *
              Complex.exp (-Complex.I * ((Real.pi : ℂ) / 6))) *
            (((‖ε‖ ^ (-(2 : ℝ) / 3) * u' ^ (-(1 : ℝ) / 3) : ℝ) : ℂ) *
              ((‖ε‖ ^ (-(1 : ℝ) / 3) * u' ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) := by ring
    _ = -((‖ε‖ : ℂ)⁻¹ * (Complex.I * Complex.exp (-3 * (θ₀ : ℂ) * Complex.I))) := by
        rw [mul_inv_cancel₀ h2pi, mul_one, hexp_prod, hrealC]; ring
    _ = -ε⁻¹ := by rw [← hε_inv]

/-- Canonical modified-Airy Wronskian specialization with `c₁ = -i e^{-2iθ₀} ‖ε‖^{-2/3} (u')^{-1/3}`
and `c₂ = 2π`, yielding `f₁ Y * f₂' Y - f₁' Y * f₂ Y = -ε⁻¹ * η' Y`. -/
theorem wronskian_modifiedAiry_canonical (θ₀ : ℝ) {ε : ℂ} (hε : ε ≠ 0) {u' : ℝ} (hu' : 0 < u')
    {η : ℝ → ℂ} {Y : ℝ} (hη : DifferentiableAt ℝ η Y)
    (hε_polar : ε = (‖ε‖ : ℂ) * Complex.exp (Complex.I * (3 * θ₀ - Real.pi / 2))) :
    let κ : ℂ := ((‖ε‖ ^ (-(1 : ℝ) / 3) * u' ^ ((1 : ℝ) / 3) : ℝ) : ℂ)
    let ζ₁ : ℂ := Complex.exp (Complex.I * (Real.pi / 6 - θ₀))
    let ζ₂ : ℂ := Complex.exp (Complex.I * (5 * Real.pi / 6 - θ₀))
    let c₁ : ℂ := -Complex.I * Complex.exp (-2 * θ₀ * Complex.I) *
      ((‖ε‖ ^ (-(2 : ℝ) / 3) * u' ^ (-(1 : ℝ) / 3) : ℝ) : ℂ)
    let c₂ : ℂ := (2 * Real.pi : ℂ)
    langerAiry c₁ ζ₁ κ η Y * deriv (langerAiry c₂ ζ₂ κ η) Y -
        deriv (langerAiry c₁ ζ₁ κ η) Y * langerAiry c₂ ζ₂ κ η Y =
      -ε⁻¹ * deriv η Y := by
  dsimp only
  rw [wronskian_langerAiry_pair _ _ _ _ _ (exp_five_pi_div_six_sub θ₀) hη,
    canonical_wronskian_scalar θ₀ hε hu' hε_polar]

/-- Reversed-order canonical modified-Airy Wronskian specialization with
`c₁ = -i e^{-2iθ₀} ‖ε‖^{-2/3} (u')^{-1/3}` and `c₂ = 2π`, yielding
`f₂ Y * f₁' Y - f₂' Y * f₁ Y = ε⁻¹ * η' Y`. -/
theorem wronskian_modifiedAiry_canonical_symm (θ₀ : ℝ) {ε : ℂ} (hε : ε ≠ 0) {u' : ℝ}
    (hu' : 0 < u') {η : ℝ → ℂ} {Y : ℝ} (hη : DifferentiableAt ℝ η Y)
    (hε_polar : ε = (‖ε‖ : ℂ) * Complex.exp (Complex.I * (3 * θ₀ - Real.pi / 2))) :
    let κ : ℂ := ((‖ε‖ ^ (-(1 : ℝ) / 3) * u' ^ ((1 : ℝ) / 3) : ℝ) : ℂ)
    let ζ₁ : ℂ := Complex.exp (Complex.I * (Real.pi / 6 - θ₀))
    let ζ₂ : ℂ := Complex.exp (Complex.I * (5 * Real.pi / 6 - θ₀))
    let c₁ : ℂ := -Complex.I * Complex.exp (-2 * θ₀ * Complex.I) *
      ((‖ε‖ ^ (-(2 : ℝ) / 3) * u' ^ (-(1 : ℝ) / 3) : ℝ) : ℂ)
    let c₂ : ℂ := (2 * Real.pi : ℂ)
    langerAiry c₂ ζ₂ κ η Y * deriv (langerAiry c₁ ζ₁ κ η) Y -
        deriv (langerAiry c₂ ζ₂ κ η) Y * langerAiry c₁ ζ₁ κ η Y =
      ε⁻¹ * deriv η Y := by
  have h := wronskian_modifiedAiry_canonical θ₀ hε hu' hη hε_polar
  dsimp only at h ⊢; linear_combination -h

/-- Positive-phase canonical modified-Airy Wronskian specialization with
`c₁ = i e^{-2iθ₀} ‖ε‖^{-2/3} (u')^{-1/3}` and `c₂ = 2π`, yielding
`f₁ Y * f₂' Y - f₁' Y * f₂ Y = ε⁻¹ * η' Y`. -/
theorem wronskian_modifiedAiry_canonical_pos (θ₀ : ℝ) {ε : ℂ} (hε : ε ≠ 0) {u' : ℝ}
    (hu' : 0 < u') {η : ℝ → ℂ} {Y : ℝ} (hη : DifferentiableAt ℝ η Y)
    (hε_polar : ε = (‖ε‖ : ℂ) * Complex.exp (Complex.I * (3 * θ₀ - Real.pi / 2))) :
    let κ : ℂ := ((‖ε‖ ^ (-(1 : ℝ) / 3) * u' ^ ((1 : ℝ) / 3) : ℝ) : ℂ)
    let ζ₁ : ℂ := Complex.exp (Complex.I * (Real.pi / 6 - θ₀))
    let ζ₂ : ℂ := Complex.exp (Complex.I * (5 * Real.pi / 6 - θ₀))
    let c₁ : ℂ := Complex.I * Complex.exp (-2 * θ₀ * Complex.I) *
      ((‖ε‖ ^ (-(2 : ℝ) / 3) * u' ^ (-(1 : ℝ) / 3) : ℝ) : ℂ)
    let c₂ : ℂ := (2 * Real.pi : ℂ)
    langerAiry c₁ ζ₁ κ η Y * deriv (langerAiry c₂ ζ₂ κ η) Y -
        deriv (langerAiry c₁ ζ₁ κ η) Y * langerAiry c₂ ζ₂ κ η Y =
      ε⁻¹ * deriv η Y := by
  dsimp only
  rw [wronskian_langerAiry_pair _ _ _ _ _ (exp_five_pi_div_six_sub θ₀) hη]
  linear_combination -deriv η Y * canonical_wronskian_scalar θ₀ hε hu' hε_polar

/-! ### Canonical Complex Airy Ray Primitives -/

/-- First decaying-ray Airy primitive along the positive real half-line:
`A₁(θ₀, z) = -∫_{0}^{∞} Ai(e^{i(π/6 - θ₀)} (z + t)) dt`. -/
def airyRayA1 (θ₀ : ℝ) (z : ℂ) : ℂ :=
  -∫ t in Set.Ioi (0 : ℝ),
    TauCeti.airyAi (Complex.exp (Complex.I * (Real.pi / 6 - θ₀)) * (z + (t : ℂ)))

/-- Function-level unfolding of `airyRayA1`. -/
theorem airyRayA1_def (θ₀ : ℝ) : airyRayA1 θ₀ = fun z ↦
    -∫ t in Set.Ioi (0 : ℝ),
      TauCeti.airyAi (Complex.exp (Complex.I * (Real.pi / 6 - θ₀)) * (z + (t : ℂ))) := by rfl

@[simp]
theorem airyRayA1_apply (θ₀ : ℝ) (z : ℂ) : airyRayA1 θ₀ z =
    -∫ t in Set.Ioi (0 : ℝ),
      TauCeti.airyAi (Complex.exp (Complex.I * (Real.pi / 6 - θ₀)) * (z + (t : ℂ))) := by rfl

/-- Second decaying-ray Airy primitive: `A₂(θ₀, z) = -∫_{0}^{∞} A₁(θ₀, z + t) dt`. -/
def airyRayA2 (θ₀ : ℝ) (z : ℂ) : ℂ := -∫ t in Set.Ioi (0 : ℝ), airyRayA1 θ₀ (z + (t : ℂ))

/-- Function-level unfolding of `airyRayA2`. -/
theorem airyRayA2_def (θ₀ : ℝ) :
    airyRayA2 θ₀ = fun z ↦ -∫ t in Set.Ioi (0 : ℝ), airyRayA1 θ₀ (z + (t : ℂ)) := by rfl

@[simp]
theorem airyRayA2_apply (θ₀ : ℝ) (z : ℂ) :
    airyRayA2 θ₀ z = -∫ t in Set.Ioi (0 : ℝ), airyRayA1 θ₀ (z + (t : ℂ)) := by rfl

/-- Phase-normalized decaying-ray Airy integral `A₀(θ₀, z) = -e^{i(π/6 - θ₀)} A₁(θ₀, z)`. -/
def airyIntA0 (θ₀ : ℝ) (z : ℂ) : ℂ :=
  -Complex.exp (Complex.I * (Real.pi / 6 - θ₀)) * airyRayA1 θ₀ z

/-- Function-level unfolding of `airyIntA0`. -/
theorem airyIntA0_def (θ₀ : ℝ) :
    airyIntA0 θ₀ = fun z ↦ -Complex.exp (Complex.I * (Real.pi / 6 - θ₀)) * airyRayA1 θ₀ z := by
  rfl

@[simp]
theorem airyIntA0_apply (θ₀ : ℝ) (z : ℂ) :
    airyIntA0 θ₀ z = -Complex.exp (Complex.I * (Real.pi / 6 - θ₀)) * airyRayA1 θ₀ z := by rfl

/-- First growing-ray Airy primitive along `[0, z]`:
`B₁(θ₀, z) = ∫_{0}^{1} z * Ai(e^{i(5π/6 - θ₀)} s z) ds`. -/
def airyRayB1 (θ₀ : ℝ) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1,
    z * TauCeti.airyAi (Complex.exp (Complex.I * (5 * Real.pi / 6 - θ₀)) * ((s : ℂ) * z))

/-- Function-level unfolding of `airyRayB1`. -/
theorem airyRayB1_def (θ₀ : ℝ) : airyRayB1 θ₀ = fun z ↦ ∫ s in (0 : ℝ)..1,
    z * TauCeti.airyAi (Complex.exp (Complex.I * (5 * Real.pi / 6 - θ₀)) * ((s : ℂ) * z)) := by
  rfl

@[simp]
theorem airyRayB1_apply (θ₀ : ℝ) (z : ℂ) : airyRayB1 θ₀ z = ∫ s in (0 : ℝ)..1,
    z * TauCeti.airyAi (Complex.exp (Complex.I * (5 * Real.pi / 6 - θ₀)) * ((s : ℂ) * z)) := by
  rfl

/-- Second growing-ray Airy primitive along `[0, z]`: `B₂(θ₀, z) = ∫_{0}^{1} z * B₁(θ₀, s z) ds`. -/
def airyRayB2 (θ₀ : ℝ) (z : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, z * airyRayB1 θ₀ ((s : ℂ) * z)

/-- Function-level unfolding of `airyRayB2`. -/
theorem airyRayB2_def (θ₀ : ℝ) :
    airyRayB2 θ₀ = fun z ↦ ∫ s in (0 : ℝ)..1, z * airyRayB1 θ₀ ((s : ℂ) * z) := by rfl

@[simp]
theorem airyRayB2_apply (θ₀ : ℝ) (z : ℂ) :
    airyRayB2 θ₀ z = ∫ s in (0 : ℝ)..1, z * airyRayB1 θ₀ ((s : ℂ) * z) := by rfl

/-- Value of `airyRayB1` at the origin: `airyRayB1 θ₀ 0 = 0`. -/
theorem airyRayB1_zero (θ₀ : ℝ) : airyRayB1 θ₀ 0 = 0 := by simp [airyRayB1_apply]

/-- Value of `airyRayB2` at the origin: `airyRayB2 θ₀ 0 = 0`. -/
theorem airyRayB2_zero (θ₀ : ℝ) : airyRayB2 θ₀ 0 = 0 := by simp [airyRayB2_apply]

/-- On the real axis, `airyRayB1 θ₀ Y` equals the interval integral from `0` to `Y` of the
rotated Airy function. -/
theorem airyRayB1_ofReal (θ₀ Y : ℝ) :
    airyRayB1 θ₀ (Y : ℂ) =
      ∫ t in (0 : ℝ)..Y,
        TauCeti.airyAi (Complex.exp (Complex.I * (5 * Real.pi / 6 - θ₀)) * (t : ℂ)) := by
  rw [airyRayB1_apply, intervalIntegral.integral_const_mul, ← Complex.real_smul]
  simp_rw [← Complex.ofReal_mul]
  simpa using intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun t : ℝ ↦ TauCeti.airyAi (Complex.exp (Complex.I * (5 * Real.pi / 6 - θ₀)) * (t : ℂ))) Y

/-- On the real axis, `airyRayB2 θ₀ Y` equals the interval integral from `0` to `Y` of
`airyRayB1 θ₀`. -/
theorem airyRayB2_ofReal (θ₀ Y : ℝ) :
    airyRayB2 θ₀ (Y : ℂ) = ∫ t in (0 : ℝ)..Y, airyRayB1 θ₀ (t : ℂ) := by
  rw [airyRayB2_apply, intervalIntegral.integral_const_mul, ← Complex.real_smul]
  simp_rw [← Complex.ofReal_mul]
  simpa using intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun t : ℝ ↦ airyRayB1 θ₀ (t : ℂ)) Y

/-- Continuity of `airyRayB1 θ₀` on `ℂ`. -/
theorem continuous_airyRayB1 (θ₀ : ℝ) : Continuous (airyRayB1 θ₀) := by
  rw [airyRayB1_def]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact continuous_fst.mul (TauCeti.differentiable_airyAi.continuous.comp
    (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst)))

/-- Continuity of `airyRayB2 θ₀` on `ℂ`. -/
theorem continuous_airyRayB2 (θ₀ : ℝ) : Continuous (airyRayB2 θ₀) := by
  rw [airyRayB2_def]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact continuous_fst.mul ((continuous_airyRayB1 θ₀).comp
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst))

/-- Real-line fundamental theorem of calculus for `airyRayB1`. -/
theorem hasDerivAt_airyRayB1_ofReal (θ₀ Y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ airyRayB1 θ₀ (x : ℂ))
      (TauCeti.airyAi (Complex.exp (Complex.I * (5 * Real.pi / 6 - θ₀)) * (Y : ℂ))) Y := by
  rw [show (fun x : ℝ ↦ airyRayB1 θ₀ (x : ℂ)) = fun x : ℝ ↦ ∫ t in (0 : ℝ)..x,
      TauCeti.airyAi (Complex.exp (Complex.I * (5 * Real.pi / 6 - θ₀)) * (t : ℂ)) from
    funext (airyRayB1_ofReal θ₀)]
  have hc : Continuous (fun t : ℝ ↦
      TauCeti.airyAi (Complex.exp (Complex.I * (5 * Real.pi / 6 - θ₀)) * (t : ℂ))) :=
    TauCeti.differentiable_airyAi.continuous.comp (continuous_const.mul Complex.continuous_ofReal)
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 Y) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- Real-line derivative formula for `airyRayB1`. -/
theorem deriv_airyRayB1_ofReal (θ₀ Y : ℝ) :
    deriv (fun x : ℝ ↦ airyRayB1 θ₀ (x : ℂ)) Y =
      TauCeti.airyAi (Complex.exp (Complex.I * (5 * Real.pi / 6 - θ₀)) * (Y : ℂ)) :=
  (hasDerivAt_airyRayB1_ofReal θ₀ Y).deriv

/-- Real-line fundamental theorem of calculus for `airyRayB2`. -/
theorem hasDerivAt_airyRayB2_ofReal (θ₀ Y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ airyRayB2 θ₀ (x : ℂ)) (airyRayB1 θ₀ (Y : ℂ)) Y := by
  rw [show (fun x : ℝ ↦ airyRayB2 θ₀ (x : ℂ)) = fun x : ℝ ↦ ∫ t in (0 : ℝ)..x,
      airyRayB1 θ₀ (t : ℂ) from funext (airyRayB2_ofReal θ₀)]
  have hc := (continuous_airyRayB1 θ₀).comp Complex.continuous_ofReal
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 Y) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- Real-line derivative formula for `airyRayB2`. -/
theorem deriv_airyRayB2_ofReal (θ₀ Y : ℝ) :
    deriv (fun x : ℝ ↦ airyRayB2 θ₀ (x : ℂ)) Y = airyRayB1 θ₀ (Y : ℂ) :=
  (hasDerivAt_airyRayB2_ofReal θ₀ Y).deriv

end ComplexAiry
