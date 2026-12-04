module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity
import PaperLib.Optimization.Nonconvex.RiemannianRetraction.StochasticMomentum

/-!
# Stochastic Recursive Momentum (STORM): Potential-Function Convergence Rate

Full Cutkosky–Orabona STORM / Riemannian recursive-momentum convergence theorems built on the
real-analytic and variance-recurrence core in
`PaperLib.Optimization.Nonconvex.RiemannianRetraction.StochasticMomentum`:

1. **Split-smoothness convergence theorem** (`storm_convergence_bound_split`):
   separates objective smoothness `L > 0` (descent), stochastic gradient smoothness `L_s > 0`
   (variance recurrence), potential weight `A > 8`, and initial batch reduction `B ≥ 1`.
2. **Canonical STORM convergence theorem** (`storm_convergence_bound`):
   exact Cutkosky–Orabona / recursive-momentum rate (`A = 12`, `B = 1`, `L_s = L`), proving
   `𝔼[(1 / T) ∑_{t<T} ‖∇ψ_t‖] ≤ (w^{1/6} √(2M) + 2 M^{3/4}) / √T + 2 √M δ^{1/3} / T^{1/3}`.
3. **`L`-scaling parameterizations** (`storm_param_kappa_div_L`, `storm_param_b_eq_rpow_one_third`):
   clean scaling formulas for `κ = a / L` and `w = (4 a)^3`.

## Main declarations

- `PaperLib.Optimization.RiemannianRetraction.storm_convergence_bound_split`
- `PaperLib.Optimization.RiemannianRetraction.storm_convergence_bound`
- `PaperLib.Optimization.RiemannianRetraction.storm_param_kappa_div_L`
- `PaperLib.Optimization.RiemannianRetraction.storm_param_b_eq_rpow_one_third`
-/

public section

open MeasureTheory

noncomputable section

namespace PaperLib.Optimization.RiemannianRetraction

section Helpers

private lemma integral_sq_nonneg_le_sq_of_discrim {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ}
    (hU2 : Integrable (fun ω ↦ (U ω) ^ 2) μ) (hV2 : Integrable (fun ω ↦ (V ω) ^ 2) μ)
    (hUV : Integrable (fun ω ↦ U ω * V ω) μ) :
    (∫ ω, U ω * V ω ∂μ) ^ 2 ≤ (∫ ω, (U ω) ^ 2 ∂μ) * (∫ ω, (V ω) ^ 2 ∂μ) := by
  have hquad : ∀ α : ℝ,
      0 ≤ α ^ 2 * (∫ ω, (U ω) ^ 2 ∂μ) - 2 * α * (∫ ω, U ω * V ω ∂μ) +
        (∫ ω, (V ω) ^ 2 ∂μ) := fun α ↦ by
    have hI : 0 ≤ ∫ ω, (α * U ω - V ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have heq : ∫ ω, (α * U ω - V ω) ^ 2 ∂μ =
        α ^ 2 * (∫ ω, (U ω) ^ 2 ∂μ) - 2 * α * (∫ ω, U ω * V ω ∂μ) +
          (∫ ω, (V ω) ^ 2 ∂μ) := by
      calc
        ∫ ω, (α * U ω - V ω) ^ 2 ∂μ
            = ∫ ω, ((α ^ 2 * (U ω) ^ 2 - 2 * α * (U ω * V ω)) + (V ω) ^ 2) ∂μ :=
              integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
        _ = (∫ ω, (α ^ 2 * (U ω) ^ 2 - 2 * α * (U ω * V ω)) ∂μ) + ∫ ω, (V ω) ^ 2 ∂μ :=
              integral_add ((hU2.const_mul (α ^ 2)).sub (hUV.const_mul (2 * α))) hV2
        _ = α ^ 2 * (∫ ω, (U ω) ^ 2 ∂μ) - 2 * α * (∫ ω, U ω * V ω ∂μ) +
              ∫ ω, (V ω) ^ 2 ∂μ := by
              rw [integral_sub (hU2.const_mul (α ^ 2)) (hUV.const_mul (2 * α)),
                integral_const_mul, integral_const_mul]
    linarith
  set A : ℝ := ∫ ω, (U ω) ^ 2 ∂μ
  set B : ℝ := ∫ ω, U ω * V ω ∂μ
  set C : ℝ := ∫ ω, (V ω) ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg (U ω)
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hq : ∀ α : ℝ, 0 ≤ -2 * α * B + C := fun α ↦ by
      have h := hquad α; rw [← hA_eq, mul_zero, zero_sub] at h; linarith
    have hB0 : B = 0 := by
      by_contra hne
      have := hq ((C + 1) / (2 * B))
      have hcalc : -2 * ((C + 1) / (2 * B)) * B + C = -1 := by field_simp [hne]; ring
      linarith
    rw [hB0, zero_pow (by decide : 2 ≠ 0), ← hA_eq, zero_mul]
  · have hq := hquad (B / A)
    have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hcalc] at hq
    have hdiv : B ^ 2 / A ≤ C := by linarith
    rwa [div_le_iff₀ hA_pos, mul_comm C A] at hdiv

private lemma rpow_le_tangent_one_third {u m : ℝ} (hu : 0 ≤ u) (hm : 0 < m) :
    u ^ (1 / 3 : ℝ) ≤ m ^ (1 / 3 : ℝ) + (u - m) / (3 * m ^ (2 / 3 : ℝ)) := by
  set a : ℝ := u ^ (1 / 3 : ℝ)
  set b : ℝ := m ^ (1 / 3 : ℝ)
  have ha0 : 0 ≤ a := Real.rpow_nonneg hu _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hm _
  have hpoly : 3 * b ^ 2 * (a - b) ≤ a ^ 3 - b ^ 3 := by
    have : 0 ≤ (a - b) ^ 2 * (a + 2 * b) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith [show a ^ 3 - b ^ 3 - 3 * b ^ 2 * (a - b) = (a - b) ^ 2 * (a + 2 * b) by ring]
  have hdiv : a - b ≤ (u - m) / (3 * b ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [rpow_one_third_cubed hm.le, rpow_one_third_cubed hu]
  rw [← rpow_one_third_sq hm.le]
  linarith

private lemma rpow_le_tangent_two_thirds {u m : ℝ} (hu : 0 ≤ u) (hm : 0 < m) :
    u ^ (2 / 3 : ℝ) ≤ m ^ (2 / 3 : ℝ) + 2 * (u - m) / (3 * m ^ (1 / 3 : ℝ)) := by
  set a : ℝ := u ^ (1 / 3 : ℝ)
  set b : ℝ := m ^ (1 / 3 : ℝ)
  have ha0 : 0 ≤ a := Real.rpow_nonneg hu _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hm _
  have hpoly : 3 * b * (a ^ 2 - b ^ 2) ≤ 2 * (a ^ 3 - b ^ 3) := by
    have : 0 ≤ (a - b) ^ 2 * (2 * a + b) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith [show 2 * (a ^ 3 - b ^ 3) - 3 * b * (a ^ 2 - b ^ 2) =
      (a - b) ^ 2 * (2 * a + b) by ring]
  have hdiv : a ^ 2 - b ^ 2 ≤ 2 * (u - m) / (3 * b) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [rpow_one_third_cubed hm.le, rpow_one_third_cubed hu]
  have h1 : a ^ 2 = u ^ (2 / 3 : ℝ) := rpow_one_third_sq hu
  have h2 : b ^ 2 = m ^ (2 / 3 : ℝ) := rpow_one_third_sq hm.le
  linarith

private lemma integral_rpow_one_third_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZ1 : Integrable Z μ) (hZ13 : Integrable (fun ω ↦ (Z ω) ^ (1 / 3 : ℝ)) μ) :
    ∫ ω, (Z ω) ^ (1 / 3 : ℝ) ∂μ ≤ (∫ ω, Z ω ∂μ) ^ (1 / 3 : ℝ) := by
  set m : ℝ := ∫ ω, Z ω ∂μ
  rcases eq_or_lt_of_le (integral_nonneg (f := Z) (μ := μ) hZ0) with hm_eq | hm_pos
  · have hae : Z =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hZ0 hZ1).mp hm_eq.symm
    have hae_pow : (fun ω ↦ (Z ω) ^ (1 / 3 : ℝ)) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hae] with ω hω; simp [hω]
    rw [integral_congr_ae hae_pow, integral_zero, show m = 0 from hm_eq.symm,
      Real.zero_rpow (by norm_num)]
  · have hmono := integral_mono hZ13
      ((integrable_const _).add ((hZ1.sub (integrable_const m)).div_const _))
      fun ω ↦ rpow_le_tangent_one_third (hZ0 ω) hm_pos
    have hint_sub : Integrable (fun ω ↦ (Z ω - m) / (3 * m ^ (2 / 3 : ℝ))) μ :=
      (hZ1.sub (integrable_const m)).div_const _
    have hI_rhs : ∫ ω, (m ^ (1 / 3 : ℝ) + (Z ω - m) / (3 * m ^ (2 / 3 : ℝ))) ∂μ =
        m ^ (1 / 3 : ℝ) := by
      rw [integral_add (integrable_const _) hint_sub, integral_div,
        integral_sub hZ1 (integrable_const m), integral_const, integral_const, probReal_univ,
        one_smul, one_smul]
      change m ^ (1 / 3 : ℝ) + (m - m) / (3 * m ^ (2 / 3 : ℝ)) = m ^ (1 / 3 : ℝ)
      ring
    exact hmono.trans_eq hI_rhs

private lemma integral_rpow_two_thirds_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZ1 : Integrable Z μ) (hZ23 : Integrable (fun ω ↦ (Z ω) ^ (2 / 3 : ℝ)) μ) :
    ∫ ω, (Z ω) ^ (2 / 3 : ℝ) ∂μ ≤ (∫ ω, Z ω ∂μ) ^ (2 / 3 : ℝ) := by
  set m : ℝ := ∫ ω, Z ω ∂μ
  rcases eq_or_lt_of_le (integral_nonneg (f := Z) (μ := μ) hZ0) with hm_eq | hm_pos
  · have hae : Z =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hZ0 hZ1).mp hm_eq.symm
    have hae_pow : (fun ω ↦ (Z ω) ^ (2 / 3 : ℝ)) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hae] with ω hω; simp [hω]
    rw [integral_congr_ae hae_pow, integral_zero, show m = 0 from hm_eq.symm,
      Real.zero_rpow (by norm_num)]
  · have hmono := integral_mono hZ23
      ((integrable_const _).add (((hZ1.sub (integrable_const m)).const_mul 2).div_const _))
      fun ω ↦ rpow_le_tangent_two_thirds (hZ0 ω) hm_pos
    have hint_sub : Integrable (fun ω ↦ 2 * (Z ω - m) / (3 * m ^ (1 / 3 : ℝ))) μ :=
      ((hZ1.sub (integrable_const m)).const_mul 2).div_const _
    have hI_rhs : ∫ ω, (m ^ (2 / 3 : ℝ) + 2 * (Z ω - m) / (3 * m ^ (1 / 3 : ℝ))) ∂μ =
        m ^ (2 / 3 : ℝ) := by
      rw [integral_add (integrable_const _) hint_sub, integral_div, integral_const_mul,
        integral_sub hZ1 (integrable_const m), integral_const, integral_const, probReal_univ,
        one_smul, one_smul]
      change m ^ (2 / 3 : ℝ) + 2 * (m - m) / (3 * m ^ (1 / 3 : ℝ)) = m ^ (2 / 3 : ℝ)
      ring
    exact hmono.trans_eq hI_rhs

private lemma storm_step_pointwise_le {L L_s G κ A η η_prev g_val st_val err_val : ℝ}
    (hL : 0 < L) (hLs : 0 < L_s) (hκ : 0 < κ) (hA : 8 < A)
    (hηp : 0 < η)
    (hinv_sub : η⁻¹ - η_prev⁻¹ ≤ (G ^ 2 / (7 * L * κ ^ 3)) * η)
    (ha_le1 : ((A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)) * η ^ 2 ≤ 1) :
    let c := (A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
    (-(η / 2) * g_val ^ 2 + (η / 2) * err_val ^ 2) +
        ((1 / (A * L_s ^ 2)) * (2 * (c * η ^ 2) ^ 2 / η * st_val ^ 2 +
            ((1 - c * η ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * η ^ 2) / η) * err_val ^ 2 +
            4 * (1 - c * η ^ 2) ^ 2 * L_s ^ 2 * η * g_val ^ 2) -
          (1 / (A * L_s ^ 2)) * (η_prev⁻¹ * err_val ^ 2)) ≤
      -(1 / 2 - 4 / A) * η * g_val ^ 2 + (2 * c ^ 2 / (A * L_s ^ 2)) * η ^ 3 * st_val ^ 2 := by
  intro c
  have hA_pos : 0 < A := by linarith
  have hALs_pos : 0 < A * L_s ^ 2 := by positivity
  have hc0 : 0 ≤ c := by positivity
  have ha0 : 0 ≤ c * η ^ 2 := mul_nonneg hc0 (sq_nonneg _)
  have h1ma_nn : 0 ≤ 1 - c * η ^ 2 := by
    have : c * η ^ 2 ≤ 1 := ha_le1
    linarith
  have h1ma_sq : (1 - c * η ^ 2) ^ 2 ≤ 1 - c * η ^ 2 := by nlinarith
  have h1ma_sq1 : (1 - c * η ^ 2) ^ 2 ≤ 1 := by nlinarith
  have herr_coeff :
      η / 2 + (1 / (A * L_s ^ 2)) *
          ((1 - c * η ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * η ^ 2) / η - η_prev⁻¹) ≤ 0 := by
    have hstep_a :
        (1 - c * η ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * η ^ 2) / η ≤
          (1 - c * η ^ 2) * (1 + 4 * L_s ^ 2 * η ^ 2) / η :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1ma_sq (by positivity)) hηp.le
    have hstep_b :
        (1 - c * η ^ 2) * (1 + 4 * L_s ^ 2 * η ^ 2) / η ≤ η⁻¹ + (4 * L_s ^ 2 - c) * η := by
      have hexp : (1 - c * η ^ 2) * (1 + 4 * L_s ^ 2 * η ^ 2) =
          1 + (4 * L_s ^ 2 - c) * η ^ 2 - 4 * c * L_s ^ 2 * η ^ 4 := by ring
      have hnum : (1 - c * η ^ 2) * (1 + 4 * L_s ^ 2 * η ^ 2) ≤
          1 + (4 * L_s ^ 2 - c) * η ^ 2 := by
        have hdrop : 0 ≤ 4 * c * L_s ^ 2 * η ^ 4 := by positivity
        linarith [hexp, hdrop]
      calc
        (1 - c * η ^ 2) * (1 + 4 * L_s ^ 2 * η ^ 2) / η
            ≤ (1 + (4 * L_s ^ 2 - c) * η ^ 2) / η := div_le_div_of_nonneg_right hnum hηp.le
        _ = η⁻¹ + (4 * L_s ^ 2 - c) * η := by field_simp [hηp.ne']
    have hc_eq : 4 * L_s ^ 2 - c + G ^ 2 / (7 * L * κ ^ 3) = -(A * L_s ^ 2 / 2) := by
      dsimp only [c]; ring
    have hcombine :
        (1 - c * η ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * η ^ 2) / η - η_prev⁻¹ ≤
          -(A * L_s ^ 2 / 2) * η := by
      have hsub1 : η⁻¹ + (4 * L_s ^ 2 - c) * η - η_prev⁻¹ =
          (η⁻¹ - η_prev⁻¹) + (4 * L_s ^ 2 - c) * η := by ring
      have hsub2 : (G ^ 2 / (7 * L * κ ^ 3)) * η + (4 * L_s ^ 2 - c) * η =
          -(A * L_s ^ 2 / 2) * η := by
        rw [← hc_eq]; ring
      linarith [hstep_a, hstep_b, hinv_sub, hsub1, hsub2]
    have hscaled :
        (1 / (A * L_s ^ 2)) *
            ((1 - c * η ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * η ^ 2) / η - η_prev⁻¹) ≤ -(η / 2) := by
      calc
        (1 / (A * L_s ^ 2)) *
            ((1 - c * η ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * η ^ 2) / η - η_prev⁻¹)
            ≤ (1 / (A * L_s ^ 2)) * (-(A * L_s ^ 2 / 2) * η) :=
              mul_le_mul_of_nonneg_left hcombine (by positivity)
        _ = -(η / 2) := by field_simp [hA_pos.ne', hLs.ne']
    linarith
  have hgrad_coeff :
      -(η / 2) + (1 / (A * L_s ^ 2)) * (4 * (1 - c * η ^ 2) ^ 2 * L_s ^ 2 * η) ≤
        -(1 / 2 - 4 / A) * η := by
    have h1 :
        (1 / (A * L_s ^ 2)) * (4 * (1 - c * η ^ 2) ^ 2 * L_s ^ 2 * η) ≤ (4 / A) * η := by
      calc
        (1 / (A * L_s ^ 2)) * (4 * (1 - c * η ^ 2) ^ 2 * L_s ^ 2 * η)
            = (1 - c * η ^ 2) ^ 2 * ((1 / (A * L_s ^ 2)) * (4 * L_s ^ 2 * η)) := by ring
        _ ≤ 1 * ((1 / (A * L_s ^ 2)) * (4 * L_s ^ 2 * η)) :=
              mul_le_mul_of_nonneg_right h1ma_sq1 (by positivity)
        _ = (4 / A) * η := by field_simp [hA_pos.ne', hLs.ne']
    linarith
  have hlog_eq :
      (1 / (A * L_s ^ 2)) * (2 * (c * η ^ 2) ^ 2 / η * st_val ^ 2) =
        (2 * c ^ 2 / (A * L_s ^ 2)) * η ^ 3 * st_val ^ 2 := by
    field_simp [hALs_pos.ne', hηp.ne']
  have h_err_term := mul_le_mul_of_nonneg_right herr_coeff (sq_nonneg err_val)
  have h_grad_term := mul_le_mul_of_nonneg_right hgrad_coeff (sq_nonneg g_val)
  calc
    (-(η / 2) * g_val ^ 2 + (η / 2) * err_val ^ 2) +
        ((1 / (A * L_s ^ 2)) * (2 * (c * η ^ 2) ^ 2 / η * st_val ^ 2 +
            ((1 - c * η ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * η ^ 2) / η) * err_val ^ 2 +
            4 * (1 - c * η ^ 2) ^ 2 * L_s ^ 2 * η * g_val ^ 2) -
          (1 / (A * L_s ^ 2)) * (η_prev⁻¹ * err_val ^ 2))
        = (-(η / 2) + (1 / (A * L_s ^ 2)) * (4 * (1 - c * η ^ 2) ^ 2 * L_s ^ 2 * η)) * g_val ^ 2 +
            (η / 2 + (1 / (A * L_s ^ 2)) *
              ((1 - c * η ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * η ^ 2) / η - η_prev⁻¹)) * err_val ^ 2 +
            (1 / (A * L_s ^ 2)) * (2 * (c * η ^ 2) ^ 2 / η * st_val ^ 2) := by ring
    _ ≤ -(1 / 2 - 4 / A) * η * g_val ^ 2 + 0 +
          (2 * c ^ 2 / (A * L_s ^ 2)) * η ^ 3 * st_val ^ 2 := by
          rw [hlog_eq]; nlinarith [h_grad_term, h_err_term]
    _ = -(1 / 2 - 4 / A) * η * g_val ^ 2 +
          (2 * c ^ 2 / (A * L_s ^ 2)) * η ^ 3 * st_val ^ 2 := by ring

private lemma storm_step_potential_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ} (t : ℕ) (ht : t < T)
    {L L_s G κ w A : ℝ} (hL : 0 < L) (hLs : 0 < L_s) (hG : 0 < G) (hκ : 0 < κ) (hA : 8 < A)
    (hw1 : (4 * L * κ) ^ 3 ≤ w) (hw2 : 2 * G ^ 2 ≤ w)
    {ψVal gradNorm stochGradNorm errNorm : ℕ → Ω → ℝ}
    (hst0 : ∀ k ω, 0 ≤ stochGradNorm k ω) (hstG : ∀ k ω, stochGradNorm k ω ≤ G)
    (hc_le1 : ∀ k ω,
      ((A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)) *
        (κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ)) ^ 2 ≤ 1)
    (hdescent : ∀ k < T,
      let η := fun j ω' ↦
        κ / (w + ∑ i ∈ Finset.range (j + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      ∫ ω, (ψVal (k + 1) ω - ψVal k ω) ∂μ ≤
        ∫ ω, (-(η k ω / 2) * (gradNorm k ω) ^ 2 + (η k ω / 2) * (errNorm k ω) ^ 2) ∂μ)
    (hrec : ∀ k < T,
      let η := fun j ω' ↦
        κ / (w + ∑ i ∈ Finset.range (j + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      let c := (A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
      ∫ ω, (η k ω)⁻¹ * (errNorm (k + 1) ω) ^ 2 ∂μ ≤
        ∫ ω, (2 * (c * (η k ω) ^ 2) ^ 2 / η k ω * (stochGradNorm (k + 1) ω) ^ 2 +
          ((1 - c * (η k ω) ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * (η k ω) ^ 2) / η k ω) *
            (errNorm k ω) ^ 2 +
          4 * (1 - c * (η k ω) ^ 2) ^ 2 * L_s ^ 2 * η k ω * (gradNorm k ω) ^ 2) ∂μ)
    (hint_ψ : ∀ k ≤ T, Integrable (ψVal k) μ)
    (hint_eta_grad : ∀ k < T,
      let η := fun j ω' ↦
        κ / (w + ∑ i ∈ Finset.range (j + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ η k ω * (gradNorm k ω) ^ 2) μ)
    (hint_eta_err : ∀ k < T,
      let η := fun j ω' ↦
        κ / (w + ∑ i ∈ Finset.range (j + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ η k ω * (errNorm k ω) ^ 2) μ)
    (hint_inv_eta_err : ∀ k ≤ T,
      let η_prev := fun ω' ↦
        if k = 0 then κ / w ^ (1 / 3 : ℝ)
        else κ / (w + ∑ i ∈ Finset.range k, (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ (η_prev ω)⁻¹ * (errNorm k ω) ^ 2) μ)
    (hint_log_term : ∀ k < T,
      let η := fun j ω' ↦
        κ / (w + ∑ i ∈ Finset.range (j + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      let c := (A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
      Integrable (fun ω ↦ 2 * (c * (η k ω) ^ 2) ^ 2 / η k ω * (stochGradNorm (k + 1) ω) ^ 2) μ)
    (hint_rec_mid : ∀ k < T,
      let η := fun j ω' ↦
        κ / (w + ∑ i ∈ Finset.range (j + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      let c := (A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
      Integrable (fun ω ↦
        ((1 - c * (η k ω) ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * (η k ω) ^ 2) / η k ω) *
          (errNorm k ω) ^ 2) μ)
    (hint_rec_grad : ∀ k < T,
      let η := fun j ω' ↦
        κ / (w + ∑ i ∈ Finset.range (j + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      let c := (A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
      Integrable (fun ω ↦
        4 * (1 - c * (η k ω) ^ 2) ^ 2 * L_s ^ 2 * η k ω * (gradNorm k ω) ^ 2) μ) :
    let η := fun j ω' ↦ κ / (w + ∑ i ∈ Finset.range (j + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
    let η_prev := fun k ω' ↦
      if k = 0 then κ / w ^ (1 / 3 : ℝ)
      else κ / (w + ∑ i ∈ Finset.range k, (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
    let c := (A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
    ∫ ω, ((ψVal (t + 1) ω + (1 / (A * L_s ^ 2)) * (η t ω)⁻¹ * (errNorm (t + 1) ω) ^ 2) -
        (ψVal t ω + (1 / (A * L_s ^ 2)) * (η_prev t ω)⁻¹ * (errNorm t ω) ^ 2)) ∂μ ≤
      ∫ ω, (-(1 / 2 - 4 / A) * η t ω * (gradNorm t ω) ^ 2 +
        (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 * (stochGradNorm (t + 1) ω) ^ 2) ∂μ := by
  intro η ηPrev c
  have hALs_pos : 0 < A * L_s ^ 2 := by positivity
  have hη_pos : ∀ ω, 0 < η t ω := fun ω ↦
    (storm_eta_pos_and_le hL hκ hw1 (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).1
  have hrec_scaled :
      ∫ ω, (1 / (A * L_s ^ 2)) * ((η t ω)⁻¹ * (errNorm (t + 1) ω) ^ 2) ∂μ ≤
        ∫ ω, (1 / (A * L_s ^ 2)) *
          (2 * (c * (η t ω) ^ 2) ^ 2 / η t ω * (stochGradNorm (t + 1) ω) ^ 2 +
            ((1 - c * (η t ω) ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * (η t ω) ^ 2) / η t ω) *
              (errNorm t ω) ^ 2 +
            4 * (1 - c * (η t ω) ^ 2) ^ 2 * L_s ^ 2 * η t ω * (gradNorm t ω) ^ 2) ∂μ := by
    rw [integral_const_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hrec t ht) (by positivity)
  have hint_rec_lhs :
      Integrable (fun ω ↦ (1 / (A * L_s ^ 2)) * ((η t ω)⁻¹ * (errNorm (t + 1) ω) ^ 2)) μ :=
    (hint_inv_eta_err (t + 1) (by omega)).const_mul (1 / (A * L_s ^ 2))
  have hint_rec_prev :
      Integrable (fun ω ↦ (1 / (A * L_s ^ 2)) * ((ηPrev t ω)⁻¹ * (errNorm t ω) ^ 2)) μ :=
    (hint_inv_eta_err t (by omega)).const_mul (1 / (A * L_s ^ 2))
  have hint_rec_rhs : Integrable (fun ω ↦ (1 / (A * L_s ^ 2)) *
      (2 * (c * (η t ω) ^ 2) ^ 2 / η t ω * (stochGradNorm (t + 1) ω) ^ 2 +
        ((1 - c * (η t ω) ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * (η t ω) ^ 2) / η t ω) *
          (errNorm t ω) ^ 2 +
        4 * (1 - c * (η t ω) ^ 2) ^ 2 * L_s ^ 2 * η t ω * (gradNorm t ω) ^ 2)) μ :=
    (((hint_log_term t ht).add (hint_rec_mid t ht)).add
      (hint_rec_grad t ht)).const_mul (1 / (A * L_s ^ 2))
  have hint_desc_lhs : Integrable (fun ω ↦ ψVal (t + 1) ω - ψVal t ω) μ :=
    (hint_ψ (t + 1) (by omega)).sub (hint_ψ t (by omega))
  have hint_desc_rhs : Integrable (fun ω ↦
      -(η t ω / 2) * (gradNorm t ω) ^ 2 + (η t ω / 2) * (errNorm t ω) ^ 2) μ :=
    (((hint_eta_grad t ht).const_mul (-1 / 2)).congr (Filter.Eventually.of_forall fun ω ↦ by
      ring)).add (((hint_eta_err t ht).const_mul (1 / 2)).congr
      (Filter.Eventually.of_forall fun ω ↦ by ring))
  have hcomb_int :
      ∫ ω, ((ψVal (t + 1) ω - ψVal t ω) +
          ((1 / (A * L_s ^ 2)) * ((η t ω)⁻¹ * (errNorm (t + 1) ω) ^ 2) -
            (1 / (A * L_s ^ 2)) * ((ηPrev t ω)⁻¹ * (errNorm t ω) ^ 2))) ∂μ ≤
        ∫ ω, ((-(η t ω / 2) * (gradNorm t ω) ^ 2 + (η t ω / 2) * (errNorm t ω) ^ 2) +
          ((1 / (A * L_s ^ 2)) *
            (2 * (c * (η t ω) ^ 2) ^ 2 / η t ω * (stochGradNorm (t + 1) ω) ^ 2 +
              ((1 - c * (η t ω) ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * (η t ω) ^ 2) / η t ω) *
                (errNorm t ω) ^ 2 +
              4 * (1 - c * (η t ω) ^ 2) ^ 2 * L_s ^ 2 * η t ω * (gradNorm t ω) ^ 2) -
            (1 / (A * L_s ^ 2)) * ((ηPrev t ω)⁻¹ * (errNorm t ω) ^ 2))) ∂μ := by
    have hdesc_t :
        ∫ ω, (ψVal (t + 1) ω - ψVal t ω) ∂μ ≤
          ∫ ω, (-(η t ω / 2) * (gradNorm t ω) ^ 2 + (η t ω / 2) * (errNorm t ω) ^ 2) ∂μ :=
      hdescent t ht
    have hsum := add_le_add hdesc_t (sub_le_sub_right hrec_scaled
      (∫ ω, (1 / (A * L_s ^ 2)) * ((ηPrev t ω)⁻¹ * (errNorm t ω) ^ 2) ∂μ))
    have hlhs_eq :
        ∫ ω, ((ψVal (t + 1) ω - ψVal t ω) +
            ((1 / (A * L_s ^ 2)) * ((η t ω)⁻¹ * (errNorm (t + 1) ω) ^ 2) -
              (1 / (A * L_s ^ 2)) * ((ηPrev t ω)⁻¹ * (errNorm t ω) ^ 2))) ∂μ =
          ∫ ω, (ψVal (t + 1) ω - ψVal t ω) ∂μ +
            (∫ ω, (1 / (A * L_s ^ 2)) * ((η t ω)⁻¹ * (errNorm (t + 1) ω) ^ 2) ∂μ -
              ∫ ω, (1 / (A * L_s ^ 2)) * ((ηPrev t ω)⁻¹ * (errNorm t ω) ^ 2) ∂μ) := by
      have hsub1 := (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)).trans
        (integral_sub hint_rec_lhs hint_rec_prev)
      exact (integral_add hint_desc_lhs (hint_rec_lhs.sub hint_rec_prev)).trans
        (congrArg (_ + ·) hsub1)
    have hrhs_eq :
        ∫ ω, ((-(η t ω / 2) * (gradNorm t ω) ^ 2 + (η t ω / 2) * (errNorm t ω) ^ 2) +
            ((1 / (A * L_s ^ 2)) *
              (2 * (c * (η t ω) ^ 2) ^ 2 / η t ω * (stochGradNorm (t + 1) ω) ^ 2 +
                ((1 - c * (η t ω) ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * (η t ω) ^ 2) / η t ω) *
                  (errNorm t ω) ^ 2 +
                4 * (1 - c * (η t ω) ^ 2) ^ 2 * L_s ^ 2 * η t ω * (gradNorm t ω) ^ 2) -
              (1 / (A * L_s ^ 2)) * ((ηPrev t ω)⁻¹ * (errNorm t ω) ^ 2))) ∂μ =
          ∫ ω, (-(η t ω / 2) * (gradNorm t ω) ^ 2 + (η t ω / 2) * (errNorm t ω) ^ 2) ∂μ +
            (∫ ω, (1 / (A * L_s ^ 2)) *
              (2 * (c * (η t ω) ^ 2) ^ 2 / η t ω * (stochGradNorm (t + 1) ω) ^ 2 +
                ((1 - c * (η t ω) ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * (η t ω) ^ 2) / η t ω) *
                  (errNorm t ω) ^ 2 +
                4 * (1 - c * (η t ω) ^ 2) ^ 2 * L_s ^ 2 * η t ω * (gradNorm t ω) ^ 2) ∂μ -
              ∫ ω, (1 / (A * L_s ^ 2)) * ((ηPrev t ω)⁻¹ * (errNorm t ω) ^ 2) ∂μ) := by
      have hsub2 := (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)).trans
        (integral_sub hint_rec_rhs hint_rec_prev)
      exact (integral_add hint_desc_rhs (hint_rec_rhs.sub hint_rec_prev)).trans
        (congrArg (_ + ·) hsub2)
    rw [hlhs_eq, hrhs_eq]
    exact hsum
  have hint_final_rhs : Integrable (fun ω ↦
      -(1 / 2 - 4 / A) * η t ω * (gradNorm t ω) ^ 2 +
        (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 * (stochGradNorm (t + 1) ω) ^ 2) μ := by
    have h1 : Integrable (fun ω ↦ -(1 / 2 - 4 / A) * η t ω * (gradNorm t ω) ^ 2) μ :=
      ((hint_eta_grad t ht).const_mul (-(1 / 2 - 4 / A))).congr
        (Filter.Eventually.of_forall fun ω ↦ by ring)
    have h2 : Integrable (fun ω ↦
        (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 * (stochGradNorm (t + 1) ω) ^ 2) μ :=
      ((hint_log_term t ht).const_mul (1 / (A * L_s ^ 2))).congr
        (Filter.Eventually.of_forall fun ω ↦ by
          have hηne : η t ω ≠ 0 := (hη_pos ω).ne'
          change (1 / (A * L_s ^ 2)) * (2 * (c * (η t ω) ^ 2) ^ 2 / η t ω *
              (stochGradNorm (t + 1) ω) ^ 2) =
            (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 * (stochGradNorm (t + 1) ω) ^ 2
          field_simp [hALs_pos.ne', hηne])
    exact h1.add h2
  rw [show (fun ω ↦ (ψVal (t + 1) ω + (1 / (A * L_s ^ 2)) * (η t ω)⁻¹ * (errNorm (t + 1) ω) ^ 2) -
      (ψVal t ω + (1 / (A * L_s ^ 2)) * (ηPrev t ω)⁻¹ * (errNorm t ω) ^ 2)) =
    fun ω ↦ (ψVal (t + 1) ω - ψVal t ω) +
      ((1 / (A * L_s ^ 2)) * ((η t ω)⁻¹ * (errNorm (t + 1) ω) ^ 2) -
        (1 / (A * L_s ^ 2)) * ((ηPrev t ω)⁻¹ * (errNorm t ω) ^ 2)) by ext ω; ring]
  refine hcomb_int.trans (integral_mono (hint_desc_rhs.add (hint_rec_rhs.sub hint_rec_prev))
    hint_final_rhs fun ω ↦ ?_)
  have hinv_sub : (η t ω)⁻¹ - (ηPrev t ω)⁻¹ ≤ (G ^ 2 / (7 * L * κ ^ 3)) * η t ω := by
    set S_prev : ℝ := ∑ i ∈ Finset.range t, (stochGradNorm i ω) ^ 2
    set S_curr : ℝ := ∑ i ∈ Finset.range (t + 1), (stochGradNorm i ω) ^ 2
    have hS_eq : S_curr = S_prev + (stochGradNorm t ω) ^ 2 :=
      Finset.sum_range_succ (fun i ↦ (stochGradNorm i ω) ^ 2) t
    have hS_step : S_curr - S_prev ≤ G ^ 2 := by
      have hsq : (stochGradNorm t ω) ^ 2 ≤ G ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (hst0 t ω), abs_of_pos hG]; exact hstG t ω)
      linarith
    have hinv_stmt := (storm_inv_eta_sub_le hL hκ hw1 hw2
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (by linarith [sq_nonneg (stochGradNorm t ω)])
      hS_step).2
    have hη_prev_eq : ηPrev t ω = κ / (w + S_prev) ^ (1 / 3 : ℝ) := by
      cases t with
      | zero => simp [ηPrev, S_prev]
      | succ m => rfl
    rwa [hη_prev_eq]
  exact storm_step_pointwise_le hL hLs hκ hA (hη_pos ω) hinv_sub (hc_le1 t ω)

private lemma storm_cs_jensen_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 0 < T)
    {L κ w δ M : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hw1 : (4 * L * κ) ^ 3 ≤ w)
    {gradNorm stochGradNorm noiseSq : ℕ → Ω → ℝ}
    (hgrad0 : ∀ t ω, 0 ≤ gradNorm t ω)
    (hnoise0 : ∀ t ω, 0 ≤ noiseSq t ω)
    (hnoise_bdd : ∀ t, ∫ ω, noiseSq t ω ∂μ ≤ δ ^ 2)
    (hvar_split : ∀ t ω,
      (stochGradNorm t ω) ^ 2 ≤ 2 * (gradNorm t ω) ^ 2 + 2 * noiseSq t ω)
    (hint_grad : ∀ t < T, Integrable (gradNorm t) μ)
    (hint_noise : ∀ t < T, Integrable (noiseSq t) μ)
    (hint_X : Integrable (fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2)) μ)
    (hint_etaX :
      let η_last := fun ω ↦ κ / (w + ∑ i ∈ Finset.range T, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ η_last ω * ∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2) μ)
    (hint_inv_eta_last :
      let η_last := fun ω ↦ κ / (w + ∑ i ∈ Finset.range T, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ (η_last ω)⁻¹) μ)
    (hint_nu_13 : Integrable (fun ω ↦
      (w + 2 * ∑ t ∈ Finset.range T, noiseSq t ω) ^ (1 / 3 : ℝ)) μ)
    (hint_X23 : Integrable (fun ω ↦
      (Real.sqrt (∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2)) ^ (2 / 3 : ℝ)) μ)
    (hη_X_bound :
      let η_last := fun ω ↦ κ / (w + ∑ i ∈ Finset.range T, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ)
      ∫ ω, η_last ω * ∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2 ∂μ ≤ κ * M) :
    ∫ ω, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gradNorm t ω) ∂μ ≤
      (w ^ (1 / 6 : ℝ) * Real.sqrt (2 * M) + 2 * M ^ (3 / 4 : ℝ)) / Real.sqrt T +
        2 * Real.sqrt M * δ ^ (1 / 3 : ℝ) / (T : ℝ) ^ (1 / 3 : ℝ) := by
  set η_last : Ω → ℝ := fun ω ↦
    κ / (w + ∑ i ∈ Finset.range T, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ)
  have hw_pos : 0 < w := lt_of_lt_of_le (pow_pos (by positivity : 0 < 4 * L * κ) 3) hw1
  have hη_last_pos : ∀ ω, 0 < η_last ω := fun ω ↦
    (storm_eta_pos_and_le hL hκ hw1 (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).1
  have hM_nonneg : 0 ≤ M := by
    have hX_nonneg : 0 ≤ ∫ ω, η_last ω * (∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2) ∂μ :=
      integral_nonneg fun ω ↦
        mul_nonneg (hη_last_pos ω).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact nonneg_of_mul_nonneg_right (hX_nonneg.trans hη_X_bound) hκ
  set X_rv : Ω → ℝ := fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2)
  set U_rv : Ω → ℝ := fun ω ↦ Real.sqrt (η_last ω) * X_rv ω
  set V_rv : Ω → ℝ := fun ω ↦ Real.sqrt ((η_last ω)⁻¹)
  have hU_sq : Integrable (fun ω ↦ (U_rv ω) ^ 2) μ := by
    rw [show (fun ω ↦ (U_rv ω) ^ 2) = fun ω ↦ η_last ω * ∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2 by
      ext ω; dsimp only [U_rv, X_rv]
      rw [mul_pow, Real.sq_sqrt (hη_last_pos ω).le,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]]
    exact hint_etaX
  have hV_sq : Integrable (fun ω ↦ (V_rv ω) ^ 2) μ := by
    rw [show (fun ω ↦ (V_rv ω) ^ 2) = fun ω ↦ (η_last ω)⁻¹ by
      ext ω; exact Real.sq_sqrt (inv_nonneg.mpr (hη_last_pos ω).le)]
    exact hint_inv_eta_last
  have hUV_eq : ∀ ω, U_rv ω * V_rv ω = X_rv ω := fun ω ↦ by
    dsimp only [U_rv, V_rv]
    rw [mul_assoc, mul_comm (X_rv ω), ← mul_assoc, ← Real.sqrt_mul (hη_last_pos ω).le,
      mul_inv_cancel₀ (hη_last_pos ω).ne', Real.sqrt_one, one_mul]
  have hCS_X :
      (∫ ω, X_rv ω ∂μ) ^ 2 ≤
        (∫ ω, η_last ω * ∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2 ∂μ) *
          (∫ ω, (η_last ω)⁻¹ ∂μ) := by
    have hCS := integral_sq_nonneg_le_sq_of_discrim hU_sq hV_sq
      (hint_X.congr (Filter.Eventually.of_forall fun ω ↦ (hUV_eq ω).symm))
    have hU2_eq : ∫ ω, (U_rv ω) ^ 2 ∂μ =
        ∫ ω, η_last ω * ∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [U_rv, X_rv]
        rw [mul_pow, Real.sq_sqrt (hη_last_pos ω).le,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
    have hV2_eq : ∫ ω, (V_rv ω) ^ 2 ∂μ = ∫ ω, (η_last ω)⁻¹ ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        Real.sq_sqrt (inv_nonneg.mpr (hη_last_pos ω).le))
    rwa [integral_congr_ae (Filter.Eventually.of_forall hUV_eq), hU2_eq, hV2_eq] at hCS
  have hinv_last_pt : ∀ ω, (η_last ω)⁻¹ ≤
      κ⁻¹ * ((w + 2 * ∑ t ∈ Finset.range T, noiseSq t ω) ^ (1 / 3 : ℝ) +
        (2 : ℝ) ^ (1 / 3 : ℝ) * (X_rv ω) ^ (2 / 3 : ℝ)) := fun ω ↦ by
    have hsum_le :
        w + ∑ t ∈ Finset.range T, (stochGradNorm t ω) ^ 2 ≤
          (w + 2 * ∑ t ∈ Finset.range T, noiseSq t ω) + 2 * (X_rv ω) ^ 2 := by
      have hX2 : (X_rv ω) ^ 2 = ∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsum_var :
          ∑ t ∈ Finset.range T, (stochGradNorm t ω) ^ 2 ≤
            2 * ∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2 +
              2 * ∑ t ∈ Finset.range T, noiseSq t ω := by
        calc
          ∑ t ∈ Finset.range T, (stochGradNorm t ω) ^ 2
              ≤ ∑ t ∈ Finset.range T, (2 * (gradNorm t ω) ^ 2 + 2 * noiseSq t ω) :=
                Finset.sum_le_sum fun t _ ↦ hvar_split t ω
          _ = 2 * ∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2 +
                2 * ∑ t ∈ Finset.range T, noiseSq t ω := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith
    have h_rpow1 := Real.rpow_le_rpow (by
      have := Finset.sum_nonneg fun t (_ : t ∈ Finset.range T) ↦ sq_nonneg (stochGradNorm t ω)
      linarith) hsum_le (by positivity : (0 : ℝ) ≤ 1 / 3)
    have hnoise_sum_nn : 0 ≤ ∑ t ∈ Finset.range T, noiseSq t ω :=
      Finset.sum_nonneg fun t _ ↦ hnoise0 t ω
    have h_subadd := rpow_add_le_of_mem_Ioc
      (a := w + 2 * ∑ t ∈ Finset.range T, noiseSq t ω) (b := 2 * (X_rv ω) ^ 2) (p := 1 / 3)
      (by linarith) (mul_nonneg zero_le_two (sq_nonneg _)) (by positivity) (by norm_num)
    have h2X : (2 * (X_rv ω) ^ 2) ^ (1 / 3 : ℝ) =
        (2 : ℝ) ^ (1 / 3 : ℝ) * (X_rv ω) ^ (2 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg _)]
      congr 1
      dsimp only [X_rv]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
      norm_num
    rw [show (η_last ω)⁻¹ =
      κ⁻¹ * (w + ∑ i ∈ Finset.range T, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ) by
      dsimp only [η_last]; rw [inv_div, div_eq_inv_mul]]
    exact mul_le_mul_of_nonneg_left (h_rpow1.trans (h_subadd.trans_eq (by rw [h2X])))
      (inv_nonneg.mpr hκ.le)
  have hinv_last_int_le :
      ∫ ω, (η_last ω)⁻¹ ∂μ ≤
        κ⁻¹ * ((w + 2 * (T : ℝ) * δ ^ 2) ^ (1 / 3 : ℝ) +
          (2 : ℝ) ^ (1 / 3 : ℝ) * (∫ ω, X_rv ω ∂μ) ^ (2 / 3 : ℝ)) := by
    have hm := integral_mono hint_inv_eta_last
      ((hint_nu_13.add (hint_X23.const_mul _)).const_mul κ⁻¹) hinv_last_pt
    have hrhs_eq :
        ∫ ω, κ⁻¹ * ((w + 2 * ∑ t ∈ Finset.range T, noiseSq t ω) ^ (1 / 3 : ℝ) +
            (2 : ℝ) ^ (1 / 3 : ℝ) * (X_rv ω) ^ (2 / 3 : ℝ)) ∂μ =
          κ⁻¹ * (∫ ω, (w + 2 * ∑ t ∈ Finset.range T, noiseSq t ω) ^ (1 / 3 : ℝ) ∂μ +
            (2 : ℝ) ^ (1 / 3 : ℝ) * ∫ ω, (X_rv ω) ^ (2 / 3 : ℝ) ∂μ) := by
      rw [integral_const_mul, integral_add hint_nu_13 (hint_X23.const_mul _), integral_const_mul]
    have hm' : ∫ ω, (η_last ω)⁻¹ ∂μ ≤
        κ⁻¹ * (∫ ω, (w + 2 * ∑ t ∈ Finset.range T, noiseSq t ω) ^ (1 / 3 : ℝ) ∂μ +
          (2 : ℝ) ^ (1 / 3 : ℝ) * ∫ ω, (X_rv ω) ^ (2 / 3 : ℝ) ∂μ) :=
      hm.trans_eq hrhs_eq
    have hnu_nn : ∀ ω, 0 ≤ w + 2 * ∑ t ∈ Finset.range T, noiseSq t ω := fun ω ↦
      add_nonneg hw_pos.le (mul_nonneg zero_le_two (Finset.sum_nonneg fun t _ ↦ hnoise0 t ω))
    have hnu_jensen := integral_rpow_one_third_le hnu_nn
      ((integrable_const w).add
        ((integrable_finsetSum _ fun t ht ↦ hint_noise t (Finset.mem_range.mp ht)).const_mul 2))
      hint_nu_13
    have hnu_mean :
        ∫ ω, (w + 2 * ∑ t ∈ Finset.range T, noiseSq t ω) ∂μ ≤ w + 2 * (T : ℝ) * δ ^ 2 := by
      have hsum_noise : ∫ ω, ∑ t ∈ Finset.range T, noiseSq t ω ∂μ ≤ (T : ℝ) * δ ^ 2 := by
        rw [integral_finsetSum _ fun t ht ↦ hint_noise t (Finset.mem_range.mp ht)]
        calc
          ∑ t ∈ Finset.range T, ∫ ω, noiseSq t ω ∂μ
              ≤ ∑ _t ∈ Finset.range T, δ ^ 2 := Finset.sum_le_sum fun t _ ↦ hnoise_bdd t
          _ = (T : ℝ) * δ ^ 2 := by simp
      rw [integral_add (integrable_const w)
          ((integrable_finsetSum _ fun t ht ↦ hint_noise t (Finset.mem_range.mp ht)).const_mul 2),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      linarith
    have hnu_pow := Real.rpow_le_rpow (integral_nonneg hnu_nn)
      hnu_mean (by positivity : (0 : ℝ) ≤ 1 / 3)
    have hX23_jensen := integral_rpow_two_thirds_le (fun ω ↦ Real.sqrt_nonneg _) hint_X hint_X23
    have hmono_in := add_le_add (hnu_jensen.trans hnu_pow)
      (mul_le_mul_of_nonneg_left hX23_jensen (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ)))
    exact hm'.trans (mul_le_mul_of_nonneg_left hmono_in (inv_nonneg.mpr hκ.le))
  set Xbar : ℝ := ∫ ω, X_rv ω ∂μ
  have hXbar_nonneg : 0 ≤ Xbar := integral_nonneg fun ω ↦ Real.sqrt_nonneg _
  have hXbar_sq :
      Xbar ^ 2 ≤ M * (w + 2 * (T : ℝ) * δ ^ 2) ^ (1 / 3 : ℝ) +
        (2 : ℝ) ^ (1 / 3 : ℝ) * M * Xbar ^ (2 / 3 : ℝ) := by
    have h1 := mul_le_mul hη_X_bound hinv_last_int_le
      (integral_nonneg fun ω ↦ inv_nonneg.mpr (hη_last_pos ω).le) (by positivity)
    have hprod_eq :
        (κ * M) * (κ⁻¹ * ((w + 2 * (T : ℝ) * δ ^ 2) ^ (1 / 3 : ℝ) +
            (2 : ℝ) ^ (1 / 3 : ℝ) * Xbar ^ (2 / 3 : ℝ))) =
          M * (w + 2 * (T : ℝ) * δ ^ 2) ^ (1 / 3 : ℝ) +
            (2 : ℝ) ^ (1 / 3 : ℝ) * M * Xbar ^ (2 / 3 : ℝ) := by
      calc
        (κ * M) * (κ⁻¹ * ((w + 2 * (T : ℝ) * δ ^ 2) ^ (1 / 3 : ℝ) +
            (2 : ℝ) ^ (1 / 3 : ℝ) * Xbar ^ (2 / 3 : ℝ)))
            = (κ * κ⁻¹) * (M * ((w + 2 * (T : ℝ) * δ ^ 2) ^ (1 / 3 : ℝ) +
                (2 : ℝ) ^ (1 / 3 : ℝ) * Xbar ^ (2 / 3 : ℝ))) := by ring
        _ = M * (w + 2 * (T : ℝ) * δ ^ 2) ^ (1 / 3 : ℝ) +
              (2 : ℝ) ^ (1 / 3 : ℝ) * M * Xbar ^ (2 / 3 : ℝ) := by
              rw [mul_inv_cancel₀ hκ.ne', one_mul]; ring
    rw [hprod_eq] at h1
    exact hCS_X.trans h1
  have hfinal := storm_final_div_sqrt_le hM_nonneg hw_pos.le hδ hT
    (storm_self_bounding hXbar_nonneg hM_nonneg (by positivity) hXbar_sq)
  have havg_le_X :
      ∫ ω, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gradNorm t ω) ∂μ ≤ Xbar / Real.sqrt T := by
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    have hm := integral_mono
      ((integrable_finsetSum _ fun t ht ↦ hint_grad t (Finset.mem_range.mp ht)).const_mul _)
      (hint_X.div_const _) fun ω ↦ by
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range T) (f := fun t ↦ gradNorm t ω)
        rw [Finset.card_range] at hcs
        have hsqrt_le : ∑ t ∈ Finset.range T, gradNorm t ω ≤ Real.sqrt T * X_rv ω := by
          rw [← Real.sqrt_sq (Finset.sum_nonneg fun t _ ↦ hgrad0 t ω),
            ← Real.sqrt_mul hT_pos.le _]
          exact Real.sqrt_le_sqrt hcs
        have hX_div : (1 / (T : ℝ)) * (Real.sqrt T * X_rv ω) = X_rv ω / Real.sqrt T := by
          have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
          have hT_eq : (T : ℝ) = Real.sqrt T * Real.sqrt T := hsq.symm
          calc
            (1 / (T : ℝ)) * (Real.sqrt T * X_rv ω)
                = (1 / (Real.sqrt T * Real.sqrt T)) * (Real.sqrt T * X_rv ω) := by
                  rw [← hT_eq]
            _ = X_rv ω / Real.sqrt T := by
                  field_simp [hsqrtT_pos.ne']
        calc
          (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gradNorm t ω
              ≤ (1 / (T : ℝ)) * (Real.sqrt T * X_rv ω) :=
                mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
          _ = X_rv ω / Real.sqrt T := hX_div
    rwa [integral_div] at hm
  exact havg_le_X.trans hfinal

end Helpers

section Convergence

/-- Generalized split-smoothness STORM potential-function convergence theorem: separates the
objective smoothness constant `L > 0` (used in expected descent), the stochastic-gradient
smoothness constant `L_s > 0` (used in the variance recurrence), the potential weight factor
`A > 8` (with potential weight `1 / (A * L_s ^ 2 * η_{t-1})`), and the initial-error reduction
factor `B ≥ 1` (`∫ errNorm 0 ^ 2 ≤ δ^2 / B`). -/
theorem storm_convergence_bound_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 0 < T)
    {L L_s G κ w δ ψ_min A B : ℝ}
    (hL : 0 < L) (hLs : 0 < L_s) (hG : 0 < G) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hA : 8 < A) (hB : 1 ≤ B)
    (hw1 : (4 * L * κ) ^ 3 ≤ w) (hw2 : 2 * G ^ 2 ≤ w)
    (hw3 : (((A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)) * κ / (4 * L)) ^ 3 ≤ w)
    {ψVal gradNorm stochGradNorm errNorm noiseSq : ℕ → Ω → ℝ}
    (hgrad0 : ∀ t ω, 0 ≤ gradNorm t ω)
    (hst0 : ∀ t ω, 0 ≤ stochGradNorm t ω)
    (hstG : ∀ t ω, stochGradNorm t ω ≤ G)
    (hnoise0 : ∀ t ω, 0 ≤ noiseSq t ω)
    (hψ_min : ∀ ω, ψ_min ≤ ψVal T ω)
    (herr_init : ∫ ω, (errNorm 0 ω) ^ 2 ∂μ ≤ δ ^ 2 / B)
    (hnoise_bdd : ∀ t, ∫ ω, noiseSq t ω ∂μ ≤ δ ^ 2)
    (hvar_split : ∀ t ω,
      (stochGradNorm t ω) ^ 2 ≤ 2 * (gradNorm t ω) ^ 2 + 2 * noiseSq t ω)
    (hdescent : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      ∫ ω, (ψVal (t + 1) ω - ψVal t ω) ∂μ ≤
        ∫ ω, (-(η t ω / 2) * (gradNorm t ω) ^ 2 + (η t ω / 2) * (errNorm t ω) ^ 2) ∂μ)
    (hrec : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      let c := (A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
      ∫ ω, (η t ω)⁻¹ * (errNorm (t + 1) ω) ^ 2 ∂μ ≤
        ∫ ω, (2 * (c * (η t ω) ^ 2) ^ 2 / η t ω * (stochGradNorm (t + 1) ω) ^ 2 +
          ((1 - c * (η t ω) ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * (η t ω) ^ 2) / η t ω) *
            (errNorm t ω) ^ 2 +
          4 * (1 - c * (η t ω) ^ 2) ^ 2 * L_s ^ 2 * η t ω * (gradNorm t ω) ^ 2) ∂μ)
    (hint_ψ : ∀ t ≤ T, Integrable (ψVal t) μ)
    (hint_grad : ∀ t < T, Integrable (gradNorm t) μ)
    (hint_noise : ∀ t < T, Integrable (noiseSq t) μ)
    (hint_eta_grad : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ η t ω * (gradNorm t ω) ^ 2) μ)
    (hint_eta_err : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ η t ω * (errNorm t ω) ^ 2) μ)
    (hint_inv_eta_err : ∀ t ≤ T,
      let η_prev := fun ω' ↦
        if t = 0 then κ / w ^ (1 / 3 : ℝ)
        else κ / (w + ∑ i ∈ Finset.range t, (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ (η_prev ω)⁻¹ * (errNorm t ω) ^ 2) μ)
    (hint_log_term : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      let c := (A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
      Integrable (fun ω ↦ 2 * (c * (η t ω) ^ 2) ^ 2 / η t ω * (stochGradNorm (t + 1) ω) ^ 2) μ)
    (hint_rec_mid : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      let c := (A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
      Integrable (fun ω ↦
        ((1 - c * (η t ω) ^ 2) ^ 2 * (1 + 4 * L_s ^ 2 * (η t ω) ^ 2) / η t ω) *
          (errNorm t ω) ^ 2) μ)
    (hint_rec_grad : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      let c := (A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
      Integrable (fun ω ↦
        4 * (1 - c * (η t ω) ^ 2) ^ 2 * L_s ^ 2 * η t ω * (gradNorm t ω) ^ 2) μ)
    (hint_X : Integrable (fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2)) μ)
    (hint_etaX :
      let η_last := fun ω ↦ κ / (w + ∑ i ∈ Finset.range T, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ η_last ω * ∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2) μ)
    (hint_inv_eta_last :
      let η_last := fun ω ↦ κ / (w + ∑ i ∈ Finset.range T, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ (η_last ω)⁻¹) μ)
    (hint_nu_13 : Integrable (fun ω ↦
      (w + 2 * ∑ t ∈ Finset.range T, noiseSq t ω) ^ (1 / 3 : ℝ)) μ)
    (hint_X23 : Integrable (fun ω ↦
      (Real.sqrt (∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2)) ^ (2 / 3 : ℝ)) μ) :
    let c := (A / 2 + 4) * L_s ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
    let M := (1 / ((1 / 2 - 4 / A) * κ)) * (∫ ω, (ψVal 0 ω - ψ_min) ∂μ) +
      (w ^ (1 / 3 : ℝ) * δ ^ 2) / ((1 / 2 - 4 / A) * A * L_s ^ 2 * κ ^ 2 * B) +
      (2 * κ ^ 2 * c ^ 2 / ((1 / 2 - 4 / A) * A * L_s ^ 2)) * Real.log ((T + 2 : ℝ))
    ∫ ω, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gradNorm t ω) ∂μ ≤
      (w ^ (1 / 6 : ℝ) * Real.sqrt (2 * M) + 2 * M ^ (3 / 4 : ℝ)) / Real.sqrt T +
        2 * Real.sqrt M * δ ^ (1 / 3 : ℝ) / (T : ℝ) ^ (1 / 3 : ℝ) := by
  intro c M
  set η : ℕ → Ω → ℝ := fun k ω ↦
    κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ)
  set ηPrev : ℕ → Ω → ℝ := fun k ω ↦
    if k = 0 then κ / w ^ (1 / 3 : ℝ)
    else κ / (w + ∑ i ∈ Finset.range k, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ)
  have hA_pos : 0 < A := by linarith
  have hw_pos : 0 < w := lt_of_lt_of_le (pow_pos (by positivity : 0 < 4 * L * κ) 3) hw1
  have hη_pos : ∀ k ω, 0 < η k ω := fun k ω ↦
    (storm_eta_pos_and_le hL hκ hw1 (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).1
  have hηPrev_pos : ∀ k ω, 0 < ηPrev k ω := fun k ω ↦ by
    cases k with
    | zero => exact div_pos hκ (Real.rpow_pos_of_pos hw_pos _)
    | succ m => exact hη_pos m ω
  have hA_gap_pos : 0 < 1 / 2 - 4 / A := by
    have : 4 / A < 1 / 2 := (div_lt_iff₀ hA_pos).mpr (by linarith)
    linarith
  have hALs_pos : 0 < A * L_s ^ 2 := by positivity
  have hc_le1 : ∀ k ω, c * (η k ω) ^ 2 ≤ 1 := fun k ω ↦ by
    have hS : 0 ≤ ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hη_le := (storm_eta_pos_and_le hL hκ hw1 hS).2
    have hden_pos : 0 < (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ) :=
      Real.rpow_pos_of_pos (by linarith) _
    have hcbrt : c * κ / (4 * L) ≤ (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω) ^ 2) ^
        (1 / 3 : ℝ) := by
      have hsum_ge :
          (c * κ / (4 * L)) ^ 3 ≤ w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω) ^ 2 := by
        linarith [hw3, hS]
      have h1 := Real.rpow_le_rpow (by positivity : 0 ≤ (c * κ / (4 * L)) ^ 3)
        hsum_ge (by positivity : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hcη : c * η k ω ≤ 4 * L := by
      change c * (κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ)) ≤
        4 * L
      rw [mul_div_assoc', div_le_iff₀ hden_pos]
      calc
        c * κ = 4 * L * (c * κ / (4 * L)) := by field_simp [hL.ne']
        _ ≤ 4 * L * (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hcbrt (by positivity)
    calc
      c * (η k ω) ^ 2 = (c * η k ω) * η k ω := by ring
      _ ≤ (4 * L) * (1 / (4 * L)) := mul_le_mul hcη hη_le (hη_pos k ω).le (by positivity)
      _ = 1 := by field_simp [hL.ne']
  set Φ : ℕ → Ω → ℝ := fun t ω ↦
    ψVal t ω + (1 / (A * L_s ^ 2)) * (ηPrev t ω)⁻¹ * (errNorm t ω) ^ 2
  have hint_Φ : ∀ t ≤ T, Integrable (Φ t) μ := fun t ht ↦
    (hint_ψ t ht).add (((hint_inv_eta_err t ht).const_mul (1 / (A * L_s ^ 2))).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        change (1 / (A * L_s ^ 2)) * ((ηPrev t ω)⁻¹ * (errNorm t ω) ^ 2) =
          (1 / (A * L_s ^ 2)) * (ηPrev t ω)⁻¹ * (errNorm t ω) ^ 2
        ring))
  have htele_sum :
      ∫ ω, (Φ T ω - Φ 0 ω) ∂μ ≤
        ∑ t ∈ Finset.range T, ∫ ω, (-(1 / 2 - 4 / A) * η t ω * (gradNorm t ω) ^ 2 +
          (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 * (stochGradNorm (t + 1) ω) ^ 2) ∂μ := by
    have hsum_diff :
        ∫ ω, (Φ T ω - Φ 0 ω) ∂μ = ∑ t ∈ Finset.range T, ∫ ω, (Φ (t + 1) ω - Φ t ω) ∂μ := by
      have hpt : ∀ ω, Φ T ω - Φ 0 ω = ∑ t ∈ Finset.range T, (Φ (t + 1) ω - Φ t ω) := fun ω ↦
        (Finset.sum_range_sub (fun t ↦ Φ t ω) T).symm
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_finsetSum]
      intro t ht; have hlt := Finset.mem_range.mp ht
      exact (hint_Φ (t + 1) (by omega)).sub (hint_Φ t (by omega))
    rw [hsum_diff]
    exact Finset.sum_le_sum fun t ht ↦ storm_step_potential_le t (Finset.mem_range.mp ht)
      hL hLs hG hκ hA hw1 hw2 hst0 hstG hc_le1 hdescent hrec hint_ψ hint_eta_grad hint_eta_err
      hint_inv_eta_err hint_log_term hint_rec_mid hint_rec_grad
  have hlog_sum_pt : ∀ ω,
      ∑ t ∈ Finset.range T, (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 *
          (stochGradNorm (t + 1) ω) ^ 2 ≤
        (2 * κ ^ 3 * c ^ 2 / (A * L_s ^ 2)) * Real.log ((T + 2 : ℝ)) := fun ω ↦ by
    have hpt_term : ∀ t ∈ Finset.range T,
        (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 * (stochGradNorm (t + 1) ω) ^ 2 ≤
          (2 * κ ^ 3 * c ^ 2 / (A * L_s ^ 2)) *
            ((stochGradNorm (t + 1) ω) ^ 2 /
              (G ^ 2 + ∑ i ∈ Finset.range (t + 2), (stochGradNorm i ω) ^ 2)) := fun t _ ↦ by
      have hη3 : (η t ω) ^ 3 =
          κ ^ 3 / (w + ∑ i ∈ Finset.range (t + 1), (stochGradNorm i ω) ^ 2) := by
        dsimp only [η]
        rw [div_pow, rpow_one_third_cubed (by
          have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (t + 1)) ↦
            sq_nonneg (stochGradNorm i ω)
          linarith)]
      have hden_cmp :
          G ^ 2 + ∑ i ∈ Finset.range (t + 2), (stochGradNorm i ω) ^ 2 ≤
            w + ∑ i ∈ Finset.range (t + 1), (stochGradNorm i ω) ^ 2 := by
        rw [Finset.sum_range_succ (fun i ↦ (stochGradNorm i ω) ^ 2) (t + 1)]
        have hsq : (stochGradNorm (t + 1) ω) ^ 2 ≤ G ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (hst0 (t + 1) ω), abs_of_pos hG]; exact hstG (t + 1) ω)
        linarith
      have hden_pos : 0 < G ^ 2 + ∑ i ∈ Finset.range (t + 2), (stochGradNorm i ω) ^ 2 := by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (t + 2)) ↦
          sq_nonneg (stochGradNorm i ω)
        positivity
      have hinv := one_div_le_one_div_of_le hden_pos hden_cmp
      rw [hη3]
      calc
        (2 * c ^ 2 / (A * L_s ^ 2)) *
            (κ ^ 3 / (w + ∑ i ∈ Finset.range (t + 1), (stochGradNorm i ω) ^ 2)) *
            (stochGradNorm (t + 1) ω) ^ 2
            = ((2 * c ^ 2 / (A * L_s ^ 2)) * κ ^ 3 * (stochGradNorm (t + 1) ω) ^ 2) *
                (1 / (w + ∑ i ∈ Finset.range (t + 1), (stochGradNorm i ω) ^ 2)) := by ring
        _ ≤ ((2 * c ^ 2 / (A * L_s ^ 2)) * κ ^ 3 * (stochGradNorm (t + 1) ω) ^ 2) *
              (1 / (G ^ 2 + ∑ i ∈ Finset.range (t + 2), (stochGradNorm i ω) ^ 2)) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (2 * κ ^ 3 * c ^ 2 / (A * L_s ^ 2)) * ((stochGradNorm (t + 1) ω) ^ 2 /
              (G ^ 2 + ∑ i ∈ Finset.range (t + 2), (stochGradNorm i ω) ^ 2)) := by ring
    calc
      ∑ t ∈ Finset.range T, (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 *
          (stochGradNorm (t + 1) ω) ^ 2
          ≤ ∑ t ∈ Finset.range T, (2 * κ ^ 3 * c ^ 2 / (A * L_s ^ 2)) *
              ((stochGradNorm (t + 1) ω) ^ 2 /
                (G ^ 2 + ∑ i ∈ Finset.range (t + 2), (stochGradNorm i ω) ^ 2)) :=
            Finset.sum_le_sum hpt_term
      _ = (2 * κ ^ 3 * c ^ 2 / (A * L_s ^ 2)) *
            ∑ t ∈ Finset.range T, (stochGradNorm (t + 1) ω) ^ 2 /
              (G ^ 2 + ∑ i ∈ Finset.range (t + 2), (stochGradNorm i ω) ^ 2) := by
            rw [← Finset.mul_sum]
      _ ≤ (2 * κ ^ 3 * c ^ 2 / (A * L_s ^ 2)) * Real.log ((T + 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (storm_log_sum_le hG (fun i ↦ hst0 i ω) (fun i ↦ hstG i ω) T)
              (by positivity)
  have hint_log_piece : ∀ t < T, Integrable (fun ω ↦
      (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 * (stochGradNorm (t + 1) ω) ^ 2) μ := fun t ht ↦
    ((hint_log_term t ht).const_mul (1 / (A * L_s ^ 2))).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        have hηne : η t ω ≠ 0 := (hη_pos t ω).ne'
        change (1 / (A * L_s ^ 2)) * (2 * (c * (η t ω) ^ 2) ^ 2 / η t ω *
            (stochGradNorm (t + 1) ω) ^ 2) =
          (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 * (stochGradNorm (t + 1) ω) ^ 2
        field_simp [hALs_pos.ne', hηne])
  have hint_grad_piece : ∀ t < T, Integrable (fun ω ↦
      (1 / 2 - 4 / A) * η t ω * (gradNorm t ω) ^ 2) μ := fun t ht ↦
    ((hint_eta_grad t ht).const_mul (1 / 2 - 4 / A)).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        change (1 / 2 - 4 / A) * (η t ω * (gradNorm t ω) ^ 2) =
          (1 / 2 - 4 / A) * η t ω * (gradNorm t ω) ^ 2
        ring)
  have htele_split :
      (1 / 2 - 4 / A) * ∑ t ∈ Finset.range T, ∫ ω, η t ω * (gradNorm t ω) ^ 2 ∂μ ≤
        ∫ ω, (Φ 0 ω - Φ T ω) ∂μ +
          (2 * κ ^ 3 * c ^ 2 / (A * L_s ^ 2)) * Real.log ((T + 2 : ℝ)) := by
    have hrhs_split :
        ∑ t ∈ Finset.range T, ∫ ω, (-(1 / 2 - 4 / A) * η t ω * (gradNorm t ω) ^ 2 +
            (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 * (stochGradNorm (t + 1) ω) ^ 2) ∂μ =
          -(1 / 2 - 4 / A) * ∑ t ∈ Finset.range T, ∫ ω, η t ω * (gradNorm t ω) ^ 2 ∂μ +
            ∫ ω, (∑ t ∈ Finset.range T,
              (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 * (stochGradNorm (t + 1) ω) ^ 2) ∂μ := by
      have hsplit_each : ∀ t ∈ Finset.range T,
          ∫ ω, (-(1 / 2 - 4 / A) * η t ω * (gradNorm t ω) ^ 2 +
              (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 * (stochGradNorm (t + 1) ω) ^ 2) ∂μ =
            -(1 / 2 - 4 / A) * ∫ ω, η t ω * (gradNorm t ω) ^ 2 ∂μ +
              ∫ ω, (2 * c ^ 2 / (A * L_s ^ 2)) *
                (η t ω) ^ 3 * (stochGradNorm (t + 1) ω) ^ 2 ∂μ := by
        intro t ht; have hlt := Finset.mem_range.mp ht
        rw [integral_add ((hint_grad_piece t hlt).neg.congr (Filter.Eventually.of_forall fun ω ↦ by
            change -((1 / 2 - 4 / A) * η t ω * (gradNorm t ω) ^ 2) =
              -(1 / 2 - 4 / A) * η t ω * (gradNorm t ω) ^ 2
            ring)) (hint_log_piece t hlt),
          show (fun ω ↦ -(1 / 2 - 4 / A) * η t ω * (gradNorm t ω) ^ 2) =
            fun ω ↦ -(1 / 2 - 4 / A) * (η t ω * (gradNorm t ω) ^ 2) by ext ω; ring,
          integral_const_mul]
      rw [Finset.sum_congr rfl hsplit_each, Finset.sum_add_distrib, ← Finset.mul_sum,
        integral_finsetSum _ fun t ht ↦ hint_log_piece t (Finset.mem_range.mp ht)]
    have hlog_int_le :
        ∫ ω, (∑ t ∈ Finset.range T,
            (2 * c ^ 2 / (A * L_s ^ 2)) * (η t ω) ^ 3 * (stochGradNorm (t + 1) ω) ^ 2) ∂μ ≤
          (2 * κ ^ 3 * c ^ 2 / (A * L_s ^ 2)) * Real.log ((T + 2 : ℝ)) := by
      have hm := integral_mono (integrable_finsetSum _ fun t ht ↦
        hint_log_piece t (Finset.mem_range.mp ht)) (integrable_const _) hlog_sum_pt
      rwa [integral_const, probReal_univ, one_smul] at hm
    have hneg_tele : ∫ ω, (Φ 0 ω - Φ T ω) ∂μ = -∫ ω, (Φ T ω - Φ 0 ω) ∂μ := by
      rw [show (fun ω ↦ Φ 0 ω - Φ T ω) = fun ω ↦ -(Φ T ω - Φ 0 ω) by ext ω; ring, integral_neg]
    rw [hrhs_split] at htele_sum; linarith
  have hΦ_bound :
      ∫ ω, (Φ 0 ω - Φ T ω) ∂μ ≤
        ∫ ω, (ψVal 0 ω - ψ_min) ∂μ + (w ^ (1 / 3 : ℝ) * δ ^ 2) / (A * L_s ^ 2 * κ * B) := by
    have hpt_Φ : ∀ ω, Φ 0 ω - Φ T ω ≤
        (ψVal 0 ω - ψ_min) + (1 / (A * L_s ^ 2)) * (ηPrev 0 ω)⁻¹ * (errNorm 0 ω) ^ 2 := fun ω ↦ by
      have hnonneg : 0 ≤ (1 / (A * L_s ^ 2)) * (ηPrev T ω)⁻¹ * (errNorm T ω) ^ 2 :=
        mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (hηPrev_pos T ω).le)) (sq_nonneg _)
      dsimp only [Φ]; linarith [hψ_min ω]
    have hint_rhs : Integrable (fun ω ↦ (ψVal 0 ω - ψ_min) +
        (1 / (A * L_s ^ 2)) * (ηPrev 0 ω)⁻¹ * (errNorm 0 ω) ^ 2) μ :=
      ((hint_ψ 0 (Nat.zero_le T)).sub (integrable_const ψ_min)).add
        (((hint_inv_eta_err 0 (Nat.zero_le T)).const_mul (1 / (A * L_s ^ 2))).congr
          (Filter.Eventually.of_forall fun ω ↦ by
            change (1 / (A * L_s ^ 2)) * ((ηPrev 0 ω)⁻¹ * (errNorm 0 ω) ^ 2) =
              (1 / (A * L_s ^ 2)) * (ηPrev 0 ω)⁻¹ * (errNorm 0 ω) ^ 2
            ring))
    have hm : ∫ ω, (Φ 0 ω - Φ T ω) ∂μ ≤
        ∫ ω, ((ψVal 0 ω - ψ_min) +
          (1 / (A * L_s ^ 2)) * (ηPrev 0 ω)⁻¹ * (errNorm 0 ω) ^ 2) ∂μ :=
      integral_mono ((hint_Φ 0 (Nat.zero_le T)).sub (hint_Φ T le_rfl)) hint_rhs hpt_Φ
    have hsplit_rhs :
        ∫ ω, ((ψVal 0 ω - ψ_min) +
            (1 / (A * L_s ^ 2)) * (ηPrev 0 ω)⁻¹ * (errNorm 0 ω) ^ 2) ∂μ =
          ∫ ω, (ψVal 0 ω - ψ_min) ∂μ +
            (w ^ (1 / 3 : ℝ) / (A * L_s ^ 2 * κ)) * ∫ ω, (errNorm 0 ω) ^ 2 ∂μ := by
      have hinv0 : ∀ ω, (1 / (A * L_s ^ 2)) * (ηPrev 0 ω)⁻¹ * (errNorm 0 ω) ^ 2 =
          (w ^ (1 / 3 : ℝ) / (A * L_s ^ 2 * κ)) * (errNorm 0 ω) ^ 2 := fun ω ↦ by
        simp only [ηPrev, ↓reduceIte, inv_div]; ring
      have hint_err0 : Integrable (fun ω ↦ (errNorm 0 ω) ^ 2) μ := by
        rw [show (fun ω ↦ (errNorm 0 ω) ^ 2) =
            fun ω ↦ (κ / w ^ (1 / 3 : ℝ)) * ((ηPrev 0 ω)⁻¹ * (errNorm 0 ω) ^ 2) by
          ext ω; simp only [ηPrev, ↓reduceIte]
          field_simp [hκ.ne', (Real.rpow_pos_of_pos hw_pos (1 / 3 : ℝ)).ne']]
        exact (hint_inv_eta_err 0 (Nat.zero_le T)).const_mul _
      have hint_sub : Integrable (fun ω ↦ ψVal 0 ω - ψ_min) μ :=
        (hint_ψ 0 (Nat.zero_le T)).sub (integrable_const ψ_min)
      have hint_term2 : Integrable (fun ω ↦ (1 / (A * L_s ^ 2)) * (ηPrev 0 ω)⁻¹ *
          (errNorm 0 ω) ^ 2) μ :=
        (hint_err0.const_mul _).congr (Filter.Eventually.of_forall fun ω ↦ (hinv0 ω).symm)
      rw [integral_add hint_sub hint_term2,
        integral_congr_ae (Filter.Eventually.of_forall hinv0), integral_const_mul]
    rw [hsplit_rhs] at hm
    have hinit_scaled := mul_le_mul_of_nonneg_left herr_init
      (by positivity : 0 ≤ w ^ (1 / 3 : ℝ) / (A * L_s ^ 2 * κ))
    rw [show w ^ (1 / 3 : ℝ) / (A * L_s ^ 2 * κ) * (δ ^ 2 / B) =
      (w ^ (1 / 3 : ℝ) * δ ^ 2) / (A * L_s ^ 2 * κ * B) by ring] at hinit_scaled
    linarith
  set η_last : Ω → ℝ := fun ω ↦
    κ / (w + ∑ i ∈ Finset.range T, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ)
  have hη_last_sum_le :
      ∫ ω, η_last ω * (∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2) ∂μ ≤
        ∑ t ∈ Finset.range T, ∫ ω, η t ω * (gradNorm t ω) ^ 2 ∂μ := by
    rw [← integral_finsetSum _ fun t ht ↦ hint_eta_grad t (Finset.mem_range.mp ht)]
    refine integral_mono hint_etaX
      (integrable_finsetSum _ fun t ht ↦ hint_eta_grad t (Finset.mem_range.mp ht)) fun ω ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hlt := Finset.mem_range.mp ht
    have hsum_le : ∑ i ∈ Finset.range (t + 1), (stochGradNorm i ω) ^ 2 ≤
        ∑ i ∈ Finset.range T, (stochGradNorm i ω) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ sq_nonneg _
    have hS0 : 0 ≤ ∑ i ∈ Finset.range (t + 1), (stochGradNorm i ω) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact div_le_div_of_nonneg_left hκ.le (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity))
  have hη_X_bound : ∫ ω, η_last ω * (∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2) ∂μ ≤ κ * M := by
    have h1 := mul_le_mul_of_nonneg_left hη_last_sum_le hA_gap_pos.le
    have hB_ne : B ≠ 0 := by linarith
    have hM_eq : (1 / 2 - 4 / A) * (κ * M) =
        ∫ ω, (ψVal 0 ω - ψ_min) ∂μ + (w ^ (1 / 3 : ℝ) * δ ^ 2) / (A * L_s ^ 2 * κ * B) +
          (2 * κ ^ 3 * c ^ 2 / (A * L_s ^ 2)) * Real.log ((T + 2 : ℝ)) := by
      dsimp only [M]
      have h8 : A - 8 ≠ 0 := sub_ne_zero.mpr hA.ne'
      have hsub : 1 / 2 - 4 / A = (A - 8) / (2 * A) := by
        field_simp [hA_pos.ne']
        ring
      rw [hsub]
      field_simp [h8, hA_pos.ne', hκ.ne', hLs.ne', hB_ne]
    exact le_of_mul_le_mul_left (by linarith [h1, htele_split, hΦ_bound, hM_eq]) hA_gap_pos
  exact storm_cs_jensen_bound hT hL hκ hδ hw1 hgrad0 hnoise0 hnoise_bdd hvar_split hint_grad
    hint_noise hint_X hint_etaX hint_inv_eta_last hint_nu_13 hint_X23 hη_X_bound

/-- Canonical STORM potential-function convergence theorem (Cutkosky–Orabona / Riemannian
recursive momentum with single smoothness constant `L > 0`, potential weight `A = 12`, and
initial batch factor `B = 1`). Here `c = 10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)` and
`M = (6 / κ) * ∫ (ψVal 0 - ψ_min) + (w ^ (1 / 3) * δ ^ 2) / (2 * L ^ 2 * κ ^ 2) +
(κ ^ 2 * c ^ 2 / L ^ 2) * log (T + 2)`. -/
theorem storm_convergence_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 0 < T)
    {L G κ w δ ψ_min : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hw1 : (4 * L * κ) ^ 3 ≤ w) (hw2 : 2 * G ^ 2 ≤ w)
    (hw3 : ((10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)) * κ / (4 * L)) ^ 3 ≤ w)
    {ψVal gradNorm stochGradNorm errNorm noiseSq : ℕ → Ω → ℝ}
    (hgrad0 : ∀ t ω, 0 ≤ gradNorm t ω)
    (hst0 : ∀ t ω, 0 ≤ stochGradNorm t ω)
    (hstG : ∀ t ω, stochGradNorm t ω ≤ G)
    (hnoise0 : ∀ t ω, 0 ≤ noiseSq t ω)
    (hψ_min : ∀ ω, ψ_min ≤ ψVal T ω)
    (herr_init : ∫ ω, (errNorm 0 ω) ^ 2 ∂μ ≤ δ ^ 2)
    (hnoise_bdd : ∀ t, ∫ ω, noiseSq t ω ∂μ ≤ δ ^ 2)
    (hvar_split : ∀ t ω,
      (stochGradNorm t ω) ^ 2 ≤ 2 * (gradNorm t ω) ^ 2 + 2 * noiseSq t ω)
    (hdescent : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      ∫ ω, (ψVal (t + 1) ω - ψVal t ω) ∂μ ≤
        ∫ ω, (-(η t ω / 2) * (gradNorm t ω) ^ 2 + (η t ω / 2) * (errNorm t ω) ^ 2) ∂μ)
    (hrec : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      let c := 10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
      ∫ ω, (η t ω)⁻¹ * (errNorm (t + 1) ω) ^ 2 ∂μ ≤
        ∫ ω, (2 * (c * (η t ω) ^ 2) ^ 2 / η t ω * (stochGradNorm (t + 1) ω) ^ 2 +
          ((1 - c * (η t ω) ^ 2) ^ 2 * (1 + 4 * L ^ 2 * (η t ω) ^ 2) / η t ω) *
            (errNorm t ω) ^ 2 +
          4 * (1 - c * (η t ω) ^ 2) ^ 2 * L ^ 2 * η t ω * (gradNorm t ω) ^ 2) ∂μ)
    (hint_ψ : ∀ t ≤ T, Integrable (ψVal t) μ)
    (hint_grad : ∀ t < T, Integrable (gradNorm t) μ)
    (hint_noise : ∀ t < T, Integrable (noiseSq t) μ)
    (hint_eta_grad : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ η t ω * (gradNorm t ω) ^ 2) μ)
    (hint_eta_err : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ η t ω * (errNorm t ω) ^ 2) μ)
    (hint_inv_eta_err : ∀ t ≤ T,
      let η_prev := fun ω' ↦
        if t = 0 then κ / w ^ (1 / 3 : ℝ)
        else κ / (w + ∑ i ∈ Finset.range t, (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ (η_prev ω)⁻¹ * (errNorm t ω) ^ 2) μ)
    (hint_log_term : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      let c := 10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
      Integrable (fun ω ↦ 2 * (c * (η t ω) ^ 2) ^ 2 / η t ω * (stochGradNorm (t + 1) ω) ^ 2) μ)
    (hint_rec_mid : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      let c := 10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
      Integrable (fun ω ↦
        ((1 - c * (η t ω) ^ 2) ^ 2 * (1 + 4 * L ^ 2 * (η t ω) ^ 2) / η t ω) *
          (errNorm t ω) ^ 2) μ)
    (hint_rec_grad : ∀ t < T,
      let η := fun k ω' ↦
        κ / (w + ∑ i ∈ Finset.range (k + 1), (stochGradNorm i ω') ^ 2) ^ (1 / 3 : ℝ)
      let c := 10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
      Integrable (fun ω ↦
        4 * (1 - c * (η t ω) ^ 2) ^ 2 * L ^ 2 * η t ω * (gradNorm t ω) ^ 2) μ)
    (hint_X : Integrable (fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2)) μ)
    (hint_etaX :
      let η_last := fun ω ↦ κ / (w + ∑ i ∈ Finset.range T, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ η_last ω * ∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2) μ)
    (hint_inv_eta_last :
      let η_last := fun ω ↦ κ / (w + ∑ i ∈ Finset.range T, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ)
      Integrable (fun ω ↦ (η_last ω)⁻¹) μ)
    (hint_nu_13 : Integrable (fun ω ↦
      (w + 2 * ∑ t ∈ Finset.range T, noiseSq t ω) ^ (1 / 3 : ℝ)) μ)
    (hint_X23 : Integrable (fun ω ↦
      (Real.sqrt (∑ t ∈ Finset.range T, (gradNorm t ω) ^ 2)) ^ (2 / 3 : ℝ)) μ) :
    let c := 10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
    let M := (6 / κ) * (∫ ω, (ψVal 0 ω - ψ_min) ∂μ) +
      (w ^ (1 / 3 : ℝ) * δ ^ 2) / (2 * L ^ 2 * κ ^ 2) +
      (κ ^ 2 * c ^ 2 / L ^ 2) * Real.log ((T + 2 : ℝ))
    ∫ ω, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gradNorm t ω) ∂μ ≤
      (w ^ (1 / 6 : ℝ) * Real.sqrt (2 * M) + 2 * M ^ (3 / 4 : ℝ)) / Real.sqrt T +
        2 * Real.sqrt M * δ ^ (1 / 3 : ℝ) / (T : ℝ) ^ (1 / 3 : ℝ) := by
  have hc_eq : ((12 : ℝ) / 2 + 4) * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3) =
      10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3) := by ring
  have hM_eq :
      (1 / ((1 / 2 - 4 / (12 : ℝ)) * κ)) * (∫ ω, (ψVal 0 ω - ψ_min) ∂μ) +
          (w ^ (1 / 3 : ℝ) * δ ^ 2) / ((1 / 2 - 4 / (12 : ℝ)) * 12 * L ^ 2 * κ ^ 2 * 1) +
          (2 * κ ^ 2 * (((12 : ℝ) / 2 + 4) * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)) ^ 2 /
            ((1 / 2 - 4 / (12 : ℝ)) * 12 * L ^ 2)) * Real.log ((T + 2 : ℝ)) =
        (6 / κ) * (∫ ω, (ψVal 0 ω - ψ_min) ∂μ) +
          (w ^ (1 / 3 : ℝ) * δ ^ 2) / (2 * L ^ 2 * κ ^ 2) +
          (κ ^ 2 * (10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)) ^ 2 / L ^ 2) *
            Real.log ((T + 2 : ℝ)) := by
    have hcoeff1 : (1 : ℝ) / ((1 / 2 - 4 / (12 : ℝ)) * κ) = 6 / κ := by
      field_simp [hκ.ne']; ring
    have hcoeff2 : w ^ (1 / 3 : ℝ) * δ ^ 2 / ((1 / 2 - 4 / (12 : ℝ)) * 12 * L ^ 2 * κ ^ 2 * 1) =
        w ^ (1 / 3 : ℝ) * δ ^ 2 / (2 * L ^ 2 * κ ^ 2) := by
      field_simp [hL.ne', hκ.ne']; ring
    have hcoeff3 :
        2 * κ ^ 2 * (((12 : ℝ) / 2 + 4) * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)) ^ 2 /
            ((1 / 2 - 4 / (12 : ℝ)) * 12 * L ^ 2) =
          κ ^ 2 * (10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)) ^ 2 / L ^ 2 := by
      rw [hc_eq]
      have h12 : (1 / 2 - 4 / (12 : ℝ)) * 12 = 2 := by norm_num
      rw [h12]
      field_simp [hL.ne']
    rw [hcoeff1, hcoeff2, hcoeff3]
  have hres := storm_convergence_bound_split (L := L) (L_s := L) (G := G) (κ := κ) (w := w)
    (δ := δ) (ψ_min := ψ_min) (A := 12) (B := 1) hT hL hL hG hκ hδ (by norm_num) le_rfl
    hw1 hw2 (by simpa only [hc_eq] using hw3) hgrad0 hst0 hstG hnoise0 hψ_min
    (by simpa only [div_one] using herr_init) hnoise_bdd hvar_split hdescent
    (by simpa only [hc_eq] using hrec) hint_ψ hint_grad hint_noise hint_eta_grad hint_eta_err
    hint_inv_eta_err (by simpa only [hc_eq] using hint_log_term)
    (by simpa only [hc_eq] using hint_rec_mid) (by simpa only [hc_eq] using hint_rec_grad)
    hint_X hint_etaX hint_inv_eta_last hint_nu_13 hint_X23
  change ∫ ω, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gradNorm t ω) ∂μ ≤
      (w ^ (1 / 6 : ℝ) * Real.sqrt (2 * ((6 / κ) * (∫ ω, (ψVal 0 ω - ψ_min) ∂μ) +
          (w ^ (1 / 3 : ℝ) * δ ^ 2) / (2 * L ^ 2 * κ ^ 2) +
          (κ ^ 2 * (10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)) ^ 2 / L ^ 2) *
            Real.log ((T + 2 : ℝ)))) +
        2 * ((6 / κ) * (∫ ω, (ψVal 0 ω - ψ_min) ∂μ) +
          (w ^ (1 / 3 : ℝ) * δ ^ 2) / (2 * L ^ 2 * κ ^ 2) +
          (κ ^ 2 * (10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)) ^ 2 / L ^ 2) *
            Real.log ((T + 2 : ℝ))) ^ (3 / 4 : ℝ)) / Real.sqrt T +
      2 * Real.sqrt ((6 / κ) * (∫ ω, (ψVal 0 ω - ψ_min) ∂μ) +
          (w ^ (1 / 3 : ℝ) * δ ^ 2) / (2 * L ^ 2 * κ ^ 2) +
          (κ ^ 2 * (10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)) ^ 2 / L ^ 2) *
            Real.log ((T + 2 : ℝ))) * δ ^ (1 / 3 : ℝ) / (T : ℝ) ^ (1 / 3 : ℝ)
  rw [← hM_eq]
  exact hres

/-- Smoothness-constant `L`-scaling when `κ = a / L` (`a > 0`):
`κ ^ 2 * c ^ 2 / L ^ 2 = (10 * a + G ^ 2 / (7 * a ^ 2)) ^ 2`. -/
theorem storm_param_kappa_div_L {L a G : ℝ} (hL : 0 < L) (ha : 0 < a) :
    let κ := a / L
    let c := 10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
    κ ^ 2 * c ^ 2 / L ^ 2 = (10 * a + G ^ 2 / (7 * a ^ 2)) ^ 2 := by
  intro κ c; dsimp only [c, κ]; field_simp [hL.ne', ha.ne']

/-- Smoothness-constant `L`-scaling when `κ = a / L` and `w = (4 * a) ^ 3` (`L`-independent
initial step-size threshold): `(4 * L * κ) ^ 3 ≤ w` and
`w ^ (1 / 3 : ℝ) / (2 * L ^ 2 * κ ^ 2) = 2 / a`. -/
theorem storm_param_b_eq_rpow_one_third {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    let κ := a / L
    let w := (4 * a) ^ 3
    (4 * L * κ) ^ 3 ≤ w ∧ w ^ (1 / 3 : ℝ) / (2 * L ^ 2 * κ ^ 2) = 2 / a := by
  intro κ w
  have h1 : (4 * L * κ) ^ 3 = w := by dsimp only [κ, w]; field_simp [hL.ne']
  have h2 : w ^ (1 / 3 : ℝ) = 4 * a := by
    dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨h1.le, ?_⟩
  rw [h2]; dsimp only [κ]; field_simp [hL.ne', ha.ne']; ring

end Convergence

section Witnesses

/-- Concrete nontrivial 1-step STORM convergence witness on `Bool` equipped with `bernoulliHalf`
(`T = 1`, random initial objective gap `ψVal 0 true = 2`, `ψVal 0 false = 0`, `ψ_min = 0`,
`δ = 1`, `L = 1`, `G = 1`, `κ = 1`, `w = 1000`). -/
private theorem storm_convergence_bound_bool_witness :
    let L : ℝ := 1
    let G : ℝ := 1
    let κ : ℝ := 1
    let w : ℝ := 1000
    let δ : ℝ := 1
    let ψ_min : ℝ := 0
    let ψVal : ℕ → Bool → ℝ := fun t b ↦ if t = 0 then (if b then 2 else 0) else 0
    let gradNorm : ℕ → Bool → ℝ := fun _ _ ↦ 1
    let c : ℝ := 10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3)
    let M : ℝ := (6 / κ) * (∫ ω, (ψVal 0 ω - ψ_min) ∂bernoulliHalf) +
      (w ^ (1 / 3 : ℝ) * δ ^ 2) / (2 * L ^ 2 * κ ^ 2) +
      (κ ^ 2 * c ^ 2 / L ^ 2) * Real.log ((1 + 2 : ℝ))
    ∫ ω, ((1 / (1 : ℝ)) * ∑ t ∈ Finset.range 1, gradNorm t ω) ∂bernoulliHalf ≤
      (w ^ (1 / 6 : ℝ) * Real.sqrt (2 * M) + 2 * M ^ (3 / 4 : ℝ)) / Real.sqrt 1 +
        2 * Real.sqrt M * δ ^ (1 / 3 : ℝ) / (1 : ℝ) ^ (1 / 3 : ℝ) := by
  let L : ℝ := 1; let G : ℝ := 1; let κ : ℝ := 1; let w : ℝ := 1000; let δ : ℝ := 1
  let ψ_min : ℝ := 0
  let ψVal : ℕ → Bool → ℝ := fun t b ↦ if t = 0 then (if b then 2 else 0) else 0
  let gradNorm : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let stochGradNorm : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let errNorm : ℕ → Bool → ℝ := fun t _ ↦ if t = 0 then 1 else 0
  let noiseSq : ℕ → Bool → ℝ := fun _ _ ↦ 0
  have hbound := storm_convergence_bound (μ := bernoulliHalf) (T := 1) one_pos
    (L := L) (G := G) (κ := κ) (w := w) (δ := δ) (ψ_min := ψ_min)
    one_pos one_pos one_pos zero_le_one
    (by norm_num [L, κ, w]) (by norm_num [G, w]) (by norm_num [L, G, κ, w])
    (ψVal := ψVal) (gradNorm := gradNorm) (stochGradNorm := stochGradNorm)
    (errNorm := errNorm) (noiseSq := noiseSq)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun _ ↦ by simp [ψVal, ψ_min]) (by simp [errNorm, δ]) (fun _ ↦ by simp [noiseSq, δ])
    (fun _ _ ↦ by norm_num [stochGradNorm, gradNorm, noiseSq]) ?_ ?_
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite) Integrable.of_finite Integrable.of_finite
    Integrable.of_finite Integrable.of_finite Integrable.of_finite
  · rw [Nat.cast_one] at hbound
    exact hbound
  · intro t ht
    obtain rfl : t = 0 := by omega
    have hlhs : ∫ ω, (ψVal 1 ω - ψVal 0 ω) ∂bernoulliHalf = -1 := by
      rw [integral_bernoulliHalf]; norm_num [ψVal]
    have hrhs :
        ∫ ω, (-(κ / (w + ∑ i ∈ Finset.range 1, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ) / 2) *
              (gradNorm 0 ω) ^ 2 +
            (κ / (w + ∑ i ∈ Finset.range 1, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ) / 2) *
              (errNorm 0 ω) ^ 2) ∂bernoulliHalf = 0 := by
      rw [integral_bernoulliHalf]; norm_num [gradNorm, errNorm]
    linarith
  · intro t ht
    obtain rfl : t = 0 := by omega
    have hlhs :
        ∫ ω, (κ / (w + ∑ i ∈ Finset.range 1, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ))⁻¹ *
            (errNorm (0 + 1) ω) ^ 2 ∂bernoulliHalf = 0 := by
      simp [errNorm]
    refine le_trans hlhs.le (integral_nonneg fun ω ↦ ?_)
    dsimp only
    have hη_pos : 0 < κ / (w + ∑ i ∈ Finset.range 1, (stochGradNorm i ω) ^ 2) ^ (1 / 3 : ℝ) := by
      dsimp only [κ, w, stochGradNorm]; positivity
    have hc_nonneg : 0 ≤ 10 * L ^ 2 + G ^ 2 / (7 * L * κ ^ 3) := by
      dsimp only [L, G, κ]; positivity
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hη_pos.le)
        (sq_nonneg _)
    · exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) hη_pos.le)
        (sq_nonneg _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (sq_nonneg _)) hη_pos.le) (sq_nonneg _)

end Witnesses

end PaperLib.Optimization.RiemannianRetraction
