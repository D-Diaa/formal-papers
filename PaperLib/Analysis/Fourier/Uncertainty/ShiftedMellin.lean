module

public import PaperLib.Analysis.Fourier.Uncertainty.MellinPolar
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Shifted Log-Polar Mellin–Plancherel Identities and Gamma Ratio Bounds

This module establishes real and complex Gamma-function ratio bounds together with shifted
log-polar Mellin–Plancherel identities for two-dimensional complex-valued Schwartz functions on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms, extending
`PaperLib.Analysis.Fourier.Uncertainty.MellinPolar` to horizontal contour shifts `|α| < 2`.

## Main declarations

* `Real.gamma_div_gamma_antitone`: antitonicity of `u ↦ Real.Gamma (u - σ) / Real.Gamma (u + σ)`
  for `0 ≤ σ < u`.
* `Complex.norm_gamma_div_gamma_le`: vertical-strip bound
  `‖Complex.Gamma (x + y * I) / Complex.Gamma (x' + y * I)‖ ≤ Real.Gamma x / Real.Gamma x'` for
  `0 < x ≤ x'`.
* `SchwartzMap.shiftedLogPolarLift`, `SchwartzMap.shiftedAngularModeLift`,
  `SchwartzMap.shiftedMellinMode`: exponentially tilted log-polar lift, angular Fourier modes, and
  shifted one-dimensional Mellin–Fourier modes for `|α| < 2`.
* `SchwartzMap.plancherel_shiftedMellinMode_norm_sq`: one-dimensional shifted Mellin–Plancherel
  identity `2π ∫ u, exp (-α u) * ‖angularModeLift f k u‖² = ∫ τ, ‖shiftedMellinMode f α k τ‖²`.
* `SchwartzMap.integral_rpow_neg_mul_norm_sq_eq_tsum`: radial-weight angular Parseval identity
  `∫ x, ‖x‖ ^ (-α) * ‖f x‖² = ∑' k : ℤ, ∫ τ, ‖shiftedMellinMode f α k τ‖²` for `-2 < α < 2`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal FourierTransform SchwartzMap RealInnerProductSpace

/-! ### Section 1: Real and complex Gamma ratio bounds -/

namespace Real

/-- For `0 ≤ σ` and `σ < u ≤ v`, the Gamma ratio `u ↦ Γ(u - σ) / Γ(u + σ)` is antitone:
`Real.Gamma (v - σ) / Real.Gamma (v + σ) ≤ Real.Gamma (u - σ) / Real.Gamma (u + σ)`. -/
theorem gamma_div_gamma_antitone {σ u v : ℝ} (hσ : 0 ≤ σ) (hu : σ < u) (huv : u ≤ v) :
    Real.Gamma (v - σ) / Real.Gamma (v + σ) ≤ Real.Gamma (u - σ) / Real.Gamma (u + σ) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · simp only [sub_zero, add_zero]
      rw [div_self (Real.Gamma_pos_of_pos (by linarith)).ne',
        div_self (Real.Gamma_pos_of_pos hu).ne']
    · have ha : u - σ ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
      have hc : v + σ ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
      have hconv := Real.convexOn_log_Gamma
      have e1 : (u + σ) - (u - σ) = 2 * σ := by ring
      have e2 : (v + σ) - (v - σ) = 2 * σ := by ring
      have hd : 0 < 2 * σ := by linarith
      have hlog : Real.log (Real.Gamma (u + σ)) - Real.log (Real.Gamma (u - σ)) ≤
          Real.log (Real.Gamma (v + σ)) - Real.log (Real.Gamma (v - σ)) := by
        rcases lt_trichotomy (u + σ) (v - σ) with h1 | h1 | h1
        · have hs1 := hconv.slope_mono_adjacent ha (mem_Ioi.mpr (by linarith))
            (by linarith : u - σ < u + σ) h1
          have hs2 := hconv.slope_mono_adjacent (mem_Ioi.mpr (by linarith)) hc
            h1 (by linarith : v - σ < v + σ)
          have hcmp : ((Real.log ∘ Real.Gamma) (u + σ) - (Real.log ∘ Real.Gamma) (u - σ)) /
              (2 * σ) ≤
              ((Real.log ∘ Real.Gamma) (v + σ) - (Real.log ∘ Real.Gamma) (v - σ)) / (2 * σ) := by
            rw [e1] at hs1; rw [e2] at hs2; exact hs1.trans hs2
          simp only [Function.comp_apply] at hcmp
          exact (div_le_div_iff_of_pos_right hd).mp hcmp
        · have hs := hconv.slope_mono_adjacent ha hc (by linarith : u - σ < u + σ)
            (by linarith : u + σ < v + σ)
          simp only [Function.comp_apply, e1] at hs
          have e2' : (v + σ) - (u + σ) = 2 * σ := by linarith
          rw [e2'] at hs
          have hmul := (div_le_div_iff_of_pos_right hd).mp hs
          conv_rhs at hmul => rw [h1]
          exact hmul
        · have hs1 := hconv.slope_mono_adjacent ha (mem_Ioi.mpr (by linarith))
            (by linarith : u - σ < v - σ) h1
          have hs2 := hconv.slope_mono_adjacent (mem_Ioi.mpr (by linarith)) hc
            h1 (by linarith : u + σ < v + σ)
          have d1 : (v - σ) - (u - σ) = v - u := by ring
          have d2 : (v + σ) - (u + σ) = v - u := by ring
          have hv_u : 0 < v - u := sub_pos.mpr hlt
          simp only [Function.comp_apply, d1, d2] at hs1 hs2
          have hmul := (div_le_div_iff_of_pos_right hv_u).mp (hs1.trans hs2)
          linarith
      have hGu_sub : 0 < Real.Gamma (u - σ) := Real.Gamma_pos_of_pos (by linarith)
      have hGu_add : 0 < Real.Gamma (u + σ) := Real.Gamma_pos_of_pos (by linarith)
      have hGv_sub : 0 < Real.Gamma (v - σ) := Real.Gamma_pos_of_pos (by linarith)
      have hGv_add : 0 < Real.Gamma (v + σ) := Real.Gamma_pos_of_pos (by linarith)
      rw [div_le_div_iff₀ hGv_add hGu_add, ← Real.exp_log (mul_pos hGv_sub hGu_add),
        ← Real.exp_log (mul_pos hGu_sub hGv_add), Real.exp_le_exp,
        Real.log_mul hGv_sub.ne' hGu_add.ne', Real.log_mul hGu_sub.ne' hGv_add.ne']
      linarith

end Real

namespace Complex

private lemma nonpole_of_re_pos' {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -(m : ℂ) := by
  intro m hm
  have h := congrArg Complex.re hm
  simp only [neg_re, natCast_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Vertical-line Beta domination for the complex Gamma function: for `0 < x ≤ x'` and `y : ℝ`,
`‖Complex.Gamma (x + y * I) / Complex.Gamma (x' + y * I)‖ ≤ Real.Gamma x / Real.Gamma x'`. -/
theorem norm_gamma_div_gamma_le {x x' : ℝ} (hx : 0 < x) (hxx' : x ≤ x') (y : ℝ) :
    ‖Gamma ((x : ℂ) + (y : ℂ) * I) / Gamma ((x' : ℂ) + (y : ℂ) * I)‖ ≤
      Real.Gamma x / Real.Gamma x' := by
  rcases eq_or_lt_of_le hxx' with rfl | hlt
  · have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
    have hne : Gamma ((x : ℂ) + (y : ℂ) * I) ≠ 0 :=
      Gamma_ne_zero (nonpole_of_re_pos' (by rw [hre]; exact hx))
    rw [div_self hne, norm_one, div_self (Real.Gamma_pos_of_pos hx).ne']
  · set z : ℝ := x' - x
    have hz : 0 < z := sub_pos.mpr hlt
    set s : ℂ := (x : ℂ) + (y : ℂ) * I
    have hs_re : s.re = x := by simp [s]
    have hs_pos : 0 < s.re := hs_re ▸ hx
    have hx_re : 0 < (x : ℂ).re := by simp [hx]
    have hz_pos : 0 < (z : ℂ).re := by simp [hz]
    have hsum_eq : s + (z : ℂ) = (x' : ℂ) + (y : ℂ) * I := by
      simp only [s, z]; push_cast; ring
    have hGz_ne : Gamma (z : ℂ) ≠ 0 := Gamma_ne_zero (nonpole_of_re_pos' hz_pos)
    have hGs'_ne : Gamma ((x' : ℂ) + (y : ℂ) * I) ≠ 0 :=
      Gamma_ne_zero (nonpole_of_re_pos' (by simp; linarith))
    have hbeta := betaIntegral_eq_Gamma_mul_div s (z : ℂ) hs_pos hz_pos
    rw [hsum_eq] at hbeta
    have hdiv_eq : Gamma s / Gamma ((x' : ℂ) + (y : ℂ) * I) =
        betaIntegral s (z : ℂ) / Gamma (z : ℂ) := by
      rw [hbeta]
      field_simp [hGz_ne, hGs'_ne]
    rw [hdiv_eq, norm_div, Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hz).le]
    have hbeta_real := betaIntegral_eq_Gamma_mul_div (x : ℂ) (z : ℂ) hx_re hz_pos
    have hsum_real : (x : ℂ) + (z : ℂ) = (x' : ℂ) := by simp only [z]; push_cast; ring
    rw [hsum_real, Gamma_ofReal, Gamma_ofReal, Gamma_ofReal] at hbeta_real
    have hnorm_beta : ‖betaIntegral s (z : ℂ)‖ ≤ Real.Gamma x * Real.Gamma z / Real.Gamma x' := by
      have hconv := betaIntegral_convergent hx_re hz_pos
      have hint_eq : (∫ t : ℝ in (0 : ℝ)..1,
          (t : ℂ) ^ ((x : ℂ) - 1) * (1 - (t : ℂ)) ^ ((z : ℂ) - 1)).re =
          Real.Gamma x * Real.Gamma z / Real.Gamma x' := by
        have h1 : betaIntegral (x : ℂ) (z : ℂ) =
            ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ ((x : ℂ) - 1) * (1 - (t : ℂ)) ^ ((z : ℂ) - 1) := rfl
        rw [← h1, hbeta_real]
        norm_cast
      have hle : ‖betaIntegral s (z : ℂ)‖ ≤
          ∫ t : ℝ in (0 : ℝ)..1, ‖(t : ℂ) ^ (s - 1) * (1 - (t : ℂ)) ^ ((z : ℂ) - 1)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      have hcongr : EqOn
          (fun t : ℝ ↦ ‖(t : ℂ) ^ (s - 1) * (1 - (t : ℂ)) ^ ((z : ℂ) - 1)‖)
          (fun t : ℝ ↦ ((t : ℂ) ^ ((x : ℂ) - 1) * (1 - (t : ℂ)) ^ ((z : ℂ) - 1)).re)
          (Ioo (0 : ℝ) 1) := by
        intro t ht
        dsimp only
        have ht0 : 0 < t := ht.1
        have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
        have hx1 : (t : ℂ) ^ ((x : ℂ) - 1) = ((t ^ (x - 1) : ℝ) : ℂ) := by
          rw [Complex.ofReal_cpow ht0.le]; push_cast; rfl
        have hz1 : (1 - (t : ℂ)) ^ ((z : ℂ) - 1) = (((1 - t) ^ (z - 1) : ℝ) : ℂ) := by
          have h1t : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
          rw [h1t, Complex.ofReal_cpow ht1.le]; push_cast; rfl
        rw [hx1, hz1, norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg ht1.le _), sub_re, hs_re, one_re,
          ← ofReal_mul, ofReal_re]
      have hre_int :
          (∫ t : ℝ in (0 : ℝ)..1,
            ‖(t : ℂ) ^ (s - 1) * (1 - (t : ℂ)) ^ ((z : ℂ) - 1)‖) =
          (∫ t : ℝ in (0 : ℝ)..1,
            ((t : ℂ) ^ ((x : ℂ) - 1) * (1 - (t : ℂ)) ^ ((z : ℂ) - 1)).re) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo hcongr
      have hci :
          (∫ t : ℝ in (0 : ℝ)..1,
            ((t : ℂ) ^ ((x : ℂ) - 1) * (1 - (t : ℂ)) ^ ((z : ℂ) - 1)).re) =
          (∫ t : ℝ in (0 : ℝ)..1,
            (t : ℂ) ^ ((x : ℂ) - 1) * (1 - (t : ℂ)) ^ ((z : ℂ) - 1)).re := by
        simpa using Complex.reCLM.intervalIntegral_comp_comm hconv
      linarith [hle, hre_int, hci, hint_eq]
    calc ‖betaIntegral s (z : ℂ)‖ / Real.Gamma z
        ≤ (Real.Gamma x * Real.Gamma z / Real.Gamma x') / Real.Gamma z :=
          div_le_div_of_nonneg_right hnorm_beta (Real.Gamma_pos_of_pos hz).le
      _ = Real.Gamma x / Real.Gamma x' := by
          field_simp [(Real.Gamma_pos_of_pos hz).ne']

end Complex

/-! ### Section 2: Shifted log-polar Mellin–Fourier decomposition -/

namespace SchwartzMap

/-- Exponentially tilted log-polar lift `(u, θ) ↦ exp (-α u / 2) * logPolarLift f u θ` for a 2D
complex-valued Schwartz function `f`. -/
def shiftedLogPolarLift (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (α u θ : ℝ) : ℂ :=
  (Real.exp (-α / 2 * u) : ℂ) * logPolarLift f u θ

theorem shiftedLogPolarLift_def (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (α : ℝ) :
    shiftedLogPolarLift f α = fun u θ ↦ (Real.exp (-α / 2 * u) : ℂ) * logPolarLift f u θ := by
  funext u θ; rw [shiftedLogPolarLift]

@[simp, grind =] theorem shiftedLogPolarLift_apply (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (α u θ : ℝ) :
    shiftedLogPolarLift f α u θ = (Real.exp (-α / 2 * u) : ℂ) * logPolarLift f u θ := by
  rw [shiftedLogPolarLift]

/-- Exponentially tilted `k`-th angular Fourier mode
`u ↦ exp (-α u / 2) * angularModeLift f k u`. -/
def shiftedAngularModeLift (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (α : ℝ) (k : ℤ) (u : ℝ) : ℂ :=
  (Real.exp (-α / 2 * u) : ℂ) * angularModeLift f k u

theorem shiftedAngularModeLift_def (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (α : ℝ) (k : ℤ) :
    shiftedAngularModeLift f α k = fun u ↦ (Real.exp (-α / 2 * u) : ℂ) * angularModeLift f k u := by
  funext u; rw [shiftedAngularModeLift]

@[simp, grind =] theorem shiftedAngularModeLift_apply (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (α : ℝ) (k : ℤ) (u : ℝ) :
    shiftedAngularModeLift f α k u = (Real.exp (-α / 2 * u) : ℂ) * angularModeLift f k u := by
  rw [shiftedAngularModeLift]

/-- Shifted one-dimensional Mellin–Fourier mode
`τ ↦ ∫ u : ℝ, shiftedAngularModeLift f α k u * exp (-i τ u)`. -/
def shiftedMellinMode (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (α : ℝ) (k : ℤ) (τ : ℝ) : ℂ :=
  ∫ u : ℝ, shiftedAngularModeLift f α k u * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ))

theorem shiftedMellinMode_def (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (α : ℝ) (k : ℤ) :
    shiftedMellinMode f α k = fun τ : ℝ ↦
      ∫ u : ℝ, shiftedAngularModeLift f α k u * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) := by
  funext τ; rw [shiftedMellinMode]

@[simp, grind =] theorem shiftedMellinMode_apply (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (α : ℝ) (k : ℤ) (τ : ℝ) :
    shiftedMellinMode f α k τ =
      ∫ u : ℝ, shiftedAngularModeLift f α k u * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) := by
  rw [shiftedMellinMode]

private lemma exists_bound_schwartz_finTwo' (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖f x‖ ≤ C ∧ ‖x‖ ^ 2 * ‖f x‖ ≤ C := by
  let C0 := SchwartzMap.seminorm ℝ 0 0 f
  let C2 := SchwartzMap.seminorm ℝ 2 0 f
  refine ⟨max 0 (max C0 C2), le_max_left _ _, fun x ↦ ?_⟩
  have h0 : ‖f x‖ ≤ C0 := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 f x
  have h2 : ‖x‖ ^ 2 * ‖f x‖ ≤ C2 := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 2 0 f x
  exact ⟨h0.trans (le_trans (le_max_left _ _) (le_max_right _ _)),
    h2.trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩

private lemma integrableOn_Ioc_rpow_of_gt' {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun x : ℝ ↦ x ^ r) (Ioc (0 : ℝ) 1) volume := by
  have h := intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := 1)
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h

private lemma integrable_rpow_neg_mul_norm_sq_finTwo (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {α : ℝ} (hα_lo : -2 < α) (hα_hi : α < 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-α) * ‖f x‖ ^ 2) volume := by
  rw [integrable_polar_euclideanFinTwo_iff]
  obtain ⟨C, hC, hbd⟩ := exists_bound_schwartz_finTwo' f
  have hIoc : IntegrableOn (fun p : ℝ × ℝ ↦ C ^ 2 * p.1 ^ (1 - α))
      (Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π) volume := by
    have h1 : IntegrableOn (fun r : ℝ ↦ C ^ 2 * r ^ (1 - α)) (Ioc (0 : ℝ) 1) volume :=
      (integrableOn_Ioc_rpow_of_gt' (show (-1 : ℝ) < 1 - α by linarith)).const_mul _
    have hmul : Integrable (fun p : ℝ × ℝ ↦ (C ^ 2 * p.1 ^ (1 - α)) * (1 : ℝ))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioo (-π) π))) :=
      h1.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    change Integrable _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hmul
  have hIoi : IntegrableOn (fun p : ℝ × ℝ ↦ C ^ 2 * p.1 ^ (-3 - α))
      (Ioi (1 : ℝ) ×ˢ Ioo (-π) π) volume := by
    have h1 : IntegrableOn (fun r : ℝ ↦ C ^ 2 * r ^ (-3 - α)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (show (-3 - α : ℝ) < -1 by linarith) zero_lt_one).const_mul _
    have hmul : Integrable (fun p : ℝ × ℝ ↦ (C ^ 2 * p.1 ^ (-3 - α)) * (1 : ℝ))
        ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioo (-π) π))) :=
      h1.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    change Integrable _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hmul
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 • (‖polarVec2D p.1 p.2‖ ^ (-α) * ‖f (polarVec2D p.1 p.2)‖ ^ 2))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ ‖polarVec2D p.1 p.2‖ ^ (-α) :=
      (continuous_norm.comp continuous_polarVec2D).measurable.pow_const _
    have h2 : Measurable fun p : ℝ × ℝ ↦ ‖f (polarVec2D p.1 p.2)‖ ^ 2 :=
      ((continuous_norm.comp (f.continuous.comp continuous_polarVec2D)).pow 2).measurable
    exact (measurable_fst.smul (h1.mul h2)).aestronglyMeasurable
  have hunion : Ioi (0 : ℝ) ×ˢ Ioo (-π) π =
      (Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π) ∪ (Ioi (1 : ℝ) ×ˢ Ioo (-π) π) := by
    rw [← union_prod, Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hunion, integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine hIoc.mono' (hm.mono_set (by intro p hp; exact ⟨Ioc_subset_Ioi_self hp.1, hp.2⟩)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
    have hr : 0 < p.1 := hp.1.1
    rw [smul_eq_mul, norm_polarVec2D_of_nonneg hr.le, Real.norm_of_nonneg (by positivity),
      ← mul_assoc]
    have hp1 : p.1 * p.1 ^ (-α) = p.1 ^ (1 - α) := by
      conv_lhs => arg 1; rw [← Real.rpow_one p.1]
      rw [← Real.rpow_add hr, show (1 : ℝ) + (-α) = 1 - α by ring]
    rw [hp1, mul_comm (p.1 ^ (1 - α))]
    gcongr
    exact (hbd (polarVec2D p.1 p.2)).1
  · refine hIoi.mono'
      (hm.mono_set (by intro p hp; exact ⟨Ioi_subset_Ioi zero_le_one hp.1, hp.2⟩)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have hr : 0 < p.1 := zero_lt_one.trans hp.1
    rw [smul_eq_mul, norm_polarVec2D_of_nonneg hr.le, Real.norm_of_nonneg (by positivity)]
    have h2 := (hbd (polarVec2D p.1 p.2)).2
    rw [norm_polarVec2D_of_nonneg hr.le] at h2
    have hsq : p.1 ^ 4 * ‖f (polarVec2D p.1 p.2)‖ ^ 2 ≤ C ^ 2 := by
      have hmul : (p.1 ^ 2 * ‖f (polarVec2D p.1 p.2)‖) ^ 2 ≤ C ^ 2 := by gcongr
      linarith [show (p.1 ^ 2 * ‖f (polarVec2D p.1 p.2)‖) ^ 2 =
        p.1 ^ 4 * ‖f (polarVec2D p.1 p.2)‖ ^ 2 by ring]
    have hpow : p.1 * p.1 ^ (-α) = p.1 ^ (-3 - α) * p.1 ^ 4 := by
      conv_lhs => arg 1; rw [← Real.rpow_one p.1]
      rw [← Real.rpow_add hr, show p.1 ^ 4 = p.1 ^ (4 : ℝ) by norm_cast,
        ← Real.rpow_add hr]
      congr 1; ring
    calc p.1 * (p.1 ^ (-α) * ‖f (polarVec2D p.1 p.2)‖ ^ 2)
        = (p.1 * p.1 ^ (-α)) * ‖f (polarVec2D p.1 p.2)‖ ^ 2 := by ring
      _ = p.1 ^ (-3 - α) * (p.1 ^ 4 * ‖f (polarVec2D p.1 p.2)‖ ^ 2) := by rw [hpow]; ring
      _ ≤ p.1 ^ (-3 - α) * C ^ 2 := by gcongr
      _ = C ^ 2 * p.1 ^ (-3 - α) := by ring

private lemma norm_logPolarLift_le' (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ C ≥ 0, ∀ u θ : ℝ, ‖logPolarLift f u θ‖ ≤ C * Real.exp (-|u|) := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_schwartz_finTwo' f
  refine ⟨C, hC, fun u θ ↦ ?_⟩
  rw [logPolarLift_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos u).le]
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, Real.exp_neg]
    have h2 := (hbd (polarVec2D (Real.exp u) θ)).2
    rw [norm_polarVec2D_of_nonneg (Real.exp_pos u).le] at h2
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos u)]
    calc Real.exp u * ‖f (polarVec2D (Real.exp u) θ)‖ * Real.exp u
        = Real.exp u ^ 2 * ‖f (polarVec2D (Real.exp u) θ)‖ := by ring
      _ ≤ C := h2
  · push Not at hu
    rw [abs_of_neg hu, neg_neg, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbd (polarVec2D (Real.exp u) θ)).1 (Real.exp_pos u).le

private lemma norm_fourier_coe {T : ℝ} [hT : Fact (0 < T)] (k : ℤ) (θ : ℝ) :
    ‖(fourier (-k) (θ : AddCircle T) : ℂ)‖ = 1 := by
  rw [fourier_coe_apply]
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.out.ne'
  have heq : 2 * ↑π * Complex.I * ↑(-k) * ↑θ / ↑T =
      ((2 * π * (-k : ℝ) * θ / T : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp [hT_ne]
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma norm_angularModeLift_le' (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ C ≥ 0, ∀ (k : ℤ) (u : ℝ), ‖angularModeLift f k u‖ ≤ C * Real.exp (-|u|) := by
  obtain ⟨C, hC, hlog⟩ := norm_logPolarLift_le' f
  refine ⟨C, hC, fun k u ↦ ?_⟩
  have hT : 0 < 2 * π - 0 := by linarith [Real.two_pi_pos]
  have : Fact (0 < 2 * π - 0) := ⟨hT⟩
  rw [angularModeLift_apply, fourierCoeffOn_eq_integral, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.mpr hT.le)]
  have hint : ‖∫ θ in (0 : ℝ)..(2 * π),
      (fourier (-k) (θ : AddCircle (2 * π - 0)) : ℂ) • logPolarLift f u θ‖ ≤
      (C * Real.exp (-|u|)) * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [norm_smul, norm_fourier_coe k θ, one_mul]
    exact hlog u θ
  have hmul := mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr hT.le)
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hmul
  rw [sub_zero]
  calc (1 / (2 * π)) * ‖∫ θ in (0 : ℝ)..(2 * π),
        (fourier (-k) (θ : AddCircle (2 * π)) : ℂ) • logPolarLift f u θ‖
      ≤ (1 / (2 * π)) * ((C * Real.exp (-|u|)) * (2 * π)) := hmul
    _ = C * Real.exp (-|u|) := by field_simp [Real.two_pi_pos.ne']

private lemma continuous_logPolarLift_right' (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (u : ℝ) :
    Continuous (logPolarLift f u) := by
  rw [logPolarLift_def]
  exact continuous_const.mul
    (f.continuous.comp (continuous_polarVec2D.comp (continuous_const.prodMk continuous_id)))

private lemma continuous_logPolarLift_left' (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (θ : ℝ) :
    Continuous (fun u : ℝ ↦ logPolarLift f u θ) := by
  simp only [logPolarLift_def]
  exact (Complex.continuous_ofReal.comp Real.continuous_exp).mul
    (f.continuous.comp (continuous_polarVec2D.comp (Real.continuous_exp.prodMk continuous_const)))

private lemma continuous_angularModeLift' (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) :
    Continuous (angularModeLift f k) := by
  obtain ⟨C, hC, hbd⟩ := norm_logPolarLift_le' f
  have hfn : angularModeLift f k = fun u : ℝ ↦
      (2 * π)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * π),
        (fourier (-k) (θ : AddCircle (2 * π)) : ℂ) • logPolarLift f u θ := by
    ext u
    rw [angularModeLift_apply, fourierCoeffOn_eq_integral,
      intervalIntegral.integral_of_le (by linarith [Real.two_pi_pos])]
    simp only [sub_zero, one_div]
    convert rfl
    all_goals ring
  rw [hfn]
  have hint_c : Continuous fun u : ℝ ↦ ∫ θ in Ioc (0 : ℝ) (2 * π),
      (fourier (-k) (θ : AddCircle (2 * π)) : ℂ) • logPolarLift f u θ := by
    have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    refine continuous_of_dominated
      (F := fun (u θ : ℝ) ↦ (fourier (-k) (θ : AddCircle (2 * π)) : ℂ) • logPolarLift f u θ)
      (bound := fun _ : ℝ ↦ C) (fun u ↦ ?_) (fun u ↦ ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · have hc1 : Continuous fun θ : ℝ ↦ (fourier (-k) (θ : AddCircle (2 * π)) : ℂ) := by
        simp_rw [fourier_coe_apply]; fun_prop
      exact (hc1.smul (continuous_logPolarLift_right' f u)).aestronglyMeasurable
    · refine ae_of_all _ fun θ ↦ ?_
      rw [norm_smul, norm_fourier_coe k θ, one_mul]
      calc ‖logPolarLift f u θ‖ ≤ C * Real.exp (-|u|) := hbd u θ
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))) hC
        _ = C := mul_one C
    · refine ae_of_all _ fun θ ↦ ?_
      exact (continuous_const (y := (fourier (-k) (θ : AddCircle (2 * π)) : ℂ))).smul
        (continuous_logPolarLift_left' f θ)
  exact Continuous.const_smul hint_c ((2 * π)⁻¹ : ℝ)

private lemma integrable_exp_neg_mul_abs_sub {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ Real.exp (-(c * |u|))) volume := by
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-(c * |u|))) (Ioi (0 : ℝ)) volume := by
    have hG := Real.GammaIntegral_convergent zero_lt_one
    have hcomp := integrableOn_Ioi_comp_mul_left_iff
      (f := fun v : ℝ ↦ Real.exp (-v) * v ^ ((1 : ℝ) - 1)) 0 hc
    rw [mul_zero] at hcomp
    refine (hcomp.mpr hG).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have hu0 : 0 < u := hu
    simp [abs_of_pos hu0]
  have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp (-(c * |u|))) (Iic (0 : ℝ)) volume := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))
      (f := fun u : ℝ ↦ Real.exp (-(c * |u|)))
    have hpre : (fun u : ℝ ↦ -u) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext u; simp [mem_Iio]
    rw [hpre] at hcomp
    refine (hcomp.mpr hpos).congr_fun (fun u _ ↦ ?_) measurableSet_Iio
    simp
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private lemma integrable_shiftedAngularModeLift (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {α : ℝ} (hα_lo : -2 < α) (hα_hi : α < 2) (k : ℤ) :
    Integrable (shiftedAngularModeLift f α k) volume := by
  obtain ⟨C, hC, hbd⟩ := norm_angularModeLift_le' f
  have hc : 0 < 1 - |α| / 2 := by
    have habs : |α| < 2 := abs_lt.mpr ⟨hα_lo, hα_hi⟩
    linarith
  have hcont : Continuous (shiftedAngularModeLift f α k) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (continuous_angularModeLift' f k)
  refine ((integrable_exp_neg_mul_abs_sub hc).const_mul C).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [shiftedAngularModeLift_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-α / 2 * u) * ‖angularModeLift f k u‖
      ≤ Real.exp (|α| / 2 * |u|) * (C * Real.exp (-|u|)) := by
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hbd k u) (norm_nonneg _)
          (Real.exp_pos _).le
        have h1 : -α / 2 * u ≤ |-α / 2 * u| := le_abs_self _
        rw [abs_mul, abs_div, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
        exact h1
    _ = C * (Real.exp (|α| / 2 * |u|) * Real.exp (-|u|)) := by ring
    _ = C * Real.exp (-((1 - |α| / 2) * |u|)) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma memLp_shiftedAngularModeLift (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {α : ℝ} (hα_lo : -2 < α) (hα_hi : α < 2) (k : ℤ) :
    MemLp (shiftedAngularModeLift f α k) 2 volume := by
  obtain ⟨C, hC, hbd⟩ := norm_angularModeLift_le' f
  have hc : 0 < 2 - |α| := by
    have habs : |α| < 2 := abs_lt.mpr ⟨hα_lo, hα_hi⟩
    linarith
  have hcont : Continuous (shiftedAngularModeLift f α k) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (continuous_angularModeLift' f k)
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  refine ((integrable_exp_neg_mul_abs_sub hc).const_mul (C ^ 2)).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), shiftedAngularModeLift_apply, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  have hsq : Real.exp (-α / 2 * u) ^ 2 ≤ Real.exp (|α| * |u|) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h1 : (2 : ℕ) * (-α / 2 * u) = -α * u := by push_cast; ring
    rw [h1]
    calc -α * u ≤ |-α * u| := le_abs_self _
      _ = |α| * |u| := by rw [abs_mul, abs_neg]
  calc Real.exp (-α / 2 * u) ^ 2 * ‖angularModeLift f k u‖ ^ 2
      ≤ Real.exp (|α| * |u|) * (C * Real.exp (-|u|)) ^ 2 := by
        gcongr; exact hbd k u
    _ = C ^ 2 * (Real.exp (|α| * |u|) * (Real.exp (-|u|) * Real.exp (-|u|))) := by ring
    _ = C ^ 2 * Real.exp (-((2 - |α|) * |u|)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

private lemma shiftedMellinMode_eq_fourier (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (α : ℝ) (k : ℤ) (ξ : ℝ) :
    𝓕 (shiftedAngularModeLift f α k) ξ = shiftedMellinMode f α k (2 * π * ξ) := by
  rw [Real.fourier_eq, shiftedMellinMode_apply]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  change (𝐞 (-⟪u, ξ⟫) : ℂ) * f.shiftedAngularModeLift α k u =
    f.shiftedAngularModeLift α k u * Complex.exp (-Complex.I * ↑(2 * π * ξ) * ↑u)
  rw [Real.fourierChar_apply, mul_comm]
  refine congrArg (f.shiftedAngularModeLift α k u * ·) (congrArg Complex.exp ?_)
  rw [RCLike.inner_apply', conj_trivial]
  push_cast
  ring

private lemma memLp_star_of_memLp' {h : ℝ → ℂ} (hh : MemLp h 2 volume) :
    MemLp (fun x : ℝ ↦ star (h x)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ star (h x)) volume :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable hh.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  simpa only [norm_star] using hh.integrable_norm_pow two_ne_zero

/-- One-dimensional shifted Mellin–Plancherel `L²` norm identity for the `k`-th angular mode:
`2π ∫ u, exp (-α u) * ‖angularModeLift f k u‖² = ∫ τ, ‖shiftedMellinMode f α k τ‖²`. -/
theorem plancherel_shiftedMellinMode_norm_sq (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {α : ℝ} (hα_lo : -2 < α) (hα_hi : α < 2) (k : ℤ) :
    Integrable (fun τ : ℝ ↦ ‖shiftedMellinMode f α k τ‖ ^ 2) volume ∧
      2 * π * ∫ u : ℝ, Real.exp (-α * u) * ‖angularModeLift f k u‖ ^ 2 =
        ∫ τ : ℝ, ‖shiftedMellinMode f α k τ‖ ^ 2 := by
  have h1 := integrable_shiftedAngularModeLift f hα_lo hα_hi k
  have h2 := memLp_shiftedAngularModeLift f hα_lo hα_hi k
  have hf2 : MemLp (𝓕 (shiftedAngularModeLift f α k)) 2 volume := h1.memLp_fourier_two h2
  have hint_prod : Integrable (fun ξ : ℝ ↦
      star (𝓕 (shiftedAngularModeLift f α k) ξ) * 𝓕 (shiftedAngularModeLift f α k) ξ) volume :=
    (memLp_star_of_memLp' hf2).integrable_mul hf2
  have hint_xi : Integrable (fun ξ : ℝ ↦ ‖shiftedMellinMode f α k (2 * π * ξ)‖ ^ 2) volume := by
    refine hint_prod.re.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [RCLike.re_to_complex, shiftedMellinMode_eq_fourier, RCLike.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hint_tau : Integrable (fun τ : ℝ ↦ ‖shiftedMellinMode f α k τ‖ ^ 2) volume :=
    (integrable_comp_mul_left_iff
      (g := fun τ : ℝ ↦ ‖shiftedMellinMode f α k τ‖ ^ 2) Real.two_pi_pos.ne').mp hint_xi
  refine ⟨hint_tau, ?_⟩
  have hinner := congrArg Complex.reCLM
    (MeasureTheory.Lp.inner_fourier_eq (h2.toLp (shiftedAngularModeLift f α k))
      (h2.toLp (shiftedAngularModeLift f α k)))
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    ← Complex.reCLM.integral_comp_comm
      (MeasureTheory.L2.integrable_inner _ _),
    ← Complex.reCLM.integral_comp_comm
      (MeasureTheory.L2.integrable_inner _ _)] at hinner
  have hlhs : (∫ ξ : ℝ, Complex.reCLM (inner ℂ
        ((𝓕 (h2.toLp (shiftedAngularModeLift f α k)) : Lp ℂ 2 volume) ξ)
        ((𝓕 (h2.toLp (shiftedAngularModeLift f α k)) : Lp ℂ 2 volume) ξ))) =
      ∫ ξ : ℝ, ‖shiftedMellinMode f α k (2 * π * ξ)‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_fourier_toLp h2] with ξ hξ
    rw [hξ, shiftedMellinMode_eq_fourier, RCLike.inner_apply',
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.reCLM_apply, Complex.ofReal_re]
  have hrhs : (∫ u : ℝ, Complex.reCLM (inner ℂ
        ((h2.toLp (shiftedAngularModeLift f α k)) u)
        ((h2.toLp (shiftedAngularModeLift f α k)) u))) =
      ∫ u : ℝ, Real.exp (-α * u) * ‖angularModeLift f k u‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with u hu
    rw [hu, RCLike.inner_apply', Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.reCLM_apply, Complex.ofReal_re,
      shiftedAngularModeLift_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [hlhs, hrhs] at hinner
  have hscale := Measure.integral_comp_mul_left
    (fun τ : ℝ ↦ ‖shiftedMellinMode f α k τ‖ ^ 2) (2 * π)
  rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_eq_mul] at hscale
  rw [← hinner, hscale, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-- Radial-weight angular Parseval identity for `-2 < α < 2`:
`∫ x, ‖x‖ ^ (-α) * ‖f x‖² = ∑' k : ℤ, ∫ τ, ‖shiftedMellinMode f α k τ‖²`. -/
theorem integral_rpow_neg_mul_norm_sq_eq_tsum (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {α : ℝ} (hα_lo : -2 < α) (hα_hi : α < 2) :
    Summable (fun k : ℤ ↦ ∫ τ : ℝ, ‖shiftedMellinMode f α k τ‖ ^ 2) ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ (-α) * ‖f x‖ ^ 2 =
        ∑' k : ℤ, ∫ τ : ℝ, ‖shiftedMellinMode f α k τ‖ ^ 2 := by
  obtain ⟨C, hC, hlog⟩ := norm_logPolarLift_le' f
  have hc : 0 < 2 - |α| := by
    have habs : |α| < 2 := abs_lt.mpr ⟨hα_lo, hα_hi⟩
    linarith
  have hparseval (u : ℝ) : HasSum (fun k : ℤ ↦ ‖angularModeLift f k u‖ ^ 2)
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) := by
    have hcont := continuous_logPolarLift_right' f u
    have hL2 : MemLp (logPolarLift f u) 2 (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
      (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
        (hcont.norm.pow 2).integrableOn_Ioc
    simpa only [angularModeLift_apply, sub_zero, smul_eq_mul] using
      hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2
  have hinner_cont : Continuous
      (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) := by
    have hfn : (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) =
        fun u : ℝ ↦ ∫ θ in Ioc (0 : ℝ) (2 * π), ‖logPolarLift f u θ‖ ^ 2 :=
      funext fun u ↦ intervalIntegral.integral_of_le Real.two_pi_pos.le
    rw [hfn]
    refine continuous_of_dominated
      (F := fun (u θ : ℝ) ↦ ‖logPolarLift f u θ‖ ^ 2)
      (bound := fun _ : ℝ ↦ C ^ 2) (fun u ↦ ?_) (fun u ↦ ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · exact ((continuous_logPolarLift_right' f u).norm.pow 2).aestronglyMeasurable
    · refine ae_of_all _ fun θ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖logPolarLift f u θ‖ ^ 2 ≤ (C * Real.exp (-|u|)) ^ 2 := by gcongr; exact hlog u θ
        _ ≤ (C * 1) ^ 2 := by
            gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))
        _ = C ^ 2 := by ring
    · refine ae_of_all _ fun θ ↦ (continuous_logPolarLift_left' f θ).norm.pow 2
  have hinner_bd (u : ℝ) :
      ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2 ≤ 2 * π * C ^ 2 * Real.exp (-2 * |u|) := by
    have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
    have h1 : ‖∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2‖ ≤
        (C ^ 2 * Real.exp (-2 * |u|)) * |2 * π - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖logPolarLift f u θ‖ ^ 2 ≤ (C * Real.exp (-|u|)) ^ 2 := by gcongr; exact hlog u θ
        _ = C ^ 2 * Real.exp (-2 * |u|) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [Real.norm_of_nonneg hnn, sub_zero, abs_of_pos Real.two_pi_pos] at h1
    linarith
  have hRHS_int : Integrable (fun u : ℝ ↦
      Real.exp (-α * u) * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) volume := by
    refine ((integrable_exp_neg_mul_abs_sub hc).const_mul (2 * π * C ^ 2)).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hinner_cont).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
    have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
    calc Real.exp (-α * u) * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2
        ≤ Real.exp (|α| * |u|) * (2 * π * C ^ 2 * Real.exp (-2 * |u|)) := by
          refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hinner_bd u) hnn (Real.exp_pos _).le
          calc -α * u ≤ |-α * u| := le_abs_self _
            _ = |α| * |u| := by rw [abs_mul, abs_neg]
      _ = (2 * π * C ^ 2) * Real.exp (-((2 - |α|) * |u|)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hk_int (k : ℤ) : Integrable
      (fun u : ℝ ↦ Real.exp (-α * u) * ‖angularModeLift f k u‖ ^ 2) volume := by
    refine (hRHS_int.const_mul (2 * π)⁻¹).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_angularModeLift' f k).norm.pow 2)).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hle := (hparseval u).summable.le_tsum k (fun _ _ ↦ sq_nonneg _)
    rw [(hparseval u).tsum_eq] at hle
    calc Real.exp (-α * u) * ‖angularModeLift f k u‖ ^ 2
        ≤ Real.exp (-α * u) * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = (2 * π)⁻¹ * (Real.exp (-α * u) * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) := by
          ring
  have htonelli :
      ∑' k : ℤ, ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-α * u) * ‖angularModeLift f k u‖ ^ 2) =
        ∫⁻ u : ℝ, ENNReal.ofReal ((2 * π)⁻¹ *
          (Real.exp (-α * u) * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2)) := by
    have hm_k (k : ℤ) : AEMeasurable
        (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-α * u) * ‖angularModeLift f k u‖ ^ 2)) volume :=
      (ENNReal.measurable_ofReal.comp
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          ((continuous_angularModeLift' f k).norm.pow 2).measurable)).aemeasurable
    rw [← lintegral_tsum hm_k]
    refine lintegral_congr fun u ↦ ?_
    have hsum_w : HasSum (fun k : ℤ ↦ Real.exp (-α * u) * ‖angularModeLift f k u‖ ^ 2)
        ((2 * π)⁻¹ * (Real.exp (-α * u) * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2)) := by
      simpa [mul_left_comm] using (hparseval u).mul_left (Real.exp (-α * u))
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hsum_w.summable, hsum_w.tsum_eq]
  have hk_lint (k : ℤ) :
      ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-α * u) * ‖angularModeLift f k u‖ ^ 2) =
        ENNReal.ofReal (∫ u : ℝ, Real.exp (-α * u) * ‖angularModeLift f k u‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal (hk_int k)
      (ae_of_all _ fun u ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).symm
  have hRHS_lint : ∫⁻ u : ℝ, ENNReal.ofReal ((2 * π)⁻¹ *
      (Real.exp (-α * u) * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2)) =
      ENNReal.ofReal ((2 * π)⁻¹ * ∫ u : ℝ, Real.exp (-α * u) *
        ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hRHS_int.const_mul _)]
    refine ae_of_all _ fun u ↦ mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (mul_nonneg (Real.exp_pos _).le
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _))
  simp_rw [hk_lint] at htonelli
  rw [hRHS_lint] at htonelli
  have hsum_ne_top :
      (∑' k : ℤ, ENNReal.ofReal
        (∫ u : ℝ, Real.exp (-α * u) * ‖angularModeLift f k u‖ ^ 2)) ≠ ⊤ := by
    rw [htonelli]; exact ENNReal.ofReal_ne_top
  have hsummable_u :
      Summable (fun k : ℤ ↦ ∫ u : ℝ, Real.exp (-α * u) * ‖angularModeLift f k u‖ ^ 2) := by
    refine ENNReal.summable_toReal hsum_ne_top |>.congr fun k ↦ ?_
    exact ENNReal.toReal_ofReal
      (integral_nonneg fun u ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have htsum_u :
      2 * π * ∑' k : ℤ, ∫ u : ℝ, Real.exp (-α * u) * ‖angularModeLift f k u‖ ^ 2 =
        ∫ u : ℝ, Real.exp (-α * u) * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2 := by
    have htoReal := congrArg ENNReal.toReal htonelli
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
        (integral_nonneg fun u ↦ mul_nonneg (Real.exp_pos _).le
          (intervalIntegral.integral_nonneg Real.two_pi_pos.le
            fun _ _ ↦ sq_nonneg _)))] at htoReal
    have htoReal' : (∑' k : ℤ, ∫ u : ℝ, Real.exp (-α * u) * ‖angularModeLift f k u‖ ^ 2) =
        (2 * π)⁻¹ * ∫ u : ℝ, Real.exp (-α * u) *
          ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofReal
        (integral_nonneg fun u ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))] using htoReal
    rw [htoReal', mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  have hpolar : ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ (-α) * ‖f x‖ ^ 2 =
      ∫ u : ℝ, Real.exp (-α * u) * ∫ θ in (0 : ℝ)..(2 * π), ‖logPolarLift f u θ‖ ^ 2 := by
    rw [integral_eq_polar_euclideanFinTwo_zero_two_pi
      (integrable_rpow_neg_mul_norm_sq_finTwo f hα_lo hα_hi)]
    have hsub := (integral_comp_exp (fun r : ℝ ↦
      r • ∫ θ in (0 : ℝ)..(2 * π),
        ‖polarVec2D r θ‖ ^ (-α) * ‖f (polarVec2D r θ)‖ ^ 2)).symm
    rw [hsub]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [smul_eq_mul]
    have hexp : 0 < Real.exp u := Real.exp_pos u
    have hcongr : (∫ θ in (0 : ℝ)..(2 * π),
          ‖polarVec2D (Real.exp u) θ‖ ^ (-α) * ‖f (polarVec2D (Real.exp u) θ)‖ ^ 2) =
        (Real.exp u) ^ (-α) *
          ∫ θ in (0 : ℝ)..(2 * π), ‖f (polarVec2D (Real.exp u) θ)‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [norm_polarVec2D_of_nonneg hexp.le]
    rw [hcongr]
    have hpow_u : Real.exp u * (Real.exp u * ((Real.exp u) ^ (-α) *
        ∫ θ in (0 : ℝ)..(2 * π), ‖f (polarVec2D (Real.exp u) θ)‖ ^ 2)) =
        Real.exp (-α * u) * (Real.exp u ^ 2 *
          ∫ θ in (0 : ℝ)..(2 * π), ‖f (polarVec2D (Real.exp u) θ)‖ ^ 2) := by
      rw [← Real.exp_mul, show u * (-α) = -α * u by ring]
      ring
    rw [hpow_u]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [logPolarLift_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp.le, mul_pow]
  have hmode (k : ℤ) := (plancherel_shiftedMellinMode_norm_sq f hα_lo hα_hi k).2
  refine ⟨(hsummable_u.mul_left (2 * π)).congr hmode, ?_⟩
  rw [hpolar, ← htsum_u, ← tsum_mul_left]
  exact tsum_congr hmode

end SchwartzMap
