module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.Complex.Poisson.Integral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The Duren–Heinz Euclidean Harmonic Schwarz Lemma

This module proves the sharp Euclidean harmonic Schwarz lemma
(Duren 2004, p. 76):

If `f : ℂ → ℂ` has Euclidean harmonic real and imaginary parts on the open unit disk `ball 0 1`,
maps `ball 0 1` into `ball 0 1`, and fixes `f 0 = 0`, then:
- `‖f z‖ ≤ (4 / Real.pi) * Real.arctan ‖z‖` for all `z ∈ ball 0 1`
  (`Complex.heinz_harmonic_schwarz_lemma`),
- `‖fderiv ℝ f 0‖ ≤ 4 / Real.pi` (`Complex.norm_fderiv_zero_le_four_div_pi`).

## Main declarations

- `Complex.heinz_arctan_half_angle_integral`: exact half-angle integral of the Poisson kernel on
  `[0, π / 2]`.
- `Complex.planarPoissonIntegral_le_four_div_pi_mul_arctan`: sharp extremal bound for the planar
  Poisson integral of mean-zero boundary data bounded by `1`.
- `Complex.heinz_harmonic_schwarz_lemma`, `Complex.heinz_harmonic_schwarz_lemma_of_harmonicOnNhd`,
  `Complex.norm_fderiv_zero_le_four_div_pi`, `Complex.heinz_harmonic_schwarz_identity_comparison`.
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Real

/-- Exact half-angle integral of the normalized Poisson kernel on `[0, π / 2]`:
`∫ θ in 0..(π / 2), (1 - ρ^2) / (1 - 2 * ρ * cos θ + ρ^2) = π / 2 + 2 * arctan ρ`
for `0 ≤ ρ < 1`. -/
theorem heinz_arctan_half_angle_integral {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - ρ ^ 2) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2) =
      Real.pi / 2 + 2 * Real.arctan ρ := by
  let K : ℝ → ℝ := fun θ ↦ (1 - ρ ^ 2) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2)
  let c : ℝ := (1 + ρ) / (1 - ρ)
  let F : ℝ → ℝ := fun θ ↦ 2 * Real.arctan (c * Real.tan (θ / 2))
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.ne'
  have hden_pos (θ : ℝ) : 0 < 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    nlinarith [sq_nonneg (1 - ρ), hρ0, hρ1]
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt F (K θ) θ := by
    intro θ hθ
    rw [uIcc_of_le (by positivity)] at hθ
    have hθ2_mem : θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hcos_ne : Real.cos (θ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ2_mem).ne'
    have h_half : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const 2
    have h_tan : HasDerivAt (fun x : ℝ ↦ Real.tan (x / 2))
        ((Real.cos (θ / 2) ^ 2)⁻¹ * (1 / 2)) θ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_tan hcos_ne).comp θ h_half
    have h_inner : HasDerivAt (fun x : ℝ ↦ c * Real.tan (x / 2))
        (c * ((Real.cos (θ / 2) ^ 2)⁻¹ * (1 / 2))) θ :=
      h_tan.const_mul c
    have h_F : HasDerivAt F
        (2 * (1 / (1 + (c * Real.tan (θ / 2)) ^ 2) *
          (c * ((Real.cos (θ / 2) ^ 2)⁻¹ * (1 / 2))))) θ := by
      simpa [F] using (h_inner.arctan).const_mul 2
    refine h_F.congr_deriv ?_
    have htrig : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h
    have hpyth : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (θ / 2)
    have hden_eq : (1 + (c * Real.tan (θ / 2)) ^ 2) * ((1 - ρ) ^ 2 * Real.cos (θ / 2) ^ 2) =
        1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by
      have hc : c = (1 + ρ) / (1 - ρ) := rfl
      rw [hc, Real.tan_eq_sin_div_cos, mul_pow, div_pow]
      field_simp [h1ρ, hcos_ne]
      linear_combination (1 + ρ ^ 2) * hpyth + (2 * ρ) * htrig
    have hsub_ne : 1 + (c * Real.tan (θ / 2)) ^ 2 ≠ 0 := by positivity
    have hden_ne : (1 - 2 * ρ * Real.cos θ + ρ ^ 2) ≠ 0 := (hden_pos θ).ne'
    dsimp [K]
    rw [eq_div_iff hden_ne]
    have hcalc : 2 * (1 / (1 + (c * Real.tan (θ / 2)) ^ 2) *
          (c * ((Real.cos (θ / 2) ^ 2)⁻¹ * (1 / 2)))) *
          (1 - 2 * ρ * Real.cos θ + ρ ^ 2) =
        2 * (1 / (1 + (c * Real.tan (θ / 2)) ^ 2) *
          (c * ((Real.cos (θ / 2) ^ 2)⁻¹ * (1 / 2)))) *
          ((1 + (c * Real.tan (θ / 2)) ^ 2) * ((1 - ρ) ^ 2 * Real.cos (θ / 2) ^ 2)) := by
      rw [hden_eq]
    rw [hcalc]
    dsimp [c]
    field_simp [h1ρ, hcos_ne, hsub_ne]
    ring
  have hcont : Continuous K :=
    continuous_const.div
      ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const)
      fun θ ↦ (hden_pos θ).ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 (Real.pi / 2))
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F (Real.pi / 2) = 2 * Real.arctan c := by
    simp only [F, show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four, mul_one]
  have harctan_c : Real.arctan c = Real.pi / 4 + Real.arctan ρ := by
    have hadd := Real.arctan_add (x := 1) (y := ρ) (by linarith)
    rw [Real.arctan_one] at hadd
    simpa [c] using hadd.symm
  rw [hint, hFpi, hF0, sub_zero, harctan_c]
  ring

/-- Sharp extremal bound for the planar Poisson integral of mean-zero continuous boundary data
on `sphere 0 1` with `|g ζ| ≤ 1`:
`TauCeti.planarPoissonIntegral g 0 1 w ≤ (4 / Real.pi) * Real.arctan ‖w‖` for `w ∈ ball 0 1`. -/
theorem planarPoissonIntegral_le_four_div_pi_mul_arctan {g : ℂ → ℝ}
    (hg_cont : ContinuousOn g (sphere 0 1)) (hg_bd : ∀ ζ ∈ sphere 0 1, |g ζ| ≤ 1)
    (hg_mean : Real.circleAverage g 0 1 = 0) {w : ℂ} (hw : w ∈ ball 0 1) :
    TauCeti.planarPoissonIntegral g 0 1 w ≤ (4 / Real.pi) * Real.arctan ‖w‖ := by
  rw [mem_ball_zero_iff] at hw
  by_cases hw0 : w = 0
  · subst hw0
    have hker : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|, (poissonKernel 0 0 • g) ζ = g ζ := by
      intro ζ hζ
      rw [abs_one, mem_sphere_zero_iff_norm] at hζ
      simp [poissonKernel_def, hζ]
    rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_congr_sphere hker, hg_mean]
    simp
  have hρ_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set ρ : ℝ := ‖w‖
  let u : ℂ := w / (ρ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, div_self hρ_pos.ne']
  let α : ℝ := u.arg
  have hu_exp : Complex.exp (α * Complex.I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    simpa [hu_norm, α] using h
  let K : ℝ → ℝ := fun θ ↦ (1 - ρ ^ 2) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2)
  let G : ℝ → ℝ := fun θ ↦ g (circleMap 0 1 (θ + α))
  have hden_pos (θ : ℝ) : 0 < 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    nlinarith [sq_nonneg (1 - ρ), hρ_pos, hw]
  have hK_eq (θ : ℝ) : poissonKernel 0 w (circleMap 0 1 (θ + α)) = K θ := by
    have hcm_norm : ‖circleMap 0 1 (θ + α)‖ = 1 := by
      rw [norm_circleMap_zero, abs_one]
    have hcm_eq : circleMap 0 1 (θ + α) = u * Complex.exp (θ * Complex.I) := by
      simp only [circleMap, zero_add, ofReal_one, one_mul, ofReal_add, add_mul, Complex.exp_add,
        hu_exp]
      ring
    have hw_eq : w = u * (ρ : ℂ) := by
      simp only [u]
      rw [div_mul_cancel₀ _ (ofReal_ne_zero.mpr hρ_pos.ne')]
    have hdiff_norm : ‖circleMap 0 1 (θ + α) - w‖ ^ 2 = 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by
      rw [hcm_eq, hw_eq, ← mul_sub, norm_mul, hu_norm, one_mul, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      have hre : (Complex.exp ((θ : ℂ) * Complex.I) - (ρ : ℂ)).re = Real.cos θ - ρ := by
        simp [Complex.exp_ofReal_mul_I_re]
      have him : (Complex.exp ((θ : ℂ) * Complex.I) - (ρ : ℂ)).im = Real.sin θ := by
        simp [Complex.exp_ofReal_mul_I_im]
      rw [hre, him]
      linear_combination Real.cos_sq_add_sin_sq θ
    rw [poissonKernel_def]
    simp only [sub_zero, hcm_norm, one_pow]
    rw [hdiff_norm]
  have hK_cont : Continuous K :=
    continuous_const.div
      ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const)
      fun θ ↦ (hden_pos θ).ne'
  have hG_cont : Continuous G := by
    have hmap : Continuous (fun θ : ℝ ↦ circleMap 0 1 (θ + α)) :=
      continuous_circleMap 0 1 |>.comp (continuous_id.add continuous_const)
    exact hg_cont.comp_continuous hmap fun θ ↦ by
      rw [mem_sphere_zero_iff_norm, norm_circleMap_zero, abs_one]
  have hG_per : Function.Periodic G (2 * Real.pi) := fun θ ↦ by
    simp only [G, circleMap, zero_add, ofReal_one, one_mul]
    congr 1
    rw [show (((θ + 2 * Real.pi + α : ℝ) : ℂ) * Complex.I) =
        (((θ + α : ℝ) : ℂ) * Complex.I) + (2 * Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hK_per : Function.Periodic K (2 * Real.pi) := fun θ ↦ by
    simp only [K, Real.cos_add_two_pi]
  have hKG_per : Function.Periodic (fun θ ↦ K θ * G θ) (2 * Real.pi) := hK_per.mul hG_per
  have hshift (F : ℝ → ℝ) (hF : Function.Periodic F (2 * Real.pi)) :
      ∫ θ in (-Real.pi)..Real.pi, F θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ := by
    have h := hF.intervalIntegral_add_eq (-Real.pi) 0
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h
  have hG_int : ∫ θ in (-Real.pi)..Real.pi, G θ = 0 := by
    rw [hshift G hG_per]
    have havg := Real.circleAverage_eq_integral_add (f := g) (c := 0) (R := 1) α
    rw [hg_mean] at havg
    have h0 := congrArg (fun x : ℝ ↦ (2 * Real.pi) * x) havg.symm
    simp only [mul_zero, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul] at h0
    simpa [G, add_comm] using h0
  have hK_int : ∫ θ in (-Real.pi)..Real.pi, K θ = 2 * Real.pi := by
    rw [hshift K hK_per]
    have hc := TauCeti.circleAverage_poissonKernel (c := (0 : ℂ)) (R := 1)
      (by simpa [mem_ball_zero_iff] using hw)
    have havg := Real.circleAverage_eq_integral_add (f := poissonKernel 0 w) (c := 0) (R := 1) α
    rw [hc] at havg
    have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel 0 w (circleMap 0 1 (θ + α))) =
        2 * Real.pi := by
      have h0 := congrArg (fun x : ℝ ↦ (2 * Real.pi) * x) havg.symm
      simpa [smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul] using h0
    simpa [K, hK_eq] using h1
  have hPoi_eq : TauCeti.planarPoissonIntegral g 0 1 w =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, K θ * G θ := by
    have hintegrand :
        (fun θ ↦ (poissonKernel 0 w • g) (circleMap 0 1 (θ + α))) = fun θ ↦ K θ * G θ := by
      ext θ
      simp [smul_eq_mul, hK_eq, G]
    have hcirc : Real.circleAverage (poissonKernel 0 w • g) 0 1 =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), K θ * G θ := by
      rw [Real.circleAverage_eq_integral_add (f := poissonKernel 0 w • g) (c := 0) (R := 1) α]
      simp only [smul_eq_mul]
      congr 1
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        simpa [add_comm] using congrFun hintegrand θ
    rw [TauCeti.planarPoissonIntegral_def, hcirc, ← hshift (fun θ ↦ K θ * G θ) hKG_per]
  set c_mid : ℝ := (1 - ρ ^ 2) / (1 + ρ ^ 2)
  have hsub_int : ∫ θ in (-Real.pi)..Real.pi, K θ * G θ =
      ∫ θ in (-Real.pi)..Real.pi, (K θ - c_mid) * G θ := by
    have h1 : (fun θ ↦ K θ * G θ) = (fun θ ↦ (K θ - c_mid) * G θ + c_mid * G θ) := by
      ext θ; ring
    have h2 : ∫ θ in (-Real.pi)..Real.pi, (K θ - c_mid) * G θ + c_mid * G θ =
        (∫ θ in (-Real.pi)..Real.pi, (K θ - c_mid) * G θ) +
          ∫ θ in (-Real.pi)..Real.pi, c_mid * G θ :=
      intervalIntegral.integral_add
        (((hK_cont.sub continuous_const).mul hG_cont).intervalIntegrable _ _)
        ((continuous_const.mul hG_cont).intervalIntegrable _ _)
    rw [congrArg (fun f : ℝ → ℝ ↦ ∫ θ in (-Real.pi)..Real.pi, f θ) h1, h2,
      intervalIntegral.integral_const_mul, hG_int, mul_zero, add_zero]
  have hG_bd (θ : ℝ) : -1 ≤ G θ ∧ G θ ≤ 1 := by
    have hmem : circleMap 0 1 (θ + α) ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_circleMap_zero, abs_one]
    exact abs_le.mp (hg_bd _ hmem)
  have hK_ge (θ : ℝ) (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) : c_mid ≤ K θ := by
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have hden : 1 - 2 * ρ * Real.cos θ + ρ ^ 2 ≤ 1 + ρ ^ 2 := by nlinarith [hρ_pos]
    exact div_le_div_of_nonneg_left (by nlinarith [hw, hρ_pos]) (hden_pos θ) hden
  have hK_le (θ : ℝ) (hcos : Real.cos θ ≤ 0) : K θ ≤ c_mid := by
    have hden : 1 + ρ ^ 2 ≤ 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by nlinarith [hρ_pos]
    exact div_le_div_of_nonneg_left (by nlinarith [hw, hρ_pos]) (by positivity) hden
  have h_split :
      ∫ θ in (-Real.pi)..Real.pi, (K θ - c_mid) * G θ =
        (∫ θ in (-Real.pi)..(-(Real.pi / 2)), (K θ - c_mid) * G θ) +
          (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (K θ - c_mid) * G θ) +
          (∫ θ in (Real.pi / 2)..Real.pi, (K θ - c_mid) * G θ) := by
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ ↦ (K θ - c_mid) * G θ) volume a b :=
      fun a b ↦ (((hK_cont.sub continuous_const).mul hG_cont).intervalIntegrable a b)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) (Real.pi / 2))
      (hi (Real.pi / 2) Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) (-(Real.pi / 2)))
      (hi (-(Real.pi / 2)) (Real.pi / 2))]
  have h_K_split :
      (∫ θ in (-Real.pi)..(-(Real.pi / 2)), K θ) +
        (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), K θ) +
        (∫ θ in (Real.pi / 2)..Real.pi, K θ) = 2 * Real.pi := by
    have hi : ∀ a b : ℝ, IntervalIntegrable K volume a b := fun a b ↦ hK_cont.intervalIntegrable a b
    rw [intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) (-(Real.pi / 2)))
      (hi (-(Real.pi / 2)) (Real.pi / 2)),
      intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) (Real.pi / 2))
      (hi (Real.pi / 2) Real.pi), hK_int]
  have hb1 : ∫ θ in (-Real.pi)..(-(Real.pi / 2)), (K θ - c_mid) * G θ ≤
      ∫ θ in (-Real.pi)..(-(Real.pi / 2)), (c_mid - K θ) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (((hK_cont.sub continuous_const).mul hG_cont).intervalIntegrable _ _)
      ((continuous_const.sub hK_cont).intervalIntegrable _ _) fun θ hθ ↦ ?_
    have hcos : Real.cos θ ≤ 0 := by
      have := Real.cos_nonneg_of_mem_Icc (x := θ + Real.pi)
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      rw [Real.cos_add_pi] at this
      linarith
    nlinarith [hK_le θ hcos, (hG_bd θ).1]
  have hb2 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (K θ - c_mid) * G θ ≤
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (K θ - c_mid) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (((hK_cont.sub continuous_const).mul hG_cont).intervalIntegrable _ _)
      ((hK_cont.sub continuous_const).intervalIntegrable _ _) fun θ hθ ↦ ?_
    nlinarith [hK_ge θ hθ, (hG_bd θ).2]
  have hb3 : ∫ θ in (Real.pi / 2)..Real.pi, (K θ - c_mid) * G θ ≤
      ∫ θ in (Real.pi / 2)..Real.pi, (c_mid - K θ) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (((hK_cont.sub continuous_const).mul hG_cont).intervalIntegrable _ _)
      ((continuous_const.sub hK_cont).intervalIntegrable _ _) fun θ hθ ↦ ?_
    have hcos : Real.cos θ ≤ 0 := by
      have := Real.cos_nonneg_of_mem_Icc (x := θ - Real.pi)
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      rw [Real.cos_sub_pi] at this
      linarith
    nlinarith [hK_le θ hcos, (hG_bd θ).1]
  have hev_K : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), K θ =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), K θ := by
    have hsplit0 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hK_cont.intervalIntegrable (-(Real.pi / 2)) (0 : ℝ))
      (hK_cont.intervalIntegrable (0 : ℝ) (Real.pi / 2))
    have hneg : ∫ θ in (-(Real.pi / 2))..(0 : ℝ), K θ =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), K θ := by
      have h := intervalIntegral.integral_comp_neg K (a := 0) (b := Real.pi / 2)
      simp only [neg_zero] at h
      have heven : (fun θ : ℝ ↦ K (-θ)) = K := by ext θ; simp [K, Real.cos_neg]
      rw [heven] at h
      exact h.symm
    linarith
  have hi_c1 : ∫ θ in (-Real.pi)..(-(Real.pi / 2)), (c_mid - K θ) =
      c_mid * (Real.pi / 2) - ∫ θ in (-Real.pi)..(-(Real.pi / 2)), K θ := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hK_cont.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hi_c2 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (K θ - c_mid) =
      (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), K θ) - c_mid * Real.pi := by
    rw [intervalIntegral.integral_sub (hK_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hi_c3 : ∫ θ in (Real.pi / 2)..Real.pi, (c_mid - K θ) =
      c_mid * (Real.pi / 2) - ∫ θ in (Real.pi / 2)..Real.pi, K θ := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hK_cont.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hhalf := heinz_arctan_half_angle_integral hρ_pos.le hw
  have htotal : ∫ θ in (-Real.pi)..Real.pi, K θ * G θ ≤ 8 * Real.arctan ρ := by
    rw [hsub_int, h_split]
    calc (∫ θ in (-Real.pi)..(-(Real.pi / 2)), (K θ - c_mid) * G θ) +
          (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (K θ - c_mid) * G θ) +
          (∫ θ in (Real.pi / 2)..Real.pi, (K θ - c_mid) * G θ)
        ≤ (∫ θ in (-Real.pi)..(-(Real.pi / 2)), (c_mid - K θ)) +
            (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (K θ - c_mid)) +
            (∫ θ in (Real.pi / 2)..Real.pi, (c_mid - K θ)) := by gcongr
      _ = 2 * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), K θ) -
            ((∫ θ in (-Real.pi)..(-(Real.pi / 2)), K θ) +
              (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), K θ) +
              (∫ θ in (Real.pi / 2)..Real.pi, K θ)) := by
          rw [hi_c1, hi_c2, hi_c3]; ring
      _ = 4 * (∫ θ in (0 : ℝ)..(Real.pi / 2), K θ) - 2 * Real.pi := by
          rw [h_K_split, hev_K]; ring
      _ = 8 * Real.arctan ρ := by
          dsimp [K] at hhalf ⊢
          rw [hhalf]
          ring
  rw [hPoi_eq]
  have hle := mul_le_mul_of_nonneg_left htotal
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  refine hle.trans_eq ?_
  field_simp [Real.pi_ne_zero]
  ring

/-- **Duren–Heinz Euclidean harmonic Schwarz lemma**: for any map `f : ℂ → ℂ` whose real and
imaginary parts are Euclidean harmonic on `ball 0 1`, with `MapsTo f (ball 0 1) (ball 0 1)` and
`f 0 = 0`, we have `‖f z‖ ≤ (4 / Real.pi) * Real.arctan ‖z‖` for all `z ∈ ball 0 1`. -/
theorem heinz_harmonic_schwarz_lemma {f : ℂ → ℂ}
    (hre : HarmonicOnNhd (fun z ↦ (f z).re) (ball 0 1))
    (him : HarmonicOnNhd (fun z ↦ (f z).im) (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hf0 : f 0 = 0) {z : ℂ} (hz : z ∈ ball 0 1) :
    ‖f z‖ ≤ (4 / Real.pi) * Real.arctan ‖z‖ := by
  by_cases hfz : f z = 0
  · rw [hfz, norm_zero]
    exact mul_nonneg (by positivity) (Real.arctan_nonneg.mpr (norm_nonneg z))
  let u : ℂ := star (f z) / (‖f z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_pos_iff.mpr hfz).ne']
  let h : ℂ → ℝ := fun w ↦ (u * f w).re
  have h_eq : h = fun w ↦ u.re * (f w).re - u.im * (f w).im := by
    ext w
    simp [h, mul_re]
  have h_harm : HarmonicOnNhd h (ball 0 1) := by
    rw [h_eq]
    intro w hw
    exact ((hre w hw).const_smul (c := u.re)).sub ((him w hw).const_smul (c := u.im))
  have h0 : h 0 = 0 := by simp [h, hf0]
  have hz_eq : h z = ‖f z‖ := by
    simp only [h, u, div_mul_eq_mul_div, RCLike.star_def]
    have hmul : (starRingEnd ℂ) (f z) * f z = ((‖f z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    rw [hmul, show ((‖f z‖ ^ 2 : ℝ) : ℂ) / (‖f z‖ : ℂ) = (‖f z‖ : ℂ) by
      rw [sq, ofReal_mul, mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (norm_pos_iff.mpr hfz).ne')],
      ofReal_re]
  have h_bd : ∀ w ∈ ball (0 : ℂ) 1, |h w| ≤ 1 := by
    intro w hw
    calc |h w| ≤ ‖u * f w‖ := Complex.abs_re_le_norm _
      _ = ‖f w‖ := by rw [norm_mul, hu_norm, one_mul]
      _ ≤ 1 := (mem_ball_zero_iff.mp (hmaps hw)).le
  obtain ⟨F, hF_ana, hF_eq⟩ := h_harm.exists_analyticOnNhd_ball_re_eq
  have hr_bound : ∀ r ∈ Ioo ‖z‖ 1, ‖f z‖ ≤ (4 / Real.pi) * Real.arctan (‖z‖ / r) := by
    intro r hr
    have hr0 : 0 < r := (norm_nonneg z).trans_lt hr.1
    let hr_fun : ℂ → ℝ := fun w ↦ h ((r : ℂ) * w)
    have hr_harm : HarmonicOnNhd hr_fun (closedBall 0 1) := by
      intro w₀ hw₀
      rw [mem_closedBall_zero_iff] at hw₀
      have hrw₀ : (r : ℂ) * w₀ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        nlinarith [hr.2]
      have hana_w : AnalyticAt ℂ (fun w : ℂ ↦ F ((r : ℂ) * w)) w₀ :=
        (hF_ana ((r : ℂ) * w₀) hrw₀).comp (analyticAt_const.mul analyticAt_id)
      have hev_w : (fun w : ℂ ↦ (F ((r : ℂ) * w)).re) =ᶠ[𝓝 w₀] hr_fun := by
        have hopen : IsOpen {w : ℂ | (r : ℂ) * w ∈ ball (0 : ℂ) 1} :=
          isOpen_ball.preimage (continuous_const.mul continuous_id)
        filter_upwards [hopen.mem_nhds hrw₀] with w hw
        exact hF_eq hw
      exact (harmonicAt_congr_nhds hev_w).mp hana_w.harmonicAt_re
    have hr_cont : ContinuousOn hr_fun (sphere 0 1) := fun w hw ↦
      (hr_harm w (sphere_subset_closedBall hw)).1.continuousAt.continuousWithinAt
    have hr_bd : ∀ ζ ∈ sphere (0 : ℂ) 1, |hr_fun ζ| ≤ 1 := by
      intro ζ hζ
      rw [mem_sphere_zero_iff_norm] at hζ
      refine h_bd ((r : ℂ) * ζ) ?_
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hζ, mul_one]
      exact hr.2
    have hr_mean : Real.circleAverage hr_fun 0 1 = 0 := by
      have hp0 := hr_harm.circleAverage_poissonKernel_smul (c := 0) (R := 1) (w := 0)
        (by simp : (0 : ℂ) ∈ ball 0 1)
      have hker : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|, (poissonKernel 0 0 • hr_fun) ζ = hr_fun ζ := by
        intro ζ hζ
        rw [abs_one, mem_sphere_zero_iff_norm] at hζ
        simp [poissonKernel_def, hζ]
      rw [Real.circleAverage_congr_sphere hker] at hp0
      simpa [hr_fun, h0] using hp0
    have hw_mem : z / (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        div_lt_one hr0]
      exact hr.1
    have hpoi := hr_harm.circleAverage_poissonKernel_smul (c := 0) (R := 1) (w := z / (r : ℂ))
      (by simpa using hw_mem)
    have heq_val : hr_fun (z / (r : ℂ)) = ‖f z‖ := by
      simp only [hr_fun, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hr0.ne'), hz_eq]
    have hle := planarPoissonIntegral_le_four_div_pi_mul_arctan hr_cont hr_bd hr_mean hw_mem
    rw [TauCeti.planarPoissonIntegral_def] at hle
    rw [hpoi, heq_val] at hle
    simpa [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le] using hle
  have htend : Tendsto (fun r : ℝ ↦ (4 / Real.pi) * Real.arctan (‖z‖ / r)) (𝓝[<] 1)
      (𝓝 ((4 / Real.pi) * Real.arctan ‖z‖)) := by
    have hdiv : Tendsto (fun r : ℝ ↦ ‖z‖ / r) (𝓝[<] 1) (𝓝 (‖z‖ / 1)) :=
      tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) one_ne_zero
    simpa using (tendsto_const_nhds.mul (Real.continuous_arctan.continuousAt.tendsto.comp hdiv))
  have hev_le : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖f z‖ ≤ (4 / Real.pi) * Real.arctan (‖z‖ / r) := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    filter_upwards [Ioo_mem_nhdsLT hz1] with r hr
    exact hr_bound r hr
  exact ge_of_tendsto htend hev_le

/-- `HarmonicOnNhd f (ball 0 1)` version of the Duren–Heinz Euclidean harmonic Schwarz lemma. -/
theorem heinz_harmonic_schwarz_lemma_of_harmonicOnNhd {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hf0 : f 0 = 0) {z : ℂ} (hz : z ∈ ball 0 1) :
    ‖f z‖ ≤ (4 / Real.pi) * Real.arctan ‖z‖ :=
  heinz_harmonic_schwarz_lemma (hf.comp_CLM reCLM) (hf.comp_CLM imCLM) hmaps hf0 hz

/-- **Derivative bound at the origin**: under the hypotheses of `heinz_harmonic_schwarz_lemma`,
`‖fderiv ℝ f 0‖ ≤ 4 / Real.pi`. -/
theorem norm_fderiv_zero_le_four_div_pi {f : ℂ → ℂ}
    (hre : HarmonicOnNhd (fun z ↦ (f z).re) (ball 0 1))
    (him : HarmonicOnNhd (fun z ↦ (f z).im) (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1)) (hf0 : f 0 = 0) :
    ‖fderiv ℝ f 0‖ ≤ 4 / Real.pi := by
  have hf_diff : DifferentiableAt ℝ f 0 := by
    have hre1 : DifferentiableAt ℝ (fun z ↦ (f z).re) 0 :=
      ((hre 0 (mem_ball_self one_pos)).1.differentiableAt (by norm_num))
    have him1 : DifferentiableAt ℝ (fun z ↦ (f z).im) 0 :=
      ((him 0 (mem_ball_self one_pos)).1.differentiableAt (by norm_num))
    have heq : f = fun z ↦ ((f z).re : ℂ) + ((f z).im : ℂ) * Complex.I := by
      ext z; exact (Complex.re_add_im (f z)).symm
    rw [heq]
    exact (ofRealCLM.differentiableAt.comp 0 hre1).add
      ((ofRealCLM.differentiableAt.comp 0 him1).mul (differentiableAt_const Complex.I))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hline : HasDerivAt (fun t : ℝ ↦ f (t • v)) (fderiv ℝ f 0 v) 0 := by
    have h0 : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • v) := by
      simpa only [zero_smul] using hf_diff.hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact h0.comp_hasDerivAt (0 : ℝ) hl
  have hlim_lhs : Tendsto (fun t : ℝ ↦ t⁻¹ * ‖f (t • v)‖) (𝓝[>] 0) (𝓝 ‖fderiv ℝ f 0 v‖) := by
    have hslope := hline.tendsto_slope_zero_right
    have hev : (fun t : ℝ ↦ ‖t⁻¹ • (f ((0 + t) • v) - f ((0 : ℝ) • v))‖) =ᶠ[𝓝[>] 0]
        fun t ↦ t⁻¹ * ‖f (t • v)‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [zero_add, zero_smul, hf0, sub_zero, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact (hslope.norm.congr' hev)
  have hlim_rhs : Tendsto (fun t : ℝ ↦ (4 / Real.pi) * (t⁻¹ * Real.arctan (t * ‖v‖))) (𝓝[>] 0)
      (𝓝 ((4 / Real.pi) * ‖v‖)) := by
    have harctan : HasDerivAt (fun t : ℝ ↦ Real.arctan (t * ‖v‖)) ‖v‖ 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ t * ‖v‖) ‖v‖ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const ‖v‖
      have hc := (Real.hasDerivAt_arctan (0 * ‖v‖)).comp 0 h0
      simpa [Function.comp_def] using hc
    have hslope := harctan.tendsto_slope_zero_right
    have hev : (fun t : ℝ ↦ t⁻¹ • (Real.arctan ((0 + t) * ‖v‖) - Real.arctan (0 * ‖v‖))) =ᶠ[𝓝[>] 0]
        fun t ↦ t⁻¹ * Real.arctan (t * ‖v‖) := by
      filter_upwards with t
      simp [smul_eq_mul]
    simpa using tendsto_const_nhds.mul (hslope.congr' hev)
  have hev_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * ‖f (t • v)‖ ≤ (4 / Real.pi) * (t⁻¹ * Real.arctan (t * ‖v‖)) := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hv0)] with t ht
    have ht_ball : t • v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le, ← lt_div_iff₀ hv0,
        one_div]
      exact ht.2
    have hbd := heinz_harmonic_schwarz_lemma hre him hmaps hf0 ht_ball
    rw [norm_smul, Real.norm_of_nonneg ht.1.le] at hbd
    nlinarith [mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr ht.1.le)]
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev_le

/-- Comparison witness: for `0 < r < 1`, `r < (4 / Real.pi) * Real.arctan r` when `r` is near `0`,
and `1 < 4 / Real.pi`, showing the harmonic Schwarz derivative bound `4 / π` is strictly looser
than the holomorphic Schwarz bound `1`. -/
theorem heinz_harmonic_schwarz_identity_comparison :
    (1 : ℝ) < 4 / Real.pi ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖(id : ℂ → ℂ) z‖ ≤ (4 / Real.pi) * Real.arctan ‖z‖ := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  refine ⟨(one_lt_div Real.pi_pos).mpr hpi, fun z hz ↦ ?_⟩
  have hre : HarmonicOnNhd (fun w : ℂ ↦ w.re) (ball 0 1) := fun w _ ↦
    (analyticAt_id.harmonicAt_re)
  have him : HarmonicOnNhd (fun w : ℂ ↦ w.im) (ball 0 1) := by
    intro w _
    have h := ((analyticAt_const (v := -Complex.I) (x := w)).mul
      (analyticAt_id (z := w))).harmonicAt_re
    convert h using 2
    simp
  exact heinz_harmonic_schwarz_lemma hre him (mapsTo_id _) rfl hz

end Complex
