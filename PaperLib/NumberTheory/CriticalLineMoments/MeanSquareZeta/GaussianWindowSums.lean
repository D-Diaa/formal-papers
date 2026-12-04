module

public import PaperLib.NumberTheory.CriticalLineMoments.OffDiagonalSum

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian Time-Smoothing Windows and Coarse Off-Diagonal Majorants

This module constructs the Gaussian-convolved indicator window `gaussianWindow A B G t` on `[A, B]`
with transition scale `G > 0` and establishes the coarse first- and second-order frequency-weighted
majorant sums over `1 ≤ m < n` needed to control integration-by-parts boundary, derivative, and
tail errors in the smoothed second moment:

1. **Gaussian window calculus and tail estimates**:
   defines `gaussianWindow A B G t = (√π)⁻¹ * ∫ u in ((t - B) / G)..((t - A) / G), exp (-(u ^ 2))`,
   proves `0 ≤ gaussianWindow A B G t ≤ 1`, computes its exact derivative as a difference of two
   Gaussians centered at `A` and `B` with `L¹` norm at most `2`, and proves `√2 * exp (-L₀ ^ 2 / 2)`
   exterior decay and interior `1 - √2 * exp (-L₀ ^ 2 / 2)` plateau lower bounds.
2. **Coarse first- and second-order off-diagonal majorant sums**:
   bounds both `∑_{p.1 < p.2} (mn) ^ (-1/2) * ω⁻¹ * min(1, (X / mn) ^ 2) ≪ X ^ (1/2) * log X` and
   `X⁻¹ * ∑_{p.1 < p.2} (mn) ^ (-1/2) * ω⁻² * min(1, (X / mn) ^ 2) ≪ log X` uniformly across finite
   boxes `range B ×ˢ range B` for `X ≥ 10`.

## Main declarations

- `RiemannZeta.gaussianWindow`, `RiemannZeta.gaussianWindowDeriv`: Gaussian-smoothed indicator
  window and its explicit two-Gaussian derivative.
- `RiemannZeta.gaussianWindow_nonneg`, `RiemannZeta.gaussianWindow_le_one`,
  `RiemannZeta.hasDerivAt_gaussianWindow`, `RiemannZeta.integral_abs_gaussianWindowDeriv_le`:
  positivity, unit upper bound, derivative formula, and `L¹` variation bound.
- `RiemannZeta.gaussianWindow_le_of_dist_ge`, `RiemannZeta.one_sub_le_gaussianWindow`: exterior
  Gaussian tail upper bound and interior plateau lower bound.
- `RiemannZeta.exists_coarse_offDiag_sum_bounds`: uniform first-order (`ω⁻¹`) and second-order
  (`ω⁻²`) off-diagonal majorant bounds on `X ≥ 10`.
-/

@[expose] public section

open Complex Filter MeasureTheory Real Set Topology

namespace RiemannZeta

/-! ### 1. Gaussian-Convolved Indicator Window and Tail Estimates -/

/-- Smooth Gaussian-convolved indicator window of `[A, B]` at transition scale `G`:
`gaussianWindow A B G t = (√π)⁻¹ * ∫ u in ((t - B) / G)..((t - A) / G), exp (-(u ^ 2))`. -/
noncomputable def gaussianWindow (A B G t : ℝ) : ℝ :=
  (√Real.pi)⁻¹ * ∫ u in ((t - B) / G)..((t - A) / G), Real.exp (-(u ^ 2))

/-- Definitional expansion of `RiemannZeta.gaussianWindow`. -/
theorem gaussianWindow_def (A B G t : ℝ) :
    gaussianWindow A B G t =
      (√Real.pi)⁻¹ * ∫ u in ((t - B) / G)..((t - A) / G), Real.exp (-(u ^ 2)) :=
  rfl

/-- Explicit derivative `(√π * G)⁻¹ * (exp (-((t - A) ^ 2 / G ^ 2)) - exp (-((t - B) ^ 2 / G ^ 2)))`
of `t ↦ gaussianWindow A B G t`. -/
noncomputable def gaussianWindowDeriv (A B G t : ℝ) : ℝ :=
  (√Real.pi * G)⁻¹ *
    (Real.exp (-((t - A) ^ 2 / G ^ 2)) - Real.exp (-((t - B) ^ 2 / G ^ 2)))

/-- Definitional expansion of `RiemannZeta.gaussianWindowDeriv`. -/
theorem gaussianWindowDeriv_def (A B G t : ℝ) :
    gaussianWindowDeriv A B G t =
      (√Real.pi * G)⁻¹ *
        (Real.exp (-((t - A) ^ 2 / G ^ 2)) - Real.exp (-((t - B) ^ 2 / G ^ 2))) :=
  rfl

private lemma integrable_exp_neg_sq_unit :
    Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2))) volume := by
  have h := integrable_exp_neg_mul_sq one_pos
  exact h.congr (Eventually.of_forall fun u ↦ by simp)

private lemma integral_exp_neg_sq_unit :
    (∫ u : ℝ, Real.exp (-(u ^ 2))) = √Real.pi := by
  have h := integral_gaussian (1 : ℝ)
  have hcongr : (∫ u : ℝ, Real.exp (-(u ^ 2))) = ∫ u : ℝ, Real.exp (-1 * u ^ 2) :=
    integral_congr_ae (Eventually.of_forall fun u ↦ by simp)
  rw [hcongr, h, div_one]

/-- Nonnegativity `0 ≤ gaussianWindow A B G t` when `A ≤ B` and `0 < G`. -/
theorem gaussianWindow_nonneg {A B G : ℝ} (hAB : A ≤ B) (hG : 0 < G) (t : ℝ) :
    0 ≤ gaussianWindow A B G t := by
  rw [gaussianWindow_def]
  have hle : (t - B) / G ≤ (t - A) / G :=
    div_le_div_of_nonneg_right (by linarith) hG.le
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hle fun _ _ ↦ (Real.exp_pos _).le)

/-- Upper bound `gaussianWindow A B G t ≤ 1` when `A ≤ B` and `0 < G`. -/
theorem gaussianWindow_le_one {A B G : ℝ} (hAB : A ≤ B) (hG : 0 < G) (t : ℝ) :
    gaussianWindow A B G t ≤ 1 := by
  rw [gaussianWindow_def]
  have hle : (t - B) / G ≤ (t - A) / G :=
    div_le_div_of_nonneg_right (by linarith) hG.le
  have hint_le : (∫ u in ((t - B) / G)..((t - A) / G), Real.exp (-(u ^ 2))) ≤ √Real.pi := by
    rw [intervalIntegral.integral_of_le hle, ← integral_exp_neg_sq_unit]
    exact setIntegral_le_integral integrable_exp_neg_sq_unit
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hsqrt_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  calc (√Real.pi)⁻¹ * ∫ u in ((t - B) / G)..((t - A) / G), Real.exp (-(u ^ 2))
      ≤ (√Real.pi)⁻¹ * √Real.pi := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 1 := inv_mul_cancel₀ hsqrt_pos.ne'

/-- Derivative formula `HasDerivAt (gaussianWindow A B G) (gaussianWindowDeriv A B G t) t` for
`G > 0`. -/
theorem hasDerivAt_gaussianWindow (A B : ℝ) {G : ℝ} (_hG : 0 < G) (t : ℝ) :
    HasDerivAt (gaussianWindow A B G) (gaussianWindowDeriv A B G t) t := by
  let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2))
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-(u ^ 2))) := by fun_prop
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (Real.exp (-(x ^ 2))) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  have hd_a : HasDerivAt (fun s : ℝ ↦ (s - A) / G) G⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const A).mul_const G⁻¹
  have hd_b : HasDerivAt (fun s : ℝ ↦ (s - B) / G) G⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const B).mul_const G⁻¹
  have hd_diff := ((hF_deriv ((t - A) / G)).comp t hd_a).sub
    ((hF_deriv ((t - B) / G)).comp t hd_b)
  have hd_all := hd_diff.const_mul (√Real.pi)⁻¹
  have heq : (fun s : ℝ ↦ (√Real.pi)⁻¹ * (F ((s - A) / G) - F ((s - B) / G))) =
      gaussianWindow A B G := by
    ext s
    rw [gaussianWindow_def]
    congr 1
    dsimp only [F]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 ((s - B) / G))
      (hcont.intervalIntegrable ((s - B) / G) ((s - A) / G))
    linarith
  have hev_all : gaussianWindow A B G =ᶠ[𝓝 t]
      fun y : ℝ ↦ (√Real.pi)⁻¹ *
        ((F ∘ fun s ↦ (s - A) / G) - (F ∘ fun s ↦ (s - B) / G)) y :=
    Eventually.of_forall fun s ↦ (congrFun heq s).symm
  refine (hd_all.congr_of_eventuallyEq hev_all).congr_deriv ?_
  rw [gaussianWindowDeriv_def, div_pow, div_pow, mul_inv]
  ring

/-- `L¹` variation bound `∫ t in a..b, |gaussianWindowDeriv A B G t| ≤ 2` for any `a ≤ b` and
`G > 0`. -/
theorem integral_abs_gaussianWindowDeriv_le (A B : ℝ) {G a b : ℝ} (hG : 0 < G) (hab : a ≤ b) :
    (∫ t in a..b, |gaussianWindowDeriv A B G t|) ≤ 2 := by
  have single_le : ∀ t₀ : ℝ,
      (∫ t in a..b, (√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2))) ≤ 1 := by
    intro t₀
    have hcont_t : Continuous
        (fun t : ℝ ↦ (√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2))) := by fun_prop
    have hint_full : Integrable
        (fun t : ℝ ↦ (√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2))) volume := by
      have hbase := integrable_exp_neg_mul_sq (b := G ^ (-2 : ℤ))
        (zpow_pos hG (-2 : ℤ))
      have hshift := hbase.comp_sub_right t₀
      exact (hshift.const_mul (√Real.pi * G)⁻¹).congr (Eventually.of_forall fun t ↦ by
        dsimp only [Function.comp_apply]
        rw [zpow_neg, zpow_two, div_eq_mul_inv]
        ring_nf)
    have hval_full : (∫ t : ℝ, (√Real.pi * G)⁻¹ * Real.exp (-((t - t₀) ^ 2 / G ^ 2))) = 1 := by
      rw [integral_const_mul]
      have htr := integral_sub_right_eq_self (μ := volume)
        (fun s : ℝ ↦ Real.exp (-(s ^ 2 / G ^ 2))) t₀
      rw [htr]
      have hcongr : (∫ s : ℝ, Real.exp (-(s ^ 2 / G ^ 2))) =
          ∫ s : ℝ, Real.exp (-(G ^ 2)⁻¹ * s ^ 2) :=
        integral_congr_ae (Eventually.of_forall fun s ↦ congrArg Real.exp (by ring))
      rw [hcongr, integral_gaussian (G ^ 2)⁻¹, div_inv_eq_mul,
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hG.le]
      have hne : √Real.pi * G ≠ 0 := by positivity
      exact inv_mul_cancel₀ hne
    rw [intervalIntegral.integral_of_le hab, ← hval_full]
    exact setIntegral_le_integral hint_full (Eventually.of_forall fun _ ↦ by positivity)
  have hcont_abs : Continuous (fun t : ℝ ↦ |gaussianWindowDeriv A B G t|) := by
    have hfun : (fun t : ℝ ↦ gaussianWindowDeriv A B G t) = fun t : ℝ ↦
        (√Real.pi * G)⁻¹ *
          (Real.exp (-((t - A) ^ 2 / G ^ 2)) - Real.exp (-((t - B) ^ 2 / G ^ 2))) :=
      funext (gaussianWindowDeriv_def A B G)
    rw [show (fun t : ℝ ↦ |gaussianWindowDeriv A B G t|) =
      fun t : ℝ ↦ |(fun s ↦ gaussianWindowDeriv A B G s) t| from rfl, hfun]
    fun_prop
  have hcont_sum : Continuous (fun t : ℝ ↦
      (√Real.pi * G)⁻¹ * Real.exp (-((t - A) ^ 2 / G ^ 2)) +
        (√Real.pi * G)⁻¹ * Real.exp (-((t - B) ^ 2 / G ^ 2))) := by fun_prop
  have hpt : ∀ t : ℝ, |gaussianWindowDeriv A B G t| ≤
      (√Real.pi * G)⁻¹ * Real.exp (-((t - A) ^ 2 / G ^ 2)) +
        (√Real.pi * G)⁻¹ * Real.exp (-((t - B) ^ 2 / G ^ 2)) := by
    intro t
    rw [gaussianWindowDeriv_def, abs_mul, abs_of_pos (by positivity)]
    have h := abs_sub_le (Real.exp (-((t - A) ^ 2 / G ^ 2))) 0
      (Real.exp (-((t - B) ^ 2 / G ^ 2)))
    rw [sub_zero, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)] at h
    have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (√Real.pi * G)⁻¹)
    linarith
  have hmono := intervalIntegral.integral_mono hab
    (hcont_abs.intervalIntegrable (μ := volume) a b)
    (hcont_sum.intervalIntegrable (μ := volume) a b) hpt
  have hint_A : IntervalIntegrable
      (fun t : ℝ ↦ (√Real.pi * G)⁻¹ * Real.exp (-((t - A) ^ 2 / G ^ 2))) volume a b := by
    exact (by fun_prop : Continuous _).intervalIntegrable a b
  have hint_B : IntervalIntegrable
      (fun t : ℝ ↦ (√Real.pi * G)⁻¹ * Real.exp (-((t - B) ^ 2 / G ^ 2))) volume a b := by
    exact (by fun_prop : Continuous _).intervalIntegrable a b
  rw [intervalIntegral.integral_add hint_A hint_B] at hmono
  linarith [single_le A, single_le B]

private lemma setIntegral_exp_neg_sq_abs_ge_le {L₀ : ℝ} (hL₀ : 0 ≤ L₀) :
    (∫ u in {u : ℝ | L₀ ≤ |u|}, Real.exp (-(u ^ 2))) ≤
      √(2 * Real.pi) * Real.exp (-(L₀ ^ 2 / 2)) := by
  have hmeas : MeasurableSet {u : ℝ | L₀ ≤ |u|} :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  have hdom : Integrable
      (fun u : ℝ ↦ Real.exp (-(L₀ ^ 2 / 2)) * Real.exp (-(1 / 2) * u ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hpt : ∀ u ∈ {u : ℝ | L₀ ≤ |u|},
      Real.exp (-(u ^ 2)) ≤ Real.exp (-(L₀ ^ 2 / 2)) * Real.exp (-(1 / 2) * u ^ 2) := by
    intro u hu
    have hu_ge : L₀ ≤ |u| := hu
    have hsq : L₀ ^ 2 ≤ u ^ 2 := by
      have h := pow_le_pow_left₀ hL₀ hu_ge 2
      rwa [sq_abs] at h
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h1 := setIntegral_mono_on integrable_exp_neg_sq_unit.integrableOn hdom.integrableOn
    hmeas hpt
  have h2 := setIntegral_le_integral (s := {u : ℝ | L₀ ≤ |u|}) hdom
    (Eventually.of_forall fun _ ↦ by positivity)
  conv_rhs at h2 =>
    rw [integral_const_mul, integral_gaussian (1 / 2 : ℝ),
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  linarith

/-- Exterior Gaussian tail bound: if `t ≤ A - G * L₀` or `B + G * L₀ ≤ t` (`A ≤ B`, `G > 0`,
`L₀ ≥ 0`), then `gaussianWindow A B G t ≤ √2 * exp (-(L₀ ^ 2 / 2))`. -/
theorem gaussianWindow_le_of_dist_ge {A B G L₀ t : ℝ} (hAB : A ≤ B) (hG : 0 < G) (hL₀ : 0 ≤ L₀)
    (ht : t ≤ A - G * L₀ ∨ B + G * L₀ ≤ t) :
    gaussianWindow A B G t ≤ √2 * Real.exp (-(L₀ ^ 2 / 2)) := by
  rw [gaussianWindow_def]
  have hle : (t - B) / G ≤ (t - A) / G :=
    div_le_div_of_nonneg_right (by linarith) hG.le
  have hsub : Set.Ioc ((t - B) / G) ((t - A) / G) ⊆ {u : ℝ | L₀ ≤ |u|} := by
    intro u hu
    change L₀ ≤ |u|
    rcases ht with ht_lo | ht_hi
    · have hu_hi : u ≤ -L₀ := by
        calc u ≤ (t - A) / G := hu.2
          _ ≤ (-G * L₀) / G := div_le_div_of_nonneg_right (by linarith) hG.le
          _ = -L₀ := by field_simp [hG.ne']
      linarith [neg_le_abs u]
    · have hu_lo : L₀ ≤ u := by
        calc L₀ = (G * L₀) / G := by field_simp [hG.ne']
          _ ≤ (t - B) / G := div_le_div_of_nonneg_right (by linarith) hG.le
          _ ≤ u := hu.1.le
      exact hu_lo.trans (le_abs_self u)
  have hint_le : (∫ u in ((t - B) / G)..((t - A) / G), Real.exp (-(u ^ 2))) ≤
      √(2 * Real.pi) * Real.exp (-(L₀ ^ 2 / 2)) := by
    rw [intervalIntegral.integral_of_le hle]
    have h1 := setIntegral_mono_set integrable_exp_neg_sq_unit.integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (ae_of_all _ hsub)
    exact h1.trans (setIntegral_exp_neg_sq_abs_ge_le hL₀)
  calc (√Real.pi)⁻¹ * ∫ u in ((t - B) / G)..((t - A) / G), Real.exp (-(u ^ 2))
      ≤ (√Real.pi)⁻¹ * (√(2 * Real.pi) * Real.exp (-(L₀ ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = √2 * Real.exp (-(L₀ ^ 2 / 2)) := by
        rw [Real.sqrt_mul zero_le_two]
        have hsq_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        field_simp [hsq_ne]

/-- Interior plateau lower bound: if `A + G * L₀ ≤ t` and `t ≤ B - G * L₀` (`G > 0`, `L₀ ≥ 0`),
then `1 - √2 * exp (-(L₀ ^ 2 / 2)) ≤ gaussianWindow A B G t`. -/
theorem one_sub_le_gaussianWindow {A B G L₀ t : ℝ} (hG : 0 < G) (hL₀ : 0 ≤ L₀)
    (ht_lo : A + G * L₀ ≤ t) (ht_hi : t ≤ B - G * L₀) :
    1 - √2 * Real.exp (-(L₀ ^ 2 / 2)) ≤ gaussianWindow A B G t := by
  rw [gaussianWindow_def]
  have ha_le : (t - B) / G ≤ -L₀ := by
    calc (t - B) / G ≤ (-G * L₀) / G := div_le_div_of_nonneg_right (by linarith) hG.le
      _ = -L₀ := by field_simp [hG.ne']
  have hb_ge : L₀ ≤ (t - A) / G := by
    calc L₀ = (G * L₀) / G := by field_simp [hG.ne']
      _ ≤ (t - A) / G := div_le_div_of_nonneg_right (by linarith) hG.le
  have hle : (t - B) / G ≤ (t - A) / G := by linarith
  have hcompl_sub : (Set.Ioc ((t - B) / G) ((t - A) / G))ᶜ ⊆ {u : ℝ | L₀ ≤ |u|} := by
    intro u hu
    rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    change L₀ ≤ |u|
    rcases hu with h1 | h2
    · have hu_le : u ≤ -L₀ := h1.trans ha_le
      linarith [neg_le_abs u]
    · exact (hb_ge.trans h2.le).trans (le_abs_self u)
  have hpart := integral_add_compl (s := Set.Ioc ((t - B) / G) ((t - A) / G))
    measurableSet_Ioc integrable_exp_neg_sq_unit
  rw [integral_exp_neg_sq_unit] at hpart
  have hcompl_le : (∫ u in (Set.Ioc ((t - B) / G) ((t - A) / G))ᶜ, Real.exp (-(u ^ 2))) ≤
      √(2 * Real.pi) * Real.exp (-(L₀ ^ 2 / 2)) :=
    (setIntegral_mono_set integrable_exp_neg_sq_unit.integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (ae_of_all _ hcompl_sub)).trans
      (setIntegral_exp_neg_sq_abs_ge_le hL₀)
  have hint_ge : √Real.pi - √(2 * Real.pi) * Real.exp (-(L₀ ^ 2 / 2)) ≤
      ∫ u in ((t - B) / G)..((t - A) / G), Real.exp (-(u ^ 2)) := by
    rw [intervalIntegral.integral_of_le hle]
    linarith
  have hsq_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc 1 - √2 * Real.exp (-(L₀ ^ 2 / 2))
      = (√Real.pi)⁻¹ * (√Real.pi - √(2 * Real.pi) * Real.exp (-(L₀ ^ 2 / 2))) := by
          rw [Real.sqrt_mul zero_le_two]
          field_simp [hsq_ne]
    _ ≤ (√Real.pi)⁻¹ * ∫ u in ((t - B) / G)..((t - A) / G), Real.exp (-(u ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_ge (by positivity)

/-! ### 2. Coarse First- and Second-Order Off-Diagonal Majorant Sums -/

private lemma sum_range_inv_succ_le_aux (N : ℕ) :
    (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) ≤ 1 + Real.log (max (N : ℝ) 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
      have hk_pos_r : (0 : ℝ) < k := by linarith
      have hmax_k : max (k : ℝ) 1 = (k : ℝ) := max_eq_left hk1
      have hmax_succ : max ((k + 1 : ℕ) : ℝ) 1 = (k : ℝ) + 1 := by
        push_cast
        exact max_eq_left (by linarith)
      rw [hmax_k] at ih
      rw [hmax_succ]
      have hstep : ((k : ℝ) + 1)⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        have h1 := Real.one_sub_inv_le_log_of_pos
          (div_pos (by positivity : (0 : ℝ) < k + 1) hk_pos_r)
        rw [inv_div, Real.log_div (by positivity) hk_pos_r.ne'] at h1
        have hsub : 1 - (k : ℝ) / ((k : ℝ) + 1) = ((k : ℝ) + 1)⁻¹ := by
          field_simp
          ring
        linarith
      linarith

private lemma sum_range_rpow_neg_half_le_aux (N : ℕ) :
    (∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hstep : ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 2 * (√((k : ℝ) + 1) - √(k : ℝ)) := by
      have hrw : ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = (√((k : ℝ) + 1))⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
      rw [hrw]
      have hdiff : (√((k : ℝ) + 1) - √(k : ℝ)) * (√((k : ℝ) + 1) + √(k : ℝ)) = 1 := by
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 1), Real.sq_sqrt hk_nn]
      have hsum_le : √((k : ℝ) + 1) + √(k : ℝ) ≤ 2 * √((k : ℝ) + 1) := by
        linarith [Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ k + 1)]
      have hpos : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith [Real.sqrt_nonneg k]
    linarith

private lemma sum_range_ite_ge_rpow_neg_le_aux {p : ℝ} (hp : 1 < p) {K : ℕ} (hK : 1 ≤ K) (B : ℕ) :
    (∑ k ∈ Finset.range B, if K ≤ k then ((k : ℝ) + 1) ^ (-p) else 0) ≤
      (1 / (p - 1)) * (K : ℝ) ^ (1 - p) := by
  have htail_add : (∑ j ∈ Finset.range B, ((K + 1 + j : ℕ) : ℝ) ^ (-p)) ≤
      (1 / (p - 1)) * (K : ℝ) ^ (1 - p) := by
    have hterm_le : ∀ j < B,
        ((K + 1 + j : ℕ) : ℝ) ^ (-p) ≤
          ∫ x in ((K + j : ℕ) : ℝ)..((K + (j + 1) : ℕ) : ℝ), x ^ (-p) := by
      intro j _
      have hab : ((K + j : ℕ) : ℝ) ≤ ((K + (j + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      have hconst : ((K + 1 + j : ℕ) : ℝ) ^ (-p) =
          ∫ _ in ((K + j : ℕ) : ℝ)..((K + (j + 1) : ℕ) : ℝ), ((K + 1 + j : ℕ) : ℝ) ^ (-p) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have h1 : ((K + (j + 1) : ℕ) : ℝ) - ((K + j : ℕ) : ℝ) = 1 := by
          push_cast
          ring
        rw [h1, one_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const ?_ fun x hx ↦ ?_
      · refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_).intervalIntegrable
        rw [Set.uIcc_of_le hab] at hx
        have hKj_pos : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + j)
        simp only [id_eq]
        exact ne_of_gt (by linarith [hx.1])
      · have hx_pos : 0 < x := by
          have hKj_pos : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + j)
          linarith [hx.1]
        have hx_le : x ≤ ((K + 1 + j : ℕ) : ℝ) := by
          have heq : K + 1 + j = K + (j + 1) := by omega
          rw [heq]
          exact hx.2
        exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le (by linarith)
    have hsum_int : (∑ j ∈ Finset.range B,
        ∫ x in ((K + j : ℕ) : ℝ)..((K + (j + 1) : ℕ) : ℝ), x ^ (-p)) =
        ∫ x in (K : ℝ)..((K + B : ℕ) : ℝ), x ^ (-p) := by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun j : ℕ ↦ ((K + j : ℕ) : ℝ)) (n := B) (f := fun x : ℝ ↦ x ^ (-p)) (μ := volume)
        fun j _ ↦ by
          refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_).intervalIntegrable
          rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ _)] at hx
          have hKj_pos : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + j)
          simp only [id_eq]
          exact ne_of_gt (by linarith [hx.1])
      simpa using hadj
    have heval : (∫ x in (K : ℝ)..((K + B : ℕ) : ℝ), x ^ (-p)) ≤
        (1 / (p - 1)) * (K : ℝ) ^ (1 - p) := by
      rw [integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_right K B)] at h0
        have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        linarith [h0.1]⟩)]
      have h1p : -p + 1 = 1 - p := by ring
      rw [h1p]
      have hKB_nn : 0 ≤ (((K + B : ℕ) : ℝ)) ^ (1 - p) := by positivity
      rw [div_eq_mul_inv, show (1 - p)⁻¹ = -(1 / (p - 1)) by rw [← neg_sub p 1, inv_neg, one_div]]
      nlinarith [one_div_pos.mpr (sub_pos.mpr hp)]
    exact (Finset.sum_le_sum fun j hj ↦ hterm_le j (Finset.mem_range.mp hj)).trans
      (hsum_int.trans_le heval)
  rw [← Finset.sum_filter]
  have hsub : (Finset.range B).filter (K ≤ ·) ⊆ (Finset.range B).image (K + ·) := by
    intro k hk
    obtain ⟨hkB, hKk⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_range] at hkB
    exact Finset.mem_image.mpr ⟨k - K, Finset.mem_range.mpr (by omega), by omega⟩
  have himg : (∑ k ∈ (Finset.range B).image (K + ·), ((k : ℝ) + 1) ^ (-p)) =
      ∑ j ∈ Finset.range B, ((K + 1 + j : ℕ) : ℝ) ^ (-p) := by
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : ((K + j : ℕ) : ℝ) + 1 = ((K + 1 + j : ℕ) : ℝ) := by
      push_cast
      ring
    rw [heq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (himg.trans_le htail_add)

private lemma pos_and_one_le_log_of_ge_ten {X : ℝ} (hX : 10 ≤ X) :
    0 < X ∧ 1 ≤ Real.log X := by
  refine ⟨by linarith, ?_⟩
  have he : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) he

private lemma sum_far_inv_omega_le {X : ℝ} (hX : 10 ≤ X) (B : ℕ) :
    (∑ m ∈ Finset.range B, ∑ n ∈ Finset.range B,
      if 2 * (m + 1) ≤ n + 1 then
        (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          min 1 ((X / (((m : ℝ) + 1) * ((n : ℝ) + 1))) ^ 2) /
          Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
      else 0) ≤
    (16 / Real.log 2) * (X ^ (1 / 2 : ℝ) * Real.log X) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hX_pos, hlogX_ge1⟩ := pos_and_one_le_log_of_ge_ten hX
  have hinner : ∀ m : ℕ,
      (∑ n ∈ Finset.range B,
        if 2 * (m + 1) ≤ n + 1 then
          (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((X / (((m : ℝ) + 1) * ((n : ℝ) + 1))) ^ 2) /
            Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
        else 0) ≤
      (1 / Real.log 2) *
        ((if m < ⌊X⌋₊ then 2 * X ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) +
          (if m ≤ ⌊√X⌋₊ then 4 * X ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹
            else 4 * X ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ))) := by
    intro m
    set M : ℝ := (m : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    let N_cut : ℕ := ⌊X / M⌋₊
    have hpt_n : ∀ n ∈ Finset.range B,
        (if 2 * (m + 1) ≤ n + 1 then
          (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((X / (M * ((n : ℝ) + 1))) ^ 2) /
            Real.log (((n : ℝ) + 1) / M)
        else 0) ≤
        (1 / Real.log 2) *
          ((if n < N_cut then M ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) else 0) +
            (if max (2 * m + 1) N_cut ≤ n then
              X ^ 2 * M ^ (-(5 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) else 0)) := by
      intro n _
      split_ifs with hfar hlt hge hge2
      · exfalso
        exact not_le_of_gt hlt ((le_max_right _ _).trans hge)
      · have hlog_ge : Real.log 2 ≤ Real.log (((n : ℝ) + 1) / M) :=
          Real.log_le_log two_pos ((le_div_iff₀ hM_pos).mpr (by
            dsimp only [M]
            exact_mod_cast hfar))
        have hmin1 : min 1 ((X / (M * ((n : ℝ) + 1))) ^ 2) ≤ 1 := min_le_left _ _
        have hmul_rpow : (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) =
            M ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
          Real.mul_rpow hM_pos.le (by positivity)
        rw [add_zero, hmul_rpow, div_eq_mul_inv]
        calc M ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
              min 1 ((X / (M * ((n : ℝ) + 1))) ^ 2) *
              (Real.log (((n : ℝ) + 1) / M))⁻¹
            ≤ M ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * 1 * (Real.log 2)⁻¹ :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hmin1 (by positivity))
                (inv_anti₀ hlog2 hlog_ge)
                (inv_nonneg.mpr (hlog2.le.trans hlog_ge)) (by positivity)
          _ = (1 / Real.log 2) * (M ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by ring
      · have hlog_ge : Real.log 2 ≤ Real.log (((n : ℝ) + 1) / M) :=
          Real.log_le_log two_pos ((le_div_iff₀ hM_pos).mpr (by
            dsimp only [M]
            exact_mod_cast hfar))
        have hmin2 : min 1 ((X / (M * ((n : ℝ) + 1))) ^ 2) ≤ (X / (M * ((n : ℝ) + 1))) ^ 2 :=
          min_le_right _ _
        have halg : (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) * (X / (M * ((n : ℝ) + 1))) ^ 2 =
            X ^ 2 * M ^ (-(5 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [Real.mul_rpow hM_pos.le hn_pos.le,
            show M ^ (-(5 / 2 : ℝ)) = M ^ (-(1 / 2 : ℝ)) * (M ^ (2 : ℕ))⁻¹ by
              rw [← Real.rpow_natCast M 2, ← Real.rpow_neg hM_pos.le, ← Real.rpow_add hM_pos]
              norm_num,
            show ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) =
                ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (((n : ℝ) + 1) ^ (2 : ℕ))⁻¹ by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
              norm_num]
          field_simp [hM_pos.ne', hn_pos.ne']
        rw [zero_add, div_eq_mul_inv]
        calc (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
              min 1 ((X / (M * ((n : ℝ) + 1))) ^ 2) *
              (Real.log (((n : ℝ) + 1) / M))⁻¹
            ≤ ((M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) * (X / (M * ((n : ℝ) + 1))) ^ 2) *
                (Real.log 2)⁻¹ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hmin2 (by positivity))
                (inv_anti₀ hlog2 hlog_ge)
                (inv_nonneg.mpr (hlog2.le.trans hlog_ge)) (by positivity)
          _ = (1 / Real.log 2) *
                (X ^ 2 * M ^ (-(5 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
              rw [halg]
              ring
      · exfalso
        exact hge2 (max_le (by omega) (not_lt.mp hlt))
      · positivity
      · positivity
      · positivity
      · simp
    refine (Finset.sum_le_sum hpt_n).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · by_cases hmX : m < ⌊X⌋₊
      · simp only [hmX, ↓reduceIte]
        have hsub : (∑ n ∈ Finset.range B,
            if n < N_cut then M ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) else 0) ≤
            M ^ (-(1 / 2 : ℝ)) * ∑ n ∈ Finset.range N_cut, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
            fun _ _ _ ↦ by positivity
        have hN_le : √(N_cut : ℝ) ≤ X ^ (1 / 2 : ℝ) * M ^ (-(1 / 2 : ℝ)) := by
          have h1 : (N_cut : ℝ) ≤ X / M := Nat.floor_le (by positivity)
          calc √(N_cut : ℝ) ≤ √(X / M) := Real.sqrt_le_sqrt h1
            _ = X ^ (1 / 2 : ℝ) * M ^ (-(1 / 2 : ℝ)) := by
                rw [div_eq_mul_inv, Real.sqrt_mul hX_pos.le, Real.sqrt_eq_rpow,
                  Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hM_pos.le]
        calc (∑ n ∈ Finset.range B,
              if n < N_cut then M ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) else 0)
            ≤ M ^ (-(1 / 2 : ℝ)) * (2 * √(N_cut : ℝ)) :=
              hsub.trans (mul_le_mul_of_nonneg_left (sum_range_rpow_neg_half_le_aux N_cut)
                (by positivity))
          _ ≤ M ^ (-(1 / 2 : ℝ)) * (2 * (X ^ (1 / 2 : ℝ) * M ^ (-(1 / 2 : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_le zero_le_two)
                (by positivity)
          _ = 2 * X ^ (1 / 2 : ℝ) * (M ^ (-(1 / 2 : ℝ)) * M ^ (-(1 / 2 : ℝ))) := by ring
          _ = 2 * X ^ (1 / 2 : ℝ) * M⁻¹ := by
              rw [← Real.rpow_add hM_pos, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
                Real.rpow_neg_one]
      · simp only [hmX, ↓reduceIte]
        have hN0 : N_cut = 0 := by
          dsimp only [N_cut]
          refine Nat.floor_eq_zero.mpr (div_lt_one hM_pos |>.mpr ?_)
          have hge : ⌊X⌋₊ ≤ m := not_lt.mp hmX
          have h1 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
          have h2 : (⌊X⌋₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hge
          dsimp only [M]
          linarith
        simp [hN0]
    · set K_cut : ℕ := max (2 * m + 1) N_cut
      have hK_ge1 : 1 ≤ K_cut := le_trans (by omega) (le_max_left _ _)
      have hrew : (∑ n ∈ Finset.range B,
          if K_cut ≤ n then X ^ 2 * M ^ (-(5 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) else 0) =
          (X ^ 2 * M ^ (-(5 / 2 : ℝ))) *
            ∑ n ∈ Finset.range B, if K_cut ≤ n then ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        split_ifs
        · ring
        · ring
      rw [hrew]
      have htail := sum_range_ite_ge_rpow_neg_le_aux (by norm_num : (1 : ℝ) < 5 / 2) hK_ge1 B
      rw [show (1 : ℝ) / (5 / 2 - 1) = 2 / 3 by norm_num,
        show (1 : ℝ) - 5 / 2 = -(3 / 2) by norm_num] at htail
      by_cases hm_sq : m ≤ ⌊√X⌋₊
      · simp only [hm_sq, ↓reduceIte]
        have hK_lb : X / (2 * M) ≤ (K_cut : ℝ) := by
          rcases le_or_gt (1 : ℝ) (X / M) with h1 | h1
          · have hfl_pos : (1 : ℝ) ≤ (N_cut : ℝ) :=
              Nat.one_le_cast.mpr (Nat.floor_pos.mpr h1)
            have hlt_add : X / M < (N_cut : ℝ) + 1 := Nat.lt_floor_add_one (X / M)
            have hhalf : X / (2 * M) ≤ (N_cut : ℝ) := by
              rw [div_mul_eq_div_div_swap]
              linarith
            exact hhalf.trans (Nat.cast_le.mpr (le_max_right _ _))
          · have hhalf : X / (2 * M) ≤ 1 := by
              rw [div_mul_eq_div_div_swap]
              linarith
            exact hhalf.trans (Nat.one_le_cast.mpr hK_ge1)
        have hK_rpow : (K_cut : ℝ) ^ (-(3 / 2 : ℝ)) ≤
            (2 : ℝ) ^ (3 / 2 : ℝ) * X ^ (-(3 / 2 : ℝ)) * M ^ (3 / 2 : ℝ) := by
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) hK_lb (by norm_num)).trans_eq ?_
          rw [div_eq_mul_inv, Real.mul_rpow hX_pos.le (by positivity),
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
            Real.mul_rpow zero_le_two hM_pos.le]
          ring
        have h2_32 : (2 / 3 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
          have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            norm_num
          have hnn : 0 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
          nlinarith
        calc (X ^ 2 * M ^ (-(5 / 2 : ℝ))) *
              (∑ n ∈ Finset.range B, if K_cut ≤ n then ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) else 0)
            ≤ (X ^ 2 * M ^ (-(5 / 2 : ℝ))) *
                ((2 / 3) * ((2 : ℝ) ^ (3 / 2 : ℝ) * X ^ (-(3 / 2 : ℝ)) * M ^ (3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (htail.trans (mul_le_mul_of_nonneg_left hK_rpow (by norm_num))) (by positivity)
          _ = ((2 / 3) * (2 : ℝ) ^ (3 / 2 : ℝ)) *
                ((X ^ 2 * X ^ (-(3 / 2 : ℝ))) * (M ^ (-(5 / 2 : ℝ)) * M ^ (3 / 2 : ℝ))) := by ring
          _ = ((2 / 3) * (2 : ℝ) ^ (3 / 2 : ℝ)) * (X ^ (1 / 2 : ℝ) * M⁻¹) := by
              rw [← Real.rpow_two, ← Real.rpow_add hX_pos, ← Real.rpow_add hM_pos,
                show (2 : ℝ) + -(3 / 2) = 1 / 2 by norm_num,
                show -(5 / 2 : ℝ) + 3 / 2 = -1 by norm_num, Real.rpow_neg_one]
          _ ≤ 4 * X ^ (1 / 2 : ℝ) * M⁻¹ := by
              have hpos : 0 ≤ X ^ (1 / 2 : ℝ) * M⁻¹ := by positivity
              nlinarith
      · simp only [hm_sq, ↓reduceIte]
        have hK_lb : M ≤ (K_cut : ℝ) := by
          have h1 : 2 * m + 1 ≤ K_cut := le_max_left _ _
          have h2 : ((2 * m + 1 : ℕ) : ℝ) ≤ (K_cut : ℝ) := Nat.cast_le.mpr h1
          dsimp only [M]
          push_cast at h2
          linarith
        have hK_rpow : (K_cut : ℝ) ^ (-(3 / 2 : ℝ)) ≤ M ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hM_pos hK_lb (by norm_num)
        calc (X ^ 2 * M ^ (-(5 / 2 : ℝ))) *
              (∑ n ∈ Finset.range B, if K_cut ≤ n then ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) else 0)
            ≤ (X ^ 2 * M ^ (-(5 / 2 : ℝ))) * ((2 / 3) * M ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (htail.trans (mul_le_mul_of_nonneg_left hK_rpow (by norm_num))) (by positivity)
          _ = (2 / 3) * X ^ 2 * (M ^ (-(5 / 2 : ℝ)) * M ^ (-(3 / 2 : ℝ))) := by ring
          _ = (2 / 3) * X ^ 2 * M ^ (-4 : ℝ) := by
              rw [← Real.rpow_add hM_pos]
              norm_num
          _ ≤ 4 * X ^ 2 * M ^ (-4 : ℝ) := by
              have hpos : 0 ≤ X ^ 2 * M ^ (-4 : ℝ) := by positivity
              nlinarith
  refine (Finset.sum_le_sum fun m _ ↦ hinner m).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  -- Sum over `m`: `m < ⌊X⌋₊`, `m ≤ ⌊√X⌋₊`, and `m > ⌊√X⌋₊`
  have hs1 : (∑ m ∈ Finset.range B, if m < ⌊X⌋₊ then 2 * X ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) ≤
      4 * (X ^ (1 / 2 : ℝ) * Real.log X) := by
    have hsub : (∑ m ∈ Finset.range B,
        if m < ⌊X⌋₊ then 2 * X ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) ≤
        (2 * X ^ (1 / 2 : ℝ)) * ∑ m ∈ Finset.range ⌊X⌋₊, ((m : ℝ) + 1)⁻¹ := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2) fun _ _ _ ↦ by positivity
    have hlog_b : 1 + Real.log (max (⌊X⌋₊ : ℝ) 1) ≤ 2 * Real.log X := by
      have h1 : max (⌊X⌋₊ : ℝ) 1 ≤ X := max_le (Nat.floor_le hX_pos.le) (by linarith)
      linarith [Real.log_le_log (by positivity) h1]
    calc (∑ m ∈ Finset.range B, if m < ⌊X⌋₊ then 2 * X ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0)
        ≤ (2 * X ^ (1 / 2 : ℝ)) * (2 * Real.log X) :=
          hsub.trans (mul_le_mul_of_nonneg_left
            ((sum_range_inv_succ_le_aux ⌊X⌋₊).trans hlog_b) (by positivity))
      _ = 4 * (X ^ (1 / 2 : ℝ) * Real.log X) := by ring
  have hs2 : (∑ m ∈ Finset.range B,
      if m ≤ ⌊√X⌋₊ then 4 * X ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹
      else 4 * X ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ)) ≤
      12 * (X ^ (1 / 2 : ℝ) * Real.log X) := by
    let K_X : ℕ := ⌊√X⌋₊ + 1
    have hKX_ge1 : 1 ≤ K_X := Nat.succ_pos _
    have hsplit_ite : (∑ m ∈ Finset.range B,
        if m ≤ ⌊√X⌋₊ then 4 * X ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹
        else 4 * X ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ)) =
        (∑ m ∈ Finset.range B, if m < K_X then 4 * X ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) +
          (4 * X ^ 2) * ∑ m ∈ Finset.range B, if K_X ≤ m then ((m : ℝ) + 1) ^ (-4 : ℝ) else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m ≤ ⌊√X⌋₊
      · have hlt : m < K_X := Nat.lt_succ_of_le hm
        have hn : ¬ K_X ≤ m := not_le_of_gt hlt
        simp [hm, hlt, hn]
      · have hge : K_X ≤ m := Nat.succ_le_of_lt (not_le.mp hm)
        have hn : ¬ m < K_X := not_lt_of_ge hge
        simp [hm, hge, hn]
    rw [hsplit_ite]
    have ha : (∑ m ∈ Finset.range B,
        if m < K_X then 4 * X ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) ≤
        8 * (X ^ (1 / 2 : ℝ) * Real.log X) := by
      have hsub : (∑ m ∈ Finset.range B,
          if m < K_X then 4 * X ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) ≤
          (4 * X ^ (1 / 2 : ℝ)) * ∑ m ∈ Finset.range K_X, ((m : ℝ) + 1)⁻¹ := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2) fun _ _ _ ↦ by positivity
      have hKX_le : max (K_X : ℝ) 1 ≤ X := by
        have h1 : (⌊√X⌋₊ : ℝ) ≤ √X := Nat.floor_le (Real.sqrt_nonneg X)
        have h2 : √X + 1 ≤ X := by nlinarith [Real.sq_sqrt hX_pos.le, Real.sqrt_nonneg X]
        refine max_le ?_ (by linarith)
        dsimp only [K_X]
        push_cast
        linarith
      have hlog_b : 1 + Real.log (max (K_X : ℝ) 1) ≤ 2 * Real.log X := by
        linarith [Real.log_le_log (by positivity) hKX_le]
      calc (∑ m ∈ Finset.range B, if m < K_X then 4 * X ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0)
          ≤ (4 * X ^ (1 / 2 : ℝ)) * (2 * Real.log X) :=
            hsub.trans (mul_le_mul_of_nonneg_left
              ((sum_range_inv_succ_le_aux K_X).trans hlog_b) (by positivity))
        _ = 8 * (X ^ (1 / 2 : ℝ) * Real.log X) := by ring
    have hb : (4 * X ^ 2) *
        (∑ m ∈ Finset.range B, if K_X ≤ m then ((m : ℝ) + 1) ^ (-4 : ℝ) else 0) ≤
        4 * (X ^ (1 / 2 : ℝ) * Real.log X) := by
      have htail4 := sum_range_ite_ge_rpow_neg_le_aux (by norm_num : (1 : ℝ) < 4) hKX_ge1 B
      rw [show (1 : ℝ) / (4 - 1) = 1 / 3 by norm_num, show (1 : ℝ) - 4 = -3 by norm_num] at htail4
      have hKX_lb : X ^ (1 / 2 : ℝ) ≤ (K_X : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact_mod_cast (Nat.lt_floor_add_one √X).le
      have hKX_3 : (K_X : ℝ) ^ (-3 : ℝ) ≤ X ^ (-(3 / 2 : ℝ)) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) hKX_lb (by norm_num)).trans_eq ?_
        rw [← Real.rpow_mul hX_pos.le]
        norm_num
      have hX_alg : X ^ 2 * X ^ (-(3 / 2 : ℝ)) = X ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast X 2, ← Real.rpow_add hX_pos]
        norm_num
      calc (4 * X ^ 2) * (∑ m ∈ Finset.range B, if K_X ≤ m then ((m : ℝ) + 1) ^ (-4 : ℝ) else 0)
          ≤ (4 * X ^ 2) * ((1 / 3) * X ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (htail4.trans (mul_le_mul_of_nonneg_left hKX_3 (by norm_num))) (by positivity)
        _ = (4 / 3) * (X ^ 2 * X ^ (-(3 / 2 : ℝ))) := by ring
        _ = (4 / 3) * X ^ (1 / 2 : ℝ) := by rw [hX_alg]
        _ ≤ 4 * (X ^ (1 / 2 : ℝ) * Real.log X) := by
            have hpos : 0 ≤ X ^ (1 / 2 : ℝ) := by positivity
            nlinarith
    linarith
  calc (1 / Real.log 2) *
        ((∑ m ∈ Finset.range B,
            if m < ⌊X⌋₊ then 2 * X ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ else 0) +
          ∑ m ∈ Finset.range B,
            if m ≤ ⌊√X⌋₊ then 4 * X ^ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹
            else 4 * X ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ))
      ≤ (1 / Real.log 2) * (4 * (X ^ (1 / 2 : ℝ) * Real.log X) +
          12 * (X ^ (1 / 2 : ℝ) * Real.log X)) :=
        mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (by positivity)
    _ = (16 / Real.log 2) * (X ^ (1 / 2 : ℝ) * Real.log X) := by ring

private lemma sum_near_inv_omega_le {X : ℝ} (hX : 10 ≤ X) (B : ℕ) :
    (∑ m ∈ Finset.range B, ∑ n ∈ Finset.range B,
      if m < n ∧ n + 1 < 2 * (m + 1) then
        (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          min 1 ((X / (((m : ℝ) + 1) * ((n : ℝ) + 1))) ^ 2) /
          Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
      else 0) ≤
    12 * (X ^ (1 / 2 : ℝ) * Real.log X) := by
  obtain ⟨hX_pos, hlogX_ge1⟩ := pos_and_one_le_log_of_ge_ten hX
  let K_X : ℕ := ⌊√X⌋₊ + 1
  have hKX_ge1 : 1 ≤ K_X := Nat.succ_pos _
  have hinner : ∀ m : ℕ,
      (∑ n ∈ Finset.range B,
        if m < n ∧ n + 1 < 2 * (m + 1) then
          (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((X / (((m : ℝ) + 1) * ((n : ℝ) + 1))) ^ 2) /
            Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
        else 0) ≤
      (if m < K_X then 4 * Real.log X else 0) +
        (if K_X ≤ m then
          4 * X ^ 2 * Real.log X * ((m : ℝ) + 1) ^ (-4 : ℝ) +
            2 * X ^ (3 / 2 : ℝ) * ((m : ℝ) + 1) ^ (-3 : ℝ)
        else 0) := by
    intro m
    set M : ℝ := (m : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    have hpt_n : ∀ n ∈ Finset.range B,
        (if m < n ∧ n + 1 < 2 * (m + 1) then
          (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((X / (M * ((n : ℝ) + 1))) ^ 2) /
            Real.log (((n : ℝ) + 1) / M)
        else 0) ≤
        if m < n ∧ n + 1 < 2 * (m + 1) then
          2 * min 1 ((X / (M ^ 2)) ^ 2) * (((n - (m + 1) : ℕ) : ℝ) + 1)⁻¹
        else 0 := by
      intro n _
      split_ifs with hcond
      · obtain ⟨hmn, hlt2⟩ := hcond
        set r : ℕ := n - m
        have hr1 : 1 ≤ r := by
          dsimp only [r]
          omega
        have hr_eq : ((n - (m + 1) : ℕ) : ℝ) + 1 = (r : ℝ) := by
          dsimp only [r]
          exact_mod_cast (show (n - (m + 1)) + 1 = n - m by omega)
        rw [hr_eq]
        have hn_eq : (n : ℝ) + 1 = M + (r : ℝ) := by
          dsimp only [M, r]
          have h1 : (n : ℝ) = (m : ℝ) + ((n - m : ℕ) : ℝ) := by
            exact_mod_cast (Nat.add_sub_of_le hmn.le).symm
          linarith
        have hlog_lb : (r : ℝ) / (2 * M) ≤ Real.log (((n : ℝ) + 1) / M) := by
          have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hM_pos)
          rw [inv_div] at h1
          have hsub : 1 - M / ((n : ℝ) + 1) = (r : ℝ) / ((n : ℝ) + 1) := by
            rw [hn_eq]
            field_simp [(by positivity : M + (r : ℝ) ≠ 0)]
            ring
          rw [hsub] at h1
          have h2M : (n : ℝ) + 1 ≤ 2 * M := by
            dsimp only [M]
            exact_mod_cast hlt2.le
          exact (div_le_div_of_nonneg_left (Nat.cast_nonneg r) (by positivity) h2M).trans h1
        have hrpow_le : (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) ≤ M⁻¹ := by
          have h1 : M ^ 2 ≤ M * ((n : ℝ) + 1) := by
            rw [sq, hn_eq]
            nlinarith [Nat.cast_nonneg (α := ℝ) r]
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)).trans_eq ?_
          rw [← Real.rpow_two, ← Real.rpow_mul hM_pos.le,
            show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
        have hmin_le : min 1 ((X / (M * ((n : ℝ) + 1))) ^ 2) ≤ min 1 ((X / (M ^ 2)) ^ 2) := by
          refine min_le_min_left 1 (pow_le_pow_left₀ (by positivity) ?_ 2)
          refine div_le_div_of_nonneg_left hX_pos.le (by positivity) ?_
          rw [sq, hn_eq]
          nlinarith [Nat.cast_nonneg (α := ℝ) r]
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
        rw [div_eq_mul_inv]
        calc (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
              min 1 ((X / (M * ((n : ℝ) + 1))) ^ 2) *
              (Real.log (((n : ℝ) + 1) / M))⁻¹
            ≤ M⁻¹ * min 1 ((X / (M ^ 2)) ^ 2) * ((r : ℝ) / (2 * M))⁻¹ :=
              mul_le_mul (mul_le_mul hrpow_le hmin_le (by positivity) (by positivity))
                (inv_anti₀ (by positivity) hlog_lb)
                (inv_nonneg.mpr ((div_pos hr_pos (by positivity)).le.trans hlog_lb))
                (by positivity)
          _ = 2 * min 1 ((X / (M ^ 2)) ^ 2) * (r : ℝ)⁻¹ := by
              field_simp [hM_pos.ne', hr_pos.ne']
      · simp
    have hsum_r : (∑ n ∈ Finset.range B,
        if m < n ∧ n + 1 < 2 * (m + 1) then
          2 * min 1 ((X / (M ^ 2)) ^ 2) * (((n - (m + 1) : ℕ) : ℝ) + 1)⁻¹
        else 0) ≤
        2 * min 1 ((X / (M ^ 2)) ^ 2) * (1 + Real.log M) := by
      rw [← Finset.sum_filter]
      have himg_sub : (Finset.range B).filter (fun n ↦ m < n ∧ n + 1 < 2 * (m + 1)) ⊆
          (Finset.range (m + 1)).image ((m + 1) + ·) := by
        intro n hn
        obtain ⟨_, hmn, hlt2⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_image.mpr ⟨n - (m + 1), Finset.mem_range.mpr (by omega), by omega⟩
      have h1 : (∑ n ∈ (Finset.range B).filter (fun n ↦ m < n ∧ n + 1 < 2 * (m + 1)),
          2 * min 1 ((X / (M ^ 2)) ^ 2) * (((n - (m + 1) : ℕ) : ℝ) + 1)⁻¹) ≤
          ∑ n ∈ (Finset.range (m + 1)).image ((m + 1) + ·),
            2 * min 1 ((X / (M ^ 2)) ^ 2) * (((n - (m + 1) : ℕ) : ℝ) + 1)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
      rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by omega)] at h1
      have h2 : (∑ x ∈ Finset.range (m + 1),
          2 * min 1 ((X / (M ^ 2)) ^ 2) * ((((m + 1 + x) - (m + 1) : ℕ) : ℝ) + 1)⁻¹) =
          2 * min 1 ((X / (M ^ 2)) ^ 2) * ∑ x ∈ Finset.range (m + 1), ((x : ℝ) + 1)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Nat.add_sub_cancel_left]
      have hmax_M : max ((m + 1 : ℕ) : ℝ) 1 = M := by
        dsimp only [M]
        push_cast
        exact max_eq_left (by linarith)
      have hhar := sum_range_inv_succ_le_aux (m + 1)
      rw [hmax_M] at hhar
      exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left hhar (by positivity)))
    have hbase := (Finset.sum_le_sum hpt_n).trans hsum_r
    refine hbase.trans ?_
    by_cases hm : m < K_X
    · have hn : ¬ K_X ≤ m := not_le_of_gt hm
      simp only [hm, hn, ↓reduceIte, add_zero]
      have hM_le_X : M ≤ X := by
        have h1 : (m : ℝ) ≤ (⌊√X⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ hm)
        have h2 : (⌊√X⌋₊ : ℝ) ≤ √X := Nat.floor_le (Real.sqrt_nonneg X)
        have h3 : √X + 1 ≤ X := by nlinarith [Real.sq_sqrt hX_pos.le, Real.sqrt_nonneg X]
        dsimp only [M]
        linarith
      have hlogM : 1 + Real.log M ≤ 2 * Real.log X := by
        linarith [Real.log_le_log hM_pos hM_le_X]
      have hmin1 : min 1 ((X / (M ^ 2)) ^ 2) ≤ 1 := min_le_left _ _
      have hM_ge1 : (1 : ℝ) ≤ M := by
        dsimp only [M]
        linarith
      nlinarith [Real.log_nonneg hM_ge1]
    · have hge : K_X ≤ m := not_lt.mp hm
      simp only [hm, hge, ↓reduceIte, zero_add]
      have hmin_rpow : min 1 ((X / (M ^ 2)) ^ 2) ≤ X ^ 2 * M ^ (-4 : ℝ) := by
        refine (min_le_right _ _).trans_eq ?_
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hM_pos.le,
          Real.rpow_natCast]
        field_simp [hM_pos.ne']
      have hlogM_ub : 1 + Real.log M ≤ 2 * Real.log X + X ^ (-(1 / 2 : ℝ)) * M := by
        have hsqrt_pos : 0 < √X := Real.sqrt_pos.mpr hX_pos
        have hlog_eq : Real.log M = Real.log √X + Real.log (M / √X) := by
          rw [← Real.log_mul hsqrt_pos.ne' (div_pos hM_pos hsqrt_pos).ne',
            mul_div_cancel₀ _ hsqrt_pos.ne']
        have hlog_sq : Real.log √X = (1 / 2) * Real.log X := by
          rw [Real.log_sqrt hX_pos.le]
          ring
        have hlog_div : Real.log (M / √X) ≤ X ^ (-(1 / 2 : ℝ)) * M := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hM_pos hsqrt_pos)
          have h2 : M / √X = X ^ (-(1 / 2 : ℝ)) * M := by
            rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hX_pos.le, mul_comm]
          linarith
        linarith
      have hM_ge1 : (1 : ℝ) ≤ M := by
        dsimp only [M]
        linarith
      calc 2 * min 1 ((X / (M ^ 2)) ^ 2) * (1 + Real.log M)
          ≤ 2 * (X ^ 2 * M ^ (-4 : ℝ)) * (2 * Real.log X + X ^ (-(1 / 2 : ℝ)) * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmin_rpow zero_le_two) hlogM_ub
              (by linarith [Real.log_nonneg hM_ge1]) (by positivity)
        _ = 4 * X ^ 2 * Real.log X * M ^ (-4 : ℝ) +
              2 * (X ^ 2 * X ^ (-(1 / 2 : ℝ))) * (M ^ (1 : ℝ) * M ^ (-4 : ℝ)) := by
            rw [Real.rpow_one]
            ring
        _ = 4 * X ^ 2 * Real.log X * M ^ (-4 : ℝ) +
              2 * X ^ (3 / 2 : ℝ) * M ^ (-3 : ℝ) := by
            rw [← Real.rpow_natCast X 2, ← Real.rpow_add hX_pos, ← Real.rpow_add hM_pos]
            norm_num
  refine (Finset.sum_le_sum fun m _ ↦ hinner m).trans ?_
  rw [Finset.sum_add_distrib]
  have hp1 : (∑ m ∈ Finset.range B, if m < K_X then 4 * Real.log X else 0) ≤
      8 * (X ^ (1 / 2 : ℝ) * Real.log X) := by
    have hsub : (∑ m ∈ Finset.range B, if m < K_X then 4 * Real.log X else 0) ≤
        ∑ _ ∈ Finset.range K_X, 4 * Real.log X := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2) fun _ _ _ ↦ by positivity
    refine hsub.trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hKX_le : (K_X : ℝ) ≤ 2 * X ^ (1 / 2 : ℝ) := by
      have h1 : (⌊√X⌋₊ : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Nat.floor_le (Real.sqrt_nonneg X)
      have h2 : (1 : ℝ) ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      dsimp only [K_X]
      push_cast
      linarith
    calc (K_X : ℝ) * (4 * Real.log X)
        ≤ (2 * X ^ (1 / 2 : ℝ)) * (4 * Real.log X) :=
          mul_le_mul_of_nonneg_right hKX_le (by positivity)
      _ = 8 * (X ^ (1 / 2 : ℝ) * Real.log X) := by ring
  have hp2 : (∑ m ∈ Finset.range B,
      if K_X ≤ m then
        4 * X ^ 2 * Real.log X * ((m : ℝ) + 1) ^ (-4 : ℝ) +
          2 * X ^ (3 / 2 : ℝ) * ((m : ℝ) + 1) ^ (-3 : ℝ)
      else 0) ≤
      4 * (X ^ (1 / 2 : ℝ) * Real.log X) := by
    have hrew : (∑ m ∈ Finset.range B,
        if K_X ≤ m then
          4 * X ^ 2 * Real.log X * ((m : ℝ) + 1) ^ (-4 : ℝ) +
            2 * X ^ (3 / 2 : ℝ) * ((m : ℝ) + 1) ^ (-3 : ℝ)
        else 0) =
        (4 * X ^ 2 * Real.log X) *
          (∑ m ∈ Finset.range B, if K_X ≤ m then ((m : ℝ) + 1) ^ (-4 : ℝ) else 0) +
        (2 * X ^ (3 / 2 : ℝ)) *
          (∑ m ∈ Finset.range B, if K_X ≤ m then ((m : ℝ) + 1) ^ (-3 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs
      · ring
      · ring
    rw [hrew]
    have hKX_lb : X ^ (1 / 2 : ℝ) ≤ (K_X : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact_mod_cast (Nat.lt_floor_add_one √X).le
    have htail4 := sum_range_ite_ge_rpow_neg_le_aux (by norm_num : (1 : ℝ) < 4) hKX_ge1 B
    rw [show (1 : ℝ) / (4 - 1) = 1 / 3 by norm_num, show (1 : ℝ) - 4 = -3 by norm_num] at htail4
    have hKX_3 : (K_X : ℝ) ^ (-3 : ℝ) ≤ X ^ (-(3 / 2 : ℝ)) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hKX_lb (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hX_pos.le]
      norm_num
    have htail3 := sum_range_ite_ge_rpow_neg_le_aux (by norm_num : (1 : ℝ) < 3) hKX_ge1 B
    rw [show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num, show (1 : ℝ) - 3 = -2 by norm_num] at htail3
    have hKX_2 : (K_X : ℝ) ^ (-2 : ℝ) ≤ X ^ (-1 : ℝ) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hKX_lb (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hX_pos.le]
      norm_num
    have h4_bound : (4 * X ^ 2 * Real.log X) *
        (∑ m ∈ Finset.range B, if K_X ≤ m then ((m : ℝ) + 1) ^ (-4 : ℝ) else 0) ≤
        2 * (X ^ (1 / 2 : ℝ) * Real.log X) := by
      have hX_alg : X ^ 2 * X ^ (-(3 / 2 : ℝ)) = X ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast X 2, ← Real.rpow_add hX_pos]
        norm_num
      calc (4 * X ^ 2 * Real.log X) *
            (∑ m ∈ Finset.range B, if K_X ≤ m then ((m : ℝ) + 1) ^ (-4 : ℝ) else 0)
          ≤ (4 * X ^ 2 * Real.log X) * ((1 / 3) * X ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (htail4.trans (mul_le_mul_of_nonneg_left hKX_3 (by norm_num))) (by positivity)
        _ = (4 / 3) * ((X ^ 2 * X ^ (-(3 / 2 : ℝ))) * Real.log X) := by ring
        _ = (4 / 3) * (X ^ (1 / 2 : ℝ) * Real.log X) := by rw [hX_alg]
        _ ≤ 2 * (X ^ (1 / 2 : ℝ) * Real.log X) := by
            nlinarith [mul_nonneg (Real.rpow_nonneg hX_pos.le (1 / 2 : ℝ))
              (zero_le_one.trans hlogX_ge1)]
    have h3_bound : (2 * X ^ (3 / 2 : ℝ)) *
        (∑ m ∈ Finset.range B, if K_X ≤ m then ((m : ℝ) + 1) ^ (-3 : ℝ) else 0) ≤
        2 * (X ^ (1 / 2 : ℝ) * Real.log X) := by
      have hX_alg : X ^ (3 / 2 : ℝ) * X ^ (-1 : ℝ) = X ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hX_pos]
        norm_num
      calc (2 * X ^ (3 / 2 : ℝ)) *
            (∑ m ∈ Finset.range B, if K_X ≤ m then ((m : ℝ) + 1) ^ (-3 : ℝ) else 0)
          ≤ (2 * X ^ (3 / 2 : ℝ)) * ((1 / 2) * X ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (htail3.trans (mul_le_mul_of_nonneg_left hKX_2 (by norm_num))) (by positivity)
        _ = X ^ (3 / 2 : ℝ) * X ^ (-1 : ℝ) := by ring
        _ = X ^ (1 / 2 : ℝ) := hX_alg
        _ ≤ 2 * (X ^ (1 / 2 : ℝ) * Real.log X) := by
            nlinarith [Real.rpow_nonneg hX_pos.le (1 / 2 : ℝ)]
    linarith
  linarith

/-- Uniform first-order (`ω⁻¹`) and second-order (`ω⁻²`) off-diagonal majorant bounds across all
finite subsets `u : Finset (ℕ × ℕ)` for `X ≥ 10`. -/
theorem exists_coarse_offDiag_sum_bounds :
    ∃ C_coarse : ℝ, 0 < C_coarse ∧ ∀ (X : ℝ), 10 ≤ X → ∀ (u : Finset (ℕ × ℕ)),
      (∑ p ∈ u,
        if p.1 < p.2 then
          (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((X / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
            Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))
        else 0) ≤ C_coarse * (X ^ (1 / 2 : ℝ) * Real.log X) ∧
      X⁻¹ * (∑ p ∈ u,
        if p.1 < p.2 then
          (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((X / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
            (Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))) ^ 2
        else 0) ≤ C_coarse * Real.log X := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₁ : ℝ := 16 / Real.log 2 + 12
  let C₂ : ℝ := C₁ / Real.log 2 + 40
  let C_coarse : ℝ := max C₁ C₂ + 1
  refine ⟨C_coarse, by positivity, fun X hX u ↦ ?_⟩
  obtain ⟨hX_pos, hlogX_ge1⟩ := pos_and_one_le_log_of_ge_ten hX
  let B : ℕ := u.sup (fun p ↦ max p.1 p.2) + 1
  have hu_sub : u ⊆ Finset.range B ×ˢ Finset.range B := by
    intro p hp
    have hle : max p.1 p.2 ≤ u.sup (fun q ↦ max q.1 q.2) :=
      Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
    dsimp only [B]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩
  -- Part 1: `ω⁻¹` double sum
  have hpart1 : (∑ p ∈ u,
      if p.1 < p.2 then
        (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          min 1 ((X / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
          Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))
      else 0) ≤ C₁ * (X ^ (1 / 2 : ℝ) * Real.log X) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun p _ _ ↦ ?_).trans ?_
    · split_ifs with hp
      · have hm : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
        have hgt1 : 1 < ((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1) :=
          (one_lt_div hm).mpr (by exact_mod_cast Nat.succ_lt_succ hp)
        exact div_nonneg (by positivity) (Real.log_pos hgt1).le
      · norm_num
    · have hsplit : (∑ p ∈ Finset.range B ×ˢ Finset.range B,
          if p.1 < p.2 then
            (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
              min 1 ((X / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
              Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))
          else 0) =
          (∑ m ∈ Finset.range B, ∑ n ∈ Finset.range B,
            if 2 * (m + 1) ≤ n + 1 then
              (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                min 1 ((X / (((m : ℝ) + 1) * ((n : ℝ) + 1))) ^ 2) /
                Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
            else 0) +
          (∑ m ∈ Finset.range B, ∑ n ∈ Finset.range B,
            if m < n ∧ n + 1 < 2 * (m + 1) then
              (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                min 1 ((X / (((m : ℝ) + 1) * ((n : ℝ) + 1))) ^ 2) /
                Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
            else 0) := by
        rw [Finset.sum_product, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hmn : m < n
        · by_cases h2 : 2 * (m + 1) ≤ n + 1
          · simp [hmn, h2]
          · have hy2 : n + 1 < 2 * (m + 1) := not_le.mp h2
            simp [hmn, h2, hy2]
        · have hn1 : ¬ 2 * (m + 1) ≤ n + 1 := by omega
          simp [hmn, hn1]
      rw [hsplit]
      calc _ ≤ (16 / Real.log 2) * (X ^ (1 / 2 : ℝ) * Real.log X) +
              12 * (X ^ (1 / 2 : ℝ) * Real.log X) :=
            add_le_add (sum_far_inv_omega_le hX B) (sum_near_inv_omega_le hX B)
        _ = C₁ * (X ^ (1 / 2 : ℝ) * Real.log X) := by
            dsimp only [C₁]
            ring
  -- Part 2: `X⁻¹ * ω⁻²` double sum
  have hpart2 : X⁻¹ * (∑ p ∈ u,
      if p.1 < p.2 then
        (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
          min 1 ((X / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
          (Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))) ^ 2
      else 0) ≤ C₂ * Real.log X := by
    have hsub2 : (∑ p ∈ u,
        if p.1 < p.2 then
          (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((X / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
            (Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))) ^ 2
        else 0) ≤
        ∑ p ∈ Finset.range B ×ˢ Finset.range B,
          if p.1 < p.2 then
            (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
              min 1 ((X / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
              (Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))) ^ 2
          else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun p _ _ ↦ by
        split_ifs with hp
        · positivity
        · norm_num
    have hsplit2 : (∑ p ∈ Finset.range B ×ˢ Finset.range B,
        if p.1 < p.2 then
          (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((X / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
            (Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))) ^ 2
        else 0) ≤
        (1 / Real.log 2) *
          (∑ m ∈ Finset.range B, ∑ n ∈ Finset.range B,
            if 2 * (m + 1) ≤ n + 1 then
              (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                min 1 ((X / (((m : ℝ) + 1) * ((n : ℝ) + 1))) ^ 2) /
                Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
            else 0) +
        (∑ m ∈ Finset.range B, ∑ n ∈ Finset.range B,
          if m < n ∧ n + 1 < 2 * (m + 1) then
            4 * ((m : ℝ) + 1) * min 1 ((X / (((m : ℝ) + 1) ^ 2)) ^ 2) *
              ((((n - (m + 1) : ℕ) : ℝ) + 1) ^ 2)⁻¹
          else 0) := by
      rw [Finset.sum_product, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      dsimp only
      by_cases hmn : m < n
      · by_cases h2 : 2 * (m + 1) ≤ n + 1
        · have hn2 : ¬ n + 1 < 2 * (m + 1) := not_lt_of_ge h2
          simp only [hmn, h2, hn2, and_false, ↓reduceIte, add_zero]
          set M : ℝ := (m : ℝ) + 1
          have hM_pos : 0 < M := by positivity
          set L : ℝ := Real.log (((n : ℝ) + 1) / M)
          set A : ℝ := (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            min 1 ((X / (M * ((n : ℝ) + 1))) ^ 2)
          have hA_nn : 0 ≤ A := by positivity
          have hlog_ge : Real.log 2 ≤ L :=
            Real.log_le_log two_pos ((le_div_iff₀ hM_pos).mpr (by
              dsimp only [M]
              exact_mod_cast h2))
          have hL_pos : 0 < L := hlog2.trans_le hlog_ge
          have hinv_le : 1 / L ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hlog2 hlog_ge
          calc A / L ^ 2 = (1 / L) * (A / L) := by
                rw [sq]
                field_simp [hL_pos.ne']
            _ ≤ (1 / Real.log 2) * (A / L) :=
                mul_le_mul_of_nonneg_right hinv_le (div_nonneg hA_nn hL_pos.le)
        · have hy2 : n + 1 < 2 * (m + 1) := not_le.mp h2
          simp only [hmn, h2, hy2, and_self, ↓reduceIte, mul_zero, zero_add]
          set M : ℝ := (m : ℝ) + 1
          have hM_pos : 0 < M := by positivity
          set r : ℕ := n - m
          have hr1 : 1 ≤ r := by
            dsimp only [r]
            omega
          have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
          have hr_eq : ((n - (m + 1) : ℕ) : ℝ) + 1 = (r : ℝ) := by
            dsimp only [r]
            exact_mod_cast (show (n - (m + 1)) + 1 = n - m by omega)
          rw [hr_eq]
          have hn_eq : (n : ℝ) + 1 = M + (r : ℝ) := by
            dsimp only [M, r]
            have h1 : (n : ℝ) = (m : ℝ) + ((n - m : ℕ) : ℝ) := by
              exact_mod_cast (Nat.add_sub_of_le hmn.le).symm
            linarith
          have hlog_lb : (r : ℝ) / (2 * M) ≤ Real.log (((n : ℝ) + 1) / M) := by
            have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hM_pos)
            rw [inv_div] at h1
            have hsub : 1 - M / ((n : ℝ) + 1) = (r : ℝ) / ((n : ℝ) + 1) := by
              rw [hn_eq]
              field_simp [(by positivity : M + (r : ℝ) ≠ 0)]
              ring
            rw [hsub] at h1
            have h2M : (n : ℝ) + 1 ≤ 2 * M := by
              dsimp only [M]
              exact_mod_cast hy2.le
            exact (div_le_div_of_nonneg_left (Nat.cast_nonneg r) (by positivity) h2M).trans h1
          have hsq_lb := pow_le_pow_left₀ (by positivity) hlog_lb 2
          have hrpow_le : (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) ≤ M⁻¹ := by
            have h1 : M ^ 2 ≤ M * ((n : ℝ) + 1) := by
              rw [sq, hn_eq]
              nlinarith [Nat.cast_nonneg (α := ℝ) r]
            refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)).trans_eq ?_
            rw [← Real.rpow_two, ← Real.rpow_mul hM_pos.le,
              show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
          have hmin_le : min 1 ((X / (M * ((n : ℝ) + 1))) ^ 2) ≤ min 1 ((X / (M ^ 2)) ^ 2) := by
            refine min_le_min_left 1 (pow_le_pow_left₀ (by positivity) ?_ 2)
            refine div_le_div_of_nonneg_left hX_pos.le (by positivity) ?_
            rw [sq, hn_eq]
            nlinarith [Nat.cast_nonneg (α := ℝ) r]
          rw [div_eq_mul_inv]
          calc (M * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
                min 1 ((X / (M * ((n : ℝ) + 1))) ^ 2) *
                ((Real.log (((n : ℝ) + 1) / M)) ^ 2)⁻¹
              ≤ M⁻¹ * min 1 ((X / (M ^ 2)) ^ 2) * (((r : ℝ) / (2 * M)) ^ 2)⁻¹ :=
                mul_le_mul (mul_le_mul hrpow_le hmin_le (by positivity) (by positivity))
                  (inv_anti₀ (by positivity) hsq_lb) (by positivity) (by positivity)
            _ = 4 * M * min 1 ((X / (M ^ 2)) ^ 2) * ((r : ℝ) ^ 2)⁻¹ := by
                field_simp [hM_pos.ne', hr_pos.ne']
                ring
      · have hn1 : ¬ 2 * (m + 1) ≤ n + 1 := by omega
        simp [hmn, hn1]
    -- Bound the near-diagonal `r⁻²` sum by `40 * X`
    have hnear_sq : (∑ m ∈ Finset.range B, ∑ n ∈ Finset.range B,
        if m < n ∧ n + 1 < 2 * (m + 1) then
          4 * ((m : ℝ) + 1) * min 1 ((X / (((m : ℝ) + 1) ^ 2)) ^ 2) *
            ((((n - (m + 1) : ℕ) : ℝ) + 1) ^ 2)⁻¹
        else 0) ≤ 40 * X := by
      have hinv_sq_le : ∀ N : ℕ, (∑ j ∈ Finset.range N, (((j : ℝ) + 1) ^ 2)⁻¹) ≤ 2 := by
        intro N
        have hind : ∀ k : ℕ, (∑ j ∈ Finset.range k, (((j : ℝ) + 1) ^ 2)⁻¹) ≤
            if k = 0 then 0 else 2 - (k : ℝ)⁻¹ := by
          intro k
          induction k with
          | zero => simp
          | succ r ih =>
            rw [Finset.sum_range_succ]
            rcases Nat.eq_zero_or_pos r with rfl | hr_pos
            · simp
              norm_num
            · simp only [hr_pos.ne', Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
              have hr_p : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
              have hr1_p : (0 : ℝ) < (r : ℝ) + 1 := by positivity
              have hst : (((r : ℝ) + 1) ^ 2)⁻¹ ≤ (r : ℝ)⁻¹ - ((r : ℝ) + 1)⁻¹ := by
                rw [inv_sub_inv hr_p.ne' hr1_p.ne', add_sub_cancel_left, one_div]
                exact inv_anti₀ (mul_pos hr_p hr1_p) (by nlinarith)
              push_cast
              linarith
        refine (hind N).trans ?_
        split_ifs
        · norm_num
        · have : 0 ≤ (N : ℝ)⁻¹ := by positivity
          linarith
      let K_X : ℕ := ⌊√X⌋₊ + 1
      have hKX_ge1 : 1 ≤ K_X := Nat.succ_pos _
      have hm_bd : ∀ m : ℕ,
          (∑ n ∈ Finset.range B,
            if m < n ∧ n + 1 < 2 * (m + 1) then
              4 * ((m : ℝ) + 1) * min 1 ((X / (((m : ℝ) + 1) ^ 2)) ^ 2) *
                ((((n - (m + 1) : ℕ) : ℝ) + 1) ^ 2)⁻¹
            else 0) ≤
          (if m < K_X then 8 * ((m : ℝ) + 1) else 0) +
            (if K_X ≤ m then 8 * X ^ 2 * ((m : ℝ) + 1) ^ (-3 : ℝ) else 0) := by
        intro m
        rw [← Finset.sum_filter]
        have himg_sub : (Finset.range B).filter (fun n ↦ m < n ∧ n + 1 < 2 * (m + 1)) ⊆
            (Finset.range (m + 1)).image ((m + 1) + ·) := by
          intro n hn
          obtain ⟨_, hmn, hlt2⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_image.mpr ⟨n - (m + 1), Finset.mem_range.mpr (by omega), by omega⟩
        have h1 : (∑ n ∈ (Finset.range B).filter (fun n ↦ m < n ∧ n + 1 < 2 * (m + 1)),
            4 * ((m : ℝ) + 1) * min 1 ((X / (((m : ℝ) + 1) ^ 2)) ^ 2) *
              ((((n - (m + 1) : ℕ) : ℝ) + 1) ^ 2)⁻¹) ≤
            ∑ n ∈ (Finset.range (m + 1)).image ((m + 1) + ·),
              4 * ((m : ℝ) + 1) * min 1 ((X / (((m : ℝ) + 1) ^ 2)) ^ 2) *
                ((((n - (m + 1) : ℕ) : ℝ) + 1) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
        rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by omega)] at h1
        have h2 : (∑ j ∈ Finset.range (m + 1),
            4 * ((m : ℝ) + 1) * min 1 ((X / (((m : ℝ) + 1) ^ 2)) ^ 2) *
              (((((m + 1 + j) - (m + 1) : ℕ) : ℝ) + 1) ^ 2)⁻¹) =
            (4 * ((m : ℝ) + 1) * min 1 ((X / (((m : ℝ) + 1) ^ 2)) ^ 2)) *
              ∑ j ∈ Finset.range (m + 1), (((j : ℝ) + 1) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Nat.add_sub_cancel_left]
        have h3 := h1.trans (h2.trans_le
          (mul_le_mul_of_nonneg_left (hinv_sq_le (m + 1)) (by positivity)))
        refine h3.trans ?_
        by_cases hm : m < K_X
        · have hn : ¬ K_X ≤ m := not_le_of_gt hm
          simp only [hm, hn, ↓reduceIte, add_zero]
          have hmin1 : min 1 ((X / (((m : ℝ) + 1) ^ 2)) ^ 2) ≤ 1 := min_le_left _ _
          nlinarith
        · have hge : K_X ≤ m := not_lt.mp hm
          simp only [hm, hge, ↓reduceIte, zero_add]
          have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hmin2 : min 1 ((X / (((m : ℝ) + 1) ^ 2)) ^ 2) ≤
              X ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ) := by
            refine (min_le_right _ _).trans_eq ?_
            rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm_pos.le,
              Real.rpow_natCast]
            field_simp [hm_pos.ne']
          calc (4 * ((m : ℝ) + 1) * min 1 ((X / (((m : ℝ) + 1) ^ 2)) ^ 2)) * 2
              ≤ (4 * ((m : ℝ) + 1) * (X ^ 2 * ((m : ℝ) + 1) ^ (-4 : ℝ))) * 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hmin2 (by positivity)) zero_le_two
            _ = 8 * X ^ 2 * (((m : ℝ) + 1) ^ (1 : ℝ) * ((m : ℝ) + 1) ^ (-4 : ℝ)) := by
                rw [Real.rpow_one]
                ring
            _ = 8 * X ^ 2 * ((m : ℝ) + 1) ^ (-3 : ℝ) := by
                rw [← Real.rpow_add hm_pos]
                norm_num
      refine (Finset.sum_le_sum fun m _ ↦ hm_bd m).trans ?_
      rw [Finset.sum_add_distrib]
      have ha : (∑ m ∈ Finset.range B, if m < K_X then 8 * ((m : ℝ) + 1) else 0) ≤ 36 * X := by
        have hKX_le : (K_X : ℝ) ≤ 2 * √X := by
          have h1 : (⌊√X⌋₊ : ℝ) ≤ √X := Nat.floor_le (Real.sqrt_nonneg X)
          have h2 : (1 : ℝ) ≤ √X := by nlinarith [Real.sq_sqrt hX_pos.le, Real.sqrt_nonneg X]
          dsimp only [K_X]
          push_cast
          linarith
        have hpt_m : ∀ m ∈ Finset.range B,
            (if m < K_X then 8 * ((m : ℝ) + 1) else 0) ≤
              if m < K_X then 8 * (K_X : ℝ) else 0 := by
          intro m _
          split_ifs with hm
          · have h1 : (m : ℝ) + 1 ≤ (K_X : ℝ) := by exact_mod_cast hm
            linarith
          · norm_num
        have hsub : (∑ m ∈ Finset.range B, if m < K_X then 8 * (K_X : ℝ) else 0) ≤
            ∑ _ ∈ Finset.range K_X, 8 * (K_X : ℝ) := by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2) fun _ _ _ ↦ by positivity
        refine (Finset.sum_le_sum hpt_m).trans (hsub.trans ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc (K_X : ℝ) * (8 * (K_X : ℝ))
            = 8 * (K_X : ℝ) ^ 2 := by ring
          _ ≤ 8 * (2 * √X) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hKX_le 2) (by norm_num)
          _ = 32 * X := by
              rw [mul_pow, Real.sq_sqrt hX_pos.le]
              ring
          _ ≤ 36 * X := by linarith
      have hb : (∑ m ∈ Finset.range B,
          if K_X ≤ m then 8 * X ^ 2 * ((m : ℝ) + 1) ^ (-3 : ℝ) else 0) ≤ 4 * X := by
        have hrew : (∑ m ∈ Finset.range B,
            if K_X ≤ m then 8 * X ^ 2 * ((m : ℝ) + 1) ^ (-3 : ℝ) else 0) =
            (8 * X ^ 2) *
              ∑ m ∈ Finset.range B, if K_X ≤ m then ((m : ℝ) + 1) ^ (-3 : ℝ) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          split_ifs
          · ring
          · ring
        rw [hrew]
        have htail3 := sum_range_ite_ge_rpow_neg_le_aux (by norm_num : (1 : ℝ) < 3) hKX_ge1 B
        rw [show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num,
          show (1 : ℝ) - 3 = -2 by norm_num] at htail3
        have hKX_lb : √X ≤ (K_X : ℝ) := by exact_mod_cast (Nat.lt_floor_add_one √X).le
        have hKX_2 : (K_X : ℝ) ^ (-2 : ℝ) ≤ X⁻¹ := by
          refine (Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hX_pos) hKX_lb
            (by norm_num)).trans_eq ?_
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le,
            show (1 / 2 : ℝ) * -2 = -1 by norm_num, Real.rpow_neg_one]
        calc (8 * X ^ 2) * (∑ m ∈ Finset.range B, if K_X ≤ m then ((m : ℝ) + 1) ^ (-3 : ℝ) else 0)
            ≤ (8 * X ^ 2) * ((1 / 2) * X⁻¹) :=
              mul_le_mul_of_nonneg_left
                (htail3.trans (mul_le_mul_of_nonneg_left hKX_2 (by norm_num))) (by positivity)
          _ = 4 * X := by
              field_simp [hX_pos.ne']
              ring
      linarith
    have hfar_part : (1 / Real.log 2) *
        (∑ m ∈ Finset.range B, ∑ n ∈ Finset.range B,
          if 2 * (m + 1) ≤ n + 1 then
            (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
              min 1 ((X / (((m : ℝ) + 1) * ((n : ℝ) + 1))) ^ 2) /
              Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
          else 0) ≤
        (C₁ / Real.log 2) * (X ^ (1 / 2 : ℝ) * Real.log X) := by
      have hf := sum_far_inv_omega_le hX B
      have hc : 16 / Real.log 2 ≤ C₁ := by
        dsimp only [C₁]
        linarith
      exact (mul_le_mul_of_nonneg_left
        (hf.trans (mul_le_mul_of_nonneg_right hc (by positivity))) (by positivity)).trans_eq
        (by ring)
    have htot := hsub2.trans (hsplit2.trans (add_le_add hfar_part hnear_sq))
    have hmul_inv := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hX_pos.le)
    have hX_half_inv : X⁻¹ * (X ^ (1 / 2 : ℝ) * Real.log X) ≤ Real.log X := by
      have h1 : X⁻¹ * X ^ (1 / 2 : ℝ) ≤ 1 := by
        rw [← Real.rpow_neg_one X, ← Real.rpow_add hX_pos,
          show (-1 : ℝ) + 1 / 2 = -(1 / 2) by norm_num]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      calc X⁻¹ * (X ^ (1 / 2 : ℝ) * Real.log X)
          = (X⁻¹ * X ^ (1 / 2 : ℝ)) * Real.log X := by ring
        _ ≤ 1 * Real.log X := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = Real.log X := one_mul _
    calc X⁻¹ * (∑ p ∈ u,
          if p.1 < p.2 then
            (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
              min 1 ((X / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ 2) /
              (Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))) ^ 2
          else 0)
        ≤ X⁻¹ * ((C₁ / Real.log 2) * (X ^ (1 / 2 : ℝ) * Real.log X) + 40 * X) := hmul_inv
      _ = (C₁ / Real.log 2) * (X⁻¹ * (X ^ (1 / 2 : ℝ) * Real.log X)) + 40 * (X⁻¹ * X) := by ring
      _ ≤ (C₁ / Real.log 2) * Real.log X + 40 * 1 := by
          rw [inv_mul_cancel₀ hX_pos.ne']
          have hc1_pos : 0 ≤ C₁ / Real.log 2 := by
            dsimp only [C₁]
            positivity
          exact add_le_add (mul_le_mul_of_nonneg_left hX_half_inv hc1_pos) le_rfl
      _ ≤ (C₁ / Real.log 2) * Real.log X + 40 * Real.log X := by linarith
      _ = C₂ * Real.log X := by
          dsimp only [C₂]
          ring
  constructor
  · exact hpart1.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (by
        dsimp only [C_coarse]
        linarith)) (by positivity))
  · exact hpart2.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (by
        dsimp only [C_coarse]
        linarith)) (by linarith))

end RiemannZeta
