module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.MellinInversion
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.MellinInversion

/-!
# Hann-Window Smoothing Kernel and Smoothed Perron Formula

This module defines the `C¹` Hann smoothing kernel `hannWeight L u = (1 - cos (2π u / L)) / L` on
`[0, L]`, its cumulative ramp `hannRamp L a = ∫_0^{min L (max 0 a)} hannWeight L u du`, and its
entire Laplace transform `hannLaplace L s = ∫_0^L exp (-s u) hannWeight L u du`.

We prove:
1. Elementary properties of `hannWeight`, `hannRamp`, and the lower bound
   `∫_0^L ψ(x e^{-u}) hannWeight L u du ≤ ψ(x)`.
2. Entirety (`differentiable_hannLaplace`), closed form (`hannLaplace_eq`), special values
   (`hannLaplace_zero`, `one_sub_hannLaplace_one_le`), and rapid `O(1 / |t|^3)` vertical decay
   (`norm_hannLaplace_le_of_re_nonneg`, `norm_hannLaplace_decay_of_re_ge`).
3. Mellin inversion for `hannRamp` (`mellin_hannKern`, `mellinInv_hannLaplace_div`) and the
   smoothed Perron identity (`hann_perron_formula`):
   `∫_0^L ψ(x e^{-u}) φ_L(u) du = (1/2π) ∫_ℝ x^{2+it} (-ζ'/ζ(2+it)) Φ_L(2+it)/(2+it) dt`.
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt ComplexConjugate

namespace ExplicitPrimeAbundancy

public section

/-! ### 1. Hann smoothing weight and cumulative ramp -/

/-- The normalized Hann window on `[0, L]`: `(1 - cos (2π u / L)) / L`. -/
noncomputable def hannWeight (L u : ℝ) : ℝ :=
  (1 - Real.cos (2 * π * u / L)) / L

/-- Cumulative integral of the Hann window clamped to `[0, L]`. -/
noncomputable def hannRamp (L a : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(min L (max 0 a)), hannWeight L u

/-- Multiplicative-variable Hann kernel `y ↦ hannRamp L (-log y)` (supported in `(0, 1]`). -/
noncomputable def hannKern (L y : ℝ) : ℂ :=
  ((hannRamp L (-Real.log y) : ℝ) : ℂ)

/-- Entire Laplace transform of the Hann window on `[0, L]`:
`Φ_L(s) = ∫_0^L exp (-s u) hannWeight L u du`. -/
noncomputable def hannLaplace (L : ℝ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..L, Complex.exp (-s * (u : ℂ)) * ((hannWeight L u : ℝ) : ℂ)

theorem hannWeight_nonneg {L : ℝ} (hL : 0 < L) (u : ℝ) : 0 ≤ hannWeight L u := by
  unfold hannWeight
  exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) hL.le

theorem hannWeight_le {L : ℝ} (hL : 0 < L) (u : ℝ) : hannWeight L u ≤ 2 / L := by
  unfold hannWeight
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (2 * π * u / L)]) hL.le

theorem continuous_hannWeight (L : ℝ) : Continuous (hannWeight L) := by
  unfold hannWeight
  fun_prop

theorem integral_hannWeight {L : ℝ} (hL : 0 < L) :
    ∫ u in (0 : ℝ)..L, hannWeight L u = 1 := by
  have hL_ne : L ≠ 0 := hL.ne'
  have hpi_ne : (2 * π : ℝ) ≠ 0 := by positivity
  set F : ℝ → ℝ := fun u ↦ u / L - Real.sin (2 * π * u / L) / (2 * π)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) L, HasDerivAt F (hannWeight L u) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ x / L) (1 / L) u := (hasDerivAt_id u).div_const L
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * π * x / L) (2 * π / L) u := by
      have := ((hasDerivAt_id u).const_mul (2 * π)).div_const L
      simpa using this
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * π * x / L) / (2 * π))
        (Real.cos (2 * π * u / L) * (2 * π / L) / (2 * π)) u :=
      (Real.hasDerivAt_sin _).comp u hlin |>.div_const (2 * π)
    have hsub := h1.sub hsin
    convert hsub using 1
    unfold hannWeight
    field_simp [hL_ne, hpi_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_hannWeight L).intervalIntegrable _ _)]
  simp only [F, zero_div, mul_zero, Real.sin_zero, sub_zero, div_self hL_ne]
  rw [mul_div_cancel_right₀ _ hL_ne, Real.sin_two_pi, zero_div, sub_zero]

theorem integral_mul_hannWeight {L : ℝ} (hL : 0 < L) :
    ∫ u in (0 : ℝ)..L, u * hannWeight L u = L / 2 := by
  have hsym : ∀ u : ℝ, hannWeight L (L - u) = hannWeight L u := fun u ↦ by
    unfold hannWeight
    have harg : 2 * π * (L - u) / L = 2 * π - 2 * π * u / L := by
      field_simp [hL.ne']
    rw [harg, Real.cos_two_pi_sub]
  have hflip : ∫ u in (0 : ℝ)..L, (L - u) * hannWeight L u =
      ∫ u in (0 : ℝ)..L, u * hannWeight L u := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun u ↦ u * hannWeight L u) L (a := 0) (b := L)
    simp only [sub_zero, sub_self] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [hsym]
  have hint1 : IntervalIntegrable (fun u ↦ L * hannWeight L u) volume 0 L :=
    (continuous_const.mul (continuous_hannWeight L)).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable (fun u ↦ u * hannWeight L u) volume 0 L :=
    (continuous_id.mul (continuous_hannWeight L)).intervalIntegrable 0 L
  have hadd : ∫ u in (0 : ℝ)..L, (L - u) * hannWeight L u =
      L * (∫ u in (0 : ℝ)..L, hannWeight L u) - ∫ u in (0 : ℝ)..L, u * hannWeight L u := by
    have hsub : (fun u ↦ (L - u) * hannWeight L u) =
        fun u ↦ L * hannWeight L u - u * hannWeight L u := by ext u; ring
    rw [hsub, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
  rw [integral_hannWeight hL, mul_one] at hadd
  linarith

theorem hannRamp_of_nonpos {L a : ℝ} (hL : 0 < L) (ha : a ≤ 0) : hannRamp L a = 0 := by
  unfold hannRamp
  rw [max_eq_left ha, min_eq_right hL.le, intervalIntegral.integral_same]

theorem hannRamp_of_ge {L a : ℝ} (hL : 0 < L) (ha : L ≤ a) : hannRamp L a = 1 := by
  unfold hannRamp
  rw [max_eq_right (hL.le.trans ha), min_eq_left ha, integral_hannWeight hL]

theorem hannRamp_nonneg {L a : ℝ} (hL : 0 < L) : 0 ≤ hannRamp L a := by
  unfold hannRamp
  have h0 : (0 : ℝ) ≤ min L (max 0 a) := le_min hL.le (le_max_left 0 a)
  exact intervalIntegral.integral_nonneg h0 fun u _ ↦ hannWeight_nonneg hL u

theorem hannRamp_le_one {L a : ℝ} (hL : 0 < L) : hannRamp L a ≤ 1 := by
  unfold hannRamp
  rw [← integral_hannWeight hL]
  have h0 : (0 : ℝ) ≤ min L (max 0 a) := le_min hL.le (le_max_left 0 a)
  have h1 : min L (max 0 a) ≤ L := min_le_left L _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_hannWeight L).intervalIntegrable (μ := volume) 0 (min L (max 0 a)))
    ((continuous_hannWeight L).intervalIntegrable (μ := volume) (min L (max 0 a)) L)
  have htail : 0 ≤ ∫ u in (min L (max 0 a))..L, hannWeight L u :=
    intervalIntegral.integral_nonneg h1 fun u _ ↦ hannWeight_nonneg hL u
  linarith

theorem continuous_hannRamp (L : ℝ) : Continuous (hannRamp L) := by
  unfold hannRamp
  have hprim : Continuous (fun b : ℝ ↦ ∫ u in (0 : ℝ)..b, hannWeight L u) :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_hannWeight L).intervalIntegrable a b) 0
  exact hprim.comp (continuous_const.min (continuous_const.max continuous_id))

theorem hasDerivAt_hannRamp {L a : ℝ} (ha0 : 0 < a) (haL : a < L) :
    HasDerivAt (hannRamp L) (hannWeight L a) a := by
  have hprim : HasDerivAt (fun b : ℝ ↦ ∫ u in (0 : ℝ)..b, hannWeight L u) (hannWeight L a) a :=
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_hannWeight L).intervalIntegrable 0 a)
      ((continuous_hannWeight L).stronglyMeasurableAtFilter volume (𝓝 a))
      (continuous_hannWeight L).continuousAt
  refine hprim.congr_of_eventuallyEq ?_
  have hmem : Set.Ioo (0 : ℝ) L ∈ 𝓝 a := isOpen_Ioo.mem_nhds ⟨ha0, haL⟩
  filter_upwards [hmem] with b hb
  unfold hannRamp
  rw [max_eq_right hb.1.le, min_eq_right hb.2.le]

/-! ### 2. Smoothed Chebyshev `ψ` sum and lower bound -/

theorem hann_chebyshevPsi_eq_sum {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    ∫ u in (0 : ℝ)..L, Chebyshev.psi (x * Real.exp (-u)) * hannWeight L u =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * hannRamp L (Real.log (x / (n : ℝ))) := by
  have hrew : ∀ u ∈ Set.Icc (0 : ℝ) L,
      Chebyshev.psi (x * Real.exp (-u)) * hannWeight L u =
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          (if u ≤ Real.log (x / (n : ℝ)) then Λ n * hannWeight L u else 0) := by
    intro u hu
    rw [Chebyshev.psi, Finset.sum_mul]
    have hle : ⌊x * Real.exp (-u)⌋₊ ≤ ⌊x⌋₊ :=
      Nat.floor_mono (mul_le_of_le_one_right hx.le (Real.exp_le_one_iff.mpr (by linarith [hu.1])))
    have hsub : Finset.Ioc 0 ⌊x * Real.exp (-u)⌋₊ ⊆ Finset.Ioc 0 ⌊x⌋₊ :=
      Finset.Ioc_subset_Ioc_right hle
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Ioc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
      have hcond : n ≤ ⌊x * Real.exp (-u)⌋₊ ↔ u ≤ Real.log (x / (n : ℝ)) := by
        rw [Nat.le_floor_iff (by positivity)]
        have h1 : (n : ℝ) ≤ x * Real.exp (-u) ↔ Real.exp u ≤ x / (n : ℝ) := by
          rw [Real.exp_neg, le_div_iff₀ hn_pos, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos u),
            mul_comm (n : ℝ)]
        rw [h1, ← Real.le_log_iff_exp_le (by positivity)]
      split_ifs with h
      · rfl
      · exfalso; exact h (hcond.mp hn.2)
    · intro n hn hnot
      rw [Finset.mem_Ioc] at hn hnot
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
      have hcond : n ≤ ⌊x * Real.exp (-u)⌋₊ ↔ u ≤ Real.log (x / (n : ℝ)) := by
        rw [Nat.le_floor_iff (by positivity)]
        have h1 : (n : ℝ) ≤ x * Real.exp (-u) ↔ Real.exp u ≤ x / (n : ℝ) := by
          rw [Real.exp_neg, le_div_iff₀ hn_pos, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos u),
            mul_comm (n : ℝ)]
        rw [h1, ← Real.le_log_iff_exp_le (by positivity)]
      have hfail : ¬ (u ≤ Real.log (x / (n : ℝ))) := fun hu' ↦ hnot ⟨hn.1, hcond.mpr hu'⟩
      simp [hfail]
  have hterm_int : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      IntervalIntegrable (fun u ↦ if u ≤ Real.log (x / (n : ℝ)) then Λ n * hannWeight L u else 0)
        volume 0 L := by
    intro n _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    have hcont : IntegrableOn (fun u ↦ Λ n * hannWeight L u) (Set.Ioc 0 L) volume :=
      (continuous_const.mul (continuous_hannWeight L)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have heq : (fun u ↦ if u ≤ Real.log (x / (n : ℝ)) then Λ n * hannWeight L u else 0) =
        Set.indicator (Set.Iic (Real.log (x / (n : ℝ)))) (fun u ↦ Λ n * hannWeight L u) := by
      ext u; simp [Set.indicator_apply]
    rw [heq]
    exact hcont.indicator measurableSet_Iic
  have hterm_val : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      ∫ u in (0 : ℝ)..L, (if u ≤ Real.log (x / (n : ℝ)) then Λ n * hannWeight L u else 0) =
        Λ n * hannRamp L (Real.log (x / (n : ℝ))) := by
    intro n _
    set c : ℝ := Real.log (x / (n : ℝ))
    set m : ℝ := min L (max 0 c)
    have hm0 : 0 ≤ m := le_min hL.le (le_max_left 0 c)
    have hmL : m ≤ L := min_le_left L _
    have hint1 : IntervalIntegrable
        (fun u ↦ if u ≤ c then Λ n * hannWeight L u else 0) volume 0 m :=
      (hterm_int n ‹_›).mono_set (uIcc_subset_uIcc (left_mem_uIcc)
        (by rw [uIcc_of_le hL.le]; exact ⟨hm0, hmL⟩))
    have hint2 : IntervalIntegrable
        (fun u ↦ if u ≤ c then Λ n * hannWeight L u else 0) volume m L :=
      (hterm_int n ‹_›).mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le hL.le]; exact ⟨hm0, hmL⟩) right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hleft : ∫ u in (0 : ℝ)..m, (if u ≤ c then Λ n * hannWeight L u else 0) =
        Λ n * hannRamp L c := by
      unfold hannRamp
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [uIoc_of_le hm0] at hu
      have huc : u ≤ c := by
        have h1 : u ≤ max 0 c := hu.2.trans (min_le_right L _)
        by_cases hc : 0 ≤ c
        · rwa [max_eq_right hc] at h1
        · rw [max_eq_left (le_of_not_ge hc)] at h1; linarith [hu.1]
      simp [huc]
    have hright : ∫ u in m..L, (if u ≤ c then Λ n * hannWeight L u else 0) = 0 := by
      rw [← intervalIntegral.integral_zero (a := m) (b := L)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [uIoc_of_le hmL] at hu
      have hnc : ¬ (u ≤ c) := by
        intro huc
        have h1 : u ≤ max 0 c := huc.trans (le_max_right 0 c)
        have h2 : u ≤ m := le_min hu.2 h1
        linarith [hu.1]
      simp [hnc]
    rw [hleft, hright, add_zero]
  rw [intervalIntegral.integral_congr (fun u hu ↦ hrew u (by rwa [uIcc_of_le hL.le] at hu)),
    intervalIntegral.integral_finsetSum hterm_int]
  exact Finset.sum_congr rfl hterm_val

theorem hann_chebyshevPsi_le {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    ∫ u in (0 : ℝ)..L, Chebyshev.psi (x * Real.exp (-u)) * hannWeight L u ≤ Chebyshev.psi x := by
  have hle : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      Λ n * hannRamp L (Real.log (x / (n : ℝ))) ≤ Λ n := fun n _ ↦ by
    calc Λ n * hannRamp L (Real.log (x / (n : ℝ)))
        ≤ Λ n * 1 := mul_le_mul_of_nonneg_left (hannRamp_le_one hL)
          ArithmeticFunction.vonMangoldt_nonneg
      _ = Λ n := mul_one _
  rw [hann_chebyshevPsi_eq_sum hL hx, Chebyshev.psi]
  exact Finset.sum_le_sum hle

/-! ### 3. Entirety, closed form, and decay bounds for `hannLaplace` -/

theorem differentiable_hannLaplace {L : ℝ} (hL : 0 < L) : Differentiable ℂ (hannLaplace L) := by
  intro s₀
  set F : ℂ → ℝ → ℂ := fun s u ↦ Complex.exp (-s * (u : ℂ)) * ((hannWeight L u : ℝ) : ℂ)
  set F' : ℂ → ℝ → ℂ :=
    fun s u ↦ (-(u : ℂ)) * Complex.exp (-s * (u : ℂ)) * ((hannWeight L u : ℝ) : ℂ)
  have hball : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ zero_lt_one
  set M : ℝ := L * Real.exp (L * (‖s₀‖ + 1)) * (2 / L)
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ ↦ M) (a := 0) (b := L) hball
    (Filter.Eventually.of_forall fun s ↦
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp (continuous_hannWeight L))).aestronglyMeasurable)
    (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (continuous_hannWeight L))).intervalIntegrable 0 L)
    ((Complex.continuous_ofReal.neg.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) |>.mul
      (Complex.continuous_ofReal.comp (continuous_hannWeight L))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u hu s hs ↦ by
      rw [uIoc_of_le hL.le] at hu
      have hsn : ‖s‖ ≤ ‖s₀‖ + 1 := by
        have h1 : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        calc ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
          _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖s₀‖ := by linarith
          _ = ‖s₀‖ + 1 := by ring
      have hre : (-s * (u : ℂ)).re ≤ L * (‖s₀‖ + 1) := by
        have h1 : (-s * (u : ℂ)).re = -s.re * u := by simp
        rw [h1]
        calc -s.re * u ≤ ‖s‖ * u := by
              nlinarith [neg_le_abs s.re, Complex.abs_re_le_norm s, hu.1]
          _ ≤ (‖s₀‖ + 1) * L := by
              exact mul_le_mul hsn hu.2 hu.1.le (by positivity)
          _ = L * (‖s₀‖ + 1) := by ring
      have hw : ‖hannWeight L u‖ ≤ 2 / L := by
        rw [Real.norm_of_nonneg (hannWeight_nonneg hL u)]
        exact hannWeight_le hL u
      simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu.1.le,
        Complex.norm_exp]
      calc u * Real.exp (-s * (u : ℂ)).re * ‖hannWeight L u‖
          ≤ L * Real.exp (L * (‖s₀‖ + 1)) * (2 / L) := by
            refine mul_le_mul (mul_le_mul hu.2 (Real.exp_le_exp.mpr hre) (by positivity) hL.le)
              hw (norm_nonneg _) (by positivity))
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun u _ s _ ↦ by
      have h1 : HasDerivAt (fun z : ℂ ↦ -z * (u : ℂ)) (-(u : ℂ)) s := by
        simpa using (hasDerivAt_id s).neg.mul_const (u : ℂ)
      have h2 := h1.cexp.mul_const ((hannWeight L u : ℝ) : ℂ)
      convert h2 using 1
      ring)
  exact hderiv.2.differentiableAt

@[simp]
theorem hannLaplace_zero {L : ℝ} (hL : 0 < L) : hannLaplace L 0 = 1 := by
  unfold hannLaplace
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [intervalIntegral.integral_ofReal, integral_hannWeight hL, Complex.ofReal_one]

/-- Schwarz reflection for `hannLaplace`: `Φ_L(conj s) = conj (Φ_L(s))`. -/
theorem hannLaplace_conj (L : ℝ) (s : ℂ) :
    hannLaplace L (conj s) = conj (hannLaplace L s) := by
  unfold hannLaplace
  have hcont : Continuous (fun u : ℝ ↦
      Complex.exp (-s * (u : ℂ)) * ((hannWeight L u : ℝ) : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (continuous_hannWeight L))
  have h1 := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 L)
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal]

theorem hannLaplace_one_eq_real {L : ℝ} :
    hannLaplace L 1 = ((∫ u in (0 : ℝ)..L, Real.exp (-u) * hannWeight L u : ℝ) : ℂ) := by
  unfold hannLaplace
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  push_cast; simp

theorem one_sub_hannLaplace_one_re_le {L : ℝ} (hL : 0 < L) :
    1 - L / 2 ≤ (hannLaplace L 1).re := by
  rw [hannLaplace_one_eq_real, Complex.ofReal_re]
  have h1 : ∫ u in (0 : ℝ)..L, (1 - u) * hannWeight L u = 1 - L / 2 := by
    have hsub : (fun u ↦ (1 - u) * hannWeight L u) =
        fun u ↦ hannWeight L u - u * hannWeight L u := by ext u; ring
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ u * hannWeight L u) volume 0 L :=
      (continuous_id.mul (continuous_hannWeight L)).intervalIntegrable 0 L
    rw [hsub, intervalIntegral.integral_sub
      ((continuous_hannWeight L).intervalIntegrable 0 L) hi2,
      integral_hannWeight hL, integral_mul_hannWeight hL]
  rw [← h1]
  refine intervalIntegral.integral_mono_on hL.le
    (((continuous_const.sub continuous_id).mul (continuous_hannWeight L)).intervalIntegrable 0 L)
    (((Real.continuous_exp.comp continuous_neg).mul
      (continuous_hannWeight L)).intervalIntegrable 0 L)
    fun u _ ↦ ?_
  have hexp : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  exact mul_le_mul_of_nonneg_right hexp (hannWeight_nonneg hL u)

theorem norm_hannLaplace_le_of_re_nonneg {L : ℝ} (hL : 0 < L) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖hannLaplace L s‖ ≤ 1 := by
  unfold hannLaplace
  calc ‖∫ u in (0 : ℝ)..L, Complex.exp (-s * (u : ℂ)) * ((hannWeight L u : ℝ) : ℂ)‖
      ≤ ∫ u in (0 : ℝ)..L, ‖Complex.exp (-s * (u : ℂ)) * ((hannWeight L u : ℝ) : ℂ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hL.le
    _ ≤ ∫ u in (0 : ℝ)..L, hannWeight L u := by
        refine intervalIntegral.integral_mono_on hL.le ?_
          ((continuous_hannWeight L).intervalIntegrable 0 L) fun u hu ↦ ?_
        · exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            (Complex.continuous_ofReal.comp (continuous_hannWeight L))).norm).intervalIntegrable 0 L
        · rw [norm_mul, Complex.norm_exp, Complex.norm_real,
            Real.norm_of_nonneg (hannWeight_nonneg hL u)]
          have hre : (-s * (u : ℂ)).re ≤ 0 := by simp; nlinarith [hu.1]
          calc Real.exp (-s * (u : ℂ)).re * hannWeight L u
              ≤ 1 * hannWeight L u :=
                mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hre) (hannWeight_nonneg hL u)
            _ = hannWeight L u := one_mul _
    _ = 1 := integral_hannWeight hL

theorem norm_hannLaplace_le_exp_of_re_ge {L σ₀ : ℝ} (hL : 0 < L) {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖hannLaplace L s‖ ≤ Real.exp (max 0 (-σ₀ * L)) := by
  unfold hannLaplace
  calc ‖∫ u in (0 : ℝ)..L, Complex.exp (-s * (u : ℂ)) * ((hannWeight L u : ℝ) : ℂ)‖
      ≤ ∫ u in (0 : ℝ)..L, ‖Complex.exp (-s * (u : ℂ)) * ((hannWeight L u : ℝ) : ℂ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hL.le
    _ ≤ ∫ u in (0 : ℝ)..L, Real.exp (max 0 (-σ₀ * L)) * hannWeight L u := by
        refine intervalIntegral.integral_mono_on hL.le ?_
          ((continuous_const.mul (continuous_hannWeight L)).intervalIntegrable 0 L) fun u hu ↦ ?_
        · exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            (Complex.continuous_ofReal.comp (continuous_hannWeight L))).norm).intervalIntegrable 0 L
        · rw [norm_mul, Complex.norm_exp, Complex.norm_real,
            Real.norm_of_nonneg (hannWeight_nonneg hL u)]
          have hre : (-s * (u : ℂ)).re ≤ max 0 (-σ₀ * L) := by
            have h1 : (-s * (u : ℂ)).re = -s.re * u := by simp
            rw [h1]
            by_cases hσ : 0 ≤ σ₀
            · exact le_trans (by nlinarith [hu.1]) (le_max_left 0 _)
            · have h2 : -s.re * u ≤ -σ₀ * L := by nlinarith [hu.1, hu.2]
              exact h2.trans (le_max_right 0 _)
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (hannWeight_nonneg hL u)
    _ = Real.exp (max 0 (-σ₀ * L)) := by
        rw [intervalIntegral.integral_const_mul, integral_hannWeight hL, mul_one]

private lemma integral_cexp_neg_mul {L : ℝ} {z : ℂ} (hz : z ≠ 0) :
    ∫ u in (0 : ℝ)..L, Complex.exp (-z * (u : ℂ)) = (1 - Complex.exp (-z * (L : ℂ))) / z := by
  set F : ℝ → ℂ := fun u ↦ -Complex.exp (-z * (u : ℂ)) / z
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) L, HasDerivAt F (Complex.exp (-z * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ -z * (x : ℂ)) (-z) u := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-z)
    have h2 := h1.cexp.neg.div_const z
    convert h2 using 1
    field_simp [hz]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 L)]
  simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hz]; ring

theorem hannLaplace_eq {L : ℝ} (hL : 0 < L) {s : ℂ} (hs0 : s ≠ 0)
    (hsω : s ^ 2 + (((2 * π / L : ℝ) : ℂ)) ^ 2 ≠ 0) :
    hannLaplace L s =
      ((1 - Complex.exp (-(L : ℂ) * s)) / ((L : ℂ) * s)) *
        ((((2 * π / L : ℝ) : ℂ)) ^ 2 / (s ^ 2 + (((2 * π / L : ℝ) : ℂ)) ^ 2)) := by
  set ω : ℝ := 2 * π / L
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hfac : (s - (ω : ℂ) * I) * (s + (ω : ℂ) * I) = s ^ 2 + (ω : ℂ) ^ 2 := by
    ring_nf; simp [Complex.I_sq]
  have hsm : s - (ω : ℂ) * I ≠ 0 := fun h ↦ hsω (by rw [← hfac, h, zero_mul])
  have hsp : s + (ω : ℂ) * I ≠ 0 := fun h ↦ hsω (by rw [← hfac, h, mul_zero])
  have hexp_pm : ∀ (sgn : ℂ), sgn = 1 ∨ sgn = -1 →
      Complex.exp (-(s + sgn * (ω : ℂ) * I) * (L : ℂ)) = Complex.exp (-(L : ℂ) * s) := by
    intro sgn hsgn
    have harg : -(s + sgn * (ω : ℂ) * I) * (L : ℂ) =
        -(L : ℂ) * s + (-sgn) * (2 * (π : ℂ) * I) := by
      have hωL : (ω : ℂ) * (L : ℂ) = 2 * (π : ℂ) := by
        simp only [ω]; push_cast; field_simp [hL_ne]
      linear_combination -sgn * I * hωL
    rw [harg, Complex.exp_add]
    rcases hsgn with rfl | rfl
    · have : Complex.exp ((-1 : ℂ) * (2 * (π : ℂ) * I)) = 1 := by
        rw [show (-1 : ℂ) * (2 * (π : ℂ) * I) = -(2 * (π : ℂ) * I) by ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      rw [this, mul_one]
    · have : Complex.exp (-(-1 : ℂ) * (2 * (π : ℂ) * I)) = 1 := by
        rw [show -(-1 : ℂ) * (2 * (π : ℂ) * I) = 2 * (π : ℂ) * I by ring,
          Complex.exp_two_pi_mul_I]
      rw [this, mul_one]
  have hsplit : ∀ u : ℝ,
      Complex.exp (-s * (u : ℂ)) * ((hannWeight L u : ℝ) : ℂ) =
        ((L : ℂ)⁻¹) * (Complex.exp (-s * (u : ℂ)) -
          (1 / 2 : ℂ) * (Complex.exp (-(s - (ω : ℂ) * I) * (u : ℂ)) +
            Complex.exp (-(s + (ω : ℂ) * I) * (u : ℂ)))) := by
    intro u
    unfold hannWeight
    have hcos : ((Real.cos (ω * u) : ℝ) : ℂ) =
        (Complex.exp ((ω : ℂ) * (u : ℂ) * I) + Complex.exp (-((ω : ℂ) * (u : ℂ) * I))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast; ring_nf
    have harg : 2 * π * u / L = ω * u := by simp only [ω]; ring
    rw [harg, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, hcos]
    have he1 : Complex.exp (-s * (u : ℂ)) * Complex.exp ((ω : ℂ) * (u : ℂ) * I) =
        Complex.exp (-(s - (ω : ℂ) * I) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (-s * (u : ℂ)) * Complex.exp (-((ω : ℂ) * (u : ℂ) * I)) =
        Complex.exp (-(s + (ω : ℂ) * I) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination -(2 * (L : ℂ))⁻¹ * (he1 + he2)
  unfold hannLaplace
  rw [intervalIntegral.integral_congr (fun u _ ↦ hsplit u), intervalIntegral.integral_const_mul]
  have hint_cexp : ∀ z : ℂ,
      IntervalIntegrable (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))) volume 0 L := fun z ↦
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 L
  have hi0 := hint_cexp (-s)
  have him := hint_cexp (-(s - (ω : ℂ) * I))
  have hip := hint_cexp (-(s + (ω : ℂ) * I))
  rw [intervalIntegral.integral_sub hi0 ((him.add hip).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add him hip,
    integral_cexp_neg_mul hs0, integral_cexp_neg_mul hsm, integral_cexp_neg_mul hsp]
  have he_m : Complex.exp (-(s - (ω : ℂ) * I) * (L : ℂ)) = Complex.exp (-(L : ℂ) * s) := by
    simpa [sub_eq_add_neg, neg_mul] using hexp_pm (-1) (Or.inr rfl)
  have he_p : Complex.exp (-(s + (ω : ℂ) * I) * (L : ℂ)) = Complex.exp (-(L : ℂ) * s) := by
    simpa using hexp_pm 1 (Or.inl rfl)
  rw [he_m, he_p, show -s * (L : ℂ) = -(L : ℂ) * s by ring]
  field_simp [hL_ne, hs0, hsm, hsp, hsω]
  rw [← hfac]
  have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; norm_num
  ring_nf; simp [Complex.I_sq, hI4]; ring

theorem norm_hannLaplace_decay_of_re_ge {L σ₀ : ℝ} (hL : 0 < L) {s : ℂ}
    (hs : σ₀ ≤ s.re) (ht : 2 * π / L < |s.im|) :
    ‖hannLaplace L s‖ ≤
      (1 + Real.exp (-L * σ₀)) * (4 * π ^ 2 / L ^ 3) /
        (|s.im| * (s.im ^ 2 - (2 * π / L) ^ 2)) := by
  set ω : ℝ := 2 * π / L
  have hω_pos : 0 < ω := by positivity
  have ht_pos : 0 < |s.im| := hω_pos.trans ht
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at ht_pos
  have hfac : (s - (ω : ℂ) * I) * (s + (ω : ℂ) * I) = s ^ 2 + (ω : ℂ) ^ 2 := by
    ring_nf; simp [Complex.I_sq]
  have hden_ge : s.im ^ 2 - ω ^ 2 ≤ ‖s ^ 2 + (ω : ℂ) ^ 2‖ := by
    rw [← hfac, norm_mul]
    have ha_sub := Complex.abs_im_le_norm (s - (ω : ℂ) * I)
    have ha_add := Complex.abs_im_le_norm (s + (ω : ℂ) * I)
    have him_sub : (s - (ω : ℂ) * I).im = s.im - ω := by simp
    have him_add : (s + (ω : ℂ) * I).im = s.im + ω := by simp
    rw [him_sub] at ha_sub
    rw [him_add] at ha_add
    rcases le_total 0 s.im with h | h
    · rw [abs_of_nonneg h] at ht
      have h1 : s.im - ω ≤ ‖s - (ω : ℂ) * I‖ := (le_abs_self _).trans ha_sub
      have h2 : s.im + ω ≤ ‖s + (ω : ℂ) * I‖ := (le_abs_self _).trans ha_add
      have hmul := mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
      linarith
    · rw [abs_of_nonpos h] at ht
      have h1 : -s.im + ω ≤ ‖s - (ω : ℂ) * I‖ := by
        calc -s.im + ω = -(s.im - ω) := by ring
          _ ≤ |s.im - ω| := neg_le_abs _
          _ ≤ ‖s - (ω : ℂ) * I‖ := ha_sub
      have h2 : -s.im - ω ≤ ‖s + (ω : ℂ) * I‖ := by
        calc -s.im - ω = -(s.im + ω) := by ring
          _ ≤ |s.im + ω| := neg_le_abs _
          _ ≤ ‖s + (ω : ℂ) * I‖ := ha_add
      have hmul := mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
      linarith
  have hden_pos : 0 < s.im ^ 2 - ω ^ 2 := by
    nlinarith [sq_abs s.im, ht, hω_pos]
  have hsω : s ^ 2 + (ω : ℂ) ^ 2 ≠ 0 := fun h ↦ by
    have := hden_ge; rw [h, norm_zero] at this; linarith
  rw [hannLaplace_eq hL hs0 hsω, norm_mul, norm_div, norm_div, norm_mul, norm_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hL.le,
    Real.norm_of_nonneg hω_pos.le]
  have hnum : ‖1 - Complex.exp (-(L : ℂ) * s)‖ ≤ 1 + Real.exp (-L * σ₀) := by
    calc ‖1 - Complex.exp (-(L : ℂ) * s)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(L : ℂ) * s)‖ := norm_sub_le _ _
      _ = 1 + Real.exp (-(L : ℂ) * s).re := by rw [norm_one, Complex.norm_exp]
      _ ≤ 1 + Real.exp (-L * σ₀) := by
          have hre : (-(L : ℂ) * s).re = -L * s.re := by simp
          rw [hre]
          linarith [Real.exp_le_exp.mpr (show -L * s.re ≤ -L * σ₀ by nlinarith)]
  have hs_ge : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h1 : ‖1 - Complex.exp (-(L : ℂ) * s)‖ / (L * ‖s‖) ≤
      (1 + Real.exp (-L * σ₀)) / (L * |s.im|) :=
    div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_left hs_ge hL.le)
  have h2 : ω ^ 2 / ‖s ^ 2 + (ω : ℂ) ^ 2‖ ≤ ω ^ 2 / (s.im ^ 2 - ω ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg ω) hden_pos hden_ge
  calc ‖1 - Complex.exp (-(L : ℂ) * s)‖ / (L * ‖s‖) * (ω ^ 2 / ‖s ^ 2 + (ω : ℂ) ^ 2‖)
      ≤ (1 + Real.exp (-L * σ₀)) / (L * |s.im|) * (ω ^ 2 / (s.im ^ 2 - ω ^ 2)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (1 + Real.exp (-L * σ₀)) * (4 * π ^ 2 / L ^ 3) /
          (|s.im| * (s.im ^ 2 - (2 * π / L) ^ 2)) := by
        simp only [ω]; field_simp [hL.ne', ht_pos.ne', hden_pos.ne']; ring

theorem norm_hannLaplace_div_le_of_re_nonneg {L : ℝ} (hL : 0 < L) {s : ℂ}
    (hs : 0 ≤ s.re) (ht : 2 * π / L < |s.im|) :
    ‖hannLaplace L s / s‖ ≤
      (8 * π ^ 2 / L ^ 3) / (s.im ^ 2 * (s.im ^ 2 - (2 * π / L) ^ 2)) := by
  have h1 := norm_hannLaplace_decay_of_re_ge hL hs ht
  simp only [mul_zero, Real.exp_zero] at h1
  have ht_pos : 0 < |s.im| := lt_trans (by positivity) ht
  have hden_pos : 0 < s.im ^ 2 - (2 * π / L) ^ 2 := by
    have hω : 0 < 2 * π / L := by positivity
    nlinarith [sq_abs s.im, ht, hω]
  have hs_ge : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  rw [norm_div]
  calc ‖hannLaplace L s‖ / ‖s‖
      ≤ ((1 + 1) * (4 * π ^ 2 / L ^ 3) / (|s.im| * (s.im ^ 2 - (2 * π / L) ^ 2))) / |s.im| :=
        div_le_div₀ (by positivity) h1 ht_pos hs_ge
    _ = (8 * π ^ 2 / L ^ 3) / (s.im ^ 2 * (s.im ^ 2 - (2 * π / L) ^ 2)) := by
        rw [div_div, show |s.im| * (s.im ^ 2 - (2 * π / L) ^ 2) * |s.im| =
          (|s.im| ^ 2) * (s.im ^ 2 - (2 * π / L) ^ 2) by ring, sq_abs]
        ring

/-! ### 4. Mellin transform of `hannKern` and Smoothed Perron Formula -/

theorem mellinConvergent_hannKern {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ) :
    MellinConvergent (hannKern L) σ := by
  unfold MellinConvergent
  have h1 : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) - 1) • hannKern L y)
      (Set.Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun y : ℝ ↦ y ^ (σ - 1)) (Set.Ioc 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) - 1) • hannKern L y)
          (Set.Ioc 0 1) := by
        simp_rw [smul_eq_mul]
        refine ContinuousOn.mul ?_ ?_
        · intro y hy
          exact (Complex.continuousAt_ofReal_cpow_const y ((σ : ℂ) - 1)
            (Or.inr (ne_of_gt hy.1))).continuousWithinAt
        · unfold hannKern
          refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
          exact (continuous_hannRamp L).continuousOn.comp
            (Real.continuousOn_log.neg.mono fun y hy ↦ ne_of_gt hy.1) (Set.mapsTo_univ _ _)
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy.1]
      have hre : ((σ : ℂ) - 1).re = σ - 1 := by simp
      rw [hre]
      unfold hannKern
      rw [Complex.norm_real, Real.norm_of_nonneg (hannRamp_nonneg hL)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hy.1.le _) (hannRamp_le_one hL)
  have h2 : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) - 1) • hannKern L y)
      (Set.Ioi 1) volume := by
    refine (integrableOn_zero (s := Set.Ioi (1 : ℝ))).congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    unfold hannKern
    have hlog : -Real.log y ≤ 0 := neg_nonpos.mpr (Real.log_nonneg (le_of_lt hy))
    rw [hannRamp_of_nonpos hL hlog, Complex.ofReal_zero, smul_zero]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact h1.union h2

theorem mellin_hannKern {L : ℝ} (hL : 0 < L) {s : ℂ} (hs : 0 < s.re) :
    mellin (hannKern L) s = hannLaplace L s / s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  set a : ℝ := Real.exp (-L)
  have ha_pos : 0 < a := Real.exp_pos (-L)
  have ha_lt1 : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htail_zero : ∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (s - 1) • hannKern L y = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    unfold hannKern
    rw [hannRamp_of_nonpos hL (neg_nonpos.mpr (Real.log_nonneg (le_of_lt hy))),
      Complex.ofReal_zero, smul_zero]
  have hconv : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • hannKern L y) (Set.Ioi 0) volume := by
    have hmc : IntegrableOn (fun y : ℝ ↦ ‖(y : ℂ) ^ ((s.re : ℂ) - 1) • hannKern L y‖)
        (Set.Ioi 0) volume := (mellinConvergent_hannKern hL hs).norm
    refine Integrable.mono' hmc ?_ ?_
    · have hmeas_kern : AEStronglyMeasurable (hannKern L) (volume.restrict (Set.Ioi 0)) := by
        have hcont : ContinuousOn (hannKern L) (Set.Ioi 0) := by
          unfold hannKern
          exact Complex.continuous_ofReal.continuousOn.comp
            ((continuous_hannRamp L).continuousOn.comp
              (Real.continuousOn_log.neg.mono fun y hy ↦ ne_of_gt hy) (Set.mapsTo_univ _ _))
            (Set.mapsTo_univ _ _)
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      have hmeas_pow : AEStronglyMeasurable (fun y : ℝ ↦ (y : ℂ) ^ (s - 1))
          (volume.restrict (Set.Ioi 0)) := by
        have hcont : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1)) (Set.Ioi 0) := fun y hy ↦
          (Complex.continuousAt_ofReal_cpow_const y (s - 1)
            (Or.inr (ne_of_gt hy))).continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      exact hmeas_pow.smul hmeas_kern
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
        Complex.sub_re, Complex.one_re, Complex.ofReal_re, le_rfl]
  have hsplit : mellin (hannKern L) s =
      ∫ y in Set.Ioc (0 : ℝ) 1, (y : ℂ) ^ (s - 1) • hannKern L y := by
    unfold mellin
    rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
      setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (hconv.mono_set Set.Ioc_subset_Ioi_self)
        (hconv.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      htail_zero, add_zero]
  rw [hsplit, ← intervalIntegral.integral_of_le zero_le_one]
  have h01 : IntervalIntegrable (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • hannKern L y) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hconv.mono_set Set.Ioc_subset_Ioi_self)
  have h0a := h01.mono_set (uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact ⟨ha_pos.le, ha_lt1.le⟩))
  have ha1 := h01.mono_set (uIcc_subset_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact ⟨ha_pos.le, ha_lt1.le⟩) right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals h0a ha1]
  have hpart1 : ∫ y in (0 : ℝ)..a, (y : ℂ) ^ (s - 1) • hannKern L y =
      Complex.exp (-(L : ℂ) * s) / s := by
    have hcongr : ∫ y in (0 : ℝ)..a, (y : ℂ) ^ (s - 1) • hannKern L y =
        ∫ y in (0 : ℝ)..a, (y : ℂ) ^ (s - 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with y hy
      rw [uIoc_of_le ha_pos.le] at hy
      have hlog : L ≤ -Real.log y := by
        have := Real.log_le_log hy.1 hy.2
        rw [Real.log_exp] at this; linarith
      simp [hannKern, hannRamp_of_ge hL hlog]
    rw [hcongr]
    have hG_cont : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ s / s) (Set.Icc 0 a) := by
      refine ContinuousOn.div_const (f := fun y : ℝ ↦ (y : ℂ) ^ s) (fun y _ ↦ ?_) s
      by_cases hy0 : y = 0
      · subst hy0
        have hc : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ s) 0 := by
          rw [ContinuousAt, Complex.ofReal_zero, Complex.zero_cpow hs0, Metric.tendsto_nhds]
          intro ε hε
          set δ : ℝ := (ε / Real.exp (|s.im| * π)) ^ (s.re⁻¹)
          have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun t ht ↦ ?_
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
          rw [dist_zero_right]
          by_cases ht0 : t = 0
          · simpa [ht0, Complex.zero_cpow hs0] using hε
          · have habs_pos : 0 < |t| := abs_pos.mpr ht0
            have hbd : ‖(t : ℂ) ^ s‖ ≤ |t| ^ s.re * Real.exp (|s.im| * π) := by
              rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0),
                Complex.norm_exp,
                Complex.mul_re, Complex.log_re, Complex.log_im, Complex.norm_real,
                Real.norm_eq_abs, Real.exp_sub, Real.rpow_def_of_pos habs_pos,
                mul_comm (Real.log |t|) s.re, div_eq_mul_inv, ← Real.exp_neg]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
              calc -((t : ℂ).arg * s.im) ≤ |(t : ℂ).arg * s.im| := neg_le_abs _
                _ = |(t : ℂ).arg| * |s.im| := abs_mul _ _
                _ ≤ π * |s.im| :=
                    mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)
                _ = |s.im| * π := mul_comm _ _
            have hlt : |t| ^ s.re < ε / Real.exp (|s.im| * π) := by
              have h1 := Real.rpow_lt_rpow (abs_nonneg t) ht hs
              rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hs.ne', Real.rpow_one] at h1
            calc ‖(t : ℂ) ^ s‖ ≤ |t| ^ s.re * Real.exp (|s.im| * π) := hbd
              _ < (ε / Real.exp (|s.im| * π)) * Real.exp (|s.im| * π) :=
                  mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
              _ = ε := div_mul_cancel₀ ε (Real.exp_pos _).ne'
        exact hc.continuousWithinAt
      · exact (Complex.continuousAt_ofReal_cpow_const y s (Or.inr hy0)).continuousWithinAt
    have h1 : (a : ℂ) ^ s = Complex.exp (-(L : ℂ) * s) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha_pos.ne'),
        ← Complex.ofReal_log ha_pos.le]
      simp only [a, Real.log_exp]; congr 1; push_cast; ring
    have h0 : (0 : ℂ) ^ s = 0 := Complex.zero_cpow hs0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f' := fun y : ℝ ↦ (y : ℂ) ^ (s - 1)) ha_pos.le hG_cont
      (fun y hy ↦ by
        have hc : HasDerivAt (fun z : ℂ ↦ z ^ s) (s * (y : ℂ) ^ (s - 1)) (y : ℂ) := by
          simpa using (hasDerivAt_id (y : ℂ)).cpow_const (Or.inl (by simp [hy.1]))
        have hcomp := hc.comp_ofReal.div_const s
        convert hcomp using 1
        field_simp [hs0])
      (h0a.congr (fun y hy ↦ by
        rw [uIoc_of_le ha_pos.le] at hy
        have hlog : L ≤ -Real.log y := by
          have := Real.log_le_log hy.1 hy.2; rw [Real.log_exp] at this; linarith
        simp [hannKern, hannRamp_of_ge hL hlog]))
    simpa [h1, h0] using hftc
  have hpart2 : ∫ y in a..1, (y : ℂ) ^ (s - 1) • hannKern L y =
      -Complex.exp (-(L : ℂ) * s) / s + hannLaplace L s / s := by
    set F : ℝ → ℂ := fun y ↦ ((y : ℂ) ^ s / s) * hannKern L y
    have hF_cont : ContinuousOn F (Set.Icc a 1) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.div_const (f := fun y : ℝ ↦ (y : ℂ) ^ s)
          (fun y (hy : y ∈ Set.Icc a 1) ↦
            (Complex.continuousAt_ofReal_cpow_const y s
              (Or.inr (ne_of_gt (ha_pos.trans_le hy.1)))).continuousWithinAt) s
      · unfold hannKern
        exact Complex.continuous_ofReal.continuousOn.comp
          ((continuous_hannRamp L).continuousOn.comp
            (Real.continuousOn_log.neg.mono fun y hy ↦ ne_of_gt (ha_pos.trans_le hy.1))
            (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
    have hF_deriv : ∀ y ∈ Set.Ioo a 1,
        HasDerivAt F ((y : ℂ) ^ (s - 1) * hannKern L y -
          ((y : ℂ) ^ (s - 1) / s) * ((hannWeight L (-Real.log y) : ℝ) : ℂ)) y := by
      intro y hy
      have hy_pos : 0 < y := ha_pos.trans hy.1
      have hly0 : 0 < -Real.log y := neg_pos.mpr (Real.log_neg hy_pos hy.2)
      have hlyL : -Real.log y < L := by
        have := Real.log_lt_log ha_pos hy.1
        rw [Real.log_exp] at this; linarith
      have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ s / s) ((y : ℂ) ^ (s - 1)) y := by
        have hc : HasDerivAt (fun z : ℂ ↦ z ^ s) (s * (y : ℂ) ^ (s - 1)) (y : ℂ) := by
          simpa using (hasDerivAt_id (y : ℂ)).cpow_const (Or.inl (by simp [hy_pos]))
        have hcomp := (hc.comp_ofReal).div_const s
        convert hcomp using 1
        field_simp [hs0]
      have hd2 : HasDerivAt (hannKern L)
          (-((y : ℂ)⁻¹) * ((hannWeight L (-Real.log y) : ℝ) : ℂ)) y := by
        have hlog : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-(y⁻¹)) y :=
          (Real.hasDerivAt_log hy_pos.ne').neg
        have hramp : HasDerivAt (hannRamp L ∘ fun t : ℝ ↦ -Real.log t)
            (hannWeight L (-Real.log y) * (-(y⁻¹))) y :=
          (hasDerivAt_hannRamp hly0 hlyL).comp y hlog
        have hof := hramp.ofReal_comp
        unfold hannKern
        convert hof using 1
        · rfl
        · push_cast; ring
      have hmul := hd1.mul hd2
      have hpow_mul : (y : ℂ) ^ s * (y : ℂ)⁻¹ = (y : ℂ) ^ (s - 1) := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
          Complex.cpow_neg_one]
      convert hmul using 1
      linear_combination ((hannWeight L (-Real.log y) : ℝ) : ℂ) / s * hpow_mul
    have hcont_w : ContinuousOn (fun y : ℝ ↦
        ((y : ℂ) ^ (s - 1) / s) * ((hannWeight L (-Real.log y) : ℝ) : ℂ)) (Set.Icc a 1) := by
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.div_const (f := fun y : ℝ ↦ (y : ℂ) ^ (s - 1))
          (fun y (hy : y ∈ Set.Icc a 1) ↦
            (Complex.continuousAt_ofReal_cpow_const y (s - 1)
              (Or.inr (ne_of_gt (ha_pos.trans_le hy.1)))).continuousWithinAt) s
      · exact Complex.continuous_ofReal.continuousOn.comp
          ((continuous_hannWeight L).continuousOn.comp
            (Real.continuousOn_log.neg.mono fun y hy ↦ ne_of_gt (ha_pos.trans_le hy.1))
            (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
    have hint_diff : IntervalIntegrable (fun y : ℝ ↦
        (y : ℂ) ^ (s - 1) * hannKern L y -
          ((y : ℂ) ^ (s - 1) / s) * ((hannWeight L (-Real.log y) : ℝ) : ℂ)) volume a 1 := by
      exact (ha1.congr (fun y _ ↦ by simp [smul_eq_mul])).sub
        (hcont_w.intervalIntegrable_of_Icc ha_lt1.le)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_lt1.le hF_cont hF_deriv
      hint_diff
    have hF1 : F 1 = 0 := by simp [F, hannKern, hannRamp_of_nonpos hL le_rfl]
    have hFa : F a = Complex.exp (-(L : ℂ) * s) / s := by
      have h1 : (a : ℂ) ^ s = Complex.exp (-(L : ℂ) * s) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha_pos.ne'),
          ← Complex.ofReal_log ha_pos.le]
        simp only [a, Real.log_exp]; congr 1; push_cast; ring
      change ((a : ℂ) ^ s / s) * ((hannRamp L (-Real.log a) : ℝ) : ℂ) =
        Complex.exp (-(L : ℂ) * s) / s
      rw [h1, show -Real.log a = L by simp [a], hannRamp_of_ge hL le_rfl]
      simp
    have hsub_int : ∫ y in a..1, ((y : ℂ) ^ (s - 1) / s) * ((hannWeight L (-Real.log y) : ℝ) : ℂ) =
        hannLaplace L s / s := by
      have hsubst := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := L)
        (f := fun u : ℝ ↦ Real.exp (-u)) (f' := fun u : ℝ ↦ -Real.exp (-u))
        (g := fun y : ℝ ↦ ((y : ℂ) ^ (s - 1) / s) * ((hannWeight L (-Real.log y) : ℝ) : ℂ))
        (fun u _ ↦ by simpa using (hasDerivAt_neg u).exp)
        (Real.continuous_exp.comp continuous_neg).neg.continuousOn
        (hcont_w.mono fun y (hy : y ∈ (fun u : ℝ ↦ Real.exp (-u)) '' uIcc 0 L) ↦ by
          rcases hy with ⟨u, hu, rfl⟩
          rw [uIcc_of_le hL.le] at hu
          exact ⟨Real.exp_le_exp.mpr (by linarith [hu.2]),
            Real.exp_le_one_iff.mpr (by linarith [hu.1])⟩)
      simp only [neg_zero, Real.exp_zero] at hsubst
      rw [show Real.exp (-L) = a from rfl, intervalIntegral.integral_symm a 1] at hsubst
      have hinner : ∫ u in (0 : ℝ)..L, (-Real.exp (-u)) •
          ((((Real.exp (-u) : ℝ) : ℂ) ^ (s - 1) / s) *
            ((hannWeight L (-Real.log (Real.exp (-u))) : ℝ) : ℂ)) =
          -(hannLaplace L s / s) := by
        unfold hannLaplace
        rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [Real.log_exp, neg_neg, Complex.real_smul, Complex.ofReal_neg]
        have hpow : ((Real.exp (-u) : ℝ) : ℂ) * ((Real.exp (-u) : ℝ) : ℂ) ^ (s - 1) =
            Complex.exp (-s * (u : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
            ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_exp,
            ← Complex.exp_add]
          congr 1; push_cast; ring
        linear_combination -((hannWeight L u : ℝ) : ℂ) / s * hpow
      dsimp only [Function.comp_def] at hsubst
      rw [hinner] at hsubst
      exact neg_inj.mp hsubst.symm
    rw [intervalIntegral.integral_sub (ha1.congr (fun y _ ↦ by simp [smul_eq_mul]))
      (hcont_w.intervalIntegrable_of_Icc ha_lt1.le), hF1, hFa, zero_sub, hsub_int] at hftc
    have hsmul : ∫ y in a..1, (y : ℂ) ^ (s - 1) • hannKern L y =
        ∫ y in a..1, (y : ℂ) ^ (s - 1) * hannKern L y := by
      refine intervalIntegral.integral_congr fun y _ ↦ by simp [smul_eq_mul]
    rw [hsmul]
    linear_combination hftc
  rw [hpart1, hpart2]; ring

theorem verticalIntegrable_hannLaplace_div {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ) :
    VerticalIntegrable (fun s ↦ hannLaplace L s / s) σ := by
  unfold VerticalIntegrable
  set ω : ℝ := 2 * π / L
  have hω_pos : 0 < ω := by positivity
  set T : ℝ := max 1 (2 * ω)
  have hT_ge1 : 1 ≤ T := le_max_left 1 _
  have hT_ge2ω : 2 * ω ≤ T := le_max_right 1 _
  have hT_pos : 0 < T := by linarith
  set C : ℝ := max (1 / σ * (1 + T ^ 2)) (64 * π ^ 2 / (3 * L ^ 3))
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  have hdom : Integrable (fun t : ℝ ↦ C / (1 + t ^ 2)) :=
    (integrable_inv_one_add_sq.const_mul C).congr
      (Filter.Eventually.of_forall fun t ↦ by ring)
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous (fun t : ℝ ↦ hannLaplace L ((σ : ℂ) + (t : ℂ) * I) /
        ((σ : ℂ) + (t : ℂ) * I)) := by
      refine Continuous.div ?_ ?_ fun t h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      · exact (differentiable_hannLaplace hL).continuous.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      · exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact hcont.aestronglyMeasurable
  · filter_upwards with t
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = t := by simp [s]
    by_cases ht : |t| ≤ T
    · have h1 : ‖hannLaplace L s / s‖ ≤ 1 / σ := by
        rw [norm_div]
        have hnum := norm_hannLaplace_le_of_re_nonneg hL (hs_re ▸ hσ.le)
        have hden : σ ≤ ‖s‖ := by
          calc σ = |s.re| := by rw [hs_re, abs_of_pos hσ]
            _ ≤ ‖s‖ := Complex.abs_re_le_norm s
        exact div_le_div₀ zero_le_one hnum hσ hden
      have h2 : 1 + t ^ 2 ≤ 1 + T ^ 2 := by
        have : t ^ 2 ≤ T ^ 2 := by nlinarith [sq_abs t, abs_nonneg t, ht]
        linarith
      calc ‖hannLaplace L s / s‖ ≤ 1 / σ := h1
        _ = (1 / σ * (1 + T ^ 2)) / (1 + T ^ 2) := by
            field_simp [show (1 + T ^ 2 : ℝ) ≠ 0 by positivity]
        _ ≤ C / (1 + t ^ 2) :=
            div_le_div₀ hC_nn (le_max_left _ _) (by positivity) h2
    · push Not at ht
      have htω : ω < |s.im| := by rw [hs_im]; linarith
      have hdec := norm_hannLaplace_div_le_of_re_nonneg hL (hs_re ▸ hσ.le) htω
      rw [hs_im] at hdec
      have ht_gt1 : 1 < |t| := lt_of_le_of_lt hT_ge1 ht
      have ht2_gt1 : 1 < t ^ 2 := by nlinarith [sq_abs t, ht_gt1]
      have hsq : (3 / 4 : ℝ) * t ^ 2 ≤ t ^ 2 - ω ^ 2 := by
        have h1 : 4 * ω ^ 2 ≤ t ^ 2 := by
          have h2 : 2 * ω < |t| := lt_of_le_of_lt hT_ge2ω ht
          nlinarith [sq_abs t, hω_pos]
        linarith
      have hden_pos : 0 < (3 / 4 : ℝ) * t ^ 2 := by positivity
      have h1 : ‖hannLaplace L s / s‖ ≤ (32 * π ^ 2 / (3 * L ^ 3)) / t ^ 4 := by
        calc ‖hannLaplace L s / s‖
            ≤ (8 * π ^ 2 / L ^ 3) / (t ^ 2 * (t ^ 2 - ω ^ 2)) := hdec
          _ ≤ (8 * π ^ 2 / L ^ 3) / (t ^ 2 * ((3 / 4 : ℝ) * t ^ 2)) :=
              div_le_div_of_nonneg_left (by positivity)
                (mul_pos (by linarith) hden_pos)
                (mul_le_mul_of_nonneg_left hsq (sq_nonneg t))
          _ = (32 * π ^ 2 / (3 * L ^ 3)) / t ^ 4 := by ring
      have ht4_ge : 1 + t ^ 2 ≤ 2 * t ^ 4 := by nlinarith [ht2_gt1]
      calc ‖hannLaplace L s / s‖ ≤ (32 * π ^ 2 / (3 * L ^ 3)) / t ^ 4 := h1
        _ = (64 * π ^ 2 / (3 * L ^ 3)) / (2 * t ^ 4) := by ring
        _ ≤ (64 * π ^ 2 / (3 * L ^ 3)) / (1 + t ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) ht4_ge
        _ ≤ C / (1 + t ^ 2) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Mellin inversion for the Hann ramp kernel on any vertical line `Re s = σ > 0`. -/
theorem mellinInv_hannLaplace_div {L σ y : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hy : 0 < y) :
    mellinInv σ (fun s ↦ hannLaplace L s / s) y = hannKern L y := by
  have heq : ∀ t : ℝ,
      mellin (hannKern L) ((σ : ℂ) + (t : ℂ) * I) =
        hannLaplace L ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I) := fun t ↦
    mellin_hannKern hL (by simp [hσ])
  have hvi : VerticalIntegrable (mellin (hannKern L)) σ :=
    (verticalIntegrable_hannLaplace_div hL hσ).congr
      (Filter.Eventually.of_forall fun t ↦ (heq t).symm)
  have hcont : ContinuousAt (hannKern L) y := by
    unfold hannKern
    exact Complex.continuous_ofReal.continuousAt.comp
      ((continuous_hannRamp L).continuousAt.comp (Real.continuousAt_log hy.ne').neg)
  have hinv := mellinInv_mellin_eq σ (hannKern L) hy (mellinConvergent_hannKern hL hσ) hvi hcont
  rw [← hinv]
  unfold mellinInv
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [heq t]

/-- **Smoothed Perron formula for Chebyshev's `ψ` with the Hann kernel**:
for `0 < L` and `1 ≤ x`,
`∫_0^L ψ(x e^{-u}) φ_L(u) du = (1 / 2π) ∫_ℝ x^{2 + it} (-ζ'/ζ(2 + it)) Φ_L(2 + it) / (2 + it) dt`.
-/
theorem hann_perron_formula {L x : ℝ} (hL : 0 < L) (hx : 1 ≤ x) :
    ((∫ u in (0 : ℝ)..L, Chebyshev.psi (x * Real.exp (-u)) * hannWeight L u : ℝ) : ℂ) =
      (1 / (2 * (π : ℂ))) *
        ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
          (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
          (hannLaplace L ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)) := by
  have hx_pos : 0 < x := by linarith
  set f : ℂ → ℂ := fun s ↦ hannLaplace L s / s
  have hvi : VerticalIntegrable f 2 := verticalIntegrable_hannLaplace_div hL (by norm_num)
  set g : ℕ → ℝ → ℂ := fun n t ↦
    ((Λ n : ℝ) : ℂ) * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
      f ((2 : ℂ) + (t : ℂ) * I))
  have hg_zero : ∀ t : ℝ, g 0 t = 0 := fun t ↦ by simp [g]
  have hint : ∀ n : ℕ, Integrable (g n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [g, ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul]
      exact integrable_zero _ _ _
    · have hyn : 0 < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx_pos
      simpa only [g, smul_eq_mul, Complex.ofReal_ofNat] using
        (hvi.integrable_cpow_smul hyn).const_mul ((Λ n : ℝ) : ℂ)
  have hnorm : ∀ n : ℕ, ∫ t : ℝ, ‖g n t‖ =
      x ^ (2 : ℝ) * (‖((Λ n : ℝ) : ℂ)‖ / (n : ℝ) ^ (2 : ℝ)) *
        ∫ t : ℝ, ‖f ((2 : ℂ) + (t : ℂ) * I)‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hyn : 0 < (n : ℝ) / x := div_pos hn_pos hx_pos
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [g, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hyn]
      have hre : (-((2 : ℂ) + (t : ℂ) * I)).re = -(2 : ℝ) := by simp
      rw [hre, Real.rpow_neg hyn.le, Real.div_rpow hn_pos.le hx_pos.le]
      field_simp [hn_pos.ne', hx_pos.ne']
  have hsum_lam : Summable fun n : ℕ ↦ ‖((Λ n : ℝ) : ℂ)‖ / (n : ℝ) ^ (2 : ℝ) := by
    have hs : LSeriesSummable (fun n ↦ (Λ n : ℂ)) (2 : ℂ) :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp)
    refine hs.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  have hsum_int : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖g n t‖ := by
    simpa only [hnorm] using (hsum_lam.mul_left (x ^ (2 : ℝ))).mul_right _
  have hkey := hasSum_integral_of_summable_integral_norm hint hsum_int
  have hterm : ∀ n : ℕ, ∫ t : ℝ, g n t =
      (2 * (π : ℂ)) * (((Λ n : ℝ) : ℂ) * hannKern L ((n : ℝ) / x)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g]
    · have hyn : 0 < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx_pos
      have hinv := mellinInv_hannLaplace_div hL (by norm_num : (0 : ℝ) < 2) hyn
      unfold mellinInv at hinv
      simp only [smul_eq_mul, Complex.ofReal_ofNat, Complex.real_smul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat] at hinv
      have h2pi : (2 * (π : ℂ)) ≠ 0 := by
        exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      have hint_eq : ∫ t : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
            f ((2 : ℂ) + (t : ℂ) * I) = (2 * (π : ℂ)) * hannKern L ((n : ℝ) / x) := by
        have h1 := congrArg (fun z : ℂ ↦ (2 * (π : ℂ)) * z) hinv
        simpa [f, mul_assoc, h2pi] using h1
      simp only [g, integral_const_mul, hint_eq]
      ring
  have hfin_sum' :
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ((Λ n : ℝ) : ℂ) * hannKern L ((n : ℝ) / x) =
        ((∫ u in (0 : ℝ)..L, Chebyshev.psi (x * Real.exp (-u)) * hannWeight L u : ℝ) : ℂ) := by
    rw [hann_chebyshevPsi_eq_sum hL hx_pos, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
    have hlog : -Real.log ((n : ℝ) / x) = Real.log (x / (n : ℝ)) := by
      rw [Real.log_div hn_pos.ne' hx_pos.ne', Real.log_div hx_pos.ne' hn_pos.ne']; ring
    simp [hannKern, hlog]
  have hhasSum_lhs : HasSum (fun n : ℕ ↦ ((Λ n : ℝ) : ℂ) * hannKern L ((n : ℝ) / x))
      ((∫ u in (0 : ℝ)..L, Chebyshev.psi (x * Real.exp (-u)) * hannWeight L u : ℝ) : ℂ) := by
    rw [← hfin_sum']
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hgt : x < (n : ℝ) := by
        have hnotle : ¬ (n ≤ ⌊x⌋₊) :=
          fun hle ↦ hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩)
        exact lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast Nat.lt_of_not_ge hnotle)
      have hlog : -Real.log ((n : ℝ) / x) ≤ 0 :=
        neg_nonpos.mpr (Real.log_nonneg ((one_le_div hx_pos).mpr hgt.le))
      simp [hannKern, hannRamp_of_nonpos hL hlog]
  have htsum_pt : ∀ t : ℝ, (∑' n : ℕ, g n t) =
      (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
        (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
        f ((2 : ℂ) + (t : ℂ) * I) := by
    intro t
    set s : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hs_re : 1 < s.re := by simp [s]
    have hLval : LSeries (fun n ↦ (Λ n : ℂ)) s = -logDeriv riemannZeta s := by
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re]
      simp [logDeriv_apply, neg_div]
    have hterm_eq : ∀ n : ℕ,
        g n t = (x : ℂ) ^ s * f s * LSeries.term (fun k ↦ (Λ k : ℂ)) s n := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [g, LSeries.term]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hyn_pos : 0 < (n : ℝ) / x := div_pos hn_pos hx_pos
        have hcpow : (((n : ℝ) / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s / (n : ℂ) ^ s := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hyn_pos.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
            Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
            ← Complex.exp_sub, ← Complex.ofReal_log hyn_pos.le,
            ← Complex.ofReal_log hx_pos.le, ← Complex.ofReal_natCast,
            ← Complex.ofReal_log hn_pos.le, Real.log_div hn_pos.ne' hx_pos.ne']
          congr 1; push_cast; ring
        simp only [g, s, LSeries.term_of_ne_zero hn, hcpow]
        ring
    simp_rw [hterm_eq, tsum_mul_left]
    rw [← LSeries, hLval]
    ring
  have hkey' : HasSum (fun n : ℕ ↦ ((Λ n : ℝ) : ℂ) * hannKern L ((n : ℝ) / x))
      ((1 / (2 * (π : ℂ))) * ∫ t : ℝ, ∑' n : ℕ, g n t) := by
    have h2pi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    have h1 := hkey.mul_left (1 / (2 * (π : ℂ)))
    convert h1 using 1
    ext n
    rw [hterm n]
    field_simp [h2pi]
  have heq := hhasSum_lhs.unique hkey'
  rw [heq]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ htsum_pt t)

end

end ExplicitPrimeAbundancy
