/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.SemilinearHeat.Asymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Global Exponential Stability of Bistable Traveling-Wave Fronts (Fife--McLeod 1977)

This module proves unconditional global exponential stability of monotone bistable traveling-wave
fronts for one-dimensional semilinear heat equations
$$\partial_t u - \partial_{xx} u = f(u)$$
on $[0, \infty) \times \mathbb{R}$, following Chen's (1997) elementary squeezing proof of the
Fife--McLeod (1977) theorem. Given any compact-interval bistable nonlinearity `f` with unstable
threshold `η ∈ (0, 1)`, any monotone unit-interval traveling wave `(c, U)`, and any `[0, 1]`-valued
global mild (Duhamel) solution `u` with separated initial data
($\limsup_{x \to -\infty} u_0(x) < \eta < \liminf_{x \to +\infty} u_0(x)$), there exist a unique
asymptotic shift $x_0 \in \mathbb{R}$ and constants $K, \omega > 0$ such that
$$|u(t, x) - U(x - c t - x_0)| \le K e^{-\omega t} \qquad (t \ge 0,\; x \in \mathbb{R}).$$
All declarations live in `TauCeti.PDE`.

## Main declarations

* `IsGlobalDuhamelSolution.exp_mul_heatCauchyPotential_sub_le`: shifted-Duhamel strict kernel lower
  bound comparing two global Duhamel solutions with ordered shifted reactions.
* `heatCauchyPotential_one_ge_of_measure_ge`: explicit Gaussian lower bound for the unit-time heat
  semigroup from a positive-measure lower bound on a unit interval.
* `exists_exp_convergence_to_travelingWave`,
  `exists_exp_convergence_to_travelingWave_of_limsup_liminf`,
  `exists_exp_convergence_to_travelingWave_of_tendsto`: Fife--McLeod global exponential convergence
  to a shifted traveling wave for separated initial data.
* `shift_unique_of_exp_convergence`: uniqueness of the asymptotic wave shift `x₀`.
* `exists_huxley_exp_convergence_witness`, `exists_huxley_vanishing_harvest_invasion_witness`,
  `not_exp_convergence_of_zero_solution`: concrete non-vacuity and sharpness witnesses on the
  Allee cubic / Huxley wave.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Real Set Filter Topology ODE
open scoped NNReal Interval

/-! ### Section 1: Shifted-Duhamel Kernel Lower Bound and Unit-Time Gaussian Estimate -/

section ShiftedKernelLowerBound

private lemma integrable_heatKernel_one_mul_bdd {g : ℝ → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (t x : ℝ) :
    Integrable (fun y : ℝ ↦ TauCeti.heatKernel 1 y * g (x - √t * y)) volume := by
  by_cases ht : √t = 0
  · simpa only [ht, zero_mul, sub_zero] using
      (TauCeti.integrable_heatKernel (E := ℝ) one_pos).mul_const (g x)
  · have hmap : QuasiMeasurePreserving (fun y : ℝ ↦ x - √t * y) volume volume :=
      (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure ℝ) x).comp
        (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ht)
    refine ((TauCeti.integrable_heatKernel (E := ℝ) one_pos).mul_const M).mono'
      (((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.aestronglyMeasurable).mul
        (hg.comp_quasiMeasurePreserving hmap)) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos y).le]
    exact mul_le_mul_of_nonneg_left (hM _) (TauCeti.heatKernel_pos one_pos y).le

private lemma heatCauchyPotential_sub_bdd {g₁ g₂ : ℝ → ℝ} {M₁ M₂ : ℝ}
    (hg₁ : StronglyMeasurable g₁) (hM₁ : ∀ y, |g₁ y| ≤ M₁)
    (hg₂ : StronglyMeasurable g₂) (hM₂ : ∀ y, |g₂ y| ≤ M₂) (t x : ℝ) :
    TauCeti.heatCauchyPotential (fun y ↦ g₂ y - g₁ y) t x =
      TauCeti.heatCauchyPotential g₂ t x - TauCeti.heatCauchyPotential g₁ t x := by
  simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul, mul_sub]
  exact integral_sub (integrable_heatKernel_one_mul_bdd hg₂.aestronglyMeasurable hM₂ t x)
    (integrable_heatKernel_one_mul_bdd hg₁.aestronglyMeasurable hM₁ t x)

private lemma intervalIntegrable_exp_heatCauchyPotential' {g : ℝ → ℝ → ℝ} {K t T M : ℝ}
    (hg_m : StronglyMeasurable (Function.uncurry g))
    (hg_b : ∀ s ∈ Icc 0 T, ∀ y, |g s y| ≤ M) (ht0 : 0 ≤ t) (htT : t ≤ T) (x : ℝ) :
    IntervalIntegrable (fun s ↦ Real.exp (-K * (t - s)) *
      TauCeti.heatCauchyPotential (g s) (t - s) x) volume 0 t := by
  have hi0 : IntervalIntegrable (fun s ↦ TauCeti.heatCauchyPotential (g s) (t - s) x)
      volume 0 t := by
    rcases ht0.eq_or_lt with rfl | ht_pos
    · simp
    have hi := TauCeti.intervalIntegrable_heatKernel_convolution (E := ℝ) (F := ℝ) (M := M) hg_m
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ae_of_all _ fun y ↦ by
        simpa [Real.norm_eq_abs] using hg_b s ⟨hs.1.le, hs.2.le.trans htT⟩ y)) ht_pos x
    refine ⟨hi.1.congr ?_, by rw [Ioc_eq_empty (not_lt.mpr ht_pos.le)]; exact integrableOn_empty⟩
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      (TauCeti.heatCauchyPotential_eq_convolution (g s) (sub_pos.mpr hs.2) x).symm
  exact hi0.continuousOn_mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn

/-- **Shifted-Duhamel strict kernel lower bound.** If `u` and `v` are global Duhamel solutions of
`∂_t u - ∂_{xx} u = F₁(t, x, u)` and `∂_t v - ∂_{xx} v = F₂(t, x, v)` whose shifted reactions are
ordered along `(u, v)` on `(0, t) × ℝ`,
$$F_1(s, y, u(s, y)) + K\, u(s, y) \le F_2(s, y, v(s, y)) + K\, v(s, y),$$
then for every `x ∈ ℝ`,
$$e^{-K t}\, (S(t)(v_0 - u_0))(x) \le v(t, x) - u(t, x).$$ -/
theorem IsGlobalDuhamelSolution.exp_mul_heatCauchyPotential_sub_le
    {F₁ F₂ : ℝ → ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {K t : ℝ}
    (hu : IsGlobalDuhamelSolution F₁ u₀ u) (hv : IsGlobalDuhamelSolution F₂ v₀ v) (ht : 0 ≤ t)
    (hrhs : ∀ s ∈ Ioo 0 t, ∀ y : ℝ, F₁ s y (u s y) + K * u s y ≤ F₂ s y (v s y) + K * v s y)
    (x : ℝ) :
    Real.exp (-K * t) * TauCeti.heatCauchyPotential (fun y ↦ v₀ y - u₀ y) t x ≤ v t x - u t x := by
  obtain ⟨M₀, hM₀⟩ := hu.bdd_initial
  obtain ⟨M₁, hM₁⟩ := hv.bdd_initial
  have hu_sh := (isGlobalDuhamelSolution_iff_shiftedDuhamel K hu.stronglyMeasurable_initial
    ⟨M₀, hM₀⟩ hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1).mp hu t ht x
  have hv_sh := (isGlobalDuhamelSolution_iff_shiftedDuhamel K hv.stronglyMeasurable_initial
    ⟨M₁, hM₁⟩ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1).mp hv t ht x
  rw [hu_sh, hv_sh, shiftedDuhamelOp_def, shiftedDuhamelOp_def]
  set g₁ : ℝ → ℝ → ℝ := fun s y ↦ F₁ s y (u s y) + K * u s y
  set g₂ : ℝ → ℝ → ℝ := fun s y ↦ F₂ s y (v s y) + K * v s y
  obtain ⟨Mu, hMu⟩ := hu.2.1 (t + 1) (by linarith)
  obtain ⟨Mv, hMv⟩ := hv.2.1 (t + 1) (by linarith)
  obtain ⟨MF₁, hMF₁⟩ := hu.2.2.2.1 (t + 1) (by linarith)
  obtain ⟨MF₂, hMF₂⟩ := hv.2.2.2.1 (t + 1) (by linarith)
  have hg₁_m : StronglyMeasurable (Function.uncurry g₁) := hu.2.2.1.add (hu.1.const_mul K)
  have hg₂_m : StronglyMeasurable (Function.uncurry g₂) := hv.2.2.1.add (hv.1.const_mul K)
  have hg₁_b : ∀ s ∈ Icc 0 (t + 1), ∀ y, |g₁ s y| ≤ MF₁ + |K| * max Mu 0 := fun s hs y ↦ by
    have h1 := hMF₁ s hs y; have h2 := (hMu s hs y).trans (le_max_left Mu 0)
    calc |F₁ s y (u s y) + K * u s y| ≤ |F₁ s y (u s y)| + |K * u s y| := abs_add_le _ _
      _ = |F₁ s y (u s y)| + |K| * |u s y| := by rw [abs_mul]
      _ ≤ MF₁ + |K| * max Mu 0 := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg K))
  have hg₂_b : ∀ s ∈ Icc 0 (t + 1), ∀ y, |g₂ s y| ≤ MF₂ + |K| * max Mv 0 := fun s hs y ↦ by
    have h1 := hMF₂ s hs y; have h2 := (hMv s hs y).trans (le_max_left Mv 0)
    calc |F₂ s y (v s y) + K * v s y| ≤ |F₂ s y (v s y)| + |K * v s y| := abs_add_le _ _
      _ = |F₂ s y (v s y)| + |K| * |v s y| := by rw [abs_mul]
      _ ≤ MF₂ + |K| * max Mv 0 := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg K))
  have hint_le :
      (∫ s in (0 : ℝ)..t,
        Real.exp (-K * (t - s)) * TauCeti.heatCauchyPotential (g₁ s) (t - s) x) ≤
      (∫ s in (0 : ℝ)..t,
        Real.exp (-K * (t - s)) * TauCeti.heatCauchyPotential (g₂ s) (t - s) x) := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine setIntegral_mono_ae_restrict
      (intervalIntegrable_exp_heatCauchyPotential' hg₁_m hg₁_b ht (by linarith) x).1
      (intervalIntegrable_exp_heatCauchyPotential' hg₂_m hg₂_b ht (by linarith) x).1 ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      mul_le_mul_of_nonneg_left (heatCauchyPotential_mono
        (hg₁_m.comp_measurable measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ (hg₁_b s ⟨hs.1.le, by linarith [hs.2]⟩))
        (hg₂_m.comp_measurable measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ (hg₂_b s ⟨hs.1.le, by linarith [hs.2]⟩))
        (hrhs s hs) (t - s) x) (Real.exp_pos _).le
  rw [heatCauchyPotential_sub_bdd hu.stronglyMeasurable_initial hM₀
    hv.stronglyMeasurable_initial hM₁]
  linarith

private lemma heatKernel_one_ge_of_abs_le {D y : ℝ} (hD : 0 ≤ D) (hy : |y| ≤ D) :
    TauCeti.heatKernel 1 D ≤ TauCeti.heatKernel 1 y := by
  rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : ‖y‖ ^ 2 ≤ ‖D‖ ^ 2 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hD]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hD]; exact hy)
  linarith

/-- **Unit-time Gaussian lower bound from a positive-measure set.** If `g : ℝ → ℝ` is strongly
measurable, nonnegative, bounded, and satisfies `m ≤ g y` (`0 ≤ m`) on a measurable subset
`A ⊆ [a, a + 1]` of Lebesgue measure `≥ 1 / 2`, then for every `x` with `|x - a| ≤ D` (`0 ≤ D`),
$$\frac{1}{2}\, K_1(D + 1)\, m \le (S(1) g)(x).$$ -/
theorem heatCauchyPotential_one_ge_of_measure_ge {g : ℝ → ℝ} {A : Set ℝ} {a m M D x : ℝ}
    (hg_m : StronglyMeasurable g) (hg_nn : ∀ y, 0 ≤ g y) (hg_b : ∀ y, |g y| ≤ M)
    (hA_m : MeasurableSet A) (hA_sub : A ⊆ Icc a (a + 1)) (hA_vol : (1 / 2 : ENNReal) ≤ volume A)
    (hm : 0 ≤ m) (hg_A : ∀ y ∈ A, m ≤ g y) (hD : 0 ≤ D) (hx : |x - a| ≤ D) :
    TauCeti.heatKernel 1 (D + 1) * m / 2 ≤ TauCeti.heatCauchyPotential g 1 x := by
  rw [TauCeti.heatCauchyPotential_def]
  simp only [Real.sqrt_one, one_mul, smul_eq_mul]
  let B : Set ℝ := (fun y : ℝ ↦ x - y) ⁻¹' A
  have hB_m : MeasurableSet B := hA_m.preimage (measurable_const.sub measurable_id)
  have hB_vol : volume B = volume A :=
    (Measure.measurePreserving_sub_left volume x).measure_preimage hA_m.nullMeasurableSet
  have hB_fin : volume B ≠ ⊤ := by
    rw [hB_vol]
    exact ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hA_sub)
  have hB_ge : (1 / 2 : ℝ) ≤ (volume B).toReal := by
    rw [hB_vol]
    have h1 : (1 / 2 : ENNReal).toReal ≤ (volume A).toReal :=
      ENNReal.toReal_mono (hB_vol ▸ hB_fin) hA_vol
    simpa using h1
  have h_int : Integrable (fun y : ℝ ↦ TauCeti.heatKernel 1 y * g (x - y)) volume := by
    simpa [Real.sqrt_one] using integrable_heatKernel_one_mul_bdd hg_m.aestronglyMeasurable hg_b 1 x
  have h_ind : ∀ y : ℝ, B.indicator (fun _ ↦ TauCeti.heatKernel 1 (D + 1) * m) y ≤
      TauCeti.heatKernel 1 y * g (x - y) := fun y ↦ by
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      have hmem : x - y ∈ Icc a (a + 1) := hA_sub hy
      have hy_abs : |y| ≤ D + 1 := by
        have h1 : |x - y - a| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        have h2 : y = (x - a) - (x - y - a) := by ring
        rw [h2]; exact (abs_sub _ _).trans (add_le_add hx h1)
      exact mul_le_mul (heatKernel_one_ge_of_abs_le (by linarith) hy_abs) (hg_A (x - y) hy) hm
        (TauCeti.heatKernel_pos one_pos y).le
    · rw [Set.indicator_of_notMem hy]
      exact mul_nonneg (TauCeti.heatKernel_pos one_pos y).le (hg_nn _)
  have h_le := integral_mono ((integrable_indicator_iff hB_m).mpr (integrableOn_const hB_fin))
    h_int h_ind
  rw [integral_indicator hB_m, setIntegral_const, smul_eq_mul] at h_le
  have h_pos : 0 ≤ TauCeti.heatKernel 1 (D + 1) * m :=
    mul_nonneg (TauCeti.heatKernel_pos one_pos _).le hm
  calc TauCeti.heatKernel 1 (D + 1) * m / 2
      = (1 / 2) * (TauCeti.heatKernel 1 (D + 1) * m) := by ring
    _ ≤ (volume B).toReal * (TauCeti.heatKernel 1 (D + 1) * m) :=
        mul_le_mul_of_nonneg_right hB_ge h_pos
    _ ≤ ∫ y : ℝ, TauCeti.heatKernel 1 y * g (x - y) := h_le

end ShiftedKernelLowerBound

/-! ### Section 2: Chen's Squeezing Step and Fife--McLeod Global Exponential Stability -/

section FifeMcLeod

private lemma classical_subsol_exp_kernel_lower {f U : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {η c δ₀ β σ K_f κ₀ ξ₀ q₀ : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) (hβ : 0 < β) (hσ : 0 < σ)
    (hLip_f : ∀ z₁ z₂ : ℝ, |compactBistableExt f z₁ - compactBistableExt f z₂| ≤ K_f * |z₁ - z₂|)
    (hd_f : ∀ z : ℝ, z ≤ 2 * δ₀ ∨ 1 - 2 * δ₀ ≤ z → deriv (compactBistableExt f) z ≤ -β)
    (hκ₀ : ∀ s : ℝ, U s ∈ Icc δ₀ (1 - δ₀) → κ₀ ≤ deriv U s)
    (hσ_cond : K_f + β ≤ σ * β * κ₀)
    (hq₀ : 0 ≤ q₀) (hq₀_le : q₀ ≤ δ₀)
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    (hinit : ∀ x : ℝ, U (x - ξ₀) - q₀ ≤ u₀ x) (x : ℝ) :
    let w := waveSubsol U c ξ₀ σ β q₀ 0
    Real.exp (-K_f) * TauCeti.heatCauchyPotential (fun y ↦ u₀ y - w 0 y) 1 x ≤ u 1 x - w 1 x := by
  intro w
  have hw_le : ∀ t ≥ 0, ∀ y : ℝ, w t y ≤ u t y :=
    waveSubsol_le_autonomous hf hU hU_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond hq₀ hq₀_le hu hu_mem hinit
  have hreg := waveSubsol_regularity (c_b := c) (ξ₀ := ξ₀) (σ := σ) (β := β) (q₀ := q₀) (δ := 0)
    hf.continuousOn hU hβ.le
  let G : ℝ → ℝ → ℝ → ℝ := fun t y _ ↦ deriv (fun s ↦ w s y) t - deriv (deriv (w t)) y
  have hw_cl : IsGlobalClassicalSolution G (w 0) w :=
    ⟨hreg.1, fun _ ↦ rfl, fun t _ y ↦
      ⟨(hreg.2.2.2.1 t y).1.differentiableAt, (hreg.2.2.2.1 t y).2.1, rfl⟩⟩
  have hw_duh : IsGlobalDuhamelSolution G (w 0) w :=
    isGlobalDuhamelSolution_of_isGlobalClassicalSolution hw_cl hreg.2.1 hreg.2.2.1
      hreg.2.2.2.2.2.1 hreg.2.2.2.2.2.2 hreg.2.2.2.2.1
  have hu_ext := hu.congr_compactBistableExt hf.contDiffOn hu_mem
  have hstep := hw_duh.exp_mul_heatCauchyPotential_sub_le hu_ext zero_le_one (K := K_f) ?_ x
  · simpa only [mul_one] using hstep
  · intro s hs y
    have hpde := waveSubsol_pde_ineq (ξ₀ := ξ₀) (γ_c := 0) (δ := 0) (ε := 0)
      hf hU hU_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond le_rfl hq₀ le_rfl (by linarith) le_rfl (by simp)
      (by simp) hs.1 y
    simp only [add_zero, zero_mul, sub_zero] at hpde
    have hle_y : w s y ≤ u s y := hw_le s hs.1.le y
    have hlip := hLip_f (w s y) (u s y)
    rw [abs_of_nonpos (sub_nonpos.mpr hle_y)] at hlip
    linarith [(le_abs_self _).trans hlip]

private lemma classical_supersol_exp_kernel_lower {f U : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {η c δ₀ β σ K_f κ₀ ξ₀ q₀ : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) (hβ : 0 < β) (hσ : 0 < σ)
    (hLip_f : ∀ z₁ z₂ : ℝ, |compactBistableExt f z₁ - compactBistableExt f z₂| ≤ K_f * |z₁ - z₂|)
    (hd_f : ∀ z : ℝ, z ≤ 2 * δ₀ ∨ 1 - 2 * δ₀ ≤ z → deriv (compactBistableExt f) z ≤ -β)
    (hκ₀ : ∀ s : ℝ, U s ∈ Icc δ₀ (1 - δ₀) → κ₀ ≤ deriv U s)
    (hσ_cond : K_f + β ≤ σ * β * κ₀)
    (hq₀ : 0 ≤ q₀) (hq₀_le : q₀ ≤ δ₀)
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    (hinit : ∀ x : ℝ, u₀ x ≤ U (x - ξ₀) + q₀) (x : ℝ) :
    let W := waveSupersol U c ξ₀ σ β q₀
    Real.exp (-K_f) * TauCeti.heatCauchyPotential (fun y ↦ W 0 y - u₀ y) 1 x ≤ W 1 x - u 1 x := by
  intro W
  have hW_eq : W = waveSubsol U c ξ₀ σ β (-q₀) 0 := by
    ext t y; simp only [W, waveSupersol_apply, waveSubsol_apply]; ring_nf
  have hu_le : ∀ t ≥ 0, ∀ y : ℝ, u t y ≤ W t y :=
    le_waveSupersol_autonomous hf hU hU_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond hq₀ hq₀_le hu hu_mem hinit
  have hreg := waveSubsol_regularity (c_b := c) (ξ₀ := ξ₀) (σ := σ) (β := β) (q₀ := -q₀) (δ := 0)
    hf.continuousOn hU hβ.le
  rw [← hW_eq] at hreg
  let G : ℝ → ℝ → ℝ → ℝ := fun t y _ ↦ deriv (fun s ↦ W s y) t - deriv (deriv (W t)) y
  have hW_cl : IsGlobalClassicalSolution G (W 0) W :=
    ⟨hreg.1, fun _ ↦ rfl, fun t _ y ↦
      ⟨(hreg.2.2.2.1 t y).1.differentiableAt, (hreg.2.2.2.1 t y).2.1, rfl⟩⟩
  have hW_duh : IsGlobalDuhamelSolution G (W 0) W :=
    isGlobalDuhamelSolution_of_isGlobalClassicalSolution hW_cl hreg.2.1 hreg.2.2.1
      hreg.2.2.2.2.2.1 hreg.2.2.2.2.2.2 hreg.2.2.2.2.1
  have hu_ext := hu.congr_compactBistableExt hf.contDiffOn hu_mem
  have hstep := hu_ext.exp_mul_heatCauchyPotential_sub_le hW_duh zero_le_one (K := K_f) ?_ x
  · simpa only [mul_one] using hstep
  · intro s hs y
    have hpde := waveSupersol_pde_ineq (ξ₀ := ξ₀) hf hU hU_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond
      hq₀ hq₀_le hs.1 y
    have hle_y : u s y ≤ W s y := hu_le s hs.1.le y
    have hlip := hLip_f (u s y) (W s y)
    rw [abs_of_nonpos (sub_nonpos.mpr hle_y)] at hlip
    linarith [(le_abs_self _).trans hlip]

private lemma mvt_sub_le_mul {U : ℝ → ℝ} {a b B : ℝ}
    (hU : Differentiable ℝ U) (hab : a ≤ b) (hB : ∀ s ∈ Icc a b, deriv U s ≤ B) :
    U b - U a ≤ B * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope U hlt hU.continuous.continuousOn
    hU.differentiableOn
  have hmul : U b - U a = deriv U ξ * (b - a) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
  rw [hmul]; exact mul_le_mul_of_nonneg_right (hB ξ ⟨hξ.1.le, hξ.2.le⟩) (sub_nonneg.mpr hab)

private lemma mvt_mul_le_sub {U : ℝ → ℝ} {a b m : ℝ}
    (hU : Differentiable ℝ U) (hab : a ≤ b) (hm : ∀ s ∈ Icc a b, m ≤ deriv U s) :
    m * (b - a) ≤ U b - U a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope U hlt hU.continuous.continuousOn
    hU.differentiableOn
  have hmul : U b - U a = deriv U ξ * (b - a) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
  rw [hmul]; exact mul_le_mul_of_nonneg_right (hm ξ ⟨hξ.1.le, hξ.2.le⟩) (sub_nonneg.mpr hab)

private lemma wave_abs_sub_le {U : ℝ → ℝ} {M_U : ℝ}
    (hU : Differentiable ℝ U) (hMU : ∀ s, |deriv U s| ≤ M_U) (a b : ℝ) :
    |U a - U b| ≤ M_U * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm a b, abs_sub_comm (U a) (U b), abs_of_nonneg (sub_nonneg.mpr hab)]
    exact abs_le.mpr
      ⟨by have h := mvt_mul_le_sub hU hab (fun s _ ↦ (abs_le.mp (hMU s)).1); linarith,
       mvt_sub_le_mul hU hab (fun s _ ↦ (abs_le.mp (hMU s)).2)⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact abs_le.mpr
      ⟨by have h := mvt_mul_le_sub hU hba (fun s _ ↦ (abs_le.mp (hMU s)).1); linarith,
       mvt_sub_le_mul hU hba (fun s _ ↦ (abs_le.mp (hMU s)).2)⟩

/-- **Chen's single squeezing step.** Given a trapped sandwich
`U(x - ξ₂) - q ≤ u(0, x) ≤ U(x - ξ₁) + q` with `0 ≤ ξ₂ - ξ₁ ≤ D_max` and small defect
`q ≤ (ε_* / (16 σ)) * min (ξ₂ - ξ₁) 1`, evolving by the fixed time `ΔT = 1 + log 6 / β`
produces a tighter sandwich at time `ΔT` with gap shrunk by `(ε_* / 2) * min (ξ₂ - ξ₁) 1`,
defect preserving the proportional invariant, and moving-frame shifts perturbed by at most
`2 (ξ₂ - ξ₁)`. -/
private lemma squeezing_step {f U u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {η c δ₀ β σ K_f κ₀ M_U m₁ R₀ D_max ε_star : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) (hδ₀ : 0 < δ₀) (hβ : 0 < β) (hσ : 0 < σ)
    (hLip_f : ∀ z₁ z₂ : ℝ, |compactBistableExt f z₁ - compactBistableExt f z₂| ≤ K_f * |z₁ - z₂|)
    (hd_f : ∀ z : ℝ, z ≤ 2 * δ₀ ∨ 1 - 2 * δ₀ ≤ z → deriv (compactBistableExt f) z ≤ -β)
    (hκ₀ : ∀ s : ℝ, U s ∈ Icc δ₀ (1 - δ₀) → κ₀ ≤ deriv U s)
    (hσ_cond : K_f + β ≤ σ * β * κ₀)
    (hMU : ∀ s : ℝ, |deriv U s| ≤ M_U)
    (hm₁_pos : 0 < m₁) (hm₁ : ∀ s ∈ Icc (-1 : ℝ) 1, m₁ ≤ deriv U s)
    (hR₀ : 1 ≤ R₀) (htail : ∀ s : ℝ, R₀ ≤ |s| → deriv U s ≤ 1 / (8 * σ))
    (hD_nn : 0 ≤ D_max)
    (hε_pos : 0 < ε_star) (hε_half : ε_star ≤ 1 / 2)
    (hε_MU : M_U * ε_star ≤
      Real.exp (-K_f) * TauCeti.heatKernel 1 (R₀ + 1 + |c| + D_max + σ * δ₀ + 1) * m₁ / 4)
    (hε_δ₀ : ε_star / (4 * σ) ≤ δ₀)
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    {ξ₁ ξ₂ q : ℝ} (hξ_le : ξ₁ ≤ ξ₂) (hd_le : ξ₂ - ξ₁ ≤ D_max)
    (hq_nn : 0 ≤ q) (hq_inv : q ≤ ε_star / (16 * σ) * min (ξ₂ - ξ₁) 1)
    (hsand : ∀ x : ℝ, U (x - ξ₂) - q ≤ u₀ x ∧ u₀ x ≤ U (x - ξ₁) + q) :
    let ΔT : ℝ := 1 + Real.log 6 / β
    ∃ ξ₁' ξ₂' q' : ℝ,
      ξ₁' ≤ ξ₂' ∧
      ξ₂' - ξ₁' ≤ (ξ₂ - ξ₁) - (ε_star / 2) * min (ξ₂ - ξ₁) 1 ∧
      |ξ₁' - c * ΔT - ξ₁| ≤ 2 * (ξ₂ - ξ₁) ∧
      |ξ₂' - c * ΔT - ξ₂| ≤ 2 * (ξ₂ - ξ₁) ∧
      0 ≤ q' ∧ q' ≤ ε_star / (16 * σ) * min (ξ₂' - ξ₁') 1 ∧
      ∀ x : ℝ, U (x - ξ₂') - q' ≤ u ΔT x ∧ u ΔT x ≤ U (x - ξ₁') + q' := by
  intro ΔT
  have hU_mono : Monotone U := (strictMono_of_deriv_pos hU_pos).monotone
  set d : ℝ := ξ₂ - ξ₁
  set h : ℝ := min d 1
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hξ_le
  have hh_nn : 0 ≤ h := le_min hd_nn zero_le_one
  have hh_le_d : h ≤ d := min_le_left d 1
  have hh_le_1 : h ≤ 1 := min_le_right d 1
  have hq_le_δ₀ : q ≤ δ₀ := by
    have h1 : ε_star / (16 * σ) * h ≤ ε_star / (16 * σ) :=
      mul_le_of_le_one_right (by positivity) hh_le_1
    have h2 : ε_star / (16 * σ) ≤ ε_star / (4 * σ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hsub1 := waveSubsol_le_autonomous (ξ₀ := ξ₂) (q₀ := q) hf hU hU_pos hβ hσ hLip_f hd_f hκ₀
    hσ_cond hq_nn hq_le_δ₀ hu hu_mem (fun x ↦ (hsand x).1)
  have hsup1 := le_waveSupersol_autonomous (ξ₀ := ξ₁) (q₀ := q) hf hU hU_pos hβ hσ hLip_f hd_f hκ₀
    hσ_cond hq_nn hq_le_δ₀ hu hu_mem (fun x ↦ (hsand x).2)
  set T_w : ℝ := Real.log 6 / β
  have hTw_pos : 0 < T_w := div_pos (Real.log_pos (by norm_num)) hβ
  have hexp_Tw : Real.exp (-β * T_w) = 1 / 6 := by
    rw [show -β * T_w = -Real.log 6 by dsimp only [T_w]; field_simp [hβ.ne'], Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 6), one_div]
  have hexp_β_lt1 : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_β_pos : 0 < Real.exp (-β) := Real.exp_pos _
  set q₁ : ℝ := q * Real.exp (-β)
  set q_mid : ℝ := q₁ + ε_star / (8 * σ) * h
  have hq_mid_nn : 0 ≤ q_mid := by dsimp only [q_mid, q₁]; positivity
  have hq_mid_bound : q_mid ≤ 3 / 16 * (ε_star / σ) * h := by
    have h1 : q₁ ≤ q := mul_le_of_le_one_right hq_nn hexp_β_lt1
    have h2 : ε_star / (16 * σ) * h + ε_star / (8 * σ) * h = 3 / 16 * (ε_star / σ) * h := by ring
    dsimp only [q_mid]; linarith
  have hq_mid_le_δ₀ : q_mid ≤ δ₀ := by
    have h1 : 3 / 16 * (ε_star / σ) * h ≤ 3 / 16 * (ε_star / σ) :=
      mul_le_of_le_one_right (by positivity) hh_le_1
    have h2 : 3 / 16 * (ε_star / σ) ≤ ε_star / (4 * σ) := by
      have hnn : 0 ≤ ε_star / σ := by positivity
      have heq : ε_star / (4 * σ) = 1 / 4 * (ε_star / σ) := by ring
      linarith
    linarith
  set ξ₁_1 : ℝ := ξ₁ + c - σ * q * (1 - Real.exp (-β))
  set ξ₂_1 : ℝ := ξ₂ + c + σ * q * (1 - Real.exp (-β))
  have hw1_le : ∀ x : ℝ, U (x - ξ₂_1) - q₁ ≤ u 1 x := fun x ↦ by
    have hstep := hsub1 1 zero_le_one x
    rw [waveSubsol_apply, mul_one, mul_one, zero_add] at hstep
    have harg : x - ξ₂_1 = x - c - ξ₂ - σ * q * (1 - Real.exp (-β)) := by dsimp only [ξ₂_1]; ring
    rwa [harg]
  have hu_le_W1 : ∀ x : ℝ, u 1 x ≤ U (x - ξ₁_1) + q₁ := fun x ↦ by
    have hstep := hsup1 1 zero_le_one x
    rw [waveSupersol_apply, mul_one, mul_one] at hstep
    have harg : x - ξ₁_1 = x - c - ξ₁ + σ * q * (1 - Real.exp (-β)) := by dsimp only [ξ₁_1]; ring
    rwa [harg]
  -- Measure dichotomy on J = [ξ₁, ξ₁ + 1]
  set J : Set ℝ := Icc ξ₁ (ξ₁ + 1)
  set mid : ℝ → ℝ := fun y ↦ (U (y - ξ₁) + U (y - ξ₂)) / 2
  set A_pos : Set ℝ := J ∩ {y | mid y ≤ u₀ y}
  set A_neg : Set ℝ := J ∩ {y | u₀ y < mid y}
  have hmid_m : Measurable mid :=
    ((hU.1.continuous.comp (continuous_id.sub continuous_const)).add
      (hU.1.continuous.comp (continuous_id.sub continuous_const))).div_const 2 |>.measurable
  have hAp_m : MeasurableSet A_pos :=
    measurableSet_Icc.inter (measurableSet_le hmid_m hu.stronglyMeasurable_initial.measurable)
  have hAn_m : MeasurableSet A_neg :=
    measurableSet_Icc.inter (measurableSet_lt hu.stronglyMeasurable_initial.measurable hmid_m)
  have hgap_J : ∀ y ∈ J, m₁ * h ≤ U (y - ξ₁) - U (y - ξ₂) := fun y hy ↦ by
    have h1 : y - ξ₂ ≤ y - ξ₁ - h := by dsimp only [d] at hh_le_d; linarith
    have h2 : U (y - ξ₂) ≤ U (y - ξ₁ - h) := hU_mono h1
    have h3 : m₁ * h ≤ U (y - ξ₁) - U (y - ξ₁ - h) := by
      have hseg := mvt_mul_le_sub hU.1.differentiable (by linarith : y - ξ₁ - h ≤ y - ξ₁)
        (fun s hs ↦ hm₁ s ⟨by linarith [hy.1, hs.1, hh_le_1], by linarith [hy.2, hs.2]⟩)
      simpa [show y - ξ₁ - (y - ξ₁ - h) = h by ring] using hseg
    linarith
  have hdich : (1 / 2 : ENNReal) ≤ volume A_pos ∨ (1 / 2 : ENNReal) ≤ volume A_neg := by
    by_contra hnot; push Not at hnot
    have hJ_sub : J ⊆ A_pos ∪ A_neg := fun y hy ↦ by
      rcases le_or_gt (mid y) (u₀ y) with hle | hlt
      · exact Or.inl ⟨hy, hle⟩
      · exact Or.inr ⟨hy, hlt⟩
    have hvolJ : volume J = 1 := by simp [J, Real.volume_Icc]
    have h1 : (1 : ENNReal) ≤ volume A_pos + volume A_neg := by
      rw [← hvolJ]; exact (measure_mono hJ_sub).trans (measure_union_le _ _)
    have h2 : volume A_pos + volume A_neg < (1 / 2 : ENNReal) + (1 / 2 : ENNReal) :=
      ENNReal.add_lt_add hnot.1 hnot.2
    have hhalf : (1 / 2 : ENNReal) + (1 / 2 : ENNReal) = 1 := by
      rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    rw [hhalf] at h2
    exact not_lt_of_ge h1 h2
  set ε : ℝ := ε_star * h
  have hε_nn : 0 ≤ ε := mul_nonneg hε_pos.le hh_nn
  have hε_le1 : ε ≤ 1 := (mul_le_mul_of_nonneg_right hε_half hh_nn).trans (by linarith)
  set D_ker : ℝ := R₀ + 1 + |c| + D_max + σ * δ₀
  have hDker_nn : 0 ≤ D_ker := by dsimp only [D_ker]; positivity
  have hσq_nn : 0 ≤ σ * q * (1 - Real.exp (-β)) :=
    mul_nonneg (mul_nonneg hσ.le hq_nn) (sub_nonneg.mpr hexp_β_lt1)
  have hσq_abs_le : |σ * q * (1 - Real.exp (-β))| ≤ σ * δ₀ := by
    rw [abs_of_nonneg hσq_nn]
    exact (mul_le_of_le_one_right (mul_nonneg hσ.le hq_nn) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hq_le_δ₀ hσ.le)
  -- Obtain a sharpened sandwich at t = 1 in either branch
  have hstep1 : ∃ ξ₁_m ξ₂_m : ℝ,
      ξ₂_m - ξ₁_m = (ξ₂_1 - ξ₁_1) - ε ∧
      ((ξ₁_m = ξ₁_1 ∧ ξ₂_m = ξ₂_1 - ε) ∨ (ξ₁_m = ξ₁_1 + ε ∧ ξ₂_m = ξ₂_1)) ∧
      (∀ x : ℝ, U (x - ξ₂_m) - q_mid ≤ u 1 x ∧ u 1 x ≤ U (x - ξ₁_m) + q_mid) := by
    rcases hdich with hAp | hAn
    · refine ⟨ξ₁_1, ξ₂_1 - ε, by ring, Or.inl ⟨rfl, rfl⟩, fun x ↦ ⟨?_, ?_⟩⟩
      · by_cases hwin : |x - ξ₂_1| ≤ R₀ + 1
        · have hker := classical_subsol_exp_kernel_lower (ξ₀ := ξ₂) (q₀ := q)
            hf hU hU_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond hq_nn hq_le_δ₀ hu hu_mem
            (fun y ↦ (hsand y).1) x
          have hx_dist : |x - ξ₁| ≤ D_ker := by
            have hdiff : ξ₂_1 - ξ₁ = d + c + σ * q * (1 - Real.exp (-β)) := by
              dsimp only [ξ₂_1, d]; ring
            have h3 : |d + c| ≤ D_max + |c| := by
              have hd_abs : |d| ≤ D_max := by rwa [abs_of_nonneg hd_nn]
              exact (abs_add_le d c).trans (add_le_add_left hd_abs |c|)
            have h2 : |ξ₂_1 - ξ₁| ≤ |c| + D_max + σ * δ₀ := by
              rw [hdiff]
              linarith [abs_add_le (d + c) (σ * q * (1 - Real.exp (-β)))]
            have htri : |x - ξ₁| ≤ |x - ξ₂_1| + |ξ₂_1 - ξ₁| := by
              simpa [sub_add_sub_cancel] using abs_add_le (x - ξ₂_1) (ξ₂_1 - ξ₁)
            dsimp only [D_ker]; linarith
          have hg_m : StronglyMeasurable (fun y ↦ u₀ y - waveSubsol U c ξ₂ σ β q 0 0 y) := by
            simp only [waveSubsol_zero, zero_add]
            exact hu.stronglyMeasurable_initial.sub
              ((hU.1.continuous.comp (continuous_id.sub continuous_const)).sub
                continuous_const).stronglyMeasurable
          have hg_b : ∀ y, |u₀ y - waveSubsol U c ξ₂ σ β q 0 0 y| ≤ 2 + δ₀ := fun y ↦ by
            rw [waveSubsol_zero, zero_add]
            have hu0_m : u₀ y ∈ Icc (0 : ℝ) 1 := by rw [← hu.initial_eq y]; exact hu_mem 0 le_rfl y
            have hU_m := hU.2.1 (y - ξ₂)
            exact abs_le.mpr ⟨by linarith [hu0_m.1, hU_m.2], by linarith [hu0_m.2, hU_m.1]⟩
          have hgauss := heatCauchyPotential_one_ge_of_measure_ge (A := A_pos) (a := ξ₁)
            (m := m₁ * h / 2) (M := 2 + δ₀) (D := D_ker) hg_m
            (fun y ↦ by rw [waveSubsol_zero, zero_add]; linarith [(hsand y).1]) hg_b hAp_m
            inter_subset_left hAp (by positivity) (fun y hy ↦ by
              rw [waveSubsol_zero, zero_add]
              have h1 : mid y ≤ u₀ y := hy.2
              have h2 := hgap_J y hy.1
              dsimp only [mid] at h1; linarith) hDker_nn hx_dist
          have hshift_U : U (x - (ξ₂_1 - ε)) - U (x - ξ₂_1) ≤ M_U * ε := by
            have := mvt_sub_le_mul hU.1.differentiable (by linarith : x - ξ₂_1 ≤ x - (ξ₂_1 - ε))
              (fun s _ ↦ (abs_le.mp (hMU s)).2)
            simpa [show x - (ξ₂_1 - ε) - (x - ξ₂_1) = ε by ring] using this
          have hbump : M_U * ε ≤
              Real.exp (-K_f) * (TauCeti.heatKernel 1 (D_ker + 1) * (m₁ * h / 2) / 2) := by
            have h1 : M_U * ε = (M_U * ε_star) * h := by dsimp only [ε]; ring
            have h2 : Real.exp (-K_f) * (TauCeti.heatKernel 1 (D_ker + 1) * (m₁ * h / 2) / 2) =
                (Real.exp (-K_f) * TauCeti.heatKernel 1 (D_ker + 1) * m₁ / 4) * h := by ring
            rw [h1, h2]; exact mul_le_mul_of_nonneg_right hε_MU hh_nn
          have hw1_eq : waveSubsol U c ξ₂ σ β q 0 1 x = U (x - ξ₂_1) - q₁ := by
            rw [waveSubsol_apply, mul_one, mul_one, zero_add]
            congr 2; dsimp only [ξ₂_1]; ring
          have hker_le : Real.exp (-K_f) * (TauCeti.heatKernel 1 (D_ker + 1) * (m₁ * h / 2) / 2) ≤
              u 1 x - (U (x - ξ₂_1) - q₁) := by
            rw [← hw1_eq]
            exact (mul_le_mul_of_nonneg_left hgauss (Real.exp_pos _).le).trans hker
          have hq1_le : q₁ ≤ q_mid := by
            dsimp only [q_mid]; linarith [show 0 ≤ ε_star / (8 * σ) * h by positivity]
          linarith
        · push Not at hwin
          have hshift_tail : U (x - (ξ₂_1 - ε)) - U (x - ξ₂_1) ≤ ε / (8 * σ) := by
            have h1 := mvt_sub_le_mul hU.1.differentiable (by linarith : x - ξ₂_1 ≤ x - (ξ₂_1 - ε))
              (fun s hs ↦ htail s (by
                rcases lt_or_gt_of_ne (by intro heq; rw [heq, abs_zero] at hwin; linarith :
                  x - ξ₂_1 ≠ 0) with hneg | hpos
                · rw [abs_of_neg hneg] at hwin
                  rw [abs_of_neg (by linarith [hs.2])]
                  linarith [hs.2]
                · rw [abs_of_pos hpos] at hwin
                  rw [abs_of_pos (by linarith [hs.1])]
                  linarith [hs.1]))
            calc U (x - (ξ₂_1 - ε)) - U (x - ξ₂_1)
                ≤ 1 / (8 * σ) * (x - (ξ₂_1 - ε) - (x - ξ₂_1)) := h1
              _ = ε / (8 * σ) := by ring
          have hw := hw1_le x
          have hqm : q_mid = q₁ + ε / (8 * σ) := by dsimp only [q_mid, ε]; ring
          linarith
      · have hq1_le : q₁ ≤ q_mid := by
          dsimp only [q_mid]; linarith [show 0 ≤ ε_star / (8 * σ) * h by positivity]
        linarith [hu_le_W1 x]
    · refine ⟨ξ₁_1 + ε, ξ₂_1, by ring, Or.inr ⟨rfl, rfl⟩, fun x ↦ ⟨?_, ?_⟩⟩
      · have hq1_le : q₁ ≤ q_mid := by
          dsimp only [q_mid]; linarith [show 0 ≤ ε_star / (8 * σ) * h by positivity]
        linarith [hw1_le x]
      · by_cases hwin : |x - ξ₁_1| ≤ R₀ + 1
        · have hker := classical_supersol_exp_kernel_lower (ξ₀ := ξ₁) (q₀ := q)
            hf hU hU_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond hq_nn hq_le_δ₀ hu hu_mem
            (fun y ↦ (hsand y).2) x
          have hx_dist : |x - ξ₁| ≤ D_ker := by
            have hdiff : ξ₁_1 - ξ₁ = c - σ * q * (1 - Real.exp (-β)) := by dsimp only [ξ₁_1]; ring
            have h2 : |ξ₁_1 - ξ₁| ≤ |c| + σ * δ₀ := by
              rw [hdiff]; linarith [abs_sub c (σ * q * (1 - Real.exp (-β)))]
            have htri : |x - ξ₁| ≤ |x - ξ₁_1| + |ξ₁_1 - ξ₁| := by
              simpa [sub_add_sub_cancel] using abs_add_le (x - ξ₁_1) (ξ₁_1 - ξ₁)
            dsimp only [D_ker]; linarith
          have hg_m : StronglyMeasurable (fun y ↦ waveSupersol U c ξ₁ σ β q 0 y - u₀ y) := by
            simp only [waveSupersol_zero]
            exact (((hU.1.continuous.comp (continuous_id.sub continuous_const)).add
              continuous_const).stronglyMeasurable).sub hu.stronglyMeasurable_initial
          have hg_b : ∀ y, |waveSupersol U c ξ₁ σ β q 0 y - u₀ y| ≤ 2 + δ₀ := fun y ↦ by
            rw [waveSupersol_zero]
            have hu0_m : u₀ y ∈ Icc (0 : ℝ) 1 := by rw [← hu.initial_eq y]; exact hu_mem 0 le_rfl y
            have hU_m := hU.2.1 (y - ξ₁)
            exact abs_le.mpr ⟨by linarith [hu0_m.2, hU_m.1], by linarith [hu0_m.1, hU_m.2]⟩
          have hgauss := heatCauchyPotential_one_ge_of_measure_ge (A := A_neg) (a := ξ₁)
            (m := m₁ * h / 2) (M := 2 + δ₀) (D := D_ker) hg_m
            (fun y ↦ by rw [waveSupersol_zero]; linarith [(hsand y).2]) hg_b hAn_m
            inter_subset_left hAn (by positivity) (fun y hy ↦ by
              rw [waveSupersol_zero]
              have h1 : u₀ y < mid y := hy.2
              have h2 := hgap_J y hy.1
              dsimp only [mid] at h1; linarith) hDker_nn hx_dist
          have hshift_U : U (x - ξ₁_1) - U (x - (ξ₁_1 + ε)) ≤ M_U * ε := by
            have := mvt_sub_le_mul hU.1.differentiable (by linarith : x - (ξ₁_1 + ε) ≤ x - ξ₁_1)
              (fun s _ ↦ (abs_le.mp (hMU s)).2)
            simpa [show x - ξ₁_1 - (x - (ξ₁_1 + ε)) = ε by ring] using this
          have hbump : M_U * ε ≤
              Real.exp (-K_f) * (TauCeti.heatKernel 1 (D_ker + 1) * (m₁ * h / 2) / 2) := by
            have h1 : M_U * ε = (M_U * ε_star) * h := by dsimp only [ε]; ring
            have h2 : Real.exp (-K_f) * (TauCeti.heatKernel 1 (D_ker + 1) * (m₁ * h / 2) / 2) =
                (Real.exp (-K_f) * TauCeti.heatKernel 1 (D_ker + 1) * m₁ / 4) * h := by ring
            rw [h1, h2]; exact mul_le_mul_of_nonneg_right hε_MU hh_nn
          have hW1_eq : waveSupersol U c ξ₁ σ β q 1 x = U (x - ξ₁_1) + q₁ := by
            rw [waveSupersol_apply, mul_one, mul_one]; congr 2; dsimp only [ξ₁_1]; ring
          have hker_le : Real.exp (-K_f) * (TauCeti.heatKernel 1 (D_ker + 1) * (m₁ * h / 2) / 2) ≤
              (U (x - ξ₁_1) + q₁) - u 1 x := by
            rw [← hW1_eq]
            exact (mul_le_mul_of_nonneg_left hgauss (Real.exp_pos _).le).trans hker
          have hq1_le : q₁ ≤ q_mid := by
            dsimp only [q_mid]; linarith [show 0 ≤ ε_star / (8 * σ) * h by positivity]
          linarith
        · push Not at hwin
          have hshift_tail : U (x - ξ₁_1) - U (x - (ξ₁_1 + ε)) ≤ ε / (8 * σ) := by
            have h1 := mvt_sub_le_mul hU.1.differentiable (by linarith : x - (ξ₁_1 + ε) ≤ x - ξ₁_1)
              (fun s hs ↦ htail s (by
                rcases lt_or_gt_of_ne (by intro heq; rw [heq, abs_zero] at hwin; linarith :
                  x - ξ₁_1 ≠ 0) with hneg | hpos
                · rw [abs_of_neg hneg] at hwin
                  rw [abs_of_neg (by linarith [hs.2])]
                  linarith [hs.2]
                · rw [abs_of_pos hpos] at hwin
                  rw [abs_of_pos (by linarith [hs.1])]
                  linarith [hs.1]))
            calc U (x - ξ₁_1) - U (x - (ξ₁_1 + ε))
                ≤ 1 / (8 * σ) * (x - ξ₁_1 - (x - (ξ₁_1 + ε))) := h1
              _ = ε / (8 * σ) := by ring
          have hW := hu_le_W1 x
          have hqm : q_mid = q₁ + ε / (8 * σ) := by dsimp only [q_mid, ε]; ring
          linarith
  obtain ⟨ξ₁_m, ξ₂_m, hgap_m, hcases_m, hsand_1⟩ := hstep1
  -- Evolve from t = 1 to t = 1 + T_w using waveSubsol / waveSupersol
  have hu_sh := hu.timeShift zero_le_one
  have hsub2 := waveSubsol_le_autonomous (ξ₀ := ξ₂_m) (q₀ := q_mid) hf hU hU_pos hβ hσ hLip_f
    hd_f hκ₀ hσ_cond hq_mid_nn hq_mid_le_δ₀ hu_sh
    (fun τ hτ x ↦ hu_mem (1 + τ) (by linarith) x) (fun x ↦ (hsand_1 x).1) T_w hTw_pos.le
  have hsup2 := le_waveSupersol_autonomous (ξ₀ := ξ₁_m) (q₀ := q_mid) hf hU hU_pos hβ hσ hLip_f
    hd_f hκ₀ hσ_cond hq_mid_nn hq_mid_le_δ₀ hu_sh
    (fun τ hτ x ↦ hu_mem (1 + τ) (by linarith) x) (fun x ↦ (hsand_1 x).2) T_w hTw_pos.le
  set ξ₁' : ℝ := ξ₁_m + c * T_w - σ * q_mid * (1 - Real.exp (-β * T_w))
  set ξ₂' : ℝ := ξ₂_m + c * T_w + σ * q_mid * (1 - Real.exp (-β * T_w))
  set q' : ℝ := q_mid * Real.exp (-β * T_w)
  have hgap_eq : ξ₂' - ξ₁' = d - ε + 2 * σ * q * (1 - Real.exp (-β)) +
      2 * σ * q_mid * (1 - Real.exp (-β * T_w)) := by
    dsimp only [ξ₁', ξ₂', d]
    have h1 : ξ₂_1 - ξ₁_1 = (ξ₂ - ξ₁) + 2 * σ * q * (1 - Real.exp (-β)) := by
      dsimp only [ξ₁_1, ξ₂_1]; ring
    linarith
  have hσq_bd : σ * q ≤ ε_star / 16 * h := by
    have := mul_le_mul_of_nonneg_left hq_inv hσ.le
    have heq : σ * (ε_star / (16 * σ) * h) = ε_star / 16 * h := by field_simp [hσ.ne']
    linarith
  have hσqm_bd : σ * q_mid ≤ 3 / 16 * ε_star * h := by
    have := mul_le_mul_of_nonneg_left hq_mid_bound hσ.le
    have heq : σ * (3 / 16 * (ε_star / σ) * h) = 3 / 16 * ε_star * h := by field_simp [hσ.ne']
    linarith
  have hσq_mul_le : σ * q * (1 - Real.exp (-β)) ≤ ε_star / 16 * h :=
    (mul_le_of_le_one_right (mul_nonneg hσ.le hq_nn) (by linarith)).trans hσq_bd
  have hσqm_nn : 0 ≤ σ * q_mid * (1 - Real.exp (-β * T_w)) := by
    rw [hexp_Tw]; exact mul_nonneg (mul_nonneg hσ.le hq_mid_nn) (by norm_num)
  have hσqm_mul_le : σ * q_mid * (1 - Real.exp (-β * T_w)) ≤ 3 / 16 * ε_star * h := by
    rw [hexp_Tw]
    exact (mul_le_of_le_one_right (mul_nonneg hσ.le hq_mid_nn) (by norm_num)).trans hσqm_bd
  have hε_le_half_d : ε ≤ d / 2 := (mul_le_mul_of_nonneg_right hε_half hh_nn).trans (by linarith)
  have hd'_ge : d / 2 ≤ ξ₂' - ξ₁' := by linarith
  have hd'_le : ξ₂' - ξ₁' ≤ d - (ε_star / 2) * h := by
    dsimp only [ε] at hgap_eq; linarith
  have hh'_ge : h / 2 ≤ min (ξ₂' - ξ₁') 1 := le_min (by linarith) (by linarith)
  have hq'_inv : q' ≤ ε_star / (16 * σ) * min (ξ₂' - ξ₁') 1 := by
    dsimp only [q']; rw [hexp_Tw]
    have h1 : q_mid * (1 / 6) ≤ (3 / 16 * (ε_star / σ) * h) * (1 / 6) := by linarith
    have h2 : (3 / 16 * (ε_star / σ) * h) * (1 / 6) = ε_star / (16 * σ) * (h / 2) := by ring
    have h3 : ε_star / (16 * σ) * (h / 2) ≤ ε_star / (16 * σ) * min (ξ₂' - ξ₁') 1 :=
      mul_le_mul_of_nonneg_left hh'_ge (by positivity)
    linarith
  have hshift_err : σ * q * (1 - Real.exp (-β)) + σ * q_mid * (1 - Real.exp (-β * T_w)) ≤ d := by
    have : ε_star / 16 * h + 3 / 16 * ε_star * h = ε / 4 := by dsimp only [ε]; ring
    linarith
  have hshift_err_nn : 0 ≤ σ * q * (1 - Real.exp (-β)) + σ * q_mid * (1 - Real.exp (-β * T_w)) :=
    add_nonneg hσq_nn hσqm_nn
  have hmov1 : |ξ₁' - c * ΔT - ξ₁| ≤ 2 * d := by
    rcases hcases_m with ⟨h1, _⟩ | ⟨h1, _⟩
    · have heq : ξ₁' - c * ΔT - ξ₁ =
          -(σ * q * (1 - Real.exp (-β)) + σ * q_mid * (1 - Real.exp (-β * T_w))) := by
        dsimp only [ξ₁', ξ₁_1, ΔT, T_w] at h1 ⊢; rw [h1]; ring
      rw [heq, abs_neg, abs_of_nonneg hshift_err_nn]; linarith
    · have heq : ξ₁' - c * ΔT - ξ₁ =
          ε - (σ * q * (1 - Real.exp (-β)) + σ * q_mid * (1 - Real.exp (-β * T_w))) := by
        dsimp only [ξ₁', ξ₁_1, ΔT, T_w] at h1 ⊢; rw [h1]; ring
      rw [heq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmov2 : |ξ₂' - c * ΔT - ξ₂| ≤ 2 * d := by
    rcases hcases_m with ⟨_, h2⟩ | ⟨_, h2⟩
    · have heq : ξ₂' - c * ΔT - ξ₂ =
          -ε + (σ * q * (1 - Real.exp (-β)) + σ * q_mid * (1 - Real.exp (-β * T_w))) := by
        dsimp only [ξ₂', ξ₂_1, ΔT, T_w] at h2 ⊢; rw [h2]; ring
      rw [heq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have heq : ξ₂' - c * ΔT - ξ₂ =
          σ * q * (1 - Real.exp (-β)) + σ * q_mid * (1 - Real.exp (-β * T_w)) := by
        dsimp only [ξ₂', ξ₂_1, ΔT, T_w] at h2 ⊢; rw [h2]; ring
      rw [heq, abs_of_nonneg hshift_err_nn]; linarith
  refine ⟨ξ₁', ξ₂', q', by linarith, hd'_le, hmov1, hmov2, mul_nonneg hq_mid_nn (Real.exp_pos _).le,
    hq'_inv, fun x ↦ ⟨?_, ?_⟩⟩
  · have hstep := hsub2 x
    rw [waveSubsol_apply, zero_add] at hstep
    have harg : x - ξ₂' = x - c * T_w - ξ₂_m - σ * q_mid * (1 - Real.exp (-β * T_w)) := by
      dsimp only [ξ₂']; ring
    rwa [harg]
  · have hstep := hsup2 x
    rw [waveSupersol_apply] at hstep
    have harg : x - ξ₁' = x - c * T_w - ξ₁_m + σ * q_mid * (1 - Real.exp (-β * T_w)) := by
      dsimp only [ξ₁']; ring
    rwa [harg]

/-- Continuous-time exponential bound interpolated from a geometrically contracting discrete
traveling-wave sandwich sequence on `t₀ + n * ΔT`. -/
private lemma exp_bound_of_discrete_sandwich {f U u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {η c δ₀ β σ K_f κ₀ M_U D_max ε_star t₀ ΔT θ x₀ : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) (hβ : 0 < β) (hσ : 0 < σ)
    (hLip_f : ∀ z₁ z₂ : ℝ, |compactBistableExt f z₁ - compactBistableExt f z₂| ≤ K_f * |z₁ - z₂|)
    (hd_f : ∀ z : ℝ, z ≤ 2 * δ₀ ∨ 1 - 2 * δ₀ ≤ z → deriv (compactBistableExt f) z ≤ -β)
    (hκ₀ : ∀ s : ℝ, U s ∈ Icc δ₀ (1 - δ₀) → κ₀ ≤ deriv U s)
    (hσ_cond : K_f + β ≤ σ * β * κ₀)
    (hMU_pos : 0 < M_U) (hMU : ∀ s : ℝ, |deriv U s| ≤ M_U)
    (hDmax_pos : 0 < D_max) (hε_pos : 0 < ε_star) (hε_δ₀ : ε_star / (4 * σ) ≤ δ₀)
    (ht₀_nn : 0 ≤ t₀) (hΔT_pos : 0 < ΔT) (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1)
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    {ξ₁ ξ₂ q : ℕ → ℝ}
    (hd_bd : ∀ n : ℕ, ξ₂ n - ξ₁ n ≤ D_max * θ ^ n)
    (hq_nn : ∀ n : ℕ, 0 ≤ q n)
    (hq_inv : ∀ n : ℕ, q n ≤ ε_star / (16 * σ) * min (ξ₂ n - ξ₁ n) 1)
    (hsand : ∀ n : ℕ, ∀ x : ℝ, U (x - ξ₂ n) - q n ≤ u (t₀ + (n : ℝ) * ΔT) x ∧
      u (t₀ + (n : ℝ) * ΔT) x ≤ U (x - ξ₁ n) + q n)
    (ha_dist : ∀ n : ℕ, |ξ₁ n - c * (t₀ + (n : ℝ) * ΔT) - x₀| ≤ (2 * D_max) * θ ^ n / (1 - θ))
    (hb_dist : ∀ n : ℕ, |ξ₂ n - c * (t₀ + (n : ℝ) * ΔT) - x₀| ≤
      (D_max + 2 * D_max / (1 - θ)) * θ ^ n) :
    ∃ K ω : ℝ, 0 < K ∧ 0 < ω ∧
      ∀ t ≥ 0, ∀ x : ℝ, |u t x - U (x - c * t - x₀)| ≤ K * Real.exp (-ω * t) := by
  set ω : ℝ := -Real.log θ / ΔT
  have hω_pos : 0 < ω := div_pos (neg_pos.mpr (Real.log_neg hθ_pos hθ_lt1)) hΔT_pos
  set C_err : ℝ := M_U * (D_max + 2 * D_max / (1 - θ) + ε_star / 16 * D_max) +
    ε_star / (16 * σ) * D_max
  have hCerr_pos : 0 < C_err := by
    have h1 : 0 < 1 - θ := sub_pos.mpr hθ_lt1
    dsimp only [C_err]; positivity
  set K : ℝ := max (Real.exp (ω * t₀)) (C_err / θ * Real.exp (ω * t₀))
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  refine ⟨K, ω, hK_pos, hω_pos, fun t ht x ↦ ?_⟩
  by_cases ht_ge : t₀ ≤ t
  · set n : ℕ := ⌊(t - t₀) / ΔT⌋₊
    set τ : ℝ := t - (t₀ + (n : ℝ) * ΔT)
    have hn_le : (n : ℝ) ≤ (t - t₀) / ΔT :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr ht_ge) hΔT_pos.le)
    have hn_lt : (t - t₀) / ΔT < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hτ_nn : 0 ≤ τ := by
      have := (le_div_iff₀ hΔT_pos).mp hn_le
      dsimp only [τ]; linarith
    have htn_nn : 0 ≤ t₀ + (n : ℝ) * ΔT :=
      add_nonneg ht₀_nn (mul_nonneg (Nat.cast_nonneg n) hΔT_pos.le)
    have hqn_le_δ₀ : q n ≤ δ₀ := by
      have h1 : ε_star / (16 * σ) * min (ξ₂ n - ξ₁ n) 1 ≤ ε_star / (16 * σ) :=
        mul_le_of_le_one_right (by positivity) (min_le_right _ _)
      have hnn : 0 ≤ ε_star / σ := by positivity
      have h2 : ε_star / (16 * σ) ≤ ε_star / (4 * σ) := by
        have ha : ε_star / (16 * σ) = 1 / 16 * (ε_star / σ) := by ring
        have hb : ε_star / (4 * σ) = 1 / 4 * (ε_star / σ) := by ring
        linarith
      linarith [hq_inv n]
    have hqn_geom : q n ≤ ε_star / (16 * σ) * D_max * θ ^ n := by
      have h1 : min (ξ₂ n - ξ₁ n) 1 ≤ D_max * θ ^ n := (min_le_left _ _).trans (hd_bd n)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε_star / (16 * σ) by positivity)
      linarith [hq_inv n]
    have hσqn_geom : σ * q n ≤ ε_star / 16 * D_max * θ ^ n := by
      have h1 := mul_le_mul_of_nonneg_left hqn_geom hσ.le
      have heq : σ * (ε_star / (16 * σ) * D_max * θ ^ n) = ε_star / 16 * D_max * θ ^ n := by
        field_simp [hσ.ne']
      linarith
    have hsub_t := waveSubsol_le_autonomous (ξ₀ := ξ₂ n) (q₀ := q n)
      hf hU hU_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond (hq_nn n) hqn_le_δ₀ (hu.timeShift htn_nn)
      (fun r hr y ↦ hu_mem _ (by linarith) y) (fun y ↦ (hsand n y).1) τ hτ_nn x
    have hsup_t := le_waveSupersol_autonomous (ξ₀ := ξ₁ n) (q₀ := q n)
      hf hU hU_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond (hq_nn n) hqn_le_δ₀ (hu.timeShift htn_nn)
      (fun r hr y ↦ hu_mem _ (by linarith) y) (fun y ↦ (hsand n y).2) τ hτ_nn x
    rw [show t₀ + (n : ℝ) * ΔT + τ = t by dsimp only [τ]; ring] at hsub_t hsup_t
    rw [waveSubsol_apply, zero_add] at hsub_t
    rw [waveSupersol_apply] at hsup_t
    have hexp_le1 : Real.exp (-β * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ_nn)
    have hexp_pos : 0 < Real.exp (-β * τ) := Real.exp_pos _
    have hσ_term : |σ * q n * (1 - Real.exp (-β * τ))| ≤ ε_star / 16 * D_max * θ ^ n := by
      have hnn : 0 ≤ σ * q n * (1 - Real.exp (-β * τ)) :=
        mul_nonneg (mul_nonneg hσ.le (hq_nn n)) (sub_nonneg.mpr hexp_le1)
      rw [abs_of_nonneg hnn]
      exact (mul_le_of_le_one_right (mul_nonneg hσ.le (hq_nn n)) (by linarith)).trans hσqn_geom
    have hq_term : q n * Real.exp (-β * τ) ≤ ε_star / (16 * σ) * D_max * θ ^ n :=
      (mul_le_of_le_one_right (hq_nn n) hexp_le1).trans hqn_geom
    have hlow_arg : |(x - c * τ - ξ₂ n - σ * q n * (1 - Real.exp (-β * τ))) -
        (x - c * t - x₀)| ≤ (D_max + 2 * D_max / (1 - θ) + ε_star / 16 * D_max) * θ ^ n := by
      have heq : (x - c * τ - ξ₂ n - σ * q n * (1 - Real.exp (-β * τ))) -
          (x - c * t - x₀) =
          -(ξ₂ n - c * (t₀ + (n : ℝ) * ΔT) - x₀) - σ * q n * (1 - Real.exp (-β * τ)) := by
        dsimp only [τ]; ring
      rw [heq]
      have htri := abs_sub (-(ξ₂ n - c * (t₀ + (n : ℝ) * ΔT) - x₀))
        (σ * q n * (1 - Real.exp (-β * τ)))
      rw [abs_neg] at htri
      linarith [hb_dist n]
    have hup_arg : |(x - c * τ - ξ₁ n + σ * q n * (1 - Real.exp (-β * τ))) -
        (x - c * t - x₀)| ≤ (D_max + 2 * D_max / (1 - θ) + ε_star / 16 * D_max) * θ ^ n := by
      have heq : (x - c * τ - ξ₁ n + σ * q n * (1 - Real.exp (-β * τ))) -
          (x - c * t - x₀) =
          -(ξ₁ n - c * (t₀ + (n : ℝ) * ΔT) - x₀) + σ * q n * (1 - Real.exp (-β * τ)) := by
        dsimp only [τ]; ring
      rw [heq]
      have htri := abs_add_le (-(ξ₁ n - c * (t₀ + (n : ℝ) * ΔT) - x₀))
        (σ * q n * (1 - Real.exp (-β * τ)))
      rw [abs_neg] at htri
      have ha_le : |ξ₁ n - c * (t₀ + (n : ℝ) * ΔT) - x₀| ≤
          (D_max + 2 * D_max / (1 - θ)) * θ ^ n := by
        have h1 := ha_dist n
        have h2 : 0 ≤ D_max * θ ^ n := by positivity
        have hrew : (D_max + 2 * D_max / (1 - θ)) * θ ^ n =
            D_max * θ ^ n + 2 * D_max * θ ^ n / (1 - θ) := by ring
        linarith
      linarith
    have hU_low := (wave_abs_sub_le hU.1.differentiable hMU _ _).trans
      (mul_le_mul_of_nonneg_left hlow_arg hMU_pos.le)
    have hU_up := (wave_abs_sub_le hU.1.differentiable hMU _ _).trans
      (mul_le_mul_of_nonneg_left hup_arg hMU_pos.le)
    have herr_geom : |u t x - U (x - c * t - x₀)| ≤ C_err * θ ^ n := by
      rw [abs_le]
      have hrew : C_err * θ ^ n =
          M_U * ((D_max + 2 * D_max / (1 - θ) + ε_star / 16 * D_max) * θ ^ n) +
          ε_star / (16 * σ) * D_max * θ ^ n := by dsimp only [C_err]; ring
      exact ⟨by linarith [(abs_le.mp hU_low).1], by linarith [(abs_le.mp hU_up).2]⟩
    have hθn_exp : θ ^ n ≤ (1 / θ) * Real.exp (ω * t₀) * Real.exp (-ω * t) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hθ_pos]
      have hlog_neg : Real.log θ < 0 := Real.log_neg hθ_pos hθ_lt1
      have h1 : (n : ℝ) * Real.log θ ≤ ((t - t₀) / ΔT - 1) * Real.log θ :=
        mul_le_mul_of_nonpos_right (by linarith) hlog_neg.le
      have h2 : ((t - t₀) / ΔT - 1) * Real.log θ = -Real.log θ + ω * t₀ + (-ω * t) := by
        dsimp only [ω]; field_simp [hΔT_pos.ne']; ring
      rw [h2] at h1
      calc Real.exp (Real.log θ * (n : ℝ))
          = Real.exp ((n : ℝ) * Real.log θ) := by rw [mul_comm]
        _ ≤ Real.exp (-Real.log θ + ω * t₀ + (-ω * t)) := Real.exp_le_exp.mpr h1
        _ = Real.exp (-Real.log θ) * Real.exp (ω * t₀) * Real.exp (-ω * t) := by
            rw [Real.exp_add, Real.exp_add]
        _ = (1 / θ) * Real.exp (ω * t₀) * Real.exp (-ω * t) := by
            rw [Real.exp_neg, Real.exp_log hθ_pos, one_div]
    calc |u t x - U (x - c * t - x₀)|
        ≤ C_err * θ ^ n := herr_geom
      _ ≤ C_err * ((1 / θ) * Real.exp (ω * t₀) * Real.exp (-ω * t)) :=
          mul_le_mul_of_nonneg_left hθn_exp hCerr_pos.le
      _ = (C_err / θ * Real.exp (ω * t₀)) * Real.exp (-ω * t) := by ring
      _ ≤ K * Real.exp (-ω * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · push Not at ht_ge
    have h1 : |u t x - U (x - c * t - x₀)| ≤ 1 := by
      have hm1 := hu_mem t ht x
      have hm2 := hU.2.1 (x - c * t - x₀)
      exact abs_le.mpr ⟨by linarith [hm1.1, hm2.2], by linarith [hm1.2, hm2.1]⟩
    have h2 : 1 ≤ Real.exp (ω * t₀) * Real.exp (-ω * t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hnn : 0 ≤ ω * (t₀ - t) := mul_nonneg hω_pos.le (by linarith)
      linarith
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- **Fife--McLeod (1977) global exponential stability of bistable traveling-wave fronts.**
Let `f` be a compact-interval bistable nonlinearity with unstable zero `η ∈ (0, 1)`, let `(c, U)`
be a monotone unit-interval traveling wave (`∀ s, 0 < deriv U s`), and let `u` be a `[0, 1]`-valued
global Duhamel solution of `∂_t u - ∂_{xx} u = f(u)` with separated initial data:
`u₀(x) ≤ a < η` for `x ≤ -R` and `u₀(x) ≥ b > η` for `x ≥ R`. Then there exist a shift `x₀ ∈ ℝ`
and positive constants `K, ω > 0` such that for all `t ≥ 0` and `x ∈ ℝ`,
$$|u(t, x) - U(x - c t - x_0)| \le K e^{-\omega t}.$$ -/
theorem exists_exp_convergence_to_travelingWave {f U u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {η c a b R : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) (ha : a < η) (hb : η < b)
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    (hL : ∀ x ≤ -R, u₀ x ≤ a) (hR : ∀ x ≥ R, b ≤ u₀ x) :
    ∃ x₀ K ω : ℝ, 0 < K ∧ 0 < ω ∧
      ∀ t ≥ 0, ∀ x : ℝ, |u t x - U (x - c * t - x₀)| ≤ K * Real.exp (-ω * t) := by
  have hU_mono : Monotone U := (strictMono_of_deriv_pos hU_pos).monotone
  obtain ⟨δ₀, β, σ, K_f, κ₀, hδ₀_pos, _, hβ, hσ, _, _, hLip_f, hd_f, hκ₀, hσ_cond⟩ :=
    exists_bistable_barrier_constants hf hU hU_pos
  obtain ⟨M_U, hMU_pos, hMU⟩ := exists_bound_deriv_of_isUnitIntervalTravelingWave hf.continuousOn hU
  obtain ⟨s_min, _, hs_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hU.1.continuous_deriv.continuousOn
  set m₁ : ℝ := deriv U s_min
  have hm₁_pos : 0 < m₁ := hU_pos s_min
  have hm₁ : ∀ s ∈ Icc (-1 : ℝ) 1, m₁ ≤ deriv U s := fun s hs ↦ hs_min hs
  obtain ⟨A_bot, hAbot⟩ := Filter.eventually_atBot.mp
    ((tendsto_deriv_atBot_zero_of_isUnitIntervalTravelingWave hf.continuousOn hU).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (8 * σ))))
  obtain ⟨A_top, hAtop⟩ := Filter.eventually_atTop.mp
    ((tendsto_deriv_atTop_zero_of_isUnitIntervalTravelingWave hf.continuousOn hU).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (8 * σ))))
  set R₀ : ℝ := max 1 (max (-A_bot) A_top)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have htail : ∀ s : ℝ, R₀ ≤ |s| → deriv U s ≤ 1 / (8 * σ) := fun s hs ↦ by
    rcases le_or_gt 0 s with hnn | hneg
    · rw [abs_of_nonneg hnn] at hs
      exact (hAtop s (((le_max_right _ _).trans (le_max_right _ _)).trans hs)).le
    · rw [abs_of_neg hneg] at hs
      have h1 : -A_bot ≤ -s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
      exact (hAbot s (by linarith)).le
  -- Initial finite-time trapping at T₀
  obtain ⟨T₀, ξ₁_init, ξ₂_init0, hT₀_nn, hξ₀_le, htrap₀⟩ :=
    exists_trapped_between_waves_of_separated hf hU ha hb hδ₀_pos hu hu_mem hL hR
  set ξ₂_init : ℝ := max ξ₂_init0 (ξ₁_init + 1)
  have hgap₀_ge1 : 1 ≤ ξ₂_init - ξ₁_init := by linarith [le_max_right ξ₂_init0 (ξ₁_init + 1)]
  have htrap₀' : ∀ x : ℝ, U (x - ξ₂_init) - δ₀ ≤ u T₀ x ∧ u T₀ x ≤ U (x - ξ₁_init) + δ₀ := fun x ↦
    ⟨(sub_le_sub_right (hU_mono (by linarith [le_max_left ξ₂_init0 (ξ₁_init + 1)])) δ₀).trans
      (htrap₀ x).1, (htrap₀ x).2⟩
  set D_max : ℝ := (ξ₂_init - ξ₁_init) + 2 * σ * δ₀
  have hDmax_ge1 : 1 ≤ D_max := by
    have hpos : 0 < σ * δ₀ := mul_pos hσ hδ₀_pos
    dsimp only [D_max]; linarith
  set D_ker : ℝ := R₀ + 1 + |c| + D_max + σ * δ₀
  set α₀ : ℝ := Real.exp (-K_f) * TauCeti.heatKernel 1 (D_ker + 1) * m₁ / 4
  have hα₀_pos : 0 < α₀ := by
    dsimp only [α₀]
    exact div_pos (mul_pos (mul_pos (Real.exp_pos _) (TauCeti.heatKernel_pos one_pos _)) hm₁_pos)
      (by norm_num)
  set ε_star : ℝ := min (1 / 2) (min (α₀ / M_U) (4 * σ * δ₀))
  have hε_pos : 0 < ε_star :=
    lt_min (by norm_num) (lt_min (div_pos hα₀_pos hMU_pos) (by positivity))
  have hε_half : ε_star ≤ 1 / 2 := min_le_left _ _
  have hε_MU : M_U * ε_star ≤ α₀ := by
    have h1 : ε_star ≤ α₀ / M_U := (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ hMU_pos).mp h1
    linarith
  have hε_δ₀ : ε_star / (4 * σ) ≤ δ₀ := by
    have h1 : ε_star ≤ 4 * σ * δ₀ := (min_le_right _ _).trans (min_le_right _ _)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  -- Burn-in time T_init so that defect enters the proportional invariant
  set T_init : ℝ := max 0 (Real.log (16 * σ * δ₀ / ε_star) / β)
  have hTinit_nn : 0 ≤ T_init := le_max_left _ _
  have hq0_le : δ₀ * Real.exp (-β * T_init) ≤ ε_star / (16 * σ) := by
    have h1 : Real.log (16 * σ * δ₀ / ε_star) / β ≤ T_init := le_max_right _ _
    have h2 : Real.log (16 * σ * δ₀ / ε_star) ≤ β * T_init := by
      have := (div_le_iff₀ hβ).mp h1; linarith
    have h3 : Real.exp (-β * T_init) ≤ (16 * σ * δ₀ / ε_star)⁻¹ := by
      rw [← Real.exp_log (by positivity : 0 < 16 * σ * δ₀ / ε_star), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc δ₀ * Real.exp (-β * T_init)
        ≤ δ₀ * (16 * σ * δ₀ / ε_star)⁻¹ := mul_le_mul_of_nonneg_left h3 hδ₀_pos.le
      _ = ε_star / (16 * σ) := by field_simp [hσ.ne', hδ₀_pos.ne', hε_pos.ne']
  -- State at t₀ = T₀ + T_init
  set t₀ : ℝ := T₀ + T_init
  have ht₀_nn : 0 ≤ t₀ := add_nonneg hT₀_nn hTinit_nn
  set ξ₁_0 : ℝ := ξ₁_init + c * T_init - σ * δ₀ * (1 - Real.exp (-β * T_init))
  set ξ₂_0 : ℝ := ξ₂_init + c * T_init + σ * δ₀ * (1 - Real.exp (-β * T_init))
  set q_0 : ℝ := δ₀ * Real.exp (-β * T_init)
  have hsand_0 : ∀ x : ℝ, U (x - ξ₂_0) - q_0 ≤ u t₀ x ∧ u t₀ x ≤ U (x - ξ₁_0) + q_0 := by
    have hu_T0 := hu.timeShift hT₀_nn
    have hsub0 := waveSubsol_le_autonomous (ξ₀ := ξ₂_init) (q₀ := δ₀) hf hU hU_pos hβ hσ hLip_f hd_f
      hκ₀ hσ_cond hδ₀_pos.le le_rfl hu_T0 (fun τ hτ x ↦ hu_mem (T₀ + τ) (by linarith) x)
      (fun x ↦ (htrap₀' x).1) T_init hTinit_nn
    have hsup0 := le_waveSupersol_autonomous (ξ₀ := ξ₁_init) (q₀ := δ₀) hf hU hU_pos hβ hσ hLip_f
      hd_f hκ₀ hσ_cond hδ₀_pos.le le_rfl hu_T0 (fun τ hτ x ↦ hu_mem (T₀ + τ) (by linarith) x)
      (fun x ↦ (htrap₀' x).2) T_init hTinit_nn
    intro x
    refine ⟨?_, ?_⟩
    · have h1 := hsub0 x; rw [waveSubsol_apply, zero_add] at h1
      have harg : x - ξ₂_0 = x - c * T_init - ξ₂_init - σ * δ₀ * (1 - Real.exp (-β * T_init)) := by
        dsimp only [ξ₂_0]; ring
      rwa [harg]
    · have h1 := hsup0 x; rw [waveSupersol_apply] at h1
      have harg : x - ξ₁_0 = x - c * T_init - ξ₁_init + σ * δ₀ * (1 - Real.exp (-β * T_init)) := by
        dsimp only [ξ₁_0]; ring
      rwa [harg]
  have hd0_ge1 : 1 ≤ ξ₂_0 - ξ₁_0 := by
    have hexp_le : Real.exp (-β * T_init) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hTinit_nn)
    have hnn : 0 ≤ σ * δ₀ * (1 - Real.exp (-β * T_init)) :=
      mul_nonneg (mul_nonneg hσ.le hδ₀_pos.le) (sub_nonneg.mpr hexp_le)
    dsimp only [ξ₁_0, ξ₂_0]; linarith
  have hd0_le : ξ₂_0 - ξ₁_0 ≤ D_max := by
    have hexp_pos : 0 < Real.exp (-β * T_init) := Real.exp_pos _
    have hle : σ * δ₀ * (1 - Real.exp (-β * T_init)) ≤ σ * δ₀ :=
      mul_le_of_le_one_right (mul_nonneg hσ.le hδ₀_pos.le) (by linarith)
    dsimp only [ξ₁_0, ξ₂_0, D_max]; linarith
  -- Iterative squeezing sequence on times t₀ + n * ΔT
  set ΔT : ℝ := 1 + Real.log 6 / β
  have hΔT_pos : 0 < ΔT := by
    have : 0 < Real.log 6 / β := div_pos (Real.log_pos (by norm_num)) hβ
    dsimp only [ΔT]; linarith
  set θ : ℝ := 1 - ε_star / (2 * D_max)
  have hθ_pos : 0 < θ := by dsimp only [θ]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith [show 0 < ε_star / (2 * D_max) by positivity]
  let P (n : ℕ) (s : ℝ × ℝ × ℝ) : Prop :=
    s.1 ≤ s.2.1 ∧ s.2.1 - s.1 ≤ D_max * θ ^ n ∧ 0 ≤ s.2.2 ∧
      s.2.2 ≤ ε_star / (16 * σ) * min (s.2.1 - s.1) 1 ∧
      ∀ x : ℝ, U (x - s.2.1) - s.2.2 ≤ u (t₀ + (n : ℝ) * ΔT) x ∧
        u (t₀ + (n : ℝ) * ΔT) x ≤ U (x - s.1) + s.2.2
  have hbase : P 0 (ξ₁_0, ξ₂_0, q_0) := by
    refine ⟨by linarith, by simpa using hd0_le, by positivity, ?_, fun x ↦ by simpa using hsand_0 x⟩
    rw [min_eq_right hd0_ge1, mul_one]; exact hq0_le
  have hstep_rec : ∀ n s, P n s → ∃ s', P (n + 1) s' ∧
      |s'.1 - c * ΔT - s.1| ≤ 2 * (s.2.1 - s.1) ∧
      |s'.2.1 - c * ΔT - s.2.1| ≤ 2 * (s.2.1 - s.1) := by
    rintro n ⟨ξ₁, ξ₂, q⟩ ⟨hξ_le, hd_bd, hq_nn, hq_inv, hsand⟩
    have htn_nn : 0 ≤ t₀ + (n : ℝ) * ΔT :=
      add_nonneg ht₀_nn (mul_nonneg (Nat.cast_nonneg n) hΔT_pos.le)
    have hθn_le1 : θ ^ n ≤ 1 := pow_le_one₀ hθ_pos.le hθ_lt1.le
    have hd_Dmax : ξ₂ - ξ₁ ≤ D_max := hd_bd.trans (mul_le_of_le_one_right (by linarith) hθn_le1)
    obtain ⟨ξ₁', ξ₂', q', hξ'_le, hd'_shrink, hmov1, hmov2, hq'_nn, hq'_inv, hsand'⟩ :=
      squeezing_step (D_max := D_max) hf hU hU_pos hδ₀_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond
        hMU hm₁_pos hm₁ hR₀_ge1 htail (by linarith) hε_pos hε_half hε_MU hε_δ₀
        (hu.timeShift htn_nn) (fun τ hτ x ↦ hu_mem _ (by linarith) x) hξ_le hd_Dmax hq_nn hq_inv
        hsand
    have hmin_ge : (ξ₂ - ξ₁) / D_max ≤ min (ξ₂ - ξ₁) 1 := by
      refine le_min (div_le_self (sub_nonneg.mpr hξ_le) hDmax_ge1)
        ((div_le_one (by positivity)).mpr hd_Dmax)
    have hd'_geom : ξ₂' - ξ₁' ≤ D_max * θ ^ (n + 1) := by
      have h1 : ξ₂' - ξ₁' ≤ θ * (ξ₂ - ξ₁) := by
        have hmul : (ε_star / 2) * ((ξ₂ - ξ₁) / D_max) ≤ (ε_star / 2) * min (ξ₂ - ξ₁) 1 :=
          mul_le_mul_of_nonneg_left hmin_ge (by positivity)
        have hrew : θ * (ξ₂ - ξ₁) = (ξ₂ - ξ₁) - (ε_star / 2) * ((ξ₂ - ξ₁) / D_max) := by
          dsimp only [θ]; field_simp [show D_max ≠ 0 by linarith]
        linarith
      calc ξ₂' - ξ₁' ≤ θ * (ξ₂ - ξ₁) := h1
        _ ≤ θ * (D_max * θ ^ n) := mul_le_mul_of_nonneg_left hd_bd hθ_pos.le
        _ = D_max * θ ^ (n + 1) := by rw [pow_succ]; ring
    have htime_eq : t₀ + (n : ℝ) * ΔT + (1 + Real.log 6 / β) = t₀ + ((n + 1 : ℕ) : ℝ) * ΔT := by
      dsimp only [ΔT]; push_cast; ring
    refine ⟨(ξ₁', ξ₂', q'), ⟨hξ'_le, hd'_geom, hq'_nn, hq'_inv, fun x ↦ ?_⟩, hmov1, hmov2⟩
    simpa only [htime_eq] using hsand' x
  -- Construct the sequence via Nat.rec + Classical.choose
  let next (n : ℕ) (p : {s // P n s}) : {s' // P (n + 1) s' ∧
      |s'.1 - c * ΔT - p.1.1| ≤ 2 * (p.1.2.1 - p.1.1) ∧
      |s'.2.1 - c * ΔT - p.1.2.1| ≤ 2 * (p.1.2.1 - p.1.1)} :=
    ⟨Classical.choose (hstep_rec n p.1 p.2), Classical.choose_spec (hstep_rec n p.1 p.2)⟩
  let seq : ∀ n : ℕ, {s // P n s} := Nat.rec ⟨(ξ₁_0, ξ₂_0, q_0), hbase⟩ fun n p ↦
    ⟨(next n p).1, (next n p).2.1⟩
  let a_seq : ℕ → ℝ := fun n ↦ (seq n).1.1 - c * (t₀ + (n : ℝ) * ΔT)
  let b_seq : ℕ → ℝ := fun n ↦ (seq n).1.2.1 - c * (t₀ + (n : ℝ) * ΔT)
  have ha_step : ∀ n : ℕ, dist (a_seq n) (a_seq (n + 1)) ≤ (2 * D_max) * θ ^ n := fun n ↦ by
    have hstep := (next n (seq n)).2.2.1
    have hbd := (seq n).2.2.1
    have hseq_succ : (seq (n + 1)).1 = (next n (seq n)).1 := rfl
    have hdiff : a_seq (n + 1) - a_seq n = (next n (seq n)).1.1 - c * ΔT - (seq n).1.1 := by
      dsimp only [a_seq]; rw [hseq_succ]; push_cast; ring
    rw [dist_comm, Real.dist_eq, hdiff]
    calc |(next n (seq n)).1.1 - c * ΔT - (seq n).1.1|
        ≤ 2 * ((seq n).1.2.1 - (seq n).1.1) := hstep
      _ ≤ 2 * (D_max * θ ^ n) := mul_le_mul_of_nonneg_left hbd zero_le_two
      _ = (2 * D_max) * θ ^ n := by ring
  have ha_cauchy : CauchySeq a_seq := cauchySeq_of_le_geometric θ (2 * D_max) hθ_lt1 ha_step
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete ha_cauchy
  have ha_dist : ∀ n : ℕ, |a_seq n - x₀| ≤ (2 * D_max) * θ ^ n / (1 - θ) := fun n ↦ by
    simpa [Real.dist_eq] using
      dist_le_of_le_geometric_of_tendsto θ (2 * D_max) hθ_lt1 ha_step hx₀ n
  have hb_dist : ∀ n : ℕ, |b_seq n - x₀| ≤ (D_max + 2 * D_max / (1 - θ)) * θ ^ n := fun n ↦ by
    have hba : b_seq n - a_seq n = (seq n).1.2.1 - (seq n).1.1 := by
      dsimp only [a_seq, b_seq]; ring
    have htri : |b_seq n - x₀| ≤ |b_seq n - a_seq n| + |a_seq n - x₀| := by
      simpa [sub_add_sub_cancel] using abs_add_le (b_seq n - a_seq n) (a_seq n - x₀)
    have h1 : |b_seq n - a_seq n| ≤ D_max * θ ^ n := by
      rw [hba, abs_of_nonneg (sub_nonneg.mpr (seq n).2.1)]; exact (seq n).2.2.1
    have h2 := ha_dist n
    have hrew : (D_max + 2 * D_max / (1 - θ)) * θ ^ n =
        D_max * θ ^ n + 2 * D_max * θ ^ n / (1 - θ) := by ring
    linarith
  obtain ⟨K, ω, hK_pos, hω_pos, hconv⟩ := exp_bound_of_discrete_sandwich
    (ξ₁ := fun n ↦ (seq n).1.1) (ξ₂ := fun n ↦ (seq n).1.2.1) (q := fun n ↦ (seq n).1.2.2)
    hf hU hU_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond hMU_pos hMU (by linarith) hε_pos hε_δ₀
    ht₀_nn hΔT_pos hθ_pos hθ_lt1 hu hu_mem
    (fun n ↦ (seq n).2.2.1) (fun n ↦ (seq n).2.2.2.1) (fun n ↦ (seq n).2.2.2.2.1)
    (fun n ↦ (seq n).2.2.2.2.2) ha_dist hb_dist
  exact ⟨x₀, K, ω, hK_pos, hω_pos, hconv⟩

/-- **Fife--McLeod global exponential stability (limsup/liminf formulation).**
If a `[0, 1]`-valued global Duhamel solution `u` of `∂_t u - ∂_{xx} u = f(u)` satisfies
`Filter.limsup u₀ atBot < η` and `η < Filter.liminf u₀ atTop`, then `u` converges uniformly and
exponentially fast to a shifted traveling wave `U(x - c t - x₀)`. -/
theorem exists_exp_convergence_to_travelingWave_of_limsup_liminf {f U u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {η c : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s)
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    (hlimL : Filter.limsup u₀ atBot < η) (hlimR : η < Filter.liminf u₀ atTop) :
    ∃ x₀ K ω : ℝ, 0 < K ∧ 0 < ω ∧
      ∀ t ≥ 0, ∀ x : ℝ, |u t x - U (x - c * t - x₀)| ≤ K * Real.exp (-ω * t) := by
  have hu0_mem : ∀ x : ℝ, u₀ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
    rw [← hu.initial_eq x]; exact hu_mem 0 le_rfl x
  set a : ℝ := (Filter.limsup u₀ atBot + η) / 2
  set b : ℝ := (η + Filter.liminf u₀ atTop) / 2
  have ha : a < η := by dsimp only [a]; linarith
  have hb : η < b := by dsimp only [b]; linarith
  have hbddL : IsBoundedUnder (· ≤ ·) atBot u₀ :=
    ⟨1, eventually_map.mpr (.of_forall fun x ↦ (hu0_mem x).2)⟩
  have hbddR : IsBoundedUnder (· ≥ ·) atTop u₀ :=
    ⟨0, eventually_map.mpr (.of_forall fun x ↦ (hu0_mem x).1)⟩
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atBot.mp
    (Filter.eventually_lt_of_limsup_lt (by dsimp only [a]; linarith : Filter.limsup u₀ atBot < a)
      hbddL)
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_lt_liminf (by dsimp only [b]; linarith : b < Filter.liminf u₀ atTop)
      hbddR)
  exact exists_exp_convergence_to_travelingWave (R := max (-R₁) R₂) hf hU hU_pos ha hb hu hu_mem
    (fun x hx ↦ (hR₁ x (by linarith [le_max_left (-R₁) R₂])).le)
    (fun x hx ↦ (hR₂ x ((le_max_right (-R₁) R₂).trans hx)).le)

/-- **Fife--McLeod global exponential stability (asymptotic-limit formulation).**
If `u₀(x) → L₁ < η` as `x → -∞` and `u₀(x) → L₂ > η` as `x → +∞`, then the `[0, 1]`-valued
global Duhamel solution converges uniformly and exponentially fast to a shifted traveling wave. -/
theorem exists_exp_convergence_to_travelingWave_of_tendsto {f U u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {η c L₁ L₂ : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s)
    (hL₁ : L₁ < η) (hL₂ : η < L₂)
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    (htendL : Tendsto u₀ atBot (𝓝 L₁)) (htendR : Tendsto u₀ atTop (𝓝 L₂)) :
    ∃ x₀ K ω : ℝ, 0 < K ∧ 0 < ω ∧
      ∀ t ≥ 0, ∀ x : ℝ, |u t x - U (x - c * t - x₀)| ≤ K * Real.exp (-ω * t) := by
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atBot.mp
    (htendL.eventually (Iio_mem_nhds (by linarith : L₁ < (L₁ + η) / 2)))
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
    (htendR.eventually (Ioi_mem_nhds (by linarith : (η + L₂) / 2 < L₂)))
  exact exists_exp_convergence_to_travelingWave (R := max (-R₁) R₂) hf hU hU_pos
    (by linarith : (L₁ + η) / 2 < η) (by linarith : η < (η + L₂) / 2) hu hu_mem
    (fun x hx ↦ (hR₁ x (by linarith [le_max_left (-R₁) R₂])).le)
    (fun x hx ↦ (hR₂ x ((le_max_right (-R₁) R₂).trans hx)).le)

/-- **Uniqueness of the asymptotic wave shift.** If `u(t, x)` converges uniformly as `t → ∞` to
both `U(x - c t - x₁)` and `U(x - c t - x₂)` for a strictly monotone profile `U`, then `x₁ = x₂`. -/
theorem shift_unique_of_exp_convergence {U : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {c x₁ x₂ K₁ K₂ ω₁ ω₂ : ℝ}
    (hU_mono : StrictMono U) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂)
    (h1 : ∀ t ≥ 0, ∀ x : ℝ, |u t x - U (x - c * t - x₁)| ≤ K₁ * Real.exp (-ω₁ * t))
    (h2 : ∀ t ≥ 0, ∀ x : ℝ, |u t x - U (x - c * t - x₂)| ≤ K₂ * Real.exp (-ω₂ * t)) :
    x₁ = x₂ := by
  have heq : U (-x₁) = U (-x₂) := by
    have ht1 : Tendsto (fun t ↦ K₁ * Real.exp (-ω₁ * t)) atTop (𝓝 0) := by
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hω₁))).const_mul K₁
    have ht2 : Tendsto (fun t ↦ K₂ * Real.exp (-ω₂ * t)) atTop (𝓝 0) := by
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hω₂))).const_mul K₂
    have hsum :
        Tendsto (fun t ↦ K₁ * Real.exp (-ω₁ * t) + K₂ * Real.exp (-ω₂ * t)) atTop (𝓝 0) := by
      simpa using ht1.add ht2
    have hbound : ∀ t ≥ 0, |U (-x₁) - U (-x₂)| ≤
        K₁ * Real.exp (-ω₁ * t) + K₂ * Real.exp (-ω₂ * t) := fun t ht ↦ by
      have ha := h1 t ht (c * t)
      have hb := h2 t ht (c * t)
      simp only [sub_self, zero_sub] at ha hb
      calc |U (-x₁) - U (-x₂)|
          = |(U (-x₁) - u t (c * t)) + (u t (c * t) - U (-x₂))| := by ring_nf
        _ ≤ |U (-x₁) - u t (c * t)| + |u t (c * t) - U (-x₂)| := abs_add_le _ _
        _ = |u t (c * t) - U (-x₁)| + |u t (c * t) - U (-x₂)| := by rw [abs_sub_comm]
        _ ≤ K₁ * Real.exp (-ω₁ * t) + K₂ * Real.exp (-ω₂ * t) := add_le_add ha hb
    have hle0 : |U (-x₁) - U (-x₂)| ≤ 0 :=
      ge_of_tendsto hsum (Filter.eventually_atTop.mpr ⟨(0 : ℝ), hbound⟩)
    linarith [abs_nonpos_iff.mp hle0]
  have hneg : -x₁ = -x₂ := hU_mono.injective heq
  linarith

end FifeMcLeod

/-! ### Section 3: Concrete Non-Vacuity and Sharpness Witnesses on the Huxley Wave -/

section Witnesses

/-- **Non-vacuity witness for Fife--McLeod global exponential stability** on the Allee cubic
`f(u) = u (u - 1/3) (1 - u)` and the Heaviside step initial datum `u₀(x) = 1_{[0, ∞)}(x)`:
there exists a `[0, 1]`-valued global Duhamel solution converging uniformly and exponentially fast
to a uniquely determined translate of the Huxley traveling wave. -/
theorem exists_huxley_exp_convergence_witness :
    let f := alleeCubic (1 / 3)
    let c := Real.sqrt 2 * ((1 / 3 : ℝ) - 1 / 2)
    let u₀ : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun _ ↦ 1)
    ∃ u : ℝ → ℝ → ℝ, IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u ∧
      (∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1) ∧
      ∃ x₀ K ω : ℝ, 0 < K ∧ 0 < ω ∧
        ∀ t ≥ 0, ∀ x : ℝ, |u t x - huxleyWave (x - c * t - x₀)| ≤ K * Real.exp (-ω * t) := by
  intro f c u₀
  have hf : IsCompactIntervalBistable f (1 / 3) :=
    isCompactIntervalBistable_alleeCubic (by norm_num) (by norm_num)
  have hU := isUnitIntervalTravelingWave_huxleyWave (1 / 3)
  obtain ⟨K₀, hK₀⟩ := exists_lipschitzWith_compactBistableExt hf.contDiffOn
  obtain ⟨u, hu, hu_mem, _, _⟩ := exists_isGlobalDuhamelSolution_mem_Icc_zero_one
    (F := fun _ _ z ↦ f z) (u₀ := u₀)
    (stronglyMeasurable_const.indicator measurableSet_Ici)
    (fun x ↦ by by_cases hx : (0 : ℝ) ≤ x <;> simp [u₀, hx])
    ((contDiff_alleeCubic (1 / 3) (n := 1)).continuous.measurable.comp measurable_snd.snd)
    (fun _ _ _ ↦ by simp [f, alleeCubic_apply])
    (fun _ _ _ ↦ by simp [f, alleeCubic_apply])
    (fun _ _ ↦ ⟨(K₀ : ℝ), K₀.coe_nonneg, fun _ _ _ z₁ hz₁ z₂ hz₂ ↦ by
      rw [← compactBistableExt_eq_of_mem_Icc f hz₁, ← compactBistableExt_eq_of_mem_Icc f hz₂]
      simpa [Real.dist_eq] using hK₀.dist_le_mul z₁ z₂⟩)
  refine ⟨u, hu, hu_mem, exists_exp_convergence_to_travelingWave (R := 1) hf hU deriv_huxleyWave_pos
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) hu hu_mem
    (fun x hx ↦ by
      have hnot : ¬ (0 : ℝ) ≤ x := by linarith
      simp [u₀, hnot])
    (fun x hx ↦ by
      have hge : (0 : ℝ) ≤ x := by linarith
      simp [u₀, hge])⟩

/-- **Non-vacuity witness for small-harvesting perturbation invasion** on the invading Allee cubic
`f(u) = u (u - 1/3) (1 - u)` (`c = -√2 / 6 < 0`) with decaying localized harvesting
`m(t, x) = exp (-t) * (1 + x ^ 2)⁻¹`: the global Duhamel solution from `u₀ = 1_{[0, ∞)}` invades
pointwise to `1` everywhere on `ℝ`. -/
theorem exists_huxley_vanishing_harvest_invasion_witness :
    let f := alleeCubic (1 / 3)
    let m : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-t) * (1 + x ^ 2)⁻¹
    let u₀ : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun _ ↦ 1)
    ∃ θ : ℝ → ℝ → ℝ, IsGlobalDuhamelSolution (fun t x z ↦ f z - m t x * z) u₀ θ ∧
      (∀ t ≥ 0, ∀ x : ℝ, θ t x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x : ℝ, Tendsto (fun t ↦ θ t x) atTop (𝓝 1) := by
  intro f m u₀
  have hf : IsCompactIntervalBistable f (1 / 3) :=
    isCompactIntervalBistable_alleeCubic (by norm_num) (by norm_num)
  have hU := isUnitIntervalTravelingWave_huxleyWave (1 / 3)
  have hc : Real.sqrt 2 * ((1 / 3 : ℝ) - 1 / 2) < 0 :=
    mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr two_pos) (by norm_num)
  have hm_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ m t x := fun t _ x ↦ by
    dsimp only [m]; positivity
  have hm_le1 : ∀ t ≥ 0, ∀ x : ℝ, m t x ≤ 1 := fun t ht x ↦ by
    dsimp only [m]
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    exact (mul_le_of_le_one_right (Real.exp_pos _).le h2).trans h1
  obtain ⟨K₀, hK₀⟩ := exists_lipschitzWith_compactBistableExt hf.contDiffOn
  obtain ⟨θ, hθ, hθ_mem, _, _⟩ := exists_isGlobalDuhamelSolution_mem_Icc_zero_one
    (F := fun t x z ↦ f z - m t x * z) (u₀ := u₀)
    (stronglyMeasurable_const.indicator measurableSet_Ici)
    (fun x ↦ by by_cases hx : (0 : ℝ) ≤ x <;> simp [u₀, hx])
    (((contDiff_alleeCubic (1 / 3) (n := 1)).continuous.measurable.comp measurable_snd.snd).sub
      (((Real.continuous_exp.measurable.comp measurable_fst.neg).mul
        ((measurable_const.add (measurable_snd.fst.pow_const 2)).inv)).mul measurable_snd.snd))
    (fun _ _ _ ↦ by simp [f, alleeCubic_apply])
    (fun t ht x ↦ by
      simp only [f, alleeCubic_apply, sub_self, mul_zero, zero_sub, mul_one, neg_nonpos]
      exact hm_nn t ht x)
    (fun _ _ ↦ ⟨(K₀ : ℝ) + 1, by positivity, fun t ht x z₁ hz₁ z₂ hz₂ ↦ by
      have h1 : |f z₁ - f z₂| ≤ (K₀ : ℝ) * |z₁ - z₂| := by
        rw [← compactBistableExt_eq_of_mem_Icc f hz₁, ← compactBistableExt_eq_of_mem_Icc f hz₂]
        simpa [Real.dist_eq] using hK₀.dist_le_mul z₁ z₂
      have h2 : |m t x * z₁ - m t x * z₂| ≤ 1 * |z₁ - z₂| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hm_nn t ht.1 x)]
        exact mul_le_mul_of_nonneg_right (hm_le1 t ht.1 x) (abs_nonneg _)
      have htri : |f z₁ - m t x * z₁ - (f z₂ - m t x * z₂)| ≤
          |f z₁ - f z₂| + |m t x * z₁ - m t x * z₂| := by
        simpa [show f z₁ - m t x * z₁ - (f z₂ - m t x * z₂) =
          (f z₁ - f z₂) - (m t x * z₁ - m t x * z₂) by ring] using
          abs_sub (f z₁ - f z₂) (m t x * z₁ - m t x * z₂)
      linarith⟩)
  refine ⟨θ, hθ, hθ_mem, fun x ↦ tendsto_one_of_vanishing_harvest (R := 1) hf hU
    deriv_huxleyWave_pos hc (by norm_num : (1 / 3 : ℝ) < 1) hm_nn
    (fun _ _ ↦ ⟨1, fun t ht y ↦ hm_le1 t ht.1 y⟩)
    (fun ε hε ↦ ⟨max 0 (Real.log (1 / ε)), le_max_left _ _, fun t ht y ↦ by
      have h1 : Real.exp (-t) ≤ ε := by
        rw [← Real.exp_log hε]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (1 / ε) ≤ t := (le_max_right _ _).trans ht
        rw [one_div, Real.log_inv] at hlog; linarith
      exact (mul_le_of_le_one_right (Real.exp_pos _).le
        (inv_le_one_of_one_le₀ (by nlinarith))).trans h1⟩)
    (fun _ _ ε hε ↦ ⟨Real.sqrt (1 / ε), fun t ht y hy ↦ by
      have h1 : (1 + y ^ 2)⁻¹ ≤ ε := by
        have hsq : 1 / ε ≤ y ^ 2 := by
          rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / ε)]
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg ((Real.sqrt_nonneg _).trans hy)]
            exact hy)
        have hpos : 0 < 1 + y ^ 2 := by positivity
        rw [one_div] at hsq
        rw [inv_le_comm₀ hpos hε]; linarith
      exact (mul_le_of_le_one_left (by positivity)
        (Real.exp_le_one_iff.mpr (by linarith [ht.1]))).trans h1⟩)
    hθ hθ_mem (fun y hy ↦ by
      have hge : (0 : ℝ) ≤ y := by linarith
      simp [u₀, hge]) x⟩

/-- **Sharpness counterexample.** The identically-zero solution `u ≡ 0` of `∂_t u - ∂_{xx} u = f(u)`
(which violates `η < liminf_{x → +∞} u₀(x)`) does not converge uniformly to any shifted Huxley
traveling wave `huxleyWave (x - c t - x₀)`. -/
theorem not_exp_convergence_of_zero_solution (c : ℝ) :
    ¬ ∃ x₀ K ω : ℝ, 0 < K ∧ 0 < ω ∧
      ∀ t ≥ 0, ∀ x : ℝ, |(0 : ℝ) - huxleyWave (x - c * t - x₀)| ≤ K * Real.exp (-ω * t) := by
  rintro ⟨x₀, K, ω, _, hω, hconv⟩
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((by simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hω))).const_mul K :
      Tendsto (fun t ↦ K * Real.exp (-ω * t)) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  set t := max T 0
  have ht_nn : 0 ≤ t := le_max_right _ _
  have hK_lt : K * Real.exp (-ω * t) < 1 / 4 := hT t (le_max_left _ _)
  have h0 := hconv t ht_nn (c * t + x₀)
  simp only [show c * t + x₀ - c * t - x₀ = 0 by ring, huxleyWave_zero, zero_sub, abs_neg] at h0
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h0
  linarith

end Witnesses

end TauCeti.PDE
