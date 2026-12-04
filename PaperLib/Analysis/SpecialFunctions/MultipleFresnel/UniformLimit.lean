module

public import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberShift

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform Complex-Disk Convergence of the Cornu--Bloch Propagator

This module combines the decaying Weber asymptotics of
`PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberAsymptotics` with the uniform
$O(R^{1/4})$ bound for the growing Weber branch from
`PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberShift` to establish **uniform
convergence** of the Cornu--Bloch propagator on the closed unit disk
$\{\mu \in \mathbb{C} : \|\mu\| \le 1\}$:
$$Z(\mu; 0, R) \to e^{-\pi \mu / 8}, \qquad Z(\mu; -R, R) \to 2 e^{-\pi \mu / 4} - 1$$
as $R \to +\infty$, uniformly for $\|\mu\| \le 1$.

The restriction to the closed unit disk `Metric.closedBall (0 : ℂ) 1` (i.e., `‖μ / 8‖ ≤ 1 / 8`)
is inherited from the uniform growing-branch bound `Complex.norm_weberH_pos_le` in `WeberShift`.

## Main declarations

- `Complex.tendstoUniformlyOn_cornuSphereZ_zero_closedBall`: uniform half-line limit
  $Z(\mu; 0, R) \to e^{-\pi \mu / 8}$ on `Metric.closedBall 0 1`.
- `Complex.tendstoUniformlyOn_cornuSphereZ_symm`: uniform symmetric limit
  $Z(\mu; -R, R) \to 2 e^{-\pi \mu / 4} - 1$ on `Metric.closedBall 0 1`.
-/

public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Complex

private lemma cornuSpinorV_eq_weber_sub {α : ℂ} (hα : |α.im| < 1 / 2) (R : ℝ) :
    cornuSpinorV (8 * α) 0 R =
      (weberV 1 α R - weberV (-1) α R) / (2 * weberU 1 α 0) := by
  have hα_lo : -1 < α.im := by linarith [(abs_lt.mp hα).1]
  have hre : 0 < (1 - Complex.I * α / 2).re := by
    simp [Complex.mul_re]; linarith [(abs_lt.mp hα).1]
  have hU0_ne : weberU 1 α 0 ≠ 0 := by
    rw [weberU_zero_eq hα_lo 1]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_)
      (Complex.Gamma_ne_zero_of_re_pos hre)
    · intro h; have := congrArg Complex.re h; norm_num at this
    · rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  have hc_ne : 2 * weberU 1 α 0 ≠ 0 := mul_ne_zero (by norm_num) hU0_ne
  let U : ℝ → ℂ := fun t ↦ (weberU 1 α t - weberU (-1) α t) / (2 * weberU 1 α 0)
  let V : ℝ → ℂ := fun t ↦ (weberV 1 α t - weberV (-1) α t) / (2 * weberU 1 α 0)
  have hU_neg : weberU (-1) α 0 = -weberU 1 α 0 := by
    rw [weberU_zero_eq hα_lo (-1), weberU_zero_eq hα_lo 1]; push_cast; ring
  have hdiffU : ∀ t : ℝ, HasDerivAt (fun s ↦ U s - cornuSpinorU (8 * α) 0 s)
      (-((8 * α) / 4) * Complex.exp (-Complex.I * (t : ℂ) ^ 2) *
        (V t - cornuSpinorV (8 * α) 0 t)) t := fun t ↦ by
    have h1 := ((hasDerivAt_weberU hα_lo (by norm_num : (1 : ℝ) ^ 2 = 1) t).sub
      (hasDerivAt_weberU hα_lo (by norm_num : (-1 : ℝ) ^ 2 = 1) t)).div_const (2 * weberU 1 α 0)
    have h2 := hasDerivAt_cornuSpinorU (8 * α) 0 t
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [V]; field_simp [hc_ne]; ring
  have hdiffV : ∀ t : ℝ, HasDerivAt (fun s ↦ V s - cornuSpinorV (8 * α) 0 s)
      (Complex.exp (Complex.I * (t : ℂ) ^ 2) * (U t - cornuSpinorU (8 * α) 0 t)) t := fun t ↦ by
    have h1 := ((hasDerivAt_weberV hα_lo 1 t).sub
      (hasDerivAt_weberV hα_lo (-1) t)).div_const (2 * weberU 1 α 0)
    have h2 := hasDerivAt_cornuSpinorV (8 * α) 0 t
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [U]; field_simp [hc_ne]
  have hU0 : U 0 - cornuSpinorU (8 * α) 0 0 = 0 := by
    dsimp only [U]
    rw [cornuSpinorU_self, hU_neg, sub_neg_eq_add, ← two_mul, div_self hc_ne, sub_self]
  have hV0 : V 0 - cornuSpinorV (8 * α) 0 0 = 0 := by
    dsimp only [V]
    rw [cornuSpinorV_self, weberV_zero_eq 1 (-1) α, sub_self, zero_div, sub_self]
  have huniq := (cornuSpinor_ode_unique_zero hdiffU hdiffV hU0 hV0 R).2
  exact (sub_eq_zero.mp huniq).symm

private lemma continuous_const_cpow {c : ℂ} (hc : c ≠ 0) :
    Continuous fun z : ℂ ↦ c ^ z := by
  simp_rw [Complex.cpow_def_of_ne_zero hc]
  fun_prop

private lemma star_ofReal_cpow_neg_I_mul_star {R : ℝ} (hR : 0 < R) (α : ℂ) :
    star ((R : ℂ) ^ (-Complex.I * star α)) = (R : ℂ) ^ (Complex.I * α) := by
  have h := Complex.cpow_conj (R : ℂ) (-Complex.I * star α)
    (by rw [Complex.arg_ofReal_of_nonneg hR.le]; exact Real.pi_pos.ne)
  rw [Complex.conj_ofReal] at h
  change (starRingEnd ℂ) ((R : ℂ) ^ (-Complex.I * star α)) = _
  rw [← h]
  congr 1
  simp [Complex.conj_I]

/-- **Uniform half-line Cornu--Bloch limit on the closed unit disk**:
`Z(μ; 0, R) → exp (-π * μ / 8)` uniformly for `μ ∈ Metric.closedBall 0 1`. -/
theorem tendstoUniformlyOn_cornuSphereZ_zero_closedBall :
    TendstoUniformlyOn (fun R μ ↦ cornuSphereZ μ 0 R)
      (fun μ ↦ Complex.exp (-((Real.pi : ℂ) * μ / 8)))
      atTop (Metric.closedBall (0 : ℂ) 1) := by
  let S : Set ℂ := Metric.closedBall 0 1
  have hS_comp : IsCompact S := isCompact_closedBall 0 1
  let U0 : ℂ → ℂ := fun μ ↦ weberU 1 (μ / 8) 0
  let L : ℂ → ℂ := fun μ ↦
    2 * Complex.I * ((1 - Complex.I) ^ (-(1 - Complex.I * (μ / 8))) *
      Complex.Gamma (1 - Complex.I * (μ / 8)))
  let La : ℂ → ℂ := fun μ ↦
    -2 * Complex.I * ((1 + Complex.I) ^ (-(1 + Complex.I * (μ / 8))) *
      Complex.Gamma (1 + Complex.I * (μ / 8)))
  have hα_bound : ∀ μ ∈ S, ‖μ / 8‖ ≤ 1 / 8 ∧ |(μ / 8).im| ≤ 1 / 8 ∧ |(μ / 8).im| < 1 / 2 := by
    intro μ hμ
    have hμ1 : ‖μ‖ ≤ 1 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hμ
    have h1 : ‖μ / 8‖ ≤ 1 / 8 := by rw [norm_div, norm_ofNat]; linarith
    have h2 : |(μ / 8).im| ≤ 1 / 8 := (Complex.abs_im_le_norm _).trans h1
    exact ⟨h1, h2, lt_of_le_of_lt h2 (by norm_num)⟩
  have hU0_cont : ContinuousOn U0 S := by
    refine ContinuousOn.congr (f := fun μ ↦ (1 - Complex.I) * (2 : ℂ) ^ (-Complex.I * (μ / 8) / 2) *
        Complex.Gamma (1 - Complex.I * (μ / 8) / 2)) ?_ (fun μ hμ ↦ ?_)
    · intro μ hμ
      have him : |(μ / 8).im| < 1 / 2 := (hα_bound μ hμ).2.2
      have hre : 0 < (1 - Complex.I * (μ / 8) / 2).re := by
        have h1 : (1 - Complex.I * (μ / 8) / 2).re = 1 + (μ / 8).im / 2 := by
          simp [Complex.mul_re]; ring
        rw [h1]; linarith [(abs_lt.mp him).1]
      have hc_cpow : ContinuousAt (fun z : ℂ ↦ (2 : ℂ) ^ (-Complex.I * (z / 8) / 2)) μ :=
        (continuous_const_cpow (by norm_num : (2 : ℂ) ≠ 0)).continuousAt.comp (by fun_prop)
      have hc_gam : ContinuousAt (fun z : ℂ ↦ Complex.Gamma (1 - Complex.I * (z / 8) / 2)) μ :=
        (Complex.differentiableAt_Gamma _ (fun m hm ↦ by
          rw [hm] at hre; simp at hre; linarith)).continuousAt.comp (by fun_prop)
      exact ((continuousAt_const.mul hc_cpow).mul hc_gam).continuousWithinAt
    · have hlo : -1 < (μ / 8).im := by linarith [(abs_lt.mp (hα_bound μ hμ).2.2).1]
      dsimp only [U0]
      rw [weberU_zero_eq hlo 1]; simp
  have hU0_ne : ∀ μ ∈ S, U0 μ ≠ 0 := by
    intro μ hμ
    have hlo : -1 < (μ / 8).im := by linarith [(abs_lt.mp (hα_bound μ hμ).2.2).1]
    have hre : 0 < (1 - Complex.I * (μ / 8) / 2).re := by
      have h1 : (1 - Complex.I * (μ / 8) / 2).re = 1 + (μ / 8).im / 2 := by
        simp [Complex.mul_re]; ring
      rw [h1]; linarith [(abs_lt.mp (hα_bound μ hμ).2.2).1]
    dsimp only [U0]
    rw [weberU_zero_eq hlo 1]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_)
      (Complex.Gamma_ne_zero_of_re_pos hre)
    · intro h; have := congrArg Complex.re h; norm_num at this
    · rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  obtain ⟨cU, hcU_pos, hcU_le⟩ : ∃ c : ℝ, 0 < c ∧ ∀ μ ∈ S, c ≤ ‖U0 μ‖ := by
    have hne : S.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨μ₀, hμ₀, hmin⟩ := hS_comp.exists_isMinOn hne hU0_cont.norm
    exact ⟨‖U0 μ₀‖, norm_pos_iff.mpr (hU0_ne μ₀ hμ₀), fun μ hμ ↦ hmin hμ⟩
  obtain ⟨MU, hMU_pos, hMU_ge⟩ : ∃ M : ℝ, 0 < M ∧ ∀ μ ∈ S, ‖weberU (-1) (μ / 8) 0‖ ≤ M := by
    have hne : S.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨μ₀, hμ₀, hmax⟩ := hS_comp.exists_isMaxOn hne hU0_cont.norm
    refine ⟨‖U0 μ₀‖ + 1, by positivity, fun μ hμ ↦ ?_⟩
    have hlo : -1 < (μ / 8).im := by linarith [(abs_lt.mp (hα_bound μ hμ).2.2).1]
    have hneg : weberU (-1) (μ / 8) 0 = -U0 μ := by
      dsimp only [U0]; rw [weberU_zero_eq hlo (-1), weberU_zero_eq hlo 1]; push_cast; ring
    have hle : ‖U0 μ‖ ≤ ‖U0 μ₀‖ := hmax hμ
    rw [hneg, norm_neg]
    linarith
  have hL_cont : ContinuousOn L S := by
    intro μ hμ
    have hre : 0 < (1 - Complex.I * (μ / 8)).re := by
      have h1 : (1 - Complex.I * (μ / 8)).re = 1 + (μ / 8).im := by simp [Complex.mul_re]
      rw [h1]; linarith [(abs_lt.mp (hα_bound μ hμ).2.2).1]
    have hc1 : ContinuousAt (fun z : ℂ ↦ (1 - Complex.I : ℂ) ^ (-(1 - Complex.I * (z / 8)))) μ :=
      (continuous_const_cpow
        (by intro h; have := congrArg Complex.re h; norm_num at this)).continuousAt.comp
        (by fun_prop)
    have hc2 : ContinuousAt (fun z : ℂ ↦ Complex.Gamma (1 - Complex.I * (z / 8))) μ :=
      (Complex.differentiableAt_Gamma _ (fun m hm ↦ by
        rw [hm] at hre; simp at hre; linarith)).continuousAt.comp (by fun_prop)
    exact (continuousAt_const.mul (hc1.mul hc2)).continuousWithinAt
  have hLa_cont : ContinuousOn La S := by
    intro μ hμ
    have hre : 0 < (1 + Complex.I * (μ / 8)).re := by
      have h1 : (1 + Complex.I * (μ / 8)).re = 1 - (μ / 8).im := by simp [Complex.mul_re]; ring
      rw [h1]; linarith [(abs_lt.mp (hα_bound μ hμ).2.2).2]
    have hc1 : ContinuousAt (fun z : ℂ ↦ (1 + Complex.I : ℂ) ^ (-(1 + Complex.I * (z / 8)))) μ :=
      (continuous_const_cpow
        (by intro h; have := congrArg Complex.re h; norm_num at this)).continuousAt.comp
        (by fun_prop)
    have hc2 : ContinuousAt (fun z : ℂ ↦ Complex.Gamma (1 + Complex.I * (z / 8))) μ :=
      (Complex.differentiableAt_Gamma _ (fun m hm ↦ by
        rw [hm] at hre; simp at hre; linarith)).continuousAt.comp (by fun_prop)
    exact (continuousAt_const.mul (hc1.mul hc2)).continuousWithinAt
  have hLLa_eq : ∀ μ : ℂ, L μ * La μ =
      4 * ((1 - Complex.I) ^ (-(1 - Complex.I * (μ / 8))) *
          Complex.Gamma (1 - Complex.I * (μ / 8))) *
        ((1 + Complex.I) ^ (-(1 + Complex.I * (μ / 8))) *
          Complex.Gamma (1 + Complex.I * (μ / 8))) := fun μ ↦ by
    dsimp only [L, La]
    linear_combination -4 * (1 - Complex.I) ^ (-(1 - Complex.I * (μ / 8))) *
      Complex.Gamma (1 - Complex.I * (μ / 8)) * (1 + Complex.I) ^ (-(1 + Complex.I * (μ / 8))) *
      Complex.Gamma (1 + Complex.I * (μ / 8)) * Complex.I_sq
  have hLLa_ne : ∀ μ ∈ S, L μ * La μ ≠ 0 := fun μ hμ ↦ by
    rw [hLLa_eq]
    exact (gamma_ratio_identity (hα_bound μ hμ).2.2).1
  obtain ⟨cD, hcD_pos, hcD_le⟩ : ∃ c : ℝ, 0 < c ∧ ∀ μ ∈ S, c ≤ ‖L μ * La μ‖ := by
    have hne : S.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨μ₀, hμ₀, hmin⟩ := hS_comp.exists_isMinOn hne (hL_cont.mul hLa_cont).norm
    exact ⟨‖L μ₀ * La μ₀‖, norm_pos_iff.mpr (hLLa_ne μ₀ hμ₀), fun μ hμ ↦ hmin hμ⟩
  obtain ⟨ML, hML_pos, hML_ge⟩ : ∃ M : ℝ, 0 < M ∧ ∀ μ ∈ S, ‖L μ‖ ≤ M ∧ ‖La μ‖ ≤ M := by
    have hne : S.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨μ₁, _, hmax1⟩ := hS_comp.exists_isMaxOn hne hL_cont.norm
    obtain ⟨μ₂, _, hmax2⟩ := hS_comp.exists_isMaxOn hne hLa_cont.norm
    refine ⟨max ‖L μ₁‖ ‖La μ₂‖ + 1, by positivity, fun μ hμ ↦ ⟨?_, ?_⟩⟩
    · exact le_trans (hmax1 hμ) (by linarith [le_max_left ‖L μ₁‖ ‖La μ₂‖])
    · exact le_trans (hmax2 hμ) (by linarith [le_max_right ‖L μ₁‖ ‖La μ₂‖])
  have hGam_bdd : ∃ G : ℝ, 0 < G ∧ ∀ μ ∈ S,
      Real.Gamma (1 + (μ / 8).im) ≤ G ∧ Real.Gamma (2 + (μ / 8).im) ≤ G ∧
      Real.Gamma (3 + (μ / 8).im) ≤ G := by
    have hI : IsCompact (Icc (1 / 2 : ℝ) 4) := isCompact_Icc
    have hcG : ContinuousOn Real.Gamma (Icc (1 / 2 : ℝ) 4) := fun x hx ↦
      (Real.differentiableAt_Gamma (fun m hm ↦ by linarith [hx.1])).continuousAt.continuousWithinAt
    obtain ⟨x₀, _, hmax⟩ := hI.exists_isMaxOn ⟨1, by norm_num, by norm_num⟩ hcG
    refine ⟨max (Real.Gamma x₀) 1, by positivity, fun μ hμ ↦ ?_⟩
    have him := (hα_bound μ hμ).2.1
    have hlo : -1 / 8 ≤ (μ / 8).im := by linarith [(abs_le.mp him).1]
    have hhi : (μ / 8).im ≤ 1 / 8 := (abs_le.mp him).2
    refine ⟨le_trans (hmax ⟨by linarith, by linarith⟩) (le_max_left _ _),
      le_trans (hmax ⟨by linarith, by linarith⟩) (le_max_left _ _),
      le_trans (hmax ⟨by linarith, by linarith⟩) (le_max_left _ _)⟩
  obtain ⟨G, hG_pos, hG_le⟩ := hGam_bdd
  set CV : ℝ := (40 * Real.exp (Real.pi / 8) + G) / (2 * cU)
  have hCV_pos : 0 < CV := by positivity
  have hV0_unif : ∀ μ ∈ S, ∀ R : ℝ, 4 ≤ R → ‖cornuSpinorV μ 0 R‖ ≤ CV * R ^ (1 / 4 : ℝ) := by
    intro μ hμ R hR
    have hR_pos : 0 < R := by linarith
    have hR1 : 1 ≤ R ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h8 : 8 * (μ / 8) = μ := by ring
    have hrel := cornuSpinorV_eq_weber_sub (hα_bound μ hμ).2.2 R
    rw [h8] at hrel
    rw [hrel, norm_div, norm_mul, norm_ofNat]
    have hvp : ‖weberV 1 (μ / 8) R‖ ≤ 40 * Real.exp (Real.pi / 8) * R ^ (1 / 4 : ℝ) := by
      rw [weberV_def, norm_mul, show Complex.I * (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_weberH_pos_le (hα_bound μ hμ).1 hR
    have hvm : ‖weberV (-1) (μ / 8) R‖ ≤ G * R ^ (1 / 4 : ℝ) := by
      have hlo : -1 < (μ / 8).im := by linarith [(abs_lt.mp (hα_bound μ hμ).2.2).1]
      have hb := norm_weberV_neg_le hlo hR_pos
      have hRcp : ‖(R : ℂ) ^ (-Complex.I * (μ / 8))‖ = R ^ (μ / 8).im := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hR_pos,
          show (-Complex.I * (μ / 8)).re = (μ / 8).im by simp [Complex.mul_re]]
      rw [norm_mul, hRcp] at hb
      have hRpow_pos : 0 < R ^ (μ / 8).im := Real.rpow_pos_of_pos hR_pos _
      have hv : ‖weberV (-1) (μ / 8) R‖ ≤ Real.Gamma (1 + (μ / 8).im) / (R * R ^ (μ / 8).im) := by
        rw [le_div_iff₀ (mul_pos hR_pos hRpow_pos)]
        have h1 := (le_div_iff₀ hR_pos).mp hb
        linarith
      have hRR : 1 ≤ R * R ^ (μ / 8).im := by
        have h2 : R ^ (-1 / 8 : ℝ) ≤ R ^ (μ / 8).im :=
          Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by linarith [(abs_le.mp (hα_bound μ hμ).2.1).1])
        have h3 : R * R ^ (-1 / 8 : ℝ) = R ^ (7 / 8 : ℝ) := by
          rw [← Real.rpow_one_add' hR_pos.le (by norm_num)]; norm_num
        have h4 : 1 ≤ R ^ (7 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith
      have h5 : Real.Gamma (1 + (μ / 8).im) / (R * R ^ (μ / 8).im) ≤ G :=
        (div_le_self (Real.Gamma_pos_of_pos (by linarith)).le hRR).trans (hG_le μ hμ).1
      nlinarith
    have hnum : ‖weberV 1 (μ / 8) R - weberV (-1) (μ / 8) R‖ ≤
        (40 * Real.exp (Real.pi / 8) + G) * R ^ (1 / 4 : ℝ) := by
      linarith [norm_sub_le (weberV 1 (μ / 8) R) (weberV (-1) (μ / 8) R)]
    have hden : 2 * cU ≤ 2 * ‖U0 μ‖ := by linarith [hcU_le μ hμ]
    calc
      ‖weberV 1 (μ / 8) R - weberV (-1) (μ / 8) R‖ / (2 * ‖U0 μ‖)
          ≤ ((40 * Real.exp (Real.pi / 8) + G) * R ^ (1 / 4 : ℝ)) / (2 * cU) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = CV * R ^ (1 / 4 : ℝ) := by dsimp only [CV]; ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set K_U : ℝ := 3 * G
  set K_E : ℝ := (1 / 4) * CV * G
  have hS_star : ∀ μ ∈ S, star μ ∈ S := fun μ hμ ↦ by
    simpa [S, Metric.mem_closedBall, dist_zero_right] using hμ
  have hU_unif : ∀ μ ∈ S, ∀ R : ℝ, 4 ≤ R →
      ‖(R : ℂ) ^ (-Complex.I * (μ / 8)) * weberU (-1) (μ / 8) R - L μ‖ ≤ K_U / R ^ 2 ∧
      ‖(R : ℂ) ^ (Complex.I * (μ / 8)) * star (weberU (-1) (star (μ / 8)) R) - La μ‖ ≤
        K_U / R ^ 2 := by
    intro μ hμ R hR
    have hR_pos : 0 < R := by linarith
    have h1 : ‖(R : ℂ) ^ (-Complex.I * (μ / 8)) * weberU (-1) (μ / 8) R - L μ‖ ≤ K_U / R ^ 2 := by
      have hlo : -1 < (μ / 8).im := by linarith [(abs_lt.mp (hα_bound μ hμ).2.2).1]
      refine (norm_weberU_neg_sub_limit hlo hR_pos).trans ?_
      rw [one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
      dsimp only [K_U]; linarith [(hG_le μ hμ).2.1, (hG_le μ hμ).2.2]
    have h2 : ‖(R : ℂ) ^ (Complex.I * (μ / 8)) * star (weberU (-1) (star (μ / 8)) R) - La μ‖ ≤
        K_U / R ^ 2 := by
      have hμs : star μ ∈ S := hS_star μ hμ
      have hlo : -1 < (star μ / 8).im := by linarith [(abs_lt.mp (hα_bound (star μ) hμs).2.2).1]
      have hs_eq : star (μ / 8) = star μ / 8 := by simp
      have hconj_eq :
          (R : ℂ) ^ (Complex.I * (μ / 8)) * star (weberU (-1) (star (μ / 8)) R) - La μ =
          star ((R : ℂ) ^ (-Complex.I * (star μ / 8)) * weberU (-1) (star μ / 8) R -
            L (star μ)) := by
        have hRcp : star ((R : ℂ) ^ (-Complex.I * (star μ / 8))) =
            (R : ℂ) ^ (Complex.I * (μ / 8)) := by
          rw [← hs_eq]
          exact star_ofReal_cpow_neg_I_mul_star hR_pos (μ / 8)
        have hLconj : star (L (star μ)) = La μ := by
          dsimp only [L, La]
          simp only [star_mul', star_ofNat]
          rw [show star Complex.I = -Complex.I by simp [Complex.conj_I],
            show star μ / 8 = star (μ / 8) by simp, star_one_sub_I_cpow (μ / 8)]
          have hGc : star (Complex.Gamma (1 - Complex.I * star (μ / 8))) =
              Complex.Gamma (1 + Complex.I * (μ / 8)) := by
            rw [Complex.star_def, ← Complex.Gamma_conj]
            congr 1; simp [Complex.conj_I, map_ofNat]
          rw [hGc]; ring
        rw [star_sub, star_mul', hRcp, hLconj, hs_eq]
      rw [hconj_eq, norm_star]
      refine (norm_weberU_neg_sub_limit hlo hR_pos).trans ?_
      rw [one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
      dsimp only [K_U]; linarith [(hG_le (star μ) hμs).2.1, (hG_le (star μ) hμs).2.2]
    exact ⟨h1, h2⟩
  have hE_unif : ∀ μ ∈ S, ∀ R : ℝ, 4 ≤ R →
      ‖(2 * (μ / 8)) * star (cornuSpinorV (star μ) 0 R) *
          ((R : ℂ) ^ (-Complex.I * (μ / 8)) * weberV (-1) (μ / 8) R)‖ ≤
        K_E * R ^ (-3 / 4 : ℝ) ∧
      ‖(2 * (μ / 8)) * cornuSpinorV μ 0 R *
          ((R : ℂ) ^ (Complex.I * (μ / 8)) * star (weberV (-1) (star (μ / 8)) R))‖ ≤
        K_E * R ^ (-3 / 4 : ℝ) := by
    intro μ hμ R hR
    have hR_pos : 0 < R := by linarith
    have h2α : ‖2 * (μ / 8)‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_ofNat]; linarith [(hα_bound μ hμ).1]
    have hpow_comb : R ^ (1 / 4 : ℝ) / R = R ^ (-3 / 4 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hR_pos]; norm_num
    have h1 : ‖(2 * (μ / 8)) * star (cornuSpinorV (star μ) 0 R) *
        ((R : ℂ) ^ (-Complex.I * (μ / 8)) * weberV (-1) (μ / 8) R)‖ ≤ K_E * R ^ (-3 / 4 : ℝ) := by
      have hlo : -1 < (μ / 8).im := by linarith [(abs_lt.mp (hα_bound μ hμ).2.2).1]
      have hv1 := hV0_unif (star μ) (hS_star μ hμ) R hR
      have hv2 := (norm_weberV_neg_le hlo hR_pos).trans
        (div_le_div_of_nonneg_right (hG_le μ hμ).1 hR_pos.le)
      rw [norm_mul, norm_mul, norm_star]
      have hm1 := mul_le_mul h2α hv1 (norm_nonneg _) (by norm_num)
      have hm2 := mul_le_mul hm1 hv2 (norm_nonneg _) (by positivity)
      refine hm2.trans_eq ?_
      dsimp only [K_E]; rw [← hpow_comb]; ring
    have h2 : ‖(2 * (μ / 8)) * cornuSpinorV μ 0 R *
        ((R : ℂ) ^ (Complex.I * (μ / 8)) * star (weberV (-1) (star (μ / 8)) R))‖ ≤
        K_E * R ^ (-3 / 4 : ℝ) := by
      have hμs := hS_star μ hμ
      have hlo : -1 < (star μ / 8).im := by linarith [(abs_lt.mp (hα_bound (star μ) hμs).2.2).1]
      have hVeq : (R : ℂ) ^ (Complex.I * (μ / 8)) * star (weberV (-1) (star (μ / 8)) R) =
          star ((R : ℂ) ^ (-Complex.I * (star μ / 8)) * weberV (-1) (star μ / 8) R) := by
        have hs_eq : star (μ / 8) = star μ / 8 := by simp
        rw [star_mul', ← hs_eq, star_ofReal_cpow_neg_I_mul_star hR_pos (μ / 8)]
      have hv1 := hV0_unif μ hμ R hR
      have hv2 : ‖(R : ℂ) ^ (Complex.I * (μ / 8)) * star (weberV (-1) (star (μ / 8)) R)‖ ≤
          G / R := by
        rw [hVeq, norm_star]
        exact (norm_weberV_neg_le hlo hR_pos).trans
          (div_le_div_of_nonneg_right (hG_le (star μ) hμs).1 hR_pos.le)
      rw [norm_mul, norm_mul]
      have hm1 := mul_le_mul h2α hv1 (norm_nonneg _) (by norm_num)
      have hm2 := mul_le_mul hm1 hv2 (norm_nonneg _) (by positivity)
      refine hm2.trans_eq ?_
      dsimp only [K_E]; rw [← hpow_comb]; ring
    exact ⟨h1, h2⟩
  set K_den : ℝ := 2 * ML * K_U + K_U ^ 2
  set K_num : ℝ := 2 * MU * K_E + K_E ^ 2
  have hden_tend : Tendsto (fun R : ℝ ↦ K_den / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have herr_tend : Tendsto (fun R : ℝ ↦
      2 * ((2 / cD) * (K_num * R ^ (-5 / 8 : ℝ)) +
        (2 * MU ^ 2 / cD ^ 2) * (K_den / R ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ R ^ (-5 / 8 : ℝ)) atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 8)
    simpa using (((h1.const_mul K_num).const_mul (2 / cD)).add
      (hden_tend.const_mul (2 * MU ^ 2 / cD ^ 2))).const_mul 2
  have hev1 : ∀ᶠ R : ℝ in atTop, K_den / R ^ 2 ≤ cD / 2 :=
    (hden_tend.eventually (gt_mem_nhds (by positivity : 0 < cD / 2))).mono fun _ h ↦ h.le
  have hev2 : ∀ᶠ R : ℝ in atTop,
      2 * ((2 / cD) * (K_num * R ^ (-5 / 8 : ℝ)) +
        (2 * MU ^ 2 / cD ^ 2) * (K_den / R ^ 2)) < ε :=
    herr_tend.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop (4 : ℝ), hev1, hev2] with R hR4 hRden hRerr μ hμ
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  set α : ℂ := μ / 8
  have h8 : 8 * α = μ := by dsimp only [α]; ring
  have hα_im := (hα_bound μ hμ).2.2
  set A : ℂ := (R : ℂ) ^ (-Complex.I * α) * weberU (-1) α R
  set B : ℂ := (R : ℂ) ^ (Complex.I * α) * star (weberU (-1) (star α) R)
  set E1 : ℂ := (2 * α) * star (cornuSpinorV (star μ) 0 R) *
    ((R : ℂ) ^ (-Complex.I * α) * weberV (-1) α R)
  set E2 : ℂ := (2 * α) * cornuSpinorV μ 0 R *
    ((R : ℂ) ^ (Complex.I * α) * star (weberV (-1) (star α) R))
  set N0 : ℂ := weberU (-1) α 0 * star (weberU (-1) (star α) 0)
  set D0 : ℂ := L μ * La μ
  have hprod_id : cornuSpinorU μ 0 R * star (cornuSpinorU (star μ) 0 R) * (A * B) =
      N0 - (R : ℂ) ^ (-Complex.I * α) * weberU (-1) α 0 * E2 -
        (R : ℂ) ^ (Complex.I * α) * star (weberU (-1) (star α) 0) * E1 + E1 * E2 := by
    have h1 := weber_bilinear_relation hα_im R
    have h2 := weber_bilinear_relation_adj hα_im R
    rw [h8] at h1 h2
    have hRpow : (R : ℂ) ^ (-Complex.I * α) * (R : ℂ) ^ (Complex.I * α) = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hR_pos.ne'), neg_mul, neg_add_cancel,
        Complex.cpow_zero]
    have h1' : star (cornuSpinorU (star μ) 0 R) * A =
        (R : ℂ) ^ (-Complex.I * α) * weberU (-1) α 0 - E1 := by
      dsimp only [A, E1]; linear_combination -(R : ℂ) ^ (-Complex.I * α) * h1
    have h2' : cornuSpinorU μ 0 R * B =
        (R : ℂ) ^ (Complex.I * α) * star (weberU (-1) (star α) 0) - E2 := by
      dsimp only [B, E2]; linear_combination -(R : ℂ) ^ (Complex.I * α) * h2
    dsimp only [N0]
    linear_combination (cornuSpinorU μ 0 R * B) * h1' +
      ((R : ℂ) ^ (-Complex.I * α) * weberU (-1) α 0 - E1) * h2' +
      weberU (-1) α 0 * star (weberU (-1) (star α) 0) * hRpow
  have hAB_diff : ‖A * B - D0‖ ≤ K_den / R ^ 2 := by
    have hU := hU_unif μ hμ R hR4
    have hsplit : A * B - D0 = (A - L μ) * La μ + L μ * (B - La μ) + (A - L μ) * (B - La μ) := by
      dsimp only [D0]; ring
    rw [hsplit]
    have h1 : ‖(A - L μ) * La μ‖ ≤ ML * (K_U / R ^ 2) := by
      rw [norm_mul, mul_comm]; exact mul_le_mul (hML_ge μ hμ).2 hU.1 (norm_nonneg _) hML_pos.le
    have h2 : ‖L μ * (B - La μ)‖ ≤ ML * (K_U / R ^ 2) := by
      rw [norm_mul]; exact mul_le_mul (hML_ge μ hμ).1 hU.2 (norm_nonneg _) hML_pos.le
    have h3 : ‖(A - L μ) * (B - La μ)‖ ≤ K_U ^ 2 / R ^ 2 := by
      rw [norm_mul]
      have hm := mul_le_mul hU.1 hU.2 (norm_nonneg _) (by positivity)
      have hR2 : 1 ≤ R ^ 2 := by nlinarith
      have hR4' : R ^ 2 ≤ R ^ 4 := by nlinarith [sq_nonneg R]
      refine hm.trans ?_
      calc
        K_U / R ^ 2 * (K_U / R ^ 2) = K_U ^ 2 / R ^ 4 := by ring
        _ ≤ K_U ^ 2 / R ^ 2 := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hR4'
    have htri : ‖(A - L μ) * La μ + L μ * (B - La μ) + (A - L μ) * (B - La μ)‖ ≤
        ‖(A - L μ) * La μ‖ + ‖L μ * (B - La μ)‖ + ‖(A - L μ) * (B - La μ)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    refine htri.trans ((add_le_add (add_le_add h1 h2) h3).trans_eq ?_)
    dsimp only [K_den]; ring
  have hAB_lo : cD / 2 ≤ ‖A * B‖ := by
    have h1 : ‖D0‖ - ‖A * B - D0‖ ≤ ‖A * B‖ := by
      have := norm_sub_norm_le D0 (A * B); rw [norm_sub_rev] at this; linarith
    linarith [hcD_le μ hμ]
  have hAB_ne : A * B ≠ 0 := norm_pos_iff.mp (by linarith)
  have hD0_ne : D0 ≠ 0 := hLLa_ne μ hμ
  have hnum_diff : ‖cornuSpinorU μ 0 R * star (cornuSpinorU (star μ) 0 R) * (A * B) - N0‖ ≤
      K_num * R ^ (-5 / 8 : ℝ) := by
    rw [hprod_id]
    have hrew : N0 - (R : ℂ) ^ (-Complex.I * α) * weberU (-1) α 0 * E2 -
        (R : ℂ) ^ (Complex.I * α) * star (weberU (-1) (star α) 0) * E1 + E1 * E2 - N0 =
        -((R : ℂ) ^ (-Complex.I * α) * weberU (-1) α 0 * E2) -
          (R : ℂ) ^ (Complex.I * α) * star (weberU (-1) (star α) 0) * E1 + E1 * E2 := by ring
    rw [hrew]
    have hRpow_le : ‖(R : ℂ) ^ (-Complex.I * α)‖ ≤ R ^ (1 / 8 : ℝ) ∧
        ‖(R : ℂ) ^ (Complex.I * α)‖ ≤ R ^ (1 / 8 : ℝ) := by
      have him := abs_le.mp (hα_bound μ hμ).2.1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hR_pos, Complex.norm_cpow_eq_rpow_re_of_pos hR_pos,
        show (-Complex.I * α).re = α.im by simp [Complex.mul_re],
        show (Complex.I * α).re = -α.im by simp [Complex.mul_re]]
      exact ⟨Real.rpow_le_rpow_of_exponent_le hR1 him.2,
        Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [him.1])⟩
    have hE := hE_unif μ hμ R hR4
    have hpow_mul : R ^ (1 / 8 : ℝ) * R ^ (-3 / 4 : ℝ) = R ^ (-5 / 8 : ℝ) := by
      rw [← Real.rpow_add hR_pos]; norm_num
    have hpow_sq : R ^ (-3 / 4 : ℝ) * R ^ (-3 / 4 : ℝ) ≤ R ^ (-5 / 8 : ℝ) := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    have h1 : ‖-((R : ℂ) ^ (-Complex.I * α) * weberU (-1) α 0 * E2)‖ ≤
        MU * K_E * R ^ (-5 / 8 : ℝ) := by
      rw [norm_neg, norm_mul, norm_mul]
      have hm1 := mul_le_mul hRpow_le.1 (hMU_ge μ hμ) (norm_nonneg _) (Real.rpow_nonneg hR_pos.le _)
      have hm2 := mul_le_mul hm1 hE.2 (norm_nonneg _) (by positivity)
      refine hm2.trans_eq ?_; rw [← hpow_mul]; ring
    have h2 : ‖(R : ℂ) ^ (Complex.I * α) * star (weberU (-1) (star α) 0) * E1‖ ≤
        MU * K_E * R ^ (-5 / 8 : ℝ) := by
      rw [norm_mul, norm_mul, norm_star]
      have hUs : ‖weberU (-1) (star α) 0‖ ≤ MU := by
        rw [show star α = star μ / 8 by dsimp only [α]; simp]
        exact hMU_ge (star μ) (hS_star μ hμ)
      have hm1 := mul_le_mul hRpow_le.2 hUs (norm_nonneg _) (Real.rpow_nonneg hR_pos.le _)
      have hm2 := mul_le_mul hm1 hE.1 (norm_nonneg _) (by positivity)
      refine hm2.trans_eq ?_; rw [← hpow_mul]; ring
    have h3 : ‖E1 * E2‖ ≤ K_E ^ 2 * R ^ (-5 / 8 : ℝ) := by
      rw [norm_mul]
      have hm := mul_le_mul hE.1 hE.2 (norm_nonneg _) (by positivity)
      have h4 : K_E * R ^ (-3 / 4 : ℝ) * (K_E * R ^ (-3 / 4 : ℝ)) =
          K_E ^ 2 * (R ^ (-3 / 4 : ℝ) * R ^ (-3 / 4 : ℝ)) := by ring
      rw [h4] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left hpow_sq (sq_nonneg _))
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
    dsimp only [K_num]; ring
  have hlim_eq : 2 * (N0 / D0) - 1 = Complex.exp (-((Real.pi : ℂ) * μ / 8)) := by
    have hN0 : N0 = 2 * Complex.Gamma (1 - Complex.I * α / 2) *
        Complex.Gamma (1 + Complex.I * α / 2) := weberU_zero_mul_star hα_im
    have hD0 : D0 = 4 * ((1 - Complex.I) ^ (-(1 - Complex.I * α)) *
        Complex.Gamma (1 - Complex.I * α)) *
        ((1 + Complex.I) ^ (-(1 + Complex.I * α)) * Complex.Gamma (1 + Complex.I * α)) :=
      hLLa_eq μ
    rw [hN0, hD0, (gamma_ratio_identity hα_im).2]
    have harg : -(Real.pi : ℂ) * α = -((Real.pi : ℂ) * μ / 8) := by dsimp only [α]; ring
    rw [harg]; ring
  rw [dist_comm, dist_eq_norm, cornuSphereZ_def, ← hlim_eq]
  set U2 : ℂ := cornuSpinorU μ 0 R * star (cornuSpinorU (star μ) 0 R)
  have hdiff_eq : (2 * cornuSpinorU μ 0 R * star (cornuSpinorU (star μ) 0 R) - 1) -
      (2 * (N0 / D0) - 1) =
      2 * ((U2 * (A * B) - N0) / (A * B) - N0 * (A * B - D0) / (A * B * D0)) := by
    have hA_ne : A ≠ 0 := left_ne_zero_of_mul hAB_ne
    have hB_ne : B ≠ 0 := right_ne_zero_of_mul hAB_ne
    dsimp only [U2]; field_simp [hA_ne, hB_ne, hD0_ne]; ring
  rw [hdiff_eq, norm_mul, norm_ofNat]
  have hN0_le : ‖N0‖ ≤ MU ^ 2 := by
    dsimp only [N0]
    rw [norm_mul, norm_star, show star α = star μ / 8 by dsimp only [α]; simp]
    have hm := mul_le_mul (hMU_ge μ hμ) (hMU_ge (star μ) (hS_star μ hμ)) (norm_nonneg _) hMU_pos.le
    linarith [sq MU]
  have hterm1 : ‖(U2 * (A * B) - N0) / (A * B)‖ ≤ (2 / cD) * (K_num * R ^ (-5 / 8 : ℝ)) := by
    rw [norm_div]
    refine (div_le_div₀ (by positivity) hnum_diff (by positivity) hAB_lo).trans_eq ?_; ring
  have hterm2 : ‖N0 * (A * B - D0) / (A * B * D0)‖ ≤ (2 * MU ^ 2 / cD ^ 2) * (K_den / R ^ 2) := by
    rw [norm_div, norm_mul N0, norm_mul (A * B)]
    have hnum_le : ‖N0‖ * ‖A * B - D0‖ ≤ MU ^ 2 * (K_den / R ^ 2) :=
      mul_le_mul hN0_le hAB_diff (norm_nonneg _) (sq_nonneg _)
    have hden_le : (cD / 2) * cD ≤ ‖A * B‖ * ‖D0‖ :=
      mul_le_mul hAB_lo (hcD_le μ hμ) hcD_pos.le (by linarith)
    refine (div_le_div₀ (by positivity) hnum_le (by positivity) hden_le).trans_eq ?_; ring
  have htri := norm_sub_le ((U2 * (A * B) - N0) / (A * B)) (N0 * (A * B - D0) / (A * B * D0))
  nlinarith

/-- **Uniform symmetric Cornu--Bloch limit on the closed unit disk**:
`Z(μ; -R, R) → 2 * exp (-π * μ / 4) - 1` uniformly for `μ ∈ Metric.closedBall 0 1`. -/
theorem tendstoUniformlyOn_cornuSphereZ_symm :
    TendstoUniformlyOn (fun R μ ↦ cornuSphereZ μ (-R) R)
      (fun μ ↦ 2 * Complex.exp (-((Real.pi : ℂ) * μ / 4)) - 1)
      atTop (Metric.closedBall (0 : ℂ) 1) := by
  have h0 := tendstoUniformlyOn_cornuSphereZ_zero_closedBall
  let S : Set ℂ := Metric.closedBall 0 1
  have hS_comp : IsCompact S := isCompact_closedBall 0 1
  have hL_bdd : ∃ M : ℝ, 0 < M ∧ ∀ μ ∈ S, ‖Complex.exp (-((Real.pi : ℂ) * μ / 8))‖ ≤ M := by
    have hcont : ContinuousOn (fun μ : ℂ ↦ Complex.exp (-((Real.pi : ℂ) * μ / 8))) S :=
      (by fun_prop : Continuous fun μ : ℂ ↦ Complex.exp (-((Real.pi : ℂ) * μ / 8))).continuousOn
    obtain ⟨μ₀, _, hmax⟩ := hS_comp.exists_isMaxOn ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      hcont.norm
    exact ⟨‖Complex.exp (-((Real.pi : ℂ) * μ₀ / 8))‖ + 1, by positivity,
      fun μ hμ ↦ by
        have hle : ‖Complex.exp (-((Real.pi : ℂ) * μ / 8))‖ ≤
            ‖Complex.exp (-((Real.pi : ℂ) * μ₀ / 8))‖ := hmax hμ
        linarith⟩
  obtain ⟨M, hM_pos, hM_le⟩ := hL_bdd
  rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
  intro ε hε
  set δ : ℝ := min 1 (ε / (2 * (2 * M + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  filter_upwards [h0 δ hδ_pos] with R hR μ hμ
  have hdist := hR μ hμ
  rw [dist_eq_norm] at hdist ⊢
  rw [cornuSphereZ_neg_self]
  set f : ℂ := Complex.exp (-((Real.pi : ℂ) * μ / 8))
  set z : ℂ := cornuSphereZ μ 0 R
  have hf2 : f ^ 2 = Complex.exp (-((Real.pi : ℂ) * μ / 4)) := by
    dsimp only [f]; rw [sq, ← Complex.exp_add]; congr 1; ring
  rw [← hf2]
  have hfac : (2 * f ^ 2 - 1) - (2 * z ^ 2 - 1) = 2 * ((f - z) * (f + z)) := by ring
  rw [hfac, norm_mul, norm_mul, norm_ofNat]
  have hsum : ‖f + z‖ ≤ 2 * M + 1 := by
    have hz_le : ‖z‖ ≤ M + 1 := by
      have h1 : ‖z‖ - ‖f‖ ≤ ‖f - z‖ := by
        have := norm_sub_norm_le z f; rw [norm_sub_rev] at this; linarith
      have hδ1 : δ ≤ 1 := min_le_left _ _
      linarith [hM_le μ hμ]
    calc
      ‖f + z‖ ≤ ‖f‖ + ‖z‖ := norm_add_le f z
      _ ≤ M + (M + 1) := by linarith [hM_le μ hμ]
      _ = 2 * M + 1 := by ring
  have hδ2 : δ ≤ ε / (2 * (2 * M + 1)) := min_le_right _ _
  have h1 : ‖f - z‖ * ‖f + z‖ < δ * (2 * M + 1) := by
    have hm := mul_le_mul_of_nonneg_left hsum (norm_nonneg (f - z))
    exact lt_of_le_of_lt hm (mul_lt_mul_of_pos_right hdist (by positivity))
  have h2 : 2 * (δ * (2 * M + 1)) ≤ ε := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * (2 * M + 1))).mp hδ2
    linarith
  linarith

end Complex
