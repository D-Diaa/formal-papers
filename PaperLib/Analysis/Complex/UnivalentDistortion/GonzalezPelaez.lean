/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.UnivalentDistortion.Prawitz

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion

/-!
# Reverse González–Peláez Criterion and Conformal Arc-Length Bounds

This module proves unconditional Hardy-space criteria and conformal arc-length bounds for analytic
univalent functions on the unit disc `Metric.ball (0 : ℂ) 1` under standard Lean axioms, without
introducing unproved predicates or external axioms.

## Main declarations

* `PaperLib.Complex.inHardySpace_of_lintegral_diskIntegralMean_deriv_lt_top`,
  `PaperLib.Complex.inHardySpace_of_lintegral_diskIntegralMeanPow_deriv_lt_top`: unconditional
  reverse González–Peláez criteria across all exponents `0 < p < ∞`: if `f` is analytic and
  univalent on `Metric.ball (0 : ℂ) 1` and `(diskIntegralMean (deriv f) 1 r) ^ p` (equivalently
  `(diskIntegralMeanPow (deriv f) 1 r) ^ p`) is integrable over `r ∈ Set.Ioo 0 1`, then
  `InHardySpace p f`.
* `PaperLib.Complex.diskIntegralMeanPow_deriv_one_rpow_eq`: identity between
  `(diskIntegralMeanPow (deriv f) 1 r) ^ p` and
  `ENNReal.ofReal ((diskIntegralMean (deriv f) 1 r) ^ p)` on `Set.Ioo 0 1`.
* `PaperLib.Complex.hardyNormPow_le_of_isSchlicht`: explicit quantitative Prawitz `H^p`-norm bound
  for normalized schlicht maps `IsSchlicht f` across `0 < p < 1 / 2`.
* `PaperLib.Complex.gonzalezPelaez_arcLength_equiv_of_lt_one_third`,
  `PaperLib.Complex.inHardySpace_iff_lintegral_diskIntegralMeanPow_deriv_lt_top_of_lt_one_third`:
  unconditional two-sided conformal arc-length equivalence and Hardy-space characterization for
  `0 < p < 1 / 3` via Koebe distortion and Prawitz's inequality.
* `PaperLib.Complex.gonzalezPelaez_affine_arcLength_equiv`: all-exponent base case showing
  two-sided conformal arc-length comparability for affine maps across every `0 < p < ∞`.
* `PaperLib.Complex.not_gonzalezPelaezLowerBound_of_not_injOn`: sharpness counterexample at `p = 2`
  showing that dropping injectivity destroys the lower arc-length bound.

## References

* H. Prawitz, *Über Mittelwerte analytischer Funktionen*, Ark. Mat. Astr. Fys. **20A** (1927),
  1–12.
* C. González and J. Á. Peláez, *Univalent functions in Hardy spaces in terms of the growth of
  arc-length*, J. Geom. Anal. **19** (2009), no. 4, 755–771, `doi:10.1007/s12220-009-9092-9`.
* C. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, 1992,
  `doi:10.1007/978-3-662-02770-7`.
* J. B. Garnett, *Bounded Analytic Functions*, Academic Press, 1981,
  `doi:10.1016/s0079-8169(08)x6067-2`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace PaperLib.Complex

open _root_.Complex

private lemma sphere_subset_ball_of_lt {r R : ℝ} (h : r < R) :
    Metric.sphere (0 : ℂ) r ⊆ Metric.ball 0 R := fun _ hz ↦ by
  rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm] at hz; exact hz.symm ▸ h

private lemma deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : Set.InjOn f U) (hz₀ : z₀ ∈ U) :
    deriv f z₀ ≠ 0 := by
  intro hd0
  let g : ℂ → ℂ := fun z ↦ f z - f z₀
  have hg_an : AnalyticAt ℂ g z₀ := (hf.analyticAt (hU.mem_nhds hz₀)).sub analyticAt_const
  have hg_nconst : ¬ ∀ᶠ z in 𝓝 z₀, g z = 0 := by
    intro hev
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev.and (hU.mem_nhds hz₀))
    let z₁ : ℂ := z₀ + ((r / 2 : ℝ) : ℂ)
    have hz₁_mem : z₁ ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, show z₁ - z₀ = ((r / 2 : ℝ) : ℂ) by simp [z₁],
        Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    have hz₁_ne : z₁ ≠ z₀ := by
      intro heq
      have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by simpa [z₁] using congrArg (· - z₀) heq
      have hr2 : r / 2 = 0 := Complex.ofReal_eq_zero.mp h0
      linarith
    have hfz : f z₁ = f z₀ := sub_eq_zero.mp (hball z₁ hz₁_mem).1
    exact hz₁_ne (hinj (hball z₁ hz₁_mem).2 hz₀ hfz)
  have hord_ne_top : analyticOrderAt g z₀ ≠ ⊤ := by
    rwa [ne_eq, analyticOrderAt_eq_top]
  obtain ⟨n, hn_eq⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
  obtain ⟨h, hh_an, hh0, hfac⟩ := (hg_an.analyticOrderAt_eq_natCast.mp hn_eq.symm)
  have hn_ne_zero : n ≠ 0 := by
    intro hn0
    subst hn0
    have h0 : g z₀ = h z₀ := by simpa using hfac.self_of_nhds
    exact hh0 (h0.symm.trans (sub_self (f z₀)))
  have hn_ne_one : n ≠ 1 := by
    intro hn1
    subst hn1
    have hlin : (fun z ↦ (z - z₀) * h z) =ᶠ[𝓝 z₀] g := by
      filter_upwards [hfac] with z hz
      simpa [smul_eq_mul, pow_one] using hz.symm
    have hderiv_eq : deriv (fun z ↦ (z - z₀) * h z) z₀ = deriv g z₀ := hlin.deriv_eq
    have hdg : deriv g z₀ = 0 := by
      have hfd := (hf.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
      simpa [g] using (hfd.sub_const (f z₀)).deriv.trans hd0
    have hd_prod : HasDerivAt (fun z ↦ (z - z₀) * h z) (h z₀) z₀ := by
      have h1 : HasDerivAt (fun z : ℂ ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
      have hmul : HasDerivAt (fun z ↦ (z - z₀) * h z)
          (1 * h z₀ + (z₀ - z₀) * deriv h z₀) z₀ :=
        h1.mul hh_an.differentiableAt.hasDerivAt
      simpa [sub_self] using hmul
    exact hh0 (hd_prod.deriv.symm.trans (hderiv_eq.trans hdg))
  have hn_ge : 2 ≤ n := by omega
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne_zero
  let c : ℂ := Complex.exp (Complex.log (h z₀) / n)
  have hc_pow : c ^ n = h z₀ := by
    dsimp [c]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn_c, Complex.exp_log hh0]
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  let m : ℂ → ℂ := fun z ↦ c * Complex.exp ((1 / (n : ℂ)) * Complex.log (h z / h z₀))
  let k : ℂ → ℂ := fun z ↦ (z - z₀) * m z
  have hdiv_slit : h z₀ / h z₀ ∈ Complex.slitPlane := by
    rw [div_self hh0]
    exact Complex.one_mem_slitPlane
  have hm_an : AnalyticAt ℂ m z₀ := by
    have hdiv_an : AnalyticAt ℂ (fun z ↦ h z / h z₀) z₀ := hh_an.div analyticAt_const hh0
    exact analyticAt_const.mul ((analyticAt_const.mul (hdiv_an.clog hdiv_slit)).cexp)
  have hk_an : AnalyticAt ℂ k z₀ := (analyticAt_id.sub analyticAt_const).mul hm_an
  have hm0 : m z₀ = c := by
    simp [m, div_self hh0, Complex.log_one]
  have hk_deriv : deriv k z₀ = c := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
    have hd : HasDerivAt k (1 * m z₀ + (z₀ - z₀) * deriv m z₀) z₀ :=
      h1.mul hm_an.differentiableAt.hasDerivAt
    simpa [sub_self, hm0] using hd.deriv
  have hk_nconst : ¬ ∀ᶠ z in 𝓝 z₀, k z = k z₀ := by
    intro hconst
    have hd0 : deriv k z₀ = 0 := by
      have heq := Filter.EventuallyEq.deriv_eq hconst
      simpa using heq.trans (deriv_const z₀ (k z₀))
    exact hc_ne (hk_deriv.symm.trans hd0)
  have hnhds_le : 𝓝 (k z₀) ≤ Filter.map k (𝓝 z₀) :=
    hk_an.eventually_constant_or_nhds_le_map_nhds.resolve_left hk_nconst
  have hk0 : k z₀ = 0 := by simp [k, sub_self]
  rw [hk0] at hnhds_le
  have hev_all : ∀ᶠ z in 𝓝 z₀, g z = (z - z₀) ^ n * h z ∧ h z / h z₀ ∈ Complex.slitPlane := by
    have hslit_ev : ∀ᶠ z in 𝓝 z₀, h z / h z₀ ∈ Complex.slitPlane :=
      (hh_an.continuousAt.div_const (h z₀)).preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds hdiv_slit)
    filter_upwards [hfac, hslit_ev] with z hz hslit
    exact ⟨by simpa [smul_eq_mul] using hz, hslit⟩
  obtain ⟨δ, hδ, hball_sub⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hev_all.and (hU.mem_nhds hz₀))
  have himg_mem : k '' Metric.ball z₀ δ ∈ 𝓝 (0 : ℂ) :=
    hnhds_le (Filter.image_mem_map (Metric.ball_mem_nhds z₀ hδ))
  obtain ⟨ε, hε, hball_eps⟩ := Metric.mem_nhds_iff.mp himg_mem
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  let w₁ : ℂ := ((ε / 2 : ℝ) : ℂ)
  let w₂ : ℂ := w₁ * ζ
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    rw [show (2 * Real.pi * Complex.I / (n : ℂ)) = (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hw₁_mem : w₁ ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  have hw₂_mem : w₂ ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hζ_norm, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  obtain ⟨z₁, hz₁_ball, hz₁_eq⟩ := hball_eps hw₁_mem
  obtain ⟨z₂, hz₂_ball, hz₂_eq⟩ := hball_eps hw₂_mem
  have hζ_ne_one : ζ ≠ 1 := by
    intro hζ1
    rw [Complex.exp_eq_one_iff] at hζ1
    obtain ⟨m_int, hm_int⟩ := hζ1
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hinv_eq : (1 : ℂ) / (n : ℂ) = m_int := by
      apply mul_right_cancel₀ h2pi_ne
      calc
        ((1 : ℂ) / (n : ℂ)) * (2 * Real.pi * Complex.I)
          = 2 * Real.pi * Complex.I / n := by ring
        _ = (m_int : ℂ) * (2 * Real.pi * Complex.I) := hm_int
    have hmul1 : (m_int : ℤ) * (n : ℤ) = 1 := by
      exact_mod_cast (show ((m_int : ℂ) * (n : ℂ)) = 1 by
        rw [← hinv_eq, one_div_mul_cancel hn_c])
    have hdvd : (n : ℤ) ∣ 1 := ⟨m_int, by linarith⟩
    have hn_le1 : n ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd one_pos hdvd)
    omega
  have hw_ne : w₁ ≠ w₂ := by
    intro heq
    have hw₁_ne : w₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
    exact hζ_ne_one (mul_left_cancel₀ hw₁_ne (by simpa [w₂] using heq.symm))
  have hz_ne : z₁ ≠ z₂ := fun heq ↦ hw_ne (hz₁_eq.symm.trans (congrArg k heq |>.trans hz₂_eq))
  have hk_pow : ∀ z ∈ Metric.ball z₀ δ, (k z) ^ n = g z := fun z hz ↦ by
    obtain ⟨⟨hgz, hslit⟩, _⟩ := hball_sub z hz
    have hm_pow : (m z) ^ n = h z := by
      dsimp [m]
      rw [mul_pow, hc_pow, ← Complex.exp_nat_mul, ← mul_assoc, mul_one_div_cancel hn_c,
        one_mul, Complex.exp_log (Complex.slitPlane_ne_zero hslit), mul_div_cancel₀ _ hh0]
    rw [show k z = (z - z₀) * m z by rfl, mul_pow, hm_pow, hgz]
  have hζ_pow : ζ ^ n = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn_c, Complex.exp_two_pi_mul_I]
  have hpow_eq : w₁ ^ n = w₂ ^ n := by
    dsimp [w₂]; rw [mul_pow, hζ_pow, mul_one]
  have hfz_eq : f z₁ = f z₂ := by
    have hg_eq : g z₁ = g z₂ := by
      rw [← hk_pow z₁ hz₁_ball, ← hk_pow z₂ hz₂_ball, hz₁_eq, hz₂_eq, hpow_eq]
    exact sub_left_inj.mp hg_eq
  exact hz_ne (hinj (hball_sub z₁ hz₁_ball).2 (hball_sub z₂ hz₂_ball).2 hfz_eq)

/-- **Identification of extended and real $L^1$ integral means:** for `f` holomorphic on
`Metric.ball (0 : ℂ) 1`, `0 < p`, and `r ∈ Set.Ioo 0 1`, `(diskIntegralMeanPow (deriv f) 1 r) ^ p`
equals `ENNReal.ofReal ((diskIntegralMean (deriv f) 1 r) ^ p)`. -/
theorem diskIntegralMeanPow_deriv_one_rpow_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {p r : ℝ} (hp : 0 < p)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (diskIntegralMeanPow (deriv f) 1 r) ^ p =
      ENNReal.ofReal ((diskIntegralMean (deriv f) 1 r) ^ p) := by
  have hdf_s : ContinuousOn (deriv f) (Metric.sphere 0 r) :=
    (hf.deriv isOpen_ball).continuousOn.mono (sphere_subset_ball_of_lt hr.2)
  rw [diskIntegralMeanPow_eq_ofReal_integral hr.1.le zero_lt_one hdf_s,
    diskIntegralMean_one hr.1.le hdf_s]
  have hnn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv f (circleMap 0 r θ)‖ :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _)
  simp only [Real.rpow_one]
  exact ENNReal.ofReal_rpow_of_nonneg hnn hp.le

/-- **Unconditional reverse González–Peláez theorem (all `0 < p < ∞`):** if `f` is analytic and
univalent on `Metric.ball (0 : ℂ) 1` and
`∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((diskIntegralMean (deriv f) 1 r) ^ p) < ⊤`,
then `f` belongs to `InHardySpace p`. -/
theorem inHardySpace_of_lintegral_diskIntegralMean_deriv_lt_top {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    {p : ℝ} (hp : 0 < p)
    (hint : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((diskIntegralMean (deriv f) 1 r) ^ p) < ⊤) :
    InHardySpace p f := by
  let g : ℂ → ℂ := fun z ↦ f z - f 0
  suffices hg : InHardySpace p g by
    rw [show f = fun z ↦ g z + f 0 by ext z; dsimp [g]; ring]
    exact hg.add_const (f 0)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.sub (differentiableOn_const (f 0))
  have hg_inj : Set.InjOn g (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦
    hinj hz₁ hz₂ (sub_left_inj.mp heq)
  have hg0 : g 0 = 0 := sub_self (f 0)
  have hmean_eq : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      diskIntegralMean (deriv g) 1 ρ = diskIntegralMean (deriv f) 1 ρ := fun ρ hρ ↦ by
    rw [diskIntegralMean_def, diskIntegralMean_def,
      diskIntegralMeanPow_congr hρ.1.le fun z hz ↦
        ((hf.differentiableAt (isOpen_ball.mem_nhds
          (sphere_subset_ball_of_lt hρ.2 hz))).hasDerivAt.sub_const (f 0)).deriv]
  have hd0 : deriv g 0 ≠ 0 :=
    deriv_ne_zero_of_injOn hg_diff isOpen_ball hg_inj (mem_ball_self one_pos)
  let fn : ℂ → ℂ := fun z ↦ g z / deriv g 0
  have hfn : IsSchlicht fn := by
    refine isSchlicht_iff.mpr ⟨hg_diff.div_const _, fun z₁ hz₁ z₂ hz₂ heq ↦
      hg_inj hz₁ hz₂ ((div_left_inj₀ hd0).mp heq), by simp [fn, hg0], ?_⟩
    have hd := (hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    rw [(hd.div_const (deriv g 0)).deriv, div_self hd0]
  let c0 : ℝ := 4 * ‖deriv g 0‖
  have hc0 : 0 ≤ c0 := by positivity
  have hg_sm : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), ‖g z‖ ≤ c0 * ‖z‖ := fun z hz ↦ by
    have hzh : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
    have hsq : (1 : ℝ) / 4 ≤ (1 - ‖z‖) ^ 2 := by nlinarith
    have hfn_le : ‖fn z‖ ≤ 4 * ‖z‖ := (norm_bounds_of_isSchlicht hfn hzb).2.trans
      (by rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg z])
    have hgeq : ‖g z‖ = ‖deriv g 0‖ * ‖fn z‖ := by
      dsimp [fn]; rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hd0)]
    rw [hgeq]; dsimp [c0]; nlinarith [norm_nonneg (deriv g 0)]
  have hhalf_lt :
      ∫⁻ ρ in Set.Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (diskMaxModulus g ρ ^ p / ρ) < ⊤ := by
    have hbound : ∀ ρ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal (diskMaxModulus g ρ ^ p / ρ) ≤
          ENNReal.ofReal (c0 ^ p) * ENNReal.ofReal (ρ ^ (p - 1)) := fun ρ hρ ↦ by
      have hsphere : ContinuousOn g (Metric.sphere 0 ρ) :=
        hg_diff.continuousOn.mono (sphere_subset_ball_of_lt (hρ.2.trans (by norm_num)))
      have hMg_le : diskMaxModulus g ρ ≤ c0 * ρ := by
        rw [diskMaxModulus_def, circleMaxNorm_le_iff hρ.1.le hsphere]
        intro z hz
        have hzn : ‖z‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hz
        simpa [hzn] using hg_sm z (mem_ball_zero_iff.mpr (hzn.symm ▸ hρ.2))
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc0 p)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        diskMaxModulus g ρ ^ p / ρ ≤ (c0 * ρ) ^ p / ρ :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (diskMaxModulus_nonneg hρ.1.le hsphere) hMg_le hp.le) hρ.1.le
        _ = c0 ^ p * ρ ^ (p - 1) := by
          rw [Real.mul_rpow hc0 hρ.1.le, mul_div_assoc, Real.rpow_sub hρ.1, Real.rpow_one]
    calc
      ∫⁻ ρ in Set.Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (diskMaxModulus g ρ ^ p / ρ)
        ≤ ∫⁻ ρ in Set.Ioo (0 : ℝ) (1 / 2),
            ENNReal.ofReal (c0 ^ p) * ENNReal.ofReal (ρ ^ (p - 1)) :=
          setLIntegral_mono' measurableSet_Ioo hbound
      _ = ENNReal.ofReal (c0 ^ p) * ENNReal.ofReal ((1 / 2 : ℝ) ^ p / p) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_Ioo_rpow_sub_one (by norm_num) hp]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have htail_lt :
      ∫⁻ ρ in Set.Ico (1 / 2 : ℝ) 1, ENNReal.ofReal (diskMaxModulus g ρ ^ p / ρ) < ⊤ := by
    have hbound : ∀ ρ ∈ Set.Ico (1 / 2 : ℝ) 1,
        ENNReal.ofReal (diskMaxModulus g ρ ^ p / ρ) ≤
          ENNReal.ofReal (2 * (2 * Real.pi) ^ p) *
            ENNReal.ofReal ((diskIntegralMean (deriv f) 1 ρ) ^ p) := fun ρ hρ ↦ by
      have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ.1
      have hMg0 : 0 ≤ diskMaxModulus g ρ :=
        diskMaxModulus_nonneg hρ0.le (hg_diff.continuousOn.mono (sphere_subset_ball_of_lt hρ.2))
      have hMg_le : diskMaxModulus g ρ ≤ 2 * Real.pi * diskIntegralMean (deriv f) 1 ρ := by
        rw [← hmean_eq ρ ⟨hρ0, hρ.2⟩]
        exact diskMaxModulus_le_two_pi_mul_diskIntegralMean_deriv hg_diff hg0 ⟨hρ0, hρ.2⟩
      rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two (Real.rpow_nonneg Real.two_pi_pos.le p))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hinv : ρ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hρ0 zero_lt_two]; linarith [hρ.1]
      calc
        diskMaxModulus g ρ ^ p / ρ
          ≤ (2 * Real.pi * diskIntegralMean (deriv f) 1 ρ) ^ p * 2 := by
            rw [div_eq_mul_inv]
            exact mul_le_mul (Real.rpow_le_rpow hMg0 hMg_le hp.le) hinv (inv_nonneg.mpr hρ0.le)
              (Real.rpow_nonneg
                (mul_nonneg Real.two_pi_pos.le (diskIntegralMean_nonneg _ _ _)) p)
        _ = 2 * (2 * Real.pi) ^ p * (diskIntegralMean (deriv f) 1 ρ) ^ p := by
            rw [Real.mul_rpow Real.two_pi_pos.le (diskIntegralMean_nonneg _ _ _)]; ring
    have hsub_ioo : Set.Ico (1 / 2 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun _ hρ ↦ ⟨lt_of_lt_of_le (by norm_num) hρ.1, hρ.2⟩
    calc
      ∫⁻ ρ in Set.Ico (1 / 2 : ℝ) 1, ENNReal.ofReal (diskMaxModulus g ρ ^ p / ρ)
        ≤ ∫⁻ ρ in Set.Ico (1 / 2 : ℝ) 1,
            ENNReal.ofReal (2 * (2 * Real.pi) ^ p) *
              ENNReal.ofReal ((diskIntegralMean (deriv f) 1 ρ) ^ p) :=
          setLIntegral_mono' measurableSet_Ico hbound
      _ = ENNReal.ofReal (2 * (2 * Real.pi) ^ p) *
            ∫⁻ ρ in Set.Ico (1 / 2 : ℝ) 1,
              ENNReal.ofReal ((diskIntegralMean (deriv f) 1 ρ) ^ p) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * (2 * Real.pi) ^ p) *
            ∫⁻ ρ in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((diskIntegralMean (deriv f) 1 ρ) ^ p) :=
          mul_le_mul_right (lintegral_mono_set hsub_ioo) _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint
  have hfull_lt :
      ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (diskMaxModulus g ρ ^ p / ρ) < ⊤ := by
    rw [← Set.Ioo_union_Ico_eq_Ioo (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hhalf_lt, htail_lt⟩)
  rw [_root_.Complex.inHardySpace_iff]
  refine ⟨hp, ?_⟩
  rw [hardyNormPow_def]
  have hbound : ∀ r : Set.Ioo (0 : ℝ) 1,
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖g (circleMap 0 r.1 θ)‖ₑ ^ p) ≤
        ENNReal.ofReal (2 * Real.pi * p) *
          ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (diskMaxModulus g ρ ^ p / ρ) := fun r ↦
    calc
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖g (circleMap 0 r.1 θ)‖ₑ ^ p
        = ENNReal.ofReal (2 * Real.pi) * diskIntegralMeanPow g p r.1 :=
          (two_pi_mul_diskIntegralMeanPow g p r.1).symm
      _ ≤ ENNReal.ofReal (2 * Real.pi) *
            (ENNReal.ofReal p *
              ∫⁻ ρ in Set.Ioo (0 : ℝ) r.1, ENNReal.ofReal (diskMaxModulus g ρ ^ p / ρ)) :=
          mul_le_mul_right (prawitz_inequality hg_diff hg_inj hg0 hp r.2) _
      _ = ENNReal.ofReal (2 * Real.pi * p) *
            ∫⁻ ρ in Set.Ioo (0 : ℝ) r.1, ENNReal.ofReal (diskMaxModulus g ρ ^ p / ρ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul Real.two_pi_pos.le]
      _ ≤ ENNReal.ofReal (2 * Real.pi * p) *
            ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (diskMaxModulus g ρ ^ p / ρ) :=
          mul_le_mul_right (lintegral_mono_set (Ioo_subset_Ioo_right r.2.2.le)) _
  exact (iSup_le hbound).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfull_lt)

/-- **Unconditional reverse González–Peláez theorem (`diskIntegralMeanPow` form, all `0 < p < ∞`):**
if `f` is analytic and univalent on `Metric.ball (0 : ℂ) 1` and
`∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p < ⊤`, then
`InHardySpace p f`. -/
theorem inHardySpace_of_lintegral_diskIntegralMeanPow_deriv_lt_top {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    {p : ℝ} (hp : 0 < p)
    (hint : ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p < ⊤) :
    InHardySpace p f := by
  have heq :
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((diskIntegralMean (deriv f) 1 r) ^ p) =
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦
      (diskIntegralMeanPow_deriv_one_rpow_eq hf hp hr).symm
  exact inHardySpace_of_lintegral_diskIntegralMean_deriv_lt_top hf hinj hp (heq ▸ hint)

/-! ### Quantitative Prawitz `H^p` bound and unconditional `0 < p < 1 / 3` equivalence -/

private lemma lintegral_Ioo_one_sub_rpow_sub_one {α : ℝ} (hα : 0 < α) :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ (α - 1)) =
      ENNReal.ofReal (1 / α) := by
  let g : ℝ → ℝ≥0∞ := (Set.Ioo (0 : ℝ) 1).indicator fun t ↦ ENNReal.ofReal (t ^ (α - 1))
  have hmem_iff : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ↔ 1 - r ∈ Set.Ioo (0 : ℝ) 1 := fun r ↦ by
    constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩
  have hind : ∀ r : ℝ,
      (Set.Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal ((1 - r) ^ (α - 1))) r = g (1 - r) :=
    fun r ↦ by
      by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
      · simp [g, hr, (hmem_iff r).mp hr]
      · simp [g, hr, mt (hmem_iff r).mpr hr]
  rw [← lintegral_indicator measurableSet_Ioo]
  simp_rw [hind]
  rw [MeasureTheory.lintegral_sub_left_eq_self g 1, lintegral_indicator measurableSet_Ioo,
    lintegral_Ioo_rpow_sub_one one_pos hα, Real.one_rpow]

/-- **Quantitative Prawitz `H^p` bound for normalized schlicht functions (`0 < p < 1 / 2`):**
every `f ∈ 𝒮` (`IsSchlicht f`) satisfies an explicit upper bound on `hardyNormPow p f` in terms
of `p`. -/
theorem hardyNormPow_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    hardyNormPow p f ≤
      ENNReal.ofReal (2 * Real.pi * p * (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p))) := by
  have h1m2p : 0 < 1 - 2 * p := by linarith
  have hpt : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ) ≤
        ENNReal.ofReal (2 ^ (2 * p)) * ENNReal.ofReal (ρ ^ (p - 1)) +
          ENNReal.ofReal (2 ^ (1 - p)) * ENNReal.ofReal ((1 - ρ) ^ ((1 - 2 * p) - 1)) := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hρ.1
    have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
    have hM0 : 0 ≤ diskMaxModulus f ρ := diskMaxModulus_nonneg hρ0.le
      (hf.differentiableOn.continuousOn.mono (sphere_subset_ball_of_lt hρ.2))
    have hstep1 : diskMaxModulus f ρ ^ p / ρ ≤ ρ ^ (p - 1) * (1 - ρ) ^ (-2 * p) :=
      calc
        diskMaxModulus f ρ ^ p / ρ ≤ (ρ / (1 - ρ) ^ 2) ^ p / ρ :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow hM0 (diskMaxModulus_le_of_isSchlicht hf hρ) hp0.le) hρ0.le
        _ = ρ ^ (p - 1) * (1 - ρ) ^ (-2 * p) := by
          rw [Real.div_rpow hρ0.le (sq_nonneg _), ← Real.rpow_natCast (1 - ρ) 2,
            ← Real.rpow_mul h1mρ.le, Nat.cast_ofNat, show (-2 * p : ℝ) = -(2 * p) by ring,
            Real.rpow_neg h1mρ.le, Real.rpow_sub hρ0, Real.rpow_one,
            div_eq_mul_inv, div_eq_mul_inv]
          ring
    have hsplit : ρ ^ (p - 1) * (1 - ρ) ^ (-2 * p) ≤
        2 ^ (2 * p) * ρ ^ (p - 1) + 2 ^ (1 - p) * (1 - ρ) ^ ((1 - 2 * p) - 1) := by
      rw [show (1 - 2 * p) - 1 = -2 * p by ring]
      rcases le_total ρ (1 / 2) with hhalf | hhalf
      · have h1 : (1 - ρ) ^ (-2 * p) ≤ 2 ^ (2 * p) := by
          calc
            (1 - ρ) ^ (-2 * p) = ((1 - ρ)⁻¹) ^ (2 * p) := by
              rw [Real.inv_rpow h1mρ.le, ← Real.rpow_neg h1mρ.le]; ring_nf
            _ ≤ 2 ^ (2 * p) := Real.rpow_le_rpow (inv_nonneg.mpr h1mρ.le)
              (by rw [inv_le_comm₀ h1mρ zero_lt_two]; linarith) (by positivity)
        exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hρ0.le _)).trans
          (by rw [mul_comm]; exact le_add_of_nonneg_right (by positivity))
      · have h2 : ρ ^ (p - 1) ≤ 2 ^ (1 - p) := by
          calc
            ρ ^ (p - 1) = (ρ⁻¹) ^ (1 - p) := by
              rw [Real.inv_rpow hρ0.le, ← Real.rpow_neg hρ0.le]; congr 1; ring
            _ ≤ 2 ^ (1 - p) := Real.rpow_le_rpow (inv_nonneg.mpr hρ0.le)
              (by rw [inv_le_comm₀ hρ0 zero_lt_two]; linarith) (by linarith)
        exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h1mρ.le _)).trans
          (le_add_of_nonneg_left (by positivity))
    have h1nn : 0 ≤ 2 ^ (2 * p) * ρ ^ (p - 1) := by positivity
    have h2nn : 0 ≤ 2 ^ (1 - p) * (1 - ρ) ^ ((1 - 2 * p) - 1) := by positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add h1nn h2nn]
    exact ENNReal.ofReal_le_ofReal (hstep1.trans hsplit)
  have hint_full :
      ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ) ≤
        ENNReal.ofReal (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p)) := by
    have hm1 : Measurable (fun ρ : ℝ ↦
        ENNReal.ofReal (2 ^ (2 * p)) * ENNReal.ofReal (ρ ^ (p - 1))) :=
      measurable_const.mul (measurable_id.pow_const _).ennreal_ofReal
    calc
      ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ)
        ≤ ∫⁻ ρ in Set.Ioo (0 : ℝ) 1,
            (ENNReal.ofReal (2 ^ (2 * p)) * ENNReal.ofReal (ρ ^ (p - 1)) +
              ENNReal.ofReal (2 ^ (1 - p)) * ENNReal.ofReal ((1 - ρ) ^ ((1 - 2 * p) - 1))) :=
          setLIntegral_mono' measurableSet_Ioo hpt
      _ = ENNReal.ofReal (2 ^ (2 * p)) *
              (∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (ρ ^ (p - 1))) +
            ENNReal.ofReal (2 ^ (1 - p)) *
              (∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - ρ) ^ ((1 - 2 * p) - 1))) := by
          rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (2 ^ (2 * p)) * ENNReal.ofReal (1 / p) +
            ENNReal.ofReal (2 ^ (1 - p)) * ENNReal.ofReal (1 / (1 - 2 * p)) := by
          rw [lintegral_Ioo_rpow_sub_one one_pos hp0, Real.one_rpow,
            lintegral_Ioo_one_sub_rpow_sub_one h1m2p]
      _ = ENNReal.ofReal (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  rw [hardyNormPow_def]
  refine iSup_le fun r ↦ ?_
  calc
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.1 θ)‖ₑ ^ p
      = ENNReal.ofReal (2 * Real.pi) * diskIntegralMeanPow f p r.1 :=
        (two_pi_mul_diskIntegralMeanPow f p r.1).symm
    _ ≤ ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal p *
            ∫⁻ ρ in Set.Ioo (0 : ℝ) r.1, ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ)) :=
        mul_le_mul_right (prawitz_inequality hf.differentiableOn hf.injOn hf.map_zero hp0 r.2) _
    _ ≤ ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal p *
            ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ)) :=
        mul_le_mul_right (mul_le_mul_right (lintegral_mono_set (Ioo_subset_Ioo_right r.2.2.le)) _) _
    _ ≤ ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal p *
            ENNReal.ofReal (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p))) :=
        mul_le_mul_right (mul_le_mul_right hint_full _) _
    _ = ENNReal.ofReal (2 * Real.pi * p * (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p))) := by
        rw [← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul Real.two_pi_pos.le]; congr 1; ring

private lemma lintegral_deriv_mean_bounds_of_isSchlicht {f fn : ℂ → ℂ} {p : ℝ}
    (hfn : IsSchlicht fn)
    (hrel : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = deriv f 0 * deriv fn z)
    (hp0 : 0 < p) (hp : p < 1 / 3) :
    ENNReal.ofReal ((1 / 2 : ℝ) * (4 / 27 : ℝ) ^ p) * ‖deriv f 0‖ₑ ^ p ≤
        (∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p) ∧
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p) ≤
        ENNReal.ofReal (2 ^ p / (1 - 3 * p)) * ‖deriv f 0‖ₑ ^ p := by
  have h1m3p : 0 < 1 - 3 * p := by linarith
  have hcm_mem : ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → ∀ θ : ℝ,
      circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := fun hr θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]; exact hr.2
  constructor
  · have hlow_pt : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal ((4 / 27 : ℝ) ^ p) * ‖deriv f 0‖ₑ ^ p ≤
          (diskIntegralMeanPow (deriv f) 1 r) ^ p := fun r hr ↦ by
      have hr0 : 0 < r := hr.1
      have hr1 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, hr.2.trans (by norm_num)⟩
      have hθ : ∀ θ : ℝ,
          ENNReal.ofReal (4 / 27 : ℝ) * ‖deriv f 0‖ₑ ≤ ‖deriv f (circleMap 0 r θ)‖ₑ ^ (1 : ℝ) := by
        intro θ
        have hz := hcm_mem hr1 θ
        have hzn : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
        have hd_low := (norm_deriv_bounds_of_isSchlicht hfn hz).1
        rw [hzn] at hd_low
        have h427 : (4 / 27 : ℝ) ≤ (1 - r) / (1 + r) ^ 3 := by
          have h1pr : 0 < (1 + r) ^ 3 := by positivity
          rw [div_le_div_iff₀ (by norm_num) h1pr]
          nlinarith [hr0, hr.2, sq_nonneg r]
        rw [ENNReal.rpow_one, hrel _ hz, eNorm_mul, mul_comm]
        refine mul_le_mul_right ?_ ‖deriv f 0‖ₑ
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (h427.trans hd_low)
      have hmean : ENNReal.ofReal (4 / 27 : ℝ) * ‖deriv f 0‖ₑ ≤
          diskIntegralMeanPow (deriv f) 1 r := by
        calc
          ENNReal.ofReal (4 / 27 : ℝ) * ‖deriv f 0‖ₑ
            = ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                  ENNReal.ofReal (4 / 27 : ℝ) * ‖deriv f 0‖ₑ := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_left_comm,
                ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
                inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, mul_one]
          _ ≤ diskIntegralMeanPow (deriv f) 1 r := by
              rw [diskIntegralMeanPow_def]
              exact mul_le_mul_right (lintegral_mono hθ) _
      calc
        ENNReal.ofReal ((4 / 27 : ℝ) ^ p) * ‖deriv f 0‖ₑ ^ p
          = (ENNReal.ofReal (4 / 27 : ℝ) * ‖deriv f 0‖ₑ) ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
              ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le]
        _ ≤ (diskIntegralMeanPow (deriv f) 1 r) ^ p := ENNReal.rpow_le_rpow hmean hp0.le
    calc
      ENNReal.ofReal ((1 / 2 : ℝ) * (4 / 27 : ℝ) ^ p) * ‖deriv f 0‖ₑ ^ p
        = ∫⁻ _ in Set.Ioo (0 : ℝ) (1 / 2),
            ENNReal.ofReal ((4 / 27 : ℝ) ^ p) * ‖deriv f 0‖ₑ ^ p := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul (by norm_num)]
          ring
      _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) (1 / 2), (diskIntegralMeanPow (deriv f) 1 r) ^ p :=
          setLIntegral_mono' measurableSet_Ioo hlow_pt
      _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p :=
          lintegral_mono_set (Ioo_subset_Ioo_right (by norm_num))
  · have hup_pt : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (diskIntegralMeanPow (deriv f) 1 r) ^ p ≤
          (ENNReal.ofReal (2 ^ p) * ‖deriv f 0‖ₑ ^ p) *
            ENNReal.ofReal ((1 - r) ^ ((1 - 3 * p) - 1)) := fun r hr ↦ by
      have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
      have hθ : ∀ θ : ℝ,
          ‖deriv f (circleMap 0 r θ)‖ₑ ^ (1 : ℝ) ≤
            ENNReal.ofReal (2 / (1 - r) ^ 3) * ‖deriv f 0‖ₑ := fun θ ↦ by
        have hz := hcm_mem hr θ
        have hzn : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr.1]
        have hd_up := (norm_deriv_bounds_of_isSchlicht hfn hz).2
        rw [hzn] at hd_up
        have hle2 : (1 + r) / (1 - r) ^ 3 ≤ 2 / (1 - r) ^ 3 :=
          div_le_div_of_nonneg_right (by linarith [hr.2]) (by positivity)
        rw [ENNReal.rpow_one, hrel _ hz, eNorm_mul, mul_comm]
        refine mul_le_mul_left ?_ ‖deriv f 0‖ₑ
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hd_up.trans hle2)
      have hmean : diskIntegralMeanPow (deriv f) 1 r ≤
          ENNReal.ofReal (2 / (1 - r) ^ 3) * ‖deriv f 0‖ₑ :=
        calc
          diskIntegralMeanPow (deriv f) 1 r
            ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                  ENNReal.ofReal (2 / (1 - r) ^ 3) * ‖deriv f 0‖ₑ := by
              rw [diskIntegralMeanPow_def]
              exact mul_le_mul_right (lintegral_mono hθ) _
          _ = ENNReal.ofReal (2 / (1 - r) ^ 3) * ‖deriv f 0‖ₑ := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_left_comm,
                ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
                inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, mul_one]
      have hrpow_eq : (2 / (1 - r) ^ 3) ^ p = 2 ^ p * (1 - r) ^ ((1 - 3 * p) - 1) := by
        rw [Real.div_rpow zero_le_two (by positivity), ← Real.rpow_natCast (1 - r) 3,
          ← Real.rpow_mul h1mr.le, Nat.cast_ofNat, div_eq_mul_inv, ← Real.rpow_neg h1mr.le]
        congr 2; ring
      calc
        (diskIntegralMeanPow (deriv f) 1 r) ^ p
          ≤ (ENNReal.ofReal (2 / (1 - r) ^ 3) * ‖deriv f 0‖ₑ) ^ p :=
            ENNReal.rpow_le_rpow hmean hp0.le
        _ = ENNReal.ofReal ((2 / (1 - r) ^ 3) ^ p) * ‖deriv f 0‖ₑ ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
        _ = (ENNReal.ofReal (2 ^ p) * ‖deriv f 0‖ₑ ^ p) *
              ENNReal.ofReal ((1 - r) ^ ((1 - 3 * p) - 1)) := by
            rw [hrpow_eq, ENNReal.ofReal_mul (by positivity), mul_right_comm]
    have hconst_ne : ENNReal.ofReal (2 ^ p) * ‖deriv f 0‖ₑ ^ p ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top)
    calc
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p
        ≤ ∫⁻ r in Set.Ioo (0 : ℝ) 1,
            (ENNReal.ofReal (2 ^ p) * ‖deriv f 0‖ₑ ^ p) *
              ENNReal.ofReal ((1 - r) ^ ((1 - 3 * p) - 1)) :=
          setLIntegral_mono' measurableSet_Ioo hup_pt
      _ = (ENNReal.ofReal (2 ^ p) * ‖deriv f 0‖ₑ ^ p) *
            ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ ((1 - 3 * p) - 1)) :=
          lintegral_const_mul' _ _ hconst_ne
      _ = ENNReal.ofReal (2 ^ p / (1 - 3 * p)) * ‖deriv f 0‖ₑ ^ p := by
          rw [lintegral_Ioo_one_sub_rpow_sub_one h1m3p, mul_right_comm,
            ← ENNReal.ofReal_mul (by positivity), mul_one_div]

private lemma enorm_add_rpow_le_ofReal {p : ℝ} (hp : 0 ≤ p) (x y : ℂ) :
    ‖x + y‖ₑ ^ p ≤ ENNReal.ofReal (2 ^ p) * (‖x‖ₑ ^ p + ‖y‖ₑ ^ p) := by
  have h1 : ‖x + y‖ₑ ≤ ENNReal.ofReal 2 * max ‖x‖ₑ ‖y‖ₑ :=
    (eNorm_add_le x y).trans (by
      rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by simp, two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _))
  calc
    ‖x + y‖ₑ ^ p ≤ (ENNReal.ofReal 2 * max ‖x‖ₑ ‖y‖ₑ) ^ p := ENNReal.rpow_le_rpow h1 hp
    _ = ENNReal.ofReal (2 ^ p) * (max ‖x‖ₑ ‖y‖ₑ) ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.ofReal_rpow_of_nonneg zero_le_two hp]
    _ ≤ ENNReal.ofReal (2 ^ p) * (‖x‖ₑ ^ p + ‖y‖ₑ ^ p) := by
        refine mul_le_mul_right ?_ _
        rcases le_total ‖x‖ₑ ‖y‖ₑ with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

private lemma circle_lower_bound_hardyNormPow {f : ℂ → ℂ} {p r k : ℝ} {M : ℝ≥0∞}
    (hp0 : 0 < p) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hk : 0 ≤ k)
    (hpt : ∀ θ : ℝ, ENNReal.ofReal k * M ≤ ‖f (circleMap 0 r θ)‖ₑ) :
    ENNReal.ofReal (2 * Real.pi * k ^ p) * M ^ p ≤ hardyNormPow p f := by
  have hθ : ∀ θ : ℝ, ENNReal.ofReal (k ^ p) * M ^ p ≤ ‖f (circleMap 0 r θ)‖ₑ ^ p := fun θ ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg hk hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact ENNReal.rpow_le_rpow (hpt θ) hp0.le
  calc
    ENNReal.ofReal (2 * Real.pi * k ^ p) * M ^ p
      = ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (k ^ p) * M ^ p := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul Real.two_pi_pos.le]
        ring
    _ ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r θ)‖ₑ ^ p := lintegral_mono hθ
    _ ≤ hardyNormPow p f := by
        rw [hardyNormPow_def]
        exact le_iSup (f := fun s : Set.Ioo (0 : ℝ) 1 ↦
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 s.1 θ)‖ₑ ^ p) ⟨r, hr⟩

private lemma hardyNormPow_ge_of_isSchlicht_affine {f fn : ℂ → ℂ} {p : ℝ} {a : ℂ}
    (hfn : IsSchlicht fn) (hfz : ∀ z : ℂ, f z = a * fn z + f 0)
    (hp0 : 0 < p) (hp : p < 1 / 3)
    (hI_hi : (∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p) ≤
      ENNReal.ofReal (2 ^ p / (1 - 3 * p)) * ‖a‖ₑ ^ p) :
    ENNReal.ofReal
        (min (2 * Real.pi * (13 / 180 : ℝ) ^ p / ((3 / 20 : ℝ) ^ p + 2 ^ p / (1 - 3 * p)))
          (2 * Real.pi * (71 / 135 : ℝ) ^ p /
            (1 + (2 ^ p / (1 - 3 * p)) * (20 / 3 : ℝ) ^ p))) *
        (‖f 0‖ₑ ^ p + ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p) ≤
      hardyNormPow p f := by
  have h1m3p : 0 < 1 - 3 * p := by linarith
  let A : ℝ := 2 ^ p / (1 - 3 * p)
  have hA : 0 < A := by dsimp [A]; positivity
  let c₁ : ℝ := 2 * Real.pi * (13 / 180 : ℝ) ^ p / ((3 / 20 : ℝ) ^ p + A)
  let c₂ : ℝ := 2 * Real.pi * (71 / 135 : ℝ) ^ p / (1 + A * (20 / 3 : ℝ) ^ p)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  let I : ℝ≥0∞ := ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p
  change ENNReal.ofReal (min c₁ c₂) * (‖f 0‖ₑ ^ p + I) ≤ hardyNormPow p f
  rcases le_or_gt ‖f 0‖ ((3 / 20 : ℝ) * ‖a‖) with hcase | hcase
  · have hf0_le : ‖f 0‖ₑ ^ p ≤ ENNReal.ofReal ((3 / 20 : ℝ) ^ p) * ‖a‖ₑ ^ p := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le,
        ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hcase
    have hsum_le : ‖f 0‖ₑ ^ p + I ≤ ENNReal.ofReal ((3 / 20 : ℝ) ^ p + A) * ‖a‖ₑ ^ p :=
      calc
        ‖f 0‖ₑ ^ p + I
          ≤ ENNReal.ofReal ((3 / 20 : ℝ) ^ p) * ‖a‖ₑ ^ p + ENNReal.ofReal A * ‖a‖ₑ ^ p :=
            add_le_add hf0_le hI_hi
        _ = ENNReal.ofReal ((3 / 20 : ℝ) ^ p + A) * ‖a‖ₑ ^ p := by
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hA.le]
    have hhardy_lo : ENNReal.ofReal (2 * Real.pi * (13 / 180 : ℝ) ^ p) * ‖a‖ₑ ^ p ≤
        hardyNormPow p f := by
      refine circle_lower_bound_hardyNormPow (r := 1 / 2) hp0 ⟨by norm_num, by norm_num⟩
        (by norm_num) fun θ ↦ ?_
      have hzn : ‖circleMap 0 (1 / 2 : ℝ) θ‖ = 1 / 2 := by
        rw [norm_circleMap_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hz : circleMap 0 (1 / 2 : ℝ) θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hzn]; norm_num
      have hfn_lo := (norm_bounds_of_isSchlicht hfn hz).1
      rw [hzn] at hfn_lo
      have h29 : (2 / 9 : ℝ) ≤ ‖fn (circleMap 0 (1 / 2 : ℝ) θ)‖ := by linarith
      have hnorm_lo : (13 / 180 : ℝ) * ‖a‖ ≤ ‖f (circleMap 0 (1 / 2 : ℝ) θ)‖ := by
        have htri : ‖a * fn (circleMap 0 (1 / 2 : ℝ) θ)‖ - ‖f 0‖ ≤
            ‖f (circleMap 0 (1 / 2 : ℝ) θ)‖ := by
          have := norm_sub_norm_le (a * fn (circleMap 0 (1 / 2 : ℝ) θ)) (-f 0)
          rw [norm_neg, sub_neg_eq_add, ← hfz] at this; exact this
        rw [norm_mul] at htri
        nlinarith [norm_nonneg a]
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hnorm_lo
    calc
      ENNReal.ofReal (min c₁ c₂) * (‖f 0‖ₑ ^ p + I)
        ≤ ENNReal.ofReal c₁ * (ENNReal.ofReal ((3 / 20 : ℝ) ^ p + A) * ‖a‖ₑ ^ p) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hsum_le
      _ = ENNReal.ofReal (2 * Real.pi * (13 / 180 : ℝ) ^ p) * ‖a‖ₑ ^ p := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hc₁.le]
          dsimp [c₁]; rw [div_mul_cancel₀ _ (by positivity)]
      _ ≤ hardyNormPow p f := hhardy_lo
  · have ha_le : ‖a‖ ≤ (20 / 3 : ℝ) * ‖f 0‖ := by linarith
    have ha_enorm : ‖a‖ₑ ^ p ≤ ENNReal.ofReal ((20 / 3 : ℝ) ^ p) * ‖f 0‖ₑ ^ p := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le,
        ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal ha_le
    have hsum_le : ‖f 0‖ₑ ^ p + I ≤ ENNReal.ofReal (1 + A * (20 / 3 : ℝ) ^ p) * ‖f 0‖ₑ ^ p :=
      calc
        ‖f 0‖ₑ ^ p + I
          ≤ ENNReal.ofReal 1 * ‖f 0‖ₑ ^ p +
              ENNReal.ofReal A * (ENNReal.ofReal ((20 / 3 : ℝ) ^ p) * ‖f 0‖ₑ ^ p) := by
            rw [ENNReal.ofReal_one, one_mul]
            exact add_le_add le_rfl (hI_hi.trans (mul_le_mul_right ha_enorm _))
        _ = ENNReal.ofReal (1 + A * (20 / 3 : ℝ) ^ p) * ‖f 0‖ₑ ^ p := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hA.le, ← add_mul,
              ← ENNReal.ofReal_add zero_le_one (by positivity)]
    have hhardy_lo : ENNReal.ofReal (2 * Real.pi * (71 / 135 : ℝ) ^ p) * ‖f 0‖ₑ ^ p ≤
        hardyNormPow p f := by
      refine circle_lower_bound_hardyNormPow (r := 1 / 16) hp0 ⟨by norm_num, by norm_num⟩
        (by norm_num) fun θ ↦ ?_
      have hzn : ‖circleMap 0 (1 / 16 : ℝ) θ‖ = 1 / 16 := by
        rw [norm_circleMap_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      have hz : circleMap 0 (1 / 16 : ℝ) θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hzn]; norm_num
      have hfn_up := (norm_bounds_of_isSchlicht hfn hz).2
      rw [hzn] at hfn_up
      have h16 : ‖fn (circleMap 0 (1 / 16 : ℝ) θ)‖ ≤ 16 / 225 := by linarith
      have hnorm_lo : (71 / 135 : ℝ) * ‖f 0‖ ≤ ‖f (circleMap 0 (1 / 16 : ℝ) θ)‖ := by
        have htri : ‖f 0‖ - ‖a * fn (circleMap 0 (1 / 16 : ℝ) θ)‖ ≤
            ‖f (circleMap 0 (1 / 16 : ℝ) θ)‖ := by
          have := norm_sub_norm_le (f 0) (-(a * fn (circleMap 0 (1 / 16 : ℝ) θ)))
          rw [norm_neg, sub_neg_eq_add, add_comm, ← hfz] at this; exact this
        rw [norm_mul] at htri
        nlinarith [norm_nonneg a, norm_nonneg (fn (circleMap 0 (1 / 16 : ℝ) θ))]
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hnorm_lo
    calc
      ENNReal.ofReal (min c₁ c₂) * (‖f 0‖ₑ ^ p + I)
        ≤ ENNReal.ofReal c₂ * (ENNReal.ofReal (1 + A * (20 / 3 : ℝ) ^ p) * ‖f 0‖ₑ ^ p) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) hsum_le
      _ = ENNReal.ofReal (2 * Real.pi * (71 / 135 : ℝ) ^ p) * ‖f 0‖ₑ ^ p := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hc₂.le]
          dsimp [c₂]; rw [div_mul_cancel₀ _ (by positivity)]
      _ ≤ hardyNormPow p f := hhardy_lo

private lemma hardyNormPow_le_of_isSchlicht_affine {f fn : ℂ → ℂ} {p : ℝ} {a : ℂ}
    (hfn : IsSchlicht fn) (hfz : ∀ z : ℂ, f z = a * fn z + f 0)
    (hp0 : 0 < p) (hp : p < 1 / 3)
    (hI_lo : ENNReal.ofReal ((1 / 2 : ℝ) * (4 / 27 : ℝ) ^ p) * ‖a‖ₑ ^ p ≤
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p) :
    hardyNormPow p f ≤
      ENNReal.ofReal
        (max (2 ^ p * (2 * Real.pi * p * (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p))) *
            (2 * (27 / 4 : ℝ) ^ p))
          (2 ^ p * (2 * Real.pi))) *
        (‖f 0‖ₑ ^ p + ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p) := by
  have h1m2p : 0 < 1 - 2 * p := by linarith
  let C_pw : ℝ := 2 * Real.pi * p * (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p))
  let B : ℝ := 2 * (27 / 4 : ℝ) ^ p
  let C : ℝ := max (2 ^ p * C_pw * B) (2 ^ p * (2 * Real.pi))
  have hC_pw : 0 < C_pw := by dsimp [C_pw]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let I : ℝ≥0∞ := ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p
  change hardyNormPow p f ≤ ENNReal.ofReal C * (‖f 0‖ₑ ^ p + I)
  have hfn_hardy : hardyNormPow p fn ≤ ENNReal.ofReal C_pw :=
    hardyNormPow_le_of_isSchlicht hfn hp0 (by linarith)
  rw [hardyNormPow_def] at hfn_hardy
  have ha_le_I : ‖a‖ₑ ^ p ≤ ENNReal.ofReal B * I := by
    have hB_mul : B * ((1 / 2 : ℝ) * (4 / 27 : ℝ) ^ p) = 1 := by
      dsimp [B]
      rw [show (2 * (27 / 4 : ℝ) ^ p) * ((1 / 2 : ℝ) * (4 / 27 : ℝ) ^ p) =
        ((27 / 4 : ℝ) ^ p * (4 / 27 : ℝ) ^ p) by ring,
        ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    calc
      ‖a‖ₑ ^ p = ENNReal.ofReal B *
          (ENNReal.ofReal ((1 / 2 : ℝ) * (4 / 27 : ℝ) ^ p) * ‖a‖ₑ ^ p) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hB.le, hB_mul, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal B * I := mul_le_mul_right hI_lo _
  rw [hardyNormPow_def]
  refine iSup_le fun r ↦ ?_
  have hpt : ∀ θ : ℝ, ‖f (circleMap 0 r.1 θ)‖ₑ ^ p ≤
      ENNReal.ofReal (2 ^ p) *
        (‖a‖ₑ ^ p * ‖fn (circleMap 0 r.1 θ)‖ₑ ^ p + ‖f 0‖ₑ ^ p) := fun θ ↦ by
    rw [hfz, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← eNorm_mul]
    exact enorm_add_rpow_le_ofReal hp0.le _ _
  calc
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.1 θ)‖ₑ ^ p
      ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (2 ^ p) *
            (‖a‖ₑ ^ p * ‖fn (circleMap 0 r.1 θ)‖ₑ ^ p + ‖f 0‖ₑ ^ p) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ p) *
          ((∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ‖a‖ₑ ^ p * ‖fn (circleMap 0 r.1 θ)‖ₑ ^ p) +
            ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f 0‖ₑ ^ p) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ measurable_const]
    _ = ENNReal.ofReal (2 ^ p) *
          (‖a‖ₑ ^ p * (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ‖fn (circleMap 0 r.1 θ)‖ₑ ^ p) +
            ENNReal.ofReal (2 * Real.pi) * ‖f 0‖ₑ ^ p) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top),
          setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm (‖f 0‖ₑ ^ p)]
    _ ≤ ENNReal.ofReal (2 ^ p) *
          (‖a‖ₑ ^ p * ENNReal.ofReal C_pw + ENNReal.ofReal (2 * Real.pi) * ‖f 0‖ₑ ^ p) := by
        refine mul_le_mul_right (add_le_add_left (mul_le_mul_right ?_ _) _) _
        exact (le_iSup (f := fun s : Set.Ioo (0 : ℝ) 1 ↦
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ‖fn (circleMap 0 s.1 θ)‖ₑ ^ p) r).trans hfn_hardy
    _ ≤ ENNReal.ofReal (2 ^ p) *
          ((ENNReal.ofReal B * I) * ENNReal.ofReal C_pw +
            ENNReal.ofReal (2 * Real.pi) * ‖f 0‖ₑ ^ p) :=
        mul_le_mul_right (add_le_add_left (mul_le_mul_left ha_le_I _) _) _
    _ = ENNReal.ofReal (2 ^ p * C_pw * B) * I +
          ENNReal.ofReal (2 ^ p * (2 * Real.pi)) * ‖f 0‖ₑ ^ p := by
        have h1 : ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal B * I * ENNReal.ofReal C_pw) =
            ENNReal.ofReal (2 ^ p * C_pw * B) * I := by
          rw [ENNReal.ofReal_mul (p := 2 ^ p * C_pw) (by positivity),
            ENNReal.ofReal_mul (p := 2 ^ p) (by positivity)]
          ring
        have h2 : ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (2 * Real.pi) * ‖f 0‖ₑ ^ p) =
            ENNReal.ofReal (2 ^ p * (2 * Real.pi)) * ‖f 0‖ₑ ^ p := by
          rw [ENNReal.ofReal_mul (p := 2 ^ p) (by positivity)]
          ring
        rw [mul_add, h1, h2]
    _ ≤ ENNReal.ofReal C * I + ENNReal.ofReal C * ‖f 0‖ₑ ^ p :=
        add_le_add
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
    _ = ENNReal.ofReal C * (‖f 0‖ₑ ^ p + I) := by rw [← mul_add, add_comm]

/-- **Unconditional González–Peláez arc-length equivalence for small exponents (`0 < p < 1 / 3`):**
for every `0 < p < 1 / 3`, there exist constants `c, C > 0` depending only on `p` such that every
analytic univalent map `f` on `Metric.ball (0 : ℂ) 1` satisfies the two-sided conformal
arc-length comparability between `hardyNormPow p f` and
`‖f 0‖ₑ ^ p + ∫⁻ r in Set.Ioo 0 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p`, established via
Koebe's growth and derivative distortion theorems together with Prawitz's inequality. -/
theorem gonzalezPelaez_arcLength_equiv_of_lt_one_third {p : ℝ}
    (hp0 : 0 < p) (hp : p < 1 / 3) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) → Set.InjOn f (Metric.ball 0 1) →
        ENNReal.ofReal c *
            (‖f 0‖ₑ ^ p + ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p) ≤
          hardyNormPow p f ∧
        hardyNormPow p f ≤
          ENNReal.ofReal C *
            (‖f 0‖ₑ ^ p + ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p) := by
  have h1m3p : 0 < 1 - 3 * p := by linarith
  have h1m2p : 0 < 1 - 2 * p := by linarith
  let A : ℝ := 2 ^ p / (1 - 3 * p)
  let c : ℝ := min (2 * Real.pi * (13 / 180 : ℝ) ^ p / ((3 / 20 : ℝ) ^ p + A))
    (2 * Real.pi * (71 / 135 : ℝ) ^ p / (1 + A * (20 / 3 : ℝ) ^ p))
  let C_pw : ℝ := 2 * Real.pi * p * (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p))
  let C : ℝ := max (2 ^ p * C_pw * (2 * (27 / 4 : ℝ) ^ p)) (2 ^ p * (2 * Real.pi))
  have hc : 0 < c := lt_min (by dsimp [A]; positivity) (by dsimp [A]; positivity)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨c, C, hc, hC, fun f hf hinj ↦ ?_⟩
  let a : ℂ := deriv f 0
  have ha0 : a ≠ 0 :=
    deriv_ne_zero_of_injOn hf isOpen_ball hinj (mem_ball_self one_pos)
  let fn : ℂ → ℂ := fun z ↦ (f z - f 0) / a
  have hfn_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv fn z = deriv f z / a := fun z hz ↦
    (((hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub_const (f 0)).div_const a).deriv
  have hfn : IsSchlicht fn := by
    refine isSchlicht_iff.mpr ⟨(hf.sub (differentiableOn_const (f 0))).div_const a,
      fun z₁ hz₁ z₂ hz₂ heq ↦
        hinj hz₁ hz₂ (sub_left_inj.mp ((div_left_inj₀ ha0).mp heq)),
      by simp [fn], by rw [hfn_deriv 0 (mem_ball_self one_pos), div_self ha0]⟩
  have hrel : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = a * deriv fn z := fun z hz ↦ by
    rw [hfn_deriv z hz, mul_div_cancel₀ _ ha0]
  have hfz : ∀ z : ℂ, f z = a * fn z + f 0 := fun z ↦ by
    dsimp [fn]; rw [mul_div_cancel₀ _ ha0, sub_add_cancel]
  obtain ⟨hI_lo, hI_hi⟩ := lintegral_deriv_mean_bounds_of_isSchlicht hfn hrel hp0 hp
  exact ⟨hardyNormPow_ge_of_isSchlicht_affine hfn hfz hp0 hp hI_hi,
    hardyNormPow_le_of_isSchlicht_affine hfn hfz hp0 hp hI_lo⟩

/-- **Unconditional González–Peláez Hardy-space characterization for `0 < p < 1 / 3`:** for any
`0 < p < 1 / 3` and any analytic univalent map `f` on `Metric.ball (0 : ℂ) 1`,
`InHardySpace p f ↔ ∫⁻ r in Set.Ioo 0 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p < ⊤`. -/
theorem inHardySpace_iff_lintegral_diskIntegralMeanPow_deriv_lt_top_of_lt_one_third
    {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 3) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1)) :
    InHardySpace p f ↔
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p < ⊤ := by
  obtain ⟨c, C, hc, _, hbounds⟩ := gonzalezPelaez_arcLength_equiv_of_lt_one_third hp0 hp
  obtain ⟨hlo, hhi⟩ := hbounds f hf hinj
  rw [_root_.Complex.inHardySpace_iff, and_iff_right hp0]
  have hf0_lt : ‖f 0‖ₑ ^ p < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp0.le eNorm_ne_top
  constructor
  · intro hlt
    have hmul_lt : ENNReal.ofReal c *
        (‖f 0‖ₑ ^ p + ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p) < ⊤ :=
      hlo.trans_lt hlt
    have hsum_lt : ‖f 0‖ₑ ^ p +
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hmul_lt
      exact lt_irrefl ⊤ hmul_lt
    exact (ENNReal.add_lt_top.mp hsum_lt).2
  · intro hint
    exact hhi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hf0_lt, hint⟩))

/-! ### All-exponent affine base case and non-univalent sharpness counterexample -/

/-- **All-exponent base case for affine maps:** for every `0 < p`, there exist explicit constants
`c, C > 0` depending only on `p` such that every affine map `f z = a * z + b` (in particular every
univalent affine map `a ≠ 0`) satisfies two-sided conformal arc-length comparability. -/
theorem gonzalezPelaez_affine_arcLength_equiv {p : ℝ} (hp0 : 0 < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (a b : ℂ),
        let f : ℂ → ℂ := fun z ↦ a * z + b
        ENNReal.ofReal c *
            (‖f 0‖ₑ ^ p + ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p) ≤
          hardyNormPow p f ∧
        hardyNormPow p f ≤
          ENNReal.ofReal C *
            (‖f 0‖ₑ ^ p + ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p) := by
  let c₁ : ℝ := 2 * Real.pi * (1 / 4 : ℝ) ^ p / ((1 / 4 : ℝ) ^ p + 1)
  let c₂ : ℝ := 2 * Real.pi * (1 / 2 : ℝ) ^ p / (1 + 4 ^ p)
  let C : ℝ := 2 ^ p * (2 * Real.pi)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  refine ⟨min c₁ c₂, C, lt_min hc₁ hc₂, by dsimp [C]; positivity, fun a b ↦ ?_⟩
  dsimp only
  set f : ℂ → ℂ := fun z ↦ a * z + b
  have hf0 : a * 0 + b = b := by ring
  have hderiv : deriv f = fun _ ↦ a := by
    ext z
    have h : HasDerivAt f a z := by
      simpa [f, mul_one] using ((hasDerivAt_id z).const_mul a).add_const b
    exact h.deriv
  have hI : ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ p = ‖a‖ₑ ^ p := by
    simp [hderiv, diskIntegralMeanPow_const, ENNReal.rpow_one]
  constructor
  · rw [hf0, hI]
    rcases le_or_gt ‖b‖ ((1 / 4 : ℝ) * ‖a‖) with hcase | hcase
    · have hb_le : ‖b‖ₑ ^ p ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ p) * ‖a‖ₑ ^ p := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le,
          ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal hcase
      have hsum_le : ‖b‖ₑ ^ p + ‖a‖ₑ ^ p ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ p + 1) * ‖a‖ₑ ^ p := by
        calc
          ‖b‖ₑ ^ p + ‖a‖ₑ ^ p
            ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ p) * ‖a‖ₑ ^ p + 1 * ‖a‖ₑ ^ p := by
              rw [one_mul]; exact add_le_add_left hb_le _
          _ = ENNReal.ofReal ((1 / 4 : ℝ) ^ p + 1) * ‖a‖ₑ ^ p := by
              rw [← add_mul, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
      have hpt : ∀ θ : ℝ,
          ENNReal.ofReal (1 / 4 : ℝ) * ‖a‖ₑ ≤ ‖f (circleMap 0 (1 / 2) θ)‖ₑ := fun θ ↦ by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcm : ‖a * circleMap 0 (1 / 2) θ‖ = (1 / 2 : ℝ) * ‖a‖ := by
          rw [norm_mul, norm_circleMap_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_comm]
        have htri := norm_sub_norm_le (a * circleMap 0 (1 / 2) θ) (-b)
        rw [norm_neg, sub_neg_eq_add, hcm] at htri
        change 1 / 4 * ‖a‖ ≤ ‖a * circleMap 0 (1 / 2) θ + b‖
        linarith
      calc
        ENNReal.ofReal (min c₁ c₂) * (‖b‖ₑ ^ p + ‖a‖ₑ ^ p)
          ≤ ENNReal.ofReal c₁ * (ENNReal.ofReal ((1 / 4 : ℝ) ^ p + 1) * ‖a‖ₑ ^ p) :=
            mul_le_mul (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hsum_le bot_le bot_le
        _ = ENNReal.ofReal (2 * Real.pi * (1 / 4 : ℝ) ^ p) * ‖a‖ₑ ^ p := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hc₁.le]
            congr 2
            dsimp [c₁]
            exact div_mul_cancel₀ _ (by positivity)
        _ ≤ hardyNormPow p f :=
            circle_lower_bound_hardyNormPow hp0 ⟨by norm_num, by norm_num⟩ (by norm_num) hpt
    · have ha_lt : ‖a‖ < 4 * ‖b‖ := by linarith
      have ha_le : ‖a‖ₑ ^ p ≤ ENNReal.ofReal (4 ^ p) * ‖b‖ₑ ^ p := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le,
          ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal ha_lt.le
      have hsum_le : ‖b‖ₑ ^ p + ‖a‖ₑ ^ p ≤ ENNReal.ofReal (1 + 4 ^ p) * ‖b‖ₑ ^ p := by
        calc
          ‖b‖ₑ ^ p + ‖a‖ₑ ^ p
            ≤ 1 * ‖b‖ₑ ^ p + ENNReal.ofReal (4 ^ p) * ‖b‖ₑ ^ p := by
              rw [one_mul]; exact add_le_add_right ha_le _
          _ = ENNReal.ofReal (1 + 4 ^ p) * ‖b‖ₑ ^ p := by
              rw [← add_mul, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
      have hpt : ∀ θ : ℝ,
          ENNReal.ofReal (1 / 2 : ℝ) * ‖b‖ₑ ≤ ‖f (circleMap 0 (1 / 8) θ)‖ₑ := fun θ ↦ by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcm : ‖a * circleMap 0 (1 / 8) θ‖ = (1 / 8 : ℝ) * ‖a‖ := by
          rw [norm_mul, norm_circleMap_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), mul_comm]
        have htri := norm_sub_norm_le b (-(a * circleMap 0 (1 / 8) θ))
        rw [norm_neg, sub_neg_eq_add, add_comm, hcm] at htri
        change 1 / 2 * ‖b‖ ≤ ‖a * circleMap 0 (1 / 8) θ + b‖
        linarith
      calc
        ENNReal.ofReal (min c₁ c₂) * (‖b‖ₑ ^ p + ‖a‖ₑ ^ p)
          ≤ ENNReal.ofReal c₂ * (ENNReal.ofReal (1 + 4 ^ p) * ‖b‖ₑ ^ p) :=
            mul_le_mul (ENNReal.ofReal_le_ofReal (min_le_right _ _)) hsum_le bot_le bot_le
        _ = ENNReal.ofReal (2 * Real.pi * (1 / 2 : ℝ) ^ p) * ‖b‖ₑ ^ p := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hc₂.le]
            congr 2
            dsimp [c₂]
            exact div_mul_cancel₀ _ (by positivity)
        _ ≤ hardyNormPow p f :=
            circle_lower_bound_hardyNormPow hp0 ⟨by norm_num, by norm_num⟩ (by norm_num) hpt
  · rw [hf0, hI, hardyNormPow_def]
    refine iSup_le fun r ↦ ?_
    have hpt : ∀ θ : ℝ,
        ‖f (circleMap 0 r.1 θ)‖ₑ ^ p ≤ ENNReal.ofReal (2 ^ p) * (‖b‖ₑ ^ p + ‖a‖ₑ ^ p) :=
      fun θ ↦ by
        have hle_a : ‖a * circleMap 0 r.1 θ‖ₑ ≤ ‖a‖ₑ := by
          rw [eNorm_mul, ← ofReal_norm (circleMap 0 r.1 θ), norm_circleMap_zero,
            abs_of_pos r.2.1]
          exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr r.2.2.le)
        calc
          ‖f (circleMap 0 r.1 θ)‖ₑ ^ p
            = ‖b + a * circleMap 0 r.1 θ‖ₑ ^ p := by dsimp [f]; rw [add_comm]
          _ ≤ ENNReal.ofReal (2 ^ p) * (‖b‖ₑ ^ p + ‖a * circleMap 0 r.1 θ‖ₑ ^ p) :=
              enorm_add_rpow_le_ofReal hp0.le b (a * circleMap 0 r.1 θ)
          _ ≤ ENNReal.ofReal (2 ^ p) * (‖b‖ₑ ^ p + ‖a‖ₑ ^ p) :=
              mul_le_mul_right (add_le_add_right (ENNReal.rpow_le_rpow hle_a hp0.le) _) _
    calc
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.1 θ)‖ₑ ^ p
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (2 ^ p) * (‖b‖ₑ ^ p + ‖a‖ₑ ^ p) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal C * (‖b‖ₑ ^ p + ‖a‖ₑ ^ p) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_right_comm,
            ← ENNReal.ofReal_mul (by positivity)]

/-- **Hypothesis-sharpness counterexample (dropping univalence):** at `p = 2`, no positive
constant `c > 0` can satisfy the González–Peláez lower bound across all holomorphic (not
necessarily injective) maps on `Metric.ball (0 : ℂ) 1`. High-degree monomials `z ↦ z ^ n` stay
uniformly bounded by `1` on the unit disc (`hardyNormPow 2 f ≤ 2π`) while
`∫₀¹ M_1(r, f')^2 dr = n^2 / (2n - 1) → ∞`. -/
theorem not_gonzalezPelaezLowerBound_of_not_injOn {c : ℝ} (hc : 0 < c) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      hardyNormPow 2 f <
        ENNReal.ofReal c *
          (‖f 0‖ₑ ^ (2 : ℝ) +
            ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ (2 : ℝ)) := by
  let k : ℕ := Nat.floor (2 * Real.pi / c) + 1
  let n : ℕ := 2 * k
  have hk_pos : 1 ≤ k := Nat.le_add_left 1 _
  have hn_ge : 2 ≤ n := by dsimp [n]; omega
  have hn_ne : n ≠ 0 := by omega
  let f : ℂ → ℂ := fun z ↦ z ^ n
  refine ⟨f, differentiableOn_id.pow n, ?_⟩
  have hf0 : f 0 = 0 := zero_pow hn_ne
  have hhardy : hardyNormPow 2 f ≤ ENNReal.ofReal (2 * Real.pi) := by
    rw [hardyNormPow_def]
    refine iSup_le fun r ↦ ?_
    have hpt : ∀ θ : ℝ, ‖f (circleMap 0 r.1 θ)‖ₑ ^ (2 : ℝ) ≤ 1 := fun θ ↦ by
      have hn1 : ‖f (circleMap 0 r.1 θ)‖ ≤ 1 := by
        dsimp [f]
        rw [norm_pow, norm_circleMap_zero, abs_of_pos r.2.1]
        exact pow_le_one₀ r.2.1.le r.2.2.le
      calc
        ‖f (circleMap 0 r.1 θ)‖ₑ ^ (2 : ℝ) ≤ (1 : ℝ≥0∞) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr hn1)
            zero_le_two
        _ = 1 := ENNReal.one_rpow 2
    calc
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.1 θ)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), (1 : ℝ≥0∞) := lintegral_mono hpt
      _ = ENNReal.ofReal (2 * Real.pi) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul]
  have hderiv : ∀ z : ℂ, deriv f z = (n : ℂ) * z ^ (n - 1) := fun z ↦ by
    simp [f]
  have hmean_sq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (diskIntegralMeanPow (deriv f) 1 r) ^ (2 : ℝ) =
        ENNReal.ofReal ((n : ℝ) ^ 2) *
          ENNReal.ofReal (r ^ (((2 * n - 1 : ℕ) : ℝ) - 1)) := fun r hr ↦ by
    have hconst : ∀ θ : ℝ,
        ‖deriv f (circleMap 0 r θ)‖ₑ ^ (1 : ℝ) =
          ENNReal.ofReal ((n : ℝ) * r ^ (n - 1)) := fun θ ↦ by
      rw [ENNReal.rpow_one, hderiv, ← ofReal_norm, norm_mul, Complex.norm_natCast, norm_pow,
        norm_circleMap_zero, abs_of_pos hr.1]
    have hm : diskIntegralMeanPow (deriv f) 1 r = ENNReal.ofReal ((n : ℝ) * r ^ (n - 1)) := by
      rw [diskIntegralMeanPow_def]
      simp_rw [hconst]
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_left_comm,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
        inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, mul_one]
    have hnn : 0 ≤ (n : ℝ) * r ^ (n - 1) := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr.1.le _)
    have hexp : ((2 * n - 1 : ℕ) : ℝ) - 1 = ((2 * (n - 1) : ℕ) : ℝ) := by
      have hnat : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
      rw [hnat, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [hm, ENNReal.ofReal_rpow_of_nonneg hnn zero_le_two,
      ← ENNReal.ofReal_mul (sq_nonneg (n : ℝ)), hexp, Real.rpow_natCast, Real.rpow_ofNat]
    congr 1
    rw [mul_pow, ← pow_mul, mul_comm (n - 1) 2]
  have h2n1_pos : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * n - 1 by omega)
  have hint :
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, (diskIntegralMeanPow (deriv f) 1 r) ^ (2 : ℝ) =
        ENNReal.ofReal ((n : ℝ) ^ 2 / ((2 * n - 1 : ℕ) : ℝ)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo hmean_sq,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioo_rpow_sub_one one_pos h2n1_pos, Real.one_rpow,
      ← ENNReal.ofReal_mul (sq_nonneg (n : ℝ)), mul_one_div]
  have hgt : 2 * Real.pi < c * ((n : ℝ) ^ 2 / ((2 * n - 1 : ℕ) : ℝ)) := by
    have hk_gt : 2 * Real.pi / c < (k : ℝ) := by
      simpa [k] using Nat.lt_floor_add_one (2 * Real.pi / c)
    have hck : 2 * Real.pi < c * (k : ℝ) := by
      have h := (div_lt_iff₀ hc).mp hk_gt
      linarith
    have h2n1_eq : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      have hsub1 : 1 ≤ 2 * n := by omega
      rw [Nat.cast_sub hsub1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hkn : (k : ℝ) ≤ (n : ℝ) ^ 2 / ((2 * n - 1 : ℕ) : ℝ) := by
      rw [h2n1_eq, le_div_iff₀ (by linarith [h2n1_eq, h2n1_pos])]
      have hn_eq : (n : ℝ) = 2 * (k : ℝ) := by dsimp [n]; push_cast; ring
      nlinarith [(show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_pos)]
    exact hck.trans_le (mul_le_mul_of_nonneg_left hkn hc.le)
  have hf0_pow : ‖f 0‖ₑ ^ (2 : ℝ) = 0 := by
    rw [hf0, eNorm_zero, ENNReal.zero_rpow_of_pos zero_lt_two]
  refine hhardy.trans_lt ?_
  rw [hf0_pow, zero_add, hint, ← ENNReal.ofReal_mul hc.le]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hgt

end PaperLib.Complex
