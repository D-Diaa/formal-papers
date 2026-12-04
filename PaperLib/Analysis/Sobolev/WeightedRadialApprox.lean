/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Algebra.Support

import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Gradient

/-!
# Weighted Radial Sobolev Decay and Smooth Punctured Cutoff Approximation

This module establishes quantitative asymptotic decay and smooth compactly supported approximation
away from the origin for radial functions `x ↦ g ‖x‖` in the weighted homogeneous Sobolev space
`D^{1,2}_a(ℝ^n) ∩ L^p_b(ℝ^n)`:

1. `PaperLib.Analysis.Sobolev.radial_weighted_energy_decay`: for `n ≥ 1`, `a < (n - 2) / 2`,
   `p > 0`, and `n - b * p > 0`, any `g ∈ C^1(0, ∞)` with finite weighted radial energy
   `∫_0^∞ r^(n - 1 - 2a) |g'(r)|^2 dr < ∞` and finite weighted `L^p` norm
   `∫_0^∞ r^(n - 1 - bp) |g(r)|^p dr < ∞` satisfies `r^((n - 2 - 2a)/2) |g(r)| → 0` both as
   `r → 0+` and as `r → +∞`.
2. `PaperLib.Analysis.Sobolev.weighted_radial_inequality_of_compactSupport_compl_zero`: any
   scale-invariant weighted inequality
   `C (∫ (‖x‖^(-b) |u(x)|)^p dx)^q ≤ ∫ ‖x‖^(-2a) ‖∇ u(x)‖^2 dx` holding for all
   `u ∈ C^1_c(ℝ^n \ {0})` (`q > 0`) extends by smooth punctured radial cutoffs to every
   `g ∈ C^1(0, ∞)` with finite weighted energy and weighted `L^p` norm, under standard Lean axioms.

## Main results

* `PaperLib.Analysis.Sobolev.radial_weighted_energy_decay`: asymptotic radial decay at `0+` and
  `+∞` for weighted finite-energy radial profiles.
* `PaperLib.Analysis.Sobolev.weighted_radial_inequality_of_compactSupport_compl_zero`: extension of
  scale-invariant weighted inequalities from `C^1_c(ℝ^n \ {0})` to `C^1(0, ∞)` radial profiles
  with integrable weighted energy and weighted `L^p` norm.

## References

* L. Caffarelli, R. Kohn, and L. Nirenberg, *First order interpolation inequalities with weights*,
  Compos. Math. **53** (1984), no. 3, 259–275.
* J. Dolbeault, M. J. Esteban, and M. Loss, *Rigidity versus symmetry breaking via nonlinear flows
  on cylinders and Euclidean spaces*, Invent. Math. **206** (2016), no. 2, 397–420.
* [L. C. Evans and R. F. Gariepy, *Measure theory and fine properties of
  functions*][lawrenceronald2025] (2025), Boca Raton, FL: CRC Press, doi:10.1201/9781003583004, ISBN
  978-1-032-94644-3, Zbl 1569.28001.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Gradient Interval Topology

namespace PaperLib.Analysis.Sobolev

private lemma radial_comp_norm_gradient {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ioi 0)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gradient (fun y ↦ g ‖y‖) x = (deriv g ‖x‖ / ‖x‖) • x ∧
      ‖gradient (fun y ↦ g ‖y‖) x‖ = |deriv g ‖x‖| := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd : HasDerivAt g (deriv g ‖x‖) ‖x‖ :=
    ((hg.contDiffAt (isOpen_Ioi.mem_nhds hnx)).differentiableAt one_ne_zero).hasDerivAt
  have hfd := TauCeti.PDE.hasFDerivAt_comp_norm hx hd
  have hgrad : gradient (fun y ↦ g ‖y‖) x = (deriv g ‖x‖ / ‖x‖) • x := by
    rw [(hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient]
  refine ⟨hgrad, ?_⟩
  rw [hgrad, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hnx, div_mul_cancel₀ _ hnx.ne']

/-- **Asymptotic radial decay at `0+` and `+∞` (standard Lean axioms)**: for `a < (n - 2) / 2`,
`p > 0`, and `n - b * p > 0`, any `g ∈ C^1(0, ∞)` with finite weighted energy and finite weighted
`L^p` integral satisfies `r^((n - 2 - 2a) / 2) * |g r| → 0` as `r → 0+` and as `r → +∞`. -/
theorem radial_weighted_energy_decay {n : ℕ} {a b p : ℝ}
    (ha : a < ((n : ℝ) - 2) / 2) (hp_pos : 0 < p) (hnbp_pos : 0 < (n : ℝ) - b * p)
    {g : ℝ → ℝ} (hg1 : ContDiffOn ℝ 1 g (Ioi 0))
    (hIntG : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 - 2 * a) * deriv g r ^ 2) (Ioi 0))
    (hIntLp : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 - b * p) * |g r| ^ p) (Ioi 0)) :
    Tendsto (fun r : ℝ ↦ r ^ (((n : ℝ) - 2 - 2 * a) / 2) * |g r|) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ r ^ (((n : ℝ) - 2 - 2 * a) / 2) * |g r|) atTop (𝓝 0) := by
  set δ : ℝ := (n : ℝ) - 2 - 2 * a
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hδ2 : 0 < δ / 2 := half_pos hδ
  set f : ℝ → ℝ := fun r ↦ r ^ (δ + 1) * deriv g r ^ 2
  have hf_int : IntegrableOn f (Ioi 0) := by
    simpa [f, δ, show δ + 1 = (n : ℝ) - 1 - 2 * a by simp only [δ]; ring] using hIntG
  have hcont_deriv : ContinuousOn (deriv g) (Ioi 0) :=
    (hg1.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl).congr
      fun _ hr ↦ (derivWithin_of_isOpen isOpen_Ioi hr).symm
  have hsub_est : ∀ {r₁ r₂ η : ℝ}, 0 < r₁ → r₁ ≤ r₂ → 0 < η →
      |g r₂ - g r₁| ≤ (2 * η ^ 2)⁻¹ * (∫ s in Ioc r₁ r₂, f s) +
        η ^ 2 / (2 * δ) * r₁ ^ (-δ) := by
    intro r₁ r₂ η hr₁ hr₁₂ hη
    have hIcc_sub : Icc r₁ r₂ ⊆ Ioi 0 := fun s hs ↦ hr₁.trans_le hs.1
    have hftc : g r₂ - g r₁ = ∫ s in r₁..r₂, deriv g s := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_)
        ((hcont_deriv.mono hIcc_sub).intervalIntegrable_of_Icc hr₁₂)).symm
      rw [uIcc_of_le hr₁₂] at hs
      exact ((hg1.contDiffAt (isOpen_Ioi.mem_nhds (hIcc_sub hs))).differentiableAt
        one_ne_zero).hasDerivAt
    have h_abs : |g r₂ - g r₁| ≤ ∫ s in r₁..r₂, |deriv g s| := by
      rw [hftc]; exact intervalIntegral.abs_integral_le_integral_abs hr₁₂
    have h_pt : ∀ s ∈ Ioc r₁ r₂, |deriv g s| ≤
        (2 * η ^ 2)⁻¹ * f s + (η ^ 2 / 2) * s ^ (-(δ + 1)) := by
      intro s hs
      have hs_pos : 0 < s := hr₁.trans hs.1
      have ham := two_mul_le_add_sq (η⁻¹ * s ^ ((δ + 1) / 2) * |deriv g s|)
        (η * s ^ (-(δ + 1) / 2))
      have h1 : s ^ ((δ + 1) / 2) * s ^ (-(δ + 1) / 2) = 1 := by
        rw [← Real.rpow_add hs_pos, show (δ + 1) / 2 + -(δ + 1) / 2 = 0 by ring, Real.rpow_zero]
      have h2 : (s ^ ((δ + 1) / 2)) ^ 2 = s ^ (δ + 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs_pos.le]; congr 1; ring
      have h3 : (s ^ (-(δ + 1) / 2)) ^ 2 = s ^ (-(δ + 1)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs_pos.le]; congr 1; ring
      have h4 : (η * s ^ (-(δ + 1) / 2)) ^ 2 = η ^ 2 * s ^ (-(δ + 1)) := by rw [mul_pow, h3]
      have hlhs : 2 * (η⁻¹ * s ^ ((δ + 1) / 2) * |deriv g s|) * (η * s ^ (-(δ + 1) / 2)) =
          2 * |deriv g s| := by
        calc _ = 2 * (η⁻¹ * η) * (s ^ ((δ + 1) / 2) * s ^ (-(δ + 1) / 2)) * |deriv g s| := by
              ring
          _ = 2 * |deriv g s| := by rw [inv_mul_cancel₀ hη.ne', h1]; ring
      rw [hlhs, mul_pow, mul_pow, inv_pow, sq_abs, h2, h4] at ham
      calc |deriv g s| = 2⁻¹ * (2 * |deriv g s|) := by ring
        _ ≤ 2⁻¹ * ((η ^ 2)⁻¹ * s ^ (δ + 1) * deriv g s ^ 2 + η ^ 2 * s ^ (-(δ + 1))) :=
          mul_le_mul_of_nonneg_left ham (by positivity)
        _ = (2 * η ^ 2)⁻¹ * f s + η ^ 2 / 2 * s ^ (-(δ + 1)) := by
          simp only [f, mul_inv]; ring
    have hint1 : IntegrableOn f (Ioc r₁ r₂) := hf_int.mono_set fun s hs ↦ hr₁.trans hs.1
    have hnot0 : (0 : ℝ) ∉ [[r₁, r₂]] := by
      rw [uIcc_of_le hr₁₂]; exact fun h ↦ hr₁.not_ge h.1
    have hint2 : IntegrableOn (fun s : ℝ ↦ s ^ (-(δ + 1))) (Ioc r₁ r₂) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁₂]
      exact intervalIntegral.intervalIntegrable_rpow (Or.inr hnot0)
    have hint_abs : IntegrableOn (fun s ↦ |deriv g s|) (Ioc r₁ r₂) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁₂]
      exact ((hcont_deriv.mono hIcc_sub).abs).intervalIntegrable_of_Icc hr₁₂
    have h_int_le : ∫ s in r₁..r₂, |deriv g s| ≤
        ∫ s in Ioc r₁ r₂, ((2 * η ^ 2)⁻¹ * f s + (η ^ 2 / 2) * s ^ (-(δ + 1))) := by
      rw [intervalIntegral.integral_of_le hr₁₂]
      exact setIntegral_mono_on hint_abs ((hint1.const_mul _).add (hint2.const_mul _))
        measurableSet_Ioc h_pt
    have hpow_int : ∫ s in Ioc r₁ r₂, s ^ (-(δ + 1)) = (r₁ ^ (-δ) - r₂ ^ (-δ)) / δ := by
      rw [← intervalIntegral.integral_of_le hr₁₂,
        integral_rpow (Or.inr ⟨by linarith, hnot0⟩)]
      have hexp : -(δ + 1) + 1 = -δ := by ring
      rw [hexp, div_neg]; ring
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul, hpow_int] at h_int_le
    have hsub_le : (r₁ ^ (-δ) - r₂ ^ (-δ)) / δ ≤ r₁ ^ (-δ) / δ :=
      div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (hr₁.le.trans hr₁₂) _)) hδ.le
    calc |g r₂ - g r₁| ≤ ∫ s in r₁..r₂, |deriv g s| := h_abs
      _ ≤ (2 * η ^ 2)⁻¹ * (∫ s in Ioc r₁ r₂, f s) +
          (η ^ 2 / 2) * ((r₁ ^ (-δ) - r₂ ^ (-δ)) / δ) := h_int_le
      _ ≤ (2 * η ^ 2)⁻¹ * (∫ s in Ioc r₁ r₂, f s) + (η ^ 2 / 2) * (r₁ ^ (-δ) / δ) := by gcongr
      _ = (2 * η ^ 2)⁻¹ * (∫ s in Ioc r₁ r₂, f s) + η ^ 2 / (2 * δ) * r₁ ^ (-δ) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  have hrpow_zero : Tendsto (fun r : ℝ ↦ r ^ (δ / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ ↦ r ^ (δ / 2)) 0 :=
      Real.continuousAt_rpow_const 0 (δ / 2) (Or.inr hδ2.le)
    simpa [Real.zero_rpow hδ2.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hzero_lim : Tendsto (fun r : ℝ ↦ r ^ (δ / 2) * |g r|) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htail : Tendsto (fun R : ℝ ↦ ∫ s in Ioc 0 R, f s) (𝓝[>] 0) (𝓝 0) := by
      have hdom : ∀ᶠ R in 𝓝[>] (0 : ℝ),
          ∀ᵐ s ∂volume.restrict (Ioi 0), ‖(Ioc 0 R).indicator f s‖ ≤ ‖f s‖ := by
        filter_upwards [self_mem_nhdsWithin] with R _
        filter_upwards with s
        by_cases hs : s ∈ Ioc 0 R <;> simp [hs]
      have hp_lim : ∀ᵐ s ∂volume.restrict (Ioi 0),
          Tendsto (fun R : ℝ ↦ (Ioc 0 R).indicator f s) (𝓝[>] 0) (𝓝 0) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hev : (fun R : ℝ ↦ (Ioc 0 R).indicator f s) =ᶠ[𝓝[>] 0] 0 := by
          filter_upwards [Ioo_mem_nhdsGT (mem_Ioi.mp hs)] with R hR
          have hnot : s ∉ Ioc 0 R := fun hm ↦ (hm.2.trans_lt hR.2).false
          rw [indicator_of_notMem hnot, Pi.zero_apply]
        exact tendsto_const_nhds.congr' hev.symm
      have hm : ∀ᶠ R in 𝓝[>] (0 : ℝ),
          AEStronglyMeasurable (fun s ↦ (Ioc 0 R).indicator f s) (volume.restrict (Ioi 0)) :=
        Eventually.of_forall fun R ↦ hf_int.aestronglyMeasurable.indicator measurableSet_Ioc
      have hlim := tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
        (fun s ↦ ‖f s‖) hm hdom hf_int.norm hp_lim
      simp only [integral_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with R _
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right
        (fun (_ : ℝ) (hs : _ ∈ Ioc (0 : ℝ) R) ↦ hs.1)]
    obtain ⟨b0, hb0, hb0_mem⟩ := Metric.mem_nhdsWithin_iff.mp
      (htail.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ * (ε / 4) ^ 2)))
    set R : ℝ := b0 / 2
    have hR : 0 < R := half_pos hb0
    have hR_int : ∫ s in Ioc 0 R, f s < δ * (ε / 4) ^ 2 :=
      hb0_mem ⟨by rw [mem_ball_zero_iff, Real.norm_of_nonneg hR.le]; exact half_lt_self hb0, hR⟩
    have hrpow_sm := (by simpa using hrpow_zero.mul_const |g R| :
        Tendsto (fun r : ℝ ↦ r ^ (δ / 2) * |g R|) (𝓝[>] 0) (𝓝 0)).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
    filter_upwards [Ioo_mem_nhdsGT hR, hrpow_sm] with r hr hr_sm
    have hr_pos : 0 < r := hr.1
    have hrR : r ≤ R := hr.2.le
    set η : ℝ := Real.sqrt (δ * (ε / 4) * r ^ (δ / 2))
    have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
    have hη2 : η ^ 2 = δ * (ε / 4) * r ^ (δ / 2) := Real.sq_sqrt (by positivity)
    have hIoc_le : ∫ s in Ioc r R, f s ≤ ∫ s in Ioc 0 R, f s := by
      refine setIntegral_mono_set (hf_int.mono_set fun s hs ↦ hs.1)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          mul_nonneg (Real.rpow_nonneg hs.1.le _) (sq_nonneg _))
        (ae_of_all _ fun _ hx ↦ Ioc_subset_Ioc_left hr_pos.le hx)
    have hest := hsub_est hr_pos hrR hη
    have hr_sq : r ^ (-δ) = (r ^ (δ / 2))⁻¹ * (r ^ (δ / 2))⁻¹ := by
      rw [← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos]
      congr 1; ring
    have hbound : |g R - g r| ≤ (ε / 4) * r ^ (-(δ / 2)) := by
      calc |g R - g r|
          ≤ (2 * η ^ 2)⁻¹ * (∫ s in Ioc r R, f s) + η ^ 2 / (2 * δ) * r ^ (-δ) := hest
        _ ≤ (2 * η ^ 2)⁻¹ * (δ * (ε / 4) ^ 2) + η ^ 2 / (2 * δ) * r ^ (-δ) := by
            gcongr; exact hIoc_le.trans hR_int.le
        _ = (ε / 4) * r ^ (-(δ / 2)) := by
            rw [hη2, hr_sq, Real.rpow_neg hr_pos.le]
            field_simp [hδ.ne', hε.ne', (Real.rpow_pos_of_pos hr_pos (δ / 2)).ne']
            ring
    have hmul_b : r ^ (δ / 2) * |g R - g r| ≤ ε / 4 := by
      calc r ^ (δ / 2) * |g R - g r|
          ≤ r ^ (δ / 2) * ((ε / 4) * r ^ (-(δ / 2))) :=
            mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hr_pos.le _)
        _ = ε / 4 := by
            rw [mul_left_comm, ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have htri : r ^ (δ / 2) * |g r| ≤ r ^ (δ / 2) * |g R| + r ^ (δ / 2) * |g R - g r| := by
      have : |g r| ≤ |g R| + |g R - g r| := by
        have := abs_sub_le (g r) (g R) 0
        simpa [sub_zero, abs_sub_comm (g R) (g r), add_comm] using this
      nlinarith [Real.rpow_nonneg hr_pos.le (δ / 2)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _)
      (abs_nonneg _))]
    have := mem_Iio.mp hr_sm
    linarith
  have htop_lim : Tendsto (fun r : ℝ ↦ r ^ (δ / 2) * |g r|) atTop (𝓝 0) := by
    have htail_top : Tendsto (fun R : ℝ ↦ ∫ s in Ioi R, f s) atTop (𝓝 0) := by
      have hdom : ∀ᶠ R in atTop,
          ∀ᵐ s ∂volume.restrict (Ioi 0), ‖(Ioi R).indicator f s‖ ≤ ‖f s‖ :=
        Eventually.of_forall fun R ↦ Eventually.of_forall fun s ↦ by
          by_cases hs : s ∈ Ioi R <;> simp [hs]
      have hp_lim : ∀ᵐ s ∂volume.restrict (Ioi 0),
          Tendsto (fun R : ℝ ↦ (Ioi R).indicator f s) atTop (𝓝 0) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
        have hev : (fun R : ℝ ↦ (Ioi R).indicator f s) =ᶠ[atTop] 0 := by
          filter_upwards [Ioi_mem_atTop s] with R hR
          have hnot : s ∉ Ioi R := fun hm ↦ (hR.trans (mem_Ioi.mp hm)).false
          rw [indicator_of_notMem hnot, Pi.zero_apply]
        exact tendsto_const_nhds.congr' hev.symm
      have hm : ∀ᶠ R in atTop,
          AEStronglyMeasurable (fun s ↦ (Ioi R).indicator f s) (volume.restrict (Ioi 0)) :=
        Eventually.of_forall fun R ↦ hf_int.aestronglyMeasurable.indicator measurableSet_Ioi
      have hlim := tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
        (fun s ↦ ‖f s‖) hm hdom hf_int.norm hp_lim
      simp only [integral_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
      rw [setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right
        (Ioi_subset_Ioi hR.le)]
    have hcauchy_step : ∀ {ε : ℝ}, 0 < ε → ∃ R ≥ (1 : ℝ),
        ∀ {r₁ r₂ : ℝ}, R ≤ r₁ → r₁ ≤ r₂ → r₁ ^ (δ / 2) * |g r₂ - g r₁| ≤ ε / 4 := by
      intro ε hε
      obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
        (htail_top.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ * (ε / 4) ^ 2)))
      refine ⟨max R₀ 1, le_max_right _ _, fun {r₁ r₂} hr₁ hr₁₂ ↦ ?_⟩
      have hr₁_1 : 1 ≤ r₁ := (le_max_right R₀ 1).trans hr₁
      have hr₁_pos : 0 < r₁ := zero_lt_one.trans_le hr₁_1
      set η : ℝ := Real.sqrt (δ * (ε / 4) * r₁ ^ (δ / 2))
      have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
      have hη2 : η ^ 2 = δ * (ε / 4) * r₁ ^ (δ / 2) := Real.sq_sqrt (by positivity)
      have hIoc_le : ∫ s in Ioc r₁ r₂, f s ≤ ∫ s in Ioi (max R₀ 1), f s := by
        have hsub_ioc : Ioc r₁ r₂ ⊆ Ioi (max R₀ 1) := fun s hs ↦ hr₁.trans_lt hs.1
        refine setIntegral_mono_set (hf_int.mono_set (Ioi_subset_Ioi (by positivity)))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
            mul_nonneg (Real.rpow_nonneg (lt_trans (by positivity) (mem_Ioi.mp hs)).le _)
              (sq_nonneg _))
          (ae_of_all _ fun _ hx ↦ hsub_ioc hx)
      have hest := hsub_est hr₁_pos hr₁₂ hη
      have hR_le := hR₀ (max R₀ 1) (le_max_left _ _)
      have hr_sq : r₁ ^ (-δ) = (r₁ ^ (δ / 2))⁻¹ * (r₁ ^ (δ / 2))⁻¹ := by
        rw [← Real.rpow_neg hr₁_pos.le, ← Real.rpow_add hr₁_pos]
        congr 1; ring
      have hbound : |g r₂ - g r₁| ≤ (ε / 4) * r₁ ^ (-(δ / 2)) := by
        calc |g r₂ - g r₁|
            ≤ (2 * η ^ 2)⁻¹ * (∫ s in Ioc r₁ r₂, f s) + η ^ 2 / (2 * δ) * r₁ ^ (-δ) := hest
          _ ≤ (2 * η ^ 2)⁻¹ * (δ * (ε / 4) ^ 2) + η ^ 2 / (2 * δ) * r₁ ^ (-δ) := by
              gcongr; exact hIoc_le.trans hR_le.le
          _ = (ε / 4) * r₁ ^ (-(δ / 2)) := by
              rw [hη2, hr_sq, Real.rpow_neg hr₁_pos.le]
              field_simp [hδ.ne', hε.ne', (Real.rpow_pos_of_pos hr₁_pos (δ / 2)).ne']
              ring
      calc r₁ ^ (δ / 2) * |g r₂ - g r₁|
          ≤ r₁ ^ (δ / 2) * ((ε / 4) * r₁ ^ (-(δ / 2))) :=
            mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hr₁_pos.le _)
        _ = ε / 4 := by
            rw [mul_left_comm, ← Real.rpow_add hr₁_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hg_cauchy : CauchySeq g := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨R, hR1, hR_b⟩ := hcauchy_step hε
      refine ⟨R, fun x hx y hy ↦ ?_⟩
      rcases le_total x y with hxy | hyx
      · have h1 : 1 ≤ x ^ (δ / 2) := Real.one_le_rpow (hR1.trans hx) hδ2.le
        have := hR_b hx hxy
        rw [Real.dist_eq, abs_sub_comm]
        nlinarith [abs_nonneg (g y - g x)]
      · have h1 : 1 ≤ y ^ (δ / 2) := Real.one_le_rpow (hR1.trans hy) hδ2.le
        have := hR_b hy hyx
        rw [Real.dist_eq]
        nlinarith [abs_nonneg (g x - g y)]
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hg_cauchy
    have hL0 : L = 0 := by
      by_contra hne
      have hL_pos : 0 < |L| / 2 := half_pos (abs_pos.mpr hne)
      obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hL.eventually (Metric.ball_mem_nhds L hL_pos))
      set R₁ : ℝ := max R₀ 1
      have hR₁ : 0 < R₁ := zero_lt_one.trans_le (le_max_right _ _)
      have hpow_int : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 - b * p)) (Ioi R₁) := by
        refine ((hIntLp.mono_set (Ioi_subset_Ioi hR₁.le)).const_mul
          ((|L| / 2) ^ p)⁻¹).mono' ((measurable_id.pow_const _).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr_pos : 0 < r := hR₁.trans hr
        have hgr : |L| / 2 ≤ |g r| := by
          have hb := Real.dist_eq (g r) L ▸ hR₀ r ((le_max_left R₀ 1).trans hr.le)
          linarith [abs_sub_abs_le_abs_sub L (g r), abs_sub_comm (g r) L]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
        calc r ^ ((n : ℝ) - 1 - b * p)
            = ((|L| / 2) ^ p)⁻¹ * (r ^ ((n : ℝ) - 1 - b * p) * (|L| / 2) ^ p) := by
                rw [mul_left_comm, inv_mul_cancel₀ (Real.rpow_pos_of_pos hL_pos p).ne', mul_one]
          _ ≤ ((|L| / 2) ^ p)⁻¹ * (r ^ ((n : ℝ) - 1 - b * p) * |g r| ^ p) := by gcongr
      exact absurd ((integrableOn_Ioi_rpow_iff hR₁).mp hpow_int) (by linarith)
    rw [hL0] at hL
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, hR1, hR_b⟩ := hcauchy_step hε
    refine eventually_atTop.mpr ⟨R, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := zero_lt_one.trans_le (hR1.trans hr)
    have hlim_diff : Tendsto (fun r₂ ↦ r ^ (δ / 2) * |g r₂ - g r|) atTop
        (𝓝 (r ^ (δ / 2) * |0 - g r|)) :=
      tendsto_const_nhds.mul (hL.sub_const (g r)).abs
    have hle : r ^ (δ / 2) * |0 - g r| ≤ ε / 4 :=
      le_of_tendsto hlim_diff (eventually_atTop.mpr ⟨r, fun r₂ hr₂ ↦ hR_b hr hr₂⟩)
    rw [zero_sub, abs_neg] at hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _)
      (abs_nonneg _))]
    linarith
  exact ⟨hzero_lim, htop_lim⟩

/-- **Weighted radial Sobolev cutoff approximation theorem (standard Lean axioms)**: if `n ≥ 1`,
`a < (n - 2) / 2`, `p > 0`, `n - b * p > 0`, `q > 0`, and a constant `C` satisfies the weighted
inequality `C * (∫ (‖x‖^(-b) |u(x)|)^p)^q ≤ ∫ ‖x‖^(-2a) ‖∇ u(x)‖^2` for all
`u ∈ C^1_c(ℝ^n \ {0})`, then the same inequality holds for `x ↦ g ‖x‖` whenever `g ∈ C^1(0, ∞)`
has integrable weighted energy and weighted `L^p` norm. -/
theorem weighted_radial_inequality_of_compactSupport_compl_zero {n : ℕ} (hn : 1 ≤ n)
    {a b p q C : ℝ} (ha : a < ((n : ℝ) - 2) / 2) (hp_pos : 0 < p)
    (hnbp_pos : 0 < (n : ℝ) - b * p) (hq_pos : 0 < q)
    (hIneq : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u → HasCompactSupport u → (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport u →
      C * (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u x|) ^ p) ^ q ≤
        ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2)
    {g : ℝ → ℝ} (hg1 : ContDiffOn ℝ 1 g (Ioi 0))
    (hIntG_eucl : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ (-(2 * a)) * ‖gradient (fun y ↦ g ‖y‖) x‖ ^ 2))
    (hIntLp_eucl : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (‖x‖ ^ (-b) * |g ‖x‖|) ^ p)) :
    C * (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |g ‖x‖|) ^ p) ^ q ≤
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient (fun y ↦ g ‖y‖) x‖ ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨(WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ (1 : ℝ)), 0, fun h ↦
      (by norm_num : (1 : ℝ) ≠ 0) (by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h)⟩⟩
  set δ : ℝ := (n : ℝ) - 2 - 2 * a
  have hcont_deriv : ContinuousOn (deriv g) (Ioi 0) :=
    (hg1.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl).congr
      fun _ hr ↦ (derivWithin_of_isOpen isOpen_Ioi hr).symm
  have h0_null : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set (EuclideanSpace ℝ (Fin n))) ∈
      ae (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  have hIntG_rad : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ (-(2 * a)) * deriv g ‖x‖ ^ 2) := by
    refine hIntG_eucl.congr ?_
    filter_upwards [h0_null] with x hx
    rw [(radial_comp_norm_gradient hg1 hx).2, sq_abs]
  have hIntG_1d : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 - 2 * a) * deriv g r ^ 2)
      (Ioi 0) := by
    have h1 := (MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure
      (EuclideanSpace ℝ (Fin n)))) (f := fun r : ℝ ↦ r ^ (-(2 * a)) * deriv g r ^ 2)).mp
      hIntG_rad
    rw [finrank_euclideanSpace_fin] at h1
    refine h1.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, ← Real.rpow_natCast r (n - 1), ← mul_assoc,
      ← Real.rpow_add (mem_Ioi.mp hr)]
    congr 2; push_cast [hn]; ring
  have hIntLp_rad : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ (-b * p) * |g ‖x‖| ^ p) := by
    refine hIntLp_eucl.congr ?_
    filter_upwards [h0_null] with x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [Real.mul_rpow (Real.rpow_nonneg hnx.le _) (abs_nonneg _), ← Real.rpow_mul hnx.le]
  have hIntLp_1d : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 - b * p) * |g r| ^ p) (Ioi 0) := by
    have h1 := (MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure
      (EuclideanSpace ℝ (Fin n)))) (f := fun r : ℝ ↦ r ^ (-b * p) * |g r| ^ p)).mp hIntLp_rad
    rw [finrank_euclideanSpace_fin] at h1
    refine h1.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, ← Real.rpow_natCast r (n - 1), ← mul_assoc,
      ← Real.rpow_add (mem_Ioi.mp hr)]
    congr 2; push_cast [hn]; ring
  obtain ⟨hdec_0, hdec_top⟩ :=
    radial_weighted_energy_decay ha hp_pos hnbp_pos hg1 hIntG_1d hIntLp_1d
  obtain ⟨M, hM_nn, hM_bound⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
    have hcont_st : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      hcont_st.abs.continuousOn
    refine ⟨|deriv Real.smoothTransition t₀|, abs_nonneg _, fun t ↦ ?_⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact ht₀ ht
    · have hder0 : deriv Real.smoothTransition t = 0 := by
        rcases not_and_or.mp ht with ht0 | ht1
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] 0 := by
            filter_upwards [gt_mem_nhds (not_le.mp ht0)] with s hs
            exact Real.smoothTransition.zero_of_nonpos hs.le
          rw [hev.deriv_eq]; simp
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] 1 := by
            filter_upwards [lt_mem_nhds (not_le.mp ht1)] with s hs
            exact Real.smoothTransition.one_of_one_le hs.le
          rw [hev.deriv_eq]; simp
      rw [hder0, abs_zero]
      exact abs_nonneg _
  let s₁ : ℕ → ℝ → ℝ := fun k r ↦ Real.smoothTransition (r * (k : ℝ) - 1)
  let s₂ : ℕ → ℝ → ℝ := fun k r ↦ Real.smoothTransition (2 - r / (k : ℝ))
  let ψ : ℕ → ℝ → ℝ := fun k r ↦ s₁ k r * s₂ k r
  let u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ ψ k ‖x‖ * g ‖x‖
  have hψ_cd : ∀ k : ℕ, ContDiff ℝ 1 (ψ k) := fun k ↦
    (Real.smoothTransition.contDiff.comp ((contDiff_id.mul contDiff_const).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _)))
  have hψ_bounds : ∀ (k : ℕ) (r : ℝ), 0 ≤ ψ k r ∧ ψ k r ≤ 1 := fun k r ↦
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩
  have hψ_zero_small : ∀ {k : ℕ} {r : ℝ}, 1 ≤ k → r ≤ 1 / (k : ℝ) → ψ k r = 0 := by
    intro k r hk hr
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hle : r * (k : ℝ) - 1 ≤ 0 := by
      have := mul_le_mul_of_nonneg_right hr hk_pos.le
      rw [one_div_mul_cancel hk_pos.ne'] at this; linarith
    simp [ψ, s₁, Real.smoothTransition.zero_of_nonpos hle]
  have hψ_zero_large : ∀ {k : ℕ} {r : ℝ}, 1 ≤ k → 2 * (k : ℝ) ≤ r → ψ k r = 0 := by
    intro k r hk hr
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hle : 2 - r / (k : ℝ) ≤ 0 := by
      have := div_le_div_of_nonneg_right hr hk_pos.le
      rw [mul_div_cancel_right₀ _ hk_pos.ne'] at this; linarith
    simp [ψ, s₂, Real.smoothTransition.zero_of_nonpos hle]
  have hψ_one : ∀ {k : ℕ} {r : ℝ}, 1 ≤ k → 2 / (k : ℝ) ≤ r → r ≤ (k : ℝ) → ψ k r = 1 := by
    intro k r hk hr1 hr2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have h1 : 1 ≤ r * (k : ℝ) - 1 := by
      have := mul_le_mul_of_nonneg_right hr1 hk_pos.le
      rw [div_mul_cancel₀ _ hk_pos.ne'] at this; linarith
    have h2 : 1 ≤ 2 - r / (k : ℝ) := by
      have := div_le_div_of_nonneg_right hr2 hk_pos.le
      rw [div_self hk_pos.ne'] at this; linarith
    simp [ψ, s₁, s₂, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]
  have hu_adm : ∀ {k : ℕ}, 1 ≤ k →
      ContDiff ℝ 1 (u k) ∧ HasCompactSupport (u k) ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (u k) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hu_ball : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (k : ℝ)), u k x = 0 := by
      intro x hx
      simp [u, hψ_zero_small hk (mem_ball_zero_iff.mp hx).le]
    have hcd : ContDiff ℝ 1 (u k) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * (k : ℝ)))
      · have hev : u k =ᶠ[𝓝 x] 0 := by
          filter_upwards [isOpen_ball.mem_nhds hx] with z hz
          exact hu_ball z (ball_subset_ball (by gcongr; linarith) hz)
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hnx : 0 < ‖x‖ := by
          rw [mem_ball_zero_iff, not_lt] at hx
          have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
          linarith
        have hnorm_cd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
          contDiffAt_norm ℝ (norm_pos_iff.mp hnx)
        exact (((hψ_cd k).contDiffAt).comp x hnorm_cd).mul
          ((hg1.contDiffAt (isOpen_Ioi.mem_nhds hnx)).comp x hnorm_cd)
    have hsupp : HasCompactSupport (u k) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * (k : ℝ)))
        fun x hx ↦ ?_
      rw [mem_closedBall_zero_iff]; by_contra! hgt
      exact hx (by simp [u, hψ_zero_large hk hgt.le])
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (u k) := by
      intro hmem
      obtain ⟨x, hx_supp, hx_ball⟩ := Metric.mem_closure_iff.mp hmem (1 / (k : ℝ)) (by positivity)
      rw [dist_zero_left] at hx_ball
      exact hx_supp (hu_ball x (mem_ball_zero_iff.mpr hx_ball))
    exact ⟨hcd, hsupp, h0⟩
  have hLp_tendsto : Tendsto (fun k : ℕ ↦
      ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u k x|) ^ p) atTop
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |g ‖x‖|) ^ p)) := by
    have hdom : ∀ᶠ k in atTop, ∀ᵐ x : EuclideanSpace ℝ (Fin n),
        ‖(‖x‖ ^ (-b) * |u k x|) ^ p‖ ≤ (‖x‖ ^ (-b) * |g ‖x‖|) ^ p := by
      refine Eventually.of_forall fun k ↦ Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)) _)]
      refine Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)) hp_pos.le
      simp only [u, abs_mul, abs_of_nonneg (hψ_bounds k ‖x‖).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hψ_bounds k ‖x‖).2
    have hpt : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
        Tendsto (fun k : ℕ ↦ (‖x‖ ^ (-b) * |u k x|) ^ p) atTop
          (𝓝 ((‖x‖ ^ (-b) * |g ‖x‖|) ^ p)) := by
      filter_upwards [h0_null] with x hx
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / ‖x‖) ‖x‖)
      have hev : (fun k : ℕ ↦ (‖x‖ ^ (-b) * |u k x|) ^ p) =ᶠ[atTop]
          fun _ ↦ (‖x‖ ^ (-b) * |g ‖x‖|) ^ p := by
        filter_upwards [eventually_ge_atTop (max N 1)] with k hk
        have hkr : max (2 / ‖x‖) ‖x‖ < (k : ℝ) :=
          hN.trans_le (by exact_mod_cast (le_trans (le_max_left _ _) hk))
        have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
        have h1 : 2 / (k : ℝ) ≤ ‖x‖ := by
          rw [div_le_iff₀ (by exact_mod_cast hk1), mul_comm ‖x‖]
          exact (div_le_iff₀ hnx).mp ((le_max_left _ _).trans hkr.le)
        simp [u, hψ_one hk1 h1 ((le_max_right _ _).trans hkr.le)]
      exact tendsto_const_nhds.congr' hev.symm
    have hm : ∀ᶠ k in atTop,
        AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
          (‖x‖ ^ (-b) * |u k x|) ^ p) volume := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      refine Continuous.aestronglyMeasurable ?_
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * (k : ℝ)))
      · have hev : (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ (-b) * |u k z|) ^ p) =ᶠ[𝓝 x] 0 := by
          filter_upwards [isOpen_ball.mem_nhds hx] with z hz
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have hz1 : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (k : ℝ)) :=
            ball_subset_ball (by gcongr; linarith) hz
          simp [u, hψ_zero_small hk (mem_ball_zero_iff.mp hz1).le, Real.zero_rpow hp_pos.ne']
        exact continuousAt_const.congr hev.symm
      · have hnx : 0 < ‖x‖ := by
          rw [mem_ball_zero_iff, not_lt] at hx
          have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
          linarith
        exact ((continuous_norm.continuousAt.rpow_const (Or.inl hnx.ne')).mul
          ((hu_adm hk).1.continuous.continuousAt.abs)).rpow_const (Or.inr hp_pos.le)
    exact tendsto_integral_filter_of_dominated_convergence _ hm hdom hIntLp_eucl hpt
  have hderiv_ψ_bound : ∀ {k : ℕ} {r : ℝ}, 1 ≤ k → 0 < r →
      |deriv (ψ k) r| ≤ 4 * M / r ∧
        (r ∉ Icc (1 / (k : ℝ)) (2 / (k : ℝ)) → r ∉ Icc (k : ℝ) (2 * (k : ℝ)) →
          deriv (ψ k) r = 0) := by
    intro k r hk hr
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hd1 : HasDerivAt (s₁ k) (deriv Real.smoothTransition (r * k - 1) * k) r := by
      have hd_st : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (r * k - 1))
          (r * k - 1) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
      have hd_lin : HasDerivAt (fun t : ℝ ↦ t * k - 1) k r := by
        simpa using ((hasDerivAt_id r).mul_const (k : ℝ)).sub_const 1
      dsimp only [s₁]
      exact hd_st.comp r hd_lin
    have hd2 : HasDerivAt (s₂ k) (deriv Real.smoothTransition (2 - r / k) * (-(k : ℝ)⁻¹)) r := by
      have hd_st : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - r / k))
          (2 - r / k) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
      have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 - t / k) (-(k : ℝ)⁻¹) r := by
        simpa [div_eq_mul_inv, zero_sub] using
          ((hasDerivAt_id r).div_const (k : ℝ)).const_sub (2 : ℝ)
      dsimp only [s₂]
      exact hd_st.comp r hd_lin
    have hdψ := hd1.mul hd2
    have hdψ_eq : deriv (ψ k) r = (deriv Real.smoothTransition (r * k - 1) * k) * s₂ k r +
        s₁ k r * (deriv Real.smoothTransition (2 - r / k) * (-(k : ℝ)⁻¹)) := hdψ.deriv
    have hst_supp : ∀ t : ℝ, t ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition t = 0 := by
      intro t ht
      rcases not_and_or.mp ht with ht0 | ht1
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] 0 := by
          filter_upwards [gt_mem_nhds (not_le.mp ht0)] with w hw
          exact Real.smoothTransition.zero_of_nonpos hw.le
        rw [hev.deriv_eq]; simp
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] 1 := by
          filter_upwards [lt_mem_nhds (not_le.mp ht1)] with w hw
          exact Real.smoothTransition.one_of_one_le hw.le
        rw [hev.deriv_eq]; simp
    have hs1_b : |deriv Real.smoothTransition (r * k - 1) * k| ≤ 2 * M / r := by
      by_cases ht : r * k - 1 ∈ Icc (0 : ℝ) 1
      · have hk_le : (k : ℝ) ≤ 2 / r := by
          rw [le_div_iff₀ hr]; linarith [ht.2]
        calc |deriv Real.smoothTransition (r * k - 1) * k|
            = |deriv Real.smoothTransition (r * k - 1)| * k := by
                rw [abs_mul, abs_of_pos hk_pos]
          _ ≤ M * (2 / r) := mul_le_mul (hM_bound _) hk_le hk_pos.le hM_nn
          _ = 2 * M / r := by ring
      · rw [hst_supp _ ht, zero_mul, abs_zero]
        positivity
    have hs2_b : |deriv Real.smoothTransition (2 - r / k) * (-(k : ℝ)⁻¹)| ≤ 2 * M / r := by
      by_cases ht : 2 - r / k ∈ Icc (0 : ℝ) 1
      · have hr_le : r ≤ 2 * (k : ℝ) := by
          have : r / (k : ℝ) ≤ 2 := by linarith [ht.1]
          rwa [div_le_iff₀ hk_pos] at this
        have hinv_le : (k : ℝ)⁻¹ ≤ 2 / r := by
          rw [le_div_iff₀ hr, inv_mul_le_iff₀ hk_pos]; linarith [hr_le]
        calc |deriv Real.smoothTransition (2 - r / k) * (-(k : ℝ)⁻¹)|
            = |deriv Real.smoothTransition (2 - r / k)| * (k : ℝ)⁻¹ := by
                rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hk_pos)]
          _ ≤ M * (2 / r) := mul_le_mul (hM_bound _) hinv_le (inv_nonneg.mpr hk_pos.le) hM_nn
          _ = 2 * M / r := by ring
      · rw [hst_supp _ ht, zero_mul, abs_zero]
        positivity
    refine ⟨?_, fun hn1 hn2 ↦ ?_⟩
    · rw [hdψ_eq]
      have hs1_01 : |s₁ k r| ≤ 1 :=
        abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (r * k - 1)],
        Real.smoothTransition.le_one _⟩
      have hs2_01 : |s₂ k r| ≤ 1 :=
        abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (2 - r / k)],
        Real.smoothTransition.le_one _⟩
      calc |deriv Real.smoothTransition (r * k - 1) * k * s₂ k r +
              s₁ k r * (deriv Real.smoothTransition (2 - r / k) * (-(k : ℝ)⁻¹))|
          ≤ |deriv Real.smoothTransition (r * k - 1) * k * s₂ k r| +
              |s₁ k r * (deriv Real.smoothTransition (2 - r / k) * (-(k : ℝ)⁻¹))| := abs_add_le _ _
        _ ≤ 2 * M / r * 1 + 1 * (2 * M / r) := by
            gcongr
            · rw [abs_mul]; exact mul_le_mul hs1_b hs2_01 (abs_nonneg _) (by positivity)
            · rw [abs_mul]; exact mul_le_mul hs1_01 hs2_b (abs_nonneg _) zero_le_one
        _ = 4 * M / r := by ring
    · have hnt1 : r * k - 1 ∉ Icc (0 : ℝ) 1 := fun h ↦ hn1 ⟨by
        rw [div_le_iff₀ hk_pos]; linarith [h.1], by rw [le_div_iff₀ hk_pos]; linarith [h.2]⟩
      have hnt2 : 2 - r / k ∉ Icc (0 : ℝ) 1 := fun h ↦ hn2 ⟨by
        have : 1 ≤ r / k := by linarith [h.2]
        rwa [le_div_iff₀ hk_pos, one_mul] at this, by
        have : r / k ≤ 2 := by linarith [h.1]
        rwa [div_le_iff₀ hk_pos] at this⟩
      rw [hdψ_eq, hst_supp _ hnt1, hst_supp _ hnt2]
      ring
  let A : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
    if x = 0 then 0 else ‖x‖ ^ (-a) * (ψ k ‖x‖ * deriv g ‖x‖)
  let B : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
    if x = 0 then 0 else ‖x‖ ^ (-a) * (deriv (ψ k) ‖x‖ * g ‖x‖)
  have hB_tendsto : Tendsto (fun k : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
    B k x ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set cn : ℝ := (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
    have hcn_nn : 0 ≤ cn := by positivity
    set η : ℝ := Real.sqrt (ε / (2 * (cn + 1) * (4 * M + 1) ^ 2 * (2 * Real.log 2 + 1)))
    have hη_pos : 0 < η := by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      exact Real.sqrt_pos.mpr (by positivity)
    have hη_sq : η ^ 2 = ε / (2 * (cn + 1) * (4 * M + 1) ^ 2 * (2 * Real.log 2 + 1)) := by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      exact Real.sq_sqrt (by positivity)
    obtain ⟨b0, hb0, hb0_mem⟩ := Metric.mem_nhdsWithin_iff.mp
      ((Metric.tendsto_nhds.mp hdec_0) η hη_pos)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hdec_top) η hη_pos)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / b0)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt R₀
    refine eventually_atTop.mpr ⟨max (max N₁ N₂) 2, fun k hk ↦ ?_⟩
    have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hkb : 2 / (k : ℝ) < b0 := by
      have : 2 / b0 < (k : ℝ) := hN₁.trans_le (by exact_mod_cast
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)))
      rw [div_lt_iff₀ hk_pos, mul_comm b0]
      exact (div_lt_iff₀ hb0).mp this
    have hkR : R₀ < (k : ℝ) := hN₂.trans_le (by exact_mod_cast
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)))
    have hB_rad : ∫ x : EuclideanSpace ℝ (Fin n), B k x ^ 2 =
        cn * ∫ r in Ioi (0 : ℝ), r ^ (δ + 1) * (deriv (ψ k) r) ^ 2 * g r ^ 2 := by
      let fr : ℝ → ℝ := fun r ↦ (r ^ (-a) * (deriv (ψ k) r * g r)) ^ 2
      have h_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ B k x ^ 2) =ᵐ[volume]
          fun x ↦ fr ‖x‖ := by
        filter_upwards [h0_null] with x hx
        dsimp only [B, fr]; rw [ite_eq_right (mem_compl_singleton_iff.mp hx)]
      rw [integral_congr_ae h_eq, MeasureTheory.integral_fun_norm_addHaar,
        finrank_euclideanSpace_fin,
        nsmul_eq_mul, smul_eq_mul, Measure.real_def, ← mul_assoc]
      change cn * _ = cn * _
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr_pos : 0 < r := mem_Ioi.mp hr
      simp only [fr, smul_eq_mul, mul_pow, ← Real.rpow_natCast r (n - 1),
        ← Real.rpow_natCast (r ^ (-a)) 2, ← Real.rpow_mul hr_pos.le, ← mul_assoc,
        ← Real.rpow_add hr_pos]
      have hexp : ((n - 1 : ℕ) : ℝ) + (-a) * ((2 : ℕ) : ℝ) = δ + 1 := by
        push_cast [hn]; simp only [δ]; ring
      rw [hexp]
    have hB_int_1d : IntegrableOn (fun r : ℝ ↦
        r ^ (δ + 1) * (deriv (ψ k) r) ^ 2 * g r ^ 2) (Ioi 0) := by
      have hcont_B : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ B k x ^ 2) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * (k : ℝ)))
        · have hev : (fun z : EuclideanSpace ℝ (Fin n) ↦ B k z ^ 2) =ᶠ[𝓝 x] 0 := by
            filter_upwards [isOpen_ball.mem_nhds hx] with z hz
            by_cases hz0 : z = 0
            · simp [B, hz0]
            · have hk1_le : 1 / (k : ℝ) ≤ (k : ℝ) :=
                ((div_le_one hk_pos).mpr (by exact_mod_cast hk1)).trans (by exact_mod_cast hk1)
              have hz_norm : ‖z‖ < 1 / (k : ℝ) :=
                lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (by gcongr; linarith)
              have hder0 := (hderiv_ψ_bound hk1 (norm_pos_iff.mpr hz0)).2
                (fun h ↦ h.1.not_gt hz_norm)
                (fun h ↦ (hz_norm.trans_le hk1_le).not_ge h.1)
              simp [B, hz0, hder0]
          exact continuousAt_const.congr hev.symm
        · have hnx : 0 < ‖x‖ := by
            rw [mem_ball_zero_iff, not_lt] at hx
            have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
            linarith
          have hev : (fun z : EuclideanSpace ℝ (Fin n) ↦ B k z ^ 2) =ᶠ[𝓝 x]
              fun z ↦ (‖z‖ ^ (-a) * (deriv (ψ k) ‖z‖ * g ‖z‖)) ^ 2 := by
            filter_upwards [isOpen_compl_singleton.mem_nhds (norm_pos_iff.mp hnx)] with z hz
            dsimp only [B]; rw [ite_eq_right (mem_compl_singleton_iff.mp hz)]
          refine ContinuousAt.congr ?_ hev.symm
          have hcd_ψ : Continuous (deriv (ψ k)) := (hψ_cd k).continuous_deriv le_rfl
          exact (((continuous_norm.continuousAt.rpow_const (Or.inl hnx.ne')).mul
            ((hcd_ψ.continuousAt.comp continuous_norm.continuousAt).mul
              ((hg1.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hnx)).comp
                continuous_norm.continuousAt)))).pow 2
      have hsupp_B : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ B k x ^ 2) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * (k : ℝ)))
          fun x hx ↦ ?_
        rw [mem_closedBall_zero_iff]; by_contra! hgt
        by_cases hx0 : x = 0
        · exact hx (by simp [B, hx0])
        · have hder0 := (hderiv_ψ_bound hk1 (norm_pos_iff.mpr hx0)).2
            (fun h ↦ hgt.not_ge (h.2.trans (by
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
              rw [div_le_iff₀ hk_pos]; nlinarith)))
            (fun h ↦ hgt.not_ge h.2)
          exact hx (by simp [B, hx0, hder0])
      have hB_eucl_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ B k x ^ 2) :=
        hcont_B.integrable_of_hasCompactSupport hsupp_B
      have hB_fr : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          (‖x‖ ^ (-a) * (deriv (ψ k) ‖x‖ * g ‖x‖)) ^ 2) :=
        hB_eucl_int.congr (by
          filter_upwards [h0_null] with x hx
          dsimp only [B]; rw [ite_eq_right (mem_compl_singleton_iff.mp hx)])
      have h1 := (MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure
        (EuclideanSpace ℝ (Fin n)))) (f := fun r : ℝ ↦
          (r ^ (-a) * (deriv (ψ k) r * g r)) ^ 2)).mp hB_fr
      rw [finrank_euclideanSpace_fin] at h1
      refine h1.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
      have hr_pos : 0 < r := mem_Ioi.mp hr
      simp only [smul_eq_mul, mul_pow, ← Real.rpow_natCast r (n - 1),
        ← Real.rpow_natCast (r ^ (-a)) 2, ← Real.rpow_mul hr_pos.le, ← mul_assoc,
        ← Real.rpow_add hr_pos]
      have hexp : ((n - 1 : ℕ) : ℝ) + (-a) * ((2 : ℕ) : ℝ) = δ + 1 := by
        push_cast [hn]; simp only [δ]; ring
      rw [hexp]
    let ind1 : ℝ → ℝ := (Ioc (1 / (k : ℝ)) (2 / (k : ℝ))).indicator (fun t ↦ t⁻¹)
    let ind2 : ℝ → ℝ := (Ioc (k : ℝ) (2 * (k : ℝ))).indicator (fun t ↦ t⁻¹)
    have hind1_int : IntegrableOn ind1 (Ioi 0) := by
      have hi : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume (1 / (k : ℝ)) (2 / (k : ℝ)) :=
        ((continuousOn_id.inv₀ fun t ht ↦ by
          rw [uIcc_of_le (by gcongr; norm_num)] at ht
          dsimp; linarith [ht.1, show (0 : ℝ) < 1 / (k : ℝ) by positivity])).intervalIntegrable
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by gcongr; norm_num)] at hi
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr fun (_ : ℝ) (h : _ ∈ Ioc (1 / (k : ℝ)) (2 / (k : ℝ))) ↦
          lt_trans (by positivity) h.1]
      exact hi
    have hind2_int : IntegrableOn ind2 (Ioi 0) := by
      have hi : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume (k : ℝ) (2 * (k : ℝ)) :=
        ((continuousOn_id.inv₀ fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht
          dsimp; linarith [ht.1])).intervalIntegrable
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hi
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr fun (_ : ℝ) (h : _ ∈ Ioc (k : ℝ) (2 * (k : ℝ))) ↦
          lt_trans hk_pos h.1]
      exact hi
    have h_ae_bound : ∀ᵐ r ∂volume.restrict (Ioi 0),
        r ^ (δ + 1) * (deriv (ψ k) r) ^ 2 * g r ^ 2 ≤
          ((4 * M + 1) * η) ^ 2 * (ind1 r + ind2 r) := by
      have hne_pts : ∀ᵐ r ∂volume.restrict (Ioi 0), r ≠ 1 / (k : ℝ) ∧ r ≠ (k : ℝ) :=
        ae_restrict_of_ae (Eventually.and (compl_mem_ae_iff.mpr (measure_singleton _))
          (compl_mem_ae_iff.mpr (measure_singleton _)))
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hne_pts] with r hr hne
      have hr_pos : 0 < r := mem_Ioi.mp hr
      have hder := hderiv_ψ_bound hk1 hr_pos
      have hnn_rhs : 0 ≤ ((4 * M + 1) * η) ^ 2 * (ind1 r + ind2 r) :=
        mul_nonneg (sq_nonneg _) (add_nonneg
          (indicator_nonneg (fun _ (ht : _ ∈ Ioc (1 / (k : ℝ)) (2 / (k : ℝ))) ↦
            inv_nonneg.mpr (lt_trans (by positivity) ht.1).le) r)
          (indicator_nonneg (fun _ (ht : _ ∈ Ioc (k : ℝ) (2 * (k : ℝ))) ↦
            inv_nonneg.mpr (lt_trans hk_pos ht.1).le) r))
      by_cases h1 : r ∈ Icc (1 / (k : ℝ)) (2 / (k : ℝ))
      · have h1_ioc : r ∈ Ioc (1 / (k : ℝ)) (2 / (k : ℝ)) :=
          ⟨lt_of_le_of_ne h1.1 hne.1.symm, h1.2⟩
        have hg_b : r ^ (δ / 2) * |g r| ≤ η := by
          have hmem := hb0_mem
            ⟨by rw [mem_ball_zero_iff, Real.norm_of_nonneg hr_pos.le]; exact h1.2.trans_lt hkb,
              hr_pos⟩
          change dist (r ^ (δ / 2) * |g r|) 0 < η at hmem
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _)
            (abs_nonneg _))] at hmem
          exact hmem.le
        have hr_pow_eq : r ^ (δ + 1) * g r ^ 2 = (r ^ (δ / 2) * |g r|) ^ 2 * r := by
          have hpow : (r ^ (δ / 2)) ^ 2 = r ^ δ := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]; congr 1; ring
          rw [mul_pow, sq_abs, hpow, mul_right_comm, ← Real.rpow_add_one hr_pos.ne']
        have hderiv_sq : (deriv (ψ k) r) ^ 2 ≤ ((4 * M + 1) / r) ^ 2 := by
          rw [← sq_abs (deriv (ψ k) r)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (hder.1.trans (div_le_div_of_nonneg_right (by linarith) hr_pos.le)) 2
        calc r ^ (δ + 1) * (deriv (ψ k) r) ^ 2 * g r ^ 2
            = (deriv (ψ k) r) ^ 2 * (r ^ (δ + 1) * g r ^ 2) := by ring
          _ ≤ ((4 * M + 1) / r) ^ 2 * (η ^ 2 * r) := by
              rw [hr_pow_eq]
              exact mul_le_mul hderiv_sq (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hr_pos.le _) (abs_nonneg _))
                  hg_b 2) hr_pos.le) (mul_nonneg (sq_nonneg _) hr_pos.le) (sq_nonneg _)
          _ = ((4 * M + 1) * η) ^ 2 * r⁻¹ := by field_simp [hr_pos.ne']
          _ = ((4 * M + 1) * η) ^ 2 * ind1 r := by dsimp only [ind1]; rw [indicator_of_mem h1_ioc]
          _ ≤ ((4 * M + 1) * η) ^ 2 * (ind1 r + ind2 r) := by
              gcongr; exact le_add_of_nonneg_right
                (indicator_nonneg (fun _ (ht : _ ∈ Ioc (k : ℝ) (2 * (k : ℝ))) ↦
                  inv_nonneg.mpr (lt_trans hk_pos ht.1).le) r)
      · by_cases h2 : r ∈ Icc (k : ℝ) (2 * (k : ℝ))
        · have h2_ioc : r ∈ Ioc (k : ℝ) (2 * (k : ℝ)) :=
            ⟨lt_of_le_of_ne h2.1 hne.2.symm, h2.2⟩
          have hg_b : r ^ (δ / 2) * |g r| ≤ η := by
            have hmem := hR₀ r (hkR.le.trans h2.1)
            change dist (r ^ (δ / 2) * |g r|) 0 < η at hmem
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _)
              (abs_nonneg _))] at hmem
            exact hmem.le
          have hr_pow_eq : r ^ (δ + 1) * g r ^ 2 = (r ^ (δ / 2) * |g r|) ^ 2 * r := by
            have hpow : (r ^ (δ / 2)) ^ 2 = r ^ δ := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]; congr 1; ring
            rw [mul_pow, sq_abs, hpow, mul_right_comm, ← Real.rpow_add_one hr_pos.ne']
          have hderiv_sq : (deriv (ψ k) r) ^ 2 ≤ ((4 * M + 1) / r) ^ 2 := by
            rw [← sq_abs (deriv (ψ k) r)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (hder.1.trans (div_le_div_of_nonneg_right (by linarith) hr_pos.le)) 2
          calc r ^ (δ + 1) * (deriv (ψ k) r) ^ 2 * g r ^ 2
              = (deriv (ψ k) r) ^ 2 * (r ^ (δ + 1) * g r ^ 2) := by ring
            _ ≤ ((4 * M + 1) / r) ^ 2 * (η ^ 2 * r) := by
                rw [hr_pow_eq]
                exact mul_le_mul hderiv_sq (mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hr_pos.le _) (abs_nonneg _))
                    hg_b 2) hr_pos.le) (mul_nonneg (sq_nonneg _) hr_pos.le) (sq_nonneg _)
            _ = ((4 * M + 1) * η) ^ 2 * r⁻¹ := by field_simp [hr_pos.ne']
            _ = ((4 * M + 1) * η) ^ 2 * ind2 r := by dsimp only [ind2]; rw [indicator_of_mem h2_ioc]
            _ ≤ ((4 * M + 1) * η) ^ 2 * (ind1 r + ind2 r) := by
                gcongr; exact le_add_of_nonneg_left
                  (indicator_nonneg (fun _ (ht : _ ∈ Ioc (1 / (k : ℝ)) (2 / (k : ℝ))) ↦
                    inv_nonneg.mpr (lt_trans (by positivity) ht.1).le) r)
        · rw [hder.2 h1 h2]; simp [hnn_rhs]
    have hind1_val : ∫ r in Ioi (0 : ℝ), ind1 r = Real.log 2 := by
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right
          (fun (_ : ℝ) (h : _ ∈ Ioc (1 / (k : ℝ)) (2 / (k : ℝ))) ↦ lt_trans (by positivity) h.1),
        ← intervalIntegral.integral_of_le (by gcongr; norm_num),
        integral_inv_of_pos (by positivity) (by positivity)]
      congr 1; field_simp [hk_pos.ne']
    have hind2_val : ∫ r in Ioi (0 : ℝ), ind2 r = Real.log 2 := by
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right
          (fun (_ : ℝ) (h : _ ∈ Ioc (k : ℝ) (2 * (k : ℝ))) ↦ lt_trans hk_pos h.1),
        ← intervalIntegral.integral_of_le (by linarith),
        integral_inv_of_pos hk_pos (by positivity)]
      congr 1; field_simp [hk_pos.ne']
    have hB_le : ∫ x : EuclideanSpace ℝ (Fin n), B k x ^ 2 ≤
        cn * (((4 * M + 1) * η) ^ 2 * (2 * Real.log 2)) := by
      rw [hB_rad]
      refine mul_le_mul_of_nonneg_left ?_ hcn_nn
      calc ∫ r in Ioi (0 : ℝ), r ^ (δ + 1) * (deriv (ψ k) r) ^ 2 * g r ^ 2
          ≤ ∫ r in Ioi (0 : ℝ), ((4 * M + 1) * η) ^ 2 * (ind1 r + ind2 r) :=
            integral_mono_ae hB_int_1d ((hind1_int.add hind2_int).const_mul _) h_ae_bound
        _ = ((4 * M + 1) * η) ^ 2 *
              ((∫ r in Ioi (0 : ℝ), ind1 r) + ∫ r in Ioi (0 : ℝ), ind2 r) := by
            rw [integral_const_mul, integral_add hind1_int hind2_int]
        _ = ((4 * M + 1) * η) ^ 2 * (2 * Real.log 2) := by rw [hind1_val, hind2_val]; ring
    have hB_nn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin n), B k x ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hB_nn]
    calc ∫ x : EuclideanSpace ℝ (Fin n), B k x ^ 2
        ≤ cn * ((4 * M + 1) ^ 2 * η ^ 2 * (2 * Real.log 2)) := by
          simpa [mul_pow, mul_assoc] using hB_le
      _ ≤ (cn + 1) * (4 * M + 1) ^ 2 * η ^ 2 * (2 * Real.log 2 + 1) := by
          have : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
          nlinarith [sq_nonneg (4 * M + 1), hη_pos.le]
      _ = ε / 2 := by
          rw [hη_sq]
          have : 0 < Real.log 2 := Real.log_pos one_lt_two
          field_simp
      _ < ε := half_lt_self hε
  have hGrad_eps : ∀ ε > 0, ∀ᶠ k in atTop,
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient (u k) x‖ ^ 2 ≤
        (1 + ε) * (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (-(2 * a)) * ‖gradient (fun y ↦ g ‖y‖) x‖ ^ 2) + ε := by
    intro ε hε
    have hB_ev := (Metric.tendsto_nhds.mp hB_tendsto) (ε / (1 + ε⁻¹)) (by positivity)
    filter_upwards [eventually_ge_atTop 1, hB_ev] with k hk hBk
    have hA_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ A k x ^ 2) := by
      refine hIntG_rad.mono' (AEStronglyMeasurable.pow ?_ 2) ?_
      · have hcont_A : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
            if x = 0 then 0 else ‖x‖ ^ (-a) * (ψ k ‖x‖ * deriv g ‖x‖)) := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * (k : ℝ)))
          · have hev0 : (fun z : EuclideanSpace ℝ (Fin n) ↦
                if z = 0 then 0 else ‖z‖ ^ (-a) * (ψ k ‖z‖ * deriv g ‖z‖)) =ᶠ[𝓝 x] 0 := by
              filter_upwards [isOpen_ball.mem_nhds hx] with z hz
              have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
              have hz_norm : ‖z‖ < 1 / (k : ℝ) :=
                lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (by gcongr; linarith)
              by_cases hz0 : z = 0
              · simp [hz0]
              · simp [hz0, hψ_zero_small hk hz_norm.le]
            exact continuousAt_const.congr hev0.symm
          · have hnx : 0 < ‖x‖ := by
              rw [mem_ball_zero_iff, not_lt] at hx
              have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
              linarith
            have hev_x : (fun z : EuclideanSpace ℝ (Fin n) ↦
                if z = 0 then 0 else ‖z‖ ^ (-a) * (ψ k ‖z‖ * deriv g ‖z‖)) =ᶠ[𝓝 x]
                fun z ↦ ‖z‖ ^ (-a) * (ψ k ‖z‖ * deriv g ‖z‖) := by
              filter_upwards [isOpen_compl_singleton.mem_nhds (norm_pos_iff.mp hnx)] with z hz
              rw [ite_eq_right (mem_compl_singleton_iff.mp hz)]
            refine ContinuousAt.congr ?_ hev_x.symm
            have hcd_dg : ContinuousAt (deriv g) ‖x‖ :=
              hcont_deriv.continuousAt (isOpen_Ioi.mem_nhds hnx)
            exact (continuous_norm.continuousAt.rpow_const (Or.inl hnx.ne')).mul
              (((hψ_cd k).continuous.continuousAt.comp continuous_norm.continuousAt).mul
                (hcd_dg.comp continuous_norm.continuousAt))
        exact hcont_A.aestronglyMeasurable
      · filter_upwards [h0_null] with x hx
        have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
        dsimp only [A]
        rw [Real.norm_of_nonneg (sq_nonneg _), ite_eq_right (mem_compl_singleton_iff.mp hx),
          mul_pow, mul_pow, ← Real.rpow_natCast (‖x‖ ^ (-a)) 2, ← Real.rpow_mul hnx.le,
          show (-a) * ((2 : ℕ) : ℝ) = -(2 * a) by push_cast; ring]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _)
          (sq_le_one_iff_abs_le_one _ |>.mpr (abs_le.mpr
            ⟨by linarith [(hψ_bounds k ‖x‖).1], (hψ_bounds k ‖x‖).2⟩)))
          (Real.rpow_nonneg hnx.le _)
    have hA_le : ∫ x : EuclideanSpace ℝ (Fin n), A k x ^ 2 ≤
        ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient (fun y ↦ g ‖y‖) x‖ ^ 2 := by
      refine integral_mono hA_int hIntG_eucl fun x ↦ ?_
      by_cases hx : x = 0
      · simpa [A, hx] using
          mul_nonneg (Real.rpow_nonneg (norm_nonneg (0 : EuclideanSpace ℝ (Fin n))) _)
            (sq_nonneg _)
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
        dsimp only [A]
        rw [ite_eq_right hx, (radial_comp_norm_gradient hg1 hx).2, sq_abs, mul_pow, mul_pow,
          ← Real.rpow_natCast (‖x‖ ^ (-a)) 2, ← Real.rpow_mul hnx.le,
          show (-a) * ((2 : ℕ) : ℝ) = -(2 * a) by push_cast; ring]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _)
          (sq_le_one_iff_abs_le_one _ |>.mpr (abs_le.mpr
            ⟨by linarith [(hψ_bounds k ‖x‖).1], (hψ_bounds k ‖x‖).2⟩)))
          (Real.rpow_nonneg hnx.le _)
    have hB_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ B k x ^ 2) := by
      have hcont_B : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ B k x ^ 2) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * (k : ℝ)))
        · have hev : (fun z : EuclideanSpace ℝ (Fin n) ↦ B k z ^ 2) =ᶠ[𝓝 x] 0 := by
            filter_upwards [isOpen_ball.mem_nhds hx] with z hz
            by_cases hz0 : z = 0
            · simp [B, hz0]
            · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
              have hk1_le : 1 / (k : ℝ) ≤ (k : ℝ) :=
                ((div_le_one hk_pos).mpr (by exact_mod_cast hk)).trans (by exact_mod_cast hk)
              have hz_norm : ‖z‖ < 1 / (k : ℝ) :=
                lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (by gcongr; linarith)
              have hder0 := (hderiv_ψ_bound hk (norm_pos_iff.mpr hz0)).2
                (fun h ↦ h.1.not_gt hz_norm)
                (fun h ↦ (hz_norm.trans_le hk1_le).not_ge h.1)
              simp [B, hz0, hder0]
          exact continuousAt_const.congr hev.symm
        · have hnx : 0 < ‖x‖ := by
            rw [mem_ball_zero_iff, not_lt] at hx
            have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
            linarith
          have hev : (fun z : EuclideanSpace ℝ (Fin n) ↦ B k z ^ 2) =ᶠ[𝓝 x]
              fun z ↦ (‖z‖ ^ (-a) * (deriv (ψ k) ‖z‖ * g ‖z‖)) ^ 2 := by
            filter_upwards [isOpen_compl_singleton.mem_nhds (norm_pos_iff.mp hnx)] with z hz
            dsimp only [B]; rw [ite_eq_right (mem_compl_singleton_iff.mp hz)]
          refine ContinuousAt.congr ?_ hev.symm
          exact (((continuous_norm.continuousAt.rpow_const (Or.inl hnx.ne')).mul
            (((hψ_cd k).continuous_deriv le_rfl).continuousAt.comp
              continuous_norm.continuousAt |>.mul
              ((hg1.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hnx)).comp
                continuous_norm.continuousAt)))).pow 2
      have hsupp_B : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ B k x ^ 2) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * (k : ℝ)))
          fun x hx ↦ ?_
        rw [mem_closedBall_zero_iff]; by_contra! hgt
        by_cases hx0 : x = 0
        · exact hx (by simp [B, hx0])
        · have hder0 := (hderiv_ψ_bound hk (norm_pos_iff.mpr hx0)).2
            (fun h ↦ hgt.not_ge (h.2.trans (by
              have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              rw [div_le_iff₀ hk_pos]; nlinarith)))
            (fun h ↦ hgt.not_ge h.2)
          exact hx (by simp [B, hx0, hder0])
      exact hcont_B.integrable_of_hasCompactSupport hsupp_B
    have hu_grad_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖x‖ ^ (-(2 * a)) * ‖gradient (u k) x‖ ^ 2) := by
      have hadm := hu_adm hk
      have hcont_g : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖x‖ ^ (-(2 * a)) * ‖gradient (u k) x‖ ^ 2) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / (2 * (k : ℝ)))
        · have hev : (fun z : EuclideanSpace ℝ (Fin n) ↦
              ‖z‖ ^ (-(2 * a)) * ‖gradient (u k) z‖ ^ 2) =ᶠ[𝓝 x] 0 := by
            filter_upwards [isOpen_ball.mem_nhds hx] with z hz
            have hev_u : u k =ᶠ[𝓝 z] 0 := by
              filter_upwards [isOpen_ball.mem_nhds hz] with w hw
              have hw1 : ‖w‖ < 1 / (k : ℝ) :=
                lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (by gcongr; linarith)
              simp [u, hψ_zero_small hk hw1.le]
            have hgrad0 : gradient (u k) z = 0 := by
              rw [gradient, ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev_u).fderiv,
                map_zero]
            simp [hgrad0]
          exact continuousAt_const.congr hev.symm
        · have hnx : 0 < ‖x‖ := by
            rw [mem_ball_zero_iff, not_lt] at hx
            have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
            linarith
          exact (continuous_norm.continuousAt.rpow_const (Or.inl hnx.ne')).mul
            ((hadm.1.continuous_gradient one_ne_zero).continuousAt.norm.pow 2)
      have hsupp_g : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖x‖ ^ (-(2 * a)) * ‖gradient (u k) x‖ ^ 2) := by
        refine HasCompactSupport.mono hadm.2.1.gradient fun x hx ↦ ?_
        contrapose hx; rw [Function.notMem_support] at hx ⊢; simp [hx]
      exact hcont_g.integrable_of_hasCompactSupport hsupp_g
    have hpt_grad : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
        ‖x‖ ^ (-(2 * a)) * ‖gradient (u k) x‖ ^ 2 ≤
          (1 + ε) * A k x ^ 2 + (1 + ε⁻¹) * B k x ^ 2 := by
      filter_upwards [h0_null] with x hx
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hd_ψ : HasDerivAt (ψ k) (deriv (ψ k) ‖x‖) ‖x‖ :=
        ((hψ_cd k).differentiable one_ne_zero _).hasDerivAt
      have hd_g : HasDerivAt g (deriv g ‖x‖) ‖x‖ :=
        ((hg1.contDiffAt (isOpen_Ioi.mem_nhds hnx)).differentiableAt one_ne_zero).hasDerivAt
      have hfd := TauCeti.PDE.hasFDerivAt_comp_norm hx (hd_ψ.mul hd_g)
      have hgrad_u : gradient (u k) x =
          ((deriv (ψ k) ‖x‖ * g ‖x‖ + ψ k ‖x‖ * deriv g ‖x‖) / ‖x‖) • x :=
        (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
      have hnorm_u : ‖gradient (u k) x‖ =
          |ψ k ‖x‖ * deriv g ‖x‖ + deriv (ψ k) ‖x‖ * g ‖x‖| := by
        rw [hgrad_u, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hnx,
          div_mul_cancel₀ _ hnx.ne', add_comm]
      have h_eq : ‖x‖ ^ (-(2 * a)) * ‖gradient (u k) x‖ ^ 2 = (A k x + B k x) ^ 2 := by
        rw [hnorm_u, sq_abs]
        dsimp only [A, B]
        rw [ite_eq_right (mem_compl_singleton_iff.mp hx),
          ite_eq_right (mem_compl_singleton_iff.mp hx)]
        have hp2 : (‖x‖ ^ (-a)) ^ 2 = ‖x‖ ^ (-(2 * a)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnx.le]; congr 1; ring
        rw [← mul_add, mul_pow, hp2]
      rw [h_eq]
      have h2ab : 2 * A k x * B k x ≤ ε * A k x ^ 2 + ε⁻¹ * B k x ^ 2 := by
        have := sq_nonneg (ε * A k x - B k x)
        rw [← mul_le_mul_iff_right₀ hε]
        field_simp [hε.ne']
        nlinarith
      linarith [show (A k x + B k x) ^ 2 = A k x ^ 2 + 2 * A k x * B k x + B k x ^ 2 by ring]
    have hint_le := integral_mono_ae hu_grad_int
      ((hA_int.const_mul (1 + ε)).add (hB_int.const_mul (1 + ε⁻¹))) hpt_grad
    simp only [Pi.add_apply] at hint_le
    rw [integral_add (hA_int.const_mul _) (hB_int.const_mul _),
      integral_const_mul, integral_const_mul] at hint_le
    have hB_nn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin n), B k x ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hBk_lt : ∫ x : EuclideanSpace ℝ (Fin n), B k x ^ 2 < ε / (1 + ε⁻¹) := by
      have := Real.dist_eq (∫ x : EuclideanSpace ℝ (Fin n), B k x ^ 2) 0 ▸ hBk
      simpa [abs_of_nonneg hB_nn] using this
    have hB_term : (1 + ε⁻¹) * ∫ x : EuclideanSpace ℝ (Fin n), B k x ^ 2 ≤ ε := by
      have h1 : 0 < 1 + ε⁻¹ := by positivity
      calc (1 + ε⁻¹) * ∫ x : EuclideanSpace ℝ (Fin n), B k x ^ 2
          ≤ (1 + ε⁻¹) * (ε / (1 + ε⁻¹)) := mul_le_mul_of_nonneg_left hBk_lt.le h1.le
        _ = ε := mul_div_cancel₀ _ h1.ne'
    calc ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient (u k) x‖ ^ 2
        ≤ (1 + ε) * (∫ x : EuclideanSpace ℝ (Fin n), A k x ^ 2) +
            (1 + ε⁻¹) * ∫ x : EuclideanSpace ℝ (Fin n), B k x ^ 2 := hint_le
      _ ≤ (1 + ε) * (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (-(2 * a)) * ‖gradient (fun y ↦ g ‖y‖) x‖ ^ 2) + ε :=
          add_le_add (mul_le_mul_of_nonneg_left hA_le (by positivity)) hB_term
  have hLHS_tendsto : Tendsto (fun k : ℕ ↦
      C * (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u k x|) ^ p) ^ q) atTop
      (𝓝 (C * (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |g ‖x‖|) ^ p) ^ q)) := by
    refine tendsto_const_nhds.mul (Tendsto.rpow_const hLp_tendsto (Or.inr hq_pos.le))
  have h_eps_all : ∀ ε > 0,
      C * (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |g ‖x‖|) ^ p) ^ q ≤
        (1 + ε) * (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (-(2 * a)) * ‖gradient (fun y ↦ g ‖y‖) x‖ ^ 2) + ε := by
    intro ε hε
    have h_ev : ∀ᶠ k in atTop,
        C * (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u k x|) ^ p) ^ q ≤
          (1 + ε) * (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (-(2 * a)) * ‖gradient (fun y ↦ g ‖y‖) x‖ ^ 2) + ε := by
      filter_upwards [eventually_ge_atTop 1, hGrad_eps ε hε] with k hk hgk
      have hadm := hu_adm hk
      exact (hIneq (u k) hadm.1 hadm.2.1 hadm.2.2).trans hgk
    exact le_of_tendsto_of_tendsto hLHS_tendsto tendsto_const_nhds h_ev
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set E := ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient (fun y ↦ g ‖y‖) x‖ ^ 2
  have : 0 ≤ E := integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  set η : ℝ := min (ε / 2) (ε / (2 * (E + 1)))
  have hη : 0 < η := lt_min (half_pos hε) (div_pos hε (by positivity))
  have h1 := h_eps_all η hη
  have h_bound : (1 + η) * E + η < E + ε := by
    have hη1 : η ≤ ε / 2 := min_le_left _ _
    have hη2 : η * (E + 1) ≤ ε / 2 := by
      rw [← le_div_iff₀ (by positivity), div_div]
      exact min_le_right _ _
    nlinarith
  exact h1.trans_lt h_bound

end PaperLib.Analysis.Sobolev

end
