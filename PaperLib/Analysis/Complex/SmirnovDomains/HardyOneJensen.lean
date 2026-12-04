/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SmirnovDomains.DiscMoebius
public import PaperLib.Analysis.Complex.SmirnovDomains.Class
import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneBoundary
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Hardy Space $H^1(\mathbb{D})$ Jensen Boundary Inequality, Möbius Pullback, and Cauchy Moments

This module develops three reusable $H^1(\mathbb{D})$ boundary-value tools unconditionally under
standard Lean axioms:

1. **Poisson–Cauchy moment theorem**
   (`PaperLib.SmirnovDomains.poissonIntegral_eq_cauchy_and_differentiableOn`,
   `PaperLib.SmirnovDomains.poissonIntegral_hardyOne_bound`): if $h \in L^1([0, 2\pi])$ has
   vanishing positive trigonometric moments $\int_0^{2\pi} e^{i(k+1)\theta} h(\theta)\,d\theta = 0$
   for all $k \in \mathbb{N}$, then its Poisson integral equals its Cauchy integral, is holomorphic
   on $\mathbb{D}$, and belongs to $H^1(\mathbb{D})$.
2. **Möbius invariance of $H^1(\mathbb{D})$**
   (`PaperLib.SmirnovDomains.poissonKernel_unitDiscMoebiusPos_mul`,
   `PaperLib.SmirnovDomains.moebius_pullback_hardyOne_bound`): the Poisson kernel composition law
   along positive-sign disc Möbius maps $m_w$ implies $F \circ m_w \in H^1(\mathbb{D})$ whenever
   $F \in H^1(\mathbb{D})$ and $w \in \mathbb{D}$.
3. **Jensen boundary log-norm inequality**
   (`PaperLib.SmirnovDomains.jensen_log_norm_le_circle_integral`): for every $g \in H^1(\mathbb{D})$
   with $g(0) \ne 0$, $\log \|g^*\| \in L^1([0, 2\pi])$ and
   $\log \|g(0)\| \le \frac{1}{2\pi} \int_0^{2\pi} \log \|g^*(e^{it})\|\,dt$.

## Main results

* `PaperLib.SmirnovDomains.poissonIntegral_eq_cauchy_and_differentiableOn`
* `PaperLib.SmirnovDomains.poissonIntegral_hardyOne_bound`
* `PaperLib.SmirnovDomains.poissonKernel_unitDiscMoebiusPos_mul`
* `PaperLib.SmirnovDomains.moebius_pullback_hardyOne_bound`
* `PaperLib.SmirnovDomains.jensen_log_norm_le_circle_integral`

## References

* P. L. Duren, *Theory of $H^p$ Spaces*, Academic Press (1970), Ch. 2.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987), Ch. 15 & 17.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

private lemma unitCircleCurve_pow_jd (n : ℕ) (θ : ℝ) :
    unitCircleCurve θ ^ n = unitCircleCurve ((n : ℝ) * θ) := by
  rw [unitCircleCurve_apply, unitCircleCurve_apply, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma periodic_unitDiscRadialLimit_jd (g : ℂ → ℂ) :
    Function.Periodic (unitDiscRadialLimit g) (2 * Real.pi) := fun θ ↦ by
  simp only [unitDiscRadialLimit_def]
  congr 1
  funext r
  rw [scaledCircleCurve_apply, scaledCircleCurve_apply, ← unitCircleCurve_apply,
    ← unitCircleCurve_apply]
  congr 1
  rw [unitCircleCurve_apply, unitCircleCurve_apply]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma abs_posLog_sub_posLog_le_jd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.posLog a - Real.posLog b| ≤ |a - b| := by
  rw [Real.posLog_eq_log_max_one ha, Real.posLog_eq_log_max_one hb]
  have hlog_le : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v → Real.log v - Real.log u ≤ v - u :=
    fun {u v} hu huv ↦ by
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hdiv : 0 < v / u := div_pos (lt_of_lt_of_le hu0 huv) hu0
    rw [← Real.log_div (lt_of_lt_of_le hu0 huv).ne' hu0.ne']
    calc Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos hdiv
      _ = (v - u) / u := by field_simp [hu0.ne']
      _ ≤ v - u := div_le_self (sub_nonneg.mpr huv) hu
  rcases le_total (max 1 a) (max 1 b) with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) hle))]
    exact (hlog_le (le_max_left 1 a) hle).trans (by
      rcases le_total a 1 with ha1 | ha1 <;> rcases le_total b 1 with hb1 | hb1 <;>
        simp [ha1, hb1] at hle ⊢ <;> cases abs_cases (a - b) <;> linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) hle))]
    exact (hlog_le (le_max_left 1 b) hle).trans (by
      rcases le_total a 1 with ha1 | ha1 <;> rcases le_total b 1 with hb1 | hb1 <;>
        simp [ha1, hb1] at hle ⊢ <;> cases abs_cases (a - b) <;> linarith)

/-! ### 1. Poisson–Cauchy Moment Identity and Tonelli $H^1$ Bound -/

section PoissonCauchy

private lemma poissonKernel_eq_cauchy_add_series {w : ℂ} (hw : w ∈ unitDisc) (θ : ℝ) :
    (poissonKernel w θ : ℂ) =
      unitCircleCurve θ / (unitCircleCurve θ - w) +
        (starRingEnd ℂ w * unitCircleCurve θ) / (1 - starRingEnd ℂ w * unitCircleCurve θ) := by
  set ζ : ℂ := unitCircleCurve θ
  have hζ_norm : ‖ζ‖ = 1 := norm_unitCircleCurve θ
  have hw_lt : ‖w‖ < 1 := mem_unitDisc_iff.mp hw
  have hsub_ne : ζ - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hn := congrArg norm h
    rw [hζ_norm] at hn
    linarith
  have hden_ne : 1 - starRingEnd ℂ w * ζ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hn := congrArg norm h
    rw [norm_one, norm_mul, Complex.norm_conj, hζ_norm, mul_one] at hn
    linarith
  have hζ_conj : ζ * starRingEnd ℂ ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm, one_pow, Complex.ofReal_one]
  have hw_conj : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hnsq_sub : ((‖ζ - w‖ ^ 2 : ℝ) : ℂ) = (ζ - w) * (starRingEnd ℂ ζ - starRingEnd ℂ w) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj (ζ - w), map_sub]
  have hconj_ne : starRingEnd ℂ ζ - starRingEnd ℂ w ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero (starRingEnd ℂ)).mpr hsub_ne
  rw [poissonKernel_def, ← unitCircleCurve_apply]
  change (((1 - ‖w‖ ^ 2 : ℝ) / ‖ζ - w‖ ^ 2 : ℝ) : ℂ) = _
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, hnsq_sub, ← hw_conj,
    div_add_div _ _ hsub_ne hden_ne, div_eq_div_iff (mul_ne_zero hsub_ne hconj_ne)
      (mul_ne_zero hsub_ne hden_ne)]
  calc (1 - w * starRingEnd ℂ w) * ((ζ - w) * (1 - starRingEnd ℂ w * ζ))
      = (1 - w * starRingEnd ℂ w) * (ζ * (ζ - w) * starRingEnd ℂ ζ) *
          (1 - starRingEnd ℂ w * ζ) := by
        calc (1 - w * starRingEnd ℂ w) * ((ζ - w) * (1 - starRingEnd ℂ w * ζ))
            = (1 - w * starRingEnd ℂ w) * (1 * (ζ - w)) * (1 - starRingEnd ℂ w * ζ) := by ring
          _ = (1 - w * starRingEnd ℂ w) * ((ζ * starRingEnd ℂ ζ) * (ζ - w)) *
                (1 - starRingEnd ℂ w * ζ) := by rw [hζ_conj]
          _ = (1 - w * starRingEnd ℂ w) * (ζ * (ζ - w) * starRingEnd ℂ ζ) *
                (1 - starRingEnd ℂ w * ζ) := by ring
    _ = (1 - w * starRingEnd ℂ w) * ζ * (ζ - w) *
          (starRingEnd ℂ ζ - starRingEnd ℂ w * (ζ * starRingEnd ℂ ζ)) := by ring
    _ = (1 - w * starRingEnd ℂ w) * ζ * ((ζ - w) * (starRingEnd ℂ ζ - starRingEnd ℂ w)) := by
        rw [hζ_conj, mul_one]; ring
    _ = (ζ * (1 - starRingEnd ℂ w * ζ) + (ζ - w) * (starRingEnd ℂ w * ζ)) *
          ((ζ - w) * (starRingEnd ℂ ζ - starRingEnd ℂ w)) := by ring

private lemma integral_series_tail_mul_eq_zero {w : ℂ} (hw : w ∈ unitDisc) {h : ℝ → ℂ}
    (hh_int : IntervalIntegrable h volume 0 (2 * Real.pi))
    (hh_mom : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      unitCircleCurve (((k + 1 : ℕ) : ℝ) * θ) * h θ = 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((starRingEnd ℂ w * unitCircleCurve θ) / (1 - starRingEnd ℂ w * unitCircleCurve θ)) *
        h θ = 0 := by
  have hw_lt : ‖w‖ < 1 := mem_unitDisc_iff.mp hw
  have huc_cont : Continuous unitCircleCurve :=
    LipschitzWith.continuous lipschitzWith_unitCircleCurve
  have hden_ne : ∀ θ : ℝ, 1 - starRingEnd ℂ w * unitCircleCurve θ ≠ 0 := fun θ ↦
    sub_ne_zero.mpr fun h0 ↦ by
      have hn := congrArg norm h0
      rw [norm_one, norm_mul, Complex.norm_conj, norm_unitCircleCurve, mul_one] at hn
      linarith
  have hgeom : ∀ (N : ℕ) (θ : ℝ),
      (starRingEnd ℂ w * unitCircleCurve θ) / (1 - starRingEnd ℂ w * unitCircleCurve θ) -
        ∑ k ∈ Finset.range N, (starRingEnd ℂ w * unitCircleCurve θ) ^ (k + 1) =
      (starRingEnd ℂ w * unitCircleCurve θ) ^ (N + 1) /
        (1 - starRingEnd ℂ w * unitCircleCurve θ) := fun N θ ↦ by
    set q : ℂ := starRingEnd ℂ w * unitCircleCurve θ
    have hq_ne : 1 - q ≠ 0 := hden_ne θ
    have hsum : (∑ k ∈ Finset.range N, q ^ (k + 1)) * (1 - q) = q - q ^ (N + 1) := by
      rw [Finset.sum_mul]
      have htel : ∀ k ∈ Finset.range N, q ^ (k + 1) * (1 - q) = q ^ (k + 1) - q ^ (k + 2) :=
        fun k _ ↦ by ring
      rw [Finset.sum_congr rfl htel, Finset.sum_range_sub' (fun k ↦ q ^ (k + 1)) N]
      simp [pow_succ']
    field_simp [hq_ne]
    linear_combination -hsum
  have hpart_zero : ∀ N : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ k ∈ Finset.range N, (starRingEnd ℂ w * unitCircleCurve θ) ^ (k + 1)) * h θ = 0 := by
    intro N
    have hsum_eq : (fun θ ↦
        (∑ k ∈ Finset.range N, (starRingEnd ℂ w * unitCircleCurve θ) ^ (k + 1)) * h θ) =
        fun θ ↦ ∑ k ∈ Finset.range N,
          (starRingEnd ℂ w) ^ (k + 1) *
            (unitCircleCurve (((k + 1 : ℕ) : ℝ) * θ) * h θ) := by
      ext θ
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, unitCircleCurve_pow_jd]
      ring
    rw [hsum_eq, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      MeasureTheory.integral_finsetSum]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_const_mul, hh_mom k, mul_zero]
    · intro k _
      have hk_cont : Continuous (fun θ : ℝ ↦
          (starRingEnd ℂ w) ^ (k + 1) * unitCircleCurve (((k + 1 : ℕ) : ℝ) * θ)) :=
        continuous_const.mul (huc_cont.comp (continuous_const.mul continuous_id))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
        (by simpa only [mul_assoc] using hh_int.continuousOn_mul hk_cont.continuousOn)
  have hker_cont : Continuous (fun θ : ℝ ↦
      (starRingEnd ℂ w * unitCircleCurve θ) / (1 - starRingEnd ℂ w * unitCircleCurve θ)) :=
    (continuous_const.mul huc_cont).div (continuous_const.sub (continuous_const.mul huc_cont))
      hden_ne
  have hint_main : IntervalIntegrable (fun θ ↦
      ((starRingEnd ℂ w * unitCircleCurve θ) / (1 - starRingEnd ℂ w * unitCircleCurve θ)) * h θ)
      volume 0 (2 * Real.pi) :=
    hh_int.continuousOn_mul hker_cont.continuousOn
  have hbound : ∀ N : ℕ,
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((starRingEnd ℂ w * unitCircleCurve θ) / (1 - starRingEnd ℂ w * unitCircleCurve θ)) *
          h θ‖ ≤
      (‖w‖ ^ (N + 1) / (1 - ‖w‖)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h θ‖ := fun N ↦ by
    have hpart_cont : Continuous (fun θ : ℝ ↦
        ∑ k ∈ Finset.range N, (starRingEnd ℂ w * unitCircleCurve θ) ^ (k + 1)) :=
      continuous_finsetSum _ fun k _ ↦ (continuous_const.mul huc_cont).pow (k + 1)
    have hint_part : IntervalIntegrable (fun θ ↦
        (∑ k ∈ Finset.range N, (starRingEnd ℂ w * unitCircleCurve θ) ^ (k + 1)) * h θ)
        volume 0 (2 * Real.pi) :=
      hh_int.continuousOn_mul hpart_cont.continuousOn
    have hsub := intervalIntegral.integral_sub hint_main hint_part
    rw [hpart_zero N, sub_zero] at hsub
    rw [← hsub]
    have hpt : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
        ‖((starRingEnd ℂ w * unitCircleCurve θ) / (1 - starRingEnd ℂ w * unitCircleCurve θ) -
          ∑ k ∈ Finset.range N, (starRingEnd ℂ w * unitCircleCurve θ) ^ (k + 1)) * h θ‖ ≤
        (‖w‖ ^ (N + 1) / (1 - ‖w‖)) * ‖h θ‖ := fun θ _ ↦ by
      rw [hgeom N θ, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_conj,
        norm_unitCircleCurve, mul_one]
      have hden_ge : 1 - ‖w‖ ≤ ‖1 - starRingEnd ℂ w * unitCircleCurve θ‖ := by
        have htr := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w * unitCircleCurve θ)
        rw [norm_one, norm_mul, Complex.norm_conj, norm_unitCircleCurve, mul_one] at htr
        linarith
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hw_lt) hden_ge) (norm_nonneg _)
    have h_eq : (fun θ ↦
        ((starRingEnd ℂ w * unitCircleCurve θ) / (1 - starRingEnd ℂ w * unitCircleCurve θ)) * h θ -
        (∑ k ∈ Finset.range N, (starRingEnd ℂ w * unitCircleCurve θ) ^ (k + 1)) * h θ) =
        fun θ ↦
          ((starRingEnd ℂ w * unitCircleCurve θ) / (1 - starRingEnd ℂ w * unitCircleCurve θ) -
            ∑ k ∈ Finset.range N, (starRingEnd ℂ w * unitCircleCurve θ) ^ (k + 1)) * h θ := by
      ext θ; ring
    rw [h_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Eventually.of_forall hpt) (hh_int.norm.const_mul _)).trans_eq ?_
    exact intervalIntegral.integral_const_mul _ _
  have htend : Tendsto (fun N : ℕ ↦
      (‖w‖ ^ (N + 1) / (1 - ‖w‖)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h θ‖) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ ‖w‖ ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw_lt).comp (tendsto_add_atTop_nat 1)
    simpa using ((hpow.div_const (1 - ‖w‖)).mul tendsto_const_nhds)
  exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall hbound)) (norm_nonneg _))

/-- If $h \in L^1([0, 2\pi])$ has vanishing positive trigonometric moments
$\int_0^{2\pi} e^{i(k+1)\theta} h(\theta)\,d\theta = 0$ for all $k \in \mathbb{N}$, then its
Poisson integral agrees on $\mathbb{D}$ with its Cauchy integral and is holomorphic on $\mathbb{D}$.
-/
theorem poissonIntegral_eq_cauchy_and_differentiableOn
    {h : ℝ → ℂ} (hh_int : IntervalIntegrable h volume 0 (2 * Real.pi))
    (hh_mom : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      unitCircleCurve (((k + 1 : ℕ) : ℝ) * θ) * h θ = 0) :
    let H : ℂ → ℂ := fun w ↦
      ((2 * Real.pi)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ • h θ
    (∀ w ∈ unitDisc, H w = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (unitCircleCurve θ / (unitCircleCurve θ - w)) * h θ) ∧
    DifferentiableOn ℂ H unitDisc := by
  intro H
  have huc_cont : Continuous unitCircleCurve :=
    LipschitzWith.continuous lipschitzWith_unitCircleCurve
  have heq : ∀ w ∈ unitDisc, H w = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (unitCircleCurve θ / (unitCircleCurve θ - w)) * h θ := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := mem_unitDisc_iff.mp hw
    have hden1 : Continuous (fun θ : ℝ ↦ unitCircleCurve θ / (unitCircleCurve θ - w)) :=
      huc_cont.div (huc_cont.sub continuous_const) fun θ ↦ sub_ne_zero.mpr fun h0 ↦ by
        have hn := congrArg norm h0; rw [norm_unitCircleCurve] at hn; linarith
    have hden2 : Continuous (fun θ : ℝ ↦
        (starRingEnd ℂ w * unitCircleCurve θ) / (1 - starRingEnd ℂ w * unitCircleCurve θ)) :=
      (continuous_const.mul huc_cont).div (continuous_const.sub (continuous_const.mul huc_cont))
        fun θ ↦ sub_ne_zero.mpr fun h0 ↦ by
          have hn := congrArg norm h0
          rw [norm_one, norm_mul, Complex.norm_conj, norm_unitCircleCurve, mul_one] at hn
          linarith
    have hint1 : IntervalIntegrable
        (fun θ ↦ (unitCircleCurve θ / (unitCircleCurve θ - w)) * h θ) volume 0 (2 * Real.pi) :=
      hh_int.continuousOn_mul hden1.continuousOn
    have hint2 : IntervalIntegrable (fun θ ↦
        ((starRingEnd ℂ w * unitCircleCurve θ) /
          (1 - starRingEnd ℂ w * unitCircleCurve θ)) * h θ) volume 0 (2 * Real.pi) :=
      hh_int.continuousOn_mul hden2.continuousOn
    have hsplit : (fun θ ↦ poissonKernel w θ • h θ) =
        (fun θ ↦ (unitCircleCurve θ / (unitCircleCurve θ - w)) * h θ +
          ((starRingEnd ℂ w * unitCircleCurve θ) /
            (1 - starRingEnd ℂ w * unitCircleCurve θ)) * h θ) := by
      ext θ
      rw [Complex.real_smul, poissonKernel_eq_cauchy_add_series hw θ, add_mul]
    dsimp only [H]
    rw [hsplit, intervalIntegral.integral_add hint1 hint2,
      integral_series_tail_mul_eq_zero hw hh_int hh_mom, add_zero]
  refine ⟨heq, ?_⟩
  let C_h : ℂ → ℂ := fun w ↦ ((2 * Real.pi)⁻¹ : ℂ) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (unitCircleCurve θ / (unitCircleCurve θ - w)) * h θ
  have hC_diff : DifferentiableOn ℂ C_h unitDisc := by
    intro w₀ hw₀
    have hw₀_lt : ‖w₀‖ < 1 := mem_unitDisc_iff.mp hw₀
    set δ : ℝ := (1 - ‖w₀‖) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hs_mem : ball w₀ δ ∈ 𝓝 w₀ := ball_mem_nhds w₀ hδ_pos
    let F_ker : ℂ → ℝ → ℂ := fun w θ ↦ (unitCircleCurve θ / (unitCircleCurve θ - w)) * h θ
    let F_ker' : ℂ → ℝ → ℂ := fun w θ ↦ (unitCircleCurve θ / (unitCircleCurve θ - w) ^ 2) * h θ
    have h_dist_ge : ∀ w ∈ ball w₀ δ, ∀ θ : ℝ, δ ≤ ‖unitCircleCurve θ - w‖ := fun w hw θ ↦ by
      have hw_lt : ‖w‖ < 1 - δ := by
        have := mem_ball_iff_norm.mp hw
        calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
          _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ < δ + ‖w₀‖ := by linarith
          _ = 1 - δ := by dsimp [δ]; ring
      have htr : ‖unitCircleCurve θ‖ - ‖w‖ ≤ ‖unitCircleCurve θ - w‖ :=
        norm_sub_norm_le (unitCircleCurve θ) w
      rw [norm_unitCircleCurve] at htr
      linarith
    have h_meas : ∀ w ∈ ball w₀ δ,
        AEStronglyMeasurable (F_ker w) (volume.restrict (Ι 0 (2 * Real.pi))) := fun w hw ↦ by
      have hcont : Continuous (fun θ : ℝ ↦ unitCircleCurve θ / (unitCircleCurve θ - w)) :=
        huc_cont.div (huc_cont.sub continuous_const) fun θ ↦
          norm_pos_iff.mp (hδ_pos.trans_le (h_dist_ge w hw θ))
      exact (intervalIntegrable_iff.mp
        (hh_int.continuousOn_mul hcont.continuousOn)).aestronglyMeasurable
    have hF_meas : ∀ᶠ w in 𝓝 w₀,
        AEStronglyMeasurable (F_ker w) (volume.restrict (Ι 0 (2 * Real.pi))) :=
      Filter.Eventually.mono hs_mem h_meas
    have hF_int : IntervalIntegrable (F_ker w₀) volume 0 (2 * Real.pi) := by
      have hcont : Continuous (fun θ : ℝ ↦ unitCircleCurve θ / (unitCircleCurve θ - w₀)) :=
        huc_cont.div (huc_cont.sub continuous_const) fun θ ↦
          norm_pos_iff.mp (hδ_pos.trans_le (h_dist_ge w₀ (mem_ball_self hδ_pos) θ))
      exact hh_int.continuousOn_mul hcont.continuousOn
    have hF'_meas : AEStronglyMeasurable (F_ker' w₀) (volume.restrict (Ι 0 (2 * Real.pi))) := by
      have hcont : Continuous (fun θ : ℝ ↦ unitCircleCurve θ / (unitCircleCurve θ - w₀) ^ 2) :=
        huc_cont.div ((huc_cont.sub continuous_const).pow 2) fun θ ↦
          pow_ne_zero 2 (norm_pos_iff.mp (hδ_pos.trans_le (h_dist_ge w₀ (mem_ball_self hδ_pos) θ)))
      exact (intervalIntegrable_iff.mp
        (hh_int.continuousOn_mul hcont.continuousOn)).aestronglyMeasurable
    have hbound : ∀ᵐ θ ∂volume, θ ∈ Ι 0 (2 * Real.pi) → ∀ w ∈ ball w₀ δ,
        ‖F_ker' w θ‖ ≤ δ⁻¹ ^ 2 * ‖h θ‖ :=
      Eventually.of_forall fun θ _ w hw ↦ by
        dsimp only [F_ker']
        rw [norm_mul, norm_div, norm_unitCircleCurve, norm_pow, one_div, ← inv_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ_pos (h_dist_ge w hw θ)) 2)
          (norm_nonneg _)
    have hdiff : ∀ᵐ θ ∂volume, θ ∈ Ι 0 (2 * Real.pi) → ∀ w ∈ ball w₀ δ,
        HasDerivAt (fun x ↦ F_ker x θ) (F_ker' w θ) w :=
      Eventually.of_forall fun θ _ w hw ↦ by
        have hsub_d : HasDerivAt (fun x : ℂ ↦ unitCircleCurve θ - x) (-1) w := by
          simpa using (hasDerivAt_const w (unitCircleCurve θ)).fun_sub (hasDerivAt_id w)
        have hne : unitCircleCurve θ - w ≠ 0 :=
          norm_pos_iff.mp (hδ_pos.trans_le (h_dist_ge w hw θ))
        have hinv := hsub_d.inv hne
        have h1 : HasDerivAt (fun x : ℂ ↦ unitCircleCurve θ / (unitCircleCurve θ - x))
            (unitCircleCurve θ / (unitCircleCurve θ - w) ^ 2) w := by
          simp_rw [div_eq_mul_inv]
          simpa [neg_neg, mul_div_assoc'] using hinv.const_mul (unitCircleCurve θ)
        simpa only [F_ker, F_ker'] using h1.mul_const (h θ)
    have h_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas
      hF_int hF'_meas hbound (hh_int.norm.const_mul _) hdiff
    exact (h_deriv.2.const_mul ((2 * Real.pi)⁻¹ : ℂ)).differentiableAt.differentiableWithinAt
  exact hC_diff.congr (fun w hw ↦ heq w hw)

private lemma intervalIntegral_norm_le_of_le_poissonIntegral {H : ℂ → ℂ} {u : ℝ → ℝ}
    (hH_diff : DifferentiableOn ℂ H unitDisc)
    (hu_nn : ∀ θ : ℝ, 0 ≤ u θ)
    (hu_int : IntervalIntegrable u volume 0 (2 * Real.pi))
    (hpt : ∀ z ∈ unitDisc,
      ‖H z‖ ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel z θ * u θ) :
    ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖H (scaledCircleCurve r t)‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ := by
  intro r hr
  have hsc_mem : ∀ t : ℝ, scaledCircleCurve r t ∈ unitDisc :=
    fun t ↦ scaledCircleCurve_mem_unitDisc hr.1.le hr.2 t
  have hsc_cont : Continuous (scaledCircleCurve r) :=
    scaledCircleCurve_eq_circleMap r ▸ continuous_circleMap 0 r
  have hH_int : IntervalIntegrable (fun t ↦ ‖H (scaledCircleCurve r t)‖) volume 0 (2 * Real.pi) :=
    ((hH_diff.continuousOn.comp_continuous hsc_cont hsc_mem).norm).intervalIntegrable _ _
  have huc_cont : Continuous unitCircleCurve :=
    LipschitzWith.continuous lipschitzWith_unitCircleCurve
  have hpk_cont : Continuous (fun p : ℝ × ℝ ↦
      poissonKernel (scaledCircleCurve r p.1) p.2) := by
    have h_eq : (fun p : ℝ × ℝ ↦ poissonKernel (scaledCircleCurve r p.1) p.2) =
        fun p : ℝ × ℝ ↦
          (1 - ‖scaledCircleCurve r p.1‖ ^ 2) /
            ‖unitCircleCurve p.2 - scaledCircleCurve r p.1‖ ^ 2 := by
      ext ⟨t, θ⟩; rw [poissonKernel_def, unitCircleCurve_apply]
    rw [h_eq]
    refine (continuous_const.sub ((hsc_cont.comp continuous_fst).norm.pow 2)).div
      (((huc_cont.comp continuous_snd).sub (hsc_cont.comp continuous_fst)).norm.pow 2)
      fun ⟨t, θ⟩ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h0 ↦ by
        have hn := congrArg norm h0
        rw [norm_unitCircleCurve, norm_scaledCircleCurve hr.1.le] at hn
        exact hr.2.ne' hn))
  obtain ⟨MK, hMK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hpk_cont.continuousOn
  have hu_on : IntegrableOn u (Ioc 0 (2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hu_int
  have h_prod_int : Integrable
      (Function.uncurry fun t θ : ℝ ↦ poissonKernel (scaledCircleCurve r t) θ * u θ)
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
    have h_meas : AEStronglyMeasurable
        (Function.uncurry fun t θ : ℝ ↦ poissonKernel (scaledCircleCurve r t) θ * u θ)
        ((volume.restrict (Ioc 0 (2 * Real.pi))).prod
          (volume.restrict (Ioc 0 (2 * Real.pi)))) :=
      (hpk_cont.aestronglyMeasurable).mul
        (hu_on.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioc 0 (2 * Real.pi)))))
    have h_dom : Integrable (fun p : ℝ × ℝ ↦ (max MK 0) * u p.2)
        ((volume.restrict (Ioc 0 (2 * Real.pi))).prod
          (volume.restrict (Ioc 0 (2 * Real.pi)))) :=
      (integrable_const (max MK 0)).mul_prod hu_on
    refine h_dom.mono h_meas ?_
    have hae_fst : ∀ᵐ p ∂((volume.restrict (Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Ioc 0 (2 * Real.pi)))), p.1 ∈ Ioc 0 (2 * Real.pi) :=
      (Measure.quasiMeasurePreserving_fst
        (μ := volume.restrict (Ioc 0 (2 * Real.pi)))
        (ν := volume.restrict (Ioc 0 (2 * Real.pi)))).ae
        (ae_restrict_mem measurableSet_Ioc)
    have hae_snd : ∀ᵐ p ∂((volume.restrict (Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Ioc 0 (2 * Real.pi)))), p.2 ∈ Ioc 0 (2 * Real.pi) :=
      (Measure.quasiMeasurePreserving_snd
        (μ := volume.restrict (Ioc 0 (2 * Real.pi)))
        (ν := volume.restrict (Ioc 0 (2 * Real.pi)))).ae
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae_fst, hae_snd] with ⟨t, θ⟩ ht hθ
    have hnn_k := poissonKernel_nonneg (hsc_mem t) θ
    have hle_k : poissonKernel (scaledCircleCurve r t) θ ≤ max MK 0 :=
      (le_abs_self _).trans ((hMK (t, θ) ⟨Ioc_subset_Icc_self ht, Ioc_subset_Icc_self hθ⟩).trans
        (le_max_left _ _))
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (mul_nonneg hnn_k (hu_nn θ)),
      Real.norm_of_nonneg (mul_nonneg (le_max_right MK 0) (hu_nn θ))]
    exact mul_le_mul_of_nonneg_right hle_k (hu_nn θ)
  have h_rhs_int : IntervalIntegrable (fun t ↦ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel (scaledCircleCurve r t) θ * u θ)
      volume 0 (2 * Real.pi) := by
    have h_int_left : IntegrableOn (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel (scaledCircleCurve r t) θ * u θ) (Ioc 0 (2 * Real.pi)) volume := by
      have hp : IntegrableOn (fun t ↦ ∫ θ in Ioc 0 (2 * Real.pi),
          poissonKernel (scaledCircleCurve r t) θ * u θ) (Ioc 0 (2 * Real.pi)) volume :=
        h_prod_int.integral_prod_left
      simpa only [intervalIntegral.integral_of_le Real.two_pi_pos.le] using hp
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
      h_int_left).const_mul _
  have hsymm : ∀ t θ : ℝ,
      poissonKernel (scaledCircleCurve r t) θ =
        poissonKernel (scaledCircleCurve r θ) t := fun t θ ↦ by
    rw [poissonKernel_def, poissonKernel_def,
      norm_scaledCircleCurve hr.1.le, norm_scaledCircleCurve hr.1.le]
    congr 1
    have h1 : unitCircleCurve θ * starRingEnd ℂ (unitCircleCurve θ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitCircleCurve, one_pow,
        Complex.ofReal_one]
    have h2 : unitCircleCurve t * starRingEnd ℂ (unitCircleCurve t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitCircleCurve, one_pow,
        Complex.ofReal_one]
    have hmul : starRingEnd ℂ (unitCircleCurve θ - scaledCircleCurve r t) *
        (unitCircleCurve θ * unitCircleCurve t) =
        unitCircleCurve t - scaledCircleCurve r θ := by
      rw [scaledCircleCurve_apply, scaledCircleCurve_apply, map_sub, map_mul,
        Complex.conj_ofReal, ← unitCircleCurve_apply, ← unitCircleCurve_apply]
      calc (starRingEnd ℂ (unitCircleCurve θ) - (r : ℂ) * starRingEnd ℂ (unitCircleCurve t)) *
            (unitCircleCurve θ * unitCircleCurve t)
          = (unitCircleCurve θ * starRingEnd ℂ (unitCircleCurve θ)) * unitCircleCurve t -
              (r : ℂ) * (unitCircleCurve t * starRingEnd ℂ (unitCircleCurve t)) *
                unitCircleCurve θ := by ring
        _ = unitCircleCurve t - (r : ℂ) * unitCircleCurve θ := by rw [h1, h2, one_mul, mul_one]
    have hn := congrArg norm hmul
    rw [norm_mul, Complex.norm_conj, norm_mul, norm_unitCircleCurve, norm_unitCircleCurve,
      mul_one, mul_one] at hn
    rw [unitCircleCurve_apply, unitCircleCurve_apply] at hn
    rw [hn]
  have hker_int_t : ∀ θ : ℝ,
      ∫ t in (0 : ℝ)..(2 * Real.pi), poissonKernel (scaledCircleCurve r θ) t =
        2 * Real.pi := fun θ ↦ by
    have havg := TauCeti.circleAverage_poissonKernel (c := (0 : ℂ)) (R := 1)
      (w := scaledCircleCurve r θ)
      (by rw [mem_ball_zero_iff, norm_scaledCircleCurve hr.1.le, abs_one]; exact hr.2)
    rw [Real.circleAverage_def, smul_eq_mul] at havg
    have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi),
        poissonKernel (scaledCircleCurve r θ) t =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          _root_.poissonKernel 0 (scaledCircleCurve r θ) (circleMap 0 1 t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [poissonKernel_def, _root_.poissonKernel_def, sub_zero, sub_zero,
        norm_circleMap_zero, abs_one, one_pow, ← unitCircleCurve_eq_circleMap,
        unitCircleCurve_apply]
    rw [hcongr]
    have h2pi := congrArg (fun x : ℝ ↦ 2 * Real.pi * x) havg
    rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, mul_one] at h2pi
    exact h2pi
  have hle_int := intervalIntegral.integral_mono_on Real.two_pi_pos.le hH_int h_rhs_int
    fun t _ ↦ hpt _ (hsc_mem t)
  refine hle_int.trans_eq ?_
  rw [intervalIntegral.integral_const_mul]
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hswap := MeasureTheory.integral_integral_swap h_prod_int
  rw [hswap]
  have hinner : ∀ θ : ℝ,
      (∫ t in Ioc 0 (2 * Real.pi), poissonKernel (scaledCircleCurve r t) θ * u θ) =
        (2 * Real.pi) * u θ := fun θ ↦ by
    have hcongr : (fun t : ℝ ↦ poissonKernel (scaledCircleCurve r t) θ * u θ) =
        fun t : ℝ ↦ poissonKernel (scaledCircleCurve r θ) t * u θ :=
      funext fun t ↦ by rw [hsymm t θ]
    rw [hcongr, integral_mul_const, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      hker_int_t θ]
  simp_rw [hinner]
  rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- If $H$ agrees with the Poisson integral of $h \in L^1([0, 2\pi])$ on $\mathbb{D}$ and is
holomorphic on $\mathbb{D}$, then $H \in H^1(\mathbb{D})$ with uniform $L^1$ bound
$\int_0^{2\pi} \|h(\theta)\|\,d\theta$. -/
theorem poissonIntegral_hardyOne_bound {h : ℝ → ℂ}
    (hh_int : IntervalIntegrable h volume 0 (2 * Real.pi))
    (H : ℂ → ℂ)
    (hH_eq : ∀ w ∈ unitDisc, H w = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ • h θ)
    (hH_diff : DifferentiableOn ℂ H unitDisc) :
    ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖H (scaledCircleCurve r t)‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h θ‖ := by
  refine intervalIntegral_norm_le_of_le_poissonIntegral hH_diff (fun _ ↦ norm_nonneg _)
    hh_int.norm fun z hz ↦ ?_
  rw [hH_eq z hz, norm_mul, norm_inv]
  simp only [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq ?_
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (poissonKernel_nonneg hz θ)]

end PoissonCauchy

/-! ### 2. Möbius Pullback in $H^1(\mathbb{D})$ and Jensen Log-Norm Inequality -/

section MoebiusAndJensen

/-- Poisson kernel composition law under positive-sign disc Möbius automorphisms:
$P(m_w(z), \theta_w(s)) \cdot P(-w, s) = P(z, s)$. -/
theorem poissonKernel_unitDiscMoebiusPos_mul {w z : ℂ} (hw : w ∈ unitDisc)
    (hz : z ∈ unitDisc) (s : ℝ) :
    poissonKernel (unitDiscMoebiusPos w z) (moebiusBoundaryAngle w s) *
        poissonKernel (-w) s =
      poissonKernel z s := by
  set ζ : ℂ := unitCircleCurve s
  set ξ : ℂ := unitCircleCurve (moebiusBoundaryAngle w s)
  have hζ_cl : ζ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_unitCircleCurve]
  have hz_cl : z ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.mpr (mem_unitDisc_iff.mp hz).le
  have h1mw_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_unitDisc_iff.mp hw]
  have hw_conj : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have huζ_ne : 1 + starRingEnd ℂ w * ζ ≠ 0 := unitDiscMoebiusPos_denom_ne_zero hw hζ_cl
  have huz_ne : 1 + starRingEnd ℂ w * z ≠ 0 := unitDiscMoebiusPos_denom_ne_zero hw hz_cl
  have hξ_eq : ξ = unitDiscMoebiusPos w ζ := unitCircleCurve_moebiusBoundaryAngle hw s
  have hnum_mw : 1 - ‖unitDiscMoebiusPos w z‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + starRingEnd ℂ w * z‖ ^ 2 := by
    rw [unitDiscMoebiusPos_def, norm_div, div_pow,
      one_sub_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr huz_ne))]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply (1 + starRingEnd ℂ w * z), Complex.normSq_apply (w + z)]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
    rw [← Complex.normSq_eq_norm_sq w, ← Complex.normSq_eq_norm_sq z,
      Complex.normSq_apply w, Complex.normSq_apply z]
    ring
  have hsub_mw : ξ - unitDiscMoebiusPos w z =
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (ζ - z) /
        ((1 + starRingEnd ℂ w * ζ) * (1 + starRingEnd ℂ w * z)) := by
    rw [hξ_eq, unitDiscMoebiusPos_def, unitDiscMoebiusPos_def]
    have huζ_ne' : 1 + ζ * starRingEnd ℂ w ≠ 0 := by rw [mul_comm]; exact huζ_ne
    field_simp [huζ_ne', huz_ne]
    have hw_conj' : w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2 := by simpa using hw_conj
    push_cast
    rw [← hw_conj']
    ring
  have hden_mw : ‖Complex.exp ((moebiusBoundaryAngle w s : ℂ) * Complex.I) -
        unitDiscMoebiusPos w z‖ ^ 2 =
      (1 - ‖w‖ ^ 2) ^ 2 * ‖ζ - z‖ ^ 2 /
        (‖1 + starRingEnd ℂ w * ζ‖ ^ 2 * ‖1 + starRingEnd ℂ w * z‖ ^ 2) := by
    rw [← unitCircleCurve_apply, show unitCircleCurve (moebiusBoundaryAngle w s) = ξ from rfl,
      hsub_mw, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h1mw_pos.le, div_pow, mul_pow, mul_pow]
  have hneg_w : poissonKernel (-w) s =
      (1 - ‖w‖ ^ 2) / ‖1 + starRingEnd ℂ w * ζ‖ ^ 2 := by
    have hζ_conj : ζ * starRingEnd ℂ ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitCircleCurve, one_pow,
        Complex.ofReal_one]
    have hmul : ζ * (starRingEnd ℂ ζ + starRingEnd ℂ w) = 1 + starRingEnd ℂ w * ζ := by
      calc ζ * (starRingEnd ℂ ζ + starRingEnd ℂ w)
          = ζ * starRingEnd ℂ ζ + starRingEnd ℂ w * ζ := by ring
        _ = 1 + starRingEnd ℂ w * ζ := by rw [hζ_conj]
    have hnorm_eq : ‖ζ + w‖ = ‖1 + starRingEnd ℂ w * ζ‖ := by
      rw [← hmul, norm_mul, norm_unitCircleCurve, one_mul, ← map_add, Complex.norm_conj,
        add_comm]
    rw [poissonKernel_def, norm_neg, sub_neg_eq_add, ← unitCircleCurve_apply,
      show unitCircleCurve s = ζ from rfl, hnorm_eq]
  have hζz_ne : ‖ζ - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have hn := congrArg norm h
    rw [norm_unitCircleCurve] at hn
    exact (mem_unitDisc_iff.mp hz).ne' hn)
  have h1mz_ne : 1 - ‖w‖ ^ 2 ≠ 0 := h1mw_pos.ne'
  have huζ_n : ‖1 + starRingEnd ℂ w * ζ‖ ≠ 0 := norm_ne_zero_iff.mpr huζ_ne
  have huz_n : ‖1 + starRingEnd ℂ w * z‖ ≠ 0 := norm_ne_zero_iff.mpr huz_ne
  rw [hneg_w, poissonKernel_def, poissonKernel_def, hnum_mw, hden_mw,
    ← unitCircleCurve_apply]
  change _ / _ * _ = (1 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2
  field_simp [hζz_ne, h1mz_ne, huζ_n, huz_n]

private lemma intervalIntegrable_norm_comp_moebius {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    {w : ℂ} (hw : w ∈ unitDisc) :
    IntervalIntegrable (fun t ↦ ‖unitDiscRadialLimit F (moebiusBoundaryAngle w t)‖)
      volume 0 (2 * Real.pi) := by
  have hF_norm_int := intervalIntegrable_norm_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd
  have hnw : -w ∈ unitDisc := by simpa [mem_unitDisc_iff] using mem_unitDisc_iff.mp hw
  have hc_pos : 0 < (1 - ‖w‖) / (1 + ‖w‖) := by
    have := mem_unitDisc_iff.mp hw
    have : 0 ≤ ‖w‖ := norm_nonneg w
    positivity
  have hpk_neg_ge : ∀ t : ℝ, (1 - ‖w‖) / (1 + ‖w‖) ≤ poissonKernel (-w) t := fun t ↦ by
    have hw1 : ‖w‖ < 1 := mem_unitDisc_iff.mp hw
    have hden_le : ‖Complex.exp ((t : ℂ) * Complex.I) - (-w)‖ ≤ 1 + ‖w‖ := by
      calc ‖Complex.exp ((t : ℂ) * Complex.I) - (-w)‖
          ≤ ‖Complex.exp ((t : ℂ) * Complex.I)‖ + ‖-w‖ := norm_sub_le _ _
        _ = 1 + ‖w‖ := by rw [Complex.norm_exp_ofReal_mul_I, norm_neg]
    have hden_sq : ‖Complex.exp ((t : ℂ) * Complex.I) - (-w)‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - (-w))]) hden_le
    rw [poissonKernel_def, norm_neg]
    calc (1 - ‖w‖) / (1 + ‖w‖)
        = (1 - ‖w‖ ^ 2) / (1 + ‖w‖) ^ 2 := by
          have : 0 < 1 + ‖w‖ := by positivity
          field_simp; ring
      _ ≤ (1 - ‖w‖ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (-w)‖ ^ 2 :=
          div_le_div_of_nonneg_left (by nlinarith [norm_nonneg w])
            (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
              have hn := congrArg norm h
              rw [Complex.norm_exp_ofReal_mul_I, norm_neg] at hn
              linarith)))
            hden_sq
  let σ : ℝ → ℝ := moebiusBoundaryAngle w
  have hσ_sm : StrictMono σ := strictMono_moebiusBoundaryAngle hw
  have hσ_cont : Continuous σ := by
    rw [continuous_iff_continuousAt]
    exact fun t ↦ (hasDerivAt_moebiusBoundaryAngle hw t).continuousAt
  have hσ_img : σ '' Ioc (0 : ℝ) (2 * Real.pi) = Ioc (σ 0) (σ 0 + 2 * Real.pi) := by
    have h2pi : σ (2 * Real.pi) = σ 0 + 2 * Real.pi := by
      simpa using moebiusBoundaryAngle_add_two_pi w 0
    ext θ
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hσ_sm ht.1, h2pi ▸ hσ_sm.monotone ht.2⟩
    · intro hθ
      have hmem : θ ∈ Icc (σ 0) (σ (2 * Real.pi)) := ⟨hθ.1.le, h2pi.symm ▸ hθ.2⟩
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc Real.two_pi_pos.le hσ_cont.continuousOn hmem
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, rfl⟩
      rintro rfl
      exact hθ.1.false
  have hper : Function.Periodic (fun θ ↦ ‖unitDiscRadialLimit F θ‖) (2 * Real.pi) := fun θ ↦ by
    dsimp only; rw [periodic_unitDiscRadialLimit_jd]
  have hshift_int := hper.intervalIntegrable Real.two_pi_pos.ne'
    (show IntervalIntegrable (fun θ ↦ ‖unitDiscRadialLimit F θ‖) volume 0 (0 + 2 * Real.pi) by
      rwa [zero_add]) (σ 0) (σ 0 + 2 * Real.pi)
  have hle_shift : σ 0 ≤ σ 0 + 2 * Real.pi := by linarith [Real.two_pi_pos]
  have hon : IntegrableOn (fun θ ↦ ‖unitDiscRadialLimit F θ‖)
      (Ioc (σ 0) (σ 0 + 2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle_shift).mp hshift_int
  rw [← hσ_img] at hon
  have hpull := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    (f := σ) (f' := poissonKernel (-w)) measurableSet_Ioc
    (fun t _ ↦ (hasDerivAt_moebiusBoundaryAngle hw t).hasDerivWithinAt)
    (hσ_sm.monotone.monotoneOn _) (fun θ ↦ ‖unitDiscRadialLimit F θ‖)).mp hon
  simp_rw [smul_eq_mul] at hpull
  have h_meas : AEStronglyMeasurable (fun t ↦ ‖unitDiscRadialLimit F (σ t)‖)
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    have hcont_inv : Continuous (fun t : ℝ ↦ (poissonKernel (-w) t)⁻¹) := by
      have hden_cont : Continuous (poissonKernel (-w)) := by
        have heq : poissonKernel (-w) =
            fun t : ℝ ↦ (1 - ‖w‖ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (-w)‖ ^ 2 := by
          ext t; rw [poissonKernel_def, norm_neg]
        rw [heq]
        refine continuous_const.div (((by fun_prop : Continuous fun t : ℝ ↦
            Complex.exp ((t : ℂ) * Complex.I) - (-w)).norm).pow 2) fun t ↦
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
            have hn := congrArg norm h
            rw [Complex.norm_exp_ofReal_mul_I, norm_neg] at hn
            linarith [mem_unitDisc_iff.mp hw]))
      exact hden_cont.inv₀ fun t ↦ (hc_pos.trans_le (hpk_neg_ge t)).ne'
    have h_eq : (fun t : ℝ ↦ ‖unitDiscRadialLimit F (σ t)‖) =
        fun t ↦ (poissonKernel (-w) t)⁻¹ *
          (poissonKernel (-w) t * ‖unitDiscRadialLimit F (σ t)‖) := by
      ext t
      have hpos := hc_pos.trans_le (hpk_neg_ge t)
      field_simp [hpos.ne']
    rw [h_eq]
    exact (hcont_inv.continuousOn.aestronglyMeasurable measurableSet_Ioc).mul
      hpull.aestronglyMeasurable
  have hdom : IntegrableOn
      (fun t ↦ ((1 - ‖w‖) / (1 + ‖w‖))⁻¹ *
        (poissonKernel (-w) t * ‖unitDiscRadialLimit F (σ t)‖))
      (Ioc 0 (2 * Real.pi)) volume :=
    hpull.const_mul _
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ?_
  refine hdom.mono' h_meas (Eventually.of_forall fun t ↦ ?_)
  have h1 : ‖unitDiscRadialLimit F (σ t)‖ ≤ ((1 - ‖w‖) / (1 + ‖w‖))⁻¹ *
      (poissonKernel (-w) t * ‖unitDiscRadialLimit F (σ t)‖) := by
    have hpk := hpk_neg_ge t
    calc ‖unitDiscRadialLimit F (σ t)‖
        = ((1 - ‖w‖) / (1 + ‖w‖))⁻¹ *
            (((1 - ‖w‖) / (1 + ‖w‖)) * ‖unitDiscRadialLimit F (σ t)‖) := by
          have h1pw : (1 + ‖w‖) ≠ 0 := by positivity
          have h1mw : (1 - ‖w‖) ≠ 0 := (sub_pos.mpr (mem_unitDisc_iff.mp hw)).ne'
          field_simp [hc_pos.ne', h1pw, h1mw]
      _ ≤ ((1 - ‖w‖) / (1 + ‖w‖))⁻¹ *
            (poissonKernel (-w) t * ‖unitDiscRadialLimit F (σ t)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpk (norm_nonneg _))
            (inv_nonneg.mpr hc_pos.le)
  rwa [Real.norm_of_nonneg (norm_nonneg _)]

/-- **Möbius invariance of $H^1(\mathbb{D})$**: if $F \in H^1(\mathbb{D})$ and $w \in \mathbb{D}$,
then $z \mapsto F(m_w(z))$ also belongs to $H^1(\mathbb{D})$. -/
theorem moebius_pullback_hardyOne_bound {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    {w : ℂ} (hw : w ∈ unitDisc) :
    DifferentiableOn ℂ (fun z ↦ F (unitDiscMoebiusPos w z)) unitDisc ∧
    ∃ Cg : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖F (unitDiscMoebiusPos w (scaledCircleCurve r t))‖ ≤ Cg := by
  have hpull_int := intervalIntegrable_norm_comp_moebius hF_diff hF_bd hw
  have hg_diff : DifferentiableOn ℂ (fun z ↦ F (unitDiscMoebiusPos w z)) unitDisc :=
    hF_diff.comp (differentiableOn_unitDiscMoebiusPos hw) (mapsTo_unitDisc_unitDiscMoebiusPos hw)
  refine ⟨hg_diff, ⟨∫ s in (0 : ℝ)..(2 * Real.pi),
    ‖unitDiscRadialLimit F (moebiusBoundaryAngle w s)‖,
    intervalIntegral_norm_le_of_le_poissonIntegral hg_diff (fun _ ↦ norm_nonneg _) hpull_int
      fun z hz ↦ ?_⟩⟩
  have hmwz : unitDiscMoebiusPos w z ∈ unitDisc := mapsTo_unitDisc_unitDiscMoebiusPos hw hz
  rw [eq_poissonIntegral_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd hmwz,
    norm_mul, norm_inv]
  simp only [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnorm_le :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          (poissonKernel (unitDiscMoebiusPos w z) θ : ℂ) *
            unitDiscRadialLimit F θ‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel (unitDiscMoebiusPos w z) θ * ‖unitDiscRadialLimit F θ‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq ?_
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (poissonKernel_nonneg hmwz θ)]
  refine hnorm_le.trans_eq ?_
  let g_per : ℝ → ℝ := fun θ ↦
    poissonKernel (unitDiscMoebiusPos w z) θ * ‖unitDiscRadialLimit F θ‖
  have hg_per : Function.Periodic g_per (2 * Real.pi) := fun θ ↦ by
    dsimp only [g_per]
    have hpk_per : poissonKernel (unitDiscMoebiusPos w z) (θ + 2 * Real.pi) =
        poissonKernel (unitDiscMoebiusPos w z) θ := by
      simp only [poissonKernel_def, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hpk_per, periodic_unitDiscRadialLimit_jd]
  let σ : ℝ → ℝ := moebiusBoundaryAngle w
  have hσ_sm : StrictMono σ := strictMono_moebiusBoundaryAngle hw
  have hσ_cont : Continuous σ := by
    rw [continuous_iff_continuousAt]
    exact fun s ↦ (hasDerivAt_moebiusBoundaryAngle hw s).continuousAt
  have hσ_img : σ '' Ioc (0 : ℝ) (2 * Real.pi) = Ioc (σ 0) (σ 0 + 2 * Real.pi) := by
    have h2pi : σ (2 * Real.pi) = σ 0 + 2 * Real.pi := by
      simpa using moebiusBoundaryAngle_add_two_pi w 0
    ext θ
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hσ_sm hs.1, h2pi ▸ hσ_sm.monotone hs.2⟩
    · intro hθ
      have hmem : θ ∈ Icc (σ 0) (σ (2 * Real.pi)) := ⟨hθ.1.le, h2pi.symm ▸ hθ.2⟩
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc Real.two_pi_pos.le hσ_cont.continuousOn hmem
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩, rfl⟩
      rintro rfl
      exact hθ.1.false
  have hnw : -w ∈ unitDisc := by simpa [mem_unitDisc_iff] using mem_unitDisc_iff.mp hw
  calc ∫ θ in (0 : ℝ)..(2 * Real.pi), g_per θ
      = ∫ θ in (σ 0)..(σ 0 + 2 * Real.pi), g_per θ := by
        simpa using hg_per.intervalIntegral_add_eq (0 : ℝ) (σ 0)
    _ = ∫ θ in Ioc (σ 0) (σ 0 + 2 * Real.pi), g_per θ :=
        intervalIntegral.integral_of_le (by linarith [Real.two_pi_pos] : σ 0 ≤ σ 0 + 2 * Real.pi)
    _ = ∫ θ in σ '' Ioc (0 : ℝ) (2 * Real.pi), g_per θ := by rw [hσ_img]
    _ = ∫ s in Ioc (0 : ℝ) (2 * Real.pi),
          |poissonKernel (-w) s| • g_per (σ s) :=
        MeasureTheory.integral_image_eq_integral_abs_deriv_smul
          (f := σ) (f' := poissonKernel (-w)) measurableSet_Ioc
          (fun s _ ↦ (hasDerivAt_moebiusBoundaryAngle hw s).hasDerivWithinAt)
          hσ_sm.injective.injOn g_per
    _ = ∫ s in Ioc (0 : ℝ) (2 * Real.pi),
          poissonKernel z s * ‖unitDiscRadialLimit F (σ s)‖ := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        dsimp only [g_per, σ]
        rw [abs_of_nonneg (poissonKernel_nonneg hnw s), smul_eq_mul, ← mul_assoc,
          mul_comm (poissonKernel (-w) s), poissonKernel_unitDiscMoebiusPos_mul hw hz s]
    _ = ∫ s in (0 : ℝ)..(2 * Real.pi),
          poissonKernel z s * ‖unitDiscRadialLimit F (moebiusBoundaryAngle w s)‖ :=
        (intervalIntegral.integral_of_le Real.two_pi_pos.le).symm

/-- **Jensen boundary log-norm inequality for $H^1(\mathbb{D})$**: if $g \in H^1(\mathbb{D})$
satisfies $g(0) \ne 0$, then $\theta \mapsto \log \|g^*(e^{i\theta})\|$ is integrable on
$[0, 2\pi]$ and $\log \|g(0)\| \le \frac{1}{2\pi} \int_0^{2\pi} \log \|g^*(e^{it})\|\,dt$. -/
theorem jensen_log_norm_le_circle_integral {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g unitDisc)
    (hg_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖g (scaledCircleCurve r t)‖ ≤ C)
    (hg0 : g 0 ≠ 0) :
    IntervalIntegrable (fun t ↦ Real.log ‖unitDiscRadialLimit g t‖) volume 0 (2 * Real.pi) ∧
      Real.log ‖g 0‖ ≤
        (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖unitDiscRadialLimit g t‖ := by
  obtain ⟨C, hC⟩ := hg_bd
  have hg_an : AnalyticOnNhd ℂ g unitDisc := hg_diff.analyticOnNhd isOpen_unitDisc
  have hposLog_int : IntervalIntegrable (fun t ↦ Real.posLog ‖unitDiscRadialLimit g t‖)
      volume 0 (2 * Real.pi) := by
    have hnorm_int := intervalIntegrable_norm_unitDiscRadialLimit_of_hardyOne hg_diff ⟨C, hC⟩
    have hm := Real.continuous_posLog.measurable.comp_aemeasurable
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
        hnorm_int).aestronglyMeasurable.aemeasurable
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ?_
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      hnorm_int).mono' hm.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    exact (Real.posLog_le_abs _).trans_eq (abs_of_nonneg (norm_nonneg _))
  let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_mem : ∀ n : ℕ, rSeq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt1 : 1 / ((n : ℝ) + 2) < 1 :=
      (div_lt_one hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨sub_pos.mpr hlt1, sub_lt_self _ (by positivity)⟩
  have hr_tend : Tendsto rSeq atTop (nhdsWithin (1 : ℝ) (Iio 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (hr_mem n).2)
    have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub ht
  have hpos_lim : Tendsto
      (fun n : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.posLog ‖g (scaledCircleCurve (rSeq n) t)‖)
      atTop (𝓝 (∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖unitDiscRadialLimit g t‖)) := by
    have hL1 := (tendsto_integral_norm_sub_unitDiscRadialLimit_of_hardyOne hg_diff ⟨C, hC⟩).comp
      hr_tend
    rw [Metric.tendsto_atTop] at hL1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hL1 ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hr := hr_mem n
    have hg_n_cont : Continuous (fun t : ℝ ↦ g (scaledCircleCurve (rSeq n) t)) :=
      hg_diff.continuousOn.comp_continuous
        (scaledCircleCurve_eq_circleMap (rSeq n) ▸ continuous_circleMap 0 (rSeq n))
        fun t ↦ scaledCircleCurve_mem_unitDisc hr.1.le hr.2 t
    have hn_pos_int : IntervalIntegrable
        (fun t ↦ Real.posLog ‖g (scaledCircleCurve (rSeq n) t)‖) volume 0 (2 * Real.pi) :=
      (Real.continuous_posLog.comp hg_n_cont.norm).intervalIntegrable _ _
    have hdiff_int : IntervalIntegrable
        (fun t ↦ ‖g (scaledCircleCurve (rSeq n) t) - unitDiscRadialLimit g t‖)
        volume 0 (2 * Real.pi) :=
      ((hg_n_cont.intervalIntegrable _ _).sub
        (intervalIntegrable_unitDiscRadialLimit_of_hardyOne hg_diff ⟨C, hC⟩)).norm
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hn_pos_int hposLog_int]
    have hle :
        ‖∫ t in (0 : ℝ)..(2 * Real.pi),
            (Real.posLog ‖g (scaledCircleCurve (rSeq n) t)‖ -
              Real.posLog ‖unitDiscRadialLimit g t‖)‖ ≤
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖g (scaledCircleCurve (rSeq n) t) - unitDiscRadialLimit g t‖ := by
      refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
        (Eventually.of_forall fun t _ ↦ ?_) hdiff_int
      rw [Real.norm_eq_abs]
      exact (abs_posLog_sub_posLog_le_jd (norm_nonneg _) (norm_nonneg _)).trans
        (abs_norm_sub_norm_le _ _)
    have hNn := hN n hn
    dsimp only [Function.comp_apply] at hNn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _)] at hNn
    exact (Real.norm_eq_abs _ ▸ hle).trans_lt hNn
  have hjensen_r : ∀ n : ℕ,
      Real.log ‖g 0‖ ≤
        (2 * Real.pi)⁻¹ *
          ((∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖g (scaledCircleCurve (rSeq n) t)‖) -
            ∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖g (scaledCircleCurve (rSeq n) t)‖⁻¹) ∧
      IntervalIntegrable (fun t ↦ Real.posLog ‖g (scaledCircleCurve (rSeq n) t)‖⁻¹)
        volume 0 (2 * Real.pi) := by
    intro n
    set r := rSeq n
    have hr := hr_mem n
    have hsub : closedBall (0 : ℂ) |r| ⊆ unitDisc := by
      rw [abs_of_pos hr.1]
      exact unitDisc_eq_ball.symm ▸ closedBall_subset_ball hr.2
    have h_an_r : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) |r|) := hg_an.mono hsub
    have havg := h_an_r.circleAverage_log_norm hg0
    have hsum_nn : 0 ≤ ∑ᶠ u : ℂ,
        (MeromorphicOn.divisor g (closedBall (0 : ℂ) |r|) u : ℝ) *
          Real.log (r * ‖0 - u‖⁻¹) := by
      refine finsum_nonneg fun u ↦ ?_
      by_cases hu : u ∈ closedBall (0 : ℂ) |r|
      · by_cases hu0 : u = 0
        · subst hu0
          have hord : MeromorphicOn.divisor g (closedBall (0 : ℂ) |r|) 0 = 0 := by
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply h_an_r (by simp),
              (h_an_r 0 (by simp)).analyticOrderAt_eq_zero.mpr hg0]
            simp
          simp [hord]
        · have hdiv_nn : (0 : ℝ) ≤ (MeromorphicOn.divisor g (closedBall (0 : ℂ) |r|) u : ℝ) := by
            exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg h_an_r u
          have hnorm_pos : 0 < ‖0 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hu0))
          have hnorm_le : ‖0 - u‖ ≤ r := by
            rw [zero_sub, norm_neg]
            rw [abs_of_pos hr.1] at hu
            exact mem_closedBall_zero_iff.mp hu
          have hlog_nn : 0 ≤ Real.log (r * ‖0 - u‖⁻¹) := by
            rw [← div_eq_mul_inv]
            exact Real.log_nonneg ((one_le_div hnorm_pos).mpr hnorm_le)
          exact mul_nonneg hdiv_nn hlog_nn
      · simp [hu]
    have hlog_le_avg : Real.log ‖g 0‖ ≤ Real.circleAverage (fun z ↦ Real.log ‖g z‖) 0 r := by
      rw [havg]; exact le_add_of_nonneg_left hsum_nn
    have hci : CircleIntegrable (fun z ↦ Real.log ‖g z‖) 0 r :=
      (h_an_r.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    have hlog_int : IntervalIntegrable (fun t ↦ Real.log ‖g (scaledCircleCurve r t)‖)
        volume 0 (2 * Real.pi) := by
      simpa only [CircleIntegrable, circleMap, zero_add, scaledCircleCurve_apply,
        Complex.ofReal_mul, mul_comm, ← Complex.ofReal_exp] using hci
    have hg_n_cont : Continuous (fun t : ℝ ↦ g (scaledCircleCurve r t)) :=
      hg_diff.continuousOn.comp_continuous
        (scaledCircleCurve_eq_circleMap r ▸ continuous_circleMap 0 r)
        fun t ↦ scaledCircleCurve_mem_unitDisc hr.1.le hr.2 t
    have hp_int : IntervalIntegrable (fun t ↦ Real.posLog ‖g (scaledCircleCurve r t)‖)
        volume 0 (2 * Real.pi) :=
      (Real.continuous_posLog.comp hg_n_cont.norm).intervalIntegrable _ _
    have hsplit : (fun t : ℝ ↦ Real.posLog ‖g (scaledCircleCurve r t)‖⁻¹) =
        (fun t ↦ Real.posLog ‖g (scaledCircleCurve r t)‖) -
        (fun t ↦ Real.log ‖g (scaledCircleCurve r t)‖) := by
      ext t
      dsimp only [Pi.sub_apply]
      linarith [Real.posLog_sub_posLog_inv (x := ‖g (scaledCircleCurve r t)‖)]
    have hn_int : IntervalIntegrable (fun t ↦ Real.posLog ‖g (scaledCircleCurve r t)‖⁻¹)
        volume 0 (2 * Real.pi) := by
      rw [hsplit]; exact hp_int.sub hlog_int
    have havg_eq : Real.circleAverage (fun z ↦ Real.log ‖g z‖) 0 r =
        (2 * Real.pi)⁻¹ *
          ((∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖g (scaledCircleCurve r t)‖) -
            ∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖g (scaledCircleCurve r t)‖⁻¹) := by
      rw [Real.circleAverage_def, smul_eq_mul]
      congr 1
      have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖g (circleMap 0 r t)‖ =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (Real.posLog ‖g (scaledCircleCurve r t)‖ -
              Real.posLog ‖g (scaledCircleCurve r t)‖⁻¹) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [show circleMap 0 r t = scaledCircleCurve r t by
            simp [circleMap, scaledCircleCurve_apply],
          Real.posLog_sub_posLog_inv]
      rw [hcongr, intervalIntegral.integral_sub hp_int hn_int]
    exact ⟨havg_eq ▸ hlog_le_avg, hn_int⟩
  let un : ℕ → ℝ → ℝ := fun n t ↦ Real.posLog ‖g (scaledCircleCurve (rSeq n) t)‖⁻¹
  let u : ℝ → ℝ := fun t ↦ Real.posLog ‖unitDiscRadialLimit g t‖⁻¹
  have hun_le : ∀ n : ℕ,
      ∫ t in (0 : ℝ)..(2 * Real.pi), un n t ≤
        (∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖g (scaledCircleCurve (rSeq n) t)‖) -
          2 * Real.pi * Real.log ‖g 0‖ := fun n ↦ by
    have h := (hjensen_r n).1
    have hmul := mul_le_mul_of_nonneg_left h Real.two_pi_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at hmul
    linarith
  have hlim_rhs_nn : 0 ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖unitDiscRadialLimit g t‖) -
        2 * Real.pi * Real.log ‖g 0‖ := by
    have hle_n : ∀ n : ℕ, 0 ≤
        (∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖g (scaledCircleCurve (rSeq n) t)‖) -
          2 * Real.pi * Real.log ‖g 0‖ := fun n ↦
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ Real.posLog_nonneg).trans
        (hun_le n)
    exact ge_of_tendsto (hpos_lim.sub_const _) (Eventually.of_forall hle_n)
  have hae_lim := ae_restrict_of_ae (s := Ioc 0 (2 * Real.pi))
    (ae_tendsto_unitDiscRadialLimit_of_hardyOne hg_diff ⟨C, hC⟩)
  have hae_nz := ae_restrict_of_ae (s := Ioc 0 (2 * Real.pi))
    (ae_unitDiscRadialLimit_ne_zero_of_hardyOne hg_diff ⟨C, hC⟩ ⟨0, zero_mem_unitDisc, hg0⟩)
  have hae_u : ∀ᵐ t ∂(volume.restrict (Ioc 0 (2 * Real.pi))),
      ENNReal.ofReal (u t) ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (un n t)) atTop := by
    filter_upwards [hae_lim, hae_nz] with t ht_lim ht_nz
    have hnorm_pos : ‖unitDiscRadialLimit g t‖ ≠ 0 := norm_ne_zero_iff.mpr ht_nz
    have hcont_at : ContinuousAt (fun z : ℂ ↦ ENNReal.ofReal (Real.posLog ‖z‖⁻¹))
        (unitDiscRadialLimit g t) :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (Real.continuous_posLog.continuousAt.comp (continuous_norm.continuousAt.inv₀ hnorm_pos))
    exact (hcont_at.tendsto.comp (ht_lim.comp hr_tend)).liminf_eq.ge
  have hfatou_u :
      ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (u t) ≤
        ENNReal.ofReal ((∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖unitDiscRadialLimit g t‖) -
          2 * Real.pi * Real.log ‖g 0‖) := by
    refine (lintegral_mono_ae hae_u).trans ((lintegral_liminf_le fun n ↦ ?_).trans ?_)
    · exact ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_posLog.measurable.comp
          ((hg_diff.continuousOn.comp_continuous
            (scaledCircleCurve_eq_circleMap (rSeq n) ▸ continuous_circleMap 0 (rSeq n))
            fun t ↦ scaledCircleCurve_mem_unitDisc
              (hr_mem n).1.le (hr_mem n).2 t).norm.measurable.inv))
    · have hupper : liminf (fun n : ℕ ↦ ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (un n t))
          atTop ≤
          liminf (fun n : ℕ ↦ ENNReal.ofReal
            ((∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖g (scaledCircleCurve (rSeq n) t)‖) -
              2 * Real.pi * Real.log ‖g 0‖)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
        have hn_on : IntegrableOn (un n) (Ioc 0 (2 * Real.pi)) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp (hjensen_r n).2
        rw [← ofReal_integral_eq_lintegral_ofReal hn_on
            (Eventually.of_forall fun _ ↦ Real.posLog_nonneg),
          ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
        exact ENNReal.ofReal_le_ofReal (hun_le n)
      have htend_rhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
          ((∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖g (scaledCircleCurve (rSeq n) t)‖) -
            2 * Real.pi * Real.log ‖g 0‖)) atTop
          (𝓝 (ENNReal.ofReal
            ((∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖unitDiscRadialLimit g t‖) -
              2 * Real.pi * Real.log ‖g 0‖))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpos_lim.sub_const _)
      exact hupper.trans_eq htend_rhs.liminf_eq
  have hu_int : IntervalIntegrable u volume 0 (2 * Real.pi) := by
    have hu_aesm : AEStronglyMeasurable u (volume.restrict (Ioc 0 (2 * Real.pi))) :=
      (Real.continuous_posLog.measurable.comp measurable_inv).comp_aemeasurable
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
          (intervalIntegrable_unitDiscRadialLimit_of_hardyOne hg_diff ⟨C, hC⟩)
          ).aestronglyMeasurable.norm.aemeasurable |>.aestronglyMeasurable
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ⟨hu_aesm, ?_⟩
    rw [hasFiniteIntegral_def]
    refine (lintegral_congr fun t ↦ ?_).trans_lt (hfatou_u.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg Real.posLog_nonneg]
  have hu_le : ∫ t in (0 : ℝ)..(2 * Real.pi), u t ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖unitDiscRadialLimit g t‖) -
        2 * Real.pi * Real.log ‖g 0‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hlim_rhs_nn,
      intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hu_int)
        (Eventually.of_forall fun _ ↦ Real.posLog_nonneg)]
    exact hfatou_u
  have hlog_eq : (fun t : ℝ ↦ Real.log ‖unitDiscRadialLimit g t‖) =
      (fun t ↦ Real.posLog ‖unitDiscRadialLimit g t‖) - u := funext fun t ↦
    (Real.posLog_sub_posLog_inv).symm
  refine ⟨hlog_eq ▸ hposLog_int.sub hu_int, ?_⟩
  rw [hlog_eq]
  change Real.log ‖g 0‖ ≤ (2 * Real.pi)⁻¹ *
    ∫ t in (0 : ℝ)..(2 * Real.pi), (Real.posLog ‖unitDiscRadialLimit g t‖ - u t)
  rw [intervalIntegral.integral_sub hposLog_int hu_int]
  have h2pi_le : 2 * Real.pi * Real.log ‖g 0‖ ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖unitDiscRadialLimit g t‖) -
        ∫ t in (0 : ℝ)..(2 * Real.pi), u t := by linarith
  exact (le_div_iff₀' Real.two_pi_pos).mpr h2pi_le |>.trans_eq (by ring)

end MoebiusAndJensen

end PaperLib.SmirnovDomains

end
