module

public import PaperLib.NumberTheory.Pretentious.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroFree
import PaperLib.NumberTheory.Multiplicative.Pretentious.PrimeZetaStrip
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Vinogradov Prime-Zeta Cancellation and Halász Duality Bounds

This module proves two analytic estimates for prime logarithmic Dirichlet polynomials over
`Pretentious.primesInRange P Q` with `exp((log X)^(19/20)) ≤ P ≤ Q ≤ X`:

1. `PaperLib.Pretentious.exists_norm_sum_primesInRange_log_cpow_le`: a shifted Perron contour
   bound in the Vinogradov zero-free region (exponent `9/10`), giving
   `‖∑_{P < p ≤ Q} (log p) p^{-σ - iτ}‖ ≤ 2 / |τ| + C * exp(-c₀ * (log X)^(1/20))`
   uniformly for `1 ≤ σ ≤ 1 + 2 / log X` and `1 ≤ |τ| ≤ 4 X`.
2. `PaperLib.Pretentious.exists_sum_primeLogDirichletPoly_sq_le`: the Halász duality mean-square
   bound over 1-well-spaced vertical points `t i ∈ [-2 X, 2 X]`.

## Main declarations

* `PaperLib.Pretentious.exists_norm_sum_primesInRange_log_cpow_le`
* `PaperLib.Pretentious.exists_sum_primeLogDirichletPoly_sq_le`
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ComplexConjugate ArithmeticFunction

namespace PaperLib.Pretentious

/-! ### Section 1: Meromorphicity, Residues, and Elementary Integral Bounds -/

private lemma neg_logDeriv_riemannZeta_eq {z : ℂ} (hz1 : z ≠ 1) (hζ₁ : riemannZeta₁ z ≠ 0) :
    -logDeriv riemannZeta z = (z - 1)⁻¹ - logDeriv riemannZeta₁ z := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have h1 : logDeriv riemannZeta z = -(z - 1)⁻¹ + logDeriv riemannZeta₁ z := by
    rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1,
      riemannZeta_eq_inv_sub_mul hz1]
    field_simp [hsub, hζ₁]
  rw [h1]; ring

private lemma meromorphicAt_diffIntegrand {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (s w : ℂ) :
    MeromorphicAt (fun z : ℂ ↦
      (-logDeriv riemannZeta (z + s)) * (((x₂ : ℂ) ^ z - (x₁ : ℂ) ^ z) / z)) w := by
  have hmζ : MeromorphicAt (fun z : ℂ ↦ riemannZeta (z + s)) w := by
    have hgerm : (fun z : ℂ ↦ riemannZeta (z + s)) =ᶠ[𝓝[≠] w]
        fun z ↦ (z + s - 1)⁻¹ * riemannZeta₁ (z + s) := by
      by_cases hw : w + s = 1
      · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ w)
        exact riemannZeta_eq_inv_sub_mul (fun h ↦ hz (by linear_combination h - hw))
      · filter_upwards [nhdsWithin_le_nhds
          ((continuous_id.add continuous_const).continuousAt.eventually_ne hw)] with z hz
        exact riemannZeta_eq_inv_sub_mul hz
    have hζ₁ : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta₁ (z + s)) w :=
      (RiemannZeta.analyticAt_riemannZeta₁ (w + s)).comp (f := fun z : ℂ ↦ z + s)
        (analyticAt_id.add analyticAt_const)
    exact ((((analyticAt_id.add analyticAt_const).sub analyticAt_const).meromorphicAt.inv).mul
      hζ₁.meromorphicAt).congr hgerm.symm
  have hld : MeromorphicAt (fun z : ℂ ↦ logDeriv riemannZeta (z + s)) w := by
    rw [show (fun z : ℂ ↦ logDeriv riemannZeta (z + s)) =
        fun z ↦ deriv (fun u : ℂ ↦ riemannZeta (u + s)) z / riemannZeta (z + s) by
      ext z; rw [logDeriv_apply, deriv_comp_add_const]]
    exact hmζ.deriv.div hmζ
  have hp1 : AnalyticAt ℂ (fun z : ℂ ↦ (x₁ : ℂ) ^ z) w :=
    (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx₁.ne'))).analyticAt w
  have hp2 : AnalyticAt ℂ (fun z : ℂ ↦ (x₂ : ℂ) ^ z) w :=
    (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx₂.ne'))).analyticAt w
  exact hld.neg.mul ((hp2.sub hp1).meromorphicAt.div analyticAt_id.meromorphicAt)

private lemma residue_diffIntegrand_zero {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    {s : ℂ} (hs1 : s ≠ 1) (hζs : riemannZeta s ≠ 0) :
    TauCeti.Contour.residue (fun z : ℂ ↦
      (-logDeriv riemannZeta (z + s)) * (((x₂ : ℂ) ^ z - (x₁ : ℂ) ^ z) / z)) 0 = 0 := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_diffIntegrand hx₁ hx₂ s 0) ?_
  have hld_an : AnalyticAt ℂ (fun z : ℂ ↦ logDeriv riemannZeta (z + s)) 0 := by
    have h1 : AnalyticAt ℂ (logDeriv riemannZeta) (0 + s) := by
      rw [zero_add]; exact AnalyticAt.logDeriv (analyticOn_riemannZeta s hs1) hζs
    exact h1.comp (f := fun z : ℂ ↦ z + s) (analyticAt_id.add analyticAt_const)
  have hpow_cont : ContinuousAt (fun z : ℂ ↦ (x₂ : ℂ) ^ z - (x₁ : ℂ) ^ z) 0 :=
    ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx₂.ne'))).continuous.continuousAt).sub
      ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx₁.ne'))).continuous.continuousAt)
  have hprod : ContinuousAt (fun z : ℂ ↦ (-logDeriv riemannZeta (z + s)) *
      ((x₂ : ℂ) ^ z - (x₁ : ℂ) ^ z)) 0 := hld_an.neg.continuousAt.mul hpow_cont
  have hlim : Tendsto (fun z : ℂ ↦ (-logDeriv riemannZeta (z + s)) * ((x₂ : ℂ) ^ z - (x₁ : ℂ) ^ z))
      (𝓝[≠] 0) (𝓝 0) := by
    have h := hprod.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    simpa only [Complex.cpow_zero, sub_self, mul_zero] using h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp only [sub_zero]; field_simp [hz]

private lemma residue_diffIntegrand_pole {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    {s : ℂ} (h1s : 1 - s ≠ 0) :
    TauCeti.Contour.residue (fun z : ℂ ↦
      (-logDeriv riemannZeta (z + s)) * (((x₂ : ℂ) ^ z - (x₁ : ℂ) ^ z) / z)) (1 - s) =
      ((x₂ : ℂ) ^ (1 - s) - (x₁ : ℂ) ^ (1 - s)) / (1 - s) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_diffIntegrand hx₁ hx₂ s (1 - s)) ?_
  have hlog1 : AnalyticAt ℂ (logDeriv riemannZeta₁) ((1 - s) + s) := by
    rw [sub_add_cancel]
    exact AnalyticAt.logDeriv (RiemannZeta.analyticAt_riemannZeta₁ 1)
      (by rw [riemannZeta₁_one]; exact one_ne_zero)
  have hcomp_cont : ContinuousAt (fun z : ℂ ↦ 1 - (z + s - 1) * logDeriv riemannZeta₁ (z + s))
      (1 - s) :=
    continuousAt_const.sub (((continuousAt_id.add continuousAt_const).sub continuousAt_const).mul
      (hlog1.continuousAt.comp (f := fun z : ℂ ↦ z + s) (continuousAt_id.add continuousAt_const)))
  have hpow_cont : ContinuousAt (fun z : ℂ ↦ ((x₂ : ℂ) ^ z - (x₁ : ℂ) ^ z) / z) (1 - s) :=
    (((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx₂.ne'))).continuous.continuousAt).sub
      ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx₁.ne'))).continuous.continuousAt)).div continuousAt_id h1s
  have hprod : ContinuousAt (fun z : ℂ ↦ (1 - (z + s - 1) * logDeriv riemannZeta₁ (z + s)) *
      (((x₂ : ℂ) ^ z - (x₁ : ℂ) ^ z) / z)) (1 - s) := hcomp_cont.mul hpow_cont
  have hlim : Tendsto (fun z : ℂ ↦ (1 - (z + s - 1) * logDeriv riemannZeta₁ (z + s)) *
      (((x₂ : ℂ) ^ z - (x₁ : ℂ) ^ z) / z)) (𝓝[≠] (1 - s))
      (𝓝 (((x₂ : ℂ) ^ (1 - s) - (x₁ : ℂ) ^ (1 - s)) / (1 - s))) := by
    have h := hprod.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1 - s}ᶜ : Set ℂ)))
    rwa [show (1 - ((1 - s) + s - 1) * logDeriv riemannZeta₁ ((1 - s) + s)) *
        (((x₂ : ℂ) ^ (1 - s) - (x₁ : ℂ) ^ (1 - s)) / (1 - s)) =
        ((x₂ : ℂ) ^ (1 - s) - (x₁ : ℂ) ^ (1 - s)) / (1 - s) by ring_nf] at h
  refine hlim.congr' ?_
  have hne0 : ∀ᶠ z in 𝓝[≠] (1 - s), riemannZeta₁ (z + s) ≠ 0 := by
    have hcont : ContinuousAt (fun z : ℂ ↦ z + s) (1 - s) :=
      continuousAt_id.add continuousAt_const
    have hadd : Tendsto (fun z : ℂ ↦ z + s) (𝓝 (1 - s)) (𝓝 1) := by
      simpa only [sub_add_cancel] using hcont.tendsto
    exact (hadd.eventually riemannZeta₁_ne_zero_of_near_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hne0] with z (hz : z ≠ 1 - s) hζ₁
  have hzs1 : z + s ≠ 1 := fun h ↦ hz (by linear_combination h)
  have hsub : z + s - 1 ≠ 0 := sub_ne_zero.mpr hzs1
  rw [show z - (1 - s) = z + s - 1 by ring, neg_logDeriv_riemannZeta_eq hzs1 hζ₁]
  field_simp [hsub]

private lemma integral_inv_add_abs_eq {r U : ℝ} (hr : 0 < r) (hU : 0 < U) :
    ∫ y in (-U)..U, (1 : ℝ) / (r + |y|) = 2 * Real.log (1 + U / r) := by
  have hcont : Continuous (fun y : ℝ ↦ (1 : ℝ) / (r + |y|)) :=
    continuous_const.div (continuous_const.add continuous_abs)
      (fun y ↦ (by linarith [abs_nonneg y] : (0 : ℝ) < r + |y|).ne')
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-U) 0)
    (hcont.intervalIntegrable 0 U)]
  have hneg : ∫ y in (-U)..(0 : ℝ), (1 : ℝ) / (r + |y|) =
      ∫ y in (0 : ℝ)..U, (1 : ℝ) / (r + |y|) := by
    have h := intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦ (1 : ℝ) / (r + |y|))
      (a := 0) (b := U)
    simpa only [neg_zero, abs_neg] using h.symm
  have hpos : ∫ y in (0 : ℝ)..U, (1 : ℝ) / (r + |y|) = Real.log (1 + U / r) := by
    have hcongr : ∫ y in (0 : ℝ)..U, (1 : ℝ) / (r + |y|) = ∫ y in (0 : ℝ)..U, (r + y)⁻¹ :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hU.le] at hy; rw [abs_of_nonneg hy.1, one_div]
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y ↦ Real.log (r + y)) (f' := fun y ↦ (r + y)⁻¹)
      (fun y hy ↦ by
        rw [Set.uIcc_of_le hU.le] at hy
        simpa using ((hasDerivAt_id y).const_add r).log (by linarith [hy.1] : r + y ≠ 0))
      ((continuousOn_const.add continuousOn_id).inv₀ (fun y hy ↦ by
        rw [Set.uIcc_of_le hU.le] at hy; exact (by linarith [hy.1] : r + y ≠ 0))).intervalIntegrable
    rw [hftc, add_zero, ← Real.log_div (by linarith) hr.ne', add_div, div_self hr.ne']
  rw [hneg, hpos]; ring

private lemma rpow_mul_exp_neg_le {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) :
    u ^ 60 * Real.exp (-c * u) ≤ ((60 : ℕ).factorial : ℝ) / c ^ 60 := by
  have h1 := mul_le_mul_of_nonneg_right
    (Real.pow_div_factorial_le_exp (c * u) (by positivity) 60) (Real.exp_pos (-c * u)).le
  rw [← Real.exp_add, show c * u + -c * u = 0 by ring, Real.exp_zero, mul_pow] at h1
  have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < ((60 : ℕ).factorial : ℝ))).mp (by
    calc c ^ 60 * (u ^ 60 * Real.exp (-c * u)) / ((60 : ℕ).factorial : ℝ)
        = c ^ 60 * u ^ 60 / ((60 : ℕ).factorial : ℝ) * Real.exp (-c * u) := by ring
      _ ≤ 1 := h1)
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < c ^ 60)).mpr (by linarith)

/-! ### Section 2: Contour-Shift Edge Bounds and Prime-Zeta Cancellation -/

private lemma perron_diff_bound {C_per X σ τ U : ℝ} {m₁ m₂ : ℕ}
    (hper : ∀ {X σ τ U : ℝ} {m : ℕ}, 10 ≤ X → 1 ≤ σ → 2 ≤ U → 2 ≤ m → (m : ℝ) ≤ X →
      let s : ℂ := (σ : ℂ) + Complex.I * (τ : ℂ)
      let x : ℝ := (m : ℝ) + 1 / 2
      let c : ℝ := 1 / Real.log X
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-U)..U, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I + s)) *
            TauCeti.perronIntegrand x c t) -
        ∑ n ∈ Finset.Ico 1 (m + 1), ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
        C_per * ((Real.log X) ^ 2 / U))
    (hX10 : 10 ≤ X) (hσ_lo : 1 ≤ σ) (hU_ge2 : 2 ≤ U)
    (hm₁_ge2 : 2 ≤ m₁) (hm₂_ge2 : 2 ≤ m₂) (hm₁_leX : (m₁ : ℝ) ≤ X) (hm₂_leX : (m₂ : ℝ) ≤ X)
    (hfl : m₁ < m₂) :
    let s : ℂ := (σ : ℂ) + Complex.I * (τ : ℂ)
    let x₁ : ℝ := (m₁ : ℝ) + 1 / 2
    let x₂ : ℝ := (m₂ : ℝ) + 1 / 2
    let c : ℝ := 1 / Real.log X
    let F : ℂ → ℂ := fun w ↦ (-logDeriv riemannZeta (w + s)) * (((x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w) / w)
    ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-U)..U, F ((c : ℂ) + (t : ℂ) * I)) -
      ∑ n ∈ Finset.Ioc m₁ m₂, ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      2 * C_per * ((Real.log X) ^ 2 / U) := by
  intro s x₁ x₂ c F
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hc_pos : 0 < c := by positivity
  have hx₁_pos : 0 < x₁ := by dsimp only [x₁]; positivity
  have hx₂_pos : 0 < x₂ := by dsimp only [x₂]; positivity
  have hper₂ := hper (τ := τ) hX10 hσ_lo hU_ge2 hm₂_ge2 hm₂_leX
  have hper₁ := hper (τ := τ) hX10 hσ_lo hU_ge2 hm₁_ge2 hm₁_leX
  have hIoc_eq : ∑ n ∈ Finset.Ioc m₁ m₂, ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Ico 1 (m₂ + 1), ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) -
      (∑ n ∈ Finset.Ico 1 (m₁ + 1), ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) := by
    have hU_set : Finset.Ico 1 (m₂ + 1) = Finset.Ico 1 (m₁ + 1) ∪ Finset.Ioc m₁ m₂ := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Ioc]; omega
    have hD_set : Disjoint (Finset.Ico 1 (m₁ + 1)) (Finset.Ioc m₁ m₂) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hU_set, Finset.sum_union hD_set, add_sub_cancel_left]
  have hcont : ∀ x : ℝ, 0 < x →
      ContinuousOn (fun t : ℝ ↦ (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I + s)) *
        TauCeti.perronIntegrand x c t) (Set.uIcc (-U) U) := fun x hx t _ ↦ by
    have hre : 1 < ((c : ℂ) + (t : ℂ) * I + s).re := by
      simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, ofReal_im, I_im, mul_zero, sub_self,
        add_zero, s]
      linarith
    have hne1 : (c : ℂ) + (t : ℂ) * I + s ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp only [one_re] at this; linarith
    have hlin1 : ContinuousAt (fun u : ℝ ↦ (c : ℂ) + (u : ℂ) * I) t :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hlin2 : ContinuousAt (fun u : ℝ ↦ (c : ℂ) + (u : ℂ) * I + s) t :=
      hlin1.add continuousAt_const
    have hld_c : ContinuousAt (fun u : ℝ ↦ -logDeriv riemannZeta ((c : ℂ) + (u : ℂ) * I + s)) t :=
      ((AnalyticAt.logDeriv (analyticOn_riemannZeta _ hne1)
        (riemannZeta_ne_zero_of_one_lt_re hre)).neg.continuousAt).comp
        (f := fun u : ℝ ↦ (c : ℂ) + (u : ℂ) * I + s) hlin2
    have hne0 : (c : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
      have h0 := congrArg Complex.re h
      simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, ofReal_im, I_im, mul_zero, sub_self,
        add_zero, zero_re] at h0
      linarith
    have hper_c : ContinuousAt (fun u : ℝ ↦ TauCeti.perronIntegrand x c u) t := by
      have hfun : (fun u : ℝ ↦ TauCeti.perronIntegrand x c u) =
          fun u : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + (u : ℂ) * I) / ((c : ℂ) + (u : ℂ) * I) :=
        funext fun u ↦ TauCeti.perronIntegrand_def x c u
      rw [hfun]
      exact (((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).comp hlin1).div hlin1 hne0
    exact (hld_c.mul hper_c).continuousWithinAt
  have hsub_int : (∫ t in (-U)..U, F ((c : ℂ) + (t : ℂ) * I)) =
      (∫ t in (-U)..U, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I + s)) *
        TauCeti.perronIntegrand x₂ c t) -
      (∫ t in (-U)..U, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I + s)) *
        TauCeti.perronIntegrand x₁ c t) := by
    rw [← intervalIntegral.integral_sub ((hcont x₂ hx₂_pos).intervalIntegrable)
      ((hcont x₁ hx₁_pos).intervalIntegrable)]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp only [F, TauCeti.perronIntegrand_def]; ring
  rw [hsub_int, hIoc_eq]
  set A₂ := ∫ t in (-U)..U,
    (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I + s)) * TauCeti.perronIntegrand x₂ c t
  set A₁ := ∫ t in (-U)..U,
    (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I + s)) * TauCeti.perronIntegrand x₁ c t
  set B₂ := ∑ n ∈ Finset.Ico 1 (m₂ + 1), ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-s)
  set B₁ := ∑ n ∈ Finset.Ico 1 (m₁ + 1), ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-s)
  rw [show ((2 * π : ℝ) : ℂ)⁻¹ * (A₂ - A₁) - (B₂ - B₁) =
      (((2 * π : ℝ) : ℂ)⁻¹ * A₂ - B₂) - (((2 * π : ℝ) : ℂ)⁻¹ * A₁ - B₁) by ring]
  exact (norm_sub_le _ _).trans (by linarith)

private lemma rect_contour_decomp {X x₁ x₂ σ τ a c U T r : ℝ}
    (hx₁_ge1 : 1 ≤ x₁) (hx₂_ge1 : 1 ≤ x₂)
    (hσ_lo : 1 ≤ σ) (hτ_lo : 1 ≤ |τ|) (hτ_hi : |τ| ≤ 4 * X)
    (hc_pos : 0 < c) (hU_pos : 0 < U) (hr_pos : 0 < r)
    (ha_eq : a = 1 - σ - r) (hT_eq : T = 4 * X + U) (hU_sep : (1 / 2 : ℝ) ≤ |U - (|τ|)|)
    (hzf₁ : ∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → riemannZeta₁ w ≠ 0) :
    let s : ℂ := (σ : ℂ) + Complex.I * (τ : ℂ)
    let F : ℂ → ℂ := fun w ↦ (-logDeriv riemannZeta (w + s)) * (((x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w) / w)
    let R_sum : ℂ := if |τ| < U then ((x₂ : ℂ) ^ (1 - s) - (x₁ : ℂ) ^ (1 - s)) / (1 - s) else 0
    ((2 * π : ℝ) : ℂ)⁻¹ * (∫ y in (-U)..U, F ((c : ℂ) + (y : ℂ) * I)) =
      R_sum + (2 * (π : ℂ) * I)⁻¹ *
        ((∫ u in a..c, F ((u : ℂ) + (U : ℂ) * I)) -
          (∫ u in a..c, F ((u : ℂ) + ((-U : ℝ) : ℂ) * I)) +
          I * (∫ y in (-U)..U, F ((a : ℂ) + (y : ℂ) * I))) := by
  intro s F R_sum
  have hx₁_pos : 0 < x₁ := by linarith
  have hx₂_pos : 0 < x₂ := by linarith
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = τ := by simp [s]
  have ha_neg : a < 0 := by linarith
  set z_bl : ℂ := (a : ℂ) - (U : ℂ) * I
  set w_tr : ℂ := (c : ℂ) + (U : ℂ) * I
  have hz_re : z_bl.re = a := by simp [z_bl]
  have hz_im : z_bl.im = -U := by simp [z_bl]
  have hw_re : w_tr.re = c := by simp [w_tr]
  have hw_im : w_tr.im = U := by simp [w_tr]
  set V : Set ℂ := Set.Ioo (a - r) (c + 1) ×ℂ Set.Ioo (-(U + 1)) (U + 1)
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ V := fun w hw ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hw
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
      ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  set S_all : Finset ℂ := {0, 1 - s}
  have h1s_ne0 : 1 - s ≠ 0 := fun h ↦ by
    have h0 := congrArg Complex.im h
    simp only [sub_im, one_im, hs_im, zero_sub, zero_im, neg_eq_zero] at h0
    rw [h0, abs_zero] at hτ_lo; norm_num at hτ_lo
  have hF_diff : DifferentiableOn ℂ F (V \ (S_all : Set ℂ)) := fun w ⟨hwV, hwS⟩ ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hwV
    have hw0 : w ≠ 0 := fun h ↦ hwS (Finset.mem_coe.mpr (by rw [h]; simp [S_all]))
    have hws1 : w + s ≠ 1 := fun h ↦ hwS (Finset.mem_coe.mpr (by
      rw [show w = 1 - s by linear_combination h]; simp [S_all]))
    have hws_re : 1 - 3 * r ≤ (w + s).re := by simp only [add_re, hs_re]; linarith [hwV.1.1]
    have hws_im : |(w + s).im| ≤ T + 1 := by
      simp only [add_im, hs_im]
      calc |w.im + τ| ≤ |w.im| + |τ| := abs_add_le _ _
        _ ≤ (U + 1) + 4 * X := by linarith [abs_le.mpr ⟨hwV.2.1.le, hwV.2.2.le⟩]
        _ = T + 1 := by linarith
    have hζ_ne : riemannZeta (w + s) ≠ 0 :=
      (RiemannZeta.riemannZeta₁_eq_zero_iff hws1).not.mp (hzf₁ (w + s) hws_re hws_im)
    have hld_d : DifferentiableAt ℂ (fun z : ℂ ↦ -logDeriv riemannZeta (z + s)) w :=
      (((AnalyticAt.logDeriv (analyticOn_riemannZeta _ hws1) hζ_ne).neg).comp
        (f := fun z : ℂ ↦ z + s) (analyticAt_id.add analyticAt_const)).differentiableAt
    have hp1 : DifferentiableAt ℂ (fun z : ℂ ↦ (x₁ : ℂ) ^ z) w :=
      (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx₁_pos.ne'))) w
    have hp2 : DifferentiableAt ℂ (fun z : ℂ ↦ (x₂ : ℂ) ^ z) w :=
      (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx₂_pos.ne'))) w
    exact (hld_d.mul ((hp2.sub hp1).div differentiableAt_id hw0)).differentiableWithinAt
  have hfront_off : ∀ w ∈ frontier (Complex.Rectangle z_bl w_tr), w ∉ (S_all : Set ℂ) := by
    intro w hw hmem
    rw [Complex.frontier_rectangle, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hw
    simp only [S_all, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, zero_re, zero_im] at hw
      rcases hw with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> linarith
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, sub_re, one_re, hs_re, sub_im, one_im, hs_im, zero_sub] at hw
      rcases hw with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · have h1 : |τ| = U := by rw [← abs_neg τ, him, abs_neg, abs_of_pos hU_pos]
        rw [h1, sub_self, abs_zero] at hU_sep; norm_num at hU_sep
      · have h1 : |τ| = U := by rw [← abs_neg τ, him, abs_of_pos hU_pos]
        rw [h1, sub_self, abs_zero] at hU_sep; norm_num at hU_sep
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff
    (fun w _ _ ↦ meromorphicAt_diffIntegrand hx₁_pos hx₂_pos s w)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hsum_res_eq : (∑ p ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 p *
        TauCeti.Contour.residue F p) = R_sum := by
    rw [show S_all = insert (0 : ℂ) {1 - s} from rfl, Finset.sum_insert (by simp [h1s_ne0.symm]),
      Finset.sum_singleton, residue_diffIntegrand_zero hx₁_pos hx₂_pos
        (fun h ↦ h1s_ne0 (by rw [h, sub_self]))
        (riemannZeta_ne_zero_of_one_le_re (by rw [hs_re]; exact hσ_lo)), mul_zero, zero_add]
    dsimp only [R_sum]
    split_ifs with hτU
    · have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 (1 - s) = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, Set.mem_Ioo, Set.mem_Ioo]
          simp only [sub_re, one_re, hs_re, sub_im, one_im, hs_im, zero_sub]
          have h1 := abs_lt.mp hτU
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
      rw [hw1, one_mul, residue_diffIntegrand_pole hx₁_pos hx₂_pos h1s_ne0]
    · push Not at hτU
      have hgt : U < |τ| := lt_of_le_of_ne hτU fun hEq ↦ by
        rw [hEq, sub_self, abs_zero] at hU_sep; norm_num at hU_sep
      have hnotRect : 1 - s ∉ Complex.Rectangle z_bl w_tr := fun hmem ↦ by
        rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
          Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
        have h := hmem.2; simp only [sub_im, one_im, hs_im, zero_sub, Set.mem_Icc] at h
        have hle : |τ| ≤ U := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnotRect, zero_mul]
  have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun w hw ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hw), hfront_off w hw⟩)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int; rw [hrect_int, hsum_res_eq] at hres
  set I_bot : ℂ := ∫ u in a..c, F ((u : ℂ) + ((-U : ℝ) : ℂ) * I)
  set I_top : ℂ := ∫ u in a..c, F ((u : ℂ) + (U : ℂ) * I)
  set I_left : ℂ := ∫ y in (-U)..U, F ((a : ℂ) + (y : ℂ) * I)
  set I_right : ℂ := ∫ y in (-U)..U, F ((c : ℂ) + (y : ℂ) * I)
  have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hI_right : I * I_right = 2 * (π : ℂ) * I * R_sum + (I_top - I_bot + I * I_left) := by
    have hres' : I_bot - I_top + I * I_right - I * I_left = 2 * (π : ℂ) * I * R_sum := by
      simpa only [I_bot, I_top, I_left, I_right, R_sum, smul_eq_mul, ofReal_neg] using hres
    linear_combination hres'
  have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) hI_right
  have hlhs : (2 * (π : ℂ) * I)⁻¹ * (I * I_right) = ((2 * π : ℝ) : ℂ)⁻¹ * I_right := by
    push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hlhs, mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul; exact hmul

private lemma rect_horizontal_bound {C_ld X x₁ x₂ σ τ a c U T r y : ℝ}
    (hC_ld : 0 < C_ld) (hX10 : 10 ≤ X) (hlogX_ge3 : 3 ≤ Real.log X)
    (hx₁_ge2 : 2 ≤ x₁) (hx₁_le : x₁ ≤ X + 1) (hx₂_ge2 : 2 ≤ x₂) (hx₂_le : x₂ ≤ X + 1)
    (hσ_lo : 1 ≤ σ) (hσ_hi : σ ≤ 1 + 2 / Real.log X) (hτ_hi : |τ| ≤ 4 * X)
    (hc_eq : c = 1 / Real.log X) (hU_ge2 : 2 ≤ U) (hr_pos : 0 < r) (hr_le : r ≤ 1 / 20)
    (ha_eq : a = 1 - σ - r) (hT_eq : T = 4 * X + U)
    (hlogT4_le : Real.log (T + 4) ≤ 2 * Real.log X) (hU_sep : (1 / 2 : ℝ) ≤ |U - (|τ|)|)
    (hyU : |y| = U)
    (hzf₁ : ∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → riemannZeta₁ w ≠ 0)
    (hld₁ : ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ 2 → |z.im| ≤ T →
      ‖logDeriv riemannZeta₁ z‖ ≤ C_ld * (Real.log (T + 4)) ^ 2) :
    let s : ℂ := (σ : ℂ) + Complex.I * (τ : ℂ)
    let F : ℂ → ℂ := fun w ↦ (-logDeriv riemannZeta (w + s)) * (((x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w) / w)
    ‖∫ u in a..c, F ((u : ℂ) + (y : ℂ) * I)‖ ≤
      (2 * (2 + C_ld) * 4 * (2 * Real.exp 2)) * ((Real.log X) ^ 2 / U) := by
  intro s F
  have hU_pos : 0 < U := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hc_pos : 0 < c := by rw [hc_eq]; positivity
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = τ := by simp [s]
  have hbd_pt : ∀ u ∈ Set.uIoc a c,
      ‖F ((u : ℂ) + (y : ℂ) * I)‖ ≤
        ((2 + C_ld) * 4 * (2 * Real.exp 2)) * ((Real.log X) ^ 2 / U) := by
    intro u hu; rw [Set.uIoc_of_le (by linarith)] at hu
    set w : ℂ := (u : ℂ) + (y : ℂ) * I
    have hw_re : w.re = u := by simp [w]
    have hw_im : w.im = y := by simp [w]
    have hws_re_lo : 1 - r ≤ (w + s).re := by simp [w, s]; linarith [hu.1]
    have hws_re_hi : (w + s).re ≤ 2 := by
      have h3 : 3 / Real.log X ≤ 1 := (div_le_one hlogX_pos).mpr hlogX_ge3
      simp only [add_re, hw_re, hs_re]
      linarith [hu.2, show 1 / Real.log X + 2 / Real.log X = 3 / Real.log X by ring]
    have hws_im : |(w + s).im| ≤ T := by
      simp only [add_im, hw_im, hs_im]
      exact (abs_add_le y τ).trans (by linarith)
    have hyτ : (1 / 2 : ℝ) ≤ |y + τ| := by
      rcases eq_or_eq_neg_of_abs_eq hyU with hy | hy
      · rw [hy]
        rcases le_or_gt 0 τ with hτ0 | hτ0
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rwa [show U + τ = U - |τ| by rw [abs_of_neg hτ0]; ring]
      · rw [hy]
        rcases le_or_gt 0 τ with hτ0 | hτ0
        · rwa [show |-U + τ| = |U - (|τ|)| by
            rw [abs_of_nonneg hτ0, ← abs_neg (-U + τ)]; ring_nf]
        · have h1 : |-U + τ| = U + |τ| := by
            rw [abs_of_neg (by linarith), abs_of_neg hτ0]; ring
          rw [h1]; linarith [abs_nonneg τ]
    have hws1 : w + s ≠ 1 := fun h ↦ by
      have h0 := congrArg Complex.im h
      simp only [add_im, hw_im, hs_im, one_im] at h0
      rw [h0, abs_zero] at hyτ; norm_num at hyτ
    have hld_bd : ‖-logDeriv riemannZeta (w + s)‖ ≤ (2 + C_ld) * 4 * (Real.log X) ^ 2 := by
      rw [neg_logDeriv_riemannZeta_eq hws1 (hzf₁ (w + s) (by linarith) (by linarith))]
      have h1 : ‖(w + s - 1)⁻¹‖ ≤ 2 := by
        rw [norm_inv]
        have hge : (1 / 2 : ℝ) ≤ ‖w + s - 1‖ := by
          have him := Complex.abs_im_le_norm (w + s - 1)
          simp only [sub_im, add_im, hw_im, hs_im, one_im, sub_zero] at him
          linarith
        exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
      have hlogT4_nn : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
      have h2 : ‖logDeriv riemannZeta₁ (w + s)‖ ≤ C_ld * (2 * Real.log X) ^ 2 :=
        (hld₁ (w + s) hws_re_lo hws_re_hi hws_im).trans (by gcongr)
      exact (norm_sub_le _ _).trans (by nlinarith)
    have hpow_bd : ‖(x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w‖ ≤ 2 * Real.exp 2 := by
      have hxc : ∀ x : ℝ, 2 ≤ x → x ≤ X + 1 → ‖(x : ℂ) ^ w‖ ≤ Real.exp 2 := fun x hx2 hxX ↦ by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hw_re]
        calc x ^ u ≤ x ^ c := Real.rpow_le_rpow_of_exponent_le (by linarith) hu.2
          _ ≤ (X ^ 2) ^ c := Real.rpow_le_rpow (by linarith) (by nlinarith) hc_pos.le
          _ = Real.exp 2 := by
              rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, Nat.cast_ofNat, hc_eq]
              field_simp [hlogX_pos.ne']
      exact (norm_sub_le _ _).trans (by linarith [hxc x₂ hx₂_ge2 hx₂_le, hxc x₁ hx₁_ge2 hx₁_le])
    have hden_ge : U ≤ ‖w‖ := by have := Complex.abs_im_le_norm w; rwa [hw_im, hyU] at this
    dsimp only [F]; rw [norm_mul, norm_div]
    calc ‖-logDeriv riemannZeta (w + s)‖ * (‖(x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w‖ / ‖w‖)
        ≤ ((2 + C_ld) * 4 * (Real.log X) ^ 2) * ((2 * Real.exp 2) / U) :=
          mul_le_mul hld_bd (div_le_div₀ (by positivity) hpow_bd hU_pos hden_ge)
            (by positivity) (by positivity)
      _ = ((2 + C_ld) * 4 * (2 * Real.exp 2)) * ((Real.log X) ^ 2 / U) := by ring
  have hlen : |c - a| ≤ 2 := by
    rw [abs_of_nonneg (by linarith)]
    have h3 : 3 / Real.log X ≤ 1 := (div_le_one hlogX_pos).mpr hlogX_ge3
    linarith [show 1 / Real.log X + 2 / Real.log X = 3 / Real.log X by ring]
  calc ‖∫ u in a..c, F ((u : ℂ) + (y : ℂ) * I)‖
      ≤ ((2 + C_ld) * 4 * (2 * Real.exp 2)) * ((Real.log X) ^ 2 / U) * |c - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
    _ ≤ ((2 + C_ld) * 4 * (2 * Real.exp 2)) * ((Real.log X) ^ 2 / U) * 2 := by gcongr
    _ = (2 * (2 + C_ld) * 4 * (2 * Real.exp 2)) * ((Real.log X) ^ 2 / U) := by ring

private lemma rect_left_bound {c_zf c₁ C_ld X P x₁ x₂ σ τ a U T r : ℝ}
    (hc_zf : 0 < c_zf) (hc₁_pos : 0 < c₁) (hC_ld : 0 < C_ld)
    (hX10 : 10 ≤ X) (hlogX_ge3 : 3 ≤ Real.log X)
    (hP : Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) ≤ P) (hP4 : 4 ≤ P)
    (hx₁_ge : P / 2 ≤ x₁) (hx₂_ge : P / 2 ≤ x₂)
    (hσ_lo : 1 ≤ σ) (hτ_hi : |τ| ≤ 4 * X)
    (hU_pos : 0 < U) (hU_leX : U ≤ X) (hr_pos : 0 < r) (hr_le : r ≤ 1 / 20)
    (hr_eq : r = c_zf / (Real.log (T + 4)) ^ (9 / 10 : ℝ))
    (hr_lo : c₁ / (Real.log X) ^ (9 / 10 : ℝ) ≤ r)
    (ha_eq : a = 1 - σ - r) (hT_eq : T = 4 * X + U)
    (hlogT4_ge1 : 1 ≤ Real.log (T + 4)) (hlogT4_le : Real.log (T + 4) ≤ 2 * Real.log X)
    (hpoly_X : 1 + 2 * X * (2 * Real.log X) / c_zf ≤ X ^ 3)
    (hzf₁ : ∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → riemannZeta₁ w ≠ 0)
    (hld₁ : ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ 2 → |z.im| ≤ T →
      ‖logDeriv riemannZeta₁ z‖ ≤ C_ld * (Real.log (T + 4)) ^ 2) :
    let s : ℂ := (σ : ℂ) + Complex.I * (τ : ℂ)
    let F : ℂ → ℂ := fun w ↦ (-logDeriv riemannZeta (w + s)) * (((x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w) / w)
    ‖∫ y in (-U)..U, F ((a : ℂ) + (y : ℂ) * I)‖ ≤
      ((1 / c_zf + C_ld) * 4 * 48) *
        ((Real.log X) ^ 3 * Real.exp (-c₁ * (Real.log X) ^ (1 / 20 : ℝ))) := by
  intro s F
  have hlogX_pos : 0 < Real.log X := by linarith
  have hs_im : s.im = τ := by simp [s]
  have ha_neg : a < 0 := by linarith
  have hx₁_pos : 0 < x₁ := by linarith
  have hx₂_pos : 0 < x₂ := by linarith
  have hPr : P ^ (-r) ≤ Real.exp (-c₁ * (Real.log X) ^ (1 / 20 : ℝ)) := by
    have hlogP : (Real.log X) ^ (19 / 20 : ℝ) ≤ Real.log P :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hP)
    rw [Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.mpr ?_
    have hprod : c₁ * (Real.log X) ^ (1 / 20 : ℝ) ≤ r * Real.log P := by
      calc c₁ * (Real.log X) ^ (1 / 20 : ℝ)
          = (c₁ / (Real.log X) ^ (9 / 10 : ℝ)) * (Real.log X) ^ (19 / 20 : ℝ) := by
            rw [show (19 / 20 : ℝ) = 9 / 10 + 1 / 20 by norm_num, Real.rpow_add hlogX_pos]
            field_simp [(Real.rpow_pos_of_pos hlogX_pos _).ne']
        _ ≤ r * Real.log P := mul_le_mul hr_lo hlogP (by positivity) hr_pos.le
    linarith
  have hpow_left : ∀ x : ℝ, P / 2 ≤ x →
      x ^ a ≤ 2 * Real.exp (-c₁ * (Real.log X) ^ (1 / 20 : ℝ)) := by
    intro x hx
    calc x ^ a ≤ x ^ (-r) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (P / 2) ^ (-r) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by linarith) hx hr_pos.le)
      _ = (2 : ℝ) ^ r * P ^ (-r) := by
          rw [Real.div_rpow (by linarith : 0 ≤ P) (by norm_num),
            show (2 : ℝ) ^ (-r) = ((2 : ℝ) ^ r)⁻¹ from Real.rpow_neg (by norm_num) r,
            div_inv_eq_mul, mul_comm]
      _ ≤ 2 * Real.exp (-c₁ * (Real.log X) ^ (1 / 20 : ℝ)) :=
          mul_le_mul ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq
            (Real.rpow_one 2)) hPr (Real.rpow_nonneg (by linarith) _) (by norm_num)
  have hle_int : ‖∫ y in (-U)..U, F ((a : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y in (-U)..U, (((1 / c_zf + C_ld) * 4 * (Real.log X) ^ 2) *
        (8 * Real.exp (-c₁ * (Real.log X) ^ (1 / 20 : ℝ)))) * (1 / (r + |y|)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
      ((continuous_const.mul (continuous_const.div (continuous_const.add continuous_abs)
        (fun y ↦ (by linarith [abs_nonneg y] : (0 : ℝ) < r + |y|).ne'))).intervalIntegrable _ _)
    filter_upwards with y hy
    have hy_abs : |y| ≤ U := abs_le.mpr ⟨hy.1.le, hy.2⟩
    set w : ℂ := (a : ℂ) + (y : ℂ) * I
    have hw_re : w.re = a := by simp [w]
    have hw_im : w.im = y := by simp [w]
    have hws_re : (w + s).re = 1 - r := by simp [w, s, ha_eq]; ring
    have hws_im : |(w + s).im| ≤ T := by
      simp only [add_im, hw_im, hs_im]; exact (abs_add_le y τ).trans (by linarith)
    have hws1 : w + s ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; rw [hws_re, one_re] at this; linarith
    have hld_bd : ‖-logDeriv riemannZeta (w + s)‖ ≤ (1 / c_zf + C_ld) * 4 * (Real.log X) ^ 2 := by
      rw [neg_logDeriv_riemannZeta_eq hws1 (hzf₁ (w + s) (by linarith) (by linarith))]
      have h1 : ‖(w + s - 1)⁻¹‖ ≤ 1 / r := by
        rw [norm_inv, one_div]
        refine inv_anti₀ hr_pos ?_
        have hre := Complex.abs_re_le_norm (w + s - 1)
        rw [sub_re, hws_re, one_re, show 1 - r - 1 = -r by ring, abs_neg,
          abs_of_pos hr_pos] at hre
        exact hre
      have hinv_r : 1 / r ≤ (1 / c_zf) * (2 * Real.log X) ^ 2 := by
        rw [hr_eq, one_div_div]
        have hL9 : (Real.log (T + 4)) ^ (9 / 10 : ℝ) ≤ (2 * Real.log X) ^ 2 := by
          have h1' := Real.rpow_le_rpow_of_exponent_le hlogT4_ge1
            (show (9 / 10 : ℝ) ≤ 2 by norm_num)
          rw [show (Real.log (T + 4)) ^ (2 : ℝ) = (Real.log (T + 4)) ^ 2 by norm_cast] at h1'
          exact h1'.trans (by gcongr)
        calc (Real.log (T + 4)) ^ (9 / 10 : ℝ) / c_zf
            = (1 / c_zf) * (Real.log (T + 4)) ^ (9 / 10 : ℝ) := by ring
          _ ≤ (1 / c_zf) * (2 * Real.log X) ^ 2 := by gcongr
      have h2 : ‖logDeriv riemannZeta₁ (w + s)‖ ≤ C_ld * (2 * Real.log X) ^ 2 :=
        (hld₁ (w + s) (by linarith) (by linarith) hws_im).trans (by gcongr)
      exact (norm_sub_le _ _).trans (by linarith)
    have hpow_diff : ‖(x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w‖ ≤
        4 * Real.exp (-c₁ * (Real.log X) ^ (1 / 20 : ℝ)) :=
      (norm_sub_le _ _).trans (by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₂_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hx₁_pos, hw_re]
        linarith [hpow_left x₂ hx₂_ge, hpow_left x₁ hx₁_ge])
    have hden : (r + |y|) / 2 ≤ ‖w‖ := by
      have h1 : r ≤ ‖w‖ := by
        have := Complex.abs_re_le_norm w; rw [hw_re, abs_of_neg ha_neg] at this; linarith
      have h2 : |y| ≤ ‖w‖ := by have := Complex.abs_im_le_norm w; rwa [hw_im] at this
      linarith
    dsimp only [F]; rw [norm_mul, norm_div]
    calc ‖-logDeriv riemannZeta (w + s)‖ * (‖(x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w‖ / ‖w‖)
        ≤ ((1 / c_zf + C_ld) * 4 * (Real.log X) ^ 2) *
            ((4 * Real.exp (-c₁ * (Real.log X) ^ (1 / 20 : ℝ))) / ((r + |y|) / 2)) :=
          mul_le_mul hld_bd (div_le_div₀ (by positivity) hpow_diff (by positivity) hden)
            (by positivity) (by positivity)
      _ = (((1 / c_zf + C_ld) * 4 * (Real.log X) ^ 2) *
            (8 * Real.exp (-c₁ * (Real.log X) ^ (1 / 20 : ℝ)))) * (1 / (r + |y|)) := by
          field_simp [(by linarith [abs_nonneg y] : (0 : ℝ) < r + |y|).ne']; ring
  rw [intervalIntegral.integral_const_mul, integral_inv_add_abs_eq hr_pos hU_pos] at hle_int
  have hlog_Ur : Real.log (1 + U / r) ≤ 3 * Real.log X := by
    have hr_ge : c_zf / (2 * Real.log X) ≤ r := by
      rw [hr_eq]
      exact div_le_div_of_nonneg_left hc_zf.le (by positivity)
        ((Real.rpow_le_rpow_of_exponent_le hlogT4_ge1 (by norm_num)).trans
          ((Real.rpow_one _).trans_le hlogT4_le))
    have hUr_le : 1 + U / r ≤ X ^ 3 := by
      have h2 : U / r ≤ 2 * X * (2 * Real.log X) / c_zf := by
        calc U / r ≤ X / (c_zf / (2 * Real.log X)) :=
              div_le_div₀ (by linarith) hU_leX (by positivity) hr_ge
          _ = X * (2 * Real.log X) / c_zf := by rw [div_div_eq_mul_div]
          _ ≤ 2 * X * (2 * Real.log X) / c_zf := by
              have hnn : 0 ≤ X * (2 * Real.log X) / c_zf := by positivity
              have heq : 2 * X * (2 * Real.log X) / c_zf = 2 * (X * (2 * Real.log X) / c_zf) := by
                ring
              linarith
      linarith
    calc Real.log (1 + U / r) ≤ Real.log (X ^ 3) := Real.log_le_log (by positivity) hUr_le
      _ = 3 * Real.log X := by rw [Real.log_pow, Nat.cast_ofNat]
  calc ‖∫ y in (-U)..U, F ((a : ℂ) + (y : ℂ) * I)‖
      ≤ (((1 / c_zf + C_ld) * 4 * (Real.log X) ^ 2) *
          (8 * Real.exp (-c₁ * (Real.log X) ^ (1 / 20 : ℝ)))) *
          (2 * Real.log (1 + U / r)) := hle_int
    _ ≤ (((1 / c_zf + C_ld) * 4 * (Real.log X) ^ 2) *
          (8 * Real.exp (-c₁ * (Real.log X) ^ (1 / 20 : ℝ)))) *
          (2 * (3 * Real.log X)) := by gcongr
    _ = ((1 / c_zf + C_ld) * 4 * 48) *
          ((Real.log X) ^ 3 * Real.exp (-c₁ * (Real.log X) ^ (1 / 20 : ℝ))) := by ring

private lemma exp_absorption_bounds {c₁ c₀ K_abs u X P Q U : ℝ}
    (hc₁_pos : 0 < c₁) (hc₁_half : c₁ ≤ 1 / 2) (hc₀_eq : c₀ = c₁ / 2)
    (hK_abs : K_abs = ((60 : ℕ).factorial : ℝ) / c₀ ^ 60)
    (hu_eq : u = (Real.log X) ^ (1 / 20 : ℝ))
    (hlogX_ge3 : 3 ≤ Real.log X) (hP4 : 4 ≤ P) (hPQ : P ≤ Q) (hQX : Q ≤ X)
    (hP : Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) ≤ P)
    (hU_lo : Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) ≤ U) :
    (Real.log X) ^ 3 * Real.exp (-c₁ * u) ≤ K_abs * Real.exp (-c₀ * u) ∧
    (Real.log X) ^ 2 / U ≤ K_abs * Real.exp (-c₀ * u) ∧
    6 * (Real.log Q) ^ 2 / Real.sqrt P ≤ 6 * K_abs * Real.exp (-c₀ * u) := by
  have hlogX_pos : 0 < Real.log X := by linarith
  have hc₀_pos : 0 < c₀ := by rw [hc₀_eq]; positivity
  have hu_pos : 0 < u := by rw [hu_eq]; exact Real.rpow_pos_of_pos hlogX_pos _
  have hU_pos : 0 < U := (Real.exp_pos _).trans_le hU_lo
  have hcube : (Real.log X) ^ 3 * Real.exp (-c₁ * u) ≤ K_abs * Real.exp (-c₀ * u) := by
    have hlogX_u20 : Real.log X = u ^ 20 := by
      rw [hu_eq, ← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]; norm_num
    rw [show Real.exp (-c₁ * u) = Real.exp (-c₀ * u) * Real.exp (-c₀ * u) by
        rw [← Real.exp_add]; congr 1; rw [hc₀_eq]; ring, hlogX_u20, ← pow_mul, hK_abs]
    calc u ^ 60 * (Real.exp (-c₀ * u) * Real.exp (-c₀ * u))
        = (u ^ 60 * Real.exp (-c₀ * u)) * Real.exp (-c₀ * u) := by ring
      _ ≤ (((60 : ℕ).factorial : ℝ) / c₀ ^ 60) * Real.exp (-c₀ * u) :=
          mul_le_mul_of_nonneg_right (rpow_mul_exp_neg_le hu_pos.le hc₀_pos) (Real.exp_pos _).le
  have hdivU : (Real.log X) ^ 2 / U ≤ K_abs * Real.exp (-c₀ * u) := by
    have hU_inv : 1 / U ≤ Real.exp (-c₁ * u) := by
      rw [one_div, show -c₁ * u = -(c₁ * u) by ring, Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.mpr ?_).trans hU_lo)
      have hu_le : u ≤ (Real.log X) ^ (1 / 10 : ℝ) := by
        rw [hu_eq]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      nlinarith
    calc (Real.log X) ^ 2 / U = (Real.log X) ^ 2 * (1 / U) := by ring
      _ ≤ (Real.log X) ^ 3 * Real.exp (-c₁ * u) :=
          mul_le_mul (by nlinarith) hU_inv (by positivity) (by positivity)
      _ ≤ K_abs * Real.exp (-c₀ * u) := hcube
  have hpp : 6 * (Real.log Q) ^ 2 / Real.sqrt P ≤ 6 * K_abs * Real.exp (-c₀ * u) := by
    have hsqrtP_inv : 1 / Real.sqrt P ≤ Real.exp (-c₁ * u) := by
      rw [one_div, show -c₁ * u = -(c₁ * u) by ring, Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) ?_
      have hu_le : u ≤ (Real.log X) ^ (19 / 20 : ℝ) := by
        rw [hu_eq]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc Real.exp (c₁ * u) ≤ Real.exp ((1 / 2 : ℝ) * (Real.log X) ^ (19 / 20 : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.sqrt (Real.exp ((Real.log X) ^ (19 / 20 : ℝ))) := by
            rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
        _ ≤ Real.sqrt P := Real.sqrt_le_sqrt hP
    have hlogQ_le : Real.log Q ≤ Real.log X := Real.log_le_log (by linarith) hQX
    have hsq_le : (Real.log Q) ^ 2 ≤ (Real.log X) ^ 3 := by
      have h1 : (Real.log Q) ^ 2 ≤ (Real.log X) ^ 2 := by
        gcongr; exact Real.log_nonneg (by linarith)
      nlinarith
    calc 6 * (Real.log Q) ^ 2 / Real.sqrt P = 6 * ((Real.log Q) ^ 2 * (1 / Real.sqrt P)) := by ring
      _ ≤ 6 * ((Real.log X) ^ 3 * Real.exp (-c₁ * u)) := by gcongr
      _ ≤ 6 * (K_abs * Real.exp (-c₀ * u)) := by gcongr
      _ = 6 * K_abs * Real.exp (-c₀ * u) := by ring
  exact ⟨hcube, hdivU, hpp⟩

private lemma norm_pole_term_le {x₁ x₂ σ τ : ℝ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂)
    (hσ : 1 ≤ σ) (hτ : 0 < |τ|) :
    let s : ℂ := (σ : ℂ) + Complex.I * (τ : ℂ)
    ‖((x₂ : ℂ) ^ (1 - s) - (x₁ : ℂ) ^ (1 - s)) / (1 - s)‖ ≤ 2 / |τ| := by
  intro s
  rw [norm_div]
  have hnum : ‖(x₂ : ℂ) ^ (1 - s) - (x₁ : ℂ) ^ (1 - s)‖ ≤ 2 := by
    have h2 : ‖(x₂ : ℂ) ^ (1 - s)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp only [s, sub_re, one_re,
        add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx₂ (by linarith)
    have h1 : ‖(x₁ : ℂ) ^ (1 - s)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp only [s, sub_re, one_re,
        add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx₁ (by linarith)
    exact (norm_sub_le _ _).trans (by linarith)
  have hden : |τ| ≤ ‖1 - s‖ := by
    simpa only [s, sub_im, one_im, add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re,
      one_mul, zero_add, zero_sub, abs_neg] using Complex.abs_im_le_norm (1 - s)
  exact div_le_div₀ zero_le_two hnum hτ hden

private lemma exists_prime_zeta_contour_decomp :
    ∃ C c₀ X₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ 10 ≤ X₀ ∧
      (∀ X : ℝ, X₀ ≤ X → 4 ≤ Real.exp ((Real.log X) ^ (19 / 20 : ℝ))) ∧
      ∀ {X P Q σ τ : ℝ}, X₀ ≤ X →
        Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) ≤ P → P ≤ Q → Q ≤ X →
        1 ≤ σ → σ ≤ 1 + 2 / Real.log X →
        1 ≤ |τ| → |τ| ≤ 4 * X → ⌊P⌋₊ < ⌊Q⌋₊ →
        let x₁ : ℝ := (⌊P⌋₊ : ℝ) + 1 / 2
        let x₂ : ℝ := (⌊Q⌋₊ : ℝ) + 1 / 2
        let s : ℂ := (σ : ℂ) + Complex.I * (τ : ℂ)
        ‖(∑ p ∈ Pretentious.primesInRange P Q,
            ((Real.log p : ℝ) : ℂ) * (p : ℂ) ^ (-(σ : ℂ) - Complex.I * (τ : ℂ))) -
          ((x₂ : ℂ) ^ (1 - s) - (x₁ : ℂ) ^ (1 - s)) / (1 - s)‖ ≤
          C * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ)) := by
  obtain ⟨c_zf, C_ld, hc_zf, hc_zf_le, hC_ld, hzf_ld⟩ :=
    exists_logDeriv_riemannZeta₁_vinogradov_bound
  obtain ⟨C_per, hC_per, hper⟩ := exists_perron_shifted_vonMangoldt_le
  set c₁ : ℝ := c_zf / 2
  set c₀ : ℝ := c₁ / 2
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₀_pos : 0 < c₀ := by positivity
  have hev : ∀ᶠ X : ℝ in atTop,
      10 ≤ X ∧ 4 ≤ Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) ∧
      2 ≤ Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) ∧
      Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) + 1 ≤ X ∧
      3 ≤ Real.log X ∧ 1 + 2 * X * (2 * Real.log X) / c_zf ≤ X ^ 3 := by
    have h19 : Tendsto (fun X : ℝ ↦ Real.exp ((Real.log X) ^ (19 / 20 : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop)
    have h10 : Tendsto (fun X : ℝ ↦ Real.exp ((Real.log X) ^ (1 / 10 : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop)
    have hU_le_X : ∀ᶠ X : ℝ in atTop, Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) + 1 ≤ X := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 4,
        eventually_ge_atTop (10 : ℝ)] with X hL hX10
      have hpow : (Real.log X) ^ (1 / 10 : ℝ) ≤ Real.log X / 2 := by
        have h1 : (Real.log X) ^ (1 / 10 : ℝ) ≤ (Real.log X) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h2 : Real.sqrt (Real.log X) ≤ Real.log X / 2 := by
          nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Real.log X), Real.sqrt_nonneg (Real.log X)]
        rw [← Real.sqrt_eq_rpow] at h1; linarith
      have hexp : Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) ≤ X / 2 := by
        calc Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) ≤ Real.exp (Real.log X / 2) :=
              Real.exp_le_exp.mpr hpow
          _ = Real.sqrt X := by
              rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; ring_nf
          _ ≤ X / 2 := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ X), Real.sqrt_nonneg X]
      linarith
    have hpoly : ∀ᶠ X : ℝ in atTop, 1 + 2 * X * (2 * Real.log X) / c_zf ≤ X ^ 3 := by
      filter_upwards [eventually_ge_atTop (max (4 / c_zf + 2) 10)] with X hX
      have hX10 : 10 ≤ X := (le_max_right _ _).trans hX
      have hXc : 4 / c_zf + 2 ≤ X := (le_max_left _ _).trans hX
      have hlogX : Real.log X ≤ X := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h1 : 2 * X * (2 * Real.log X) / c_zf ≤ (4 / c_zf) * X ^ 2 := by
        calc 2 * X * (2 * Real.log X) / c_zf = (4 / c_zf) * (X * Real.log X) := by ring
          _ ≤ (4 / c_zf) * (X * X) := by gcongr
          _ = (4 / c_zf) * X ^ 2 := by ring
      nlinarith
    filter_upwards [eventually_ge_atTop (10 : ℝ), h19.eventually_ge_atTop 4,
      h10.eventually_ge_atTop 2, hU_le_X, Real.tendsto_log_atTop.eventually_ge_atTop 3,
      hpoly] with X h1 h2 h3 h4 h5 h6; exact ⟨h1, h2, h3, h4, h5, h6⟩
  rcases eventually_atTop.mp hev with ⟨X₀', hX₀'⟩
  set X₀ : ℝ := max X₀' 10
  set K_abs : ℝ := ((60 : ℕ).factorial : ℝ) / c₀ ^ 60
  set K_per : ℝ := 2 * C_per
  set K_hor : ℝ := (2 / (2 * π)) * (2 * (2 + C_ld) * 4 * (2 * Real.exp 2))
  set K_left : ℝ := (1 / (2 * π)) * ((1 / c_zf + C_ld) * 4 * 48)
  set K_tot : ℝ := (8 + K_per + K_hor + K_left) * K_abs + 1
  refine ⟨K_tot, c₀, X₀, by positivity, hc₀_pos, le_max_right _ _,
    fun X hX ↦ (hX₀' X ((le_max_left X₀' 10).trans hX)).2.1,
    fun {X P Q σ τ} hX hP hPQ hQX hσ_lo hσ_hi hτ_lo hτ_hi hfl ↦ ?_⟩
  rcases hX₀' X ((le_max_left X₀' 10).trans hX) with
    ⟨hX10, hP4_exp, hU₀_ge2, hU₀_leX, hlogX_ge3, hpoly_X⟩
  have hP4 : 4 ≤ P := hP4_exp.trans hP
  have hlogX_pos : 0 < Real.log X := by linarith
  set m₁ : ℕ := ⌊P⌋₊
  set m₂ : ℕ := ⌊Q⌋₊
  have hm₁_ge2 : 2 ≤ m₁ := Nat.le_floor (by norm_cast; linarith)
  have hm₂_ge2 : 2 ≤ m₂ := by omega
  have hm₁_leX : (m₁ : ℝ) ≤ X := (Nat.floor_le (by linarith)).trans (hPQ.trans hQX)
  have hm₂_leX : (m₂ : ℝ) ≤ X := (Nat.floor_le (by linarith)).trans hQX
  set x₁ : ℝ := (m₁ : ℝ) + 1 / 2
  set x₂ : ℝ := (m₂ : ℝ) + 1 / 2
  have hx₁_ge2 : 2 ≤ x₁ := by
    have h1 : (2 : ℝ) ≤ m₁ := by exact_mod_cast hm₁_ge2
    dsimp only [x₁]; linarith
  have hx₂_ge2 : 2 ≤ x₂ := by
    have h2 : (2 : ℝ) ≤ m₂ := by exact_mod_cast hm₂_ge2
    dsimp only [x₂]; linarith
  have hx₁_ge_halfP : P / 2 ≤ x₁ := by dsimp only [x₁]; linarith [Nat.lt_floor_add_one P]
  have hx₂_ge_halfP : P / 2 ≤ x₂ := by
    have : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hfl.le
    dsimp only [x₁, x₂] at hx₁_ge_halfP ⊢; linarith
  set s : ℂ := (σ : ℂ) + Complex.I * (τ : ℂ)
  set S_pr : ℂ := ∑ p ∈ Pretentious.primesInRange P Q,
    ((Real.log p : ℝ) : ℂ) * (p : ℂ) ^ (-(σ : ℂ) - Complex.I * (τ : ℂ))
  set S_vm : ℂ := ∑ n ∈ Finset.Ioc m₁ m₂, ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-s)
  have hpp : ‖S_pr - S_vm‖ ≤ 6 * (Real.log Q) ^ 2 / Real.sqrt P := by
    have h1 := norm_sum_primesInRange_sub_vonMangoldt_le (τ := τ) hP4 hPQ hσ_lo
    convert h1 using 2; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ by rw [show -(σ : ℂ) - Complex.I * (τ : ℂ) = -s by
      dsimp only [s]; ring]
  set c : ℝ := 1 / Real.log X
  have hc_pos : 0 < c := by positivity
  set U₀ : ℝ := Real.exp ((Real.log X) ^ (1 / 10 : ℝ))
  set U : ℝ := if (1 / 2 : ℝ) ≤ |U₀ - (|τ|)| then U₀ else U₀ + 1
  have hU_lo : U₀ ≤ U := by dsimp only [U]; split_ifs <;> linarith
  have hU_hi : U ≤ U₀ + 1 := by dsimp only [U]; split_ifs <;> linarith
  have hU_ge2 : 2 ≤ U := hU₀_ge2.trans hU_lo
  have hU_pos : 0 < U := by linarith
  have hU_leX : U ≤ X := hU_hi.trans hU₀_leX
  have hU_sep : (1 / 2 : ℝ) ≤ |U - (|τ|)| := by
    dsimp only [U]; split_ifs with h
    · exact h
    · push Not at h
      have h1 := abs_sub_abs_le_abs_sub (1 : ℝ) (-(U₀ - (|τ|)))
      rw [abs_one, abs_neg, sub_neg_eq_add, add_comm] at h1
      rw [show U₀ + 1 - |τ| = (U₀ - (|τ|)) + 1 by ring]; linarith
  set T : ℝ := 4 * X + U
  have hT_ge1 : 1 ≤ T := by dsimp only [T]; linarith
  have hlogT4_le : Real.log (T + 4) ≤ 2 * Real.log X := by
    calc Real.log (T + 4) ≤ Real.log (X ^ 2) :=
          Real.log_le_log (by linarith) (by dsimp only [T]; nlinarith)
      _ = 2 * Real.log X := by rw [Real.log_pow, Nat.cast_ofNat]
  have hlogT4_ge1 : 1 ≤ Real.log (T + 4) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  set r : ℝ := c_zf / (Real.log (T + 4)) ^ (9 / 10 : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 20 :=
    (div_le_div_of_nonneg_left hc_zf.le one_pos (Real.one_le_rpow hlogT4_ge1 (by norm_num))).trans
      (by rw [div_one]; exact hc_zf_le)
  have hr_lo : c₁ / (Real.log X) ^ (9 / 10 : ℝ) ≤ r := by
    have h1 : (Real.log (T + 4)) ^ (9 / 10 : ℝ) ≤ 2 * (Real.log X) ^ (9 / 10 : ℝ) := by
      calc _ ≤ (2 * Real.log X) ^ (9 / 10 : ℝ) :=
            Real.rpow_le_rpow (by linarith) hlogT4_le (by norm_num)
        _ = (2 : ℝ) ^ (9 / 10 : ℝ) * (Real.log X) ^ (9 / 10 : ℝ) :=
            Real.mul_rpow (by norm_num) hlogX_pos.le
        _ ≤ 2 * (Real.log X) ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one _))
            (Real.rpow_nonneg hlogX_pos.le _)
    calc c₁ / (Real.log X) ^ (9 / 10 : ℝ)
        = c_zf / (2 * (Real.log X) ^ (9 / 10 : ℝ)) := by dsimp only [c₁]; ring
      _ ≤ r := div_le_div_of_nonneg_left hc_zf.le (by positivity) h1
  obtain ⟨hzf₁, hld₁⟩ := hzf_ld T hT_ge1
  set a : ℝ := 1 - σ - r
  set F : ℂ → ℂ := fun w ↦ (-logDeriv riemannZeta (w + s)) * (((x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w) / w)
  have hper_diff : ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ y in (-U)..U, F ((c : ℂ) + (y : ℂ) * I)) - S_vm‖ ≤
      K_per * ((Real.log X) ^ 2 / U) :=
    perron_diff_bound hper hX10 hσ_lo hU_ge2 hm₁_ge2 hm₂_ge2 hm₁_leX hm₂_leX hfl
  have hdiv_res := rect_contour_decomp (by linarith : (1 : ℝ) ≤ x₁) (by linarith : (1 : ℝ) ≤ x₂)
    hσ_lo hτ_lo hτ_hi hc_pos hU_pos hr_pos rfl rfl hU_sep hzf₁
  set P_pole : ℂ := ((x₂ : ℂ) ^ (1 - s) - (x₁ : ℂ) ^ (1 - s)) / (1 - s)
  set R_sum : ℂ := if |τ| < U then P_pole else 0
  set I_bot : ℂ := ∫ u in a..c, F ((u : ℂ) + ((-U : ℝ) : ℂ) * I)
  set I_top : ℂ := ∫ u in a..c, F ((u : ℂ) + (U : ℂ) * I)
  set I_left : ℂ := ∫ y in (-U)..U, F ((a : ℂ) + (y : ℂ) * I)
  set I_right : ℂ := ∫ y in (-U)..U, F ((c : ℂ) + (y : ℂ) * I)
  have hI_top : ‖I_top‖ ≤ (2 * (2 + C_ld) * 4 * (2 * Real.exp 2)) * ((Real.log X) ^ 2 / U) :=
    rect_horizontal_bound hC_ld hX10 hlogX_ge3 hx₁_ge2 (by dsimp only [x₁]; linarith) hx₂_ge2
      (by dsimp only [x₂]; linarith) hσ_lo hσ_hi hτ_hi rfl hU_ge2 hr_pos hr_le rfl rfl
      hlogT4_le hU_sep (abs_of_pos hU_pos) hzf₁ hld₁
  have hI_bot : ‖I_bot‖ ≤ (2 * (2 + C_ld) * 4 * (2 * Real.exp 2)) * ((Real.log X) ^ 2 / U) :=
    rect_horizontal_bound hC_ld hX10 hlogX_ge3 hx₁_ge2 (by dsimp only [x₁]; linarith) hx₂_ge2
      (by dsimp only [x₂]; linarith) hσ_lo hσ_hi hτ_hi rfl hU_ge2 hr_pos hr_le rfl rfl
      hlogT4_le hU_sep (by rw [abs_neg, abs_of_pos hU_pos]) hzf₁ hld₁
  have hI_left : ‖I_left‖ ≤ ((1 / c_zf + C_ld) * 4 * 48) *
      ((Real.log X) ^ 3 * Real.exp (-c₁ * (Real.log X) ^ (1 / 20 : ℝ))) :=
    rect_left_bound hc_zf hc₁_pos hC_ld hX10 hlogX_ge3 hP hP4 hx₁_ge_halfP hx₂_ge_halfP
      hσ_lo hτ_hi hU_pos hU_leX hr_pos hr_le rfl hr_lo rfl rfl hlogT4_ge1 hlogT4_le
      hpoly_X hzf₁ hld₁
  set u : ℝ := (Real.log X) ^ (1 / 20 : ℝ)
  obtain ⟨hlogX_cube_exp, hlog2_div_U, hpp_exp⟩ :=
    exp_absorption_bounds (c₀ := c₀) (K_abs := K_abs) (u := u) hc₁_pos
      (by dsimp only [c₁]; linarith) rfl rfl rfl hlogX_ge3 hP4 hPQ hQX hP hU_lo
  have hK_abs_nn : 0 ≤ K_abs := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hc₀_pos.le _)
  have hres_diff : ‖R_sum - P_pole‖ ≤ 2 * K_abs * Real.exp (-c₀ * u) := by
    dsimp only [R_sum]
    split_ifs with hτU
    · rw [sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_two hK_abs_nn) (Real.exp_pos _).le
    · push Not at hτU
      rw [zero_sub, norm_neg]
      have hpole := norm_pole_term_le (τ := τ) (by linarith only [hx₁_ge2] : (1 : ℝ) ≤ x₁)
        (by linarith only [hx₂_ge2] : (1 : ℝ) ≤ x₂) hσ_lo (by linarith only [hτ_lo])
      have h1 : 2 / |τ| ≤ 2 * ((Real.log X) ^ 2 / U) := by
        calc 2 / |τ| ≤ 2 / U := div_le_div_of_nonneg_left zero_le_two hU_pos hτU
          _ ≤ 2 * ((Real.log X) ^ 2 / U) := by
              rw [show 2 * ((Real.log X) ^ 2 / U) = (2 * (Real.log X) ^ 2) / U by ring]
              exact div_le_div_of_nonneg_right (by nlinarith only [hlogX_ge3]) hU_pos.le
      calc ‖P_pole‖ ≤ 2 / |τ| := hpole
        _ ≤ 2 * ((Real.log X) ^ 2 / U) := h1
        _ ≤ 2 * (K_abs * Real.exp (-c₀ * u)) := mul_le_mul_of_nonneg_left hlog2_div_U zero_le_two
        _ = 2 * K_abs * Real.exp (-c₀ * u) := by ring
  have hnorm_2piI : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hdiv_res' : ((2 * π : ℝ) : ℂ)⁻¹ * I_right =
      R_sum + (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) := hdiv_res
  change ‖S_pr - P_pole‖ ≤ K_tot * Real.exp (-c₀ * u)
  rw [show S_pr - P_pole = (S_pr - S_vm) - (((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_vm) +
      (R_sum - P_pole) + (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) by
    rw [hdiv_res']; ring]
  have htri : ‖(S_pr - S_vm) - (((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_vm) +
      (R_sum - P_pole) + (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left)‖ ≤
      ‖S_pr - S_vm‖ + ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_vm‖ +
      ‖R_sum - P_pole‖ + (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) := by
    have h4 : ‖(2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left)‖ ≤
        (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) := by
      rw [norm_mul, hnorm_2piI]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖I_top - I_bot + I * I_left‖ ≤ ‖I_top - I_bot‖ + ‖I * I_left‖ := norm_add_le _ _
        _ ≤ (‖I_top‖ + ‖I_bot‖) + ‖I_left‖ := by
            rw [norm_mul, Complex.norm_I, one_mul]; gcongr; exact norm_sub_le _ _
    linarith only [h4,
      norm_add_le ((S_pr - S_vm) - (((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_vm) + (R_sum - P_pole))
        ((2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left)),
      norm_add_le ((S_pr - S_vm) - (((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_vm)) (R_sum - P_pole),
      norm_sub_le (S_pr - S_vm) (((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_vm)]
  have hedges_bd : (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) ≤
      (K_hor + K_left) * K_abs * Real.exp (-c₀ * u) := by
    have htb : (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖) ≤ K_hor * K_abs * Real.exp (-c₀ * u) := by
      calc (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖)
          ≤ (2 * π)⁻¹ * ((2 * (2 * (2 + C_ld) * 4 * (2 * Real.exp 2))) *
              ((Real.log X) ^ 2 / U)) := by gcongr; linarith only [hI_top, hI_bot]
        _ = K_hor * ((Real.log X) ^ 2 / U) := by dsimp only [K_hor]; ring
        _ ≤ K_hor * (K_abs * Real.exp (-c₀ * u)) :=
            mul_le_mul_of_nonneg_left hlog2_div_U (by dsimp only [K_hor]; positivity)
        _ = K_hor * K_abs * Real.exp (-c₀ * u) := by ring
    have hlb : (2 * π)⁻¹ * ‖I_left‖ ≤ K_left * K_abs * Real.exp (-c₀ * u) := by
      calc (2 * π)⁻¹ * ‖I_left‖
          ≤ (2 * π)⁻¹ * (((1 / c_zf + C_ld) * 4 * 48) *
              ((Real.log X) ^ 3 * Real.exp (-c₁ * u))) := by gcongr
        _ = K_left * ((Real.log X) ^ 3 * Real.exp (-c₁ * u)) := by dsimp only [K_left]; ring
        _ ≤ K_left * (K_abs * Real.exp (-c₀ * u)) :=
            mul_le_mul_of_nonneg_left hlogX_cube_exp (by dsimp only [K_left]; positivity)
        _ = K_left * K_abs * Real.exp (-c₀ * u) := by ring
    linarith only [htb, hlb,
      show (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) =
        (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖) + (2 * π)⁻¹ * ‖I_left‖ by ring,
      show (K_hor + K_left) * K_abs * Real.exp (-c₀ * u) =
        K_hor * K_abs * Real.exp (-c₀ * u) + K_left * K_abs * Real.exp (-c₀ * u) by ring]
  have hper_b : ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - S_vm‖ ≤ K_per * K_abs * Real.exp (-c₀ * u) := by
    calc _ ≤ K_per * ((Real.log X) ^ 2 / U) := hper_diff
      _ ≤ K_per * (K_abs * Real.exp (-c₀ * u)) :=
          mul_le_mul_of_nonneg_left hlog2_div_U (by dsimp only [K_per]; positivity)
      _ = K_per * K_abs * Real.exp (-c₀ * u) := by ring
  have hKtot : (8 + K_per + K_hor + K_left) * K_abs * Real.exp (-c₀ * u) ≤
      K_tot * Real.exp (-c₀ * u) :=
    mul_le_mul_of_nonneg_right (by dsimp only [K_tot]; linarith) (Real.exp_pos _).le
  have hsum_coef : 6 * K_abs * Real.exp (-c₀ * u) + K_per * K_abs * Real.exp (-c₀ * u) +
      2 * K_abs * Real.exp (-c₀ * u) + (K_hor + K_left) * K_abs * Real.exp (-c₀ * u) =
      (8 + K_per + K_hor + K_left) * K_abs * Real.exp (-c₀ * u) := by ring
  linarith only [htri, hpp, hpp_exp, hper_b, hres_diff, hedges_bd, hsum_coef, hKtot]

/-- **Vinogradov prime-zeta cancellation bound**: for `exp((log X)^(19/20)) ≤ P ≤ Q ≤ X`,
`1 ≤ σ ≤ 1 + 2 / log X`, and `1 ≤ |τ| ≤ 4 X`,
`‖∑_{P < p ≤ Q} (log p) p^{-σ - iτ}‖ ≤ 2 / |τ| + C * exp(-c₀ * (log X)^(1/20))`. -/
theorem exists_norm_sum_primesInRange_log_cpow_le :
    ∃ C c₀ X₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ 10 ≤ X₀ ∧
      ∀ {X P Q σ τ : ℝ}, X₀ ≤ X →
        Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) ≤ P → P ≤ Q → Q ≤ X →
        1 ≤ σ → σ ≤ 1 + 2 / Real.log X →
        1 ≤ |τ| → |τ| ≤ 4 * X →
        ‖∑ p ∈ Pretentious.primesInRange P Q,
            ((Real.log p : ℝ) : ℂ) * (p : ℂ) ^ (-(σ : ℂ) - Complex.I * (τ : ℂ))‖ ≤
          2 / |τ| + C * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ)) := by
  obtain ⟨C, c₀, X₀, hC, hc₀, hX₀, hP4_fn, hdec⟩ := exists_prime_zeta_contour_decomp
  refine ⟨C, c₀, X₀, hC, hc₀, hX₀, fun {X P Q σ τ} hX hP hPQ hQX hσ_lo hσ_hi hτ_lo hτ_hi ↦ ?_⟩
  have hP4 : 4 ≤ P := (hP4_fn X hX).trans hP
  by_cases hfl : ⌊Q⌋₊ ≤ ⌊P⌋₊
  · have hemp : Pretentious.primesInRange P Q = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
      rcases Pretentious.mem_primesInRange.mp hp with ⟨_, hPp, hpQ⟩
      have := (Nat.floor_lt (by linarith)).mpr hPp
      have := (Nat.le_floor_iff (by linarith)).mpr hpQ; omega
    rw [hemp, Finset.sum_empty, norm_zero]; positivity
  push Not at hfl
  have h1 := hdec hX hP hPQ hQX hσ_lo hσ_hi hτ_lo hτ_hi hfl
  have hm₁ : (1 : ℝ) ≤ (⌊P⌋₊ : ℝ) + 1 / 2 := by
    have : (4 : ℝ) ≤ P := hP4
    have : 2 ≤ ⌊P⌋₊ := Nat.le_floor (by norm_cast; linarith)
    have : (2 : ℝ) ≤ (⌊P⌋₊ : ℝ) := by exact_mod_cast this
    linarith
  have hm₂ : (1 : ℝ) ≤ (⌊Q⌋₊ : ℝ) + 1 / 2 := by
    have : (⌊P⌋₊ : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hfl.le
    linarith
  have h2 := norm_pole_term_le hm₁ hm₂ hσ_lo (by linarith)
  calc ‖∑ p ∈ Pretentious.primesInRange P Q,
          ((Real.log p : ℝ) : ℂ) * (p : ℂ) ^ (-(σ : ℂ) - Complex.I * (τ : ℂ))‖
      ≤ ‖(∑ p ∈ Pretentious.primesInRange P Q,
            ((Real.log p : ℝ) : ℂ) * (p : ℂ) ^ (-(σ : ℂ) - Complex.I * (τ : ℂ))) -
          ((((⌊Q⌋₊ : ℝ) + 1 / 2 : ℝ) : ℂ) ^ (1 - ((σ : ℂ) + Complex.I * (τ : ℂ))) -
            (((⌊P⌋₊ : ℝ) + 1 / 2 : ℝ) : ℂ) ^ (1 - ((σ : ℂ) + Complex.I * (τ : ℂ)))) /
            (1 - ((σ : ℂ) + Complex.I * (τ : ℂ)))‖ +
        ‖((((⌊Q⌋₊ : ℝ) + 1 / 2 : ℝ) : ℂ) ^ (1 - ((σ : ℂ) + Complex.I * (τ : ℂ))) -
            (((⌊P⌋₊ : ℝ) + 1 / 2 : ℝ) : ℂ) ^ (1 - ((σ : ℂ) + Complex.I * (τ : ℂ)))) /
            (1 - ((σ : ℂ) + Complex.I * (τ : ℂ)))‖ := norm_le_norm_sub_add _ _
    _ ≤ 2 / |τ| + C * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ)) := by linarith

/-! ### Section 3: Halász Duality Mean-Square Bounds -/

private lemma quad_form_le_of_symm_row_sum {ι : Type*} (s : Finset ι) (A : ι → ℂ)
    (M : ι → ι → ℝ) (hM_symm : ∀ i j, M i j = M j i) (hM_nn : ∀ i j, 0 ≤ M i j) {B : ℝ}
    (hrow : ∀ i ∈ s, ∑ j ∈ s, M i j ≤ B) :
    ∑ i ∈ s, ∑ j ∈ s, ‖A i‖ * ‖A j‖ * M i j ≤ B * ∑ i ∈ s, ‖A i‖ ^ 2 := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, ‖A i‖ * ‖A j‖ * M i j ≤
      ∑ i ∈ s, ∑ j ∈ s, ((‖A i‖ ^ 2 + ‖A j‖ ^ 2) / 2) * M i j :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖A i‖ - ‖A j‖)]) (hM_nn i j)
  have h2 : ∑ i ∈ s, ∑ j ∈ s, ((‖A i‖ ^ 2 + ‖A j‖ ^ 2) / 2) * M i j =
      ∑ i ∈ s, ‖A i‖ ^ 2 * ∑ j ∈ s, M i j := by
    have hsplit : ∀ i ∈ s, ∑ j ∈ s, ((‖A i‖ ^ 2 + ‖A j‖ ^ 2) / 2) * M i j =
        (1 / 2 : ℝ) * (‖A i‖ ^ 2 * ∑ j ∈ s, M i j) +
        (1 / 2 : ℝ) * ∑ j ∈ s, ‖A j‖ ^ 2 * M i j := fun i _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hswap : ∑ i ∈ s, ∑ j ∈ s, ‖A j‖ ^ 2 * M i j = ∑ j ∈ s, ‖A j‖ ^ 2 * ∑ i ∈ s, M j i := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hM_symm i j]
    rw [hswap]; ring
  calc _ ≤ ∑ i ∈ s, ‖A i‖ ^ 2 * ∑ j ∈ s, M i j := h2 ▸ h1
    _ ≤ ∑ i ∈ s, ‖A i‖ ^ 2 * B :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
    _ = B * ∑ i ∈ s, ‖A i‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]

private lemma primeLogDirichletPoly_halasz_duality
    {Sp : Finset ℕ} (hSp : ∀ p ∈ Sp, p.Prime) {σ : ℝ}
    (f : ℕ → ℂ) (hf : ∀ p, ‖f p‖ ≤ 1)
    {ι : Type*} (s : Finset ι) (t : ι → ℝ) {W B : ℝ} (hW_nn : 0 ≤ W) (hB_nn : 0 ≤ B)
    (hW : ∑ p ∈ Sp, Real.log (p : ℝ) / (p : ℝ) ^ σ ≤ W)
    (hquad : ∀ A : ι → ℂ,
      (∑ i ∈ s, ∑ j ∈ s, conj (A i) * A j *
        ∑ p ∈ Sp, ((Real.log p : ℝ) : ℂ) *
          (p : ℂ) ^ (-(σ : ℂ) - Complex.I * ((t i - t j : ℝ) : ℂ))).re ≤
        B * ∑ i ∈ s, ‖A i‖ ^ 2) :
    ∑ i ∈ s, ‖∑ p ∈ Sp, f p * ((Real.log p : ℝ) : ℂ) *
      (p : ℂ) ^ (-(σ : ℂ) - Complex.I * (t i : ℂ))‖ ^ 2 ≤ W * B := by
  classical
  set w : ℕ → ℝ := fun p ↦ Real.log (p : ℝ) / (p : ℝ) ^ σ
  have hw_nn : ∀ p ∈ Sp, 0 ≤ w p := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hSp p hp).two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _)
  have hterm_split : ∀ p ∈ Sp, ∀ r : ℝ,
      ((Real.log p : ℝ) : ℂ) * (p : ℂ) ^ (-(σ : ℂ) - Complex.I * (r : ℂ)) =
        (w p : ℂ) * (p : ℂ) ^ (-Complex.I * (r : ℂ)) := fun p hp r ↦ by
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hSp p hp).pos
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hexp : -(σ : ℂ) - Complex.I * (r : ℂ) = ((-σ : ℝ) : ℂ) + (-Complex.I * (r : ℂ)) := by
      push_cast; ring
    rw [hexp, Complex.cpow_add _ _ hpc, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hp_pos.le,
      Real.rpow_neg hp_pos.le]
    dsimp only [w]; push_cast; ring
  set A : ι → ℂ := fun i ↦ ∑ p ∈ Sp, f p * ((Real.log p : ℝ) : ℂ) *
    (p : ℂ) ^ (-(σ : ℂ) - Complex.I * (t i : ℂ))
  set D : ℝ := ∑ i ∈ s, ‖A i‖ ^ 2
  by_cases hD0 : D = 0
  · change D ≤ W * B; rw [hD0]; positivity
  have hD_pos : 0 < D := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hD0)
  have hD_swap : (D : ℂ) = ∑ p ∈ Sp, (w p : ℂ) * f p *
      (∑ i ∈ s, conj (A i) * (p : ℂ) ^ (-Complex.I * (t i : ℂ))) := by
    have hD_eq : (D : ℂ) = ∑ i ∈ s, conj (A i) * A i := by
      dsimp only [D]; rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h1 : ∀ i ∈ s, conj (A i) * A i =
        ∑ p ∈ Sp, (w p : ℂ) * f p * (conj (A i) * (p : ℂ) ^ (-Complex.I * (t i : ℂ))) := by
      intro i _; dsimp only [A]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp ↦ by rw [mul_assoc (f p), hterm_split p hp (t i)]; ring
    rw [hD_eq, Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.mul_sum]
  have hCS : D ^ 2 ≤ (∑ p ∈ Sp, w p) *
      (∑ p ∈ Sp, w p * ‖∑ i ∈ s, conj (A i) * (p : ℂ) ^ (-Complex.I * (t i : ℂ))‖ ^ 2) := by
    have hD_le : D ≤ ∑ p ∈ Sp, Real.sqrt (w p) * (Real.sqrt (w p) *
        ‖∑ i ∈ s, conj (A i) * (p : ℂ) ^ (-Complex.I * (t i : ℂ))‖) := by
      rw [show D = ‖(D : ℂ)‖ by rw [Complex.norm_real, Real.norm_of_nonneg hD_pos.le], hD_swap]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn p hp)]
      calc w p * ‖f p‖ * ‖∑ i ∈ s, conj (A i) * (p : ℂ) ^ (-Complex.I * (t i : ℂ))‖
          ≤ w p * 1 * ‖∑ i ∈ s, conj (A i) * (p : ℂ) ^ (-Complex.I * (t i : ℂ))‖ := by
            gcongr; exact hf p
        _ = Real.sqrt (w p) * (Real.sqrt (w p) *
              ‖∑ i ∈ s, conj (A i) * (p : ℂ) ^ (-Complex.I * (t i : ℂ))‖) := by
            rw [← mul_assoc, Real.mul_self_sqrt (hw_nn p hp), mul_one]
    have hcs0 := (pow_le_pow_left₀ hD_pos.le hD_le 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Sp (fun p ↦ Real.sqrt (w p))
        (fun p ↦ Real.sqrt (w p) * ‖∑ i ∈ s, conj (A i) * (p : ℂ) ^ (-Complex.I * (t i : ℂ))‖))
    refine hcs0.trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun p hp ↦ Real.sq_sqrt (hw_nn p hp)
    · exact Finset.sum_congr rfl fun p hp ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn p hp)]
  have hEqRe :
      ∑ p ∈ Sp, w p * ‖∑ i ∈ s, conj (A i) * (p : ℂ) ^ (-Complex.I * (t i : ℂ))‖ ^ 2 =
      (∑ i ∈ s, ∑ j ∈ s, conj (A i) * A j *
        ∑ p ∈ Sp, ((Real.log p : ℝ) : ℂ) *
          (p : ℂ) ^ (-(σ : ℂ) - Complex.I * ((t i - t j : ℝ) : ℂ))).re := by
    have hcpow_conj : ∀ p ∈ Sp, ∀ r : ℝ,
        conj ((p : ℂ) ^ (-Complex.I * (r : ℂ))) = (p : ℂ) ^ (Complex.I * (r : ℂ)) := fun p hp r ↦ by
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hSp p hp).pos
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      rw [Complex.cpow_def_of_ne_zero hpc, Complex.cpow_def_of_ne_zero hpc, ← Complex.exp_conj,
        map_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le, Complex.conj_ofReal]
      congr 2; apply Complex.ext <;> simp
    have hEqC :
        ((∑ p ∈ Sp, w p * ‖∑ i ∈ s, conj (A i) * (p : ℂ) ^ (-Complex.I * (t i : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, conj (A i) * A j *
          ∑ p ∈ Sp, ((Real.log p : ℝ) : ℂ) *
            (p : ℂ) ^ (-(σ : ℂ) - Complex.I * ((t i - t j : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sum]
      have hinner : ∀ p ∈ Sp,
          ((w p * ‖∑ i ∈ s, conj (A i) * (p : ℂ) ^ (-Complex.I * (t i : ℂ))‖ ^ 2 : ℝ) : ℂ) =
          ∑ i ∈ s, ∑ j ∈ s, conj (A i) * A j *
            (((Real.log p : ℝ) : ℂ) *
              (p : ℂ) ^ (-(σ : ℂ) - Complex.I * ((t i - t j : ℝ) : ℂ))) := fun p hp ↦ by
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hSp p hp).pos
        have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
        rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
          map_sum, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hcpow_conj p hp (t j),
          hterm_split p hp (t i - t j)]
        have hpow_mul : (p : ℂ) ^ (-Complex.I * (t i : ℂ)) * (p : ℂ) ^ (Complex.I * (t j : ℂ)) =
            (p : ℂ) ^ (-Complex.I * ((t i - t j : ℝ) : ℂ)) := by
          rw [← Complex.cpow_add _ _ hpc]; congr 1; push_cast; ring
        linear_combination (w p : ℂ) * conj (A i) * A j * hpow_mul
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
    have hre := congrArg Complex.re hEqC; simpa only [Complex.ofReal_re] using hre
  have hDsq : D ^ 2 ≤ W * (B * D) :=
    hCS.trans (mul_le_mul hW (hEqRe ▸ hquad A)
      (Finset.sum_nonneg fun p hp ↦ mul_nonneg (hw_nn p hp) (sq_nonneg _)) hW_nn)
  change D ≤ W * B
  nlinarith

/-- **Halász duality mean-square bound for prime logarithmic Dirichlet polynomials** over
1-well-spaced vertical points `t i ∈ [-2 X, 2 X]`. -/
theorem exists_sum_primeLogDirichletPoly_sq_le :
    ∃ C c₀ X₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ 10 ≤ X₀ ∧
      ∀ {X P Q σ : ℝ}, X₀ ≤ X →
        Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) ≤ P → P ≤ Q → Q ≤ X →
        1 ≤ σ → σ ≤ 1 + 2 / Real.log X →
        ∀ (f : ℕ → ℂ), (∀ p, ‖f p‖ ≤ 1) →
        ∀ {ι : Type*} (s : Finset ι) (t : ι → ℝ),
          (∀ i ∈ s, |t i| ≤ 2 * X) →
          (s : Set ι).Pairwise (fun i j ↦ 1 ≤ |t i - t j|) →
          ∑ i ∈ s,
            ‖∑ p ∈ Pretentious.primesInRange P Q,
              f p * ((Real.log p : ℝ) : ℂ) *
                (p : ℂ) ^ (-(σ : ℂ) - Complex.I * (t i : ℂ))‖ ^ 2 ≤
            (2 * Real.log X + 16) *
              (2 * Real.log X + 16 + 8 * (1 + Real.log (max (s.card : ℝ) 1)) +
                C * (s.card : ℝ) * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ))) := by
  obtain ⟨C, c₀, X₀, hC, hc₀, hX₀, hprime⟩ := exists_norm_sum_primesInRange_log_cpow_le
  refine ⟨C, c₀, X₀, hC, hc₀, hX₀,
    fun {X P Q σ} hX hP hPQ hQX hσ_lo hσ_hi f hf {ι} s t ht_bd hpair ↦ ?_⟩
  classical
  set Sp : Finset ℕ := Pretentious.primesInRange P Q
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlog_card_nn : 0 ≤ Real.log (max (s.card : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
  have hW_le : ∑ p ∈ Sp, Real.log (p : ℝ) / (p : ℝ) ^ σ ≤ 2 * Real.log X + 16 := by
    have hsub : Sp ⊆ Nat.primesLE ⌊X⌋₊ := fun p hp ↦ by
      rcases Pretentious.mem_primesInRange.mp hp with ⟨hpr, _, hpQ⟩
      rw [Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpr.one_lt.le, (Nat.le_floor_iff (by linarith)).mpr (hpQ.trans hQX)⟩, hpr⟩
    have hle1 : ∑ p ∈ Sp, Real.log (p : ℝ) / (p : ℝ) ^ σ ≤
        ∑ p ∈ Nat.primesLE ⌊X⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
      (Finset.sum_le_sum fun p hp ↦ by
        have hp1 : (1 : ℝ) ≤ p := by
          exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.one_lt.le
        have hpow := (Real.rpow_one (p : ℝ)).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le hp1 hσ_lo)
        exact div_le_div_of_nonneg_left (Real.log_nonneg hp1) (by linarith) hpow).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ by
          rw [Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter, Finset.mem_Icc] at hp
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.1
          exact div_nonneg (Real.log_nonneg hp1) (by linarith))
    have hmert := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le
      (by linarith : (2 : ℝ) ≤ X))).2
    linarith
  set B : ℝ := 2 * Real.log X + 16 + 8 * (1 + Real.log (max (s.card : ℝ) 1)) +
    C * (s.card : ℝ) * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ))
  refine primeLogDirichletPoly_halasz_duality (fun p hp ↦ (Pretentious.mem_primesInRange.mp hp).1)
    f hf s t (by positivity) (by dsimp only [B]; positivity) hW_le fun A ↦ ?_
  set K : ι → ι → ℝ := fun i j ↦
    ‖∑ p ∈ Sp, ((Real.log p : ℝ) : ℂ) *
      (p : ℂ) ^ (-(σ : ℂ) - Complex.I * ((t i - t j : ℝ) : ℂ))‖
  have hK_symm : ∀ i j, K i j = K j i := fun i j ↦ by
    dsimp only [K]; rw [← Complex.norm_conj, map_sum]; congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.pos
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    rw [map_mul, Complex.conj_ofReal, Complex.cpow_def_of_ne_zero hpc,
      Complex.cpow_def_of_ne_zero hpc, ← Complex.exp_conj, map_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le, Complex.conj_ofReal]
    congr 2; apply Complex.ext <;> simp
  have hrow_bd : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ B := fun i hi ↦ by
    rw [← Finset.add_sum_erase s (fun j ↦ K i j) hi]
    have hdiag : K i i ≤ 2 * Real.log X + 16 := (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun p hp ↦ by
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.pos
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.two_le
        rw [sub_self, Complex.ofReal_zero, mul_zero, sub_zero, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg (by linarith)), ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re, ofReal_re,
          Real.rpow_neg hp_pos.le, div_eq_mul_inv]).trans hW_le
    have hoff : ∀ j ∈ s.erase i,
        K i j ≤ 2 / |t i - t j| + C * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ)) := fun j hj ↦
      hprime hX hP hPQ hQX hσ_lo hσ_hi
        (hpair hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm)
        ((abs_sub (t i) (t j)).trans
          (by linarith [ht_bd i hi, ht_bd j (Finset.mem_of_mem_erase hj)]))
    have hsum_off : ∑ j ∈ s.erase i, K i j ≤
        4 * (1 + Real.log (max (s.card : ℝ) 1)) +
          C * (s.card : ℝ) * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ)) := by
      refine (Finset.sum_le_sum hoff).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((s.erase i).card : ℝ) ≤ (s.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset i s)
      have h1 := sum_two_div_abs_sub_le s t hpair hi
      have h2 : ((s.erase i).card : ℝ) * (C * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ))) ≤
          C * (s.card : ℝ) * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ)) := by
        nlinarith [show 0 ≤ C * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ)) by positivity]
      linarith
    dsimp only [B]; linarith
  have hre_le : (∑ i ∈ s, ∑ j ∈ s, conj (A i) * A j *
      ∑ p ∈ Sp, ((Real.log p : ℝ) : ℂ) *
        (p : ℂ) ^ (-(σ : ℂ) - Complex.I * ((t i - t j : ℝ) : ℂ))).re ≤
      ∑ i ∈ s, ∑ j ∈ s, ‖A i‖ * ‖A j‖ * K i j := by
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun j _ ↦
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_conj])
  exact hre_le.trans (quad_form_le_of_symm_row_sum s A K hK_symm (fun _ _ ↦ norm_nonneg _) hrow_bd)

/-- **Zero-`log |s|` dyadic Halász duality mean-square bound** for prime logarithmic Dirichlet
polynomials on dyadic ranges `P ≤ Q ≤ 2 * P` over 1-well-spaced points `t i ∈ [-2 X, 2 X]`. -/
theorem exists_sum_primeLogDirichletPoly_dyadic_sq_le :
    ∃ C c₀ X₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ 10 ≤ X₀ ∧
      ∀ {X P Q : ℝ}, X₀ ≤ X →
        Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) ≤ P → P ≤ Q → Q ≤ 2 * P → Q ≤ X →
        ∀ (f : ℕ → ℂ), (∀ p, ‖f p‖ ≤ 1) →
        ∀ {ι : Type*} (s : Finset ι) (t : ι → ℝ),
          (∀ i ∈ s, |t i| ≤ 2 * X) →
          (s : Set ι).Pairwise (fun i j ↦ 1 ≤ |t i - t j|) →
          ∑ i ∈ s,
            ‖∑ p ∈ Pretentious.primesInRange P Q,
              f p * ((Real.log p : ℝ) : ℂ) *
                (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t i : ℂ))‖ ^ 2 ≤
            C * (1 + (s.card : ℝ) * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ))) := by
  obtain ⟨C_dec, c₀, X₀, hC_dec, hc₀, hX₀, hP4_fn, hdec⟩ := exists_prime_zeta_contour_decomp
  refine ⟨15 * max 36 C_dec, c₀, X₀, by positivity, hc₀, hX₀,
    fun {X P Q} hX hP hPQ hQ2P hQX f hf {ι} s t ht_bd hpair ↦ ?_⟩
  classical
  have hP4 : 4 ≤ P := (hP4_fn X hX).trans hP
  set Sp : Finset ℕ := Pretentious.primesInRange P Q
  by_cases hfl : ⌊Q⌋₊ ≤ ⌊P⌋₊
  · have hemp : Pretentious.primesInRange P Q = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
      rcases Pretentious.mem_primesInRange.mp hp with ⟨_, hPp, hpQ⟩
      have := (Nat.floor_lt (by linarith)).mpr hPp
      have := (Nat.le_floor_iff (by linarith)).mpr hpQ; omega
    dsimp only [Sp]
    rw [hemp]; simp only [Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  push Not at hfl
  have hW_le : ∑ p ∈ Sp, Real.log (p : ℝ) / (p : ℝ) ^ (1 : ℝ) ≤ 15 := by
    simpa only [Real.rpow_one] using sum_primesInRange_log_div_le (by linarith) hPQ hQ2P
  set E_exp : ℝ := C_dec * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ))
  have hE_nn : 0 ≤ E_exp := by dsimp only [E_exp]; positivity
  set x₁ : ℝ := (⌊P⌋₊ : ℝ) + 1 / 2
  set x₂ : ℝ := (⌊Q⌋₊ : ℝ) + 1 / 2
  have hx₁_pos : 0 < x₁ := by dsimp only [x₁]; positivity
  have hx₁_le : x₁ ≤ x₂ := by
    have : (⌊P⌋₊ : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hfl.le
    dsimp only [x₁, x₂]; linarith
  have hx₂_pos : 0 < x₂ := by linarith
  set a : ℝ := Real.log x₁
  set b : ℝ := Real.log x₂
  have hab : a ≤ b := Real.log_le_log hx₁_pos hx₁_le
  have hlen : b - a ≤ 1 := by
    rw [show b - a = Real.log (x₂ / x₁) from (Real.log_div hx₂_pos.ne' hx₁_pos.ne').symm]
    have hrat : x₂ / x₁ ≤ Real.exp 1 := by
      have hx₁_lo : (7 / 8 : ℝ) * P ≤ x₁ := by
        dsimp only [x₁]; linarith [Nat.lt_floor_add_one P]
      have hx₂_hi : x₂ ≤ (17 / 8 : ℝ) * P := by
        dsimp only [x₂]; linarith [Nat.floor_le (by linarith : 0 ≤ Q)]
      rw [div_le_iff₀ hx₁_pos]; nlinarith [Real.exp_one_gt_d9]
    exact (Real.log_le_log (div_pos hx₂_pos hx₁_pos) hrat).trans_eq (Real.log_exp 1)
  have hmain := primeLogDirichletPoly_halasz_duality (σ := 1)
    (fun p hp ↦ (Pretentious.mem_primesInRange.mp hp).1) f hf s t (by norm_num)
    (by positivity : 0 ≤ 36 + (s.card : ℝ) * E_exp) hW_le fun A ↦ ?_
  · simp only [Complex.ofReal_one] at hmain
    refine hmain.trans ?_
    have h1 : 36 + (s.card : ℝ) * E_exp ≤
        max 36 C_dec * (1 + (s.card : ℝ) * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ))) := by
      dsimp only [E_exp]
      have hnn : 0 ≤ (s.card : ℝ) * Real.exp (-c₀ * (Real.log X) ^ (1 / 20 : ℝ)) := by positivity
      nlinarith [le_max_left 36 C_dec, le_max_right 36 C_dec]
    nlinarith
  set S_ker : ℝ → ℂ := fun τ ↦ ∑ p ∈ Sp,
    ((Real.log p : ℝ) : ℂ) * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ : ℂ))
  set I_ker : ℝ → ℂ := fun τ ↦ ∫ y in a..b, Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ))
  simp only [Complex.ofReal_one]
  have hsplit_re : (∑ i ∈ s, ∑ j ∈ s, conj (A i) * A j * S_ker (t i - t j)).re =
      (∑ i ∈ s, ∑ j ∈ s, conj (A i) * A j * I_ker (t i - t j)).re +
      (∑ i ∈ s, ∑ j ∈ s, conj (A i) * A j * (S_ker (t i - t j) - I_ker (t i - t j))).re := by
    rw [← Complex.add_re]; congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hmain_bd : (∑ i ∈ s, ∑ j ∈ s, conj (A i) * A j * I_ker (t i - t j)).re ≤
      20 * ∑ i ∈ s, ‖A i‖ ^ 2 := by
    have h1 := re_sum_integral_exp_le_twenty_mul s (fun i ↦ conj (A i)) t hab hlen hpair
    simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.norm_conj] using h1
  set M_err : ι → ι → ℝ := fun i j ↦ if i = j then 16 else E_exp
  have hM_symm : ∀ i j, M_err i j = M_err j i := fun i j ↦ by
    dsimp only [M_err]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  have hM_nn : ∀ i j, 0 ≤ M_err i j := fun i j ↦ by dsimp only [M_err]; split_ifs <;> positivity
  have herr_pt : ∀ i ∈ s, ∀ j ∈ s, ‖S_ker (t i - t j) - I_ker (t i - t j)‖ ≤ M_err i j := by
    intro i hi j hj
    dsimp only [M_err]
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, ↓reduceIte]
      have hS0 : ‖S_ker 0‖ ≤ 15 := (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun p hp ↦ by
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.pos
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.two_le
          rw [Complex.ofReal_zero, mul_zero, sub_zero, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.log_nonneg (by linarith)), ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re, one_re,
            Real.rpow_neg_one, ← div_eq_mul_inv]).trans (by simpa only [Real.rpow_one] using hW_le)
      have hI0 : ‖I_ker 0‖ ≤ 1 := by
        dsimp only [I_ker]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
          intervalIntegral.integral_const, Complex.real_smul, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)]
        exact hlen
      exact (norm_sub_le _ _).trans (by linarith)
    · simp only [hij, ↓reduceIte]
      have hτ_lo : 1 ≤ |t i - t j| := hpair hi hj hij
      have hτ_hi : |t i - t j| ≤ 4 * X :=
        (abs_sub (t i) (t j)).trans (by linarith [ht_bd i hi, ht_bd j hj])
      have hτ_ne : t i - t j ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hτ_lo; norm_num at hτ_lo
      have hI_eq : I_ker (t i - t j) =
          ((x₂ : ℂ) ^ (1 - ((1 : ℂ) + Complex.I * ((t i - t j : ℝ) : ℂ))) -
            (x₁ : ℂ) ^ (1 - ((1 : ℂ) + Complex.I * ((t i - t j : ℝ) : ℂ)))) /
            (1 - ((1 : ℂ) + Complex.I * ((t i - t j : ℝ) : ℂ))) := by
        rw [show (1 : ℂ) - ((1 : ℂ) + Complex.I * ((t i - t j : ℝ) : ℂ)) =
          -Complex.I * ((t i - t j : ℝ) : ℂ) by ring]
        exact integral_exp_neg_I_mul_eq hx₁_pos hx₂_pos hτ_ne
      rw [hI_eq]
      exact hdec hX hP hPQ hQX le_rfl
        (by linarith [div_nonneg zero_le_two (Real.log_nonneg (by linarith : (1 : ℝ) ≤ X))])
        hτ_lo hτ_hi hfl
  have hrow_err : ∀ i ∈ s, ∑ j ∈ s, M_err i j ≤ 16 + (s.card : ℝ) * E_exp := fun i hi ↦ by
    rw [← Finset.add_sum_erase s (fun j ↦ M_err i j) hi]
    have hdiag : M_err i i = 16 := by simp [M_err]
    have hoff : ∑ j ∈ s.erase i, M_err i j = ((s.erase i).card : ℝ) * E_exp := by
      have hcongr : ∑ j ∈ s.erase i, M_err i j = ∑ _j ∈ s.erase i, E_exp :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp only [M_err, hne, ↓reduceIte]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((s.erase i).card : ℝ) ≤ (s.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset i s)
    rw [hdiag, hoff]; nlinarith
  have herr_bd : (∑ i ∈ s, ∑ j ∈ s, conj (A i) * A j * (S_ker (t i - t j) - I_ker (t i - t j))).re ≤
      (16 + (s.card : ℝ) * E_exp) * ∑ i ∈ s, ‖A i‖ ^ 2 := by
    have hre_le : (∑ i ∈ s, ∑ j ∈ s, conj (A i) * A j *
        (S_ker (t i - t j) - I_ker (t i - t j))).re ≤
        ∑ i ∈ s, ∑ j ∈ s, ‖A i‖ * ‖A j‖ * M_err i j := by
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun j hj ↦ (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (herr_pt i hi j hj) (by positivity)
    exact hre_le.trans (quad_form_le_of_symm_row_sum s A M_err hM_symm hM_nn hrow_err)
  rw [hsplit_re]; linarith

end PaperLib.Pretentious
