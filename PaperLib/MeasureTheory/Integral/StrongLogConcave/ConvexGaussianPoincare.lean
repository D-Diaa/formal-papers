/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.BrascampLieb
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Brascamp–Lieb Poincaré Inequality for Convex-Truncated Standard Gaussian Measures

This module proves the Brascamp–Lieb Poincaré variance inequality
$\mathrm{Var}_{\gamma_E|_K}(f) \le \int_E \|\nabla f(x)\|^2\,\mathrm{d}(\gamma_E|_K)(x)$
for the standard Gaussian measure $\gamma_E$ conditioned on any convex subset $K \subseteq E$ of
strictly positive Gaussian measure, for every everywhere-differentiable observable
$f \colon E \to \mathbb{R}$ with $f, \|\nabla f\| \in L^2(\gamma_E|_K)$.

The proof proceeds in two steps on top of the strongly log-concave Brascamp–Lieb inequality
(`PaperLib.MeasureTheory.Integral.StrongLogConcave.BrascampLieb`):
1. For $C^2_c$ observables, approximate $\gamma_E|_{\overline{K}}$ by the $1$-strongly log-concave
   measures with potentials $W_m(x) = m\,d_{\overline{K}}(x)^2 + \frac{1}{2}\|x\|^2$ and pass to
   the limit $m \to \infty$ by dominated convergence.
2. Reduce to compactly supported everywhere-differentiable observables $h$ via radial cutoffs, pick
   an interior ball $B(x_0, r) \subseteq K$, contract $K$ radially by $t \in (0, 1)$ so mollified
   approximants commute with $\nabla$ strictly inside $\mathrm{int}(K)$, and send $t \to 1^-$ via
   change of variables and dominated convergence.

We also deduce the linear and squared-norm variance bounds under convex-truncated standard
Gaussians, together with a concrete non-vacuity witness on $[-1, 1] \subseteq \mathbb{R}$.

## Main declarations

* `MeasureTheory.variance_le_integral_norm_gradient_sq_cond_stdGaussian`:
  Brascamp–Lieb Poincaré inequality for `ProbabilityTheory.cond (stdGaussian E) K` with `Convex ℝ K`
  and `0 < (stdGaussian E).real K`.
* `MeasureTheory.variance_inner_cond_stdGaussian_le`:
  variance of `x ↦ ⟪v, x⟫` under `cond (stdGaussian E) K` is at most `‖v‖ ^ 2`.
* `MeasureTheory.variance_norm_sq_cond_stdGaussian_le`:
  variance of `x ↦ ‖x‖ ^ 2` under `cond (stdGaussian E) K` is at most
  `4 * ∫ x, ‖x‖ ^ 2 ∂(cond (stdGaussian E) K)`.
* `MeasureTheory.variance_id_cond_stdGaussian_Icc_le`:
  nontrivial convex-truncated witness on `[-1, 1] ⊆ ℝ`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Convolution ENNReal NNReal Pointwise RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Penalization Approximation and Convex-Truncated Brascamp–Lieb Inequality -/

section ConvexTruncatedGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma tendsto_variance_of_tendsto_integral
    {μn : ℕ → Measure E} {μ : Measure E} [∀ n, IsProbabilityMeasure (μn n)]
    [IsProbabilityMeasure μ] {g : E → ℝ} {Mg : ℝ}
    (hg_m : Measurable g) (hg_bdd : ∀ x, |g x| ≤ Mg)
    (hm1 : Tendsto (fun n ↦ ∫ x, g x ∂(μn n)) atTop (𝓝 (∫ x, g x ∂μ)))
    (hm2 : Tendsto (fun n ↦ ∫ x, (g x) ^ 2 ∂(μn n)) atTop (𝓝 (∫ x, (g x) ^ 2 ∂μ))) :
    Tendsto (fun n ↦ variance g (μn n)) atTop (𝓝 (variance g μ)) := by
  have hmem : ∀ n, MemLp g 2 (μn n) := fun n ↦
    MemLp.of_bound hg_m.aestronglyMeasurable Mg
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bdd x)
  have hmem0 : MemLp g 2 μ :=
    MemLp.of_bound hg_m.aestronglyMeasurable Mg
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bdd x)
  have heq : (fun n ↦ variance g (μn n)) =
      fun n ↦ (∫ x, (g x) ^ 2 ∂(μn n)) - (∫ x, g x ∂(μn n)) ^ 2 :=
    funext fun n ↦ variance_eq_sub (hmem n)
  rw [heq, variance_eq_sub hmem0]
  exact hm2.sub (hm1.pow 2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma tendsto_variance_of_bound {μ : Measure E} [IsProbabilityMeasure μ]
    {gn : ℕ → E → ℝ} {h : E → ℝ} {M : ℝ}
    (hgn_m : ∀ n, AEStronglyMeasurable (gn n) μ) (hh2 : MemLp h 2 μ)
    (hbdd : ∀ n x, ‖gn n x‖ ≤ M) (hpt : ∀ x, Tendsto (fun n ↦ gn n x) atTop (𝓝 (h x))) :
    Tendsto (fun n ↦ variance (gn n) μ) atTop (𝓝 (variance h μ)) := by
  have h1 := tendsto_integral_of_dominated_convergence (fun _ ↦ M) hgn_m (integrable_const M)
    (fun n ↦ ae_of_all _ (hbdd n)) (ae_of_all _ hpt)
  have h2 : Tendsto (fun n ↦ ∫ x, (gn n x) ^ 2 ∂μ) atTop (𝓝 (∫ x, (h x) ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
      (fun n ↦ (hgn_m n).pow 2) (integrable_const _)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbdd n x) 2)
      (ae_of_all _ fun x ↦ (hpt x).pow 2)
  have hmem : ∀ n, MemLp (gn n) 2 μ := fun n ↦ MemLp.of_bound (hgn_m n) M (ae_of_all _ (hbdd n))
  have heq : (fun n ↦ variance (gn n) μ) = fun n ↦ (∫ x, (gn n x) ^ 2 ∂μ) - (∫ x, gn n x ∂μ) ^ 2 :=
    funext fun n ↦ variance_eq_sub (hmem n)
  rw [heq, variance_eq_sub hh2]
  exact h2.sub (h1.pow 2)

variable [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma convexOn_infDist_of_closed_convex {C : Set E} (hCne : C.Nonempty)
    (hCclosed : IsClosed C) (hCc : Convex ℝ C) :
    ConvexOn ℝ Set.univ (fun x : E ↦ Metric.infDist x C) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨p, hp, hpx⟩ := exists_norm_eq_iInf_of_complete_convex hCne hCclosed.isComplete hCc x
  obtain ⟨q, hq, hqy⟩ := exists_norm_eq_iInf_of_complete_convex hCne hCclosed.isComplete hCc y
  have hdist_eq : ∀ u : E, Metric.infDist u C = ⨅ w : C, ‖u - (w : E)‖ := fun u ↦ by
    rw [Metric.infDist_eq_iInf]; congr 1 with w; exact dist_eq_norm u w
  have hpq : a • p + b • q ∈ C := hCc hp hq ha hb hab
  calc Metric.infDist (a • x + b • y) C
      ≤ dist (a • x + b • y) (a • p + b • q) := Metric.infDist_le_dist_of_mem hpq
    _ = ‖a • (x - p) + b • (y - q)‖ := by rw [dist_eq_norm]; congr 1; simp only [smul_sub]; abel
    _ ≤ ‖a • (x - p)‖ + ‖b • (y - q)‖ := norm_add_le _ _
    _ = a * Metric.infDist x C + b * Metric.infDist y C := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          hdist_eq x, hdist_eq y, hpx, hqy]

private lemma stdGaussian_absolutelyContinuous_volume :
    (ProbabilityTheory.stdGaussian E) ≪ volume := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  exact withDensity_absolutelyContinuous volume _

private lemma ae_eq_closure_stdGaussian {K : Set E} (hK : Convex ℝ K) :
    (K : Set E) =ᵐ[ProbabilityTheory.stdGaussian E] closure K := by
  have hfr : (ProbabilityTheory.stdGaussian E) (frontier K) = 0 :=
    stdGaussian_absolutelyContinuous_volume (hK.addHaar_frontier volume)
  have hsub : closure K \ K ⊆ frontier K := fun x hx ↦ ⟨hx.1, fun hi ↦ hx.2 (interior_subset hi)⟩
  rw [ae_eq_set]
  exact ⟨by rw [Set.sdiff_eq_empty.mpr subset_closure]; simp, measure_mono_null hsub hfr⟩

private lemma cond_stdGaussian_eq_closure {K : Set E} (hK : Convex ℝ K) :
    ProbabilityTheory.cond (ProbabilityTheory.stdGaussian E) K =
      ProbabilityTheory.cond (ProbabilityTheory.stdGaussian E) (closure K) := by
  have hae := ae_eq_closure_stdGaussian hK
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hae,
    Measure.restrict_congr_set hae]

private lemma variance_le_integral_norm_gradient_sq_cond_stdGaussian_of_c2c
    {K : Set E} (hK : Convex ℝ K) (hKpos : 0 < (ProbabilityTheory.stdGaussian E).real K)
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) :
    variance g (ProbabilityTheory.cond (ProbabilityTheory.stdGaussian E) K) ≤
      ∫ x, ‖gradient g x‖ ^ 2 ∂(ProbabilityTheory.cond (ProbabilityTheory.stdGaussian E) K) := by
  rw [cond_stdGaussian_eq_closure hK]
  set γ := ProbabilityTheory.stdGaussian E
  set C := closure K
  have hCclosed : IsClosed C := isClosed_closure
  have hmeas_eq := measure_congr (ae_eq_closure_stdGaussian hK)
  have hCpos_real : 0 < γ.real C := by
    unfold Measure.real; rw [← hmeas_eq]; exact hKpos
  have hCpos : γ C ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hCpos_real
  have hCne : C.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; exact hCpos (by simp [h])
  have : IsProbabilityMeasure (ProbabilityTheory.cond γ C) :=
    ProbabilityTheory.cond_isProbabilityMeasure hCpos
  set cE : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hcE_pos : 0 < cE := Real.rpow_pos_of_pos (by positivity) _
  let Wm : ℕ → E → ℝ := fun m x ↦ (m : ℝ) * (Metric.infDist x C) ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2
  let wm : ℕ → E → ℝ := fun m x ↦ Real.exp (-(m : ℝ) * (Metric.infDist x C) ^ 2)
  have hWm_sc : ∀ m : ℕ, StrongConvexOn Set.univ 1 (Wm m) := fun m ↦ by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have heq : (fun x : E ↦ Wm m x - 1 / 2 * ‖x‖ ^ 2) =
        fun x : E ↦ (m : ℝ) * (Metric.infDist x C) ^ 2 := by ext x; dsimp only [Wm]; ring
    rw [heq]
    exact ((convexOn_infDist_of_closed_convex hCne hCclosed hK.closure).pow
      (fun _ _ ↦ Metric.infDist_nonneg) 2).smul (Nat.cast_nonneg m)
  have hwm_cont : ∀ m : ℕ, Continuous (wm m) := fun m ↦
    Real.continuous_exp.comp (continuous_const.mul ((Metric.continuous_infDist_pt C).pow 2))
  have hwm_bdd : ∀ m x, 0 ≤ wm m x ∧ wm m x ≤ 1 := fun m x ↦
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) (sq_nonneg _))⟩
  have hwm_lim : ∀ x : E,
      Tendsto (fun m : ℕ ↦ wm m x) atTop (𝓝 (C.indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
    by_cases hx : x ∈ C
    · simp only [Set.indicator_of_mem hx, wm, Metric.infDist_zero_of_mem hx, zero_pow two_ne_zero,
        mul_zero, Real.exp_zero]
      exact tendsto_const_nhds
    · simp only [Set.indicator_of_notMem hx, wm]
      have hd_pos : 0 < Metric.infDist x C := (hCclosed.notMem_iff_infDist_pos hCne).mp hx
      have hlin : Tendsto (fun m : ℕ ↦ -((m : ℝ) * (Metric.infDist x C) ^ 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const (pow_pos hd_pos 2))
      have h := Real.tendsto_exp_atBot.comp hlin
      simpa only [Function.comp_def, neg_mul] using h
  have hint_rel : ∀ (m : ℕ) (u : E → ℝ),
      ∫ x, Real.exp (-Wm m x) * u x = cE⁻¹ * ∫ x, wm m x * u x ∂γ := fun m u ↦ by
    have hmeas : Measurable (fun x : E ↦ ENNReal.ofReal (cE * Real.exp (-‖x‖ ^ 2 / 2))) :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_norm.pow 2).neg.div_const 2))).measurable.ennreal_ofReal
    rw [show γ = volume.withDensity fun x ↦ ENNReal.ofReal (cE * Real.exp (-‖x‖ ^ 2 / 2)) from
        TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      integral_withDensity_eq_integral_toReal_smul hmeas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    congr 1 with x
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      show Real.exp (-Wm m x) = Real.exp (-‖x‖ ^ 2 / 2) * wm m x by
        dsimp only [Wm, wm]; rw [← Real.exp_add]; congr 1; ring]
    field_simp [hcE_pos.ne']
  have hint_Wm_eq : ∀ (m : ℕ) (u : E → ℝ),
      ∫ x, u x ∂(logConcaveMeasure (Wm m)) = (∫ x, wm m x ∂γ)⁻¹ * ∫ x, wm m x * u x ∂γ :=
    fun m u ↦ by
      have hpart : logConcavePartition (Wm m) = cE⁻¹ * ∫ x, wm m x ∂γ := by
        simpa [logConcavePartition_def, mul_one] using hint_rel m (fun _ ↦ 1)
      rw [(hWm_sc m).integral_logConcaveMeasure_eq one_pos, hpart, hint_rel m u, mul_inv, inv_inv]
      field_simp [hcE_pos.ne']
  have hlim_wm : ∀ {u : E → ℝ} {M : ℝ}, Continuous u → (∀ x, |u x| ≤ M) →
      Tendsto (fun m : ℕ ↦ ∫ x, wm m x * u x ∂γ) atTop (𝓝 (∫ x in C, u x ∂γ)) :=
    fun {u M} hu hM ↦ by
      rw [← integral_indicator hCclosed.measurableSet]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ _)
        (fun m ↦ ((hwm_cont m).mul hu).aestronglyMeasurable) (integrable_const _)
        (fun m ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwm_bdd m x).1]
          exact (mul_le_mul_of_nonneg_left (hM x) (hwm_bdd m x).1).trans
            (mul_le_of_le_one_left ((abs_nonneg (u x)).trans (hM x)) (hwm_bdd m x).2))
        (ae_of_all _ fun x ↦ by
          have h1 := (hwm_lim x).mul_const (u x)
          by_cases hx : x ∈ C <;> simpa [Set.indicator, hx] using h1)
  have hZ_lim : Tendsto (fun m : ℕ ↦ ∫ x, wm m x ∂γ) atTop (𝓝 (γ.real C)) := by
    simpa only [mul_one, setIntegral_const, smul_eq_mul] using
      hlim_wm (u := fun _ ↦ (1 : ℝ)) (M := 1) continuous_const (fun _ ↦ by norm_num)
  have hlim_meas : ∀ {u : E → ℝ} {M : ℝ}, Continuous u → (∀ x, |u x| ≤ M) →
      Tendsto (fun m : ℕ ↦ ∫ x, u x ∂(logConcaveMeasure (Wm m))) atTop
        (𝓝 (∫ x, u x ∂(ProbabilityTheory.cond γ C))) := fun {u M} hu hM ↦ by
    simp_rw [hint_Wm_eq, show ∀ v : E → ℝ,
      ∫ x, v x ∂(ProbabilityTheory.cond γ C) = (γ.real C)⁻¹ * ∫ x in C, v x ∂γ from fun v ↦ by
        rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
          Measure.real_def]]
    exact (hZ_lim.inv₀ hCpos_real.ne').mul (hlim_wm hu hM)
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hg.continuous
  set Mg := max M₀ 0
  have hg_bdd : ∀ x, |g x| ≤ Mg := fun x ↦ (Real.norm_eq_abs _ ▸ hM₀ x).trans (le_max_left _ _)
  have hgrad_cont : Continuous (fun x : E ↦ ‖gradient g x‖ ^ 2) :=
    ((hg.gradient_right (m := 1) (by norm_num)).continuous.norm).pow 2
  have hgrad_supp : HasCompactSupport (fun x : E ↦ ‖gradient g x‖ ^ 2) :=
    hsupp.gradient.comp_left (g := fun v : E ↦ ‖v‖ ^ 2) (by simp)
  obtain ⟨G₀, hG₀⟩ := hgrad_supp.exists_bound_of_continuous hgrad_cont
  set Gg := max G₀ 0
  have hgrad_bdd : ∀ x, |‖gradient g x‖ ^ 2| ≤ Gg := fun x ↦
    (Real.norm_eq_abs _ ▸ hG₀ x).trans (le_max_left _ _)
  have : ∀ m, IsProbabilityMeasure (logConcaveMeasure (Wm m)) := fun m ↦
    (hWm_sc m).isProbabilityMeasure_logConcaveMeasure one_pos
  have hvar_lim := tendsto_variance_of_tendsto_integral hg.continuous.measurable hg_bdd
    (hlim_meas hg.continuous hg_bdd)
    (hlim_meas (u := fun x ↦ (g x) ^ 2) (M := Mg ^ 2) (hg.continuous.pow 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd x) 2)
  exact le_of_tendsto_of_tendsto hvar_lim (hlim_meas hgrad_cont hgrad_bdd)
    (Eventually.of_forall fun m ↦ by
      have hg_mem2 : MemLp g 2 (logConcaveMeasure (Wm m)) :=
        MemLp.of_bound hg.continuous.aestronglyMeasurable Mg
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bdd x)
      have hgrad_mem2 : MemLp (fun x ↦ ‖gradient g x‖) 2 (logConcaveMeasure (Wm m)) :=
        MemLp.of_bound
          (hg.gradient_right (m := 1) (by norm_num)).continuous.norm.aestronglyMeasurable
          (Real.sqrt Gg) (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact Real.le_sqrt_of_sq_le
              ((le_abs_self (‖gradient g x‖ ^ 2)).trans (hgrad_bdd x)))
      simpa only [inv_one, one_mul] using
        (hWm_sc m).variance_le_inv_mul_integral_norm_gradient_sq one_pos
          (hg.differentiable two_ne_zero) hg_mem2 hgrad_mem2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma ball_contract_subset_interior {K : Set E} (hK : Convex ℝ K)
    {x₀ : E} {r : ℝ} (hball : Metric.ball x₀ r ⊆ K)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {x : E} (hx : x ∈ closure K) :
    Metric.ball (x₀ + t • (x - x₀)) ((1 - t) * r) ⊆ interior K := by
  refine interior_maximal (fun u hu ↦ ?_) Metric.isOpen_ball
  rw [Metric.mem_ball, dist_eq_norm] at hu
  set y := (x₀ + t • (x - x₀)) - u
  have hy : ‖y‖ < (1 - t) * r := by rwa [norm_sub_rev]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  obtain ⟨x', hx'K, hx'dist⟩ := Metric.mem_closure_iff.mp hx (((1 - t) * r - ‖y‖) / t)
    (div_pos (sub_pos.mpr hy) ht0)
  set w' := x₀ - (1 - t)⁻¹ • y + (t / (1 - t)) • (x - x')
  have hw'_mem : w' ∈ K := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w' - x₀ = (1 - t)⁻¹ • (-y + t • (x - x')) := by
      dsimp only [w']; rw [smul_add, smul_neg, smul_smul, div_eq_inv_mul]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
    have htri : ‖-y + t • (x - x')‖ ≤ ‖y‖ + t * ‖x - x'‖ := by
      calc ‖-y + t • (x - x')‖ ≤ ‖-y‖ + ‖t • (x - x')‖ := norm_add_le _ _
        _ = ‖y‖ + t * ‖x - x'‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg ht0.le]
    have hx'norm : t * ‖x - x'‖ < (1 - t) * r - ‖y‖ := by
      rw [← dist_eq_norm, mul_comm]
      exact (lt_div_iff₀ ht0).mp hx'dist
    calc (1 - t)⁻¹ * ‖-y + t • (x - x')‖
        ≤ (1 - t)⁻¹ * (‖y‖ + t * ‖x - x'‖) := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr h1t.le)
      _ < (1 - t)⁻¹ * ((1 - t) * r) := mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr h1t)
      _ = r := inv_mul_cancel_left₀ h1t.ne' r
  have hu_eq : u = (1 - t) • w' + t • x' := by
    dsimp only [w', y]
    rw [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul,
      smul_smul, mul_div_cancel₀ _ h1t.ne']
    module
  rw [hu_eq]
  exact hK hw'_mem hx'K h1t.le ht0.le (by ring)

private lemma integral_indicator_comp_homothety {S : Set E} {G : E → ℝ} {F : E → E}
    {x₀ : E} {t : ℝ} (ht0 : 0 < t) :
    ∫ x, S.indicator (fun z ↦ G z * ‖F (x₀ + t • (z - x₀))‖ ^ 2) x =
      (t ^ Module.finrank ℝ E)⁻¹ *
        ∫ z, S.indicator G (x₀ + t⁻¹ • (z - x₀)) * ‖F z‖ ^ 2 := by
  have h1 : ∫ x, S.indicator (fun z ↦ G z * ‖F (x₀ + t • (z - x₀))‖ ^ 2) x =
      ∫ y, S.indicator (fun z ↦ G z * ‖F (x₀ + t • y)‖ ^ 2) (x₀ + y) := by
    rw [← integral_add_left_eq_self
      (fun x ↦ S.indicator (fun z ↦ G z * ‖F (x₀ + t • (z - x₀))‖ ^ 2) x) x₀]
    congr 1 with y
    by_cases hy : x₀ + y ∈ S <;> simp [Set.indicator, hy]
  have h2 : ∫ y, S.indicator (fun z ↦ G z * ‖F (x₀ + t • y)‖ ^ 2) (x₀ + y) =
      (t ^ Module.finrank ℝ E)⁻¹ * ∫ v, S.indicator
        (fun z ↦ G z * ‖F (x₀ + v)‖ ^ 2) (x₀ + t⁻¹ • v) := by
    have hs := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
      (fun v : E ↦ S.indicator (fun z ↦ G z * ‖F (x₀ + v)‖ ^ 2) (x₀ + t⁻¹ • v)) t (hR := ht0.le)
    simp only [smul_eq_mul, inv_smul_smul₀ ht0.ne'] at hs
    exact hs
  rw [h1, h2]
  congr 1
  rw [← integral_add_left_eq_self
    (fun z : E ↦ S.indicator G (x₀ + t⁻¹ • (z - x₀)) * ‖F z‖ ^ 2) x₀]
  congr 1 with v
  simp only [add_sub_cancel_left]
  by_cases hmem : x₀ + t⁻¹ • v ∈ S <;> simp [Set.indicator, hmem]

/-- **Convex-truncated standard Gaussian Brascamp–Lieb Poincaré inequality**: if `K ⊆ E` is convex
with `0 < (stdGaussian E).real K` and `f : E → ℝ` is everywhere differentiable with
`f, ‖gradient f ·‖ ∈ L²(cond (stdGaussian E) K)`, then
`variance f (cond (stdGaussian E) K) ≤ ∫ x, ‖gradient f x‖ ^ 2 ∂(cond (stdGaussian E) K)`. -/
theorem variance_le_integral_norm_gradient_sq_cond_stdGaussian
    {K : Set E} (hK : Convex ℝ K) (hKpos : 0 < (ProbabilityTheory.stdGaussian E).real K)
    {f : E → ℝ} (hf : Differentiable ℝ f)
    (hf2 : MemLp f 2 (ProbabilityTheory.cond (ProbabilityTheory.stdGaussian E) K))
    (hg2 : MemLp (fun x ↦ ‖gradient f x‖) 2
      (ProbabilityTheory.cond (ProbabilityTheory.stdGaussian E) K)) :
    variance f (ProbabilityTheory.cond (ProbabilityTheory.stdGaussian E) K) ≤
      ∫ x, ‖gradient f x‖ ^ 2 ∂(ProbabilityTheory.cond (ProbabilityTheory.stdGaussian E) K) := by
  set γ := ProbabilityTheory.stdGaussian E
  have hK_ne0 : γ K ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hKpos
  have : IsProbabilityMeasure (ProbabilityTheory.cond γ K) :=
    ProbabilityTheory.cond_isProbabilityMeasure hK_ne0
  have hmain := variance_le_integral_norm_gradient_sq_of_hasCompactSupport
    (μ := ProbabilityTheory.cond γ K) (C := 1)
    (fun h hh hsupp hh2 hhg2 ↦ ?_) hf hf2 hg2
  · simpa only [one_mul] using hmain
  rw [one_mul]
  have hvol_pos : 0 < (volume : Measure E) K := by
    by_contra h0
    exact hK_ne0 (stdGaussian_absolutelyContinuous_volume (nonpos_iff_eq_zero.mp (not_lt.mp h0)))
  obtain ⟨x₀, hx₀⟩ := (hK.addHaar_pos_iff_interior_nonempty (μ := volume)).mp hvol_pos
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hballK : Metric.ball x₀ r ⊆ K := hball.trans interior_subset
  set cE : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hcE_pos : 0 < cE := Real.rpow_pos_of_pos (by positivity) _
  set G : E → ℝ := fun x ↦ cE * Real.exp (-‖x‖ ^ 2 / 2)
  have hG_cont : Continuous G :=
    continuous_const.mul (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2))
  have hG_pos : ∀ x, 0 < G x := fun x ↦ mul_pos hcE_pos (Real.exp_pos _)
  have hG_le : ∀ x, G x ≤ cE := fun x ↦
    mul_le_of_le_one_right hcE_pos.le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖]))
  have hγ_eq : γ = volume.withDensity fun x ↦ ENNReal.ofReal (G x) :=
    TauCeti.Probability.stdGaussian_eq_withDensity_norm E
  have hK_ae_int_γ : (K : Set E) =ᵐ[γ] interior K := by
    have hsub : K \ interior K ⊆ frontier K := fun x hx ↦ ⟨subset_closure hx.1, hx.2⟩
    rw [ae_eq_set]
    exact ⟨stdGaussian_absolutelyContinuous_volume
        (measure_mono_null hsub (hK.addHaar_frontier volume)),
      by rw [Set.sdiff_eq_empty.mpr interior_subset]; simp⟩
  have hcond_int_eq : ∀ v : E → ℝ,
      ∫ x, v x ∂(ProbabilityTheory.cond γ K) =
        (γ.real K)⁻¹ * ∫ x, (interior K).indicator (fun z ↦ G z * v z) x := fun v ↦ by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      Measure.real_def, Measure.restrict_congr_set hK_ae_int_γ,
      ← integral_indicator isOpen_interior.measurableSet, hγ_eq,
      integral_withDensity_eq_integral_toReal_smul hG_cont.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 2 with x
    rw [ENNReal.toReal_ofReal (hG_pos x).le, smul_eq_mul]
    by_cases hx : x ∈ interior K <;> simp [Set.indicator, hx]
  set u : E → E := (interior K).indicator (gradient h)
  have hu_meas : Measurable u :=
    (TauCeti.measurable_gradient h).indicator isOpen_interior.measurableSet
  have hu_sq_int : Integrable (fun x : E ↦ ‖u x‖ ^ 2) volume := by
    by_cases hne : (tsupport h).Nonempty
    · obtain ⟨y₀, _, hy₀_min⟩ := hsupp.isCompact.exists_isMinOn hne hG_cont.continuousOn
      set c₀ := G y₀
      have hc₀ : 0 < c₀ := hG_pos y₀
      have hsq_cond : Integrable
          (fun x : E ↦ (interior K).indicator (fun z ↦ G z * ‖gradient h z‖ ^ 2) x) volume := by
        have h1 := hhg2.integrable_sq
        rw [ProbabilityTheory.cond, integrable_smul_measure
          (ENNReal.inv_ne_zero.mpr (measure_ne_top γ K)) (ENNReal.inv_ne_top.mpr hK_ne0),
          Measure.restrict_congr_set hK_ae_int_γ] at h1
        change IntegrableOn (fun x ↦ ‖gradient h x‖ ^ 2) (interior K) γ at h1
        rw [← integrable_indicator_iff isOpen_interior.measurableSet, hγ_eq,
          integrable_withDensity_iff hG_cont.measurable.ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
        refine h1.congr (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hG_pos x).le]
        by_cases hx : x ∈ interior K <;> simp [Set.indicator, hx, mul_comm]
      refine (hsq_cond.const_mul c₀⁻¹).mono' (hu_meas.norm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ interior K
      · simp only [u, Set.indicator_of_mem hx]
        by_cases hs : x ∈ tsupport h
        · have h1 := mul_le_mul_of_nonneg_right (hy₀_min hs) (sq_nonneg ‖gradient h x‖)
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₀.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul] at h2
        · rw [TauCeti.gradient_of_notMem_tsupport hs, norm_zero, zero_pow two_ne_zero]
          have := hG_pos x; positivity
      · simp only [u, Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero, mul_zero,
          le_refl]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : (fun x : E ↦ ‖u x‖ ^ 2) = fun _ ↦ 0 := by
        ext x
        have hx : x ∉ tsupport h := by simp [hne]
        by_cases hi : x ∈ interior K <;> simp [u, hi, TauCeti.gradient_of_notMem_tsupport hx]
      rw [h0]; exact integrable_zero E ℝ volume
  have hu_memLp2 : MemLp u 2 volume :=
    (memLp_two_iff_integrable_sq_norm hu_meas.aestronglyMeasurable).mpr hu_sq_int
  have hgrad_intOn : IntegrableOn (gradient h) (interior K) volume := by
    have : Fact (volume (tsupport h) < (∞ : ℝ≥0∞)) := ⟨hsupp.isCompact.measure_lt_top⟩
    have h1 : IntegrableOn u (tsupport h) volume :=
      (hu_memLp2.restrict (tsupport h)).integrable one_le_two
    rw [← integrable_indicator_iff (isClosed_tsupport h).measurableSet] at h1
    have hu_int1 : Integrable u volume := h1.congr (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ tsupport h
      · simp [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx, u]
        by_cases hi : x ∈ interior K <;> simp [hi, TauCeti.gradient_of_notMem_tsupport hx])
    exact (integrable_indicator_iff isOpen_interior.measurableSet).mp hu_int1
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hh.continuous
  set Mh := max M₀ 0
  have hh_bdd : ∀ x, ‖h x‖ ≤ Mh := fun x ↦ (hM₀ x).trans (le_max_left _ _)
  have hcontract : ∀ t : ℝ, 0 < t → t < 1 →
      variance (fun x ↦ h (x₀ + t • (x - x₀))) (ProbabilityTheory.cond γ K) ≤
        t ^ 2 * ∫ x, ‖u (x₀ + t • (x - x₀))‖ ^ 2 ∂(ProbabilityTheory.cond γ K) := by
    intro t ht0 ht1
    set Rt : ℝ := (1 - t) * r / 2
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hRt : 0 < Rt := by positivity
    let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hRt
    let φn : ℕ → E → ℝ := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] h
    let gn : ℕ → E → ℝ := fun n x ↦ φn n (x₀ + t • (x - x₀))
    have haff_cd : ContDiff ℝ 2 (fun x : E ↦ x₀ + t • (x - x₀)) :=
      contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const))
    have hφn_c2 : ∀ n, ContDiff ℝ 2 (φn n) := fun n ↦
      (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        ((ρ n).contDiff_normed (n := 2)) hh.continuous.locallyIntegrable
    have hgn_c2 : ∀ n, ContDiff ℝ 2 (gn n) := fun n ↦ (hφn_c2 n).comp haff_cd
    have hgn_supp : ∀ n, HasCompactSupport (gn n) := fun n ↦ by
      have hφ_supp : HasCompactSupport (φn n) :=
        ((isCompact_closedBall (0 : E) (ρ n).rOut).add hsupp.isCompact).of_isClosed_subset
          (isClosed_tsupport _) (ρ n).tsupport_normed_convolution_subset
      let eAff : E ≃ₜ E :=
        { toFun := fun x ↦ x₀ + t • (x - x₀)
          invFun := fun z ↦ x₀ + t⁻¹ • (z - x₀)
          left_inv := fun x ↦ by simp [smul_smul, inv_mul_cancel₀ ht0.ne']
          right_inv := fun z ↦ by simp [smul_smul, mul_inv_cancel₀ ht0.ne']
          continuous_toFun := haff_cd.continuous
          continuous_invFun := continuous_const.add
            (continuous_const.smul (continuous_id.sub continuous_const)) }
      exact hφ_supp.comp_homeomorph eAff
    have hgn_grad : ∀ n x, gradient (gn n) x = t • gradient (φn n) (x₀ + t • (x - x₀)) :=
      fun n x ↦ by
        apply ext_inner_right ℝ; intro v
        have hlin : HasFDerivAt (fun z : E ↦ x₀ + t • (z - x₀))
            (t • ContinuousLinearMap.id ℝ E) x := by
          simpa using (((hasFDerivAt_id x).sub_const x₀).const_smul t).const_add x₀
        have hc : HasFDerivAt (gn n)
            ((InnerProductSpace.toDual ℝ E) (gradient (φn n) (x₀ + t • (x - x₀)))
              ∘L (t • ContinuousLinearMap.id ℝ E)) x :=
          ((hφn_c2 n).differentiable two_ne_zero _).hasGradientAt.hasFDerivAt.comp x hlin
        rw [inner_gradient_left, hc.fderiv, comp_apply, smul_apply, id_apply,
          InnerProductSpace.toDual_apply_apply, inner_smul_right, inner_smul_left,
          RCLike.conj_to_real]
    have hφn_grad_int : ∀ n, ∀ x ∈ interior K,
        gradient (φn n) (x₀ + t • (x - x₀)) =
          ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] u) (x₀ + t • (x - x₀)) := fun n x hx ↦ by
      refine gradient_convolution_eq_of_differentiable hh isOpen_interior hgrad_intOn
        ((ρ n).contDiff_normed (n := 1)) (ρ n).hasCompactSupport_normed fun y hy ↦ ?_
      refine ball_contract_subset_interior hK hballK ht0 ht1
        (subset_closure (interior_subset hx)) ?_
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      rw [(ρ n).tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right,
        ContDiffBump.rOut_shrinking] at hy
      have hdiv : Rt / ((n : ℝ) + 1) ≤ Rt :=
        div_le_self hRt.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp only [Rt] at hdiv hRt ⊢
      linarith
    have hmemt : MemLp (fun x ↦ h (x₀ + t • (x - x₀))) 2 (ProbabilityTheory.cond γ K) :=
      MemLp.of_bound (hh.continuous.comp haff_cd.continuous).aestronglyMeasurable Mh
        (ae_of_all _ fun _ ↦ hh_bdd _)
    have hvar_lim := tendsto_variance_of_bound (μ := ProbabilityTheory.cond γ K) (M := Mh)
      (fun n ↦ (hgn_c2 n).continuous.aestronglyMeasurable) hmemt
      (fun n _ ↦ (ρ n).norm_normed_convolution_le hh_bdd _)
      (fun _ ↦ ContDiffBump.convolution_tendsto_right_of_continuous
        (ContDiffBump.tendsto_rOut_shrinking hRt) hh.continuous _)
    have hrhs_lim : Tendsto (fun n ↦ ∫ x, ‖gradient (gn n) x‖ ^ 2 ∂(ProbabilityTheory.cond γ K))
        atTop (𝓝 (t ^ 2 * ∫ x, ‖u (x₀ + t • (x - x₀))‖ ^ 2 ∂(ProbabilityTheory.cond γ K))) := by
      let wt : E → ℝ := fun z ↦ (interior K).indicator G (x₀ + t⁻¹ • (z - x₀))
      have hwt_m : AEStronglyMeasurable wt volume :=
        ((hG_cont.measurable.indicator isOpen_interior.measurableSet).comp
          (continuous_const.add (continuous_const.smul
            (continuous_id.sub continuous_const))).measurable).aestronglyMeasurable
      have hwt_nn : ∀ z, 0 ≤ wt z := fun z ↦ by
        dsimp only [wt]; by_cases hmem : x₀ + t⁻¹ • (z - x₀) ∈ interior K <;>
          simp [Set.indicator, hmem, (hG_pos _).le]
      have hwt_le : ∀ z, wt z ≤ cE := fun z ↦ by
        dsimp only [wt]; by_cases hmem : x₀ + t⁻¹ • (z - x₀) ∈ interior K <;>
          simp [Set.indicator, hmem, hG_le, hcE_pos.le]
      let Fn : ℕ → E → E := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] u
      have hFn_lp2 : ∀ n, MemLp (Fn n) 2 volume := fun n ↦
        (TauCeti.eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top (ρ n) hu_memLp2).trans_lt
          hu_memLp2
      have hwt_lim := tendsto_integral_mul_norm_sq_of_tendsto_eLpNorm_two
        hwt_m hwt_nn hwt_le hu_memLp2 hFn_lp2
        (TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top
          (ContDiffBump.tendsto_rOut_shrinking hRt) hu_memLp2)
      have heq_n : ∀ n, ∫ x, ‖gradient (gn n) x‖ ^ 2 ∂(ProbabilityTheory.cond γ K) =
          (γ.real K)⁻¹ * (t ^ 2 * ((t ^ Module.finrank ℝ E)⁻¹ * ∫ z, wt z * ‖Fn n z‖ ^ 2)) :=
        fun n ↦ by
          rw [hcond_int_eq]
          have hcongr : ∫ x, (interior K).indicator (fun z ↦ G z * ‖gradient (gn n) z‖ ^ 2) x =
              t ^ 2 * ∫ x, (interior K).indicator
                (fun z ↦ G z * ‖Fn n (x₀ + t • (z - x₀))‖ ^ 2) x := by
            rw [← integral_const_mul]; congr 1 with x
            by_cases hx : x ∈ interior K
            · simp only [Set.indicator_of_mem hx, hgn_grad n x, hφn_grad_int n x hx,
                norm_smul, Real.norm_of_nonneg ht0.le, mul_pow, Fn]; ring
            · simp [Set.indicator_of_notMem hx]
          rw [hcongr, integral_indicator_comp_homothety ht0]
      have heq_lim : t ^ 2 * ∫ x, ‖u (x₀ + t • (x - x₀))‖ ^ 2 ∂(ProbabilityTheory.cond γ K) =
          (γ.real K)⁻¹ * (t ^ 2 * ((t ^ Module.finrank ℝ E)⁻¹ * ∫ z, wt z * ‖u z‖ ^ 2)) := by
        rw [hcond_int_eq, integral_indicator_comp_homothety ht0]; ring
      simp_rw [heq_n, heq_lim]
      exact ((hwt_lim.const_mul (t ^ Module.finrank ℝ E)⁻¹).const_mul (t ^ 2)).const_mul
        (γ.real K)⁻¹
    exact le_of_tendsto_of_tendsto hvar_lim hrhs_lim
      (Eventually.of_forall fun n ↦
        variance_le_integral_norm_gradient_sq_cond_stdGaussian_of_c2c hK hKpos
          (hgn_c2 n) (hgn_supp n))
  let tm : ℕ → ℝ := fun m ↦ 1 - ((m : ℝ) + 2)⁻¹
  have htm_pos : ∀ m, 0 < tm m := fun m ↦ by
    dsimp only [tm]
    linarith [inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) < m + 2)]
  have htm_lt1 : ∀ m, tm m < 1 := fun m ↦ by
    dsimp only [tm]; linarith [show (0 : ℝ) < ((m : ℝ) + 2)⁻¹ by positivity]
  have htm_lim : Tendsto tm atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [tm] using tendsto_const_nhds.sub h0
  have hvar_tm := tendsto_variance_of_bound (μ := ProbabilityTheory.cond γ K) (M := Mh)
    (fun m ↦ (hh.continuous.comp (continuous_const.add
      (continuous_const.smul (continuous_id.sub continuous_const)))).aestronglyMeasurable)
    hh2 (fun _ _ ↦ hh_bdd _) fun x ↦ by
      have harg : Tendsto (fun m ↦ x₀ + tm m • (x - x₀)) atTop (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x₀)).add (htm_lim.smul_const (x - x₀))
      exact (hh.continuous.tendsto x).comp harg
  have hrhs_tm : Tendsto (fun m ↦ (tm m) ^ 2 *
      ∫ x, ‖u (x₀ + tm m • (x - x₀))‖ ^ 2 ∂(ProbabilityTheory.cond γ K)) atTop
      (𝓝 (∫ x, ‖gradient h x‖ ^ 2 ∂(ProbabilityTheory.cond γ K))) := by
    have hint_lim : Tendsto (fun m ↦
        ∫ z, (interior K).indicator G (x₀ + (tm m)⁻¹ • (z - x₀)) * ‖u z‖ ^ 2) atTop
        (𝓝 (∫ z, G z * ‖u z‖ ^ 2)) := by
      refine tendsto_integral_of_dominated_convergence (fun z ↦ cE * ‖u z‖ ^ 2)
        (fun m ↦ (((hG_cont.measurable.indicator isOpen_interior.measurableSet).comp
          ((continuous_const.add (continuous_const.smul
            (continuous_id.sub continuous_const))).measurable)).aestronglyMeasurable).mul
          hu_sq_int.aestronglyMeasurable)
        (hu_sq_int.const_mul cE)
        (fun m ↦ ae_of_all _ fun z ↦ by
          by_cases hmem : x₀ + (tm m)⁻¹ • (z - x₀) ∈ interior K
          · simp only [Set.indicator_of_mem hmem, Real.norm_of_nonneg
              (mul_nonneg (hG_pos _).le (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right (hG_le _) (sq_nonneg _)
          · simp only [Set.indicator_of_notMem hmem, zero_mul, norm_zero]
            exact mul_nonneg hcE_pos.le (sq_nonneg _))
        (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ interior K
      · have harg : Tendsto (fun m ↦ x₀ + (tm m)⁻¹ • (z - x₀)) atTop (𝓝 z) := by
          simpa using (tendsto_const_nhds (x := x₀)).add
            ((htm_lim.inv₀ one_ne_zero).smul_const (z - x₀))
        have hev : ∀ᶠ m in atTop, x₀ + (tm m)⁻¹ • (z - x₀) ∈ interior K :=
          harg.eventually (isOpen_interior.mem_nhds hz)
        refine (((hG_cont.tendsto z).comp harg).mul_const (‖u z‖ ^ 2)).congr' ?_
        filter_upwards [hev] with m hm; simp [Set.indicator_of_mem hm]
      · simp only [u, Set.indicator_of_notMem hz, norm_zero, zero_pow two_ne_zero, mul_zero]
        exact tendsto_const_nhds
    have hcov_m : ∀ m, ∫ x, ‖u (x₀ + tm m • (x - x₀))‖ ^ 2 ∂(ProbabilityTheory.cond γ K) =
        (γ.real K)⁻¹ * ((tm m ^ Module.finrank ℝ E)⁻¹ *
          ∫ z, (interior K).indicator G (x₀ + (tm m)⁻¹ • (z - x₀)) * ‖u z‖ ^ 2) := fun m ↦ by
      rw [hcond_int_eq, integral_indicator_comp_homothety (htm_pos m)]
    have hrhs_eq : ∫ x, ‖gradient h x‖ ^ 2 ∂(ProbabilityTheory.cond γ K) =
        (γ.real K)⁻¹ * ∫ z, G z * ‖u z‖ ^ 2 := by
      rw [hcond_int_eq]; congr 2 with z
      by_cases hz : z ∈ interior K <;> simp [u, hz]
    simp_rw [hcov_m, hrhs_eq]
    have hcoeff : Tendsto (fun m : ℕ ↦ (tm m) ^ 2 * ((γ.real K)⁻¹ *
        ((tm m ^ Module.finrank ℝ E)⁻¹ *
          ∫ z, (interior K).indicator G (x₀ + (tm m)⁻¹ • (z - x₀)) * ‖u z‖ ^ 2))) atTop
        (𝓝 (1 ^ 2 * ((γ.real K)⁻¹ * ((1 ^ Module.finrank ℝ E)⁻¹ * ∫ z, G z * ‖u z‖ ^ 2)))) :=
      (htm_lim.pow 2).mul
        ((((htm_lim.pow _).inv₀ (by simp)).mul hint_lim).const_mul (γ.real K)⁻¹)
    simpa only [one_pow, inv_one, one_mul] using hcoeff
  exact le_of_tendsto_of_tendsto hvar_tm hrhs_tm
    (Eventually.of_forall fun m ↦ hcontract (tm m) (htm_pos m) (htm_lt1 m))

/-! ### 2. Linear and Squared-Norm Variance Corollaries -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma memLp_cond_of_memLp {F : Type*} [NormedAddCommGroup F] {μ : Measure E}
    {K : Set E} {g : E → F} {p : ℝ≥0∞} (hK : μ K ≠ 0) (hg : MemLp g p μ) :
    MemLp g p (ProbabilityTheory.cond μ K) := by
  rw [ProbabilityTheory.cond]
  exact (hg.restrict K).smul_measure (ENNReal.inv_ne_top.mpr hK)

private lemma memLp_norm_pow_stdGaussian (k : ℕ) :
    MemLp (fun x : E ↦ ‖x‖ ^ k) 2 (ProbabilityTheory.stdGaussian E) := by
  rw [stdGaussian_eq_logConcaveMeasure_half_norm_sq]
  set W : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hW : StrongConvexOn Set.univ 1 W := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have : (fun x : E ↦ W x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by ext x; simp [W]
    rw [this]; exact convexOn_const 0 convex_univ
  have : IsProbabilityMeasure (logConcaveMeasure W) :=
    hW.isProbabilityMeasure_logConcaveMeasure one_pos
  by_cases hk : k = 0
  · subst hk; simpa using memLp_const (1 : ℝ)
  · have hfm := hW.hasFiniteMoment_logConcaveMeasure one_pos (p := ((2 * k : ℕ) : ℝ≥0∞))
      (ENNReal.natCast_ne_top _)
    have hmem_id : MemLp (id : E → E) ((2 * k : ℕ) : ℝ≥0∞) (logConcaveMeasure W) := hfm.memLp_id
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (f := fun x : E ↦ ‖x‖ ^ k) (p := 2) (by norm_num)
      ENNReal.ofNat_ne_top (continuous_norm.pow k).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    have hfin : eLpNorm (id : E → E) ((2 * k : ℕ) : ℝ≥0∞) (logConcaveMeasure W) < (∞ : ℝ≥0∞) :=
      hmem_id
    rw [eLpNorm_eq_eLpNorm' (by positivity) (ENNReal.natCast_ne_top _)
      continuous_id.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm] at hfin
    have hlt : ∫⁻ x : E, ‖x‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂(logConcaveMeasure W) < (∞ : ℝ≥0∞) := by
      have hpos : (0 : ℝ) < (1 / ((2 * k : ℕ) : ℝ)) := by positivity
      have hfin' : (∫⁻ x : E, ‖x‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂(logConcaveMeasure W)) ^
          (1 / ((2 * k : ℕ) : ℝ)) < (∞ : ℝ≥0∞) := by simpa using hfin
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos hpos] at hfin'
      exact lt_irrefl _ hfin'
    refine lt_of_le_of_lt (le_of_eq ?_) hlt
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_of_nonneg (pow_nonneg (norm_nonneg x) k),
      ENNReal.ofReal_pow (norm_nonneg x), ofReal_norm, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    congr 1; push_cast; ring

/-- **Linear variance bound under a convex-truncated standard Gaussian**: for any convex set
`K ⊆ E` with `0 < (stdGaussian E).real K` and any direction `v : E`,
`variance (fun x ↦ ⟪v, x⟫) (cond (stdGaussian E) K) ≤ ‖v‖ ^ 2`. -/
theorem variance_inner_cond_stdGaussian_le
    {K : Set E} (hK : Convex ℝ K) (hKpos : 0 < (ProbabilityTheory.stdGaussian E).real K) (v : E) :
    variance (fun x : E ↦ ⟪v, x⟫)
      (ProbabilityTheory.cond (ProbabilityTheory.stdGaussian E) K) ≤ ‖v‖ ^ 2 := by
  set γ := ProbabilityTheory.stdGaussian E
  have hK_ne0 : γ K ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hKpos
  have : IsProbabilityMeasure (ProbabilityTheory.cond γ K) :=
    ProbabilityTheory.cond_isProbabilityMeasure hK_ne0
  have hgrad : ∀ x : E, gradient (fun y : E ↦ ⟪v, y⟫) x = v := fun x ↦ by
    apply ext_inner_right ℝ; intro w
    have hfd : HasFDerivAt (fun y : E ↦ ⟪v, y⟫) (innerSL ℝ v) x := (innerSL ℝ v).hasFDerivAt
    rw [inner_gradient_left, hfd.fderiv, innerSL_apply_apply, real_inner_comm]
  have hf_diff : Differentiable ℝ (fun y : E ↦ ⟪v, y⟫) := (innerSL ℝ v).differentiable
  have hf2 : MemLp (fun y : E ↦ ⟪v, y⟫) 2 (ProbabilityTheory.cond γ K) := by
    have hnorm1 : MemLp (fun x : E ↦ ‖x‖) 2 γ := by
      simpa using memLp_norm_pow_stdGaussian (E := E) 1
    exact memLp_cond_of_memLp hK_ne0 ((hnorm1.const_mul ‖v‖).mono'
      (innerSL ℝ v).continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ norm_inner_le_norm v x))
  have hg2 : MemLp (fun x : E ↦ ‖gradient (fun y : E ↦ ⟪v, y⟫) x‖) 2
      (ProbabilityTheory.cond γ K) := by
    simp_rw [hgrad]; exact memLp_const ‖v‖
  have hbl := variance_le_integral_norm_gradient_sq_cond_stdGaussian hK hKpos hf_diff hf2 hg2
  simpa only [hgrad, integral_const, probReal_univ, smul_eq_mul, one_mul] using hbl

/-- **Squared-norm variance bound under a convex-truncated standard Gaussian**: for any convex set
`K ⊆ E` with `0 < (stdGaussian E).real K`,
`variance (fun x ↦ ‖x‖ ^ 2) (cond (stdGaussian E) K) ≤ 4 * ∫ x, ‖x‖ ^ 2 ∂(cond (stdGaussian E) K)`.
-/
theorem variance_norm_sq_cond_stdGaussian_le
    {K : Set E} (hK : Convex ℝ K) (hKpos : 0 < (ProbabilityTheory.stdGaussian E).real K) :
    variance (fun x : E ↦ ‖x‖ ^ 2)
      (ProbabilityTheory.cond (ProbabilityTheory.stdGaussian E) K) ≤
      4 * ∫ x : E, ‖x‖ ^ 2 ∂(ProbabilityTheory.cond (ProbabilityTheory.stdGaussian E) K) := by
  set γ := ProbabilityTheory.stdGaussian E
  have hK_ne0 : γ K ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hKpos
  have hf_diff : Differentiable ℝ (fun x : E ↦ ‖x‖ ^ 2) :=
    (contDiff_norm_sq ℝ (n := (2 : WithTop ℕ∞))).differentiable two_ne_zero
  have hgrad : ∀ x : E, gradient (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := fun x ↦ by
    simpa using TauCeti.gradient_norm_sq_sub (0 : E) x
  have hgnorm : ∀ x : E, ‖gradient (fun y : E ↦ ‖y‖ ^ 2) x‖ = 2 * ‖x‖ := fun x ↦ by
    rw [hgrad x, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hf2 : MemLp (fun x : E ↦ ‖x‖ ^ 2) 2 (ProbabilityTheory.cond γ K) :=
    memLp_cond_of_memLp hK_ne0 (memLp_norm_pow_stdGaussian (E := E) 2)
  have hg2 : MemLp (fun x : E ↦ ‖gradient (fun y : E ↦ ‖y‖ ^ 2) x‖) 2
      (ProbabilityTheory.cond γ K) := by
    simp_rw [hgnorm]
    have h1 : MemLp (fun x : E ↦ ‖x‖) 2 γ := by simpa using memLp_norm_pow_stdGaussian (E := E) 1
    exact memLp_cond_of_memLp hK_ne0 (h1.const_mul 2)
  have hbl := variance_le_integral_norm_gradient_sq_cond_stdGaussian hK hKpos hf_diff hf2 hg2
  have hrhs : ∫ x : E, ‖gradient (fun y : E ↦ ‖y‖ ^ 2) x‖ ^ 2 ∂(ProbabilityTheory.cond γ K) =
      4 * ∫ x : E, ‖x‖ ^ 2 ∂(ProbabilityTheory.cond γ K) := by
    simp_rw [hgnorm, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, integral_const_mul]
  rwa [hrhs] at hbl

end ConvexTruncatedGaussian

/-! ### 3. Concrete Non-Vacuity Witness -/

section Witness

/-- **Nontrivial convex-truncated witness**: the compact interval `[-1, 1] ⊆ ℝ` is convex, carries
strictly positive standard Gaussian probability mass, and satisfies
`variance id (cond (stdGaussian ℝ) (Icc (-1) 1)) ≤ 1`. -/
theorem variance_id_cond_stdGaussian_Icc_le :
    Convex ℝ (Set.Icc (-1 : ℝ) 1) ∧
      0 < (ProbabilityTheory.stdGaussian ℝ).real (Set.Icc (-1 : ℝ) 1) ∧
      variance (id : ℝ → ℝ)
        (ProbabilityTheory.cond (ProbabilityTheory.stdGaussian ℝ) (Set.Icc (-1 : ℝ) 1)) ≤ 1 := by
  have hconv : Convex ℝ (Set.Icc (-1 : ℝ) 1) := convex_Icc (-1 : ℝ) 1
  have hpos : 0 < (ProbabilityTheory.stdGaussian ℝ).real (Set.Icc (-1 : ℝ) 1) := by
    have hopen : (ProbabilityTheory.stdGaussian ℝ).IsOpenPosMeasure := by
      rw [stdGaussian_eq_logConcaveMeasure_half_norm_sq]
      have hW : StrongConvexOn Set.univ 1 (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
        rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
        have : (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
          ext x; ring
        rw [this]; exact convexOn_const 0 convex_univ
      exact hW.isOpenPosMeasure_logConcaveMeasure one_pos
    have hpos_oo : 0 < (ProbabilityTheory.stdGaussian ℝ) (Set.Ioo (-1 : ℝ) 1) :=
      isOpen_Ioo.measure_pos _ ⟨0, by norm_num⟩
    have hpos_cc : 0 < (ProbabilityTheory.stdGaussian ℝ) (Set.Icc (-1 : ℝ) 1) :=
      lt_of_lt_of_le hpos_oo (measure_mono Set.Ioo_subset_Icc_self)
    exact ENNReal.toReal_pos hpos_cc.ne' (measure_ne_top _ _)
  refine ⟨hconv, hpos, ?_⟩
  have h := variance_inner_cond_stdGaussian_le hconv hpos (1 : ℝ)
  have hid : (fun x : ℝ ↦ ⟪(1 : ℝ), x⟫) = id := by ext x; simp
  rw [← hid]
  simpa using h

end Witness

end MeasureTheory
