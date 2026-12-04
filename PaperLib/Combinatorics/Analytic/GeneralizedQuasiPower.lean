module

public import PaperLib.Combinatorics.Analytic.QuasiPower

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Generalized Quasi-Powers Theorem for Variable-Exponent Generating Functions

This module proves the Generalized Quasi-Powers Theorem (Flajolet–Sedgewick,
*Analytic Combinatorics*, Theorem IX.13) for sequences of discrete probability distributions
`μ : ℕ → Measure ℕ` whose complex probability generating functions satisfy
`complexPgf (μ n) z ~ exp (h n z - h n 1)` uniformly on `Metric.closedBall 1 δ` (`δ > 0`), with
analytic exponents `h n` that are real-valued near `1`, diverging variance proxy
`v n := (deriv (h n) 1 + deriv (deriv (h n)) 1).re → +∞`, and third-derivative condition
`iteratedDeriv 3 (h n) = o(v n ^ (3 / 2))` uniformly on `Metric.closedBall 1 δ`.

Building on supporting infrastructure from `PaperLib.Combinatorics.Analytic.QuasiPower`
(`complexPgf`, Cauchy closed-disc estimates, product and exponential derivative formulas at `1`,
the third-order chain rule along `u ↦ exp (I * u)`, and symmetric second-order Taylor remainder
bounds), the proof proceeds in four stages:

1. **Moment asymptotics**: Cauchy derivative bounds on the relative error
   `complexPgf (μ n) / exp (h n · - h n 1) - 1` yield `o(1)` convergence of the means to
   `m n := (deriv (h n) 1).re` and of the variances to `v n`.
2. **Mean growth bound `m n = o(v n ^ (3 / 2))`**: positivity of the real PGF on `[1, 1 + δ]`
   combined with Jensen's inequality and Taylor bounds at `1 + r_s` forces the linear term `m n`
   to satisfy `m n = o(v n ^ (3 / 2))`.
3. **Characteristic function convergence**: composing `h n` with `u ↦ exp (I * u)` and applying
   the third-order Taylor remainder at `u = t / σ n` shows that the standardized characteristic
   functions converge pointwise to `t ↦ exp (-t ^ 2 / 2)`.
4. **Lévy's continuity theorem**: pointwise characteristic function convergence implies
   `TendstoInDistribution` of the standardized random variables to `gaussianReal 0 1`.

## Main declarations

- `Combinatorics.Analytic.generalized_quasiPower_clt`: `o(1)` mean and variance asymptotics and
  convergence in distribution of standardized random variables to `gaussianReal 0 1` under
  variable-exponent quasi-power approximations.
- `Combinatorics.Analytic.binomial_half_generalized_quasiPower_clt`: specialization to
  `ProbabilityTheory.binomial n ⟨1 / 2, by norm_num⟩`.
-/

public section

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Combinatorics.Analytic

private lemma analyticAt_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (m : ℕ) : AnalyticAt ℂ (iteratedDeriv m f) z := by
  induction m generalizing f with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ']; exact ih hf.deriv

private lemma summable_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] :
    Summable (fun k : ℕ ↦ μ.real {k}) := by
  refine summable_of_sum_range_le (c := μ.real Set.univ) (fun _ ↦ measureReal_nonneg) fun K ↦ ?_
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint (fun k : ℕ ↦ ({k} : Set ℕ)) := by
    intro _ _ _ _ hij
    exact Set.disjoint_singleton.mpr hij
  have hmeas : ∀ k ∈ Finset.range K, MeasurableSet ({k} : Set ℕ) :=
    fun k _ ↦ MeasurableSet.singleton k
  have hle : ∑ k ∈ Finset.range K, μ {k} ≤ μ Set.univ := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact measure_mono (Set.subset_univ _)
  have htoReal := ENNReal.toReal_mono (measure_ne_top μ Set.univ) hle
  rw [ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ {k})] at htoReal
  simp_rw [measureReal_def]
  exact htoReal

private lemma summable_pow_of_analyticOnNhd_one {μ : Measure ℕ} [IsFiniteMeasure μ]
    {δ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hrδ : 4 * r ≤ δ)
    (hP : AnalyticOnNhd ℂ (complexPgf μ) (Metric.ball 1 δ)) :
    Summable (fun k : ℕ ↦ μ.real {k} * (1 + r) ^ k) ∧
      (∑' k : ℕ, μ.real {k} * (1 + r) ^ k) ≤ (complexPgf μ ((1 + r : ℝ) : ℂ)).re := by
  let c : ℝ := 1 - r
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hball : Metric.ball (c : ℂ) (3 * r) ⊆ Metric.ball (1 : ℂ) δ := fun z hz ↦ by
    rw [Metric.mem_ball] at hz ⊢
    have hdist : dist (c : ℂ) 1 = r := by
      rw [Complex.dist_eq, show (c : ℂ) - 1 = ((-r : ℝ) : ℂ) by dsimp [c]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr0]
    linarith [dist_triangle z (c : ℂ) 1]
  have hz_mem : ((1 + r : ℝ) : ℂ) ∈ Metric.ball (c : ℂ) (3 * r) := by
    rw [Metric.mem_ball, Complex.dist_eq, show ((1 + r : ℝ) : ℂ) - (c : ℂ) = ((2 * r : ℝ) : ℂ) by
      dsimp [c]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have htaylor := Complex.hasSum_taylorSeries_on_ball (hP.mono hball).differentiableOn hz_mem
  have htaylor_re : HasSum (fun m : ℕ ↦
      (Nat.factorial m : ℝ)⁻¹ * (2 * r) ^ m * (iteratedDeriv m (complexPgf μ) (c : ℂ)).re)
      (complexPgf μ ((1 + r : ℝ) : ℂ)).re := by
    refine (Complex.reCLM.hasSum htaylor).congr_fun fun m ↦ ?_
    rw [Complex.reCLM_apply, show ((1 + r : ℝ) : ℂ) - (c : ℂ) = ((2 * r : ℝ) : ℂ) by
      dsimp [c]; push_cast; ring, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_pow,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
  have hp := hasFPowerSeriesOnBall_complexPgf_of_summable (μ := μ) zero_lt_one
    (by simpa using summable_measureReal_singleton μ)
  have hc_ball : ‖(c : ℂ)‖ₑ < ENNReal.ofReal 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_one, ENNReal.ofReal_lt_one, Complex.norm_real,
      Real.norm_of_nonneg hc0.le]
    exact hc1
  have hsum_c : ∀ m : ℕ,
      Summable (fun k : ℕ ↦ (k.descFactorial m : ℝ) * μ.real {k} * c ^ (k - m)) :=
    fun m ↦ summable_descFactorial_mul_pow_of_lt_one hc0 hc1 m
  have hderiv_re : ∀ m : ℕ, (iteratedDeriv m (complexPgf μ) (c : ℂ)).re =
      ∑' k : ℕ, (k.descFactorial m : ℝ) * μ.real {k} * c ^ (k - m) := fun m ↦ by
    have hts := hp.iteratedDeriv_eq_tsum_descFactorial_mul_pow hc_ball m
    have hsumC : HasSum (fun k : ℕ ↦
        (k.descFactorial m : ℂ) * ((μ.real {k} : ℝ) : ℂ) * (c : ℂ) ^ (k - m))
        (((∑' k : ℕ, (k.descFactorial m : ℝ) * μ.real {k} * c ^ (k - m) : ℝ)) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_pow] using Complex.ofRealCLM.hasSum (hsum_c m).hasSum
    rw [hts, hsumC.tsum_eq, Complex.ofReal_re]
  have hpartial : ∀ K : ℕ, ∑ k ∈ Finset.range K, μ.real {k} * (1 + r) ^ k ≤
      (complexPgf μ ((1 + r : ℝ) : ℂ)).re := fun K ↦ by
    have hswap : ∑ k ∈ Finset.range K, μ.real {k} * (1 + r) ^ k =
        ∑ m ∈ Finset.range K, (Nat.factorial m : ℝ)⁻¹ * (2 * r) ^ m *
          ∑ k ∈ Finset.range K, (k.descFactorial m : ℝ) * μ.real {k} * c ^ (k - m) := by
      calc ∑ k ∈ Finset.range K, μ.real {k} * (1 + r) ^ k
          = ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range K, (Nat.factorial m : ℝ)⁻¹ * (2 * r) ^ m *
              ((k.descFactorial m : ℝ) * μ.real {k} * c ^ (k - m)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hsub : Finset.range (k + 1) ⊆ Finset.range K :=
              Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
            have hzero : ∀ m ∈ Finset.range K, m ∉ Finset.range (k + 1) →
                (Nat.factorial m : ℝ)⁻¹ * (2 * r) ^ m *
                  ((k.descFactorial m : ℝ) * μ.real {k} * c ^ (k - m)) = 0 := fun m _ hm ↦ by
              rw [Finset.mem_range, not_lt] at hm
              simp [Nat.descFactorial_eq_zero_iff_lt.mpr hm]
            rw [← Finset.sum_subset hsub hzero]
            have hbin : ∑ m ∈ Finset.range (k + 1), (Nat.factorial m : ℝ)⁻¹ * (2 * r) ^ m *
                  ((k.descFactorial m : ℝ) * μ.real {k} * c ^ (k - m)) =
                μ.real {k} * ∑ m ∈ Finset.range (k + 1),
                  (2 * r) ^ m * c ^ (k - m) * (k.choose m : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              have hfact : (Nat.factorial m : ℝ) * (k.choose m : ℝ) = (k.descFactorial m : ℝ) := by
                exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose k m).symm
              have hm0 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
              rw [← hfact]; field_simp
            rw [hbin, ← add_pow (2 * r) c k, show 2 * r + c = 1 + r by dsimp [c]; ring]
        _ = ∑ m ∈ Finset.range K, ∑ k ∈ Finset.range K, (Nat.factorial m : ℝ)⁻¹ * (2 * r) ^ m *
              ((k.descFactorial m : ℝ) * μ.real {k} * c ^ (k - m)) := Finset.sum_comm
        _ = _ := by refine Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hle1 : ∑ m ∈ Finset.range K, (Nat.factorial m : ℝ)⁻¹ * (2 * r) ^ m *
          ∑ k ∈ Finset.range K, (k.descFactorial m : ℝ) * μ.real {k} * c ^ (k - m) ≤
        ∑ m ∈ Finset.range K, (Nat.factorial m : ℝ)⁻¹ * (2 * r) ^ m *
          (iteratedDeriv m (complexPgf μ) (c : ℂ)).re := by
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hderiv_re m]
      exact (hsum_c m).sum_le_tsum (Finset.range K) fun k _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (pow_nonneg hc0.le _)
    have hle2 : ∑ m ∈ Finset.range K, (Nat.factorial m : ℝ)⁻¹ * (2 * r) ^ m *
          (iteratedDeriv m (complexPgf μ) (c : ℂ)).re ≤
        (complexPgf μ ((1 + r : ℝ) : ℂ)).re := by
      rw [← htaylor_re.tsum_eq]
      exact htaylor_re.summable.sum_le_tsum (Finset.range K) fun m _ ↦ by
        rw [hderiv_re m]
        exact mul_nonneg (by positivity) (tsum_nonneg fun k ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (pow_nonneg hc0.le _))
    exact hle1.trans hle2
  have hnn : ∀ k : ℕ, 0 ≤ μ.real {k} * (1 + r) ^ k := fun k ↦
    mul_nonneg measureReal_nonneg (pow_nonneg (by linarith) k)
  exact ⟨summable_of_sum_range_le hnn hpartial, Real.tsum_le_of_sum_range_le hnn hpartial⟩

private lemma exp_mean_log_le_complexPgf {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {r : ℝ} (hr0 : 0 < r)
    (hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * μ.real {k}))
    (hmean : (∫ k : ℕ, (k : ℝ) ∂μ) = ∑' k : ℕ, (k : ℝ) * μ.real {k})
    (hsum : Summable (fun k : ℕ ↦ μ.real {k} * (1 + r) ^ k)) :
    Real.exp ((∫ k : ℕ, (k : ℝ) ∂μ) * Real.log (1 + r)) ≤
      ∑' k : ℕ, μ.real {k} * (1 + r) ^ k := by
  let μ_val : ℝ := ∫ k : ℕ, (k : ℝ) ∂μ
  let a : ℝ := Real.log (1 + r)
  have h1r : 0 < 1 + r := by linarith
  have hprob : Summable (fun k : ℕ ↦ μ.real {k}) ∧ (∑' k : ℕ, μ.real {k}) = 1 := by
    have h : Summable (fun k : ℕ ↦ μ.real {k}) := summable_measureReal_singleton μ
    have h1 := complexPgf_one μ
    rw [complexPgf_def] at h1
    refine ⟨h, ?_⟩
    have hsC : HasSum (fun k : ℕ ↦ ((μ.real {k} : ℝ) : ℂ))
        (((∑' k : ℕ, μ.real {k} : ℝ)) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasSum h.hasSum
    simp only [one_pow, mul_one] at h1
    exact (congrArg Complex.re (h1.symm.trans hsC.tsum_eq)).symm.trans (by simp)
  have hterm : (fun k : ℕ ↦ μ.real {k} * (1 + ((k : ℝ) - μ_val) * a)) =
      fun k ↦ μ.real {k} + (a * ((k : ℝ) * μ.real {k}) - (μ_val * a) * μ.real {k}) := by
    ext k; ring
  have hs_lhs : Summable (fun k : ℕ ↦ μ.real {k} * (1 + ((k : ℝ) - μ_val) * a)) := by
    rw [hterm]
    exact hprob.1.add ((hs1.mul_left a).sub (hprob.1.mul_left (μ_val * a)))
  have hts_lhs : (∑' k : ℕ, μ.real {k} * (1 + ((k : ℝ) - μ_val) * a)) = 1 := by
    rw [hterm, hprob.1.tsum_add ((hs1.mul_left a).sub (hprob.1.mul_left (μ_val * a))),
      (hs1.mul_left a).tsum_sub (hprob.1.mul_left (μ_val * a)), tsum_mul_left, tsum_mul_left,
      hprob.2, ← hmean]
    dsimp [μ_val]; ring
  have hle_pt : ∀ k : ℕ, μ.real {k} * (1 + ((k : ℝ) - μ_val) * a) ≤
      Real.exp (-μ_val * a) * (μ.real {k} * (1 + r) ^ k) := fun k ↦ by
    have hadd : 1 + ((k : ℝ) - μ_val) * a ≤ Real.exp (((k : ℝ) - μ_val) * a) := by
      linarith [Real.add_one_le_exp (((k : ℝ) - μ_val) * a)]
    have hexp : Real.exp (((k : ℝ) - μ_val) * a) = Real.exp (-μ_val * a) * (1 + r) ^ k := by
      rw [show ((k : ℝ) - μ_val) * a = -μ_val * a + (k : ℝ) * a by ring, Real.exp_add,
        Real.exp_nat_mul, show Real.exp a = 1 + r from Real.exp_log h1r]
    calc μ.real {k} * (1 + ((k : ℝ) - μ_val) * a)
        ≤ μ.real {k} * Real.exp (((k : ℝ) - μ_val) * a) :=
          mul_le_mul_of_nonneg_left hadd measureReal_nonneg
      _ = Real.exp (-μ_val * a) * (μ.real {k} * (1 + r) ^ k) := by rw [hexp]; ring
  have hts_le : (1 : ℝ) ≤ Real.exp (-μ_val * a) * ∑' k : ℕ, μ.real {k} * (1 + r) ^ k := by
    nth_rw 1 [← hts_lhs]
    rw [← tsum_mul_left]
    exact hs_lhs.tsum_le_tsum hle_pt (hsum.mul_left _)
  calc Real.exp (μ_val * a) = Real.exp (μ_val * a) * 1 := (mul_one _).symm
    _ ≤ Real.exp (μ_val * a) * (Real.exp (-μ_val * a) * ∑' k : ℕ, μ.real {k} * (1 + r) ^ k) := by
        gcongr
    _ = ∑' k : ℕ, μ.real {k} * (1 + r) ^ k := by
        rw [← mul_assoc, ← Real.exp_add, show μ_val * a + -μ_val * a = 0 by ring, Real.exp_zero,
          one_mul]

private lemma generalized_quasiPower_moments {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)]
    {δ : ℝ} (hδ : 0 < δ) {h : ℕ → ℂ → ℂ}
    (hh_an : ∀ n, AnalyticOnNhd ℂ (h n) (Metric.ball 1 δ))
    (hP_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (complexPgf (μ n)) (Metric.ball 1 δ))
    (h_err : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (1 : ℂ) δ,
      ‖complexPgf (μ n) z / Complex.exp (h n z - h n 1) - 1‖ ≤ ε) :
    Tendsto (fun n ↦ (∫ k : ℕ, (k : ℝ) ∂(μ n)) - (deriv (h n) 1).re) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ variance (Nat.cast : ℕ → ℝ) (μ n) -
        (deriv (h n) 1 + deriv (deriv (h n)) 1).re) atTop (𝓝 0) := by
  let m : ℕ → ℝ := fun n ↦ (deriv (h n) 1).re
  let v : ℕ → ℝ := fun n ↦ (deriv (h n) 1 + deriv (deriv (h n)) 1).re
  let R : ℕ → ℂ → ℂ := fun n z ↦ complexPgf (μ n) z / Complex.exp (h n z - h n 1) - 1
  let r : ℝ := δ / 4
  have hr : 0 < r := by positivity
  have h2r : 2 * r < δ := by dsimp [r]; linarith
  have hR_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (R n) (Metric.ball 1 δ) :=
    hP_an.mono fun n hPn ↦
      (hPn.div (AnalyticOnNhd.cexp ((hh_an n).sub analyticOnNhd_const))
        (fun _ _ ↦ Complex.exp_ne_zero _)).sub analyticOnNhd_const
  have hR1 : ∀ n, R n 1 = 0 := fun n ↦ by simp [R]
  have hmom_bound : ∀ ε > 0, ∀ᶠ n in atTop,
      |(∫ k : ℕ, (k : ℝ) ∂(μ n)) - m n| ≤ ε / r ∧
        |variance (Nat.cast : ℕ → ℝ) (μ n) - v n| ≤ 2 * ε / r ^ 2 + ε / r + (ε / r) ^ 2 := by
    intro ε hε
    filter_upwards [hP_an, hR_an, h_err ε hε] with n hPn hRn h_en
    have hC_ball : ∀ z ∈ Metric.closedBall (1 : ℂ) (2 * r), ‖R n z‖ ≤ ε := fun z hz ↦
      h_en z (Metric.closedBall_subset_closedBall h2r.le hz)
    have hder := norm_deriv_le_on_closedBall hr h2r hRn hC_ball
    have hRd1 : ‖deriv (R n) 1‖ ≤ ε / r := hder.1 1 (Metric.mem_closedBall_self hr.le)
    have hRd2 : ‖deriv (deriv (R n)) 1‖ ≤ 2 * ε / r ^ 2 := hder.2
    have hP1 := hPn 1 (Metric.mem_ball_self hδ)
    have ⟨_, hmean_eq, _⟩ := deriv_complexPgf_one hP1
    have ⟨_, hvar_eq, _⟩ := deriv_deriv_complexPgf_one hP1
    let L_n : ℂ → ℂ := fun z ↦ h n z - h n 1
    let G_n : ℂ → ℂ := fun z ↦ 1 * Complex.exp (1 * L_n z)
    have hPG_nhds : complexPgf (μ n) =ᶠ[𝓝 1] fun z ↦ G_n z * (1 + R n z) :=
      Eventually.of_forall fun z ↦ by
        dsimp only [R, G_n, L_n]
        rw [one_mul, one_mul, add_sub_cancel, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
    have hL_an1 : AnalyticAt ℂ L_n 1 := (hh_an n 1 (Metric.mem_ball_self hδ)).sub analyticAt_const
    have hG_an1 : AnalyticAt ℂ G_n 1 :=
      analyticAt_const.mul (analyticAt_cexp.comp (analyticAt_const.mul hL_an1))
    have ⟨hPG1, hPG2⟩ := quasiPower_prod_deriv_one hPG_nhds hG_an1
      (hRn 1 (Metric.mem_ball_self hδ)) (by simp [G_n, L_n]) (hR1 n)
    have ⟨hGL1, hGL2⟩ := quasiPower_exp_deriv_one 1 analyticAt_const hL_an1 rfl (sub_self _)
    have hL_d1 : deriv L_n 1 = deriv (h n) 1 := by simp [L_n]
    have hL_d2 : deriv (deriv L_n) 1 = deriv (deriv (h n)) 1 := by
      have hev : deriv L_n =ᶠ[𝓝 1] deriv (h n) := by
        filter_upwards [(hh_an n 1 (Metric.mem_ball_self hδ)).eventually_analyticAt] with z hz
        exact (hz.differentiableAt.hasDerivAt.sub_const (h n 1)).deriv
      exact hev.deriv_eq
    have hm_re : (deriv G_n 1).re = m n := by rw [hGL1, hL_d1]; simp [m]
    have hv_re : (deriv (deriv G_n) 1 + deriv G_n 1 - deriv G_n 1 ^ 2).re = v n := by
      rw [hGL2, hL_d1, hL_d2]; simp [v, add_comm]
    refine ⟨?_, ?_⟩
    · rw [hmean_eq, hPG1, Complex.add_re, hm_re, add_sub_cancel_left]
      exact (Complex.abs_re_le_norm _).trans hRd1
    · rw [hvar_eq, hPG2, Complex.add_re, hv_re, add_sub_cancel_left]
      calc |(deriv (deriv (R n)) 1 + deriv (R n) 1 - deriv (R n) 1 ^ 2).re|
          ≤ ‖deriv (deriv (R n)) 1 + deriv (R n) 1 - deriv (R n) 1 ^ 2‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ‖deriv (deriv (R n)) 1‖ + ‖deriv (R n) 1‖ + ‖deriv (R n) 1‖ ^ 2 := by
            have h1 := norm_sub_le (deriv (deriv (R n)) 1 + deriv (R n) 1) (deriv (R n) 1 ^ 2)
            have h2 := norm_add_le (deriv (deriv (R n)) 1) (deriv (R n) 1)
            rw [norm_pow] at h1; linarith
        _ ≤ 2 * ε / r ^ 2 + ε / r + (ε / r) ^ 2 := by gcongr
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hmom_bound (η * r / 2) (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (hN n hn).1.trans_lt (by field_simp; linarith)
  · rw [Metric.tendsto_atTop]
    intro η hη
    let ε := min (η * r ^ 2 / 8) (min (η * r / 4) (r * Real.sqrt (η / 4)))
    have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hmom_bound ε hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have ht1 : 2 * ε / r ^ 2 ≤ η / 4 := by
      have : ε ≤ η * r ^ 2 / 8 := min_le_left _ _
      rw [div_le_iff₀ (by positivity)]; linarith
    have ht2 : ε / r ≤ η / 4 := by
      have : ε ≤ η * r / 4 := (min_le_right _ _).trans (min_le_left _ _)
      rw [div_le_iff₀ hr]; linarith
    have ht3 : (ε / r) ^ 2 ≤ η / 4 := by
      have h1 : ε / r ≤ Real.sqrt (η / 4) :=
        (div_le_iff₀ hr).mpr (((min_le_right _ _).trans (min_le_right _ _)).trans_eq
          (mul_comm _ _))
      have h0 : -Real.sqrt (η / 4) ≤ ε / r :=
        (neg_nonpos.mpr (Real.sqrt_nonneg _)).trans (by positivity)
      calc (ε / r) ^ 2 ≤ Real.sqrt (η / 4) ^ 2 := sq_le_sq' h0 h1
        _ = η / 4 := Real.sq_sqrt (by positivity)
    linarith [(hN n hn).2]

private lemma generalized_quasiPower_mean_littleO {μ : ℕ → Measure ℕ}
    [∀ n, IsProbabilityMeasure (μ n)] {δ : ℝ} (hδ : 0 < δ) {h : ℕ → ℂ → ℂ}
    (hh_an : ∀ n, AnalyticOnNhd ℂ (h n) (Metric.ball 1 δ))
    (hm_im : ∀ n, (deriv (h n) 1).im = 0)
    (hm2_im : ∀ n, (deriv (deriv (h n)) 1).im = 0)
    (hP_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (complexPgf (μ n)) (Metric.ball 1 δ))
    (h_err : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (1 : ℂ) δ,
      ‖complexPgf (μ n) z / Complex.exp (h n z - h n 1) - 1‖ ≤ ε)
    (hv_tend : Tendsto (fun n ↦ (deriv (h n) 1 + deriv (deriv (h n)) 1).re) atTop atTop)
    (hh3 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (1 : ℂ) δ,
      ‖iteratedDeriv 3 (h n) z‖ ≤
        ε * (deriv (h n) 1 + deriv (deriv (h n)) 1).re ^ (3 / 2 : ℝ))
    (hm_tend : Tendsto (fun n ↦ (∫ k : ℕ, (k : ℝ) ∂(μ n)) - (deriv (h n) 1).re) atTop (𝓝 0)) :
    ∀ η > 0, ∀ᶠ n in atTop,
      |(deriv (h n) 1).re| ≤ η * ((deriv (h n) 1 + deriv (deriv (h n)) 1).re *
        Real.sqrt (deriv (h n) 1 + deriv (deriv (h n)) 1).re) := by
  let m : ℕ → ℝ := fun n ↦ (deriv (h n) 1).re
  let v : ℕ → ℝ := fun n ↦ (deriv (h n) 1 + deriv (deriv (h n)) 1).re
  let r_s : ℝ := min (1 / 4 : ℝ) (δ / 5)
  have hr_s0 : 0 < r_s := lt_min (by norm_num) (by positivity)
  have hr_s1 : r_s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_sδ : 4 * r_s ≤ δ := by linarith [min_le_right (1 / 4 : ℝ) (δ / 5)]
  have hc_r_pos : 0 < Real.log (1 + r_s) - (r_s - r_s ^ 2 / 2) := by
    let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
    have hmono : StrictMonoOn φ (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
      · refine ContinuousOn.sub (ContinuousOn.log (by fun_prop) fun t ht ↦ ?_) (by fun_prop)
        linarith [Set.mem_Ici.mp ht]
      · intro t ht
        rw [interior_Ici, Set.mem_Ioi] at ht
        have hd : HasDerivAt φ (t ^ 2 / (1 + t)) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
          have h2 := (h1.log (by linarith)).sub ((hasDerivAt_id t).sub
            (((hasDerivAt_id t).pow 2).div_const 2))
          refine h2.congr_deriv ?_
          simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          field_simp; ring
        rw [hd.deriv]; positivity
    simpa [φ] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr_s0.le) hr_s0
  let c_r : ℝ := Real.log (1 + r_s) - (r_s - r_s ^ 2 / 2)
  intro η hη
  let ε := η * c_r / (3 * r_s ^ 3)
  have hε : 0 < ε := by positivity
  let K_c : ℝ := Real.log (3 / 2) + Real.log (1 + r_s) + r_s ^ 2 / 2
  have hK_c0 : 0 ≤ K_c := by
    have : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log (1 + r_s) := Real.log_nonneg (by linarith)
    positivity
  filter_upwards [hP_an, h_err (1 / 2) (by norm_num), hh3 ε hε,
    hv_tend.eventually_ge_atTop (max 1 (max ((3 * K_c / (η * c_r)) ^ 2)
      (max ((3 * r_s ^ 2 / (2 * η * c_r)) ^ 2) ((1 / η) ^ 2)))),
    hm_tend.eventually (Metric.ball_mem_nhds 0 one_pos)] with
      n hPn h_en hh3_n hv_n hm_n_diff
  have hv_pos : 0 < v n := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hv_n)
  have hvrpow : v n ^ (3 / 2 : ℝ) = v n * Real.sqrt (v n) := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hv_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsum_rs := summable_pow_of_analyticOnNhd_one hr_s0 hr_s1 hr_sδ hPn
  have hP1 := hPn 1 (Metric.mem_ball_self hδ)
  have ⟨hs1_df, heq1_df⟩ := summable_descFactorial_complexPgf_of_analyticAt_one hP1 1
  simp only [Nat.descFactorial_one, iteratedDeriv_one] at hs1_df heq1_df
  have ⟨_, hmean_eq, _⟩ := deriv_complexPgf_one hP1
  have hexp_le := exp_mean_log_le_complexPgf hr_s0 hs1_df (hmean_eq.trans heq1_df.symm) hsum_rs.1
  have hmem_z : ((1 + r_s : ℝ) : ℂ) ∈ Metric.closedBall (1 : ℂ) δ := by
    rw [Metric.mem_closedBall, Complex.dist_eq, show ((1 + r_s : ℝ) : ℂ) - 1 = (r_s : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hr_s0.le]
    linarith
  have hP_re_ub : (complexPgf (μ n) ((1 + r_s : ℝ) : ℂ)).re ≤
      (3 / 2) * Real.exp ((h n ((1 + r_s : ℝ) : ℂ) - h n 1).re) := by
    have hRn := h_en ((1 + r_s : ℝ) : ℂ) hmem_z
    have hnorm : ‖complexPgf (μ n) ((1 + r_s : ℝ) : ℂ)‖ ≤
        (3 / 2) * Real.exp ((h n ((1 + r_s : ℝ) : ℂ) - h n 1).re) := by
      calc ‖complexPgf (μ n) ((1 + r_s : ℝ) : ℂ)‖
          = ‖(complexPgf (μ n) ((1 + r_s : ℝ) : ℂ) /
              Complex.exp (h n ((1 + r_s : ℝ) : ℂ) - h n 1) - 1 + 1) *
              Complex.exp (h n ((1 + r_s : ℝ) : ℂ) - h n 1)‖ := by
            congr 1; rw [sub_add_cancel, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
        _ = ‖complexPgf (μ n) ((1 + r_s : ℝ) : ℂ) /
              Complex.exp (h n ((1 + r_s : ℝ) : ℂ) - h n 1) - 1 + 1‖ *
              Real.exp ((h n ((1 + r_s : ℝ) : ℂ) - h n 1).re) := by
            rw [norm_mul, Complex.norm_exp]
        _ ≤ (1 / 2 + 1) * Real.exp ((h n ((1 + r_s : ℝ) : ℂ) - h n 1).re) := by
            gcongr; exact (norm_add_le _ _).trans (by linarith [norm_one (α := ℂ)])
        _ = _ := by norm_num
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hnorm)
  have hlog_le : (∫ k : ℕ, (k : ℝ) ∂(μ n)) * Real.log (1 + r_s) ≤
      Real.log (3 / 2) + (h n ((1 + r_s : ℝ) : ℂ) - h n 1).re := by
    have hle_exp : Real.exp ((∫ k : ℕ, (k : ℝ) ∂(μ n)) * Real.log (1 + r_s)) ≤
        Real.exp (Real.log (3 / 2) + (h n ((1 + r_s : ℝ) : ℂ) - h n 1).re) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
      exact hexp_le.trans (hsum_rs.2.trans hP_re_ub)
    exact Real.exp_le_exp.mp hle_exp
  have htay_real : (h n ((1 + r_s : ℝ) : ℂ) - h n 1).re ≤
      m n * r_s + (v n - m n) * r_s ^ 2 / 2 + ε * (v n * Real.sqrt (v n)) * r_s ^ 3 / 2 := by
    let f : ℝ → ℂ := fun s ↦ h n (1 + (s : ℂ))
    have hd_eq : ∀ k : ℕ, ∀ s : ℝ, |s| < δ →
        iteratedDeriv k f s = iteratedDeriv k (h n) (1 + (s : ℂ)) := by
      intro k
      induction k with
      | zero => intro s _; simp [f]
      | succ k ih =>
        intro s hs
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        have hnear : ∀ᶠ t in 𝓝 s, |t| < δ :=
          Metric.eventually_nhds_iff.mpr ⟨δ - |s|, sub_pos.mpr hs, fun {t} ht ↦ by
            rw [Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t s]⟩
        have hev : iteratedDeriv k f =ᶠ[𝓝 s] fun t ↦ iteratedDeriv k (h n) (1 + (t : ℂ)) :=
          hnear.mono fun t ht ↦ ih t ht
        rw [hev.deriv_eq]
        have hsmem : (1 + (s : ℂ)) ∈ Metric.ball (1 : ℂ) δ := by
          rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
            Real.norm_eq_abs]
          exact hs
        have han := analyticAt_iteratedDeriv (hh_an n _ hsmem) k
        have hlin : HasDerivAt (fun t : ℝ ↦ 1 + (t : ℂ)) 1 s := by
          simpa using (Complex.ofRealCLM.hasDerivAt).const_add 1
        simpa [Function.comp_def] using (han.differentiableAt.hasDerivAt.scomp s hlin).deriv
    have hf_c3 : ∀ y ∈ Set.Icc (-r_s) r_s, ContDiffAt ℝ 3 f y := fun y hy ↦ by
      have hymem : (1 + (y : ℂ)) ∈ Metric.ball (1 : ℂ) δ := by
        rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs]
        exact (abs_le.mpr hy).trans_lt (by linarith)
      exact ((AnalyticAt.restrictScalars (hh_an n _ hymem)).fun_comp_of_eq
        (analyticAt_const.add (Complex.ofRealCLM.analyticAt y)) rfl).contDiffAt
    have hf_d3 : ∀ y ∈ Set.Icc (-r_s) r_s,
        ‖iteratedDeriv 3 f y‖ ≤ ε * (v n * Real.sqrt (v n)) := fun y hy ↦ by
      have hyδ : |y| < δ := (abs_le.mpr hy).trans_lt (by linarith)
      rw [hd_eq 3 y hyδ]
      have hymem : (1 + (y : ℂ)) ∈ Metric.closedBall (1 : ℂ) δ := by
        rw [Metric.mem_closedBall, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs]
        exact hyδ.le
      have hb := hh3_n _ hymem
      rwa [show (deriv (h n) 1 + deriv (deriv (h n)) 1).re = v n from rfl, hvrpow] at hb
    have ht := norm_sub_taylor2_bound hr_s0 hf_c3 hf_d3 ⟨by linarith, le_rfl⟩
    rw [abs_of_pos hr_s0] at ht
    have hd1 : deriv f 0 = (m n : ℂ) := by
      have h1 := hd_eq 1 0 (by simpa using hδ)
      simp only [iteratedDeriv_one, Complex.ofReal_zero, add_zero] at h1
      rw [h1]
      exact Complex.ext rfl (hm_im n)
    have hd2 : deriv (deriv f) 0 = ((v n - m n : ℝ) : ℂ) := by
      have h2 := hd_eq 2 0 (by simpa using hδ)
      simp only [iteratedDeriv_succ, iteratedDeriv_zero, Complex.ofReal_zero, add_zero] at h2
      rw [h2]
      exact Complex.ext (by simp [v, m]) (hm2_im n)
    have hre := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ht)
    rw [hd1, hd2] at hre
    simp only [f, Complex.ofReal_zero, add_zero, Complex.sub_re, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    rw [Complex.sub_re, Complex.ofReal_add, Complex.ofReal_one]
    linarith
  have hμ_nn : 0 ≤ ∫ k : ℕ, (k : ℝ) ∂(μ n) := integral_nonneg fun k ↦ Nat.cast_nonneg k
  have hm_lb : -1 ≤ m n := by
    have hd : |(∫ k : ℕ, (k : ℝ) ∂(μ n)) - m n| ≤ 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hm_n_diff.le
    linarith [(abs_sub_le_iff.mp hd).1]
  have hm_ub : c_r * m n ≤ K_c + v n * r_s ^ 2 / 2 +
      ε * (v n * Real.sqrt (v n)) * r_s ^ 3 / 2 := by
    have hdiff1 : |m n - ∫ k : ℕ, (k : ℝ) ∂(μ n)| ≤ 1 := by
      rw [abs_sub_comm]; simpa [Metric.mem_ball, Real.dist_eq] using hm_n_diff.le
    have hdiff2 : (m n - ∫ k : ℕ, (k : ℝ) ∂(μ n)) * Real.log (1 + r_s) ≤ Real.log (1 + r_s) := by
      calc (m n - ∫ k : ℕ, (k : ℝ) ∂(μ n)) * Real.log (1 + r_s)
          ≤ 1 * Real.log (1 + r_s) :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans hdiff1)
              (Real.log_nonneg (by linarith))
        _ = Real.log (1 + r_s) := one_mul _
    have hmr2 : 0 ≤ m n * r_s ^ 2 / 2 + r_s ^ 2 / 2 := by
      have : 0 ≤ (m n + 1) * (r_s ^ 2 / 2) := mul_nonneg (by linarith) (by positivity)
      linarith
    dsimp [c_r, K_c]
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (v n) := Real.sqrt_pos.mpr hv_pos
  have hv_ge1 : 1 ≤ v n := (le_max_left _ _).trans hv_n
  have hv_big1 : 3 * K_c / (η * c_r) ≤ Real.sqrt (v n) :=
    Real.le_sqrt_of_sq_le ((le_max_left _ _).trans ((le_max_right _ _).trans hv_n))
  have hv_big2 : 3 * r_s ^ 2 / (2 * η * c_r) ≤ Real.sqrt (v n) :=
    Real.le_sqrt_of_sq_le ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hv_n)))
  have hv_big3 : 1 / η ≤ Real.sqrt (v n) :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hv_n)))
  have h_t1 : K_c ≤ (η * c_r / 3) * (v n * Real.sqrt (v n)) := by
    have h1 : K_c = (η * c_r / 3) * (3 * K_c / (η * c_r)) := by
      have : c_r ≠ 0 := hc_r_pos.ne'; field_simp
    calc K_c ≤ (η * c_r / 3) * Real.sqrt (v n) := by rw [h1]; gcongr
      _ ≤ (η * c_r / 3) * (v n * Real.sqrt (v n)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hsqrt_pos.le hv_ge1) (by positivity)
  have h_t2 : v n * r_s ^ 2 / 2 ≤ (η * c_r / 3) * (v n * Real.sqrt (v n)) := by
    have h1 : r_s ^ 2 / 2 = (η * c_r / 3) * (3 * r_s ^ 2 / (2 * η * c_r)) := by
      have : c_r ≠ 0 := hc_r_pos.ne'; field_simp
    calc v n * r_s ^ 2 / 2 = v n * (r_s ^ 2 / 2) := by ring
      _ ≤ v n * ((η * c_r / 3) * Real.sqrt (v n)) := by rw [h1]; gcongr
      _ = (η * c_r / 3) * (v n * Real.sqrt (v n)) := by ring
  have h_t3 : ε * (v n * Real.sqrt (v n)) * r_s ^ 3 / 2 ≤
      (η * c_r / 3) * (v n * Real.sqrt (v n)) := by
    have h_eq : ε * (v n * Real.sqrt (v n)) * r_s ^ 3 / 2 =
        (η * c_r / 6) * (v n * Real.sqrt (v n)) := by dsimp [ε]; field_simp; ring
    rw [h_eq]
    nlinarith [mul_nonneg hη.le hc_r_pos.le, mul_nonneg hv_pos.le hsqrt_pos.le]
  have h_mn_ub : m n ≤ η * (v n * Real.sqrt (v n)) :=
    le_of_mul_le_mul_left (by linarith : c_r * m n ≤ c_r * (η * (v n * Real.sqrt (v n)))) hc_r_pos
  have h_mn_lb : -(η * (v n * Real.sqrt (v n))) ≤ m n := by
    have h1 : 1 ≤ η * (v n * Real.sqrt (v n)) := by
      calc (1 : ℝ) = η * (1 / η) := by field_simp
        _ ≤ η * Real.sqrt (v n) := by gcongr
        _ ≤ η * (v n * Real.sqrt (v n)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hsqrt_pos.le hv_ge1) hη.le
    linarith
  exact abs_le.mpr ⟨h_mn_lb, h_mn_ub⟩

private lemma generalized_quasiPower_charFun_arg_tendsto {μ : ℕ → Measure ℕ}
    {δ : ℝ} (hδ : 0 < δ) {h : ℕ → ℂ → ℂ}
    (hh_an : ∀ n, AnalyticOnNhd ℂ (h n) (Metric.ball 1 δ))
    (hm_im : ∀ n, (deriv (h n) 1).im = 0)
    (hm2_im : ∀ n, (deriv (deriv (h n)) 1).im = 0)
    (hv_tend : Tendsto (fun n ↦ (deriv (h n) 1 + deriv (deriv (h n)) 1).re) atTop atTop)
    (hh3 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (1 : ℂ) δ,
      ‖iteratedDeriv 3 (h n) z‖ ≤
        ε * (deriv (h n) 1 + deriv (deriv (h n)) 1).re ^ (3 / 2 : ℝ))
    (hm_tend : Tendsto (fun n ↦ (∫ k : ℕ, (k : ℝ) ∂(μ n)) - (deriv (h n) 1).re) atTop (𝓝 0))
    (hm_small : ∀ η > 0, ∀ᶠ n in atTop,
      |(deriv (h n) 1).re| ≤ η * ((deriv (h n) 1 + deriv (deriv (h n)) 1).re *
        Real.sqrt (deriv (h n) 1 + deriv (deriv (h n)) 1).re))
    (hσ2_ratio : Tendsto (fun n ↦ variance (Nat.cast : ℕ → ℝ) (μ n) /
      (deriv (h n) 1 + deriv (deriv (h n)) 1).re) atTop (𝓝 1))
    (hσ_tend : Tendsto (fun n ↦ Real.sqrt (variance (Nat.cast : ℕ → ℝ) (μ n))) atTop atTop)
    (t : ℝ) :
    let σ : ℕ → ℝ := fun n ↦ Real.sqrt (variance (Nat.cast : ℕ → ℝ) (μ n))
    Tendsto (fun n ↦ -Complex.I * (((∫ k : ℕ, (k : ℝ) ∂(μ n)) * (t / σ n) : ℝ) : ℂ) +
      (h n (Complex.exp (Complex.I * ((t / σ n : ℝ) : ℂ))) - h n 1)) atTop
      (𝓝 (-((t : ℂ) ^ 2 / 2))) := by
  intro σ
  let m : ℕ → ℝ := fun n ↦ (deriv (h n) 1).re
  let v : ℕ → ℝ := fun n ↦ (deriv (h n) 1 + deriv (deriv (h n)) 1).re
  let r₂ : ℝ := min (δ / 2) 1
  have hr₂ : 0 < r₂ := lt_min (by positivity) one_pos
  have hr₂_δ : r₂ < δ := (min_le_left _ _).trans_lt (by linarith)
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro η hη
  let c_t : ℝ := (|t| + 1) ^ 3 + 1
  let η' : ℝ := η / (16 * c_t)
  have hη' : 0 < η' := by positivity
  let M₃ : ℝ := η' / (1 + 3 * r₂ + r₂ ^ 2)
  have hM₃ : 0 < M₃ := by positivity
  rw [← eventually_atTop]
  filter_upwards [hv_tend.eventually_gt_atTop 0, hσ_tend.eventually_ge_atTop (max 1 (|t| / r₂)),
    hm_tend.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < η / 4 / (|t| + 1))),
    hσ2_ratio.eventually (Metric.ball_mem_nhds 1 (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
      (by positivity : 0 < η / (4 * (t ^ 2 + 1))))),
    hm_small (M₃ / (6 * (4 + r₂))) (by positivity),
    hv_tend.eventually_ge_atTop (((3 + r₂) / (M₃ / 6)) ^ 2 + 1),
    hh3 (M₃ / 3) (by positivity)] with
      n hvn hσn hm_err hratio_err hm_sm hv_big3 hh3_n
  have hσ_pos : 0 < σ n := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hσn)
  have hσ_ge_1 : 1 ≤ σ n := (le_max_left _ _).trans hσn
  have hu_le : |t / σ n| ≤ r₂ := by
    rw [abs_div, abs_of_pos hσ_pos, div_le_iff₀ hσ_pos]
    exact ((div_le_iff₀ hr₂).mp ((le_max_right _ _).trans hσn)).trans_eq (mul_comm _ _)
  have hu_mem : t / σ n ∈ Set.Icc (-r₂) r₂ := abs_le.mp hu_le
  let g_n : ℝ → ℂ := fun u ↦ h n (Complex.exp (Complex.I * (u : ℂ)))
  have hg_c3 : ∀ s ∈ Set.Icc (-r₂) r₂, ContDiffAt ℝ 3 g_n s := fun s hs ↦
    (analyticAt_comp_cexp_I_mul (hh_an n) ((abs_le.mpr hs).trans_lt hr₂_δ)).contDiffAt
  have hvrpow : v n ^ (3 / 2 : ℝ) = v n * Real.sqrt (v n) := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hvn, Real.rpow_one, Real.sqrt_eq_rpow]
  have hd2_bound : ∀ s ∈ Set.Icc (-r₂) r₂,
      ‖deriv (deriv (h n)) (Complex.exp (Complex.I * (s : ℂ)))‖ ≤
        |v n - m n| + r₂ * ((M₃ / 3) * (v n * Real.sqrt (v n))) := fun s hs ↦ by
    let φ₂ : ℝ → ℂ := fun y ↦ deriv (deriv (h n)) (Complex.exp (Complex.I * (y : ℂ)))
    have hd_φ₂ : ∀ y ∈ Set.Icc (-r₂) r₂,
        HasDerivAt φ₂ (Complex.I * Complex.exp (Complex.I * (y : ℂ)) *
          iteratedDeriv 3 (h n) (Complex.exp (Complex.I * (y : ℂ)))) y := fun y hy ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (y : ℂ))) y := by
        have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I y := by
          simpa using (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
        simpa [mul_comm] using hlin.cexp
      have hy_ball : Complex.exp (Complex.I * (y : ℂ)) ∈ Metric.ball (1 : ℂ) δ :=
        Metric.mem_ball.mpr (by
          rw [dist_eq_norm]
          exact (norm_cexp_I_mul_sub_one_le y).trans_lt ((abs_le.mpr hy).trans_lt hr₂_δ))
      have hC := (hh_an n _ hy_ball).deriv.deriv.differentiableAt.hasDerivAt
      have h3eq : iteratedDeriv 3 (h n) (Complex.exp (Complex.I * (y : ℂ))) =
          deriv (deriv (deriv (h n))) (Complex.exp (Complex.I * (y : ℂ))) := by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      rw [h3eq]
      simpa [φ₂, Function.comp_def, smul_eq_mul] using hC.scomp y h1
    have hseg := (convex_Icc (-r₂) r₂).norm_image_sub_le_of_norm_deriv_le
      (fun y hy ↦ (hd_φ₂ y hy).differentiableAt)
      (fun y hy ↦ by
        rw [(hd_φ₂ y hy).deriv, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_exp_I_mul_ofReal, one_mul]
        have hy_cb : Complex.exp (Complex.I * (y : ℂ)) ∈ Metric.closedBall (1 : ℂ) δ :=
          Metric.mem_closedBall.mpr (by
            rw [dist_eq_norm]
            exact (norm_cexp_I_mul_sub_one_le y).trans ((abs_le.mpr hy).trans hr₂_δ.le))
        have hb := hh3_n _ hy_cb
        rwa [show (deriv (h n) 1 + deriv (deriv (h n)) 1).re = v n from rfl, hvrpow] at hb)
      ⟨by linarith, hr₂.le⟩ hs
    have h0 : φ₂ 0 = ((v n - m n : ℝ) : ℂ) := by
      simpa [φ₂] using Complex.ext (by simp [v, m]) (by simp [hm2_im n])
    calc ‖φ₂ s‖ = ‖(φ₂ s - φ₂ 0) + φ₂ 0‖ := by ring_nf
      _ ≤ ‖φ₂ s - φ₂ 0‖ + ‖φ₂ 0‖ := norm_add_le _ _
      _ ≤ (M₃ / 3) * (v n * Real.sqrt (v n)) * ‖s - 0‖ + |v n - m n| := by
          gcongr; rw [h0, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (M₃ / 3) * (v n * Real.sqrt (v n)) * r₂ + |v n - m n| := by
          gcongr; simpa [Real.norm_eq_abs] using abs_le.mpr hs
      _ = _ := by ring
  have hd1_bound : ∀ s ∈ Set.Icc (-r₂) r₂,
      ‖deriv (h n) (Complex.exp (Complex.I * (s : ℂ)))‖ ≤
        |m n| + r₂ * (|v n - m n| + r₂ * ((M₃ / 3) * (v n * Real.sqrt (v n)))) := fun s hs ↦ by
    let φ₁ : ℝ → ℂ := fun y ↦ deriv (h n) (Complex.exp (Complex.I * (y : ℂ)))
    have hd_φ₁ : ∀ y ∈ Set.Icc (-r₂) r₂,
        HasDerivAt φ₁ (Complex.I * Complex.exp (Complex.I * (y : ℂ)) *
          deriv (deriv (h n)) (Complex.exp (Complex.I * (y : ℂ)))) y := fun y hy ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (y : ℂ))) y := by
        have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I y := by
          simpa using (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
        simpa [mul_comm] using hlin.cexp
      have hy_ball : Complex.exp (Complex.I * (y : ℂ)) ∈ Metric.ball (1 : ℂ) δ :=
        Metric.mem_ball.mpr (by
          rw [dist_eq_norm]
          exact (norm_cexp_I_mul_sub_one_le y).trans_lt ((abs_le.mpr hy).trans_lt hr₂_δ))
      have hC := (hh_an n _ hy_ball).deriv.differentiableAt.hasDerivAt
      simpa [φ₁, Function.comp_def, smul_eq_mul] using hC.scomp y h1
    have hseg := (convex_Icc (-r₂) r₂).norm_image_sub_le_of_norm_deriv_le
      (fun y hy ↦ (hd_φ₁ y hy).differentiableAt)
      (fun y hy ↦ by
        rw [(hd_φ₁ y hy).deriv, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_exp_I_mul_ofReal, one_mul]
        exact hd2_bound y hy)
      ⟨by linarith, hr₂.le⟩ hs
    have h0 : φ₁ 0 = (m n : ℂ) := by
      simpa [φ₁] using Complex.ext (by simp [m]) (by simp [hm_im n])
    calc ‖φ₁ s‖ = ‖(φ₁ s - φ₁ 0) + φ₁ 0‖ := by ring_nf
      _ ≤ ‖φ₁ s - φ₁ 0‖ + ‖φ₁ 0‖ := norm_add_le _ _
      _ ≤ (|v n - m n| + r₂ * ((M₃ / 3) * (v n * Real.sqrt (v n)))) * ‖s - 0‖ + |m n| := by
          gcongr; rw [h0, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (|v n - m n| + r₂ * ((M₃ / 3) * (v n * Real.sqrt (v n)))) * r₂ + |m n| := by
          gcongr; simpa [Real.norm_eq_abs] using abs_le.mpr hs
      _ = _ := by ring
  have hg_d3 : ∀ s ∈ Set.Icc (-r₂) r₂,
      ‖iteratedDeriv 3 g_n s‖ ≤ η' * (v n * Real.sqrt (v n)) := fun s hs ↦ by
    have h3 := (deriv_comp_cexp_I_mul hr₂_δ (hh_an n) (abs_le.mpr hs)).2.2
    have hnorm_e : ∀ k : ℕ, ‖Complex.exp (Complex.I * (s : ℂ)) ^ k‖ = 1 := fun k ↦ by
      rw [norm_pow, Complex.norm_exp_I_mul_ofReal, one_pow]
    have hle1 : ‖iteratedDeriv 3 g_n s‖ ≤
        ‖deriv (h n) (Complex.exp (Complex.I * (s : ℂ)))‖ +
        3 * ‖deriv (deriv (h n)) (Complex.exp (Complex.I * (s : ℂ)))‖ +
        ‖iteratedDeriv 3 (h n) (Complex.exp (Complex.I * (s : ℂ)))‖ := by
      rw [show iteratedDeriv 3 g_n s = _ from h3]
      calc ‖_ - _ - _‖ ≤ ‖_ - _‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ _ := by
          simp only [norm_mul, norm_neg, Complex.norm_I, norm_ofNat, one_mul,
            Complex.norm_exp_I_mul_ofReal, hnorm_e 2, hnorm_e 3, mul_one]; rfl
    have hy_cb : Complex.exp (Complex.I * (s : ℂ)) ∈ Metric.closedBall (1 : ℂ) δ :=
      Metric.mem_closedBall.mpr (by
        rw [dist_eq_norm]
        exact (norm_cexp_I_mul_sub_one_le s).trans ((abs_le.mpr hs).trans hr₂_δ.le))
    have h3_b := hh3_n _ hy_cb
    rw [show (deriv (h n) 1 + deriv (deriv (h n)) 1).re = v n from rfl, hvrpow] at h3_b
    have hsum_b : ‖iteratedDeriv 3 g_n s‖ ≤
        |m n| + (3 + r₂) * |v n - m n| +
          (1 + 3 * r₂ + r₂ ^ 2) * ((M₃ / 3) * (v n * Real.sqrt (v n))) := by
      linarith [hd1_bound s hs, hd2_bound s hs]
    have hsqrt_pos : 0 < Real.sqrt (v n) := Real.sqrt_pos.mpr hvn
    have hv_ge : ((3 + r₂) / (M₃ / 6)) ^ 2 ≤ v n := by linarith
    have h3r_v : (3 + r₂) * v n ≤ (M₃ / 6) * (v n * Real.sqrt (v n)) := by
      have hsqrt_ge : (3 + r₂) / (M₃ / 6) ≤ Real.sqrt (v n) := Real.le_sqrt_of_sq_le hv_ge
      calc (3 + r₂) * v n = v n * ((M₃ / 6) * ((3 + r₂) / (M₃ / 6))) := by field_simp
        _ ≤ v n * ((M₃ / 6) * Real.sqrt (v n)) := by gcongr
        _ = (M₃ / 6) * (v n * Real.sqrt (v n)) := by ring
    have hm_le1 : |m n| ≤ (M₃ / 3) * (v n * Real.sqrt (v n)) := by
      have : M₃ / (6 * (4 + r₂)) ≤ M₃ / 3 := by gcongr; linarith
      exact hm_sm.trans (mul_le_mul_of_nonneg_right this (by positivity))
    have h3r_m : (3 + r₂) * |m n| ≤ (M₃ / 6) * (v n * Real.sqrt (v n)) := by
      calc (3 + r₂) * |m n|
          ≤ (3 + r₂) * (M₃ / (6 * (4 + r₂)) * (v n * Real.sqrt (v n))) := by gcongr
        _ ≤ (4 + r₂) * (M₃ / (6 * (4 + r₂)) * (v n * Real.sqrt (v n))) := by
            gcongr; linarith
        _ = (M₃ / 6) * (v n * Real.sqrt (v n)) := by
            have : 4 + r₂ ≠ 0 := by positivity
            field_simp
    have hvm : (3 + r₂) * |v n - m n| ≤ (M₃ / 3) * (v n * Real.sqrt (v n)) := by
      calc (3 + r₂) * |v n - m n| ≤ (3 + r₂) * (|v n| + |m n|) := by
            gcongr; exact abs_sub _ _
        _ = (3 + r₂) * v n + (3 + r₂) * |m n| := by rw [abs_of_pos hvn]; ring
        _ ≤ (M₃ / 6) * (v n * Real.sqrt (v n)) + (M₃ / 6) * (v n * Real.sqrt (v n)) :=
            add_le_add h3r_v h3r_m
        _ = (M₃ / 3) * (v n * Real.sqrt (v n)) := by ring
    have h_tri : |m n| + (3 + r₂) * |v n - m n| ≤
        (1 + 3 * r₂ + r₂ ^ 2) * ((2 * M₃ / 3) * (v n * Real.sqrt (v n))) := by
      have h1_le : 1 ≤ 1 + 3 * r₂ + r₂ ^ 2 := by nlinarith [sq_nonneg r₂]
      calc |m n| + (3 + r₂) * |v n - m n|
          ≤ (2 * M₃ / 3) * (v n * Real.sqrt (v n)) := by linarith
        _ ≤ (1 + 3 * r₂ + r₂ ^ 2) * ((2 * M₃ / 3) * (v n * Real.sqrt (v n))) :=
            le_mul_of_one_le_left (by positivity) h1_le
    calc ‖iteratedDeriv 3 g_n s‖
        ≤ (1 + 3 * r₂ + r₂ ^ 2) * (M₃ * (v n * Real.sqrt (v n))) := by linarith
      _ = η' * (v n * Real.sqrt (v n)) := by
          have : 1 + 3 * r₂ + r₂ ^ 2 ≠ 0 := by positivity
          dsimp [M₃]; field_simp
  have hg1 : deriv g_n 0 = Complex.I * (m n : ℂ) := by
    have hdc := (deriv_comp_cexp_I_mul hr₂_δ (hh_an n) (u := 0) (by simpa using hr₂.le)).1
    have hC : deriv (h n) 1 = (m n : ℂ) := Complex.ext rfl (hm_im n)
    simpa [g_n, hC] using hdc
  have hg2 : deriv (deriv g_n) 0 = -(v n : ℂ) := by
    have hdc := (deriv_comp_cexp_I_mul hr₂_δ (hh_an n) (u := 0) (by simpa using hr₂.le)).2.1
    have hvC : deriv (h n) 1 + deriv (deriv (h n)) 1 = (v n : ℂ) :=
      Complex.ext rfl (by simp [hm_im n, hm2_im n])
    simpa [g_n, ← neg_add', hvC] using hdc
  let u : ℝ := t / σ n
  have htay := norm_sub_taylor2_bound hr₂ hg_c3 hg_d3 hu_mem
  rw [hg1, hg2] at htay
  have hvar_pos : 0 < variance (Nat.cast : ℕ → ℝ) (μ n) := by
    by_contra! hle
    have : σ n = 0 := Real.sqrt_eq_zero_of_nonpos hle
    linarith
  have hσ_sq : σ n ^ 2 = variance (Nat.cast : ℕ → ℝ) (μ n) := Real.sq_sqrt hvar_pos.le
  have hratio_bnd : |variance (Nat.cast : ℕ → ℝ) (μ n) / v n - 1| ≤
      min (1 / 2) (η / (4 * (t ^ 2 + 1))) := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hratio_err.le
  have hratio_half : (1 / 2 : ℝ) ≤ variance (Nat.cast : ℕ → ℝ) (μ n) / v n := by
    linarith [(abs_sub_le_iff.mp hratio_bnd).2, min_le_left (1 / 2) (η / (4 * (t ^ 2 + 1)))]
  have hvar_half : v n / 2 ≤ variance (Nat.cast : ℕ → ℝ) (μ n) := by
    rw [le_div_iff₀ hvn] at hratio_half; linarith
  have h_diff_eq : (-Complex.I * (((∫ k : ℕ, (k : ℝ) ∂(μ n)) * u : ℝ) : ℂ) +
        (h n (Complex.exp (Complex.I * (u : ℂ))) - h n 1)) - (-((t : ℂ) ^ 2 / 2)) =
      -Complex.I * ((((∫ k : ℕ, (k : ℝ) ∂(μ n)) - m n : ℝ)) : ℂ) * (u : ℂ) +
        (((t ^ 2 / 2 : ℝ) * (1 - v n / variance (Nat.cast : ℕ → ℝ) (μ n))) : ℂ) +
        (g_n u - (g_n 0 + (u : ℂ) * (Complex.I * (m n : ℂ)) +
          ((u ^ 2 / 2 : ℝ) : ℂ) * (-(v n : ℂ)))) := by
    have hu2 : (u ^ 2 / 2 : ℝ) = t ^ 2 / (2 * variance (Nat.cast : ℕ → ℝ) (μ n)) := by
      dsimp [u]; rw [div_pow, hσ_sq]; ring
    have hvarC : (variance (Nat.cast : ℕ → ℝ) (μ n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hvar_pos.ne'
    dsimp only [g_n]
    push_cast [hu2]
    field_simp
    simp [Complex.exp_zero]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), h_diff_eq]
  have hterm1 : ‖-Complex.I * ((((∫ k : ℕ, (k : ℝ) ∂(μ n)) - m n : ℝ)) : ℂ) * (u : ℂ)‖ ≤
      η / 4 := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hm1 : |(∫ k : ℕ, (k : ℝ) ∂(μ n)) - m n| ≤ η / 4 / (|t| + 1) := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hm_err.le
    have hu1 : |u| ≤ |t| + 1 := by
      rw [show u = t / σ n from rfl, abs_div, abs_of_pos hσ_pos]
      exact (div_le_self (abs_nonneg t) hσ_ge_1).trans (by linarith)
    calc |(∫ k : ℕ, (k : ℝ) ∂(μ n)) - m n| * |u|
        ≤ (η / 4 / (|t| + 1)) * (|t| + 1) := by gcongr
      _ = η / 4 := by field_simp
  have hterm2 : ‖(((t ^ 2 / 2 : ℝ) *
        (1 - v n / variance (Nat.cast : ℕ → ℝ) (μ n))) : ℂ)‖ ≤ η / 4 := by
    norm_cast
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hvn0 : v n ≠ 0 := hvn.ne'
    have h1_eq : |1 - v n / variance (Nat.cast : ℕ → ℝ) (μ n)| =
        |variance (Nat.cast : ℕ → ℝ) (μ n) - v n| / variance (Nat.cast : ℕ → ℝ) (μ n) := by
      rw [show 1 - v n / variance (Nat.cast : ℕ → ℝ) (μ n) =
          (variance (Nat.cast : ℕ → ℝ) (μ n) - v n) /
            variance (Nat.cast : ℕ → ℝ) (μ n) by field_simp,
        abs_div, abs_of_pos hvar_pos]
    have h2_eq : |variance (Nat.cast : ℕ → ℝ) (μ n) - v n| / v n =
        |variance (Nat.cast : ℕ → ℝ) (μ n) / v n - 1| := by
      rw [show variance (Nat.cast : ℕ → ℝ) (μ n) / v n - 1 =
          (variance (Nat.cast : ℕ → ℝ) (μ n) - v n) / v n by field_simp,
        abs_div, abs_of_pos hvn]
    have h3 : |1 - v n / variance (Nat.cast : ℕ → ℝ) (μ n)| ≤
        2 * |variance (Nat.cast : ℕ → ℝ) (μ n) / v n - 1| := by
      rw [h1_eq, ← h2_eq]
      calc |variance (Nat.cast : ℕ → ℝ) (μ n) - v n| / variance (Nat.cast : ℕ → ℝ) (μ n)
          ≤ |variance (Nat.cast : ℕ → ℝ) (μ n) - v n| / (v n / 2) := by gcongr
        _ = 2 * (|variance (Nat.cast : ℕ → ℝ) (μ n) - v n| / v n) := by ring
    calc (t ^ 2 / 2) * |1 - v n / variance (Nat.cast : ℕ → ℝ) (μ n)|
        ≤ (t ^ 2 / 2) * (2 * (η / (4 * (t ^ 2 + 1)))) := by
          gcongr; exact h3.trans (mul_le_mul_of_nonneg_left
            (hratio_bnd.trans (min_le_right _ _)) (by norm_num))
      _ = (t ^ 2 / (t ^ 2 + 1)) * (η / 4) := by field_simp
      _ ≤ 1 * (η / 4) := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = η / 4 := one_mul _
  have hterm3 : ‖g_n u - (g_n 0 + (u : ℂ) * (Complex.I * (m n : ℂ)) +
        ((u ^ 2 / 2 : ℝ) : ℂ) * (-(v n : ℂ)))‖ ≤ η / 4 := by
    have hv_le : v n ≤ 2 * σ n ^ 2 := by rw [hσ_sq]; linarith
    have hv_sqrt_le : v n * Real.sqrt (v n) ≤ 4 * σ n ^ 3 := by
      have hsq : Real.sqrt (v n) ≤ Real.sqrt (2 * σ n ^ 2) := Real.sqrt_le_sqrt hv_le
      have hsq2 : Real.sqrt (2 * σ n ^ 2) = Real.sqrt 2 * σ n := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ_pos.le]
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq (by norm_num)
      calc v n * Real.sqrt (v n) ≤ (2 * σ n ^ 2) * (2 * σ n) := by
            gcongr; exact hsq.trans (hsq2 ▸ mul_le_mul_of_nonneg_right hsqrt2_le hσ_pos.le)
        _ = 4 * σ n ^ 3 := by ring
    have hu3 : v n * Real.sqrt (v n) * |u| ^ 3 ≤ 4 * |t| ^ 3 := by
      rw [show |u| ^ 3 = |t| ^ 3 / σ n ^ 3 by dsimp [u]; rw [abs_div, abs_of_pos hσ_pos, div_pow]]
      calc v n * Real.sqrt (v n) * (|t| ^ 3 / σ n ^ 3)
          ≤ (4 * σ n ^ 3) * (|t| ^ 3 / σ n ^ 3) := by gcongr
        _ = 4 * |t| ^ 3 := by field_simp
    have ht3_le : |t| ^ 3 ≤ c_t := by
      dsimp [c_t]
      have : |t| ^ 3 ≤ (|t| + 1) ^ 3 := pow_le_pow_left₀ (abs_nonneg t) (by linarith) 3
      linarith
    have hct0 : c_t ≠ 0 := by positivity
    calc _ ≤ η' * (v n * Real.sqrt (v n)) * |u| ^ 3 / 2 := htay
      _ = η' * (v n * Real.sqrt (v n) * |u| ^ 3) / 2 := by ring
      _ ≤ η' * (4 * c_t) / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (hu3.trans (mul_le_mul_of_nonneg_left ht3_le (by norm_num))) hη'.le)
            (by norm_num)
      _ = η / 8 := by dsimp [η']; field_simp; ring
      _ ≤ η / 4 := by linarith
  have hsum3 : ‖-Complex.I * ((((∫ k : ℕ, (k : ℝ) ∂(μ n)) - m n : ℝ)) : ℂ) * (u : ℂ) +
        (((t ^ 2 / 2 : ℝ) * (1 - v n / variance (Nat.cast : ℕ → ℝ) (μ n))) : ℂ) +
        (g_n u - (g_n 0 + (u : ℂ) * (Complex.I * (m n : ℂ)) +
          ((u ^ 2 / 2 : ℝ) : ℂ) * (-(v n : ℂ))))‖ ≤ η / 4 + η / 4 + η / 4 :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)) hterm3)
  linarith

/-- Generalized Quasi-Powers Theorem (`\label{gqp:thm:generalized-quasi-powers}`): let
`μ : ℕ → Measure ℕ` be probability measures whose complex PGFs `complexPgf (μ n)` are eventually
analytic on `Metric.ball 1 δ` (`0 < δ`) and satisfy
`complexPgf (μ n) z / exp (h n z - h n 1) - 1 → 0` uniformly on `Metric.closedBall 1 δ` for
functions `h n` analytic on `Metric.ball 1 δ` and real-valued on a real neighborhood of `1`.
Assuming the variance proxy `v n := (deriv (h n) 1 + deriv (deriv (h n)) 1).re` tends to `+∞` and
`iteratedDeriv 3 (h n) = o(v n ^ (3 / 2))` uniformly on `Metric.closedBall 1 δ`, the means and
variances satisfy `E[μ n] - (deriv (h n) 1).re → 0` and `Var[μ n] - v n → 0`, and the standardized
random variables converge in distribution to `gaussianReal 0 1`. -/
theorem generalized_quasiPower_clt {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)]
    {δ : ℝ} (hδ : 0 < δ) {h : ℕ → ℂ → ℂ}
    (hh_an : ∀ n, AnalyticOnNhd ℂ (h n) (Metric.ball 1 δ))
    (hh_real : ∀ n, ∀ᶠ x : ℝ in 𝓝 1, (h n (x : ℂ)).im = 0)
    (hP_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (complexPgf (μ n)) (Metric.ball 1 δ))
    (h_err : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (1 : ℂ) δ,
      ‖complexPgf (μ n) z / Complex.exp (h n z - h n 1) - 1‖ ≤ ε)
    (hv_tend : Tendsto (fun n ↦ (deriv (h n) 1 + deriv (deriv (h n)) 1).re) atTop atTop)
    (hh3 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (1 : ℂ) δ,
      ‖iteratedDeriv 3 (h n) z‖ ≤
        ε * (deriv (h n) 1 + deriv (deriv (h n)) 1).re ^ (3 / 2 : ℝ)) :
    Tendsto (fun n ↦ (∫ k : ℕ, (k : ℝ) ∂(μ n)) - (deriv (h n) 1).re) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ variance (Nat.cast : ℕ → ℝ) (μ n) -
        (deriv (h n) 1 + deriv (deriv (h n)) 1).re) atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun n (k : ℕ) ↦ ((k : ℝ) - ∫ j : ℕ, (j : ℝ) ∂(μ n)) /
          Real.sqrt (variance (Nat.cast : ℕ → ℝ) (μ n)))
        atTop id μ (gaussianReal 0 1) := by
  have ⟨hm_tend, hv_tend_err⟩ := generalized_quasiPower_moments hδ hh_an hP_an h_err
  refine ⟨hm_tend, hv_tend_err, ?_⟩
  have hm_im : ∀ n, (deriv (h n) 1).im = 0 := fun n ↦ by
    have h1 := im_iteratedDeriv_eq_zero_of_real (c := 1)
      (by simpa using hh_an n 1 (Metric.mem_ball_self hδ)) (hh_real n) 1
    simpa only [iteratedDeriv_one, Complex.ofReal_one] using h1
  have hm2_im : ∀ n, (deriv (deriv (h n)) 1).im = 0 := fun n ↦ by
    have h2 := im_iteratedDeriv_eq_zero_of_real (c := 1)
      (by simpa using hh_an n 1 (Metric.mem_ball_self hδ)) (hh_real n) 2
    rwa [iteratedDeriv_succ, iteratedDeriv_one, Complex.ofReal_one] at h2
  have hm_small :=
    generalized_quasiPower_mean_littleO hδ hh_an hm_im hm2_im hP_an h_err hv_tend hh3 hm_tend
  rw [tendstoInDistribution_iff_tendsto_charFun (fun _ ↦ Measurable.aemeasurable .of_discrete)
    measurable_id.aemeasurable]
  intro t
  rw [Measure.map_id, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one, one_mul,
    Complex.ofReal_one]
  let v : ℕ → ℝ := fun n ↦ (deriv (h n) 1 + deriv (deriv (h n)) 1).re
  let σ : ℕ → ℝ := fun n ↦ Real.sqrt (variance (Nat.cast : ℕ → ℝ) (μ n))
  let R : ℕ → ℂ → ℂ := fun n z ↦ complexPgf (μ n) z / Complex.exp (h n z - h n 1) - 1
  have hσ2_ratio : Tendsto (fun n ↦ variance (Nat.cast : ℕ → ℝ) (μ n) / v n) atTop (𝓝 1) := by
    have hsub_ratio : Tendsto (fun n ↦ (variance (Nat.cast : ℕ → ℝ) (μ n) - v n) / v n)
        atTop (𝓝 0) :=
      hv_tend_err.div_atTop hv_tend
    have heq : ∀ᶠ n in atTop, variance (Nat.cast : ℕ → ℝ) (μ n) / v n =
        (variance (Nat.cast : ℕ → ℝ) (μ n) - v n) / v n + 1 := by
      filter_upwards [hv_tend.eventually_gt_atTop 0] with n hn
      have hn0 : v n ≠ 0 := hn.ne'
      field_simp; ring
    simpa using (hsub_ratio.add tendsto_const_nhds).congr' (heq.mono fun _ h ↦ h.symm)
  have hσ_tend : Tendsto σ atTop atTop := by
    have hvar_top : Tendsto (fun n ↦ variance (Nat.cast : ℕ → ℝ) (μ n)) atTop atTop := by
      have h1 : ∀ᶠ n in atTop, v n - 1 ≤ variance (Nat.cast : ℕ → ℝ) (μ n) := by
        filter_upwards [hv_tend_err.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn
        have hd : |variance (Nat.cast : ℕ → ℝ) (μ n) - v n| ≤ 1 := by
          simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hn.le
        linarith [(abs_sub_le_iff.mp hd).2]
      exact tendsto_atTop_mono' atTop h1 (hv_tend.atTop_add (tendsto_const_nhds (x := -1)))
    exact Real.tendsto_sqrt_atTop.comp hvar_top
  have harg_tend := Complex.continuous_exp.continuousAt.tendsto.comp
    (generalized_quasiPower_charFun_arg_tendsto hδ hh_an hm_im hm2_im hv_tend hh3 hm_tend
      hm_small hσ2_ratio hσ_tend t)
  have hR_tend : Tendsto (fun n ↦ 1 + R n (Complex.exp (Complex.I * ((t / σ n : ℝ) : ℂ))))
      atTop (𝓝 (1 : ℂ)) := by
    have hR0 : Tendsto (fun n ↦ R n (Complex.exp (Complex.I * ((t / σ n : ℝ) : ℂ))))
        atTop (𝓝 (0 : ℂ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
      intro ε hε
      rw [← eventually_atTop]
      filter_upwards [h_err (ε / 2) (by positivity), hσ_tend.eventually_ge_atTop (max 1 (|t| / δ))]
        with n h_en hσn
      have hσ_pos : 0 < σ n := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hσn)
      have hmem : Complex.exp (Complex.I * ((t / σ n : ℝ) : ℂ)) ∈ Metric.closedBall (1 : ℂ) δ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        refine (norm_cexp_I_mul_sub_one_le _).trans ?_
        rw [abs_div, abs_of_pos hσ_pos, div_le_iff₀ hσ_pos]
        exact ((div_le_iff₀ hδ).mp ((le_max_right _ _).trans hσn)).trans_eq (mul_comm _ _)
      rw [Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact (h_en _ hmem).trans_lt (by linarith)
    simpa using tendsto_const_nhds.add hR0
  have hcf_eq : ∀ n, charFun ((μ n).map (fun k : ℕ ↦
        ((k : ℝ) - ∫ j : ℕ, (j : ℝ) ∂(μ n)) / σ n)) t =
      Complex.exp (-Complex.I * (((∫ k : ℕ, (k : ℝ) ∂(μ n)) * (t / σ n) : ℝ) : ℂ) +
        (h n (Complex.exp (Complex.I * ((t / σ n : ℝ) : ℂ))) - h n 1)) *
        (1 + R n (Complex.exp (Complex.I * ((t / σ n : ℝ) : ℂ)))) := fun n ↦ by
    rw [charFun_standardized_natCast, Complex.exp_add, mul_assoc, mul_div_assoc]
    congr 1
    dsimp only [R]
    rw [add_sub_cancel, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  have hprod : Tendsto (fun n ↦
      Complex.exp (-Complex.I * (((∫ k : ℕ, (k : ℝ) ∂(μ n)) * (t / σ n) : ℝ) : ℂ) +
        (h n (Complex.exp (Complex.I * ((t / σ n : ℝ) : ℂ))) - h n 1)) *
        (1 + R n (Complex.exp (Complex.I * ((t / σ n : ℝ) : ℂ))))) atTop
      (𝓝 (Complex.exp (-((t : ℂ) ^ 2 / 2)))) := by
    simpa using harg_tend.mul hR_tend
  exact hprod.congr fun n ↦ (hcf_eq n).symm

/-! ### Non-vacuity witness on `binomial n ⟨1 / 2, _⟩` -/

/-- Non-vacuity witness (`\label{gqp:ex:binomial-half-witness}`): instantiating
`generalized_quasiPower_clt` on the fair binomial distributions
`μ n := ProbabilityTheory.binomial n ⟨1 / 2, by norm_num⟩` (with `δ = 1 / 2` and
`h n z = n * Complex.log ((1 + z) / 2)`) verifies that all hypotheses of the theorem are jointly
satisfiable and yields `E[μ n] - n / 2 → 0`, `Var[μ n] - n / 4 → 0`, and convergence in
distribution of the standardized variables to `gaussianReal 0 1`. Proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem binomial_half_generalized_quasiPower_clt :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let μ : ℕ → Measure ℕ := fun n ↦ ProbabilityTheory.binomial n p
    Tendsto (fun n ↦ (∫ k : ℕ, (k : ℝ) ∂(μ n)) - (n : ℝ) / 2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ variance (Nat.cast : ℕ → ℝ) (μ n) - (n : ℝ) / 4) atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun n (k : ℕ) ↦ ((k : ℝ) - ∫ j : ℕ, (j : ℝ) ∂(μ n)) /
          Real.sqrt (variance (Nat.cast : ℕ → ℝ) (μ n)))
        atTop id μ (gaussianReal 0 1) := by
  intro p μ
  have hP_eq : ∀ n : ℕ, ∀ z : ℂ, complexPgf (μ n) z = ((1 + z) / 2) ^ n := fun n z ↦ by
    rw [complexPgf_binomial]
    have hp : (p : ℂ) = 1 / 2 := by simp [p]
    rw [hp]; congr 1; ring
  let L : ℂ → ℂ := fun z ↦ Complex.log ((1 + z) / 2)
  let h : ℕ → ℂ → ℂ := fun n z ↦ (n : ℂ) * L z
  have hL_slit : ∀ z ∈ Metric.ball (1 : ℂ) (3 / 4), (1 + z) / 2 ∈ Complex.slitPlane := fun z hz ↦ by
    rw [show (1 + z) / 2 = 1 + (z - 1) / 2 by ring]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [norm_div, Complex.norm_ofNat]; linarith
  have hL_an : AnalyticOnNhd ℂ L (Metric.ball 1 (3 / 4)) := fun z hz ↦
    (analyticAt_clog (hL_slit z hz)).fun_comp_of_eq
      ((analyticAt_const.add analyticAt_id).div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0)) rfl
  have hL_d1 : ∀ z ∈ Metric.ball (1 : ℂ) (3 / 4), deriv L z = (1 + z)⁻¹ := fun z hz ↦ by
    have hlin : HasDerivAt (fun w : ℂ ↦ (1 + w) / 2) (1 / 2) z := by
      simpa using ((hasDerivAt_id z).const_add 1).div_const 2
    have hsl := hL_slit z hz
    have hdL : deriv L z = ((1 + z) / 2)⁻¹ * (1 / 2) := by
      simpa [L, Function.comp_def] using ((Complex.hasDerivAt_log hsl).comp z hlin).deriv
    have hz0 : 1 + z ≠ 0 := fun h0 ↦ Complex.slitPlane_ne_zero hsl (by simp [h0])
    rw [hdL]; field_simp
  have hL_d2 : ∀ z ∈ Metric.ball (1 : ℂ) (3 / 4), deriv (deriv L) z = -((1 + z) ^ 2)⁻¹ :=
    fun z hz ↦ by
      have hz0 : 1 + z ≠ 0 := fun h0 ↦ Complex.slitPlane_ne_zero (hL_slit z hz) (by simp [h0])
      have hev : deriv L =ᶠ[𝓝 z] fun w ↦ (1 + w)⁻¹ :=
        eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ hL_d1 w hw
      have hinv : HasDerivAt (fun w : ℂ ↦ (1 + w)⁻¹) (-((1 + z) ^ 2)⁻¹) z := by
        simpa [Function.comp_def] using
          (hasDerivAt_inv hz0).comp z ((hasDerivAt_id z).const_add 1)
      rw [hev.deriv_eq, hinv.deriv]
  have hL_d3 : ∀ z ∈ Metric.ball (1 : ℂ) (3 / 4),
      iteratedDeriv 3 L z = 2 * ((1 + z) ^ 3)⁻¹ := fun z hz ↦ by
    have hz0 : 1 + z ≠ 0 := fun h0 ↦ Complex.slitPlane_ne_zero (hL_slit z hz) (by simp [h0])
    have hev : deriv (deriv L) =ᶠ[𝓝 z] fun w ↦ -((1 + w) ^ 2)⁻¹ :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ hL_d2 w hw
    have hsq : HasDerivAt (fun w : ℂ ↦ (1 + w) ^ 2) (2 * (1 + z) ^ 1 * 1) z :=
      ((hasDerivAt_id z).const_add 1).pow 2
    have hinv : HasDerivAt (fun w : ℂ ↦ -((1 + w) ^ 2)⁻¹)
        (-(-(2 * (1 + z) ^ 1 * 1) / ((1 + z) ^ 2) ^ 2)) z :=
      (hsq.inv (pow_ne_zero 2 hz0)).neg
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hinv.deriv]
    field_simp
  have hh_an : ∀ n, AnalyticOnNhd ℂ (h n) (Metric.ball 1 (1 / 2)) := fun n ↦
    analyticOnNhd_const.mul (hL_an.mono (Metric.ball_subset_ball (by norm_num)))
  have hh_real : ∀ n, ∀ᶠ x : ℝ in 𝓝 1, (h n (x : ℂ)).im = 0 := fun n ↦ by
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hxpos : 0 < (1 + x) / 2 := by linarith [(abs_lt.mp hx).1]
    have hlog_eq : L (x : ℂ) = (Real.log ((1 + x) / 2) : ℂ) := by
      rw [Complex.ofReal_log hxpos.le]
      simp [L]
    simp [h, hlog_eq]
  have hP_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (complexPgf (μ n)) (Metric.ball 1 (1 / 2)) :=
    Eventually.of_forall fun n ↦ (analyticOnNhd_complexPgf_of_finite_support ⟨n, fun k hk ↦ by
      rw [ProbabilityTheory.binomial_real_singleton, Nat.choose_eq_zero_of_lt hk]; simp⟩).mono
        (Set.subset_univ _)
  have h_err : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2),
      ‖complexPgf (μ n) z / Complex.exp (h n z - h n 1) - 1‖ ≤ ε := fun ε hε ↦ by
    refine Eventually.of_forall fun n z hz ↦ ?_
    have hz_ne : (1 + z) / 2 ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hz_eq : z = -1 := by linear_combination 2 * h0
      rw [hz_eq] at hz; norm_num at hz
    have hh1 : h n 1 = 0 := by norm_num [h, L]
    rw [hh1, sub_zero, hP_eq n z, show h n z = (n : ℂ) * L z from rfl,
      Complex.exp_nat_mul, Complex.exp_log hz_ne, div_self (pow_ne_zero n hz_ne), sub_self,
      norm_zero]
    exact hε.le
  have hh_d1 : ∀ n, deriv (h n) 1 = (n : ℂ) / 2 := fun n ↦ by
    rw [show h n = fun z ↦ (n : ℂ) * L z from rfl, deriv_const_mul_field,
      hL_d1 1 (Metric.mem_ball_self (by norm_num))]
    ring
  have hh_d2 : ∀ n, deriv (deriv (h n)) 1 = -(n : ℂ) / 4 := fun n ↦ by
    have hd1_fun : deriv (h n) = fun z ↦ (n : ℂ) * deriv L z := deriv_const_mul_field' (n : ℂ)
    rw [hd1_fun, deriv_const_mul_field, hL_d2 1 (Metric.mem_ball_self (by norm_num))]
    ring
  have hv_eq : ∀ n, (deriv (h n) 1 + deriv (deriv (h n)) 1).re = (n : ℝ) / 4 := fun n ↦ by
    rw [hh_d1 n, hh_d2 n]; norm_num; ring
  have hm_eq : ∀ n, (deriv (h n) 1).re = (n : ℝ) / 2 := fun n ↦ by
    rw [hh_d1 n]; norm_num
  have hv_tend : Tendsto (fun n ↦ (deriv (h n) 1 + deriv (deriv (h n)) 1).re) atTop atTop := by
    simp_rw [hv_eq]
    exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hh3 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2),
      ‖iteratedDeriv 3 (h n) z‖ ≤
        ε * (deriv (h n) 1 + deriv (deriv (h n)) 1).re ^ (3 / 2 : ℝ) := by
    intro ε hε
    filter_upwards [eventually_ge_atTop (Nat.ceil ((16 / ε) ^ 2) + 1)] with n hn z hz
    have hz_ball : z ∈ Metric.ball (1 : ℂ) (3 / 4) :=
      Metric.closedBall_subset_ball (by norm_num) hz
    have hiter3_h : iteratedDeriv 3 (h n) z = (n : ℂ) * iteratedDeriv 3 L z := by
      have hd1_fun : deriv (h n) = fun w ↦ (n : ℂ) * deriv L w := deriv_const_mul_field' (n : ℂ)
      have hd2_fun : deriv (deriv (h n)) = fun w ↦ (n : ℂ) * deriv (deriv L) w := by
        rw [hd1_fun]; exact deriv_const_mul_field' (n : ℂ)
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2_fun,
        deriv_const_mul_field, ← iteratedDeriv_one (f := L), ← iteratedDeriv_succ,
        ← iteratedDeriv_succ]
    have hnorm1z : (1 : ℝ) ≤ ‖1 + z‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have htri : ‖(2 : ℂ)‖ ≤ ‖1 + z‖ + ‖z - 1‖ := by
        calc ‖(2 : ℂ)‖ = ‖(1 + z) - (z - 1)‖ := by ring_nf
          _ ≤ ‖1 + z‖ + ‖z - 1‖ := norm_sub_le _ _
      rw [Complex.norm_ofNat] at htri; linarith
    have hL3_le : ‖iteratedDeriv 3 L z‖ ≤ 2 := by
      rw [hL_d3 z hz_ball, norm_mul, Complex.norm_ofNat, norm_inv, norm_pow]
      have hpow : (1 : ℝ) ≤ ‖1 + z‖ ^ 3 := one_le_pow₀ hnorm1z
      calc 2 * (‖1 + z‖ ^ 3)⁻¹ ≤ 2 * 1⁻¹ := by gcongr
        _ = 2 := by norm_num
    have hn_ge : (16 / ε) ^ 2 ≤ (n : ℝ) := by
      have h1 : (Nat.ceil ((16 / ε) ^ 2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
      exact (Nat.le_ceil _).trans h1
    have hsqrt_ge : 16 / ε ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    rw [hiter3_h, hv_eq n, norm_mul, Complex.norm_natCast]
    have hrpow : ((n : ℝ) / 4) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) / 8 := by
      rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow,
        Real.sqrt_div hn_pos.le, show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    rw [hrpow]
    calc (n : ℝ) * ‖iteratedDeriv 3 L z‖ ≤ (n : ℝ) * 2 := by gcongr
      _ = ε * ((n : ℝ) * (16 / ε) / 8) := by field_simp; ring
      _ ≤ ε * ((n : ℝ) * Real.sqrt (n : ℝ) / 8) := by gcongr
  have hclt := generalized_quasiPower_clt (by norm_num : (0 : ℝ) < 1 / 2) hh_an hh_real hP_an
    h_err hv_tend hh3
  refine ⟨by simpa only [hm_eq] using hclt.1, by simpa only [hv_eq] using hclt.2.1, hclt.2.2⟩

end Combinatorics.Analytic
