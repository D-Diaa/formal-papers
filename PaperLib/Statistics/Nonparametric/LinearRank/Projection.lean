module

public import PaperLib.Statistics.Nonparametric.LinearRank.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuum Score Profile Moments, Riemann-Sum Scaling, and Hájek's $L^2$-Projection

Continuum unit-interval score moments, quantitative Riemann-sum approximations, finite-population
variance scaling, uniform unit-cube rank-to-coordinate $L^2$ bounds, exchangeable zero-sum weight
inequalities, and Hájek's centered two-sample $L^2$-projection remainder bounds for Lipschitz
score-generating functions $\varphi : \mathbb{R} \to \mathbb{R}$:

1. **Continuum score profile moments on $[0, 1]$ (`ProbabilityTheory.scoreProfileMean`,
   `ProbabilityTheory.scoreProfileVar`)**: unit-interval Lebesgue restriction probability measure,
   continuum score mean $\bar{\varphi} = \int_0^1 \varphi(u)\,du$, and continuum score variance
   $\sigma_\varphi^2 = \int_0^1 (\varphi(u) - \bar{\varphi})^2\,du$, linked to expectation and
   `ProbabilityTheory.variance` under `volume.restrict (Set.Icc (0 : ℝ) 1)`.
2. **Riemann-sum score moment approximation and variance scaling**: $O(N^{-1})$ left-endpoint
   Riemann-sum error bounds on $[0, 1]$, convergence of rescaled discrete score means and centered
   mean squares to `scoreProfileMean φ` and `scoreProfileVar φ`, and finite-population variance
   equivalence $\sigma_{m_k, n_k}^2(a_{N_k} / N_k) / ((m_k n_k / N_k)\,\sigma_\varphi^2) \to 1$.
3. **Uniform $[0, 1]$ rank-to-coordinate $L^2$ bound and Hájek projection remainder**: the uniform
   unit-cube bound $\mathbb{E}[(\pi_U(i) / N - U_i)^2] \le 1 / N$, the exchangeable zero-sum weight
   $L^2$ inequality, centered two-sample weights `ProbabilityTheory.twoSampleWeight`, the Hájek
   projection `ProbabilityTheory.hajekProjection`, and quantitative and asymptotic $L^2$ projection
   error bounds.

## Main declarations

- `ProbabilityTheory.isProbabilityMeasure_volume_restrict_Icc`,
  `ProbabilityTheory.scoreProfileMean`, `ProbabilityTheory.scoreProfileVar`,
  `ProbabilityTheory.integral_restrict_Icc_eq_scoreProfileMean`,
  `ProbabilityTheory.variance_restrict_Icc_eq_scoreProfileVar`,
  `ProbabilityTheory.abs_sub_scoreProfileMean_le_of_mem_Icc`.
- `ProbabilityTheory.abs_riemannSum_sub_setIntegral_Icc_le`,
  `ProbabilityTheory.abs_scoreMean_sub_scoreProfileMean_le`,
  `ProbabilityTheory.tendsto_scoreMean_scoreProfileMean`,
  `ProbabilityTheory.tendsto_scoreVar_scoreProfileVar`,
  `ProbabilityTheory.tendsto_linearRankVar_div_scoreProfileVar`.
- `ProbabilityTheory.ae_mem_Icc_unitCubeMeasure`,
  `ProbabilityTheory.integral_tupleRank_div_sub_sq_unitCubeMeasure_le`,
  `ProbabilityTheory.integral_sum_mul_sq_le_of_isExchangeable`,
  `ProbabilityTheory.twoSampleWeight`, `ProbabilityTheory.hajekProjection`,
  `ProbabilityTheory.twoSampleRankStat_sub_linearRankMean_sub_hajekProjection`,
  `ProbabilityTheory.integral_sub_hajekProjection_sq_unitCubeMeasure_le`,
  `ProbabilityTheory.tendsto_integral_sub_hajekProjection_div_sq`.
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Continuum score profile moments on $[0, 1]$ -/

section ScoreProfileMoments

/-- Lebesgue measure restricted to $[0, 1] \subseteq \mathbb{R}$ is a probability measure. -/
theorem isProbabilityMeasure_volume_restrict_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) where
  measure_univ := by simp [Real.volume_Icc]

/-- The continuum score mean $\bar{\varphi} = \int_0^1 \varphi(u)\,du$ of a score-generating
profile $\varphi : \mathbb{R} \to \mathbb{R}$ over $[0, 1]$. -/
noncomputable def scoreProfileMean (φ : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Icc (0 : ℝ) 1, φ u

/-- Definitional expansion of `ProbabilityTheory.scoreProfileMean`. -/
theorem scoreProfileMean_def (φ : ℝ → ℝ) :
    scoreProfileMean φ = ∫ u in Set.Icc (0 : ℝ) 1, φ u := rfl

@[simp, grind =] theorem scoreProfileMean_zero : scoreProfileMean 0 = 0 := by
  simp [scoreProfileMean_def]

@[simp] theorem scoreProfileMean_const (c : ℝ) : scoreProfileMean (fun _ ↦ c) = c := by
  have := isProbabilityMeasure_volume_restrict_Icc
  simp [scoreProfileMean_def]

/-- Scalar homogeneity of `ProbabilityTheory.scoreProfileMean`. -/
theorem scoreProfileMean_const_mul (c : ℝ) (φ : ℝ → ℝ) :
    scoreProfileMean (fun u ↦ c * φ u) = c * scoreProfileMean φ := by
  rw [scoreProfileMean_def, scoreProfileMean_def, integral_const_mul]

/-- The expectation of $\varphi$ under `volume.restrict (Set.Icc (0 : ℝ) 1)` equals
`scoreProfileMean φ`. -/
theorem integral_restrict_Icc_eq_scoreProfileMean (φ : ℝ → ℝ) :
    (∫ u, φ u ∂volume.restrict (Set.Icc (0 : ℝ) 1)) = scoreProfileMean φ := rfl

/-- The continuum score variance $\sigma_\varphi^2 = \int_0^1 (\varphi(u) - \bar{\varphi})^2\,du$
of a score-generating profile $\varphi : \mathbb{R} \to \mathbb{R}$ over $[0, 1]$. -/
noncomputable def scoreProfileVar (φ : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Icc (0 : ℝ) 1, (φ u - scoreProfileMean φ) ^ 2

/-- Definitional expansion of `ProbabilityTheory.scoreProfileVar`. -/
theorem scoreProfileVar_def (φ : ℝ → ℝ) :
    scoreProfileVar φ = ∫ u in Set.Icc (0 : ℝ) 1, (φ u - scoreProfileMean φ) ^ 2 := rfl

/-- Nonnegativity of the unit-interval score variance `ProbabilityTheory.scoreProfileVar`. -/
theorem scoreProfileVar_nonneg (φ : ℝ → ℝ) : 0 ≤ scoreProfileVar φ :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =] theorem scoreProfileVar_zero : scoreProfileVar 0 = 0 := by
  simp [scoreProfileVar_def]

@[simp] theorem scoreProfileVar_const (c : ℝ) : scoreProfileVar (fun _ ↦ c) = 0 := by
  simp [scoreProfileVar_def]

/-- Quadratic scaling of `ProbabilityTheory.scoreProfileVar` under scalar multiplication. -/
theorem scoreProfileVar_const_mul (c : ℝ) (φ : ℝ → ℝ) :
    scoreProfileVar (fun u ↦ c * φ u) = c ^ 2 * scoreProfileVar φ := by
  rw [scoreProfileVar_def, scoreProfileVar_def]
  simp_rw [scoreProfileMean_const_mul, ← mul_sub, mul_pow]
  rw [integral_const_mul]

/-- For any almost-everywhere measurable profile $\varphi$ on $[0, 1]$, its variance under
`volume.restrict (Set.Icc (0 : ℝ) 1)` equals `scoreProfileVar φ`. -/
theorem variance_restrict_Icc_eq_scoreProfileVar {φ : ℝ → ℝ}
    (hφ : AEMeasurable φ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    variance φ (volume.restrict (Set.Icc (0 : ℝ) 1)) = scoreProfileVar φ := by
  have := isProbabilityMeasure_volume_restrict_Icc
  rw [variance_eq_integral hφ]
  simp only [← scoreProfileMean_def]
  rw [scoreProfileMean_def, scoreProfileVar_def]

/-- Uniform bound $|\varphi(u) - \bar{\varphi}| \le |\varphi(0) - \bar{\varphi}| + K$ on $[0, 1]$
for a $K$-Lipschitz score profile $\varphi$. -/
theorem abs_sub_scoreProfileMean_le_of_mem_Icc {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |φ u - scoreProfileMean φ| ≤ |φ 0 - scoreProfileMean φ| + (K : ℝ) := by
  have h0 : |φ u - φ 0| ≤ (K : ℝ) * |u - 0| := by
    simpa only [Real.dist_eq] using hφ.dist_le_mul u 0
  have hu1 : |u - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hu.1]; exact hu.2
  linarith [abs_sub_le (φ u) (φ 0) (scoreProfileMean φ),
    mul_le_mul_of_nonneg_left hu1 K.coe_nonneg]

end ScoreProfileMoments

/-! ### 2. Riemann-sum approximation of score means, score variances, and variance scaling -/

section RiemannApproximation

private lemma continuousOn_of_abs_sub_le_Icc {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |g u - g v| ≤ L * |u - v|) :
    ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  refine fun u hu ε hε ↦ ⟨ε / (L + 1), by positivity, fun v hv huv ↦ ?_⟩
  rw [Real.dist_eq] at huv ⊢
  calc |g v - g u| ≤ L * (ε / (L + 1)) :=
        (hg v hv u hu).trans (mul_le_mul_of_nonneg_left huv.le hL)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Quantitative left-endpoint Riemann-sum error on $[0, 1]$: if $g$ is $L$-Lipschitz on
$[0, 1]$ ($L \ge 0$), then for every $N > 0$,
$\bigl|\frac{1}{N}\sum_{r=0}^{N-1} g(r / N) - \int_0^1 g(u)\,du\bigr| \le L / N$. -/
theorem abs_riemannSum_sub_setIntegral_Icc_le {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |g u - g v| ≤ L * |u - v|)
    {N : ℕ} (hN : 0 < N) :
    |(∑ r : Fin N, g ((r : ℝ) / (N : ℝ))) / (N : ℝ) - ∫ u in Set.Icc (0 : ℝ) 1, g u| ≤
      L / (N : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := continuousOn_of_abs_sub_le_Icc hL hg
  let x : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hx_le (k : ℕ) : x k ≤ x (k + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN0.le
  have hx_len (k : ℕ) : x (k + 1) - x k = 1 / (N : ℝ) := by dsimp [x]; push_cast; ring
  have hx_mem {k : ℕ} (hk : k ≤ N) : x k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg k) hN0.le, (div_le_one hN0).mpr (by exact_mod_cast hk)⟩
  have hint_sub {k : ℕ} (hk : k < N) : IntervalIntegrable g volume (x k) (x (k + 1)) :=
    (hcont.mono (Set.Icc_subset_Icc (hx_mem hk.le).1
      (hx_mem (Nat.succ_le_of_lt hk)).2)).intervalIntegrable_of_Icc (hx_le k)
  have hsplit : (∫ u in Set.Icc (0 : ℝ) 1, g u) =
      ∑ r ∈ Finset.range N, ∫ u in x r..x (r + 1), g u := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      show (0 : ℝ) = x 0 by simp [x], show (1 : ℝ) = x N from (div_self hN0.ne').symm]
    exact (intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := N)
      fun _ hk ↦ hint_sub hk).symm
  have hsum : (∑ r : Fin N, g ((r : ℝ) / (N : ℝ))) / (N : ℝ) =
      ∑ r ∈ Finset.range N, ∫ _u in x r..x (r + 1), g (x r) := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ g ((r : ℝ) / (N : ℝ))), Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hx_len]; ring
  rw [hsum, hsplit, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ r ∈ Finset.range N,
      |(∫ _u in x r..x (r + 1), g (x r)) - ∫ u in x r..x (r + 1), g u| ≤ L / (N : ℝ) ^ 2 := by
    intro r hr
    have hrN : r < N := Finset.mem_range.mp hr
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub hrN),
      intervalIntegral.integral_of_le (hx_le r)]
    refine (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on (g := fun _ : ℝ ↦ L / (N : ℝ))
        (intervalIntegrable_const.sub (hint_sub hrN)).1.norm
        (integrableOn_const (by simp)) measurableSet_Ioc fun u hu ↦ ?_).trans_eq ?_
    · rw [Real.norm_eq_abs]
      have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(hx_mem hrN.le).1.trans hu.1.le, hu.2.trans (hx_mem (Nat.succ_le_of_lt hrN)).2⟩
      have hdist : |x r - u| ≤ 1 / (N : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]; linarith [hu.2, hx_len r]
      exact (hg (x r) (hx_mem hrN.le) u hu_Icc).trans
        ((mul_le_mul_of_nonneg_left hdist hL).trans_eq (mul_one_div L (N : ℝ)))
    · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (hx_le r), hx_len]; ring
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN0.ne']

/-- Quantitative $O(N^{-1})$ bound between the rescaled discrete score mean
$\frac{1}{N} \sum_{r=0}^{N-1} (a_N(r) / N)$ and `scoreProfileMean φ`. -/
theorem abs_scoreMean_sub_scoreProfileMean_le {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {a : (N : ℕ) → Fin N → ℝ} {C : ℝ}
    (ha : ∀ ⦃N : ℕ⦄, 0 < N → ∀ r : Fin N,
      |a N r / (N : ℝ) - φ ((r : ℝ) / (N : ℝ))| ≤ C / (N : ℝ))
    {N : ℕ} (hN : 0 < N) :
    |(∑ r : Fin N, (a N r / (N : ℝ))) / (N : ℝ) - scoreProfileMean φ| ≤
      (C + (K : ℝ)) / (N : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdisc : |(∑ r : Fin N, (a N r / (N : ℝ))) / (N : ℝ) -
      (∑ r : Fin N, φ ((r : ℝ) / (N : ℝ))) / (N : ℝ)| ≤ C / (N : ℝ) := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hN0]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hN0.le
    exact (Finset.sum_le_sum fun r _ ↦ ha hN r).trans_eq (by simp [mul_div_cancel₀ C hN0.ne'])
  have hriem : |(∑ r : Fin N, φ ((r : ℝ) / (N : ℝ))) / (N : ℝ) - scoreProfileMean φ| ≤
      (K : ℝ) / (N : ℝ) := by
    rw [scoreProfileMean_def]
    exact abs_riemannSum_sub_setIntegral_Icc_le K.coe_nonneg
      (fun u _ v _ ↦ by simpa only [Real.dist_eq] using hφ.dist_le_mul u v) hN
  linarith [abs_sub_le ((∑ r : Fin N, (a N r / (N : ℝ))) / (N : ℝ))
    ((∑ r : Fin N, φ ((r : ℝ) / (N : ℝ))) / (N : ℝ)) (scoreProfileMean φ),
    add_div C (K : ℝ) (N : ℝ)]

/-- Convergence of the rescaled discrete score mean
$\frac{1}{N} \sum_{r=0}^{N-1} (a_N(r) / N)$ to `scoreProfileMean φ` as $N \to \infty$. -/
theorem tendsto_scoreMean_scoreProfileMean {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {a : (N : ℕ) → Fin N → ℝ} {C : ℝ}
    (ha : ∀ ⦃N : ℕ⦄, 0 < N → ∀ r : Fin N,
      |a N r / (N : ℝ) - φ ((r : ℝ) / (N : ℝ))| ≤ C / (N : ℝ)) :
    Tendsto (fun N : ℕ ↦ (∑ r : Fin N, (a N r / (N : ℝ))) / (N : ℝ))
      atTop (𝓝 (scoreProfileMean φ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom : Tendsto (fun N : ℕ ↦ (C + (K : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simpa only [Real.norm_eq_abs] using abs_scoreMean_sub_scoreProfileMean_le hφ ha hN

/-- Convergence of the centered discrete score variance
$\frac{1}{N} \sum_{r=0}^{N-1} \bigl(a_N(r) / N - \bar{b}_N\bigr)^2$ to `scoreProfileVar φ` as
$N \to \infty$. -/
theorem tendsto_scoreVar_scoreProfileVar {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {a : (N : ℕ) → Fin N → ℝ} {C : ℝ}
    (ha : ∀ ⦃N : ℕ⦄, 0 < N → ∀ r : Fin N,
      |a N r / (N : ℝ) - φ ((r : ℝ) / (N : ℝ))| ≤ C / (N : ℝ)) :
    Tendsto
      (fun N : ℕ ↦
        (∑ r : Fin N,
          (a N r / (N : ℝ) - (∑ s : Fin N, (a N s / (N : ℝ))) / (N : ℝ)) ^ 2) / (N : ℝ))
      atTop (𝓝 (scoreProfileVar φ)) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (ha zero_lt_one (0 : Fin 1))
  let B : ℝ := |φ 0 - scoreProfileMean φ| + (K : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  let g : ℝ → ℝ := fun u ↦ (φ u - scoreProfileMean φ) ^ 2
  have hg_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |g u - g v| ≤ (2 * B * (K : ℝ)) * |u - v| := fun u hu v hv ↦ by
    have hfac : g u - g v = (φ u - φ v) *
        ((φ u - scoreProfileMean φ) + (φ v - scoreProfileMean φ)) := by dsimp [g]; ring
    have hsum_le : |(φ u - scoreProfileMean φ) + (φ v - scoreProfileMean φ)| ≤ 2 * B := by
      linarith [abs_add_le (φ u - scoreProfileMean φ) (φ v - scoreProfileMean φ),
        abs_sub_scoreProfileMean_le_of_mem_Icc hφ hu,
        abs_sub_scoreProfileMean_le_of_mem_Icc hφ hv]
    have huv : |φ u - φ v| ≤ (K : ℝ) * |u - v| := by
      simpa only [Real.dist_eq] using hφ.dist_le_mul u v
    rw [hfac, abs_mul]
    exact (mul_le_mul huv hsum_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let D : ℝ := (2 * B + 2 * C + (K : ℝ)) * (2 * C + (K : ℝ)) + 2 * B * (K : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom : Tendsto (fun N : ℕ ↦ D / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [Real.norm_eq_abs]
  let bbar : ℝ := (∑ s : Fin N, (a N s / (N : ℝ))) / (N : ℝ)
  have hbbar := abs_scoreMean_sub_scoreProfileMean_le hφ ha hN
  have hpt (r : Fin N) : |(a N r / (N : ℝ) - bbar) ^ 2 - g ((r : ℝ) / (N : ℝ))| ≤
      ((2 * B + 2 * C + (K : ℝ)) * (2 * C + (K : ℝ))) / (N : ℝ) := by
    have hr_mem : ((r : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hN0.le, (div_le_one hN0).mpr (by exact_mod_cast r.2.le)⟩
    let u : ℝ := a N r / (N : ℝ) - bbar
    let v : ℝ := φ ((r : ℝ) / (N : ℝ)) - scoreProfileMean φ
    have huv_diff : |u - v| ≤ (2 * C + (K : ℝ)) / (N : ℝ) := by
      have heq : u - v = (a N r / (N : ℝ) - φ ((r : ℝ) / (N : ℝ))) -
          (bbar - scoreProfileMean φ) := by dsimp [u, v]; ring
      have htri : |u - v| ≤ |a N r / (N : ℝ) - φ ((r : ℝ) / (N : ℝ))| +
          |bbar - scoreProfileMean φ| := by
        rw [heq]; simpa only [Real.norm_eq_abs] using
          norm_sub_le (a N r / (N : ℝ) - φ ((r : ℝ) / (N : ℝ))) (bbar - scoreProfileMean φ)
      exact htri.trans ((add_le_add (ha hN r) hbbar).trans_eq (by ring))
    have hv_le : |v| ≤ B := abs_sub_scoreProfileMean_le_of_mem_Icc hφ hr_mem
    have hsum_uv : |u + v| ≤ 2 * B + 2 * C + (K : ℝ) := by
      have h1 : |u| ≤ |u - v| + |v| := by simpa using abs_add_le (u - v) v
      linarith [abs_add_le u v, div_le_self (by positivity : 0 ≤ 2 * C + (K : ℝ)) hN1]
    change |u ^ 2 - v ^ 2| ≤ _
    rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, abs_mul]
    exact (mul_le_mul huv_diff hsum_uv (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hdisc : |(∑ r : Fin N, (a N r / (N : ℝ) - bbar) ^ 2) / (N : ℝ) -
      (∑ r : Fin N, g ((r : ℝ) / (N : ℝ))) / (N : ℝ)| ≤
      ((2 * B + 2 * C + (K : ℝ)) * (2 * C + (K : ℝ))) / (N : ℝ) := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hN0]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hN0.le
    exact (Finset.sum_le_sum fun r _ ↦ hpt r).trans_eq (by simp [mul_div_cancel₀ _ hN0.ne'])
  have hriem : |(∑ r : Fin N, g ((r : ℝ) / (N : ℝ))) / (N : ℝ) - scoreProfileVar φ| ≤
      (2 * B * (K : ℝ)) / (N : ℝ) := by
    rw [scoreProfileVar_def]; exact abs_riemannSum_sub_setIntegral_Icc_le (by positivity) hg_lip hN
  linarith [abs_sub_le ((∑ r : Fin N, (a N r / (N : ℝ) - bbar) ^ 2) / (N : ℝ))
    ((∑ r : Fin N, g ((r : ℝ) / (N : ℝ))) / (N : ℝ)) (scoreProfileVar φ),
    show ((2 * B + 2 * C + (K : ℝ)) * (2 * C + (K : ℝ))) / (N : ℝ) +
      (2 * B * (K : ℝ)) / (N : ℝ) = D / (N : ℝ) by dsimp [D]; ring]

private lemma tendsto_natCast_div_sub_one_atTop :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - 1)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (N : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_zero] at h0
  have h1 : Tendsto (fun N : ℕ ↦ ((1 : ℝ) - (N : ℝ)⁻¹)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
    h0.inv₀ one_ne_zero
  rw [inv_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hN))
  field_simp [hN0, hN1]

/-- Asymptotic finite-population variance equivalence along diverging sample sizes $m_k \to \infty$
and $n_k \to \infty$ ($N_k := m_k + n_k$):
$\sigma_{m_k, n_k}^2(a_{N_k} / N_k) / ((m_k n_k / N_k)\,\sigma_\varphi^2) \to 1$. -/
theorem tendsto_linearRankVar_div_scoreProfileVar {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hvar : 0 < scoreProfileVar φ) {a : (N : ℕ) → Fin N → ℝ} {C : ℝ}
    (ha : ∀ ⦃N : ℕ⦄, 0 < N → ∀ r : Fin N,
      |a N r / (N : ℝ) - φ ((r : ℝ) / (N : ℝ))| ≤ C / (N : ℝ))
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop) :
    Tendsto
      (fun k ↦
        linearRankVar (m k) (n k) (fun r ↦ a (m k + n k) r / ((m k + n k : ℕ) : ℝ)) /
          (((m k : ℝ) * (n k : ℝ) / ((m k + n k : ℕ) : ℝ)) * scoreProfileVar φ))
      atTop (𝓝 1) := by
  have hN_top : Tendsto (fun k ↦ m k + n k) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ (hm.eventually_ge_atTop B).mono fun k hk ↦
      hk.trans (Nat.le_add_right _ _)
  have hfac1 := tendsto_natCast_div_sub_one_atTop.comp hN_top
  have hfac2 : Tendsto (fun k ↦ ((∑ r : Fin (m k + n k),
        (a (m k + n k) r / ((m k + n k : ℕ) : ℝ) -
          (∑ s : Fin (m k + n k), (a (m k + n k) s / ((m k + n k : ℕ) : ℝ))) /
            ((m k + n k : ℕ) : ℝ)) ^ 2) / ((m k + n k : ℕ) : ℝ)) / scoreProfileVar φ)
      atTop (𝓝 1) := by
    simpa [div_self hvar.ne'] using
      ((tendsto_scoreVar_scoreProfileVar hφ ha).comp hN_top).div_const (scoreProfileVar φ)
  have hprod := hfac1.mul hfac2
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hm.eventually_ge_atTop 1, hn.eventually_ge_atTop 1] with k hmk hnk
  have hm0 : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (((m k + n k : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (((m k + n k : ℕ) : ℝ)) - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast (by omega : 1 < m k + n k)))
  dsimp only [Function.comp]
  rw [linearRankVar_def]; push_cast at hN0 hN1 ⊢; field_simp [hm0, hn0, hN0, hN1, hvar.ne']

end RiemannApproximation

/-! ### 3. Uniform $[0, 1]$ rank-to-coordinate $L^2$ bound and Hájek projection remainder -/

section HajekProjectionRemainder

private lemma sq_sum_eq_sum_sq_add_erase {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = (∑ i ∈ s, f i ^ 2) + ∑ i ∈ s, ∑ j ∈ s.erase i, f i * f j := by
  rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [← Finset.add_sum_erase s _ hi, sq]

private lemma measurable_ite_lt {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ if f a < g a then (1 : ℝ) else 0) := by
  have heq : (fun a ↦ if f a < g a then (1 : ℝ) else 0) = {a | f a < g a}.indicator 1 := by
    ext a; by_cases h : f a < g a <;> simp [h]
  rw [heq]; exact measurable_const.indicator (measurableSet_lt hf hg)

private lemma integral_ite_lt_sub_restrict_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ y, ((if y < x then (1 : ℝ) else 0) - x) ∂volume.restrict (Set.Icc (0 : ℝ) 1)) = 0 := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have := isProbabilityMeasure_volume_restrict_Icc
  have hint : Integrable (fun y : ℝ ↦ if y < x then (1 : ℝ) else 0) μ₁ :=
    Integrable.of_bound (measurable_ite_lt measurable_id measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
  rw [integral_sub hint (integrable_const x)]
  have heq : (fun y : ℝ ↦ if y < x then (1 : ℝ) else 0) = (Set.Iio x).indicator 1 := by
    ext y; by_cases h : y < x <;> simp [h]
  have hinter : Set.Iio x ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) x := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨hyx, hy0, _⟩ ↦ ⟨hy0, hyx⟩, fun ⟨hy0, hyx⟩ ↦ ⟨hyx, hy0, hyx.le.trans hx.2⟩⟩
  rw [heq, integral_indicator_one measurableSet_Iio,
    measureReal_restrict_apply measurableSet_Iio, hinter, Real.volume_real_Ico_of_le hx.1,
    sub_zero, integral_const, probReal_univ, one_smul, sub_self]

/-- Under `ProbabilityTheory.unitCubeMeasure (Fin N)`, almost every tuple lies in $[0, 1]^N$. -/
theorem ae_mem_Icc_unitCubeMeasure (N : ℕ) :
    ∀ᵐ u ∂unitCubeMeasure (Fin N), ∀ i : Fin N, u i ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_volume_restrict_Icc
  rw [ae_all_iff]; intro i; rw [unitCubeMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin N ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) i)
    |>.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)

private lemma ae_injective_unitCubeMeasure (N : ℕ) :
    ∀ᵐ u ∂unitCubeMeasure (Fin N), Function.Injective u := by
  simpa using ae_injective_of_map_absolutelyContinuous
    (μ := unitCubeMeasure (Fin N)) (ξ := id) measurable_id.aemeasurable
    (by simpa using unitCubeMeasure_absolutelyContinuous_volume (Fin N))

private lemma integral_cross_ite_lt_eq_zero {N : ℕ} {i j : Fin N} (hji : j ≠ i) :
    (∫ u, (((if u j < u i then (1 : ℝ) else 0) - u i) * u i) ∂unitCubeMeasure (Fin N)) = 0 := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have := isProbabilityMeasure_volume_restrict_Icc
  let P : Measure (Fin N → ℝ) := unitCubeMeasure (Fin N)
  have hind : iIndepFun (fun (k : Fin N) (u : Fin N → ℝ) ↦ u k) P := by
    dsimp [P]; rw [unitCubeMeasure_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw (k : Fin N) : HasLaw (fun u : Fin N → ℝ ↦ u k) μ₁ P := by
    dsimp [P]; rw [unitCubeMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin N ↦ μ₁) k).hasLaw
  have hpair : HasLaw (fun u : Fin N → ℝ ↦ (u i, u j)) (μ₁.prod μ₁) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hlaw i) (hlaw j)).mp (hind.indepFun hji.symm)
  let F : ℝ × ℝ → ℝ := fun p ↦ ((if p.2 < p.1 then (1 : ℝ) else 0) - p.1) * p.1
  have hF_meas : Measurable F :=
    ((measurable_ite_lt measurable_snd measurable_fst).sub measurable_fst).mul measurable_fst
  have hF_int : Integrable F (μ₁.prod μ₁) := by
    have hae_fst : ∀ᵐ p : ℝ × ℝ ∂μ₁.prod μ₁, p.1 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 2 (hae_fst.mono fun p hp1 ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [F]
    have h1 : |(if p.2 < p.1 then (1 : ℝ) else 0) - p.1| ≤ 1 := by
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hp1.1, hp1.2]
    have h2 : |p.1| ≤ 1 := by rw [abs_le]; exact ⟨by linarith [hp1.1], hp1.2⟩
    rw [abs_mul]; nlinarith [abs_nonneg p.1]
  change (∫ u, F (u i, u j) ∂P) = 0
  rw [← integral_map hpair.aemeasurable hF_meas.aestronglyMeasurable, hpair.map_eq,
    integral_prod F hF_int]
  refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)
  dsimp [F]; rw [integral_mul_const, integral_ite_lt_sub_restrict_Icc hx, zero_mul]

private lemma integral_offdiag_ite_lt_eq_zero {N : ℕ} {i j k : Fin N}
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) :
    (∫ u, (((if u j < u i then (1 : ℝ) else 0) - u i) *
      ((if u k < u i then (1 : ℝ) else 0) - u i)) ∂unitCubeMeasure (Fin N)) = 0 := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have := isProbabilityMeasure_volume_restrict_Icc
  let P : Measure (Fin N → ℝ) := unitCubeMeasure (Fin N)
  have hind : iIndepFun (fun (r : Fin N) (u : Fin N → ℝ) ↦ u r) P := by
    dsimp [P]; rw [unitCubeMeasure_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw (r : Fin N) : HasLaw (fun u : Fin N → ℝ ↦ u r) μ₁ P := by
    dsimp [P]; rw [unitCubeMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin N ↦ μ₁) r).hasLaw
  have hjk : HasLaw (fun u : Fin N → ℝ ↦ (u j, u k)) (μ₁.prod μ₁) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hlaw j) (hlaw k)).mp (hind.indepFun hkj.symm)
  have htriple : HasLaw (fun u : Fin N → ℝ ↦ (u i, (u j, u k))) (μ₁.prod (μ₁.prod μ₁)) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hlaw i) hjk).mp
      (hind.indepFun_prodMk (fun _ ↦ measurable_pi_apply _) j k i hji hki).symm
  let G : ℝ × (ℝ × ℝ) → ℝ := fun p ↦
    ((if p.2.1 < p.1 then (1 : ℝ) else 0) - p.1) * ((if p.2.2 < p.1 then (1 : ℝ) else 0) - p.1)
  have hG_meas : Measurable G :=
    (((measurable_ite_lt (measurable_fst.comp measurable_snd) measurable_fst).sub
      measurable_fst).mul
      ((measurable_ite_lt (measurable_snd.comp measurable_snd) measurable_fst).sub measurable_fst))
  have hG_int : Integrable G (μ₁.prod (μ₁.prod μ₁)) := by
    have hae_fst : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ₁.prod (μ₁.prod μ₁), p.1 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    refine Integrable.of_bound hG_meas.aestronglyMeasurable 2 (hae_fst.mono fun p hp1 ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [G]
    have h1 : |(if p.2.1 < p.1 then (1 : ℝ) else 0) - p.1| ≤ 1 := by
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hp1.1, hp1.2]
    have h2 : |(if p.2.2 < p.1 then (1 : ℝ) else 0) - p.1| ≤ 1 := by
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hp1.1, hp1.2]
    rw [abs_mul]; nlinarith [abs_nonneg ((if p.2.2 < p.1 then (1 : ℝ) else 0) - p.1)]
  change (∫ u, G (u i, (u j, u k)) ∂P) = 0
  rw [← integral_map htriple.aemeasurable hG_meas.aestronglyMeasurable, htriple.map_eq,
    integral_prod G hG_int]
  refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)
  dsimp [G]
  rw [integral_prod_mul (μ := μ₁) (ν := μ₁) (f := fun y ↦ (if y < x then (1 : ℝ) else 0) - x)
    (g := fun z ↦ (if z < x then (1 : ℝ) else 0) - x),
    integral_ite_lt_sub_restrict_Icc hx, zero_mul]

/-- Uniform unit-cube rank-to-coordinate $L^2$ approximation ($0 < N$): for every coordinate
$i \in \mathrm{Fin}\,N$, under $U \sim \mathrm{Unif}([0, 1]^N)$,
$\mathbb{E}\bigl[((\pi_U(i) : \mathbb{R}) / N - U_i)^2\bigr] \le 1 / N$. -/
theorem integral_tupleRank_div_sub_sq_unitCubeMeasure_le {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (∫ u, (((tupleRank u i : ℕ) : ℝ) / (N : ℝ) - u i) ^ 2 ∂unitCubeMeasure (Fin N)) ≤
      1 / (N : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let P : Measure (Fin N → ℝ) := unitCubeMeasure (Fin N)
  let s : Finset (Fin N) := Finset.univ.erase i
  let ξ : Fin N → (Fin N → ℝ) → ℝ := fun j u ↦ (if u j < u i then (1 : ℝ) else 0) - u i
  have hξ_meas (j : Fin N) : Measurable (ξ j) :=
    (measurable_ite_lt (measurable_pi_apply j) (measurable_pi_apply i)).sub (measurable_pi_apply i)
  have hae_box := ae_mem_Icc_unitCubeMeasure N
  have hξ_abs_le (j : Fin N) : ∀ᵐ u ∂P, |ξ j u| ≤ 1 := hae_box.mono fun u hu ↦ by
    dsimp [ξ]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [(hu i).1, (hu i).2]
  have hui_abs_le : ∀ᵐ u ∂P, |u i| ≤ 1 :=
    hae_box.mono fun u hu ↦ by rw [abs_le]; exact ⟨by linarith [(hu i).1], (hu i).2⟩
  have hξ_lp (j : Fin N) : MemLp (ξ j) 2 P :=
    MemLp.of_bound (hξ_meas j).aestronglyMeasurable 1
      ((hξ_abs_le j).mono fun _ h ↦ by rwa [Real.norm_eq_abs])
  have hui_lp : MemLp (fun u : Fin N → ℝ ↦ u i) 2 P :=
    MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable 1
      (hui_abs_le.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
  have hae_id : ∀ᵐ u ∂P, (((tupleRank u i : ℕ) : ℝ) / (N : ℝ) - u i) ^ 2 =
      (((∑ j ∈ s, ξ j u) - u i) ^ 2) / (N : ℝ) ^ 2 := by
    filter_upwards [ae_injective_unitCubeMeasure N] with u hu
    rw [val_tupleRank_of_injective hu i]
    have hcard_eq : (((Finset.univ.filter fun j : Fin N ↦ u j < u i).card : ℕ) : ℝ) =
        ∑ j ∈ s, (if u j < u i then (1 : ℝ) else 0) := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if u j < u i then (1 : ℝ) else 0)
        (Finset.mem_univ i)]; simp [s]
    have hs_card : s.card = N - 1 := by simp [s, Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hsum_ξ : ∑ j ∈ s, ξ j u =
        (∑ j ∈ s, (if u j < u i then (1 : ℝ) else 0)) - ((N - 1 : ℕ) : ℝ) * u i := by
      simp only [ξ, Finset.sum_sub_distrib, Finset.sum_const, hs_card, nsmul_eq_mul]
    change ((((Finset.univ.filter fun j : Fin N ↦ u j < u i).card : ℕ) : ℝ) / (N : ℝ) - u i) ^ 2 = _
    rw [hcard_eq, hsum_ξ, Nat.cast_sub hN, Nat.cast_one]; field_simp [hN0.ne']; ring
  rw [integral_congr_ae hae_id, integral_div,
    show (1 : ℝ) / (N : ℝ) = (N : ℝ) / (N : ℝ) ^ 2 by field_simp [hN0.ne']]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hexpand (u : Fin N → ℝ) : ((∑ j ∈ s, ξ j u) - u i) ^ 2 =
      ((∑ j ∈ s, (ξ j u) ^ 2) + ∑ j ∈ s, ∑ k ∈ s.erase j, ξ j u * ξ k u) -
        2 * (∑ j ∈ s, ξ j u * u i) + (u i) ^ 2 := by
    rw [← sq_sum_eq_sum_sq_add_erase s (fun j ↦ ξ j u), ← Finset.sum_mul]; ring
  simp_rw [hexpand]
  have hint_diag : Integrable (fun u : Fin N → ℝ ↦ ∑ j ∈ s, (ξ j u) ^ 2) P :=
    integrable_finsetSum s fun j _ ↦ (hξ_lp j).integrable_sq
  have hint_off : Integrable (fun u : Fin N → ℝ ↦
      ∑ j ∈ s, ∑ k ∈ s.erase j, ξ j u * ξ k u) P :=
    integrable_finsetSum s fun j _ ↦
      integrable_finsetSum (s.erase j) fun k _ ↦ (hξ_lp j).integrable_mul (hξ_lp k)
  have hint_cross : Integrable (fun u : Fin N → ℝ ↦ 2 * ∑ j ∈ s, ξ j u * u i) P :=
    (integrable_finsetSum s fun j _ ↦ (hξ_lp j).integrable_mul hui_lp).const_mul 2
  have hint_do : Integrable (fun u : Fin N → ℝ ↦
      (∑ j ∈ s, (ξ j u) ^ 2) + ∑ j ∈ s, ∑ k ∈ s.erase j, ξ j u * ξ k u) P :=
    hint_diag.add hint_off
  have hint_doc : Integrable (fun u : Fin N → ℝ ↦
      ((∑ j ∈ s, (ξ j u) ^ 2) + ∑ j ∈ s, ∑ k ∈ s.erase j, ξ j u * ξ k u) -
        2 * ∑ j ∈ s, ξ j u * u i) P := hint_do.sub hint_cross
  have hmul (j k : Fin N) : Integrable (fun u ↦ ξ j u * ξ k u) P :=
    (hξ_lp j).integrable_mul (hξ_lp k)
  have hmul_ui (j : Fin N) : Integrable (fun u ↦ ξ j u * u i) P :=
    (hξ_lp j).integrable_mul hui_lp
  rw [integral_add hint_doc hui_lp.integrable_sq, integral_sub hint_do hint_cross,
    integral_add hint_diag hint_off, integral_const_mul,
    integral_finsetSum s fun j _ ↦ (hξ_lp j).integrable_sq,
    integral_finsetSum s fun j _ ↦ integrable_finsetSum (s.erase j) fun k _ ↦ hmul j k,
    integral_finsetSum s fun j _ ↦ hmul_ui j]
  have hoff_zero : (∑ j ∈ s, ∫ u, (∑ k ∈ s.erase j, ξ j u * ξ k u) ∂P) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [integral_finsetSum (s.erase j) fun k _ ↦ hmul j k]
      exact Finset.sum_eq_zero fun k hk ↦ integral_offdiag_ite_lt_eq_zero
        (Finset.ne_of_mem_erase hj) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk)
  have hcross_zero : (∑ j ∈ s, ∫ u, ξ j u * u i ∂P) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ integral_cross_ite_lt_eq_zero (Finset.ne_of_mem_erase hj)
  rw [hoff_zero, hcross_zero, add_zero, mul_zero, sub_zero]
  have hdiag_le : ∀ j ∈ s, (∫ u, (ξ j u) ^ 2 ∂P) ≤ 1 := fun j _ ↦
    (integral_mono_ae (hξ_lp j).integrable_sq (integrable_const 1)
      ((hξ_abs_le j).mono fun u h ↦ by dsimp only; rw [← sq_abs]; nlinarith [abs_nonneg (ξ j u)]))
      |>.trans_eq (by simp)
  have hui_le : (∫ u, (u i) ^ 2 ∂P) ≤ 1 :=
    (integral_mono_ae hui_lp.integrable_sq (integrable_const 1)
      (hui_abs_le.mono fun u h ↦ by dsimp only; rw [← sq_abs]; nlinarith [abs_nonneg (u i)]))
      |>.trans_eq (by simp)
  exact (add_le_add (Finset.sum_le_sum hdiag_le) hui_le).trans_eq
    (by simp [s, Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hN])

/-- Exchangeable zero-sum weight $L^2$ inequality ($1 < N$): if $D : \Omega \to \mathrm{Fin}\,N \to
\mathbb{R}$ is exchangeable with $D_i \in L^2(P)$ and $\sum_{i=0}^{N-1} c_i = 0$, then
$\int (\sum_i c_i D_i)^2\,dP \le \frac{N}{N - 1} (\sum_i c_i^2) \int D_0^2\,dP$. -/
theorem integral_sum_mul_sq_le_of_isExchangeable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 < N) {D : Ω → Fin N → ℝ} (hD_exch : IsExchangeable D P)
    (hD_lp : ∀ i : Fin N, MemLp (fun ω ↦ D ω i) 2 P) {c : Fin N → ℝ}
    (hc : ∑ i : Fin N, c i = 0) :
    (∫ ω, (∑ i : Fin N, c i * D ω i) ^ 2 ∂P) ≤
      ((N : ℝ) / ((N : ℝ) - 1)) * (∑ i : Fin N, c i ^ 2) *
        ∫ ω, (D ω ⟨0, by omega⟩) ^ 2 ∂P := by
  have hD_meas : AEMeasurable D P := AEMeasurable.of_eval fun i ↦ (hD_lp i).aemeasurable
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, hN⟩
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  let v : ℝ := ∫ ω, (D ω i₀) ^ 2 ∂P
  let γ : ℝ := ∫ ω, D ω i₀ * D ω i₁ ∂P
  have hdiag (i : Fin N) : (∫ ω, (D ω i) ^ 2 ∂P) = v := by
    let σ : Equiv.Perm (Fin N) := Equiv.swap i₀ i
    have hcont : Continuous (fun x : Fin N → ℝ ↦ (x i₀) ^ 2) := (continuous_apply i₀).pow 2
    have hswap : ∀ ω, (D ω (σ i₀)) ^ 2 = (D ω i) ^ 2 := fun _ ↦ by simp [σ]
    simp_rw [← hswap]
    exact (integral_map (aemeasurable_comp_perm hD_meas σ) hcont.aestronglyMeasurable).symm.trans
      ((congrArg (fun m ↦ ∫ x, (x i₀) ^ 2 ∂m) (hD_exch.map_comp_perm σ)).trans
        (integral_map hD_meas hcont.aestronglyMeasurable))
  have hoff {i j : Fin N} (hij : i ≠ j) : (∫ ω, D ω i * D ω j ∂P) = γ := by
    let τ₁ : Equiv.Perm (Fin N) := Equiv.swap i₀ i
    let τ₂ : Equiv.Perm (Fin N) := Equiv.swap i₁ (τ₁ j)
    let σ : Equiv.Perm (Fin N) := τ₁ * τ₂
    have hτ₁_ne : τ₁ j ≠ i₀ := by
      rw [← Equiv.swap_apply_right i₀ i]; exact τ₁.injective.ne hij.symm
    have hσ0 : σ i₀ = i := by
      change τ₁ (τ₂ i₀) = i
      rw [Equiv.swap_apply_of_ne_of_ne hi01 hτ₁_ne.symm, Equiv.swap_apply_left]
    have hσ1 : σ i₁ = j := by
      change τ₁ (τ₂ i₁) = j; rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
    have hcont : Continuous (fun x : Fin N → ℝ ↦ x i₀ * x i₁) :=
      (continuous_apply i₀).mul (continuous_apply i₁)
    simp_rw [show ∀ ω, D ω i * D ω j = D ω (σ i₀) * D ω (σ i₁) from fun _ ↦ by rw [hσ0, hσ1]]
    exact (integral_map (aemeasurable_comp_perm hD_meas σ) hcont.aestronglyMeasurable).symm.trans
      ((congrArg (fun m ↦ ∫ x, x i₀ * x i₁ ∂m) (hD_exch.map_comp_perm σ)).trans
        (integral_map hD_meas hcont.aestronglyMeasurable))
  have hsum_w (w : Fin N → ℝ) : (∫ ω, (∑ i : Fin N, w i * D ω i) ^ 2 ∂P) =
      (∑ i : Fin N, w i ^ 2) * v +
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, w i * w j) * γ := by
    simp_rw [fun ω ↦ sq_sum_eq_sum_sq_add_erase Finset.univ (fun i ↦ w i * D ω i), mul_pow]
    have hp_int (i j : Fin N) : Integrable (fun ω ↦ (w i * D ω i) * (w j * D ω j)) P :=
      (((hD_lp i).integrable_mul (hD_lp j)).const_mul (w i * w j)).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
    rw [integral_add (integrable_finsetSum _ fun i _ ↦ ((hD_lp i).integrable_sq).const_mul _)
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hp_int i j),
      integral_finsetSum _ fun i _ ↦ ((hD_lp i).integrable_sq).const_mul _,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hp_int i j]
    simp_rw [integral_const_mul, hdiag, ← Finset.sum_mul]
    congr 1
    have hinner (i : Fin N) :
        (∫ ω, (∑ j ∈ Finset.univ.erase i, (w i * D ω i) * (w j * D ω j)) ∂P) =
          (∑ j ∈ Finset.univ.erase i, w i * w j) * γ := by
      rw [integral_finsetSum _ fun j _ ↦ hp_int i j]
      have hp : ∀ j ∈ Finset.univ.erase i,
          (∫ ω, (w i * D ω i) * (w j * D ω j) ∂P) = (w i * w j) * γ := fun j hj ↦ by
        rw [show (fun ω ↦ (w i * D ω i) * (w j * D ω j)) =
            fun ω ↦ (w i * w j) * (D ω i * D ω j) by ext; ring,
          integral_const_mul, hoff (Finset.ne_of_mem_erase hj).symm]
      rw [Finset.sum_congr rfl hp, ← Finset.sum_mul]
    simp_rw [hinner, ← Finset.sum_mul]
  have hnonneg_sum : 0 ≤ (N : ℝ) * v + (N : ℝ) * ((N : ℝ) - 1) * γ := by
    have hpos_int : 0 ≤ ∫ ω, (∑ i : Fin N, (1 : ℝ) * D ω i) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [hsum_w (fun _ ↦ 1)] at hpos_int
    have hc1 : (∑ _i : Fin N, (1 : ℝ) ^ 2) = (N : ℝ) := by simp
    have hc2 : (∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) * 1) =
        (N : ℝ) * ((N : ℝ) - 1) := by
      have hcard (i : Fin N) :
          (∑ _j ∈ Finset.univ.erase i, (1 : ℝ) * 1) = (N : ℝ) - 1 := by
        simp only [mul_one, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      simp_rw [hcard]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rwa [hc1, hc2] at hpos_int
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hv_nn : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  have hvγ_le : v - γ ≤ ((N : ℝ) / ((N : ℝ) - 1)) * v := by
    have hdiv : 0 ≤ v + ((N : ℝ) - 1) * γ := by
      nlinarith [(by positivity : (0 : ℝ) < (N : ℝ))]
    rw [div_mul_eq_mul_div, le_div_iff₀ hN1_pos]; nlinarith
  have hoff_c : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, c i * c j = -(∑ i : Fin N, c i ^ 2) := by
    have hsq := sq_sum_eq_sum_sq_add_erase Finset.univ c
    rw [hc, zero_pow two_ne_zero] at hsq; linarith
  rw [hsum_w c, hoff_c, show (∑ i : Fin N, c i ^ 2) * v + -(∑ i : Fin N, c i ^ 2) * γ =
    (v - γ) * (∑ i : Fin N, c i ^ 2) by ring]
  exact (mul_le_mul_of_nonneg_right hvγ_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
    (by ring)

/-- Centered two-sample contrast weights $c_{m,n}(i)$, equal to $n / (m + n)$ on the first $m$
coordinates and $-m / (m + n)$ on the remaining $n$ coordinates. -/
noncomputable def twoSampleWeight (m n : ℕ) (i : Fin (m + n)) : ℝ :=
  if i.val < m then (n : ℝ) / ((m + n : ℕ) : ℝ) else -(m : ℝ) / ((m + n : ℕ) : ℝ)

/-- Definitional expansion of `ProbabilityTheory.twoSampleWeight`. -/
theorem twoSampleWeight_def (m n : ℕ) (i : Fin (m + n)) :
    twoSampleWeight m n i =
      if i.val < m then (n : ℝ) / ((m + n : ℕ) : ℝ) else -(m : ℝ) / ((m + n : ℕ) : ℝ) := rfl

@[simp, grind =] theorem twoSampleWeight_castAdd (m n : ℕ) (i : Fin m) :
    twoSampleWeight m n (Fin.castAdd n i) = (n : ℝ) / ((m + n : ℕ) : ℝ) := by
  simp [twoSampleWeight_def, i.2]

@[simp, grind =] theorem twoSampleWeight_natAdd (m n : ℕ) (j : Fin n) :
    twoSampleWeight m n (Fin.natAdd m j) = -(m : ℝ) / ((m + n : ℕ) : ℝ) := by
  simp [twoSampleWeight_def]

@[simp] theorem sum_twoSampleWeight (m n : ℕ) :
    (∑ i : Fin (m + n), twoSampleWeight m n i) = 0 := by
  rw [Fin.sum_univ_add]
  simp only [twoSampleWeight_castAdd, twoSampleWeight_natAdd, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

@[simp] theorem sum_twoSampleWeight_sq (m n : ℕ) :
    (∑ i : Fin (m + n), twoSampleWeight m n i ^ 2) =
      (m : ℝ) * (n : ℝ) / ((m + n : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos (m + n) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0; simp
  · have hN0 : (((m + n : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [Fin.sum_univ_add]
    simp only [twoSampleWeight_castAdd, twoSampleWeight_natAdd, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast at hN0 ⊢; field_simp [hN0]; ring

/-- The centered two-sample Hájek $L^2$-projection
$\widehat{S}_{m,n}(u; \varphi) = \sum_{i=0}^{m+n-1} c_{m,n}(i)\,(\varphi(u_i) - \bar{\varphi})$. -/
noncomputable def hajekProjection (m n : ℕ) (φ : ℝ → ℝ) (u : Fin (m + n) → ℝ) : ℝ :=
  ∑ i : Fin (m + n), twoSampleWeight m n i * (φ (u i) - scoreProfileMean φ)

/-- Definitional expansion of `ProbabilityTheory.hajekProjection`. -/
theorem hajekProjection_def (m n : ℕ) (φ : ℝ → ℝ) (u : Fin (m + n) → ℝ) :
    hajekProjection m n φ u =
      ∑ i : Fin (m + n), twoSampleWeight m n i * (φ (u i) - scoreProfileMean φ) := rfl

@[simp, grind =] theorem hajekProjection_zero_left (n : ℕ) (φ : ℝ → ℝ) (u : Fin (0 + n) → ℝ) :
    hajekProjection 0 n φ u = 0 := by simp [hajekProjection_def, twoSampleWeight_def]

@[simp] theorem hajekProjection_const (m n : ℕ) (c : ℝ) (u : Fin (m + n) → ℝ) :
    hajekProjection m n (fun _ ↦ c) u = 0 := by simp [hajekProjection_def]

/-- Borel measurability of `ProbabilityTheory.hajekProjection m n φ` for measurable $\varphi$. -/
@[fun_prop] theorem measurable_hajekProjection (m n : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (hajekProjection m n φ) := by
  rw [funext (hajekProjection_def m n φ)]
  exact Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul ((hφ.comp (measurable_pi_apply i)).sub measurable_const)

/-- Exact zero-sum cancellation identity ($0 < m + n$):
$(T_{m,n}(u; b) - \mu_m(b)) - \widehat{S}_{m,n}(u; \varphi) = \sum_i c_{m,n}(i)\,(b(\pi_u(i)) -
\varphi(u_i))$. -/
theorem twoSampleRankStat_sub_linearRankMean_sub_hajekProjection {m n : ℕ} (hmn : 0 < m + n)
    (b : Fin (m + n) → ℝ) (φ : ℝ → ℝ) (u : Fin (m + n) → ℝ) :
    (twoSampleRankStat m n b u - linearRankMean m b) - hajekProjection m n φ u =
      ∑ i : Fin (m + n), twoSampleWeight m n i * (b (tupleRank u i) - φ (u i)) := by
  rw [twoSampleRankStat_sub_linearRankMean hmn b u, hajekProjection_def]
  simp_rw [show ∀ i : Fin (m + n),
    (if i.val < m then (n : ℝ) / (m + n : ℝ) else -(m : ℝ) / (m + n : ℝ)) =
      twoSampleWeight m n i from fun i ↦ by rw [twoSampleWeight_def, Nat.cast_add],
    ← Finset.sum_sub_distrib,
    show ∀ i : Fin (m + n),
      twoSampleWeight m n i * (b (tupleRank u i) - (∑ s : Fin (m + n), b s) / (m + n : ℝ)) -
        twoSampleWeight m n i * (φ (u i) - scoreProfileMean φ) =
      twoSampleWeight m n i * (b (tupleRank u i) - φ (u i)) -
        twoSampleWeight m n i * ((∑ s : Fin (m + n), b s) / (m + n : ℝ) - scoreProfileMean φ)
      from fun _ ↦ by ring,
    Finset.sum_sub_distrib, ← Finset.sum_mul, sum_twoSampleWeight, zero_mul, sub_zero]

private lemma isExchangeable_score_diff_unitCubeMeasure (N : ℕ) (b : Fin N → ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    IsExchangeable (fun (u : Fin N → ℝ) (i : Fin N) ↦ b (tupleRank u i) - φ (u i))
      (unitCubeMeasure (Fin N)) := by
  let D : (Fin N → ℝ) → Fin N → ℝ := fun u i ↦ b (tupleRank u i) - φ (u i)
  have hD_meas : Measurable D := Measurable.of_eval fun i ↦
    ((measurable_of_countable fun ρ : Equiv.Perm (Fin N) ↦ b (ρ i)).comp measurable_tupleRank).sub
      (hφ.comp (measurable_pi_apply i))
  rw [isExchangeable_iff]; intro σ
  have hae : (fun (u : Fin N → ℝ) (j : Fin N) ↦ D u (σ j)) =ᵐ[unitCubeMeasure (Fin N)]
      (D ∘ fun u j ↦ u (σ j)) := (ae_injective_unitCubeMeasure N).mono fun u hu ↦ by
    ext j; change b (tupleRank u (σ j)) - φ (u (σ j)) = b (tupleRank (u ∘ σ) j) - φ (u (σ j))
    rw [tupleRank_comp_perm_apply_of_injective hu σ j]
  have hperm : Measure.map (fun (u : Fin N → ℝ) j ↦ u (σ j)) (unitCubeMeasure (Fin N)) =
      unitCubeMeasure (Fin N) := by
    simpa [Measure.map_id] using (isExchangeable_id_unitCubeMeasure (Fin N)).map_comp_perm σ
  rw [Measure.map_congr hae,
    ← Measure.map_map hD_meas (Measurable.of_eval fun j ↦ measurable_pi_apply (σ j)),
    hperm]

/-- Quantitative $L^2$ Hájek projection remainder bound on $[0, 1]^{m+n}$ ($1 < m + n$):
for $b_N(r) = a_N(r) / N$ ($N = m + n$),
$\mathbb{E}[(S_N - \widehat{S}_N)^2] \le \frac{m n}{N - 1}(2 C^2 / N^2 + 2 K^2 / N)$. -/
theorem integral_sub_hajekProjection_sq_unitCubeMeasure_le {m n : ℕ} (hmn : 1 < m + n)
    {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) {a : (N : ℕ) → Fin N → ℝ} {C : ℝ}
    (ha : ∀ ⦃N : ℕ⦄, 0 < N → ∀ r : Fin N,
      |a N r / (N : ℝ) - φ ((r : ℝ) / (N : ℝ))| ≤ C / (N : ℝ)) :
    (∫ u,
        ((twoSampleRankStat m n (fun r ↦ a (m + n) r / ((m + n : ℕ) : ℝ)) u -
            linearRankMean m (fun r ↦ a (m + n) r / ((m + n : ℕ) : ℝ))) -
          hajekProjection m n φ u) ^ 2 ∂unitCubeMeasure (Fin (m + n))) ≤
      ((m : ℝ) * (n : ℝ) / (((m + n : ℕ) : ℝ) - 1)) *
        (2 * C ^ 2 / ((m + n : ℕ) : ℝ) ^ 2 + 2 * (K : ℝ) ^ 2 / ((m + n : ℕ) : ℝ)) := by
  simp_rw [twoSampleRankStat_sub_linearRankMean_sub_hajekProjection (zero_lt_one.trans hmn)]
  set N : ℕ := m + n
  have hN_pos : 0 < N := zero_lt_one.trans hmn
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hmn
    linarith
  let b : Fin N → ℝ := fun r ↦ a N r / (N : ℝ)
  let D : (Fin N → ℝ) → Fin N → ℝ := fun u i ↦ b (tupleRank u i) - φ (u i)
  have hD_lp (i : Fin N) : MemLp (fun u ↦ D u i) 2 (unitCubeMeasure (Fin N)) := by
    have hD_meas : Measurable (fun u : Fin N → ℝ ↦ D u i) :=
      ((measurable_of_countable fun ρ : Equiv.Perm (Fin N) ↦ b (ρ i)).comp measurable_tupleRank).sub
        (hφ.continuous.measurable.comp (measurable_pi_apply i))
    refine MemLp.of_bound hD_meas.aestronglyMeasurable ((∑ r : Fin N, |b r|) + |φ 0| + (K : ℝ))
      ((ae_mem_Icc_unitCubeMeasure N).mono fun u hu ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [D]
    have hb_le :=
      Finset.single_le_sum (fun r _ ↦ abs_nonneg (b r)) (Finset.mem_univ (tupleRank u i))
    have h0 : |φ (u i) - φ 0| ≤ (K : ℝ) * |u i - 0| := by
      simpa only [Real.dist_eq] using hφ.dist_le_mul (u i) 0
    have hu1 : |u i - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg (hu i).1]; exact (hu i).2
    have htri : |φ (u i)| ≤ |φ (u i) - φ 0| + |φ 0| := by
      have h := abs_add_le (φ (u i) - φ 0) (φ 0)
      rwa [sub_add_cancel] at h
    have hd : |D u i| ≤ |b (tupleRank u i)| + |φ (u i)| := by
      dsimp [D]; simpa only [Real.norm_eq_abs] using norm_sub_le (b (tupleRank u i)) (φ (u i))
    linarith [mul_le_mul_of_nonneg_left hu1 K.coe_nonneg]
  have hexch_bound := integral_sum_mul_sq_le_of_isExchangeable hmn
    (isExchangeable_score_diff_unitCubeMeasure N b hφ.continuous.measurable)
    hD_lp (sum_twoSampleWeight m n)
  rw [sum_twoSampleWeight_sq,
    show ((N : ℝ) / ((N : ℝ) - 1)) * ((m : ℝ) * (n : ℝ) / (N : ℝ)) =
      (m : ℝ) * (n : ℝ) / ((N : ℝ) - 1) by field_simp [hN0.ne', hN1.ne']] at hexch_bound
  refine hexch_bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let i₀ : Fin N := ⟨0, hN_pos⟩
  have hpt_sq (u : Fin N → ℝ) : (D u i₀) ^ 2 ≤ 2 * (C / (N : ℝ)) ^ 2 +
      2 * (K : ℝ) ^ 2 * (((tupleRank u i₀ : ℕ) : ℝ) / (N : ℝ) - u i₀) ^ 2 := by
    have h1 : |D u i₀| ≤ C / (N : ℝ) +
        (K : ℝ) * |((tupleRank u i₀ : ℕ) : ℝ) / (N : ℝ) - u i₀| :=
      (abs_sub_le (b (tupleRank u i₀)) (φ (((tupleRank u i₀ : ℕ) : ℝ) / (N : ℝ))) (φ (u i₀))).trans
        (add_le_add (ha hN_pos (tupleRank u i₀))
          (by simpa only [Real.dist_eq] using
            hφ.dist_le_mul (((tupleRank u i₀ : ℕ) : ℝ) / (N : ℝ)) (u i₀)))
    have hsq1 : (D u i₀) ^ 2 ≤
        (C / (N : ℝ) + (K : ℝ) * |((tupleRank u i₀ : ℕ) : ℝ) / (N : ℝ) - u i₀|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine hsq1.trans ?_
    have h2xy (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    exact (h2xy _ _).trans_eq (by rw [mul_pow, sq_abs]; ring)
  have hrank_meas : Measurable (fun u : Fin N → ℝ ↦
      ((tupleRank u i₀ : ℕ) : ℝ) / (N : ℝ) - u i₀) :=
    (((measurable_of_countable fun ρ : Equiv.Perm (Fin N) ↦ ((ρ i₀ : ℕ) : ℝ)).comp
      measurable_tupleRank).div_const _).sub (measurable_pi_apply i₀)
  have hrank_int : Integrable (fun u : Fin N → ℝ ↦
      (((tupleRank u i₀ : ℕ) : ℝ) / (N : ℝ) - u i₀) ^ 2) (unitCubeMeasure (Fin N)) := by
    refine Integrable.of_bound (hrank_meas.pow_const 2).aestronglyMeasurable 4
      ((ae_mem_Icc_unitCubeMeasure N).mono fun u hu ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hr1 : 0 ≤ ((tupleRank u i₀ : ℕ) : ℝ) / (N : ℝ) := by positivity
    have hr2 : ((tupleRank u i₀ : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hN0).mpr (by exact_mod_cast (tupleRank u i₀).2.le)
    nlinarith [(hu i₀).1, (hu i₀).2]
  have hint_rhs : Integrable (fun u : Fin N → ℝ ↦
      2 * (C / (N : ℝ)) ^ 2 +
        2 * (K : ℝ) ^ 2 * (((tupleRank u i₀ : ℕ) : ℝ) / (N : ℝ) - u i₀) ^ 2)
      (unitCubeMeasure (Fin N)) := (integrable_const _).add (hrank_int.const_mul _)
  refine (integral_mono (hD_lp i₀).integrable_sq hint_rhs hpt_sq).trans ?_
  rw [integral_add (integrable_const _) (hrank_int.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (integral_tupleRank_div_sub_sq_unitCubeMeasure_le hN_pos i₀) (by positivity))).trans_eq
    (by ring)

/-- Standardized $L^2$ Hájek projection error vanishes along diverging sample sizes
$m_k \to \infty$ and $n_k \to \infty$ whenever $\sigma_\varphi^2 > 0$. -/
theorem tendsto_integral_sub_hajekProjection_div_sq {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (hvar : 0 < scoreProfileVar φ) {a : (N : ℕ) → Fin N → ℝ} {C : ℝ}
    (ha : ∀ ⦃N : ℕ⦄, 0 < N → ∀ r : Fin N,
      |a N r / (N : ℝ) - φ ((r : ℝ) / (N : ℝ))| ≤ C / (N : ℝ))
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop) :
    Tendsto
      (fun k ↦
        ∫ u,
          (((twoSampleRankStat (m k) (n k)
                (fun r ↦ a (m k + n k) r / ((m k + n k : ℕ) : ℝ)) u -
              linearRankMean (m k) (fun r ↦ a (m k + n k) r / ((m k + n k : ℕ) : ℝ))) -
            hajekProjection (m k) (n k) φ u) /
            √(((m k : ℝ) * (n k : ℝ) / ((m k + n k : ℕ) : ℝ)) * scoreProfileVar φ)) ^ 2
          ∂unitCubeMeasure (Fin (m k + n k)))
      atTop (𝓝 0) := by
  have hN_top : Tendsto (fun k ↦ m k + n k) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ (hm.eventually_ge_atTop B).mono fun k hk ↦
      hk.trans (Nat.le_add_right _ _)
  have hinv : Tendsto (fun k ↦ (((m k + n k : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN_top)
  have hrem : Tendsto (fun k ↦
      (((m k + n k : ℕ) : ℝ) / (((m k + n k : ℕ) : ℝ) - 1) / scoreProfileVar φ) *
        (2 * C ^ 2 * (((m k + n k : ℕ) : ℝ))⁻¹ ^ 2 +
          2 * (K : ℝ) ^ 2 * (((m k + n k : ℕ) : ℝ))⁻¹)) atTop (𝓝 0) := by
    have h1 := (tendsto_natCast_div_sub_one_atTop.comp hN_top).div_const (scoreProfileVar φ)
    have h2 : Tendsto (fun k ↦ 2 * C ^ 2 * (((m k + n k : ℕ) : ℝ))⁻¹ ^ 2 +
        2 * (K : ℝ) ^ 2 * (((m k + n k : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using ((hinv.pow 2).const_mul (2 * C ^ 2)).add (hinv.const_mul (2 * (K : ℝ) ^ 2))
    simpa using h1.mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrem
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [hm.eventually_ge_atTop 1, hn.eventually_ge_atTop 1] with k hmk hnk
  have hmn : 1 < m k + n k := by omega
  have hm0 : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr hmk
  have hn0 : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk
  have hN0 : (0 : ℝ) < ((m k + n k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (0 : ℝ) < ((m k + n k : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) < ((m k + n k : ℕ) : ℝ) := by exact_mod_cast hmn
    linarith
  have hden_pos : 0 < ((m k : ℝ) * (n k : ℝ) / ((m k + n k : ℕ) : ℝ)) * scoreProfileVar φ :=
    by positivity
  simp_rw [div_pow, Real.sq_sqrt hden_pos.le]; rw [integral_div]
  refine (div_le_iff₀ hden_pos).mpr <|
    (integral_sub_hajekProjection_sq_unitCubeMeasure_le hmn hφ ha).trans_eq ?_
  field_simp [hm0.ne', hn0.ne', hN0.ne', hN1.ne', hvar.ne']

end HajekProjectionRemainder

end ProbabilityTheory
