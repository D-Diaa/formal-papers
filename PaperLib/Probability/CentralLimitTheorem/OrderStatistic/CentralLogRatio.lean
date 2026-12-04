module

public import PaperLib.Probability.CentralLimitTheorem.OrderStatistic.CentralSmirnov
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Consistency and Asymptotic Normality of Logarithmic Order-Statistic Ratios

This module establishes consistency in probability and asymptotic normality for logarithmic ratios
`Real.log (X_{(k₂ m, n m)} / X_{(k₁ m, n m)})` of central order statistics of independent
identically distributed positive random variables, derived from Smirnov's central order-statistic
limit theorems (`PaperLib.Probability.CentralLimitTheorem.OrderStatistic.CentralSmirnov`) via the
scalar-codomain multivariate Fréchet delta method:

1. **Consistency in probability (`tendsto_measureReal_abs_log_div_seqOrderStatistic_gt`)**:
   under `μ (Set.Ioi 0) = 1`, positive CDF derivatives at `μ.quantile p₁` and `μ.quantile p₂`
   (`0 < p₁ < p₂ < 1`), and `kᵢ m / n m → pᵢ`, `Real.log (X_{(k₂ m, n m)} / X_{(k₁ m, n m)})`
   converges in probability to `Real.log (μ.quantile p₂ / μ.quantile p₁)`.
2. **Asymptotic normality (`tendstoInDistribution_log_div_seqOrderStatistic`)**:
   under the central rate conditions `√(n m) * (kᵢ m / n m - pᵢ) → μᵢ` (`i = 1, 2`), setting
   `aᵢ := μ.quantile pᵢ * cᵢ`, the normalized logarithmic ratio converges in distribution to
   `gaussianReal (μ₂ / a₂ - μ₁ / a₁) v` with variance
   `v = p₁ * (1 - p₁) / a₁ ^ 2 - 2 * p₁ * (1 - p₂) / (a₁ * a₂) + p₂ * (1 - p₂) / a₂ ^ 2`.
3. **Active non-vacuity check**: an internal `example` instantiates all hypotheses jointly on
   `expMeasure 1` at the sample quartiles (`p₁ = 1 / 4`, `p₂ = 3 / 4`).

## Main declarations

* `PaperLib.ProbabilityTheory.tendsto_measureReal_abs_log_div_seqOrderStatistic_gt`
* `PaperLib.ProbabilityTheory.tendstoInDistribution_log_div_seqOrderStatistic`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

private def logRatioCovMatrix (p₁ p₂ c₁ c₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![p₁ * (1 - p₁) / c₁ ^ 2, p₁ * (1 - p₂) / (c₁ * c₂)],
    ![p₁ * (1 - p₂) / (c₁ * c₂), p₂ * (1 - p₂) / c₂ ^ 2]]

private lemma posSemidef_logRatioCovMatrix {p₁ p₂ c₁ c₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    (hp₂ : p₂ < 1) : (logRatioCovMatrix p₁ p₂ c₁ c₂).PosSemidef := by
  let S₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![p₁, p₂ - p₁, 1 - p₂]
  let J : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of ![![(1 - p₁) / c₁, -p₁ / c₁, -p₁ / c₁], ![(1 - p₂) / c₂, (1 - p₂) / c₂, -p₂ / c₂]]
  have hS₃ : S₃.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> simp <;> linarith
  have hcov : J * S₃ * J.transpose = logRatioCovMatrix p₁ p₂ c₁ c₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, S₃, logRatioCovMatrix, Matrix.mul_apply, Matrix.vecMul_diagonal,
        Fin.sum_univ_three, div_eq_mul_inv] <;> ring
  exact hcov ▸ posSemidef_mul_mul_transpose hS₃ J

private lemma tendstoInDistribution_smul_sub_gaussianReal_of_mean_helper
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)] {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {Y : (m : ℕ) → Ω m → EuclideanSpace ℝ ι} (hY_aem : ∀ m, AEMeasurable (Y m) (P m))
    {θ m_in : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hY : TendstoInDistribution (fun m ω ↦ √(n m : ℝ) • (Y m ω - θ)) atTop
      (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P (multivariateGaussian m_in S))
    {g : EuclideanSpace ℝ ι → ℝ} (hg_meas : Measurable g)
    {grad : EuclideanSpace ℝ ι} (hg : HasFDerivAt g (innerSL ℝ grad) θ) :
    TendstoInDistribution (fun m ω ↦ √(n m : ℝ) * (g (Y m ω) - g θ)) atTop
      (id : ℝ → ℝ) P
      (gaussianReal (innerSL ℝ grad m_in)
        (NNReal.mk (grad.ofLp ⬝ᵥ S.mulVec grad.ofLp) (hS.dotProduct_mulVec_nonneg grad.ofLp))) := by
  have hsqrt : Tendsto (fun m ↦ √(n m : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp hn) |>.congr fun m ↦ (Real.sqrt_eq_rpow _).symm
  have hdelta := hY.smul_sub_of_hasFDerivAt hsqrt
    (fun m ↦ hg_meas.comp_aemeasurable (hY_aem m)) hg
  have hZ_proj : HasLaw (fun z : EuclideanSpace ℝ ι ↦ innerSL ℝ grad z)
      (gaussianReal (innerSL ℝ grad m_in)
        (NNReal.mk (grad.ofLp ⬝ᵥ S.mulVec grad.ofLp) (hS.dotProduct_mulVec_nonneg grad.ofLp)))
      (multivariateGaussian m_in S) := by
    have h := hasLaw_inner_right_multivariateGaussian hS
      (HasLaw.id (μ := multivariateGaussian m_in S)) grad
    have hcomm : (fun z : EuclideanSpace ℝ ι ↦ innerSL ℝ grad z) = fun z ↦ ⟪z, grad⟫ := by
      ext z; exact real_inner_comm z grad
    have hmean_comm : innerSL ℝ grad m_in = ⟪m_in, grad⟫ := real_inner_comm m_in grad
    rwa [hcomm, hmean_comm]
  have ht := hdelta.tendsto
  have hpm : (⟨(multivariateGaussian m_in S).map (fun z : EuclideanSpace ℝ ι ↦ innerSL ℝ grad z),
      inferInstance⟩ : ProbabilityMeasure ℝ) =
    ⟨Measure.map id (gaussianReal (innerSL ℝ grad m_in)
      (NNReal.mk (grad.ofLp ⬝ᵥ S.mulVec grad.ofLp) (hS.dotProduct_mulVec_nonneg grad.ofLp))),
      inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hZ_proj.map_eq.trans Measure.map_id.symm)
  simp only [id_eq] at ht
  rw [hpm] at ht
  exact ⟨fun m ↦ aemeasurable_const.mul
    ((hg_meas.comp_aemeasurable (hY_aem m)).sub_const _), aemeasurable_id, ht⟩

/-- **Consistency in probability of logarithmic order-statistic ratios**: if `μ (Set.Ioi 0) = 1`
and `cdf μ` is differentiable at `μ.quantile p₁` and `μ.quantile p₂` (`0 < p₁ < p₂ < 1`) with
derivatives `c₁ > 0` and `c₂ > 0`, then for every `ε > 0`,
`(P m).real {ω | ε < |log (X_{(k₂ m, n m)} / X_{(k₁ m, n m)}) -`
`log (μ.quantile p₂ / μ.quantile p₁)|}` converges to `0` as `m → ∞`. -/
theorem tendsto_measureReal_abs_log_div_seqOrderStatistic_gt
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Ioi 0) = 1)
    {X : (m : ℕ) → ℕ → Ω m → ℝ}
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_law : ∀ m j, HasLaw (X m j) μ (P m))
    {p₁ p₂ c₁ c₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hderiv₁ : HasDerivAt (cdf μ) c₁ (μ.quantile p₁))
    (hderiv₂ : HasDerivAt (cdf μ) c₂ (μ.quantile p₂))
    {n k₁ k₂ : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hk₁ : ∀ m, 1 ≤ k₁ m) (hk₁₂ : ∀ m, k₁ m < k₂ m) (hk₂ : ∀ m, k₂ m ≤ n m)
    (hlim₁ : Tendsto (fun m ↦ (k₁ m : ℝ) / (n m : ℝ)) atTop (𝓝 p₁))
    (hlim₂ : Tendsto (fun m ↦ (k₂ m : ℝ) / (n m : ℝ)) atTop (𝓝 p₂))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real
      {ω | ε < |Real.log (seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₂ m) /
          seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₁ m)) -
        Real.log (μ.quantile p₂ / μ.quantile p₁)|})
      atTop (𝓝 0) := by
  have (m : ℕ) : IsProbabilityMeasure (P m) := (hX_law m 0).isProbabilityMeasure
  have hq₁ : 0 < μ.quantile p₁ :=
    PaperLib.MeasureTheory.Measure.quantile_pos_of_measure_Ioi_eq_one μ hμ ⟨hp₁, hp₁₂.trans hp₂⟩
  have hq₂ : 0 < μ.quantile p₂ :=
    PaperLib.MeasureTheory.Measure.quantile_pos_of_measure_Ioi_eq_one μ hμ ⟨hp₁.trans hp₁₂, hp₂⟩
  have hcont₁ : ContinuousAt μ.quantile p₁ :=
    PaperLib.MeasureTheory.Measure.continuousAt_quantile_of_hasDerivAt μ
      ⟨hp₁, hp₁₂.trans hp₂⟩ hc₁ hderiv₁
  have hcont₂ : ContinuousAt μ.quantile p₂ :=
    PaperLib.MeasureTheory.Measure.continuousAt_quantile_of_hasDerivAt μ
      ⟨hp₁.trans hp₁₂, hp₂⟩ hc₂ hderiv₂
  have hdiv_cont : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 / q.1) (μ.quantile p₁, μ.quantile p₂) :=
    continuousAt_snd.div continuousAt_fst hq₁.ne'
  have hlog_cont : ContinuousAt (fun q : ℝ × ℝ ↦ Real.log (q.2 / q.1))
      (μ.quantile p₁, μ.quantile p₂) :=
    ContinuousAt.comp (g := Real.log) (f := fun q : ℝ × ℝ ↦ q.2 / q.1)
      (Real.continuousAt_log (div_pos hq₂ hq₁).ne') hdiv_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hlog_cont ε hε)
  have hp₁_prob := tendsto_measureReal_abs_sub_gt_seqOrderStatistic hX_indep hX_law
    hn hk₁ (fun m ↦ (hk₁₂ m).le.trans (hk₂ m)) hlim₁ hcont₁ (half_pos hδ_pos)
  have hp₂_prob := tendsto_measureReal_abs_sub_gt_seqOrderStatistic hX_indep hX_law
    hn (fun m ↦ (hk₁ m).trans (hk₁₂ m).le) hk₂ hlim₂ hcont₂ (half_pos hδ_pos)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_)
    (by simpa using hp₁_prob.add hp₂_prob)
  have hsub :
      {ω : Ω m | ε < |Real.log (seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₂ m) /
          seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₁ m)) -
        Real.log (μ.quantile p₂ / μ.quantile p₁)|} ⊆
      {ω : Ω m | δ / 2 < |seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₁ m) - μ.quantile p₁|} ∪
      {ω : Ω m | δ / 2 < |seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₂ m) - μ.quantile p₂|} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hnot
    have hdist : dist (seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₁ m),
        seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₂ m)) (μ.quantile p₁, μ.quantile p₂) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (hnot.1.trans_lt (half_lt_self hδ_pos)) (hnot.2.trans_lt (half_lt_self hδ_pos))
    have hlt := hδ hdist
    rw [Real.dist_eq] at hlt
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Smirnov's central log-ratio order-statistic CLT**: for a probability law `μ` supported on
`(0, ∞)` (`μ (Set.Ioi 0) = 1`) whose CDF is differentiable at `μ.quantile p₁` and `μ.quantile p₂`
(`0 < p₁ < p₂ < 1`) with derivatives `c₁ > 0` and `c₂ > 0`, setting `aᵢ := μ.quantile pᵢ * cᵢ`,
the normalized logarithmic ratio
`√(n m) * (Real.log (X_{(k₂ m, n m)} / X_{(k₁ m, n m)}) - Real.log (μ.quantile p₂ / μ.quantile p₁))`
converges in distribution to `gaussianReal (μ₂ / a₂ - μ₁ / a₁) v` with
`v = p₁ * (1 - p₁) / a₁ ^ 2 - 2 * p₁ * (1 - p₂) / (a₁ * a₂) + p₂ * (1 - p₂) / a₂ ^ 2`. -/
theorem tendstoInDistribution_log_div_seqOrderStatistic
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Ioi 0) = 1)
    {X : (m : ℕ) → ℕ → Ω m → ℝ}
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_law : ∀ m j, HasLaw (X m j) μ (P m))
    {p₁ p₂ μ₁ μ₂ c₁ c₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hderiv₁ : HasDerivAt (cdf μ) c₁ (μ.quantile p₁))
    (hderiv₂ : HasDerivAt (cdf μ) c₂ (μ.quantile p₂))
    {n k₁ k₂ : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hk₁ : ∀ m, 1 ≤ k₁ m) (hk₁₂ : ∀ m, k₁ m < k₂ m) (hk₂ : ∀ m, k₂ m ≤ n m)
    (hlim₁ : Tendsto (fun m ↦ √(n m : ℝ) * ((k₁ m : ℝ) / (n m : ℝ) - p₁)) atTop (𝓝 μ₁))
    (hlim₂ : Tendsto (fun m ↦ √(n m : ℝ) * ((k₂ m : ℝ) / (n m : ℝ) - p₂)) atTop (𝓝 μ₂))
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal
      (μ₂ / (μ.quantile p₂ * c₂) - μ₁ / (μ.quantile p₁ * c₁))
      (NNReal.mk (p₁ * (1 - p₁) / (μ.quantile p₁ * c₁) ^ 2 -
        2 * p₁ * (1 - p₂) / (μ.quantile p₁ * c₁ * (μ.quantile p₂ * c₂)) +
        p₂ * (1 - p₂) / (μ.quantile p₂ * c₂) ^ 2) (by
        have hq₁ :=
          PaperLib.MeasureTheory.Measure.quantile_pos_of_measure_Ioi_eq_one μ hμ
            ⟨hp₁, hp₁₂.trans hp₂⟩
        have hq₂ :=
          PaperLib.MeasureTheory.Measure.quantile_pos_of_measure_Ioi_eq_one μ hμ
            ⟨hp₁.trans hp₁₂, hp₂⟩
        have ha₁ : 0 < μ.quantile p₁ * c₁ := mul_pos hq₁ hc₁
        have ha₂ : 0 < μ.quantile p₂ * c₂ := mul_pos hq₂ hc₂
        have h1 : 0 ≤ p₁ * (1 - p₂) *
            (1 / (μ.quantile p₁ * c₁) - 1 / (μ.quantile p₂ * c₂)) ^ 2 :=
          mul_nonneg (mul_nonneg hp₁.le (sub_nonneg.mpr hp₂.le)) (sq_nonneg _)
        have h2 : 0 ≤ p₁ * (p₂ - p₁) / (μ.quantile p₁ * c₁) ^ 2 := by
          have := sub_pos.mpr hp₁₂; positivity
        have h3 : 0 ≤ (p₂ - p₁) * (1 - p₂) / (μ.quantile p₂ * c₂) ^ 2 := by
          have := sub_pos.mpr hp₁₂; have := sub_pos.mpr hp₂; positivity
        have hid : p₁ * (1 - p₁) / (μ.quantile p₁ * c₁) ^ 2 -
            2 * p₁ * (1 - p₂) / (μ.quantile p₁ * c₁ * (μ.quantile p₂ * c₂)) +
            p₂ * (1 - p₂) / (μ.quantile p₂ * c₂) ^ 2 =
            p₁ * (1 - p₂) * (1 / (μ.quantile p₁ * c₁) - 1 / (μ.quantile p₂ * c₂)) ^ 2 +
            p₁ * (p₂ - p₁) / (μ.quantile p₁ * c₁) ^ 2 +
            (p₂ - p₁) * (1 - p₂) / (μ.quantile p₂ * c₂) ^ 2 := by
          field_simp [ha₁.ne', ha₂.ne']; ring
        linarith))) P') :
    TendstoInDistribution
      (fun m ω ↦ √(n m : ℝ) *
        (Real.log (seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₂ m) /
            seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₁ m)) -
          Real.log (μ.quantile p₂ / μ.quantile p₁)))
      atTop W P P' := by
  let q₁ : ℝ := μ.quantile p₁
  let q₂ : ℝ := μ.quantile p₂
  have hq₁ : 0 < q₁ :=
    PaperLib.MeasureTheory.Measure.quantile_pos_of_measure_Ioi_eq_one μ hμ ⟨hp₁, hp₁₂.trans hp₂⟩
  have hq₂ : 0 < q₂ :=
    PaperLib.MeasureTheory.Measure.quantile_pos_of_measure_Ioi_eq_one μ hμ ⟨hp₁.trans hp₁₂, hp₂⟩
  let m_vec : EuclideanSpace ℝ (Fin 2) := toLp 2 ![μ₁ / c₁, μ₂ / c₂]
  let covX : Matrix (Fin 2) (Fin 2) ℝ := logRatioCovMatrix p₁ p₂ c₁ c₂
  have hcovX_psd := posSemidef_logRatioCovMatrix (c₁ := c₁) (c₂ := c₂) hp₁ hp₁₂ hp₂
  have hbiv := tendstoInDistribution_pair_seqOrderStatistic
    (P := P) (P' := multivariateGaussian m_vec covX)
    hX_indep hX_law hp₁ hp₁₂ hp₂ hc₁ hc₂ hderiv₁ hderiv₂ hn hk₁ hk₁₂ hk₂ hlim₁ hlim₂ HasLaw.id
  let Y : (m : ℕ) → Ω m → EuclideanSpace ℝ (Fin 2) := fun m ω ↦
    toLp 2 ![seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₁ m),
      seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₂ m)]
  let θ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![q₁, q₂]
  have hY_aem (m : ℕ) : AEMeasurable (Y m) (P m) := by
    have hpi := ((hX_indep m).precomp Fin.val_injective).hasLaw_pi fun i : Fin (n m) ↦ hX_law m i
    have hcomp : Y m = (fun v : Fin (n m) → ℝ ↦
        toLp 2 ![TauCeti.orderStatistic ⟨k₁ m - 1, by
            have := hk₁ m; have := hk₁₂ m; have := hk₂ m; omega⟩ v,
          TauCeti.orderStatistic ⟨k₂ m - 1, by
            have := hk₁ m; have := hk₁₂ m; have := hk₂ m; omega⟩ v]) ∘
        fun ω (i : Fin (n m)) ↦ X m i ω := by
      ext ω i; fin_cases i
      · simp only [Y, Function.comp_apply]
        rw [seqOrderStatistic_of_mem _ ⟨hk₁ m, (hk₁₂ m).le.trans (hk₂ m)⟩]; rfl
      · simp only [Y, Function.comp_apply]
        rw [seqOrderStatistic_of_mem _ ⟨(hk₁ m).trans (hk₁₂ m).le, hk₂ m⟩]; rfl
    rw [hcomp]
    exact ((WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i <;> exact TauCeti.measurable_orderStatistic _)).comp_aemeasurable
      hpi.aemeasurable
  have hbiv_Y : TendstoInDistribution
      (fun m ω ↦ √(n m : ℝ) • (Y m ω - θ))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      P (multivariateGaussian m_vec covX) := by
    convert hbiv using 3 with m ω
    ext i; fin_cases i <;> simp [Y, θ, q₁, q₂]
  let gLog : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ Real.log (v 1 / v 0)
  let grad : EuclideanSpace ℝ (Fin 2) := toLp 2 ![-q₁⁻¹, q₂⁻¹]
  have hgLog_deriv : HasFDerivAt gLog (innerSL ℝ grad) θ := by
    let e2 : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun v ↦ (v 0, v 1)
        invFun := fun q ↦ toLp 2 ![q.1, q.2]
        left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun _ ↦ by ext <;> rfl
        map_add' := fun _ _ ↦ by ext <;> rfl
        map_smul' := fun _ _ ↦ by ext <;> rfl }
    let θ' : ℝ × ℝ := e2 θ
    let q0 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let q1 : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have h0 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) q0 θ' := q0.hasFDerivAt
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) q1 θ' := q1.hasFDerivAt
    have hinv := (hasDerivAt_inv (show q0 θ' ≠ 0 by simp [q0, θ', e2, θ, hq₁.ne'])).comp_hasFDerivAt
      θ' h0
    have hdiv : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 * (q.1)⁻¹)
        (q1 θ' • (-((q0 θ') ^ 2)⁻¹ • q0) + (q0 θ')⁻¹ • q1) θ' :=
      h1.mul hinv
    have hlog :=
      (Real.hasDerivAt_log (x := q1 θ' * (q0 θ')⁻¹)
        (by dsimp [q0, q1, θ', e2, θ]; exact (mul_pos hq₂ (inv_pos.mpr hq₁)).ne')).comp_hasFDerivAt
        θ' hdiv
    refine (hlog.comp θ e2.hasFDerivAt).congr_fderiv ?_
    ext h
    simp [e2, q0, q1, θ', θ, grad, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    field_simp [hq₁.ne', hq₂.ne']
  have hgLog_meas : Measurable gLog :=
    Real.measurable_log.comp ((by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1).div
      (by fun_prop))
  have hdelta :=
    tendstoInDistribution_smul_sub_gaussianReal_of_mean_helper hn hY_aem hcovX_psd hbiv_Y
      hgLog_meas hgLog_deriv
  let m_log : ℝ := μ₂ / (q₂ * c₂) - μ₁ / (q₁ * c₁)
  have hgrad_m : (innerSL ℝ grad m_vec : ℝ) = m_log := by
    simp [grad, m_vec, m_log, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      div_eq_mul_inv]
    ring
  let v_log : ℝ≥0 := NNReal.mk (grad.ofLp ⬝ᵥ (logRatioCovMatrix p₁ p₂ c₁ c₂).mulVec grad.ofLp)
    (hcovX_psd.dotProduct_mulVec_nonneg grad.ofLp)
  have hv_log_coe : (v_log : ℝ) = p₁ * (1 - p₁) / (q₁ * c₁) ^ 2 -
      2 * p₁ * (1 - p₂) / (q₁ * c₁ * (q₂ * c₂)) +
      p₂ * (1 - p₂) / (q₂ * c₂) ^ 2 := by
    simp only [v_log, NNReal.coe_mk, grad, logRatioCovMatrix, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hq₁.ne', hq₂.ne', hc₁.ne', hc₂.ne']; ring
  have hprob_W : (⟨P'.map W, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨gaussianReal m_log v_log, inferInstance⟩ := by
    refine ProbabilityMeasure.toMeasure_injective (hW.map_eq.trans ?_)
    congr 1
    exact NNReal.coe_injective hv_log_coe.symm
  have hlim_id : (⟨Measure.map id (gaussianReal (innerSL ℝ grad m_vec) v_log),
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨gaussianReal (innerSL ℝ grad m_vec) v_log, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  refine ⟨hdelta.forall_aemeasurable, hW.aemeasurable, ?_⟩
  rw [hprob_W, ← hgrad_m, ← hlim_id]
  exact hdelta.tendsto

/- Active non-vacuity check on `expMeasure 1`: for an i.i.d. sequence `X` of standard
exponential random variables, sample sizes `n m = 4 * (m + 1)`, and quartile ranks
`k₁ m = m + 1`, `k₂ m = 3 * (m + 1)` (`p₁ = 1 / 4`, `p₂ = 3 / 4`), every hypothesis of
`PaperLib.ProbabilityTheory.tendstoInDistribution_log_div_seqOrderStatistic` is satisfied with
`q₁ = Real.log (4 / 3)`, `q₂ = Real.log 4`, `c₁ = 3 / 4`, `c₂ = 1 / 4`, `μ₁ = μ₂ = 0`, and
`√(4 * (m + 1)) * (log (X_{(3m+3, 4m+4)} / X_{(m+1, 4m+4)}) - log (log 4 / log (4 / 3)))`
converges in distribution to `gaussianReal 0 v` with `0 < v`. -/
example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (n k₁ k₂ : ℕ → ℕ) (c₁ c₂ : ℝ) (v : ℝ≥0),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < (v : ℝ) ∧
      iIndepFun X P ∧
      (∀ j, HasLaw (X j) (expMeasure 1) P) ∧
      (expMeasure 1) (Set.Ioi 0) = 1 ∧
      HasDerivAt (cdf (expMeasure 1)) c₁ ((expMeasure 1).quantile (1 / 4)) ∧
      HasDerivAt (cdf (expMeasure 1)) c₂ ((expMeasure 1).quantile (3 / 4)) ∧
      TendstoInDistribution
        (fun m ω ↦ √(n m : ℝ) *
          (Real.log (seqOrderStatistic (fun j ↦ X j ω) (n m) (k₂ m) /
              seqOrderStatistic (fun j ↦ X j ω) (n m) (k₁ m)) -
            Real.log ((expMeasure 1).quantile (3 / 4) / (expMeasure 1).quantile (1 / 4))))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let Ω := ℕ → ℝ
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let X : ℕ → Ω → ℝ := fun j ω ↦ ω j
  let n : ℕ → ℕ := fun m ↦ 4 * (m + 1)
  let k₁ : ℕ → ℕ := fun m ↦ m + 1
  let k₂ : ℕ → ℕ := fun m ↦ 3 * (m + 1)
  have hX_indep : iIndepFun X P := iIndepFun_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1)
  have hX_law (j : ℕ) : HasLaw (X j) (expMeasure 1) P :=
    ⟨(measurable_pi_apply j).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ expMeasure 1) j⟩
  have hIoi : (expMeasure 1) (Set.Ioi 0) = 1 := by
    have hae := ae_pos_expMeasure (1 : ℝ)
    rw [← Set.compl_Iic, prob_compl_eq_one_iff measurableSet_Iic]
    convert ae_iff.mp hae using 2; ext x; simp
  have hcdf_exp (x : ℝ) (hx : 0 < x) : cdf (expMeasure 1) x = 1 - Real.exp (-x) := by
    simp [cdf_expMeasure_eq zero_lt_one x, hx.le]
  have hq₁_val : (expMeasure 1).quantile (1 / 4) = Real.log (4 / 3) := by
    rw [quantile_expMeasure zero_lt_one (by norm_num), ← Real.log_inv]
    norm_num
  have hq₂_val : (expMeasure 1).quantile (3 / 4) = Real.log 4 := by
    rw [quantile_expMeasure zero_lt_one (by norm_num), ← Real.log_inv]
    norm_num
  have hderiv_exp {x : ℝ} (hx : 0 < x) : HasDerivAt (cdf (expMeasure 1)) (Real.exp (-x)) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      simpa using ((hasDerivAt_id x).neg.exp).const_sub 1
    exact hd.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx] with t ht; exact hcdf_exp t ht)
  have hderiv₁ : HasDerivAt (cdf (expMeasure 1)) (3 / 4) ((expMeasure 1).quantile (1 / 4)) := by
    rw [hq₁_val]; convert hderiv_exp (Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)) using 1
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hderiv₂ : HasDerivAt (cdf (expMeasure 1)) (1 / 4) ((expMeasure 1).quantile (3 / 4)) := by
    rw [hq₂_val]; convert hderiv_exp (Real.log_pos (by norm_num : (1 : ℝ) < 4)) using 1
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  let a₁ : ℝ := (expMeasure 1).quantile (1 / 4) * (3 / 4)
  let a₂ : ℝ := (expMeasure 1).quantile (3 / 4) * (1 / 4)
  have ha₁_pos : 0 < a₁ := by
    dsimp [a₁]; rw [hq₁_val]; positivity [Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)]
  have ha₂_pos : 0 < a₂ := by
    dsimp [a₂]; rw [hq₂_val]; positivity [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
  have hv_pos_val : 0 < (1 / 4 : ℝ) * (1 - 1 / 4) / a₁ ^ 2 -
      2 * (1 / 4) * (1 - 3 / 4) / (a₁ * a₂) + (3 / 4) * (1 - 3 / 4) / a₂ ^ 2 := by
    have hid : (1 / 4 : ℝ) * (1 - 1 / 4) / a₁ ^ 2 - 2 * (1 / 4) * (1 - 3 / 4) / (a₁ * a₂) +
        (3 / 4) * (1 - 3 / 4) / a₂ ^ 2 = (1 / 4) * (1 - 3 / 4) * (1 / a₁ - 1 / a₂) ^ 2 +
        (1 / 4) * (3 / 4 - 1 / 4) / a₁ ^ 2 + (3 / 4 - 1 / 4) * (1 - 3 / 4) / a₂ ^ 2 := by
      field_simp [ha₁_pos.ne', ha₂_pos.ne']; ring
    rw [hid]; positivity
  let v : ℝ≥0 := NNReal.mk _ hv_pos_val.le
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun m hm ↦ by dsimp [n]; omega⟩
  have hlim₁ : Tendsto (fun m ↦ √(n m : ℝ) * ((k₁ m : ℝ) / (n m : ℝ) - 1 / 4)) atTop (𝓝 0) := by
    have h0 : (fun m ↦ √(n m : ℝ) * ((k₁ m : ℝ) / (n m : ℝ) - 1 / 4)) = fun _ ↦ 0 :=
      funext fun m ↦ by
        dsimp [n, k₁]; push_cast
        have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm]; ring
    rw [h0]; exact tendsto_const_nhds
  have hlim₂ : Tendsto (fun m ↦ √(n m : ℝ) * ((k₂ m : ℝ) / (n m : ℝ) - 3 / 4)) atTop (𝓝 0) := by
    have h0 : (fun m ↦ √(n m : ℝ) * ((k₂ m : ℝ) / (n m : ℝ) - 3 / 4)) = fun _ ↦ 0 :=
      funext fun m ↦ by
        dsimp [n, k₂]; push_cast
        have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm]; ring
    rw [h0]; exact tendsto_const_nhds
  have hm0 : (0 : ℝ) / ((expMeasure 1).quantile (3 / 4) * (1 / 4)) -
      (0 : ℝ) / ((expMeasure 1).quantile (1 / 4) * (3 / 4)) = 0 := by norm_num
  have hclt := tendstoInDistribution_log_div_seqOrderStatistic
    (P := fun _ ↦ P) (P' := gaussianReal 0 v) hIoi (fun _ ↦ hX_indep) (fun _ ↦ hX_law)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) < 1 / 4)
    hderiv₁ hderiv₂ hn_top
    (fun m ↦ by dsimp [k₁]; omega) (fun m ↦ by dsimp [k₁, k₂]; omega)
    (fun m ↦ by dsimp [k₂, n]; omega) hlim₁ hlim₂
    (by simpa only [hm0] using (HasLaw.id : HasLaw id (gaussianReal 0 v) (gaussianReal 0 v)))
  exact ⟨Ω, inferInstance, P, inferInstance, X, n, k₁, k₂, 3 / 4, 1 / 4, v,
    by norm_num, by norm_num, hv_pos_val, hX_indep, hX_law, hIoi, hderiv₁, hderiv₂, hclt⟩

end PaperLib.ProbabilityTheory
