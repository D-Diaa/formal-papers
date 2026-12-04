module

public import PaperLib.Statistics.Asymptotic.BahadurQuantile.Basic
public import PaperLib.Statistics.Asymptotic.BahadurQuantile.Representation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Bahadur Sample-Quantile Corollaries, Multivariate CLT, and Sharpness Counterexample

This module builds on `PaperLib.Statistics.Asymptotic.BahadurQuantile.Basic` and
`PaperLib.Statistics.Asymptotic.BahadurQuantile.Representation` to establish:

1. **Univariate corollaries** of Bahadur's (1966) strong representation:
   - `ProbabilityTheory.tendsto_bahadur_remainder_zero_ae`: the Bahadur remainder converges to `0`
     almost surely;
   - `ProbabilityTheory.tendsto_sampleQuantile_ae`: almost-sure strong consistency of sample
     quantiles via the strong law of large numbers;
   - `ProbabilityTheory.tendstoInDistribution_sampleQuantile`: asymptotic normality
     `√n * f₀ * (sampleQuantile X p n - μ.quantile p) → N(0, p * (1 - p))` via the CLT and
     Slutsky's theorem.
2. **Multivariate asymptotic normality**:
   joint convergence in distribution of `√n * (Y_{n,j} - μ_j)` to
   `multivariateGaussian 0 (D * Σ * D)` with diagonal scale matrix
   `D = Matrix.diagonal (fun j ↦ (deriv (cdf (H.map (· j))) (μ_j))⁻¹)` and covariance
   `Σ j k = H.real {x | x j ≤ μ_j ∧ x k ≤ μ_k} - p j * p k`, together with the symmetry identity
   `ProbabilityTheory.quantileCovMatrix_eq_upper` and positive semidefiniteness
   `ProbabilityTheory.posSemidef_quantileScale_mul_cov`
   (`ProbabilityTheory.tendstoInDistribution_mvSampleQuantile`).
3. **Sharpness counterexample** (`ProbabilityTheory.bahadur_log_div_n_rate_false_uniform`):
   for i.i.d. `uniformMeasure 0 1` samples and `p = 1 / 2`, the remainder exceeds `C * log n / n`
   infinitely often with probability `1` for every `C > 0`.

## Main declarations

* `ProbabilityTheory.tendsto_bahadur_remainder_zero_ae`
* `ProbabilityTheory.tendsto_sampleQuantile_ae`
* `ProbabilityTheory.tendstoInDistribution_sampleQuantile`
* `ProbabilityTheory.quantileCovMatrix`
* `ProbabilityTheory.quantileCovMatrix_symm`
* `ProbabilityTheory.quantileCovMatrix_diag`
* `ProbabilityTheory.quantileCovMatrix_eq_upper`
* `ProbabilityTheory.posSemidef_quantileScale_mul_cov`
* `ProbabilityTheory.tendstoInDistribution_mvSampleQuantile`
* `ProbabilityTheory.bahadur_log_div_n_rate_false_uniform`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Univariate Corollaries of Bahadur's Representation -/

/-- Almost surely, the Bahadur linearization remainder
`√n * f₀ * (sampleQuantile X p n ω - ξ) - (upperExceedCount X ξ n ω - n * (1 - p)) / √n`
converges to `0` as `n → ∞`. -/
theorem tendsto_bahadur_remainder_zero_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {p : ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hreg : IsSmoothAtQuantile μ p) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      √(n : ℝ) * deriv (cdf μ) (μ.quantile p) * (sampleQuantile X p n ω - μ.quantile p) -
        (upperExceedCount X (μ.quantile p) n ω - (n : ℝ) * (1 - p)) / √(n : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hnull⟩ := bahadur_quantile_representation hindep hlaw hreg
  have hae_lt : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
      |√(n : ℝ) * deriv (cdf μ) (μ.quantile p) * (sampleQuantile X p n ω - μ.quantile p) -
        (upperExceedCount X (μ.quantile p) n ω - (n : ℝ) * (1 - p)) / √(n : ℝ)| <
      C * Real.log (n : ℝ) / ((n : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hnull
    push Not at hω
    exact hω
  have hlog_zero : Tendsto (fun n : ℕ ↦ C * Real.log (n : ℝ) / ((n : ℝ) ^ (1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    have ho : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
    simpa [mul_div_assoc] using ho.const_mul C
  filter_upwards [hae_lt] with ω ⟨N, hN⟩
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlog_zero
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (Real.norm_eq_abs _).trans_le (hN n hn).le

/-- Strong consistency of sample quantiles: almost surely,
`sampleQuantile X p n ω → μ.quantile p` as `n → ∞`. -/
theorem tendsto_sampleQuantile_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {p : ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hreg : IsSmoothAtQuantile μ p) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ sampleQuantile X p n ω) atTop (𝓝 (μ.quantile p)) := by
  set ξ := μ.quantile p
  set f₀ := deriv (cdf μ) ξ
  set q := 1 - p
  have hf₀_pos : 0 < f₀ := hreg.deriv_cdf_quantile_pos
  have hcdf_ξ : cdf μ ξ = p := hreg.cdf_quantile
  have hrem := tendsto_bahadur_remainder_zero_ae hindep hlaw hreg
  let g : ℝ → ℝ := (Set.Ioi ξ).indicator (1 : ℝ → ℝ)
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ioi
  let Y : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
  have hY_int : Integrable (Y 0) P :=
    integrable_indicator_comp (hlaw 0).aemeasurable measurableSet_Ioi
  have hY_indep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P :=
    fun i j hij ↦ (hindep.indepFun hij).comp hg_meas hg_meas
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    ⟨hg_meas.comp_aemeasurable (hlaw i).aemeasurable,
      hg_meas.comp_aemeasurable (hlaw 0).aemeasurable, by
      have h1 : P.map (Y i) = (P.map (X i)).map g :=
        (AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable (hlaw i).aemeasurable).symm
      have h2 : P.map (Y 0) = (P.map (X 0)).map g :=
        (AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable (hlaw 0).aemeasurable).symm
      rw [h1, h2, (hlaw i).map_eq, (hlaw 0).map_eq]⟩
  have hslln := strong_law_ae_real Y hY_int hY_indep hY_ident
  have hY_mean : ∫ ω, Y 0 ω ∂P = q := by
    rw [integral_indicator_comp (hlaw 0) measurableSet_Ioi, ← Set.compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, hcdf_ξ]
  rw [hY_mean] at hslln
  filter_upwards [hrem, hslln] with ω hω_rem hω_slln
  have hZ_tend : Tendsto (fun n : ℕ ↦ (upperExceedCount X ξ n ω - (n : ℝ) * q) / (n : ℝ))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, Y i ω) / (n : ℝ) - q) atTop (𝓝 0) := by
      simpa only [sub_self] using hω_slln.sub_const q
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsum : (∑ i ∈ Finset.range n, Y i ω) = upperExceedCount X ξ n ω := by
      rw [upperExceedCount_def]
    rw [hsum]
    field_simp [hn_pos.ne']
  have hrem_div : Tendsto (fun n : ℕ ↦
      (√(n : ℝ) * f₀ * (sampleQuantile X p n ω - ξ) -
        (upperExceedCount X ξ n ω - (n : ℝ) * q) / √(n : ℝ)) / √(n : ℝ))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hω_rem.mul hinv
  have hdiff_tend : Tendsto (fun n : ℕ ↦ f₀ * (sampleQuantile X p n ω - ξ)) atTop (𝓝 0) := by
    have hadd := hrem_div.add hZ_tend
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [hsqrt_pos.ne', hn_pos.ne']
    rw [hsq]
    ring
  have hsub_tend : Tendsto (fun n : ℕ ↦ sampleQuantile X p n ω - ξ) atTop (𝓝 0) := by
    simpa [inv_mul_cancel_left₀ hf₀_pos.ne'] using hdiff_tend.const_mul f₀⁻¹
  simpa using hsub_tend.add_const ξ

/-- Asymptotic normality of a univariate sample quantile:
`√n * deriv (cdf μ) (μ.quantile p) * (sampleQuantile X p n - μ.quantile p)` converges in
distribution to `gaussianReal 0 ⟨p * (1 - p), _⟩`. -/
theorem tendstoInDistribution_sampleQuantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {p : ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hreg : IsSmoothAtQuantile μ p) :
    let v : ℝ≥0 := ⟨p * (1 - p), mul_nonneg ((isSmoothAtQuantile_def μ p).mp hreg).1.1.le
      (sub_nonneg.mpr ((isSmoothAtQuantile_def μ p).mp hreg).1.2.le)⟩
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * deriv (cdf μ) (μ.quantile p) *
        (sampleQuantile X p n ω - μ.quantile p))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
  intro v
  set ξ := μ.quantile p
  set f₀ := deriv (cdf μ) ξ
  set q := 1 - p
  have hp := ((isSmoothAtQuantile_def μ p).mp hreg).1
  have hcdf_ξ : cdf μ ξ = p := hreg.cdf_quantile
  let g : ℝ → ℝ := (Set.Ioi ξ).indicator (1 : ℝ → ℝ)
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ioi
  let Y : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hY_ident (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    ⟨hg_meas.comp_aemeasurable (hlaw i).aemeasurable,
      hg_meas.comp_aemeasurable (hlaw 0).aemeasurable, by
      have h1 : P.map (Y i) = (P.map (X i)).map g :=
        (AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable (hlaw i).aemeasurable).symm
      have h2 : P.map (Y 0) = (P.map (X 0)).map g :=
        (AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable (hlaw 0).aemeasurable).symm
      rw [h1, h2, (hlaw i).map_eq, (hlaw 0).map_eq]⟩
  have hY_bdd : ∀ᵐ ω ∂P, ‖Y 0 ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    dsimp only [Y, g]
    by_cases hx : X 0 ω ∈ Set.Ioi ξ
    · rw [Set.indicator_of_mem hx, Pi.one_apply, Real.norm_eq_abs, abs_one]
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact zero_le_one
  have hY_Lp : MemLp (Y 0) 2 P :=
    MemLp.of_bound ((hg_meas.comp_aemeasurable (hlaw 0).aemeasurable).aestronglyMeasurable)
      1 hY_bdd
  have hY_mean : P[Y 0] = q := by
    rw [integral_indicator_comp (hlaw 0) measurableSet_Ioi, ← Set.compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, hcdf_ξ]
  have hY_var : Var[Y 0; P] = p * (1 - p) := by
    have hY2 : (Y 0 ^ 2 : Ω → ℝ) = Y 0 := by
      ext ω
      dsimp only [Pi.pow_apply, Y, g]
      by_cases hx : X 0 ω ∈ Set.Ioi ξ
      · rw [Set.indicator_of_mem hx, Pi.one_apply, one_pow]
      · rw [Set.indicator_of_notMem hx, sq, zero_mul]
    rw [variance_eq_sub hY_Lp, hY2, hY_mean]
    ring
  have hv_eq : Var[Y 0; P].toNNReal = v := by
    apply NNReal.coe_injective
    rw [hY_var, Real.coe_toNNReal _ (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))]
    rfl
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := gaussianReal 0 v)
    (Y := id) (hv_eq ▸ HasLaw.id) hY_Lp hY_indep hY_ident
  have hclt' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (upperExceedCount X ξ n ω - (n : ℝ) * q) / √(n : ℝ))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
    refine TendstoInDistribution.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl) hclt
    have hsum : ∑ i ∈ Finset.range n, Y i ω = upperExceedCount X ξ n ω := by
      rw [upperExceedCount_def]
    dsimp only
    rw [hsum, hY_mean, div_eq_mul_inv, mul_comm]
  have hmeas_lhs (n : ℕ) :
      AEMeasurable (fun ω ↦ √(n : ℝ) * f₀ * (sampleQuantile X p n ω - ξ)) P :=
    (((aemeasurable_sampleQuantile (fun i ↦ (hlaw i).aemeasurable) p n).sub_const ξ).const_mul
      (√(n : ℝ) * f₀))
  have hrem_meas (n : ℕ) :
      AEMeasurable (fun ω ↦ √(n : ℝ) * f₀ * (sampleQuantile X p n ω - ξ) -
        (upperExceedCount X ξ n ω - (n : ℝ) * q) / √(n : ℝ)) P :=
    (hmeas_lhs n).sub
      (((aemeasurable_upperExceedCount (fun i ↦ (hlaw i).aemeasurable) ξ n).sub_const
        ((n : ℝ) * q)).div_const (√(n : ℝ)))
  have him : TendstoInMeasure P
      ((fun (n : ℕ) ω ↦ √(n : ℝ) * f₀ * (sampleQuantile X p n ω - ξ)) -
        (fun (n : ℕ) ω ↦ (upperExceedCount X ξ n ω - (n : ℝ) * q) / √(n : ℝ))) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hrem_meas n).aestronglyMeasurable)
      (tendsto_bahadur_remainder_zero_ae hindep hlaw hreg)
  exact tendstoInDistribution_of_tendstoInMeasure_sub
    (fun (n : ℕ) ω ↦ √(n : ℝ) * f₀ * (sampleQuantile X p n ω - ξ)) id hclt' him hmeas_lhs

/-! ### 2. Multivariate Sample Quantiles CLT -/

/-- Covariance matrix of coordinatewise lower-quantile indicators:
`quantileCovMatrix H p j k = H.real {x | x j ≤ μ_j ∧ x k ≤ μ_k} - p j * p k`,
where `μ_j = (H.map (· j)).quantile (p j)`. -/
def quantileCovMatrix {l : ℕ} (H : Measure (Fin l → ℝ)) (p : Fin l → ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  fun j k ↦
    H.real {x : Fin l → ℝ |
        x j ≤ (H.map fun y ↦ y j).quantile (p j) ∧
        x k ≤ (H.map fun y ↦ y k).quantile (p k)} -
      p j * p k

/-- Definitional unfolding of `quantileCovMatrix`. -/
theorem quantileCovMatrix_def {l : ℕ} (H : Measure (Fin l → ℝ)) (p : Fin l → ℝ) (j k : Fin l) :
    quantileCovMatrix H p j k =
      H.real {x : Fin l → ℝ |
          x j ≤ (H.map fun y ↦ y j).quantile (p j) ∧
          x k ≤ (H.map fun y ↦ y k).quantile (p k)} -
        p j * p k := by rfl

/-- `quantileCovMatrix H p` is symmetric. -/
theorem quantileCovMatrix_symm {l : ℕ} (H : Measure (Fin l → ℝ)) (p : Fin l → ℝ) (j k : Fin l) :
    quantileCovMatrix H p j k = quantileCovMatrix H p k j := by
  rw [quantileCovMatrix_def, quantileCovMatrix_def, mul_comm (p j) (p k)]
  congr 2
  ext x
  exact and_comm

/-- Diagonal entries of `quantileCovMatrix H p` equal `p j * (1 - p j)` whenever the `j`-th
marginal satisfies `IsSmoothAtQuantile`. -/
theorem quantileCovMatrix_diag {l : ℕ} (H : Measure (Fin l → ℝ)) [IsProbabilityMeasure H]
    {p : Fin l → ℝ} {j : Fin l}
    (hreg : IsSmoothAtQuantile (H.map fun y ↦ y j) (p j)) :
    quantileCovMatrix H p j j = p j * (1 - p j) := by
  rw [quantileCovMatrix_def]
  have hset : {x : Fin l → ℝ |
      x j ≤ (H.map fun y ↦ y j).quantile (p j) ∧
      x j ≤ (H.map fun y ↦ y j).quantile (p j)} =
      (fun y : Fin l → ℝ ↦ y j) ⁻¹' Set.Iic ((H.map fun y ↦ y j).quantile (p j)) := by
    ext x; simp
  rw [hset, ← map_measureReal_apply (measurable_pi_apply j) measurableSet_Iic,
    ← cdf_eq_real, hreg.cdf_quantile]
  ring

/-- Cross-multiplication identity: the covariance of upper exceedance indicators
`1_{x_j > μ_j}` and `1_{x_k > μ_k}` equals the covariance of lower indicators `1_{x_j ≤ μ_j}`
and `1_{x_k ≤ μ_k}`. -/
theorem quantileCovMatrix_eq_upper {l : ℕ} (H : Measure (Fin l → ℝ)) [IsProbabilityMeasure H]
    {p : Fin l → ℝ}
    (hreg : ∀ j : Fin l, IsSmoothAtQuantile (H.map fun y ↦ y j) (p j)) (j k : Fin l) :
    H.real {x : Fin l → ℝ |
        (H.map fun y ↦ y j).quantile (p j) < x j ∧
        (H.map fun y ↦ y k).quantile (p k) < x k} -
      (1 - p j) * (1 - p k) =
      quantileCovMatrix H p j k := by
  let μj := (H.map fun y ↦ y j).quantile (p j)
  let μk := (H.map fun y ↦ y k).quantile (p k)
  let A : Set (Fin l → ℝ) := {x | x j ≤ μj}
  let B : Set (Fin l → ℝ) := {x | x k ≤ μk}
  have hAm : MeasurableSet A := measurableSet_le (measurable_pi_apply j) measurable_const
  have hBm : MeasurableSet B := measurableSet_le (measurable_pi_apply k) measurable_const
  have hHA : H.real A = p j := by
    have hpre : A = (fun y : Fin l → ℝ ↦ y j) ⁻¹' Set.Iic μj := rfl
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply j) measurableSet_Iic,
      ← cdf_eq_real]
    exact (hreg j).cdf_quantile
  have hHB : H.real B = p k := by
    have hpre : B = (fun y : Fin l → ℝ ↦ y k) ⁻¹' Set.Iic μk := rfl
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply k) measurableSet_Iic,
      ← cdf_eq_real]
    exact (hreg k).cdf_quantile
  have hcompl_eq : {x : Fin l → ℝ | μj < x j ∧ μk < x k} = (A ∪ B)ᶜ := by
    ext x
    simp only [A, B, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, not_or, not_le]
  have hcup : H.real (A ∪ B) = H.real A + H.real B - H.real (A ∩ B) := by
    have h1 := measureReal_union_add_inter (s := A) (t := B) (μ := H) hBm
      (measure_ne_top H _) (measure_ne_top H _)
    linarith
  rw [hcompl_eq, probReal_compl_eq_one_sub (hAm.union hBm), hcup, hHA, hHB,
    quantileCovMatrix_def]
  have hinter : A ∩ B = {x : Fin l → ℝ | x j ≤ μj ∧ x k ≤ μk} := rfl
  rw [hinter]
  ring

private lemma hasLaw_upperExceedIndicatorVector {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℕ} {H : Measure (Fin l → ℝ)} [IsProbabilityMeasure H]
    {X : ℕ → Ω → (Fin l → ℝ)} {p : Fin l → ℝ} (hlaw : ∀ i, HasLaw (X i) H P)
    (hreg : ∀ j : Fin l, IsSmoothAtQuantile (H.map fun y ↦ y j) (p j)) :
    let V : ℕ → Ω → EuclideanSpace ℝ (Fin l) := fun i ω ↦
      (EuclideanSpace.equiv (Fin l) ℝ).symm fun j ↦
        (Set.Ioi ((H.map fun y ↦ y j).quantile (p j))).indicator (1 : ℝ → ℝ) (X i ω j)
    MemLp (V 0) 2 P ∧
      (∫ ω, V 0 ω ∂P) = (EuclideanSpace.equiv (Fin l) ℝ).symm (fun j ↦ 1 - p j) ∧
      TauCeti.covMatrix (P.map (V 0)) = quantileCovMatrix H p := by
  intro V
  let μq (j : Fin l) : ℝ := (H.map fun y ↦ y j).quantile (p j)
  have hg_meas : Measurable (fun x : Fin l → ℝ ↦
      (EuclideanSpace.equiv (Fin l) ℝ).symm fun j ↦
        (Set.Ioi (μq j)).indicator (1 : ℝ → ℝ) (x j)) := by
    refine (EuclideanSpace.equiv (Fin l) ℝ).symm.continuous.measurable.comp ?_
    refine Measurable.of_eval fun j ↦ ?_
    exact (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply j)
  have hV_meas : AEMeasurable (V 0) P := hg_meas.comp_aemeasurable (hlaw 0).aemeasurable
  have hV_bdd : ∀ᵐ ω ∂P, ‖V 0 ω‖ ≤ √(l : ℝ) := Eventually.of_forall fun ω ↦ by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin l, ‖V 0 ω j‖ ^ 2 ≤ (l : ℝ) := by
      calc ∑ j : Fin l, ‖V 0 ω j‖ ^ 2
          ≤ ∑ _j : Fin l, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              by_cases hj : μq j < X 0 ω j
              · change ‖(Set.Ioi (μq j)).indicator (1 : ℝ → ℝ) (X 0 ω j)‖ ^ 2 ≤ 1
                rw [Set.indicator_of_mem hj, Pi.one_apply, norm_one, one_pow]
              · change ‖(Set.Ioi (μq j)).indicator (1 : ℝ → ℝ) (X 0 ω j)‖ ^ 2 ≤ 1
                rw [Set.indicator_of_notMem hj, norm_zero, sq, zero_mul]
                exact zero_le_one
        _ = (l : ℝ) := by simp
    exact Real.sqrt_le_sqrt hsum
  have hV_Lp : MemLp (V 0) 2 P := MemLp.of_bound hV_meas.aestronglyMeasurable _ hV_bdd
  have hcoord_Lp (j : Fin l) : MemLp (fun ω ↦ V 0 ω j) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hV_Lp
  have hcoord_mean (j : Fin l) : ∫ ω, V 0 ω j ∂P = 1 - p j := by
    have hXj : HasLaw (fun ω ↦ X 0 ω j) (H.map fun y ↦ y j) P :=
      ⟨(measurable_pi_apply j).comp_aemeasurable (hlaw 0).aemeasurable, by
        have hcomp : (fun ω ↦ X 0 ω j) = (fun y : Fin l → ℝ ↦ y j) ∘ X 0 := rfl
        rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable
          (hlaw 0).aemeasurable, (hlaw 0).map_eq]⟩
    have hEq : (fun ω ↦ V 0 ω j) = fun ω ↦
        (Set.Ioi (μq j)).indicator (1 : ℝ → ℝ) (X 0 ω j) := rfl
    rw [hEq, integral_indicator_comp hXj measurableSet_Ioi, ← Set.compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
    have hcdf : cdf (H.map fun y ↦ y j) (μq j) = p j := (hreg j).cdf_quantile
    rw [hcdf]
  have hV_mean : ∫ ω, V 0 ω ∂P = (EuclideanSpace.equiv (Fin l) ℝ).symm (fun j ↦ 1 - p j) := by
    ext j
    have h1 := eval_integral_piLp (q := 2) (fun k ↦ (hcoord_Lp k).integrable one_le_two) j
    change (∫ ω, V 0 ω ∂P) j = _ at h1 ⊢
    rw [h1, hcoord_mean j]
    rfl
  have hV_cov : TauCeti.covMatrix (P.map (V 0)) = quantileCovMatrix H p := by
    ext j k
    rw [covMatrix_map_apply hV_Lp j k, covariance_eq_sub (hcoord_Lp j) (hcoord_Lp k),
      hcoord_mean j, hcoord_mean k]
    have hprod_eq : ((fun ω ↦ V 0 ω j) * (fun ω ↦ V 0 ω k)) =
        fun ω ↦ {x : Fin l → ℝ | μq j < x j ∧ μq k < x k}.indicator (1 : (Fin l → ℝ) → ℝ)
          (X 0 ω) := by
      ext ω
      change (Set.Ioi (μq j)).indicator (1 : ℝ → ℝ) (X 0 ω j) *
          (Set.Ioi (μq k)).indicator (1 : ℝ → ℝ) (X 0 ω k) = _
      by_cases hj : μq j < X 0 ω j <;> by_cases hk : μq k < X 0 ω k
      · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hk,
          Set.indicator_of_mem (show X 0 ω ∈ {x : Fin l → ℝ | μq j < x j ∧ μq k < x k}
            from ⟨hj, hk⟩)]
        norm_num
      · rw [Set.indicator_of_mem hj, Set.indicator_of_notMem hk,
          Set.indicator_of_notMem (show X 0 ω ∉ {x : Fin l → ℝ | μq j < x j ∧ μq k < x k}
            from fun h ↦ hk h.2), mul_zero]
      · rw [Set.indicator_of_notMem hj,
          Set.indicator_of_notMem (show X 0 ω ∉ {x : Fin l → ℝ | μq j < x j ∧ μq k < x k}
            from fun h ↦ hj h.1), zero_mul]
      · rw [Set.indicator_of_notMem hj,
          Set.indicator_of_notMem (show X 0 ω ∉ {x : Fin l → ℝ | μq j < x j ∧ μq k < x k}
            from fun h ↦ hj h.1), zero_mul]
    have hS_meas : MeasurableSet {x : Fin l → ℝ | μq j < x j ∧ μq k < x k} :=
      (measurableSet_lt measurable_const (measurable_pi_apply j)).inter
        (measurableSet_lt measurable_const (measurable_pi_apply k))
    have hmap_int : ∫ ω, {x : Fin l → ℝ | μq j < x j ∧ μq k < x k}.indicator (1 : (Fin l → ℝ) → ℝ)
        (X 0 ω) ∂P = H.real {x : Fin l → ℝ | μq j < x j ∧ μq k < x k} := by
      have h := integral_map (hlaw 0).aemeasurable
        (f := {x : Fin l → ℝ | μq j < x j ∧ μq k < x k}.indicator (1 : (Fin l → ℝ) → ℝ))
        (measurable_const.indicator hS_meas).aestronglyMeasurable
      rw [(hlaw 0).map_eq, integral_indicator_one hS_meas] at h
      exact h.symm
    rw [hprod_eq, hmap_int]
    exact quantileCovMatrix_eq_upper H hreg j k
  exact ⟨hV_Lp, hV_mean, hV_cov⟩

/-- The asymptotic covariance matrix `D * Σ * D` of standardized multivariate sample quantiles is
positive semidefinite. -/
theorem posSemidef_quantileScale_mul_cov {l : ℕ} (H : Measure (Fin l → ℝ)) [IsProbabilityMeasure H]
    {p : Fin l → ℝ} (hreg : ∀ j : Fin l, IsSmoothAtQuantile (H.map fun y ↦ y j) (p j)) :
    let D : Matrix (Fin l) (Fin l) ℝ :=
      Matrix.diagonal fun j ↦ (deriv (cdf (H.map fun y ↦ y j))
        ((H.map fun y ↦ y j).quantile (p j)))⁻¹
    (D * quantileCovMatrix H p * D).PosSemidef := by
  intro D
  have hdata := hasLaw_upperExceedIndicatorVector (P := H) (X := fun _ ↦ id)
    (fun _ ↦ HasLaw.id) hreg
  have hS : (quantileCovMatrix H p).PosSemidef := by
    rw [← hdata.2.2]
    exact posSemidef_covMatrix_map hdata.1
  have hD_trans : D.transpose = D := Matrix.diagonal_transpose _
  simpa only [hD_trans] using posSemidef_mul_mul_transpose hS D

/-- **Multivariate Sample Quantile Central Limit Theorem.**
For i.i.d. random vectors `X : ℕ → Ω → (Fin l → ℝ)` with common law `H` whose coordinate
marginals `H_j = H.map (· j)` satisfy `IsSmoothAtQuantile H_j (p j)`, the scaled sample quantile
vector converges in distribution to `multivariateGaussian 0 (D * quantileCovMatrix H p * D)`,
where `D = Matrix.diagonal (fun j ↦ (deriv (cdf H_j) (H_j.quantile (p j)))⁻¹)`. -/
theorem tendstoInDistribution_mvSampleQuantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℕ} {H : Measure (Fin l → ℝ)} [IsProbabilityMeasure H]
    {X : ℕ → Ω → (Fin l → ℝ)} {p : Fin l → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) H P)
    (hreg : ∀ j : Fin l, IsSmoothAtQuantile (H.map fun y ↦ y j) (p j)) :
    let D : Matrix (Fin l) (Fin l) ℝ :=
      Matrix.diagonal fun j ↦ (deriv (cdf (H.map fun y ↦ y j))
        ((H.map fun y ↦ y j).quantile (p j)))⁻¹
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (EuclideanSpace.equiv (Fin l) ℝ).symm fun j ↦
        √(n : ℝ) * (sampleQuantile (fun i ω' ↦ X i ω' j) (p j) n ω -
          (H.map fun y ↦ y j).quantile (p j)))
      atTop (id : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l)) (fun _ ↦ P)
      (multivariateGaussian 0 (D * quantileCovMatrix H p * D)) := by
  intro D
  let μq (j : Fin l) : ℝ := (H.map fun y ↦ y j).quantile (p j)
  let f₀ (j : Fin l) : ℝ := deriv (cdf (H.map fun y ↦ y j)) (μq j)
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin l) := fun i ω ↦
    (EuclideanSpace.equiv (Fin l) ℝ).symm fun j ↦
      (Set.Ioi (μq j)).indicator (1 : ℝ → ℝ) (X i ω j)
  have hV_meas_fn : Measurable (fun x : Fin l → ℝ ↦
      (EuclideanSpace.equiv (Fin l) ℝ).symm fun j ↦
        (Set.Ioi (μq j)).indicator (1 : ℝ → ℝ) (x j)) := by
    refine (EuclideanSpace.equiv (Fin l) ℝ).symm.continuous.measurable.comp ?_
    refine Measurable.of_eval fun j ↦ ?_
    exact (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply j)
  have hV_indep : iIndepFun V P := hindep.comp (fun _ ↦ _) (fun _ ↦ hV_meas_fn)
  have hV_ident (i : ℕ) : IdentDistrib (V i) (V 0) P P :=
    ⟨hV_meas_fn.comp_aemeasurable (hlaw i).aemeasurable,
      hV_meas_fn.comp_aemeasurable (hlaw 0).aemeasurable, by
      have h1 : P.map (V i) = (P.map (X i)).map (fun x : Fin l → ℝ ↦
          (EuclideanSpace.equiv (Fin l) ℝ).symm fun j ↦
            (Set.Ioi (μq j)).indicator (1 : ℝ → ℝ) (x j)) :=
        (AEMeasurable.map_map_of_aemeasurable hV_meas_fn.aemeasurable
          (hlaw i).aemeasurable).symm
      have h2 : P.map (V 0) = (P.map (X 0)).map (fun x : Fin l → ℝ ↦
          (EuclideanSpace.equiv (Fin l) ℝ).symm fun j ↦
            (Set.Ioi (μq j)).indicator (1 : ℝ → ℝ) (x j)) :=
        (AEMeasurable.map_map_of_aemeasurable hV_meas_fn.aemeasurable
          (hlaw 0).aemeasurable).symm
      rw [h1, h2, (hlaw i).map_eq, (hlaw 0).map_eq]⟩
  have hdata := hasLaw_upperExceedIndicatorVector hlaw hreg
  have hV_Lp : MemLp (V 0) 2 P := hdata.1
  have hV_mean : ∫ ω, V 0 ω ∂P = (EuclideanSpace.equiv (Fin l) ℝ).symm (fun j ↦ 1 - p j) :=
    hdata.2.1
  have hV_cov : TauCeti.covMatrix (P.map (V 0)) = quantileCovMatrix H p := hdata.2.2
  have hS : (quantileCovMatrix H p).PosSemidef := by
    rw [← hV_cov]
    exact posSemidef_covMatrix_map hV_Lp
  let Sm : Matrix (Fin l) (Fin l) ℝ := quantileCovMatrix H p
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := multivariateGaussian 0 Sm) (Z := id) hV_indep hV_ident hV_Lp
    (hV_cov ▸ HasLaw.id)
  let L : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    LinearMap.toContinuousLinearMap D.toEuclideanLin
  have hclt_D := hclt.continuous_comp L.continuous
  have hD_trans : D.transpose = D := Matrix.diagonal_transpose _
  have hL_law : (multivariateGaussian 0 Sm).map L = multivariateGaussian 0 (D * Sm * D) := by
    have hcomp : (L : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l)) =
        fun x ↦ D.toEuclideanLin x + 0 := by
      ext x j; simp [L]
    rw [hcomp, TauCeti.Probability.map_affine_multivariateGaussian 0 hS D 0, map_zero, add_zero,
      hD_trans]
  have hclt_D' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ L ((√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P)))
      atTop (id : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l)) (fun _ ↦ P)
      (multivariateGaussian 0 (D * Sm * D)) := by
    refine ⟨hclt_D.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hpm : (⟨(multivariateGaussian 0 Sm).map L, inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin l))) =
        ⟨(multivariateGaussian 0 (D * Sm * D)).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hL_law.trans Measure.map_id.symm)
    simpa only [← hpm, Function.comp_def, id_eq] using hclt_D.tendsto
  let Qn : ℕ → Ω → EuclideanSpace ℝ (Fin l) := fun n ω ↦
    (EuclideanSpace.equiv (Fin l) ℝ).symm fun j ↦
      √(n : ℝ) * (sampleQuantile (fun i ω' ↦ X i ω' j) (p j) n ω - μq j)
  have hQn_meas (n : ℕ) : AEMeasurable (Qn n) P := by
    refine (EuclideanSpace.equiv (Fin l) ℝ).symm.continuous.measurable.comp_aemeasurable ?_
    refine AEMeasurable.of_eval fun j ↦ ?_
    exact ((aemeasurable_sampleQuantile
      (fun i ↦ (measurable_pi_apply j).comp_aemeasurable (hlaw i).aemeasurable) (p j) n).sub_const
      (μq j)).const_mul _
  have hcoord_ae (j : Fin l) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (Qn n ω) j - (L ((√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P))) j) atTop (𝓝 0) := by
    have hX_j_indep : iIndepFun (fun i ω ↦ X i ω j) P :=
      hindep.comp (fun _ (x : Fin l → ℝ) ↦ x j) (fun _ ↦ measurable_pi_apply j)
    have hX_j_law (i : ℕ) : HasLaw (fun ω ↦ X i ω j) (H.map fun y ↦ y j) P :=
      ⟨(measurable_pi_apply j).comp_aemeasurable (hlaw i).aemeasurable, by
        have hcomp : (fun ω ↦ X i ω j) = (fun y : Fin l → ℝ ↦ y j) ∘ X i := rfl
        rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable
          (hlaw i).aemeasurable, (hlaw i).map_eq]⟩
    have hrem := tendsto_bahadur_remainder_zero_ae hX_j_indep hX_j_law (hreg j)
    have hf₀_pos : 0 < f₀ j := (hreg j).deriv_cdf_quantile_pos
    filter_upwards [hrem] with ω hω
    have hscaled := hω.const_mul (f₀ j)⁻¹
    rw [mul_zero] at hscaled
    refine hscaled.congr fun n ↦ ?_
    have hL_eval : (L ((√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P))) j =
        (f₀ j)⁻¹ * ((upperExceedCount (fun i ω' ↦ X i ω' j) (μq j) n ω -
          (n : ℝ) * (1 - p j)) / √(n : ℝ)) := by
      have hsum_j : (∑ k ∈ Finset.range n, V k ω) j =
          upperExceedCount (fun i ω' ↦ X i ω' j) (μq j) n ω := by
        rw [upperExceedCount_def]
        clear hrem hscaled
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          change (∑ k ∈ Finset.range n, V k ω + V n ω) j = _
          rw [PiLp.add_apply, ih]
          rfl
      have hmean_j : ((EuclideanSpace.equiv (Fin l) ℝ).symm (fun k ↦ 1 - p k)) j = 1 - p j := rfl
      change (D.toEuclideanLin ((√(n : ℝ))⁻¹ •
          (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P))).ofLp j = _
      rw [hV_mean, Matrix.toLpLin_apply]
      dsimp only [D]
      rw [WithLp.ofLp_toLp, Matrix.mulVec_diagonal, PiLp.smul_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hsum_j, hmean_j,
        div_eq_mul_inv]
      dsimp only [f₀, μq]
      ring
    have hQn_eval : (Qn n ω) j =
        √(n : ℝ) * (sampleQuantile (fun i ω' ↦ X i ω' j) (p j) n ω - μq j) := rfl
    rw [hL_eval, hQn_eval]
    have hmul_inv : (f₀ j)⁻¹ * (√(n : ℝ) * f₀ j *
        (sampleQuantile (fun i ω' ↦ X i ω' j) (p j) n ω - μq j)) =
        √(n : ℝ) * (sampleQuantile (fun i ω' ↦ X i ω' j) (p j) n ω - μq j) := by
      field_simp [hf₀_pos.ne']
    rw [mul_sub, hmul_inv]
  have hvec_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      Qn n ω - L ((√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P))) atTop (𝓝 0) := by
    have hall := ae_all_iff.mpr hcoord_ae
    filter_upwards [hall] with ω hω
    have hpi : Tendsto (fun n : ℕ ↦ fun j : Fin l ↦
        (Qn n ω - L ((√(n : ℝ))⁻¹ •
          (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P))) j) atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr hω
    have hcont := ((EuclideanSpace.equiv (Fin l) ℝ).symm.continuous.tendsto 0).comp hpi
    have heq : ((EuclideanSpace.equiv (Fin l) ℝ).symm ∘ fun n j ↦
        (Qn n ω - L ((√(n : ℝ))⁻¹ •
          (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P))).ofLp j) =
        fun n ↦ Qn n ω - L ((√(n : ℝ))⁻¹ •
          (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P)) := by
      ext n j; rfl
    rw [heq] at hcont
    simpa only [map_zero] using hcont
  have hdist_conv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ dist (Qn n ω)
        (L ((√(n : ℝ))⁻¹ •
          (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P)))}) atTop (𝓝 0) := by
    intro ε hε
    have hdiff_meas (n : ℕ) : AEStronglyMeasurable (fun ω ↦
        Qn n ω - L ((√(n : ℝ))⁻¹ •
          (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P))) P :=
      ((hQn_meas n).sub (hclt_D.forall_aemeasurable n)).aestronglyMeasurable
    have him := tendstoInMeasure_of_tendsto_ae hdiff_meas hvec_ae
    have h0 := (tendstoInMeasure_iff_norm.mp him) ε hε
    refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0 |>.congr fun n ↦ ?_
    change (P {ω | ε ≤ ‖Qn n ω - L ((√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P)) - 0‖}).toReal = _
    simp only [sub_zero, Measure.real, dist_eq_norm]
  exact tendstoInDistribution_of_tendsto_measure_dist_ge hclt_D' hQn_meas hdist_conv

/-! ### 3. Sharpness Counterexample for `O(log n / n)` Rate -/

/-- Auxiliary lemma: if `U` has law `uniformMeasure 0 1` and `U ⟂ᵢ[P] W`, then for every `δ ≥ 0`,
`P.real {ω | |U ω - W ω| < δ} ≤ 2 * δ`. -/
private lemma measureReal_abs_sub_lt_of_indep_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U W : Ω → ℝ}
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hW : AEMeasurable W P) (hind : IndepFun U W P) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | |U ω - W ω| < δ} ≤ 2 * δ := by
  let ν : Measure ℝ := P.map W
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hW).mpr inferInstance
  have hprod : HasLaw (fun ω ↦ (U ω, W ω)) ((TauCeti.Probability.uniformMeasure 0 1).prod ν) P :=
    (indepFun_iff_hasLaw_prodMk_prod hU ⟨hW, rfl⟩).mp hind
  let S : Set (ℝ × ℝ) := {z | |z.1 - z.2| < δ}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
      measurable_const
  have hpre : {ω | |U ω - W ω| < δ} = (fun ω ↦ (U ω, W ω)) ⁻¹' S := rfl
  rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable hprod.aemeasurable hS_meas,
    hprod.map_eq, Measure.prod_apply_symm hS_meas]
  have hsec (w : ℝ) : TauCeti.Probability.uniformMeasure 0 1 {u | (w, u) ∈ Prod.swap ⁻¹' S} ≤
      ENNReal.ofReal (2 * δ) := by
    have hset : {u : ℝ | (w, u) ∈ Prod.swap ⁻¹' S} ⊆ Set.Icc (w - δ) (w + δ) := fun u hu ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.swap_prod_mk, S] at hu
      have := abs_lt.mp hu
      exact ⟨by linarith, by linarith⟩
    have hvol : TauCeti.Probability.uniformMeasure 0 1 (Set.Icc (w - δ) (w + δ)) ≤
        ENNReal.ofReal (2 * δ) := by
      rw [TauCeti.Probability.uniformMeasure_apply,
        show (1 : ℝ) - 0 = 1 by norm_num, ENNReal.ofReal_one, inv_one, one_mul]
      calc volume (Set.Icc (w - δ) (w + δ) ∩ Set.Ioc 0 1)
          ≤ volume (Set.Icc (w - δ) (w + δ)) := measure_mono Set.inter_subset_left
        _ = ENNReal.ofReal ((w + δ) - (w - δ)) := Real.volume_Icc
        _ = ENNReal.ofReal (2 * δ) := by ring_nf
    exact (measure_mono hset).trans hvol
  have hlint : ∫⁻ w : ℝ, TauCeti.Probability.uniformMeasure 0 1 {u | (w, u) ∈ Prod.swap ⁻¹' S} ∂ν ≤
      ENNReal.ofReal (2 * δ) := by
    calc ∫⁻ w : ℝ, TauCeti.Probability.uniformMeasure 0 1 {u | (w, u) ∈ Prod.swap ⁻¹' S} ∂ν
        ≤ ∫⁻ _w : ℝ, ENNReal.ofReal (2 * δ) ∂ν := lintegral_mono fun w ↦ hsec w
      _ = ENNReal.ofReal (2 * δ) * ν Set.univ := lintegral_const _
      _ = ENNReal.ofReal (2 * δ) := by rw [measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

/-- Auxiliary lemma: if `P (E n) → 1` along `atTop` and each `E n` is `NullMeasurableSet`, then
`P (limsup E atTop) = 1`. -/
private lemma measure_limsup_atTop_eq_one_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} (hmeas : ∀ n, NullMeasurableSet (E n) P)
    (htend : Tendsto (fun n ↦ P (E n)) atTop (𝓝 1)) :
    P (limsup E atTop) = 1 := by
  let U : ℕ → Set Ω := fun N ↦ ⋂ n ≥ N, (E n)ᶜ
  have hU_zero (N : ℕ) : P (U N) = 0 := by
    have hle : ∀ n ≥ N, P (U N) ≤ P ((E n)ᶜ) := fun n hn ↦
      measure_mono (Set.iInter₂_subset n hn)
    have hEc : Tendsto (fun n ↦ P ((E n)ᶜ)) atTop (𝓝 0) := by
      have heq : (fun n ↦ P ((E n)ᶜ)) = fun n ↦ 1 - P (E n) := by
        ext n
        exact prob_compl_eq_one_sub₀ (hmeas n)
      rw [heq]
      have hsub := ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto 1).comp htend
      simpa only [Function.comp_def, tsub_self] using hsub
    have hle_zero : P (U N) ≤ 0 := ge_of_tendsto hEc (eventually_atTop.mpr ⟨N, hle⟩)
    exact le_antisymm hle_zero (bot_le : (0 : ℝ≥0∞) ≤ _)
  have hcompl : (limsup E atTop)ᶜ = ⋃ N : ℕ, U N := by
    rw [limsup_eq_iInf_iSup_of_nat]
    ext ω
    simp [U]
  have hcompl_zero : P ((limsup E atTop)ᶜ) = 0 := by
    rw [hcompl, measure_iUnion_null_iff]
    exact hU_zero
  have hls_meas : NullMeasurableSet (limsup E atTop) P := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact NullMeasurableSet.iInter fun N ↦ NullMeasurableSet.iUnion fun n ↦
      NullMeasurableSet.iUnion fun _ ↦ hmeas n
  exact (prob_compl_eq_zero_iff₀ hls_meas).mp hcompl_zero

/-- **Sharpness Counterexample to the `O(log n / n)` Rate.**
For i.i.d. standard uniform random variables `X : ℕ → Ω → ℝ` (`uniformMeasure 0 1`) and
`p = 1 / 2` (so `ξ = 1 / 2` and `f₀ = 1`), the Bahadur remainder fails to be `O(log n / n)`:
for every `C > 0`, the event that the remainder is at least `C * log n / n` for infinitely many `n`
has probability `1`. -/
theorem bahadur_log_div_n_rate_false_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∀ C > 0, P {ω | ∀ N : ℕ, ∃ n ≥ N,
      C * Real.log (n : ℝ) / (n : ℝ) ≤
        |√(n : ℝ) * (sampleQuantile X (1 / 2) n ω - 1 / 2) -
          (upperExceedCount X (1 / 2) n ω - (n : ℝ) * (1 / 2)) / √(n : ℝ)|} = 1 := by
  intro C hC
  have hp_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let R (n : ℕ) (ω : Ω) : ℝ :=
    √(n : ℝ) * (sampleQuantile X (1 / 2) n ω - 1 / 2) -
      (upperExceedCount X (1 / 2) n ω - (n : ℝ) * (1 / 2)) / √(n : ℝ)
  have hR_meas (n : ℕ) : AEMeasurable (R n) P := by
    have hY := aemeasurable_sampleQuantile (fun i ↦ (hlaw i).aemeasurable) (1 / 2) n
    have hZ := aemeasurable_upperExceedCount (fun i ↦ (hlaw i).aemeasurable) (1 / 2) n
    exact ((hY.sub_const _).const_mul _).sub ((hZ.sub_const _).div_const _)
  let E (n : ℕ) : Set Ω := {ω | C * Real.log (n : ℝ) / (n : ℝ) ≤ |R n ω|}
  have hE_meas (n : ℕ) : NullMeasurableSet (E n) P :=
    nullMeasurableSet_le aemeasurable_const (hR_meas n).norm
  have hEc_tend : Tendsto (fun n : ℕ ↦ P.real (E n)ᶜ) atTop (𝓝 0) := by
    have hbound : ∀ᶠ n : ℕ in atTop,
        P.real (E n)ᶜ ≤ 4 * C * Real.log (n : ℝ) / √(n : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hn_pos : 0 < n := by omega
      have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR_pos
      let δ : ℝ := C * Real.log (n : ℝ) / ((n : ℝ) * √(n : ℝ))
      have hδ_nn : 0 ≤ δ := by
        have h2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
        dsimp only [δ]
        positivity
      have hEc_sub : (E n)ᶜ ⊆ ⋃ j ∈ Finset.range n,
          {ω | |X j ω - upperExceedCount X (1 / 2) n ω / (n : ℝ)| < δ} := by
        intro ω hω
        simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
        have hY_mem : ∃ j : Fin n, sampleQuantile X (1 / 2) n ω = X j ω := by
          rw [sampleQuantile_eq_orderStatistic X hn_pos hp_mem ω, TauCeti.orderStatistic_def]
          exact ⟨_, rfl⟩
        rcases hY_mem with ⟨j, hj⟩
        have hR_eq : R n ω =
            √(n : ℝ) * (X j ω - upperExceedCount X (1 / 2) n ω / (n : ℝ)) := by
          dsimp only [R]
          rw [hj]
          have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR_pos.le
          field_simp [hsqrt_pos.ne', hnR_pos.ne']
          rw [hsq]
          ring
        rw [hR_eq, abs_mul, abs_of_pos hsqrt_pos, ← lt_div_iff₀' hsqrt_pos] at hω
        have hdiv : C * Real.log (n : ℝ) / (n : ℝ) / √(n : ℝ) = δ := by
          dsimp only [δ]; ring
        rw [hdiv] at hω
        exact Set.mem_biUnion (Finset.mem_range.mpr j.isLt) hω
      let Z_omit (j : ℕ) (ω : Ω) : ℝ :=
        ∑ i ∈ (Finset.range n).erase j,
          (Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (X i ω)
      let W (j : ℕ) (ω : Ω) : ℝ := Z_omit j ω / (n : ℝ)
      have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
          P.real {ω | |X j ω - upperExceedCount X (1 / 2) n ω / (n : ℝ)| < δ} ≤ 4 * δ := by
        have hW_meas : AEMeasurable (W j) P := by
          refine (Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_).div_const _
          exact (measurable_const.indicator measurableSet_Ioi).comp_aemeasurable
            (hlaw i).aemeasurable
        have hW_indep : IndepFun (X j) (W j) P := by
          have hj_not : j ∉ (Finset.range n).erase j := Finset.notMem_erase j _
          let s : Finset ℕ := (Finset.range n).erase j
          have hmeas_all (i : ℕ) : AEMeasurable (X i) P := (hlaw i).aemeasurable
          have hdisj : Disjoint ({j} : Finset ℕ) s :=
            Finset.disjoint_singleton_left.mpr hj_not
          have hbase : IndepFun (fun ω (i : ({j} : Finset ℕ)) ↦ X i ω)
              (fun ω (i : s) ↦ X i ω) P :=
            hindep.indepFun_finset₀ {j} s hdisj hmeas_all
          let f₁ : (({j} : Finset ℕ) → ℝ) → ℝ := fun v ↦ v ⟨j, Finset.mem_singleton_self j⟩
          let f₂ : (s → ℝ) → ℝ := fun v ↦
            (∑ i : s, (Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (v i)) / (n : ℝ)
          have hf₁ : Measurable f₁ := measurable_pi_apply _
          have hf₂ : Measurable f₂ :=
            (Finset.measurable_sum Finset.univ fun i _ ↦
              (measurable_const.indicator measurableSet_Ioi).comp
                (measurable_pi_apply i)).div_const _
          have hcomp := hbase.comp hf₁ hf₂
          have h1 : (f₁ ∘ fun ω (i : ({j} : Finset ℕ)) ↦ X i ω) = X j := rfl
          have h2 : (f₂ ∘ fun ω (i : s) ↦ X i ω) = W j := by
            ext ω
            dsimp only [f₂, Function.comp_apply, W, Z_omit, s]
            congr 1
            exact Finset.sum_coe_sort ((Finset.range n).erase j)
              (fun i ↦ (Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (X i ω))
          rwa [h1, h2] at hcomp
        have hsub_union :
            {ω | |X j ω - upperExceedCount X (1 / 2) n ω / (n : ℝ)| < δ} ⊆
              {ω | |X j ω - W j ω| < δ} ∪ {ω | |X j ω - (W j ω + 1 / (n : ℝ))| < δ} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
          have hZ_eq : upperExceedCount X (1 / 2) n ω =
              Z_omit j ω + (Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (X j ω) := by
            rw [upperExceedCount_def, ← Finset.add_sum_erase _ _ hj, add_comm]
          rw [hZ_eq] at hω
          by_cases hx : 1 / 2 < X j ω
          · right
            have hind1 : (Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (X j ω) = 1 := by
              rw [Set.indicator_of_mem hx, Pi.one_apply]
            rw [hind1, add_div] at hω
            exact hω
          · left
            have hind0 : (Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (X j ω) = 0 :=
              Set.indicator_of_notMem (show X j ω ∉ Set.Ioi (1 / 2 : ℝ) from hx) _
            rw [hind0, add_zero] at hω
            exact hω
        have hW1_indep : IndepFun (X j) (fun ω ↦ W j ω + 1 / (n : ℝ)) P :=
          hW_indep.comp measurable_id (measurable_id.add_const _)
        have hW1_meas : AEMeasurable (fun ω ↦ W j ω + 1 / (n : ℝ)) P :=
          hW_meas.add_const _
        have hb1 : P.real {ω | |X j ω - W j ω| < δ} ≤ 2 * δ :=
          measureReal_abs_sub_lt_of_indep_uniform (hlaw j) hW_meas hW_indep hδ_nn
        have hb2 : P.real {ω | |X j ω - (W j ω + 1 / (n : ℝ))| < δ} ≤ 2 * δ :=
          measureReal_abs_sub_lt_of_indep_uniform (hlaw j) hW1_meas hW1_indep hδ_nn
        calc P.real {ω | |X j ω - upperExceedCount X (1 / 2) n ω / (n : ℝ)| < δ}
            ≤ P.real ({ω | |X j ω - W j ω| < δ} ∪ {ω | |X j ω - (W j ω + 1 / (n : ℝ))| < δ}) :=
              measureReal_mono hsub_union (measure_ne_top P _)
          _ ≤ P.real {ω | |X j ω - W j ω| < δ} +
                P.real {ω | |X j ω - (W j ω + 1 / (n : ℝ))| < δ} := measureReal_union_le _ _
          _ ≤ 2 * δ + 2 * δ := add_le_add hb1 hb2
          _ = 4 * δ := by ring
      calc P.real (E n)ᶜ
          ≤ P.real (⋃ j ∈ Finset.range n,
              {ω | |X j ω - upperExceedCount X (1 / 2) n ω / (n : ℝ)| < δ}) :=
            measureReal_mono hEc_sub (measure_ne_top P _)
        _ ≤ ∑ j ∈ Finset.range n,
              P.real {ω | |X j ω - upperExceedCount X (1 / 2) n ω / (n : ℝ)| < δ} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _j ∈ Finset.range n, 4 * δ := Finset.sum_le_sum hterm
        _ = (n : ℝ) * (4 * δ) := by simp
        _ = 4 * C * Real.log (n : ℝ) / √(n : ℝ) := by
            dsimp only [δ]; field_simp [hnR_pos.ne']
    have hlim : Tendsto (fun n : ℕ ↦ 4 * C * Real.log (n : ℝ) / √(n : ℝ)) atTop (𝓝 0) := by
      have ho : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
          tendsto_natCast_atTop_atTop
      have heq : (fun n : ℕ ↦ 4 * C * Real.log (n : ℝ) / √(n : ℝ)) =
          fun n : ℕ ↦ (4 * C) * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by
        ext n; rw [Real.sqrt_eq_rpow]; ring
      rw [heq]
      simpa using ho.const_mul (4 * C)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
  have hE_tend : Tendsto (fun n : ℕ ↦ P (E n)) atTop (𝓝 1) := by
    have hEc_enn : Tendsto (fun n : ℕ ↦ P (E n)ᶜ) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ P (E n)ᶜ) = fun n ↦ ENNReal.ofReal (P.real (E n)ᶜ) := by
        ext n; rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [heq]
      have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp hEc_tend
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h0
    have heq : (fun n : ℕ ↦ P (E n)) = fun n ↦ 1 - P (E n)ᶜ := by
      ext n
      have h1 := prob_compl_eq_one_sub₀ (hE_meas n).compl
      rwa [compl_compl] at h1
    rw [heq]
    have h1 := ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto 0).comp hEc_enn
    simpa only [Function.comp_def, tsub_zero] using h1
  have hls := measure_limsup_atTop_eq_one_of_tendsto hE_meas hE_tend
  have hset_eq : {ω | ∀ N : ℕ, ∃ n ≥ N,
      C * Real.log (n : ℝ) / (n : ℝ) ≤
        |√(n : ℝ) * (sampleQuantile X (1 / 2) n ω - 1 / 2) -
          (upperExceedCount X (1 / 2) n ω - (n : ℝ) * (1 / 2)) / √(n : ℝ)|} =
      limsup E atTop := by
    rw [limsup_eq_iInf_iSup_of_nat]
    ext ω
    simp [E, R]
  rwa [hset_eq]

end ProbabilityTheory
