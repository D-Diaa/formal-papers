module

public import PaperLib.Statistics.Asymptotic.SalicruTest
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Multivariate Salicrú Divergence Tests, Independent Two-Sample Differences, and Confidence Duality

This module extends `PaperLib.Statistics.Asymptotic.SalicruTest` to finite-dimensional Euclidean
parameter spaces `EuclideanSpace ℝ κ`, one-sample divergence statistics, independent two-sample
product spaces without sample-ratio convergence assumptions, complex-plane isometric transport, and
multivariate dual confidence regions:

1. **One-sample Salicrú statistic and harmonic-ratio bridge**: `oneSampleDivergenceStat` defines
   $2 N v \, d(\theta_1, \theta_2)$ with vanishing/symmetry/nonnegativity lemmas, exact
   factorization of `twoSampleDivergenceStat`, and $N_2(i) / (N_1(i) + N_2(i)) \to 1$ when
   $N_1(i) / N_2(i) \to 0$ and $N_2(i) > 0$.
2. **Independent two-sample Gaussian scaled-difference theorems without ratio limits**: on
   `(P₁ i).prod (P₂ i)`, if `√(N₁ i) • (θ₁ i - θ₀)` and `√(N₂ i) • (θ₂ i - θ₀)` converge in
   distribution to `multivariateGaussian 0 S` (`S.PosSemidef`) as `N₁ i, N₂ i → ∞`, then
   `√((N₁ i * N₂ i) / (N₁ i + N₂ i)) • (θ₁ i ω.1 - θ₂ i ω.2)` converges in distribution to the
   same law with **no** convergence assumption on `N₁ i / (N₁ i + N₂ i)`, together with univariate
   real counterparts and the one-shot univariate product $\chi^2_1$ theorem.
3. **Multivariate quadratic-remainder $\chi^2_{|\kappa|}$ limit theorems and confidence duality**:
   when `D` vanishes on the diagonal near `θ₀` and has off-diagonal expansion
   `(2 * v)⁻¹ * mahalanobisForm S` (`S.PosDef`), both `twoSampleDivergenceStat` (general and
   product) and `oneSampleDivergenceStat` converge in distribution to
   `TauCeti.Probability.chiSquaredMeasure (Fintype.card κ)` with level-`α` calibration and
   asymptotic `(1 - α)` coverage of dual confidence regions.
4. **Complex-plane isometric bridge and active witness**: `complexEuclideanEquiv` gives
   `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`, and
   `exists_tendstoInDistribution_twoSampleDivergenceStat_prod_chiSquared_two_witness` instantiates
   the product theorem on `EuclideanSpace ℝ (Fin 2)` with non-diagonal covariance and oscillating
   sample-size ratios.

## Main declarations

* `ProbabilityTheory.oneSampleDivergenceStat`,
  `ProbabilityTheory.twoSampleDivergenceStat_eq_div_mul_oneSampleDivergenceStat`,
  `ProbabilityTheory.tendsto_div_add_eq_one_of_tendsto_div_zero`,
  `ProbabilityTheory.tendsto_sqrt_div_add_eq_one_of_tendsto_div_zero`
* `ProbabilityTheory.tendstoInDistribution_twoSample_sub_multivariateGaussian`,
  `ProbabilityTheory.tendstoInDistribution_twoSample_sub_of_gaussianReal`,
  `ProbabilityTheory.tendstoInDistribution_twoSample_sub_gaussianReal`,
  `ProbabilityTheory.tendstoInDistribution_twoSampleDivergenceStat_prod_chiSquared_one`
* `ProbabilityTheory.tendsto_measureReal_abs_twoSampleDivergenceStat_sub_mahalanobisForm_ge`,
  `ProbabilityTheory.tendstoInDistribution_twoSampleDivergenceStat_chiSquared`
* `ProbabilityTheory.tendsto_measureReal_le_chiSquaredQuantile_twoSampleDivergenceStat_multivariate`
* `ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile_twoSampleDivergenceStat_multivariate`
* `ProbabilityTheory.tendstoInDistribution_twoSampleDivergenceStat_prod_chiSquared`,
  `ProbabilityTheory.tendsto_measureReal_le_chiSquaredQuantile_twoSampleDivergenceStat_prod`,
  `ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile_twoSampleDivergenceStat_prod`
* `ProbabilityTheory.tendsto_measureReal_abs_oneSampleDivergenceStat_sub_mahalanobisForm_ge`,
  `ProbabilityTheory.tendstoInDistribution_oneSampleDivergenceStat_chiSquared`,
  `ProbabilityTheory.tendsto_measureReal_le_chiSquaredQuantile_oneSampleDivergenceStat`,
  `ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile_oneSampleDivergenceStat`,
  `ProbabilityTheory.tendsto_measureReal_mem_dualConfidenceRegion_oneSampleDivergenceStat`,
  `tendsto_measureReal_mem_dualConfidenceRegion_twoSampleDivergenceStat_multivariate`
* `ProbabilityTheory.complexEuclideanEquiv`,
  `ProbabilityTheory.tendstoInDistribution_complexEuclideanEquiv_iff`,
  `exists_tendstoInDistribution_twoSampleDivergenceStat_prod_chiSquared_two_witness`

## References

* M. Salicrú, D. Morales, M. L. Menéndez, and L. Pardo, *On the applications of divergence type
  measures in testing statistical hypotheses*, J. Multivariate Anal. 51 (1994), 372–391.
* L. Pardo, *Statistical Inference Based on Divergence Measures*, Chapman & Hall/CRC, 2006.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. One-Sample Salicrú Divergence Statistic and Two-Sample Ratio Bridge -/

section OneSampleStatAndRatioBridge

/-- The one-sample Salicrú divergence test statistic $2 N v \, d(\theta_1, \theta_2)$ comparing a
parameter estimate `θ₁ : Θ` from a sample of size `N : ℕ` against `θ₂ : Θ` with scaling constant
`v : ℝ` and divergence contrast `d : Θ → Θ → ℝ`. -/
def oneSampleDivergenceStat {Θ : Type*} (N : ℕ) (v : ℝ) (d : Θ → Θ → ℝ) (θ₁ θ₂ : Θ) : ℝ :=
  2 * (N : ℝ) * v * d θ₁ θ₂

/-- Definitional unfolding of `ProbabilityTheory.oneSampleDivergenceStat`. -/
lemma oneSampleDivergenceStat_def {Θ : Type*} (N : ℕ) (v : ℝ) (d : Θ → Θ → ℝ) (θ₁ θ₂ : Θ) :
    oneSampleDivergenceStat N v d θ₁ θ₂ = 2 * (N : ℝ) * v * d θ₁ θ₂ := rfl

/-- When the sample size vanishes, `oneSampleDivergenceStat` equals `0`. -/
@[simp, grind =]
lemma oneSampleDivergenceStat_zero_left {Θ : Type*} (v : ℝ) (d : Θ → Θ → ℝ) (θ₁ θ₂ : Θ) :
    oneSampleDivergenceStat 0 v d θ₁ θ₂ = 0 := by
  simp [oneSampleDivergenceStat_def]

/-- When the scaling constant vanishes, `oneSampleDivergenceStat` equals `0`. -/
@[simp, grind =]
lemma oneSampleDivergenceStat_zero_scale {Θ : Type*} (N : ℕ) (d : Θ → Θ → ℝ) (θ₁ θ₂ : Θ) :
    oneSampleDivergenceStat N 0 d θ₁ θ₂ = 0 := by
  simp [oneSampleDivergenceStat_def]

/-- On identical parameter values where `d θ θ = 0`, `oneSampleDivergenceStat` vanishes. -/
@[simp]
lemma oneSampleDivergenceStat_self {Θ : Type*} (N : ℕ) (v : ℝ) {d : Θ → Θ → ℝ} {θ : Θ}
    (hd : d θ θ = 0) : oneSampleDivergenceStat N v d θ θ = 0 := by
  simp [oneSampleDivergenceStat_def, hd]

/-- Symmetry of `oneSampleDivergenceStat` whenever `d θ₁ θ₂ = d θ₂ θ₁`. -/
lemma oneSampleDivergenceStat_comm {Θ : Type*} (N : ℕ) (v : ℝ) {d : Θ → Θ → ℝ} {θ₁ θ₂ : Θ}
    (hd : d θ₁ θ₂ = d θ₂ θ₁) :
    oneSampleDivergenceStat N v d θ₁ θ₂ = oneSampleDivergenceStat N v d θ₂ θ₁ := by
  rw [oneSampleDivergenceStat_def, oneSampleDivergenceStat_def, hd]

/-- Nonnegativity of `oneSampleDivergenceStat` whenever `0 ≤ v` and `0 ≤ d θ₁ θ₂`. -/
lemma oneSampleDivergenceStat_nonneg {Θ : Type*} (N : ℕ) {v : ℝ} {d : Θ → Θ → ℝ} {θ₁ θ₂ : Θ}
    (hv : 0 ≤ v) (hd : 0 ≤ d θ₁ θ₂) :
    0 ≤ oneSampleDivergenceStat N v d θ₁ θ₂ := by
  rw [oneSampleDivergenceStat_def]; positivity

/-- Exact harmonic-ratio factorization relating `twoSampleDivergenceStat` to
`oneSampleDivergenceStat`: for all `N₁, N₂ : ℕ`,
`twoSampleDivergenceStat N₁ N₂ v d θ₁ θ₂ = (N₂ / (N₁ + N₂)) * oneSampleDivergenceStat N₁ v d θ₁ θ₂`.
-/
lemma twoSampleDivergenceStat_eq_div_mul_oneSampleDivergenceStat {Θ : Type*} (N₁ N₂ : ℕ) (v : ℝ)
    (d : Θ → Θ → ℝ) (θ₁ θ₂ : Θ) :
    twoSampleDivergenceStat N₁ N₂ v d θ₁ θ₂ =
      ((N₂ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ))) * oneSampleDivergenceStat N₁ v d θ₁ θ₂ := by
  rw [twoSampleDivergenceStat_def, oneSampleDivergenceStat_def, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- **Large-reference-sample harmonic ratio limit**: if `0 < N₂ i` eventually along `l` and
`(N₁ i : ℝ) / (N₂ i : ℝ) → 0` along `l`, then `(N₂ i : ℝ) / ((N₁ i : ℝ) + (N₂ i : ℝ)) → 1` along
`l`. -/
theorem tendsto_div_add_eq_one_of_tendsto_div_zero {ι : Type*} {l : Filter ι} {N₁ N₂ : ι → ℕ}
    (hN₂ : ∀ᶠ i in l, 0 < N₂ i)
    (hratio : Tendsto (fun i ↦ (N₁ i : ℝ) / (N₂ i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ (N₂ i : ℝ) / ((N₁ i : ℝ) + (N₂ i : ℝ))) l (𝓝 1) := by
  have hinv : Tendsto (fun i ↦ ((N₁ i : ℝ) / (N₂ i : ℝ) + 1)⁻¹) l (𝓝 1) := by
    simpa using (hratio.add (tendsto_const_nhds (x := (1 : ℝ)))).inv₀ (by norm_num)
  refine hinv.congr' ?_
  filter_upwards [hN₂] with i hi
  have hN₂_pos : (0 : ℝ) < (N₂ i : ℝ) := Nat.cast_pos.mpr hi
  have hsum_pos : (0 : ℝ) < (N₁ i : ℝ) + (N₂ i : ℝ) := by positivity
  field_simp [hN₂_pos.ne', hsum_pos.ne']

/-- Square-root companion to `ProbabilityTheory.tendsto_div_add_eq_one_of_tendsto_div_zero`: if
`0 < N₂ i` eventually along `l` and `(N₁ i : ℝ) / (N₂ i : ℝ) → 0`, then
`√((N₂ i : ℝ) / ((N₁ i : ℝ) + (N₂ i : ℝ))) → 1` along `l`. -/
theorem tendsto_sqrt_div_add_eq_one_of_tendsto_div_zero {ι : Type*} {l : Filter ι}
    {N₁ N₂ : ι → ℕ} (hN₂ : ∀ᶠ i in l, 0 < N₂ i)
    (hratio : Tendsto (fun i ↦ (N₁ i : ℝ) / (N₂ i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ √((N₂ i : ℝ) / ((N₁ i : ℝ) + (N₂ i : ℝ)))) l (𝓝 1) := by
  rw [← Real.sqrt_one]
  exact (Real.continuous_sqrt.tendsto 1).comp
    (tendsto_div_add_eq_one_of_tendsto_div_zero hN₂ hratio)

end OneSampleStatAndRatioBridge

/-! ### 2. Independent Two-Sample Gaussian Scaled-Difference Theorems -/

section TwoSampleGaussianDifference

private lemma harmonic_smul_sub_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N₁ N₂ : ℕ) (x y z : E) :
    √(((N₁ : ℝ) * (N₂ : ℝ)) / ((N₁ : ℝ) + (N₂ : ℝ))) • (x - y) =
      √((N₂ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ))) • (√(N₁ : ℝ) • (x - z)) -
        √((N₁ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ))) • (√(N₂ : ℝ) • (y - z)) := by
  have ha : √((N₂ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ))) * √(N₁ : ℝ) =
      √(((N₁ : ℝ) * (N₂ : ℝ)) / ((N₁ : ℝ) + (N₂ : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_eq_mul_div, mul_comm]
  have hb : √((N₁ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ))) * √(N₂ : ℝ) =
      √(((N₁ : ℝ) * (N₂ : ℝ)) / ((N₁ : ℝ) + (N₂ : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_eq_mul_div]
  rw [smul_smul, smul_smul, ha, hb, ← smul_sub, sub_sub_sub_cancel_right]

private lemma map_prod_fst_comp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure ν] {f : Ω₁ → E} (hf : AEMeasurable f μ) :
    (μ.prod ν).map (fun ω : Ω₁ × Ω₂ ↦ f ω.1) = μ.map f := by
  have hmp := measurePreserving_fst (μ := μ) (ν := ν)
  have hf' : AEMeasurable f ((μ.prod ν).map Prod.fst) := by rwa [hmp.map_eq]
  change (μ.prod ν).map (f ∘ Prod.fst) = μ.map f
  rw [← AEMeasurable.map_map_of_aemeasurable hf' measurable_fst.aemeasurable, hmp.map_eq]

private lemma map_prod_snd_comp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : Ω₂ → E} (hg : AEMeasurable g ν) :
    (μ.prod ν).map (fun ω : Ω₁ × Ω₂ ↦ g ω.2) = ν.map g := by
  have hmp := measurePreserving_snd (μ := μ) (ν := ν)
  have hg' : AEMeasurable g ((μ.prod ν).map Prod.snd) := by rwa [hmp.map_eq]
  change (μ.prod ν).map (g ∘ Prod.snd) = ν.map g
  rw [← AEMeasurable.map_map_of_aemeasurable hg' measurable_snd.aemeasurable, hmp.map_eq]

private lemma aemeasurable_prod_fst_comp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace E] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure ν] {f : Ω₁ → E} (hf : AEMeasurable f μ) :
    AEMeasurable (fun ω : Ω₁ × Ω₂ ↦ f ω.1) (μ.prod ν) :=
  hf.comp_quasiMeasurePreserving (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving

private lemma aemeasurable_prod_snd_comp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace E] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : Ω₂ → E} (hg : AEMeasurable g ν) :
    AEMeasurable (fun ω : Ω₁ × Ω₂ ↦ g ω.2) (μ.prod ν) :=
  hg.comp_quasiMeasurePreserving (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving

private lemma sqrt_div_add_mem_Icc (N₁ N₂ : ℕ) :
    √((N₂ : ℝ) / ((N₁ : ℝ) + (N₂ : ℝ))) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ (N₁ : ℝ) + (N₂ : ℝ)) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_left (Nat.cast_nonneg N₁))

private lemma tendsto_measureReal_dist_const_ge {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : (i : ι) → Measure (Ω i))
    {l : Filter ι} {c : ι → ℝ} {γ : ℝ} (hc : Tendsto c l (𝓝 γ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real (Set.ofPred fun _ : Ω i ↦ ε ≤ dist (c i) γ)) l (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc.eventually (Metric.ball_mem_nhds γ hε)] with i hi
  have hempty : (Set.ofPred fun _ : Ω i ↦ ε ≤ dist (c i) γ) = ∅ :=
    eq_empty_of_forall_notMem fun _ (hω : ε ≤ dist (c i) γ) ↦
      not_le_of_gt (Metric.mem_ball.mp hi) hω
  rw [hempty, measureReal_empty]

private lemma tendstoInDistribution_const_mul_seq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → ℝ} {c : ℕ → ℝ} {γ : ℝ} {v : ℝ≥0}
    (hX : TendstoInDistribution X atTop (id : ℝ → ℝ) P (gaussianReal 0 v))
    (hc : Tendsto c atTop (𝓝 γ)) :
    TendstoInDistribution (fun n ω ↦ c n * X n ω) atTop (fun x : ℝ ↦ γ * x) P
      (gaussianReal 0 v) :=
  hX.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := γ) (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
    (continuous_snd.mul continuous_fst) (fun _ ↦ aemeasurable_const)
    (fun _ hε ↦ tendsto_measureReal_dist_const_ge P hc hε)

private lemma tendstoInDistribution_twoSample_linear_comb_gaussianReal
    {ι : Type*} {Ω₁ Ω₂ : ι → Type*} [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {P₁ : (i : ι) → Measure (Ω₁ i)} [∀ i, IsProbabilityMeasure (P₁ i)]
    {P₂ : (i : ι) → Measure (Ω₂ i)} [∀ i, IsProbabilityMeasure (P₂ i)]
    {l : Filter ι} [l.IsCountablyGenerated] {N₁ N₂ : ι → ℕ}
    {U : (i : ι) → Ω₁ i → ℝ} {V : (i : ι) → Ω₂ i → ℝ} {v : ℝ≥0}
    (hN_pos : ∀ᶠ i in l, 0 < (N₁ i : ℝ) + (N₂ i : ℝ))
    (hU : TendstoInDistribution U l (id : ℝ → ℝ) P₁ (gaussianReal 0 v))
    (hV : TendstoInDistribution V l (id : ℝ → ℝ) P₂ (gaussianReal 0 v)) :
    TendstoInDistribution
      (fun i (ω : Ω₁ i × Ω₂ i) ↦
        √((N₂ i : ℝ) / ((N₁ i : ℝ) + (N₂ i : ℝ))) * U i ω.1 -
          √((N₁ i : ℝ) / ((N₁ i : ℝ) + (N₂ i : ℝ))) * V i ω.2)
      l (id : ℝ → ℝ) (fun i ↦ (P₁ i).prod (P₂ i)) (gaussianReal 0 v) := by
  let a : ι → ℝ := fun i ↦ √((N₂ i : ℝ) / ((N₁ i : ℝ) + (N₂ i : ℝ)))
  let b : ι → ℝ := fun i ↦ √((N₁ i : ℝ) / ((N₁ i : ℝ) + (N₂ i : ℝ)))
  have hW_aem (i : ι) : AEMeasurable
      (fun ω : Ω₁ i × Ω₂ i ↦ a i * U i ω.1 - b i * V i ω.2) ((P₁ i).prod (P₂ i)) :=
    ((aemeasurable_prod_fst_comp (hU.forall_aemeasurable i)).const_mul (a i)).sub
      ((aemeasurable_prod_snd_comp (hV.forall_aemeasurable i)).const_mul (b i))
  rw [tendstoInDistribution_iff_forall_seq_tendsto hW_aem aemeasurable_id]
  intro s hs
  refine TendstoInDistribution.of_tendsto_charFun (fun n ↦ hW_aem (s n)) aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id]
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hmem (m : ℕ) : (a (s (ns m)), b (s (ns m))) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    refine ⟨sqrt_div_add_mem_Icc (N₁ (s (ns m))) (N₂ (s (ns m))), ?_⟩
    dsimp [b]; rw [add_comm]
    exact sqrt_div_add_mem_Icc (N₂ (s (ns m))) (N₁ (s (ns m)))
  obtain ⟨⟨α, β⟩, -, ms, hms_mono, hms_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem
  let φ : ℕ → ℕ := fun k ↦ ns (ms k)
  have hsφ : Tendsto (fun k ↦ s (φ k)) atTop l := hs.comp (hns.comp hms_mono.tendsto_atTop)
  have ha_lim : Tendsto (fun k ↦ a (s (φ k))) atTop (𝓝 α) :=
    (continuous_fst.tendsto (α, β)).comp hms_lim
  have hb_lim : Tendsto (fun k ↦ b (s (φ k))) atTop (𝓝 β) :=
    (continuous_snd.tendsto (α, β)).comp hms_lim
  have hsq_one : α ^ 2 + β ^ 2 = 1 := by
    have h_ev : Tendsto (fun k ↦ a (s (φ k)) ^ 2 + b (s (φ k)) ^ 2) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsφ.eventually hN_pos] with k hk
      dsimp [a, b]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hk.ne']; ring
    exact tendsto_nhds_unique ((ha_lim.pow 2).add (hb_lim.pow 2)) h_ev
  refine ⟨ms, ?_⟩
  have hcf_eq (k : ℕ) :
      charFun (((P₁ (s (φ k))).prod (P₂ (s (φ k)))).map
        (fun ω ↦ a (s (φ k)) * U (s (φ k)) ω.1 - b (s (φ k)) * V (s (φ k)) ω.2)) t =
      charFun ((P₁ (s (φ k))).map (fun ω₁ ↦ a (s (φ k)) * U (s (φ k)) ω₁)) t *
        charFun ((P₂ (s (φ k))).map (fun ω₂ ↦ -b (s (φ k)) * V (s (φ k)) ω₂)) t := by
    let f₁ : Ω₁ (s (φ k)) → ℝ := fun ω₁ ↦ a (s (φ k)) * U (s (φ k)) ω₁
    let f₂ : Ω₂ (s (φ k)) → ℝ := fun ω₂ ↦ -b (s (φ k)) * V (s (φ k)) ω₂
    have hf₁ : AEMeasurable f₁ (P₁ (s (φ k))) := (hU.forall_aemeasurable (s (φ k))).const_mul _
    have hf₂ : AEMeasurable f₂ (P₂ (s (φ k))) := (hV.forall_aemeasurable (s (φ k))).const_mul _
    have hsum : (fun ω : Ω₁ (s (φ k)) × Ω₂ (s (φ k)) ↦
        a (s (φ k)) * U (s (φ k)) ω.1 - b (s (φ k)) * V (s (φ k)) ω.2) =
        fun ω ↦ f₁ ω.1 + f₂ ω.2 := by ext ω; dsimp [f₁, f₂]; ring
    rw [hsum]
    have hind := indepFun_prod₀ (μ := P₁ (s (φ k))) (ν := P₂ (s (φ k))) hf₁ hf₂
    have hmul := congrFun (hind.charFun_map_fun_add_eq_mul
      (aemeasurable_prod_fst_comp hf₁) (aemeasurable_prod_snd_comp hf₂)) t
    rwa [Pi.mul_apply, map_prod_fst_comp hf₁, map_prod_snd_comp hf₂] at hmul
  have h1 := (tendstoInDistribution_const_mul_seq (hU.comp_tendsto hsφ) ha_lim).tendsto_charFun t
  have h2 :=
    (tendstoInDistribution_const_mul_seq (hV.comp_tendsto hsφ) hb_lim.neg).tendsto_charFun t
  have htarget :
      charFun ((gaussianReal 0 v).map (fun x : ℝ ↦ α * x)) t *
        charFun ((gaussianReal 0 v).map (fun x : ℝ ↦ -β * x)) t =
      charFun (gaussianReal 0 v) t := by
    rw [charFun_map_mul, charFun_map_mul, charFun_gaussianReal, charFun_gaussianReal,
      charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    have hsqC : (α : ℂ) ^ 2 + (β : ℂ) ^ 2 = 1 := by exact_mod_cast hsq_one
    push_cast
    linear_combination (-(v : ℂ) * (t : ℂ) ^ 2 / 2) * hsqC
  exact (htarget ▸ h1.mul h2).congr fun k ↦ (hcf_eq k).symm

private lemma tendstoInDistribution_congr_law {ι E Ω₁ Ω₂ : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (i : ι) → Ω i → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E} {l : Filter ι}
    (hZ₁ : AEMeasurable Z₁ P₁) (hZ₂ : AEMeasurable Z₂ P₂) (hmap : P₁.map Z₁ = P₂.map Z₂) :
    TendstoInDistribution X l Z₁ P P₁ ↔ TendstoInDistribution X l Z₂ P P₂ := by
  have hpm : (⟨P₁.map Z₁, inferInstance⟩ : ProbabilityMeasure E) = ⟨P₂.map Z₂, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨fun h ↦ ⟨h.forall_aemeasurable, hZ₂, hpm ▸ h.tendsto⟩,
    fun h ↦ ⟨h.forall_aemeasurable, hZ₁, hpm.symm ▸ h.tendsto⟩⟩

private lemma tendstoInDistribution_prod_fst {ι E Ω' : Type*}
    {Ω₁ Ω₂ : ι → Type*} [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {P₁ : (i : ι) → Measure (Ω₁ i)} [∀ i, IsProbabilityMeasure (P₁ i)]
    {P₂ : (i : ι) → Measure (Ω₂ i)} [∀ i, IsProbabilityMeasure (P₂ i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter ι}
    {X : (i : ι) → Ω₁ i → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X l Z P₁ P') :
    TendstoInDistribution (fun i (ω : Ω₁ i × Ω₂ i) ↦ X i ω.1) l Z
      (fun i ↦ (P₁ i).prod (P₂ i)) P' where
  forall_aemeasurable i := aemeasurable_prod_fst_comp (hX.forall_aemeasurable i)
  aemeasurable_limit := hX.aemeasurable_limit
  tendsto := hX.tendsto.congr fun i ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    exact (map_prod_fst_comp (ν := P₂ i) (hX.forall_aemeasurable i)).symm

private lemma tendstoInDistribution_prod_snd {ι E Ω' : Type*}
    {Ω₁ Ω₂ : ι → Type*} [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {P₁ : (i : ι) → Measure (Ω₁ i)} [∀ i, IsProbabilityMeasure (P₁ i)]
    {P₂ : (i : ι) → Measure (Ω₂ i)} [∀ i, IsProbabilityMeasure (P₂ i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter ι}
    {Y : (i : ι) → Ω₂ i → E} {Z : Ω' → E}
    (hY : TendstoInDistribution Y l Z P₂ P') :
    TendstoInDistribution (fun i (ω : Ω₁ i × Ω₂ i) ↦ Y i ω.2) l Z
      (fun i ↦ (P₁ i).prod (P₂ i)) P' where
  forall_aemeasurable i := aemeasurable_prod_snd_comp (hY.forall_aemeasurable i)
  aemeasurable_limit := hY.aemeasurable_limit
  tendsto := hY.tendsto.congr fun i ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    exact (map_prod_snd_comp (μ := P₁ i) (hY.forall_aemeasurable i)).symm

section IndependentDifferenceTheorems

variable {ι Ω' : Type*} {Ω₁ Ω₂ : ι → Type*}
  [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
  {P₁ : (i : ι) → Measure (Ω₁ i)} [∀ i, IsProbabilityMeasure (P₁ i)]
  {P₂ : (i : ι) → Measure (Ω₂ i)} [∀ i, IsProbabilityMeasure (P₂ i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {l : Filter ι} [l.IsCountablyGenerated] {N₁ N₂ : ι → ℕ}

/-- **Independent two-sample multivariate Gaussian scaled-difference theorem** (requiring **no**
limit assumption on `N₁ i / (N₁ i + N₂ i)`): if `N₁ i → ∞` and `N₂ i → ∞` along countably generated
`l`, and both `√(N₁ i) • (θ₁ i - θ₀)` under `P₁ i` and `√(N₂ i) • (θ₂ i - θ₀)` under `P₂ i`
converge in distribution to `Z₀` (`HasLaw Z₀ (multivariateGaussian 0 S) P'`, `S.PosSemidef`), then
`√((N₁ i * N₂ i) / (N₁ i + N₂ i)) • (θ₁ i ω.1 - θ₂ i ω.2)` converges in distribution on
`(P₁ i).prod (P₂ i)` along `l` to `Z₀`. -/
theorem tendstoInDistribution_twoSample_sub_multivariateGaussian
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {θ₁ : (i : ι) → Ω₁ i → EuclideanSpace ℝ κ}
    {θ₂ : (i : ι) → Ω₂ i → EuclideanSpace ℝ κ}
    {θ₀ : EuclideanSpace ℝ κ} {Z₀ : Ω' → EuclideanSpace ℝ κ} {S : Matrix κ κ ℝ}
    (hS : S.PosSemidef) (hN₁ : Tendsto N₁ l atTop) (hN₂ : Tendsto N₂ l atTop)
    (h₁ : TendstoInDistribution (fun i ω₁ ↦ √(N₁ i : ℝ) • (θ₁ i ω₁ - θ₀)) l Z₀ P₁ P')
    (h₂ : TendstoInDistribution (fun i ω₂ ↦ √(N₂ i : ℝ) • (θ₂ i ω₂ - θ₀)) l Z₀ P₂ P')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 S) P') :
    TendstoInDistribution
      (fun i (ω : Ω₁ i × Ω₂ i) ↦
        √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) • (θ₁ i ω.1 - θ₂ i ω.2))
      l Z₀ (fun i ↦ (P₁ i).prod (P₂ i)) P' := by
  have hN_pos : ∀ᶠ i in l, 0 < (N₁ i : ℝ) + (N₂ i : ℝ) := by
    filter_upwards [hN₁.eventually (eventually_gt_atTop 0),
      hN₂.eventually (eventually_gt_atTop 0)] with i hi₁ hi₂
    exact add_pos (Nat.cast_pos.mpr hi₁) (Nat.cast_pos.mpr hi₂)
  have hmeas (i : ι) : AEMeasurable
      (fun ω : Ω₁ i × Ω₂ i ↦
        √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) • (θ₁ i ω.1 - θ₂ i ω.2))
      ((P₁ i).prod (P₂ i)) := by
    simp_rw [harmonic_smul_sub_eq (N₁ i) (N₂ i) _ _ θ₀]
    exact ((measurable_const_smul (√((N₂ i : ℝ) / ((N₁ i : ℝ) + (N₂ i : ℝ))))).comp_aemeasurable
      (aemeasurable_prod_fst_comp (h₁.forall_aemeasurable i))).sub
      ((measurable_const_smul (√((N₁ i : ℝ) / ((N₁ i : ℝ) + (N₂ i : ℝ))))).comp_aemeasurable
        (aemeasurable_prod_snd_comp (h₂.forall_aemeasurable i)))
  rw [tendstoInDistribution_multivariateGaussian_iff hS hmeas hZ₀]
  intro u
  have h1u := (tendstoInDistribution_multivariateGaussian_iff hS h₁.forall_aemeasurable hZ₀).mp
    h₁ u
  have h2u := (tendstoInDistribution_multivariateGaussian_iff hS h₂.forall_aemeasurable hZ₀).mp
    h₂ u
  rw [inner_zero_left] at h1u h2u ⊢
  refine (tendstoInDistribution_twoSample_linear_comb_gaussianReal hN_pos h1u h2u).congr
    (fun i ↦ .of_forall fun ω ↦ ?_) .rfl
  dsimp only
  simp only [harmonic_smul_sub_eq (N₁ i) (N₂ i) (θ₁ i ω.1) (θ₂ i ω.2) θ₀, inner_sub_left,
    real_inner_smul_left]

/-- **Independent two-sample unscaled univariate Gaussian difference theorem** for an arbitrary
variance `v : ℝ≥0` (including `v = 0`) without assuming `N₁ i / (N₁ i + N₂ i)` converges. -/
theorem tendstoInDistribution_twoSample_sub_of_gaussianReal
    {r₁ : (i : ι) → Ω₁ i → ℝ} {r₂ : (i : ι) → Ω₂ i → ℝ} {r₀ : ℝ} {v : ℝ≥0} {Z₀ : Ω' → ℝ}
    (hN₁ : Tendsto N₁ l atTop) (hN₂ : Tendsto N₂ l atTop)
    (h₁ : TendstoInDistribution (fun i ω₁ ↦ √(N₁ i : ℝ) * (r₁ i ω₁ - r₀)) l Z₀ P₁ P')
    (h₂ : TendstoInDistribution (fun i ω₂ ↦ √(N₂ i : ℝ) * (r₂ i ω₂ - r₀)) l Z₀ P₂ P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 v) P') :
    TendstoInDistribution
      (fun i (ω : Ω₁ i × Ω₂ i) ↦
        √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) * (r₁ i ω.1 - r₂ i ω.2))
      l Z₀ (fun i ↦ (P₁ i).prod (P₂ i)) P' := by
  have hN_pos : ∀ᶠ i in l, 0 < (N₁ i : ℝ) + (N₂ i : ℝ) := by
    filter_upwards [hN₁.eventually (eventually_gt_atTop 0),
      hN₂.eventually (eventually_gt_atTop 0)] with i hi₁ hi₂
    exact add_pos (Nat.cast_pos.mpr hi₁) (Nat.cast_pos.mpr hi₂)
  have hmap : P'.map Z₀ = (gaussianReal 0 v).map (id : ℝ → ℝ) :=
    hZ₀.map_eq.trans Measure.map_id.symm
  have h₁' := (tendstoInDistribution_congr_law hZ₀.aemeasurable aemeasurable_id hmap).mp h₁
  have h₂' := (tendstoInDistribution_congr_law hZ₀.aemeasurable aemeasurable_id hmap).mp h₂
  have hcomb' : TendstoInDistribution
      (fun i (ω : Ω₁ i × Ω₂ i) ↦
        √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) * (r₁ i ω.1 - r₂ i ω.2))
      l (id : ℝ → ℝ) (fun i ↦ (P₁ i).prod (P₂ i)) (gaussianReal 0 v) := by
    refine (tendstoInDistribution_twoSample_linear_comb_gaussianReal hN_pos h₁' h₂').congr
      (fun i ↦ .of_forall fun ω ↦ ?_) .rfl
    simpa only [smul_eq_mul] using
      (harmonic_smul_sub_eq (N₁ i) (N₂ i) (r₁ i ω.1) (r₂ i ω.2) r₀).symm
  exact (tendstoInDistribution_congr_law hZ₀.aemeasurable aemeasurable_id hmap).mpr hcomb'

/-- **Independent two-sample standardized univariate Gaussian difference theorem** (requiring **no**
limit assumption on `N₁ i / (N₁ i + N₂ i)`): for `0 < σ`, if `N₁ i, N₂ i → ∞` along countably
generated `l`, and both `√(N₁ i) * (r₁ i - r₀) / σ` and `√(N₂ i) * (r₂ i - r₀) / σ` converge in
distribution to `Z₀ ~ gaussianReal 0 1`, then on `(P₁ i).prod (P₂ i)`,
`√((N₁ i * N₂ i) / (N₁ i + N₂ i)) * (r₁ i ω.1 - r₂ i ω.2) / σ` converges in distribution to `Z₀`.
-/
theorem tendstoInDistribution_twoSample_sub_gaussianReal
    {r₁ : (i : ι) → Ω₁ i → ℝ} {r₂ : (i : ι) → Ω₂ i → ℝ}
    {r₀ σ : ℝ} {Z₀ : Ω' → ℝ} (hσ : 0 < σ)
    (hN₁ : Tendsto N₁ l atTop) (hN₂ : Tendsto N₂ l atTop)
    (h₁ : TendstoInDistribution (fun i ω₁ ↦ √(N₁ i : ℝ) * (r₁ i ω₁ - r₀) / σ) l Z₀ P₁ P')
    (h₂ : TendstoInDistribution (fun i ω₂ ↦ √(N₂ i : ℝ) * (r₂ i ω₂ - r₀) / σ) l Z₀ P₂ P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun i (ω : Ω₁ i × Ω₂ i) ↦
        √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) * (r₁ i ω.1 - r₂ i ω.2) / σ)
      l Z₀ (fun i ↦ (P₁ i).prod (P₂ i)) P' := by
  let vσ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hσZ₀ : HasLaw (fun ω' ↦ σ * Z₀ ω') (gaussianReal 0 vσ) P' := by
    simpa only [mul_zero, mul_one] using gaussianReal_const_mul hZ₀ σ
  have h₁_mul : TendstoInDistribution (fun i ω₁ ↦ √(N₁ i : ℝ) * (r₁ i ω₁ - r₀)) l
      (fun ω' ↦ σ * Z₀ ω') P₁ P' :=
    (h₁.continuous_comp (g := fun x : ℝ ↦ σ * x) (by fun_prop)).congr
      (fun _ ↦ .of_forall fun _ ↦ mul_div_cancel₀ _ hσ.ne') .rfl
  have h₂_mul : TendstoInDistribution (fun i ω₂ ↦ √(N₂ i : ℝ) * (r₂ i ω₂ - r₀)) l
      (fun ω' ↦ σ * Z₀ ω') P₂ P' :=
    (h₂.continuous_comp (g := fun x : ℝ ↦ σ * x) (by fun_prop)).congr
      (fun _ ↦ .of_forall fun _ ↦ mul_div_cancel₀ _ hσ.ne') .rfl
  have hsub := tendstoInDistribution_twoSample_sub_of_gaussianReal hN₁ hN₂ h₁_mul h₂_mul hσZ₀
  exact (hsub.continuous_comp (g := fun x : ℝ ↦ x / σ) (by fun_prop)).congr (fun _ ↦ .rfl)
    (.of_forall fun ω' ↦ mul_div_cancel_left₀ (Z₀ ω') hσ.ne')

/-- **One-shot independent two-sample univariate Salicrú $\chi^2_1$ theorem**: on product spaces
`(P₁ i).prod (P₂ i)` with `N₁ i, N₂ i → ∞` and `0 < σ` (with no sample-ratio limit assumption),
asymptotic standard normality of both single-sample estimators yields convergence in distribution
of `twoSampleDivergenceStat` to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_twoSampleDivergenceStat_prod_chiSquared_one
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {r₁ : (i : ι) → Ω₁ i → ℝ} {r₂ : (i : ι) → Ω₂ i → ℝ}
    {Z₀ : Ω' → ℝ} {W : Ω'' → ℝ} {D : ℝ → ℝ → ℝ} {r₀ v σ : ℝ}
    (hv : v ≠ 0) (hσ : 0 < σ) (hN₁ : Tendsto N₁ l atTop) (hN₂ : Tendsto N₂ l atTop)
    (h₁ : TendstoInDistribution (fun i ω₁ ↦ √(N₁ i : ℝ) * (r₁ i ω₁ - r₀) / σ) l Z₀ P₁ P')
    (h₂ : TendstoInDistribution (fun i ω₂ ↦ √(N₂ i : ℝ) * (r₂ i ω₂ - r₀) / σ) l Z₀ P₂ P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω : Ω₁ i × Ω₂ i ↦ D (r₁ i ω.1) (r₂ i ω.2))
      ((P₁ i).prod (P₂ i)))
    (hD_diag : ∀ᶠ r in 𝓝 r₀, D r r = 0)
    (hD_lim : Tendsto (fun p : ℝ × ℝ ↦ D p.1 p.2 / (p.1 - p.2) ^ 2)
      (𝓝 (r₀, r₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 (1 / (2 * v * σ ^ 2))))
    (hW : HasLaw W (chiSquaredMeasure 1) P'') :
    TendstoInDistribution
      (fun i (ω : Ω₁ i × Ω₂ i) ↦ twoSampleDivergenceStat (N₁ i) (N₂ i) v D (r₁ i ω.1) (r₂ i ω.2))
      l W (fun i ↦ (P₁ i).prod (P₂ i)) P'' := by
  have hr₁_rate : Tendsto (fun i ↦ √(N₁ i : ℝ) / σ) l atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN₁)).atTop_div_const hσ
  have hr₂_rate : Tendsto (fun i ↦ √(N₂ i : ℝ) / σ) l atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN₂)).atTop_div_const hσ
  have h₁_prod : TendstoInDistribution
      (fun i (ω : Ω₁ i × Ω₂ i) ↦ (√(N₁ i : ℝ) / σ) • (r₁ i ω.1 - r₀)) l Z₀
      (fun i ↦ (P₁ i).prod (P₂ i)) P' :=
    (tendstoInDistribution_prod_fst (Ω₂ := Ω₂) (P₂ := P₂) h₁).congr
      (fun _ ↦ .of_forall fun _ ↦ by dsimp [smul_eq_mul]; ring) .rfl
  have h₂_prod : TendstoInDistribution
      (fun i (ω : Ω₁ i × Ω₂ i) ↦ (√(N₂ i : ℝ) / σ) • (r₂ i ω.2 - r₀)) l Z₀
      (fun i ↦ (P₁ i).prod (P₂ i)) P' :=
    (tendstoInDistribution_prod_snd (Ω₁ := Ω₁) (P₁ := P₁) h₂).congr
      (fun _ ↦ .of_forall fun _ ↦ by dsimp [smul_eq_mul]; ring) .rfl
  have hr₁_cons (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun i ↦ ((P₁ i).prod (P₂ i)).real {ω | ε ≤ |r₁ i ω.1 - r₀|}) l (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using
      tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr₁_rate h₁_prod hε
  have hr₂_cons (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun i ↦ ((P₁ i).prod (P₂ i)).real {ω | ε ≤ |r₂ i ω.2 - r₀|}) l (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using
      tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr₂_rate h₂_prod hε
  exact tendstoInDistribution_twoSampleDivergenceStat_chiSquared_one hv hσ.ne' hr₁_cons hr₂_cons
    (tendstoInDistribution_twoSample_sub_gaussianReal hσ hN₁ hN₂ h₁ h₂ hZ₀)
    hZ₀ hD_aem hD_diag hD_lim hW

end IndependentDifferenceTheorems

end TwoSampleGaussianDifference

/-! ### 3. Multivariate Quadratic-Remainder $\chi^2_{|\kappa|}$ Limit Theorems and Duality -/

section MultivariateQuadraticRemainder

private lemma eventually_measureReal_norm_ge_lt {ι E Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter ι} {Z : (i : ι) → Ω i → E} {Z₀ : Ω' → E}
    (hZ : TendstoInDistribution Z l Z₀ P P') {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ i in l, (P i).real {ω | M ≤ ‖Z i ω‖} < η := by
  let μZ : ProbabilityMeasure E := ⟨P'.map Z₀, inferInstance⟩
  let C : ℕ → Set E := fun k ↦ {x : E | ((k : ℝ) + 1) ≤ ‖x‖}
  have hC_closed (k : ℕ) : IsClosed (C k) := isClosed_le continuous_const continuous_norm
  have hC_anti : Antitone C := fun a b hab _ hx ↦ by
    change ((a : ℝ) + 1) ≤ _
    have hbx : ((b : ℝ) + 1) ≤ _ := hx
    linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab]
  have hC_inter : (⋂ k : ℕ, C k) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, C, mem_ofPred_eq, not_le]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k, by linarith⟩
  have htend : Tendsto (fun k : ℕ ↦ (μZ : Measure E) (C k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun k ↦ (hC_closed k).nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (μZ : Measure E) _⟩
  obtain ⟨k, hk⟩ :=
    (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  let M : ℝ := (k : ℝ) + 1
  have hlimsup :
      (l.limsup fun i ↦ ((⟨(P i).map (Z i), inferInstance⟩ : ProbabilityMeasure E) :
        Measure E) (C k)) ≤ (μZ : Measure E) (C k) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hZ.tendsto (hC_closed k)
  have hlt : (l.limsup fun i ↦ ((P i).map (Z i)) (C k)) < ENNReal.ofReal η :=
    hlimsup.trans_lt (hk.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  refine ⟨M, le_add_of_nonneg_left (Nat.cast_nonneg k), ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  rw [Measure.map_apply_of_aemeasurable (hZ.forall_aemeasurable i) (hC_closed k).measurableSet]
    at hi
  exact ENNReal.toReal_lt_of_lt_ofReal hi

private lemma scale_divergence_sub_mahalanobisForm_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m v : ℝ} (hm : 0 ≤ m) (hv : v ≠ 0) {S : Matrix κ κ ℝ}
    {x y : EuclideanSpace ℝ κ} (hxy : x ≠ y)
    (D : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℝ) :
    2 * m * v * D x y - mahalanobisForm S (√m • (x - y)) =
      (2 * v) * ((D x y - (2 * v)⁻¹ * mahalanobisForm S (x - y)) / ‖x - y‖ ^ 2) *
        ‖√m • (x - y)‖ ^ 2 := by
  have hnorm_ne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [mahalanobisForm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg m), mul_pow,
    Real.sq_sqrt hm]
  field_simp [hv, hnorm_ne]

private lemma continuous_mahalanobisForm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) : Continuous (mahalanobisForm S) := by
  have heq : mahalanobisForm S =
      fun x : EuclideanSpace ℝ κ ↦ ⟪x, LinearMap.toContinuousLinearMap S⁻¹.toEuclideanLin x⟫ :=
    funext fun x ↦ mahalanobisForm_def S x
  rw [heq]
  exact continuous_id.inner (LinearMap.toContinuousLinearMap S⁻¹.toEuclideanLin).continuous

private lemma tendsto_measureReal_norm_sub_self_ge {ι E : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : (i : ι) → Measure (Ω i)) [SeminormedAddCommGroup E]
    (l : Filter ι) (θ₀ : E) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real (Set.ofPred fun _ : Ω i ↦ ε ≤ ‖θ₀ - θ₀‖)) l (𝓝 0) := by
  have hempty (i : ι) : (Set.ofPred fun _ : Ω i ↦ ε ≤ ‖θ₀ - θ₀‖) = ∅ :=
    eq_empty_of_forall_notMem fun _ (hω : ε ≤ ‖θ₀ - θ₀‖) ↦
      not_le_of_gt hε (by rwa [sub_self, norm_zero] at hω)
  simp_rw [hempty, measureReal_empty]
  exact tendsto_const_nhds

private lemma tendsto_measureReal_abs_scaled_sub_mahalanobisForm_ge
    {ι κ Ω' : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {θ₁ θ₂ : (i : ι) → Ω i → EuclideanSpace ℝ κ}
    {θ₀ : EuclideanSpace ℝ κ} {Z₀ : Ω' → EuclideanSpace ℝ κ}
    {S : Matrix κ κ ℝ} {D : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℝ}
    {v : ℝ} (hv : v ≠ 0)
    (hθ₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ₁ i ω - θ₀‖}) l (𝓝 0))
    (hθ₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ₂ i ω - θ₀‖}) l (𝓝 0))
    (hZ : TendstoInDistribution (fun i ω ↦ √(m i) • (θ₁ i ω - θ₂ i ω)) l Z₀ P P')
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤
      |2 * m i * v * D (θ₁ i ω) (θ₂ i ω) -
        mahalanobisForm S (√(m i) • (θ₁ i ω - θ₂ i ω))|}) l (𝓝 0) := by
  let Z : (i : ι) → Ω i → EuclideanSpace ℝ κ := fun i ω ↦ √(m i) • (θ₁ i ω - θ₂ i ω)
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨M, hM1, hM_ev⟩ := eventually_measureReal_norm_ge_lt hZ (by positivity : 0 < η / 3)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hc_pos : 0 < |2 * v| := abs_pos.mpr (mul_ne_zero two_ne_zero hv)
  let τ : ℝ := ε / (|2 * v| * M ^ 2)
  have hτ_pos : 0 < τ := by positivity
  have hquad_ev : ∀ᶠ p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ in 𝓝 (θ₀, θ₀), p.1 ≠ p.2 →
      |(D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2| < τ := by
    have h := hD_quad.eventually (Metric.ball_mem_nhds 0 hτ_pos)
    rw [Filter.eventually_inf_principal] at h
    exact h.mono fun p hp hne ↦ by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hp hne
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hquad_ev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hD_diag
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  filter_upwards [hM_ev,
    (hθ₁ δ hδ_pos).eventually (gt_mem_nhds (by positivity : 0 < η / 3)),
    (hθ₂ δ hδ_pos).eventually (gt_mem_nhds (by positivity : 0 < η / 3))] with i hiM hi₁ hi₂
  have hsub : {ω | ε ≤ |2 * m i * v * D (θ₁ i ω) (θ₂ i ω) - mahalanobisForm S (Z i ω)|} ⊆
      {ω | δ ≤ ‖θ₁ i ω - θ₀‖} ∪ ({ω | δ ≤ ‖θ₂ i ω - θ₀‖} ∪ {ω | M ≤ ‖Z i ω‖}) := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨h1, h2, h3⟩ := hnot
    have hlt_ε : |2 * m i * v * D (θ₁ i ω) (θ₂ i ω) - mahalanobisForm S (Z i ω)| < ε := by
      by_cases heq : θ₁ i ω = θ₂ i ω
      · have hdiag : D (θ₁ i ω) (θ₂ i ω) = 0 := by
          rw [← heq]
          exact hδ₂ (by simpa only [dist_eq_norm] using h1.trans_le (min_le_right _ _))
        have hZ0 : Z i ω = 0 := by simp [Z, heq]
        rw [hdiag, mul_zero, hZ0, mahalanobisForm_zero, sub_zero, abs_zero]
        exact hε
      · have hdist : dist (θ₁ i ω, θ₂ i ω) (θ₀, θ₀) < δ₁ := by
          rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
          exact max_lt (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _))
        have hq := hδ₁ hdist heq
        rw [scale_divergence_sub_mahalanobisForm_eq (hm i) hv heq D, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg ‖Z i ω‖)]
        have hZsq_le : ‖Z i ω‖ ^ 2 ≤ M ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (Z i ω)]) h3.le
        calc
          |2 * v| * |(D (θ₁ i ω) (θ₂ i ω) - (2 * v)⁻¹ *
              mahalanobisForm S (θ₁ i ω - θ₂ i ω)) / ‖θ₁ i ω - θ₂ i ω‖ ^ 2| * ‖Z i ω‖ ^ 2
              ≤ |2 * v| * |(D (θ₁ i ω) (θ₂ i ω) - (2 * v)⁻¹ *
                  mahalanobisForm S (θ₁ i ω - θ₂ i ω)) / ‖θ₁ i ω - θ₂ i ω‖ ^ 2| * M ^ 2 := by
                gcongr
          _ < |2 * v| * τ * M ^ 2 := by nlinarith [mul_pos hc_pos (sq_pos_of_pos hM_pos)]
          _ = ε := by dsimp [τ]; field_simp [hc_pos.ne', hM_pos.ne']
    exact not_le_of_gt hlt_ε hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hm1 := measureReal_mono (μ := P i) hsub
  have hm2 := measureReal_union_le (μ := P i) {ω | δ ≤ ‖θ₁ i ω - θ₀‖}
    ({ω | δ ≤ ‖θ₂ i ω - θ₀‖} ∪ {ω | M ≤ ‖Z i ω‖})
  have hm3 := measureReal_union_le (μ := P i) {ω | δ ≤ ‖θ₂ i ω - θ₀‖} {ω | M ≤ ‖Z i ω‖}
  linarith

section GeneralTwoSample

variable {ι κ Ω' : Type*} [Fintype κ] [DecidableEq κ]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {l : Filter ι} {N₁ N₂ : ι → ℕ}
  {θ₁ θ₂ : (i : ι) → Ω i → EuclideanSpace ℝ κ}
  {θ₀ : EuclideanSpace ℝ κ} {Z₀ : Ω' → EuclideanSpace ℝ κ}
  {S : Matrix κ κ ℝ} {D : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℝ} {v : ℝ}

/-- **Multivariate quadratic-remainder convergence in probability for two-sample Salicrú
statistics**: if `θ₁, θ₂ → θ₀` in `P i`-probability, their harmonic-scaled difference converges in
distribution along `l`, and `D` vanishes on the diagonal near `θ₀` with off-diagonal quadratic
expansion `(2 * v)⁻¹ * mahalanobisForm S` (`v ≠ 0`), then the remainder relative to
`mahalanobisForm S` vanishes in `P i`-probability along `l`. -/
theorem tendsto_measureReal_abs_twoSampleDivergenceStat_sub_mahalanobisForm_ge
    (hv : v ≠ 0)
    (hθ₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ₁ i ω - θ₀‖}) l (𝓝 0))
    (hθ₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ₂ i ω - θ₀‖}) l (𝓝 0))
    (hZ : TendstoInDistribution
      (fun i ω ↦ √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) •
        (θ₁ i ω - θ₂ i ω)) l Z₀ P P')
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤
      |twoSampleDivergenceStat (N₁ i) (N₂ i) v D (θ₁ i ω) (θ₂ i ω) -
        mahalanobisForm S (√(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) •
          (θ₁ i ω - θ₂ i ω))|}) l (𝓝 0) := by
  refine (tendsto_measureReal_abs_scaled_sub_mahalanobisForm_ge
    (m := fun i ↦ ((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ)))
    (fun _ ↦ by positivity) hv hθ₁ hθ₂ hZ hD_diag hD_quad hε).congr fun i ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq, twoSampleDivergenceStat_def]
  have heq : 2 * (((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) * v *
      D (θ₁ i ω) (θ₂ i ω) =
      (2 * (N₁ i : ℝ) * (N₂ i : ℝ) / ((N₁ i : ℝ) + (N₂ i : ℝ))) * v * D (θ₁ i ω) (θ₂ i ω) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [heq]

/-- **Multivariate Salicrú two-sample $\chi^2_{|\kappa|}$ asymptotic theorem**: under consistent
estimators `θ₁, θ₂ → θ₀` in `P i`-probability, asymptotic normality of the harmonic-scaled
difference to `multivariateGaussian 0 S` (`S.PosDef`), local diagonal vanishing of `D`, and the
off-diagonal quadratic Mahalanobis expansion, `twoSampleDivergenceStat` converges in distribution
along countably generated `l` to `chiSquaredMeasure (Fintype.card κ)`. -/
theorem tendstoInDistribution_twoSampleDivergenceStat_chiSquared
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    [l.IsCountablyGenerated] {W : Ω'' → ℝ} (hS : S.PosDef) (hv : v ≠ 0)
    (hθ₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ₁ i ω - θ₀‖}) l (𝓝 0))
    (hθ₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ₂ i ω - θ₀‖}) l (𝓝 0))
    (hZ : TendstoInDistribution
      (fun i ω ↦ √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) •
        (θ₁ i ω - θ₂ i ω)) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 S) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω ↦ D (θ₁ i ω) (θ₂ i ω)) (P i))
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0))
    (hW : HasLaw W (chiSquaredMeasure (Fintype.card κ)) P'') :
    TendstoInDistribution
      (fun i ω ↦ twoSampleDivergenceStat (N₁ i) (N₂ i) v D (θ₁ i ω) (θ₂ i ω)) l W P P'' := by
  have hQ := hZ.continuous_comp (g := mahalanobisForm S) (continuous_mahalanobisForm S)
  have hT_aem (i : ι) : AEMeasurable
      (fun ω ↦ twoSampleDivergenceStat (N₁ i) (N₂ i) v D (θ₁ i ω) (θ₂ i ω)) (P i) := by
    simp only [twoSampleDivergenceStat_def]; exact (hD_aem i).const_mul _
  have hT_Q := tendstoInDistribution_of_tendsto_measure_dist_ge hQ hT_aem fun ε hε ↦ by
    simpa only [Function.comp_def, Real.dist_eq] using
      tendsto_measureReal_abs_twoSampleDivergenceStat_sub_mahalanobisForm_ge hv hθ₁ hθ₂ hZ
        hD_diag hD_quad hε
  have hQ_law := hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ₀
  exact (tendstoInDistribution_congr_law hQ_law.aemeasurable hW.aemeasurable
    (hQ_law.map_eq.trans hW.map_eq.symm)).mp hT_Q

/-- **Asymptotic acceptance probability calibration** (`→ 1 - α`) for the multivariate two-sample
Salicrú divergence test (`[Nonempty κ]`, `0 < α`, `α < 1`). -/
theorem tendsto_measureReal_le_chiSquaredQuantile_twoSampleDivergenceStat_multivariate
    [Nonempty κ] [l.IsCountablyGenerated] {α : ℝ}
    (hS : S.PosDef) (hv : v ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hθ₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ₁ i ω - θ₀‖}) l (𝓝 0))
    (hθ₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ₂ i ω - θ₀‖}) l (𝓝 0))
    (hZ : TendstoInDistribution
      (fun i ω ↦ √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) •
        (θ₁ i ω - θ₂ i ω)) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 S) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω ↦ D (θ₁ i ω) (θ₂ i ω)) (P i))
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0)) :
    Tendsto (fun i ↦ (P i).real
      {ω | twoSampleDivergenceStat (N₁ i) (N₂ i) v D (θ₁ i ω) (θ₂ i ω) ≤
        (chiSquaredMeasure (Fintype.card κ)).quantile (1 - α)}) l (𝓝 (1 - α)) := by
  have hk : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hW := hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ₀
  exact tendsto_measureReal_le_chiSquaredQuantile hk hα₀ hα₁
    (tendstoInDistribution_twoSampleDivergenceStat_chiSquared hS hv hθ₁ hθ₂ hZ hZ₀ hD_aem
      hD_diag hD_quad hW) hW

/-- **Asymptotic rejection probability (level-`α` calibration)** (`→ α`) for the multivariate
two-sample Salicrú divergence test (`[Nonempty κ]`, `0 < α`, `α < 1`). -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_twoSampleDivergenceStat_multivariate
    [Nonempty κ] [l.IsCountablyGenerated] {α : ℝ}
    (hS : S.PosDef) (hv : v ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hθ₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ₁ i ω - θ₀‖}) l (𝓝 0))
    (hθ₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ₂ i ω - θ₀‖}) l (𝓝 0))
    (hZ : TendstoInDistribution
      (fun i ω ↦ √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) •
        (θ₁ i ω - θ₂ i ω)) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 S) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω ↦ D (θ₁ i ω) (θ₂ i ω)) (P i))
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0)) :
    Tendsto (fun i ↦ (P i).real
      {ω | (chiSquaredMeasure (Fintype.card κ)).quantile (1 - α) <
        twoSampleDivergenceStat (N₁ i) (N₂ i) v D (θ₁ i ω) (θ₂ i ω)}) l (𝓝 α) := by
  have hk : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hW := hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ₀
  exact tendsto_measureReal_gt_chiSquaredQuantile hk hα₀ hα₁
    (tendstoInDistribution_twoSampleDivergenceStat_chiSquared hS hv hθ₁ hθ₂ hZ hZ₀ hD_aem
      hD_diag hD_quad hW) hW

end GeneralTwoSample

section ProductTwoSample

variable {ι κ Ω' : Type*} [Fintype κ] [DecidableEq κ]
  {Ω₁ Ω₂ : ι → Type*} [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
  {P₁ : (i : ι) → Measure (Ω₁ i)} [∀ i, IsProbabilityMeasure (P₁ i)]
  {P₂ : (i : ι) → Measure (Ω₂ i)} [∀ i, IsProbabilityMeasure (P₂ i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {l : Filter ι} [l.IsCountablyGenerated] {N₁ N₂ : ι → ℕ}
  {θ₁ : (i : ι) → Ω₁ i → EuclideanSpace ℝ κ}
  {θ₂ : (i : ι) → Ω₂ i → EuclideanSpace ℝ κ}
  {θ₀ : EuclideanSpace ℝ κ} {Z₀ : Ω' → EuclideanSpace ℝ κ}
  {S : Matrix κ κ ℝ} {D : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℝ} {v : ℝ}

/-- **One-shot independent two-sample multivariate Salicrú $\chi^2_{|\kappa|}$ theorem**: on product
spaces `(P₁ i).prod (P₂ i)` with `N₁ i, N₂ i → ∞` along countably generated `l` (requiring **no**
sample-ratio limit assumption), asymptotic normality of both single-sample estimators
(`HasLaw Z₀ (multivariateGaussian 0 S) P'`, `S.PosDef`) automatically implies consistency and
Gaussian convergence of the harmonic-scaled difference, yielding convergence in distribution of
`twoSampleDivergenceStat` to `chiSquaredMeasure (Fintype.card κ)`. -/
theorem tendstoInDistribution_twoSampleDivergenceStat_prod_chiSquared
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {W : Ω'' → ℝ} (hS : S.PosDef) (hv : v ≠ 0)
    (hN₁ : Tendsto N₁ l atTop) (hN₂ : Tendsto N₂ l atTop)
    (h₁ : TendstoInDistribution (fun i ω₁ ↦ √(N₁ i : ℝ) • (θ₁ i ω₁ - θ₀)) l Z₀ P₁ P')
    (h₂ : TendstoInDistribution (fun i ω₂ ↦ √(N₂ i : ℝ) • (θ₂ i ω₂ - θ₀)) l Z₀ P₂ P')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 S) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω : Ω₁ i × Ω₂ i ↦ D (θ₁ i ω.1) (θ₂ i ω.2))
      ((P₁ i).prod (P₂ i)))
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0))
    (hW : HasLaw W (chiSquaredMeasure (Fintype.card κ)) P'') :
    TendstoInDistribution
      (fun i (ω : Ω₁ i × Ω₂ i) ↦
        twoSampleDivergenceStat (N₁ i) (N₂ i) v D (θ₁ i ω.1) (θ₂ i ω.2))
      l W (fun i ↦ (P₁ i).prod (P₂ i)) P'' := by
  have hr₁ : Tendsto (fun i ↦ √(N₁ i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN₁)
  have hr₂ : Tendsto (fun i ↦ √(N₂ i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN₂)
  have hθ₁_cons (ε : ℝ) (hε : 0 < ε) :=
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr₁
      (tendstoInDistribution_prod_fst (Ω₂ := Ω₂) (P₂ := P₂) h₁) hε
  have hθ₂_cons (ε : ℝ) (hε : 0 < ε) :=
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr₂
      (tendstoInDistribution_prod_snd (Ω₁ := Ω₁) (P₁ := P₁) h₂) hε
  exact tendstoInDistribution_twoSampleDivergenceStat_chiSquared hS hv hθ₁_cons hθ₂_cons
    (tendstoInDistribution_twoSample_sub_multivariateGaussian hS.posSemidef hN₁ hN₂ h₁ h₂ hZ₀)
    hZ₀ hD_aem hD_diag hD_quad hW

/-- **Asymptotic acceptance probability calibration** (`→ 1 - α`) for the independent two-sample
multivariate Salicrú divergence test on `(P₁ i).prod (P₂ i)` (`[Nonempty κ]`, `0 < α`, `α < 1`). -/
theorem tendsto_measureReal_le_chiSquaredQuantile_twoSampleDivergenceStat_prod
    [Nonempty κ] {α : ℝ} (hS : S.PosDef) (hv : v ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hN₁ : Tendsto N₁ l atTop) (hN₂ : Tendsto N₂ l atTop)
    (h₁ : TendstoInDistribution (fun i ω₁ ↦ √(N₁ i : ℝ) • (θ₁ i ω₁ - θ₀)) l Z₀ P₁ P')
    (h₂ : TendstoInDistribution (fun i ω₂ ↦ √(N₂ i : ℝ) • (θ₂ i ω₂ - θ₀)) l Z₀ P₂ P')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 S) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω : Ω₁ i × Ω₂ i ↦ D (θ₁ i ω.1) (θ₂ i ω.2))
      ((P₁ i).prod (P₂ i)))
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0)) :
    Tendsto (fun i ↦ ((P₁ i).prod (P₂ i)).real
      {ω | twoSampleDivergenceStat (N₁ i) (N₂ i) v D (θ₁ i ω.1) (θ₂ i ω.2) ≤
        (chiSquaredMeasure (Fintype.card κ)).quantile (1 - α)}) l (𝓝 (1 - α)) := by
  have hk : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hW := hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ₀
  exact tendsto_measureReal_le_chiSquaredQuantile hk hα₀ hα₁
    (tendstoInDistribution_twoSampleDivergenceStat_prod_chiSquared hS hv hN₁ hN₂ h₁ h₂ hZ₀
      hD_aem hD_diag hD_quad hW) hW

/-- **Asymptotic rejection probability (level-`α` calibration)** (`→ α`) for the independent
two-sample multivariate Salicrú divergence test on `(P₁ i).prod (P₂ i)` (`[Nonempty κ]`, `0 < α`,
`α < 1`). -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_twoSampleDivergenceStat_prod
    [Nonempty κ] {α : ℝ} (hS : S.PosDef) (hv : v ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hN₁ : Tendsto N₁ l atTop) (hN₂ : Tendsto N₂ l atTop)
    (h₁ : TendstoInDistribution (fun i ω₁ ↦ √(N₁ i : ℝ) • (θ₁ i ω₁ - θ₀)) l Z₀ P₁ P')
    (h₂ : TendstoInDistribution (fun i ω₂ ↦ √(N₂ i : ℝ) • (θ₂ i ω₂ - θ₀)) l Z₀ P₂ P')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 S) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω : Ω₁ i × Ω₂ i ↦ D (θ₁ i ω.1) (θ₂ i ω.2))
      ((P₁ i).prod (P₂ i)))
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0)) :
    Tendsto (fun i ↦ ((P₁ i).prod (P₂ i)).real
      {ω | (chiSquaredMeasure (Fintype.card κ)).quantile (1 - α) <
        twoSampleDivergenceStat (N₁ i) (N₂ i) v D (θ₁ i ω.1) (θ₂ i ω.2)}) l (𝓝 α) := by
  have hk : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hW := hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ₀
  exact tendsto_measureReal_gt_chiSquaredQuantile hk hα₀ hα₁
    (tendstoInDistribution_twoSampleDivergenceStat_prod_chiSquared hS hv hN₁ hN₂ h₁ h₂ hZ₀
      hD_aem hD_diag hD_quad hW) hW

end ProductTwoSample

section OneSampleAndConfidenceDuality

variable {ι κ Ω' : Type*} [Fintype κ] [DecidableEq κ]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {l : Filter ι} {θ₀ : EuclideanSpace ℝ κ} {Z₀ : Ω' → EuclideanSpace ℝ κ}
  {S : Matrix κ κ ℝ} {D : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℝ} {v : ℝ}

/-- **Multivariate quadratic-remainder convergence in probability for one-sample Salicrú
statistics**: if `N i → ∞` and `√(N i) • (θ i - θ₀)` converges in distribution along `l` (so `θ i`
automatically converges to `θ₀` in `P i`-probability), and `D` vanishes on the diagonal near `θ₀`
with off-diagonal quadratic expansion `(2 * v)⁻¹ * mahalanobisForm S` (`v ≠ 0`), then
`oneSampleDivergenceStat (N i) v D (θ i ω) θ₀ - mahalanobisForm S (√(N i) • (θ i ω - θ₀)) → 0` in
`P i`-probability along `l`. -/
theorem tendsto_measureReal_abs_oneSampleDivergenceStat_sub_mahalanobisForm_ge
    {N : ι → ℕ} {θ : (i : ι) → Ω i → EuclideanSpace ℝ κ}
    (hv : v ≠ 0) (hN : Tendsto N l atTop)
    (hZ : TendstoInDistribution (fun i ω ↦ √(N i : ℝ) • (θ i ω - θ₀)) l Z₀ P P')
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤
      |oneSampleDivergenceStat (N i) v D (θ i ω) θ₀ -
        mahalanobisForm S (√(N i : ℝ) • (θ i ω - θ₀))|}) l (𝓝 0) := by
  have hr : Tendsto (fun i ↦ √(N i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  exact tendsto_measureReal_abs_scaled_sub_mahalanobisForm_ge
    (m := fun i ↦ (N i : ℝ)) (θ₂ := fun _ _ ↦ θ₀) (fun i ↦ Nat.cast_nonneg (N i)) hv
    (fun δ hδ ↦ tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hZ hδ)
    (fun _ hδ ↦ tendsto_measureReal_norm_sub_self_ge P l θ₀ hδ) hZ hD_diag hD_quad hε

/-- **One-sample multivariate Salicrú $\chi^2_{|\kappa|}$ asymptotic theorem**: requiring only
`N i → ∞` and `√(N i) • (θ i - θ₀) → Z₀` in distribution along countably generated `l` with
`HasLaw Z₀ (multivariateGaussian 0 S) P'` (`S.PosDef`) — automatically deducing consistency of `θ`
— `oneSampleDivergenceStat (N i) v D (θ i ω) θ₀` converges in distribution along `l` to
`chiSquaredMeasure (Fintype.card κ)`. -/
theorem tendstoInDistribution_oneSampleDivergenceStat_chiSquared
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    [l.IsCountablyGenerated] {N : ι → ℕ} {θ : (i : ι) → Ω i → EuclideanSpace ℝ κ} {W : Ω'' → ℝ}
    (hS : S.PosDef) (hv : v ≠ 0) (hN : Tendsto N l atTop)
    (hZ : TendstoInDistribution (fun i ω ↦ √(N i : ℝ) • (θ i ω - θ₀)) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 S) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω ↦ D (θ i ω) θ₀) (P i))
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0))
    (hW : HasLaw W (chiSquaredMeasure (Fintype.card κ)) P'') :
    TendstoInDistribution
      (fun i ω ↦ oneSampleDivergenceStat (N i) v D (θ i ω) θ₀) l W P P'' := by
  have hQ := hZ.continuous_comp (g := mahalanobisForm S) (continuous_mahalanobisForm S)
  have hT_aem (i : ι) :
      AEMeasurable (fun ω ↦ oneSampleDivergenceStat (N i) v D (θ i ω) θ₀) (P i) := by
    simp only [oneSampleDivergenceStat_def]; exact (hD_aem i).const_mul _
  have hT_Q := tendstoInDistribution_of_tendsto_measure_dist_ge hQ hT_aem fun ε hε ↦ by
    simpa only [Function.comp_def, Real.dist_eq] using
      tendsto_measureReal_abs_oneSampleDivergenceStat_sub_mahalanobisForm_ge hv hN hZ hD_diag
        hD_quad hε
  have hQ_law := hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ₀
  exact (tendstoInDistribution_congr_law hQ_law.aemeasurable hW.aemeasurable
    (hQ_law.map_eq.trans hW.map_eq.symm)).mp hT_Q

/-- **Asymptotic acceptance probability calibration** (`→ 1 - α`) for the one-sample multivariate
Salicrú divergence test (`[Nonempty κ]`, `0 < α`, `α < 1`). -/
theorem tendsto_measureReal_le_chiSquaredQuantile_oneSampleDivergenceStat
    [Nonempty κ] [l.IsCountablyGenerated] {N : ι → ℕ} {θ : (i : ι) → Ω i → EuclideanSpace ℝ κ}
    {α : ℝ} (hS : S.PosDef) (hv : v ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hN : Tendsto N l atTop)
    (hZ : TendstoInDistribution (fun i ω ↦ √(N i : ℝ) • (θ i ω - θ₀)) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 S) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω ↦ D (θ i ω) θ₀) (P i))
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0)) :
    Tendsto (fun i ↦ (P i).real
      {ω | oneSampleDivergenceStat (N i) v D (θ i ω) θ₀ ≤
        (chiSquaredMeasure (Fintype.card κ)).quantile (1 - α)}) l (𝓝 (1 - α)) := by
  have hk : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hW := hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ₀
  exact tendsto_measureReal_le_chiSquaredQuantile hk hα₀ hα₁
    (tendstoInDistribution_oneSampleDivergenceStat_chiSquared hS hv hN hZ hZ₀ hD_aem hD_diag
      hD_quad hW) hW

/-- **Asymptotic rejection probability (level-`α` calibration)** (`→ α`) for the one-sample
multivariate Salicrú divergence test (`[Nonempty κ]`, `0 < α`, `α < 1`). -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_oneSampleDivergenceStat
    [Nonempty κ] [l.IsCountablyGenerated] {N : ι → ℕ} {θ : (i : ι) → Ω i → EuclideanSpace ℝ κ}
    {α : ℝ} (hS : S.PosDef) (hv : v ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hN : Tendsto N l atTop)
    (hZ : TendstoInDistribution (fun i ω ↦ √(N i : ℝ) • (θ i ω - θ₀)) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 S) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω ↦ D (θ i ω) θ₀) (P i))
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0)) :
    Tendsto (fun i ↦ (P i).real
      {ω | (chiSquaredMeasure (Fintype.card κ)).quantile (1 - α) <
        oneSampleDivergenceStat (N i) v D (θ i ω) θ₀}) l (𝓝 α) := by
  have hk : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hW := hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ₀
  exact tendsto_measureReal_gt_chiSquaredQuantile hk hα₀ hα₁
    (tendstoInDistribution_oneSampleDivergenceStat_chiSquared hS hv hN hZ hZ₀ hD_aem hD_diag
      hD_quad hW) hW

/-- **Asymptotic `(1 - α)`-coverage of one-sample multivariate Salicrú dual confidence regions**:
for `[Nonempty κ]`, `θ₀ ∈ Θ₀`, and `α ∈ (0, 1)`, if `N i → ∞` and `√(N i) • (θ i - θ₀) → Z₀` in
distribution (`HasLaw Z₀ (multivariateGaussian 0 S) P'`, `S.PosDef`), then the dual region built
from `oneSampleDivergenceStat` covers `θ₀` with asymptotic probability `1 - α`. -/
theorem tendsto_measureReal_mem_dualConfidenceRegion_oneSampleDivergenceStat
    [Nonempty κ] [l.IsCountablyGenerated] {Θ₀ : Set (EuclideanSpace ℝ κ)}
    {N : ι → ℕ} {θ : (i : ι) → Ω i → EuclideanSpace ℝ κ} {α : ℝ}
    (hθ₀ : θ₀ ∈ Θ₀) (hS : S.PosDef) (hv : v ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hN : Tendsto N l atTop)
    (hZ : TendstoInDistribution (fun i ω ↦ √(N i : ℝ) • (θ i ω - θ₀)) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 S) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω ↦ D (θ i ω) θ₀) (P i))
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0)) :
    Tendsto (fun i ↦ (P i).real {ω | θ₀ ∈ dualConfidenceRegion Θ₀
      (fun θ' ↦ chiSquaredAcceptSet (Fintype.card κ) α
        (fun ω' ↦ oneSampleDivergenceStat (N i) v D (θ i ω') θ')) ω}) l (𝓝 (1 - α)) := by
  have hk : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hW := hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ₀
  exact tendsto_measureReal_mem_dualConfidenceRegion_chiSquaredAcceptSet
    (T := fun i θ' ω' ↦ oneSampleDivergenceStat (N i) v D (θ i ω') θ') hθ₀ hk hα₀ hα₁
    (tendstoInDistribution_oneSampleDivergenceStat_chiSquared hS hv hN hZ hZ₀ hD_aem hD_diag
      hD_quad hW) hW

/-- **Asymptotic `(1 - α)`-coverage of large-reference-sample two-sample multivariate Salicrú dual
confidence regions**: when `N₁ i → ∞`, `0 < N₂ i` eventually, and `(N₁ i : ℝ) / (N₂ i : ℝ) → 0`
along countably generated `l`, asymptotic normality `√(N₁ i) • (θ₁ i - θ₀) → Z₀` automatically
transfers to the harmonic-scaled difference, so the two-sample dual confidence region covers
`θ₀ ∈ Θ₀` with asymptotic probability `1 - α`. -/
theorem tendsto_measureReal_mem_dualConfidenceRegion_twoSampleDivergenceStat_multivariate
    [Nonempty κ] [l.IsCountablyGenerated] {Θ₀ : Set (EuclideanSpace ℝ κ)}
    {N₁ N₂ : ι → ℕ} {θ₁ : (i : ι) → Ω i → EuclideanSpace ℝ κ} {α : ℝ}
    (hθ₀ : θ₀ ∈ Θ₀) (hS : S.PosDef) (hv : v ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hN₁ : Tendsto N₁ l atTop) (hN₂ : ∀ᶠ i in l, 0 < N₂ i)
    (hratio : Tendsto (fun i ↦ (N₁ i : ℝ) / (N₂ i : ℝ)) l (𝓝 0))
    (hZ₁ : TendstoInDistribution (fun i ω ↦ √(N₁ i : ℝ) • (θ₁ i ω - θ₀)) l Z₀ P P')
    (hZ₀ : HasLaw Z₀ (multivariateGaussian 0 S) P')
    (hD_aem : ∀ i, AEMeasurable (fun ω ↦ D (θ₁ i ω) θ₀) (P i))
    (hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0)
    (hD_quad : Tendsto (fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      (D p.1 p.2 - (2 * v)⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0)) :
    Tendsto (fun i ↦ (P i).real {ω | θ₀ ∈ dualConfidenceRegion Θ₀
      (fun θ' ↦ chiSquaredAcceptSet (Fintype.card κ) α
        (fun ω' ↦ twoSampleDivergenceStat (N₁ i) (N₂ i) v D (θ₁ i ω') θ')) ω}) l (𝓝 (1 - α)) := by
  have hk : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : Tendsto (fun i ↦ √(N₁ i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN₁)
  have hsqrt := tendsto_sqrt_div_add_eq_one_of_tendsto_div_zero hN₂ hratio
  have hZ : TendstoInDistribution
      (fun i ω ↦ √(((N₁ i : ℝ) * (N₂ i : ℝ)) / ((N₁ i : ℝ) + (N₂ i : ℝ))) • (θ₁ i ω - θ₀))
      l Z₀ P P' := by
    have hsmul := hZ₁.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := (1 : ℝ))
      (W := fun i _ ↦ √((N₂ i : ℝ) / ((N₁ i : ℝ) + (N₂ i : ℝ))))
      (g := fun p : EuclideanSpace ℝ κ × ℝ ↦ p.2 • p.1)
      (continuous_snd.smul continuous_fst) (fun _ ↦ aemeasurable_const)
      (fun _ hε ↦ tendsto_measureReal_dist_const_ge P hsqrt hε)
    refine hsmul.congr (fun i ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω' ↦ one_smul ℝ (Z₀ ω'))
    dsimp only
    rw [smul_smul, ← Real.sqrt_mul (by positivity), div_mul_eq_mul_div, mul_comm]
  have hW := hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ₀
  exact tendsto_measureReal_mem_dualConfidenceRegion_chiSquaredAcceptSet
    (T := fun i θ' ω' ↦ twoSampleDivergenceStat (N₁ i) (N₂ i) v D (θ₁ i ω') θ') hθ₀ hk hα₀ hα₁
    (tendstoInDistribution_twoSampleDivergenceStat_chiSquared (θ₂ := fun _ _ ↦ θ₀) hS hv
      (fun ε hε ↦ tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hZ₁ hε)
      (fun _ hε ↦ tendsto_measureReal_norm_sub_self_ge P l θ₀ hε)
      hZ hZ₀ hD_aem hD_diag hD_quad hW) hW

end OneSampleAndConfidenceDuality

end MultivariateQuadraticRemainder

/-! ### 4. Complex-Plane Isometric Bridge (`ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`) -/

section ComplexEuclideanBridge

/-- Real-linear isometry `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` sending `z ↦ (z.re, z.im)` with
inverse `u ↦ ⟨u 0, u 1⟩`, preserving norms, inner products, and Borel measurability for
transporting complex estimators into two-dimensional real Euclidean space. -/
def complexEuclideanEquiv : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun u := ⟨u 0, u 1⟩
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp
  left_inv z := by cases z; rfl
  right_inv u := by ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Complex.norm_def, Complex.normSq_apply, ← sq]

/-- Forward evaluation of `ProbabilityTheory.complexEuclideanEquiv`. -/
@[simp, grind =]
theorem complexEuclideanEquiv_apply (z : ℂ) :
    complexEuclideanEquiv z = WithLp.toLp 2 ![z.re, z.im] := rfl

/-- Inverse evaluation of `ProbabilityTheory.complexEuclideanEquiv`. -/
@[simp, grind =]
theorem complexEuclideanEquiv_symm_apply (u : EuclideanSpace ℝ (Fin 2)) :
    complexEuclideanEquiv.symm u = ⟨u 0, u 1⟩ := rfl

/-- Coordinate `0` of `complexEuclideanEquiv z` is `z.re`. -/
theorem complexEuclideanEquiv_apply_zero (z : ℂ) : complexEuclideanEquiv z 0 = z.re := rfl

/-- Coordinate `1` of `complexEuclideanEquiv z` is `z.im`. -/
theorem complexEuclideanEquiv_apply_one (z : ℂ) : complexEuclideanEquiv z 1 = z.im := rfl

/-- Equivalence of convergence in distribution for `ℂ`-valued random variables and their images
under `ProbabilityTheory.complexEuclideanEquiv` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem tendstoInDistribution_complexEuclideanEquiv_iff
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} {X : (i : ι) → Ω i → ℂ} {Z : Ω' → ℂ} :
    TendstoInDistribution (fun i ω ↦ complexEuclideanEquiv (X i ω)) l
        (fun ω' ↦ complexEuclideanEquiv (Z ω')) P P' ↔
      TendstoInDistribution X l Z P P' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.continuous_comp complexEuclideanEquiv.continuous⟩
  exact (h.continuous_comp complexEuclideanEquiv.symm.continuous).congr
    (fun _ ↦ .of_forall fun ω ↦ complexEuclideanEquiv.symm_apply_apply (X _ ω))
    (.of_forall fun ω' ↦ complexEuclideanEquiv.symm_apply_apply (Z ω'))

end ComplexEuclideanBridge

/-! ### 5. Active Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

private def witnessCovMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private lemma posDef_witnessCovMatrix : witnessCovMatrix.PosDef := by
  let ones : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hones_symm : ones.IsHermitian := by ext i j; rfl
  have hones_psd : ones.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hones_symm fun x ↦ ?_
    have hsq : star x ⬝ᵥ ones.mulVec x = (x 0 + x 1) ^ 2 := by
      simp [ones, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hsq]; exact sq_nonneg _
  have heq : witnessCovMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) + ones := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [witnessCovMatrix, ones]
  rw [heq]
  exact Matrix.PosDef.one.add_posSemidef hones_psd

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` instantiating
`ProbabilityTheory.tendstoInDistribution_twoSampleDivergenceStat_prod_chiSquared` and
`ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile_twoSampleDivergenceStat_prod`: uses
the non-diagonal positive definite covariance matrix `S = [[2, 1], [1, 2]]`, oscillating sample
sizes `N₁ n, N₂ n → ∞` whose relative ratio alternates between `1 / 3` and `2 / 3` (hence does not
converge), a nonzero target `θ₀`, and `D x y = 2⁻¹ * mahalanobisForm S (x - y) + ‖x - y‖ ^ 4` with
nonzero finite-sample remainder at every `n`, proving convergence to `chiSquaredMeasure 2` and
asymptotic level-`α` rejection calibration for all `α ∈ (0, 1)`. -/
theorem exists_tendstoInDistribution_twoSampleDivergenceStat_prod_chiSquared_two_witness :
    let _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
      isProbabilityMeasure_chiSquaredMeasure (by positivity)
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (N₁ N₂ : ℕ → ℕ)
        (θ₁ θ₂ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (θ₀ : EuclideanSpace ℝ (Fin 2))
        (D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
        S.PosDef ∧ S 0 1 ≠ 0 ∧ θ₀ ≠ 0 ∧
        Tendsto N₁ atTop atTop ∧ Tendsto N₂ atTop atTop ∧
        (¬ ∃ c : ℝ, Tendsto (fun n ↦ (N₁ n : ℝ) / ((N₁ n : ℝ) + (N₂ n : ℝ))) atTop (𝓝 c)) ∧
        TendstoInDistribution (fun n ω₁ ↦ √(N₁ n : ℝ) • (θ₁ n ω₁ - θ₀)) atTop id
          (fun _ ↦ multivariateGaussian 0 S) (multivariateGaussian 0 S) ∧
        TendstoInDistribution (fun n ω₂ ↦ √(N₂ n : ℝ) • (θ₂ n ω₂ - θ₀)) atTop id
          (fun _ ↦ multivariateGaussian 0 S) (multivariateGaussian 0 S) ∧
        (∀ᶠ x in 𝓝 θ₀, D x x = 0) ∧
        Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (D p.1 p.2 - (2 * (1 : ℝ))⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
          (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0) ∧
        (∀ n, ∃ ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          twoSampleDivergenceStat (N₁ n) (N₂ n) 1 D (θ₁ n ω.1) (θ₂ n ω.2) ≠
            mahalanobisForm S
              (√(((N₁ n : ℝ) * (N₂ n : ℝ)) / ((N₁ n : ℝ) + (N₂ n : ℝ))) •
                (θ₁ n ω.1 - θ₂ n ω.2))) ∧
        TendstoInDistribution
          (fun n (ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
            twoSampleDivergenceStat (N₁ n) (N₂ n) 1 D (θ₁ n ω.1) (θ₂ n ω.2))
          atTop (id : ℝ → ℝ)
          (fun _ ↦ (multivariateGaussian 0 S).prod (multivariateGaussian 0 S))
          (chiSquaredMeasure 2) ∧
        ∀ α ∈ Ioo (0 : ℝ) 1,
          Tendsto (fun n ↦ ((multivariateGaussian 0 S).prod (multivariateGaussian 0 S)).real
            (chiSquaredRejectSet 2 α
              (fun ω ↦ twoSampleDivergenceStat (N₁ n) (N₂ n) 1 D (θ₁ n ω.1) (θ₂ n ω.2))))
            atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
    isProbabilityMeasure_chiSquaredMeasure (by positivity)
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, WithLp.toLp 2 ![1, 0],
      fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let S : Matrix (Fin 2) (Fin 2) ℝ := witnessCovMatrix
  have hS : S.PosDef := posDef_witnessCovMatrix
  have hS_offdiag : S 0 1 ≠ 0 := by simp [S, witnessCovMatrix]
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hθ₀_ne : θ₀ ≠ 0 :=
    fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
  let N₁ : ℕ → ℕ := fun n ↦ if Even n then n + 1 else 2 * (n + 1)
  let N₂ : ℕ → ℕ := fun n ↦ if Even n then 2 * (n + 1) else n + 1
  have hN₁_pos (n : ℕ) : 0 < (N₁ n : ℝ) := Nat.cast_pos.mpr (by dsimp [N₁]; split_ifs <;> omega)
  have hN₂_pos (n : ℕ) : 0 < (N₂ n : ℝ) := Nat.cast_pos.mpr (by dsimp [N₂]; split_ifs <;> omega)
  have hN₁_top : Tendsto N₁ atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by dsimp [N₁]; split_ifs <;> omega⟩
  have hN₂_top : Tendsto N₂ atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by dsimp [N₂]; split_ifs <;> omega⟩
  have hno_ratio : ¬ ∃ c : ℝ,
      Tendsto (fun n ↦ (N₁ n : ℝ) / ((N₁ n : ℝ) + (N₂ n : ℝ))) atTop (𝓝 c) := by
    rintro ⟨c, hc⟩
    have heven_top : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have hodd_top : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have heven_eq (k : ℕ) :
        (N₁ (2 * k) : ℝ) / ((N₁ (2 * k) : ℝ) + (N₂ (2 * k) : ℝ)) = 1 / 3 := by
      have hev : Even (2 * k) := even_two_mul k
      have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
      dsimp [N₁, N₂]; rw [ite_eq_left hev, ite_eq_left hev]
      push_cast; field_simp [hk_pos.ne']; ring
    have hodd_eq (k : ℕ) :
        (N₁ (2 * k + 1) : ℝ) / ((N₁ (2 * k + 1) : ℝ) + (N₂ (2 * k + 1) : ℝ)) = 2 / 3 := by
      have hnev : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
      have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
      dsimp [N₁, N₂]; rw [ite_eq_right hnev, ite_eq_right hnev]
      push_cast; field_simp [hk_pos.ne']; ring
    have hc1 : c = 1 / 3 := tendsto_nhds_unique (hc.comp heven_top)
      (by simp_rw [Function.comp_def, heven_eq]; exact tendsto_const_nhds)
    have hc2 : c = 2 / 3 := tendsto_nhds_unique (hc.comp hodd_top)
      (by simp_rw [Function.comp_def, hodd_eq]; exact tendsto_const_nhds)
    linarith
  let θ₁ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun n ω₁ ↦ θ₀ + (√(N₁ n : ℝ))⁻¹ • ω₁
  let θ₂ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun n ω₂ ↦ θ₀ + (√(N₂ n : ℝ))⁻¹ • ω₂
  have h₁ : TendstoInDistribution (fun n ω₁ ↦ √(N₁ n : ℝ) • (θ₁ n ω₁ - θ₀)) atTop id
      (fun _ ↦ P₀) P₀ := by
    have heq : (fun n (ω₁ : EuclideanSpace ℝ (Fin 2)) ↦ √(N₁ n : ℝ) • (θ₁ n ω₁ - θ₀)) =
        fun _ ↦ id := by ext n ω₁ i; simp [θ₁, smul_smul, (Real.sqrt_pos.mpr (hN₁_pos n)).ne']
    rw [heq]; exact tendstoInDistribution_const aemeasurable_id
  have h₂ : TendstoInDistribution (fun n ω₂ ↦ √(N₂ n : ℝ) • (θ₂ n ω₂ - θ₀)) atTop id
      (fun _ ↦ P₀) P₀ := by
    have heq : (fun n (ω₂ : EuclideanSpace ℝ (Fin 2)) ↦ √(N₂ n : ℝ) • (θ₂ n ω₂ - θ₀)) =
        fun _ ↦ id := by ext n ω₂ i; simp [θ₂, smul_smul, (Real.sqrt_pos.mpr (hN₂_pos n)).ne']
    rw [heq]; exact tendstoInDistribution_const aemeasurable_id
  let D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x y ↦ 2⁻¹ * mahalanobisForm S (x - y) + ‖x - y‖ ^ 4
  have hD_diag : ∀ᶠ x in 𝓝 θ₀, D x x = 0 := .of_forall fun x ↦ by simp [D]
  have hD_quad : Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (D p.1 p.2 - (2 * (1 : ℝ))⁻¹ * mahalanobisForm S (p.1 - p.2)) / ‖p.1 - p.2‖ ^ 2)
      (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖p.1 - p.2‖ ^ 2) := ((continuous_fst.sub continuous_snd).norm).pow 2
    have h0 : Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖p.1 - p.2‖ ^ 2) (𝓝 (θ₀, θ₀) ⊓ 𝓟 {p | p.1 ≠ p.2}) (𝓝 0) := by
      simpa using (hcont.tendsto (θ₀, θ₀)).mono_left inf_le_left
    refine h0.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
    refine .of_forall fun p hp ↦ ?_
    have hne : ‖p.1 - p.2‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
    dsimp [D]; field_simp [hne]; ring
  have hD_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      D p.1 p.2) :=
    (continuous_const.mul ((continuous_mahalanobisForm S).comp
      (continuous_fst.sub continuous_snd))).add
      (((continuous_fst.sub continuous_snd).norm).pow 4)
  have hD_aem (n : ℕ) : AEMeasurable
      (fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ D (θ₁ n ω.1) (θ₂ n ω.2))
      (P₀.prod P₀) := by
    have hθ_cont : Continuous
        (fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (θ₁ n ω.1, θ₂ n ω.2)) := by
      dsimp [θ₁, θ₂]; fun_prop
    exact (hD_cont.comp hθ_cont).measurable.aemeasurable
  have hrem_ne (n : ℕ) : ∃ ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      twoSampleDivergenceStat (N₁ n) (N₂ n) 1 D (θ₁ n ω.1) (θ₂ n ω.2) ≠
        mahalanobisForm S
          (√(((N₁ n : ℝ) * (N₂ n : ℝ)) / ((N₁ n : ℝ) + (N₂ n : ℝ))) •
            (θ₁ n ω.1 - θ₂ n ω.2)) := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    refine ⟨(e₀, 0), ?_⟩
    let m : ℝ := ((N₁ n : ℝ) * (N₂ n : ℝ)) / ((N₁ n : ℝ) + (N₂ n : ℝ))
    have hm_pos : 0 < m :=
      div_pos (mul_pos (hN₁_pos n) (hN₂_pos n)) (add_pos (hN₁_pos n) (hN₂_pos n))
    have hdiff : θ₁ n e₀ - θ₂ n 0 = (√(N₁ n : ℝ))⁻¹ • e₀ := by simp [θ₁, θ₂]
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [e₀]
    have hdiff_norm_pos : 0 < ‖θ₁ n e₀ - θ₂ n 0‖ := by
      rw [hdiff, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      exact inv_pos.mpr (Real.sqrt_pos.mpr (hN₁_pos n))
    have hsub_pos : 0 < twoSampleDivergenceStat (N₁ n) (N₂ n) 1 D (θ₁ n e₀) (θ₂ n 0) -
        mahalanobisForm S (√m • (θ₁ n e₀ - θ₂ n 0)) := by
      have heq : twoSampleDivergenceStat (N₁ n) (N₂ n) 1 D (θ₁ n e₀) (θ₂ n 0) -
          mahalanobisForm S (√m • (θ₁ n e₀ - θ₂ n 0)) = 2 * m * ‖θ₁ n e₀ - θ₂ n 0‖ ^ 4 := by
        rw [twoSampleDivergenceStat_def, mahalanobisForm_smul, Real.sq_sqrt hm_pos.le]
        dsimp [D, m]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      rw [heq]; positivity
    exact sub_ne_zero.mp hsub_pos.ne'
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hW : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure (Fintype.card (Fin 2)))
      (chiSquaredMeasure 2) := hcard ▸ HasLaw.id
  have hconv := tendstoInDistribution_twoSampleDivergenceStat_prod_chiSquared
    hS one_ne_zero hN₁_top hN₂_top h₁ h₂ HasLaw.id hD_aem hD_diag hD_quad hW
  have hcal : ∀ α ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (P₀.prod P₀).real
        (chiSquaredRejectSet 2 α
          (fun ω ↦ twoSampleDivergenceStat (N₁ n) (N₂ n) 1 D (θ₁ n ω.1) (θ₂ n ω.2))))
        atTop (𝓝 α) := by
    rintro α ⟨hα₀, hα₁⟩
    simpa only [chiSquaredRejectSet_def, hcard, Nat.cast_ofNat] using
      tendsto_measureReal_gt_chiSquaredQuantile_twoSampleDivergenceStat_prod
        hS one_ne_zero hα₀ hα₁ hN₁_top hN₂_top h₁ h₂ HasLaw.id hD_aem hD_diag hD_quad
  exact ⟨hnt, S, N₁, N₂, θ₁, θ₂, θ₀, D, hS, hS_offdiag, hθ₀_ne, hN₁_top, hN₂_top, hno_ratio,
    h₁, h₂, hD_diag, hD_quad, hrem_ne, hconv, hcal⟩

end NonVacuityWitness

end ProbabilityTheory

end
