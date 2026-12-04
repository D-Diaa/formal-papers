module

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Statistics.HypothesisTesting.StudentT
public import PaperLib.Statistics.TwoSampleTest.PooledVariance

/-!
# Noncentral Student-$t$ Laws for Shifted Two-Sample Pooled $t$-Statistics

Exact finite-sample noncentral Student's $t$ distribution of the shifted pooled two-sample
$t$-statistic `ProbabilityTheory.twoSampleTStatisticSub` built on
`ProbabilityTheory.pooledSampleVar`, `ProbabilityTheory.twoSampleStdErrFactor`,
`ProbabilityTheory.twoSampleTStatistic`, and `ProbabilityTheory.unbiasedSampleVariance`.

## Main declarations

- `ProbabilityTheory.twoSampleTStatisticSub`,
  `ProbabilityTheory.twoSampleTStatisticSub_zero`,
  `ProbabilityTheory.pooledSampleVar_of_card_eq_unbiasedSampleVariance`,
  `ProbabilityTheory.twoSampleStdErrFactor_fin_eq`,
  `ProbabilityTheory.twoSampleTStatisticSub_fin_eq`: shifted two-sample pooled $t$-statistic
  and equal-size `Fin n` algebraic identities.
- `ProbabilityTheory.twoSampleGaussianMeasure`,
  `ProbabilityTheory.hasLaw_twoSampleTStatisticSub_twoSampleGaussianMeasure`,
  `ProbabilityTheory.map_twoSampleTStatisticSub_twoSampleGaussianMeasure`,
  `ProbabilityTheory.hasLaw_twoSampleTStatistic_twoSampleGaussianMeasure`,
  `ProbabilityTheory.hasLaw_twoSampleTStatisticSub_twoSampleGaussianMeasure_of_sub_eq`,
  `ProbabilityTheory.map_twoSampleTStatisticSub_twoSampleGaussianMeasure_of_sub_eq`,
  `ProbabilityTheory.hasLaw_twoSampleTStatisticSub_of_indepFun`: exact finite-sample noncentral and
  central Student's $t$ laws under homoscedastic independent Gaussian sampling.
- `ProbabilityTheory.ae_pos_pooledSampleVar_twoSampleGaussianMeasure`,
  `ProbabilityTheory.ae_pos_pooledStdErr_twoSampleGaussianMeasure`,
  `ProbabilityTheory.strictAnti_cdf_map_twoSampleTStatisticSub`,
  `ProbabilityTheory.strictMono_measureReal_Ioi_map_twoSampleTStatisticSub`,
  `ProbabilityTheory.map_twoSampleTStatistic_fin_ten_witness`: almost-sure positivity of the
  pooled variance and standard error, strict stochastic monotonicity in the mean shift, and a
  balanced `Fin 10` (`ν = 18`) witness.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

section ShiftedTwoSampleStatistic

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Shifted pooled two-sample Student's $t$-statistic
`(sampleMean x - sampleMean y - θ₀) / (√(pooledSampleVar x y) * twoSampleStdErrFactor ι₁ ι₂)`,
defaulting to `0` when `pooledSampleVar x y = 0`. -/
def twoSampleTStatisticSub (θ₀ : ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (sampleMean x - sampleMean y - θ₀) / (√(pooledSampleVar x y) * twoSampleStdErrFactor ι₁ ι₂)

/-- Definitional unfolding of `ProbabilityTheory.twoSampleTStatisticSub`. -/
theorem twoSampleTStatisticSub_def (θ₀ : ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    twoSampleTStatisticSub θ₀ x y =
      (sampleMean x - sampleMean y - θ₀) /
        (√(pooledSampleVar x y) * twoSampleStdErrFactor ι₁ ι₂) := rfl

/-- At `θ₀ = 0`, `ProbabilityTheory.twoSampleTStatisticSub 0` reduces to
`ProbabilityTheory.twoSampleTStatistic`. -/
@[simp]
theorem twoSampleTStatisticSub_zero (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    twoSampleTStatisticSub 0 x y = twoSampleTStatistic x y := by
  rw [twoSampleTStatisticSub_def, twoSampleTStatistic_apply, sub_zero]

/-- Joint measurability of `ProbabilityTheory.twoSampleTStatisticSub θ₀`. -/
@[fun_prop]
theorem measurable_twoSampleTStatisticSub (θ₀ : ℝ) :
    Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ twoSampleTStatisticSub θ₀ p.1 p.2) := by
  have hm_mean1 : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hm_mean2 : Measurable (sampleMean : (ι₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  simp_rw [twoSampleTStatisticSub_def]
  exact (((hm_mean1.comp measurable_fst).sub (hm_mean2.comp measurable_snd)).sub
    measurable_const).div ((measurable_pooledSampleVar.sqrt).mul measurable_const)

/-- Under `|ι₁| = |ι₂|` and `1 < |ι₁|`, `pooledSampleVar x y` is the arithmetic mean of
`unbiasedSampleVariance x` and `unbiasedSampleVariance y`. -/
theorem pooledSampleVar_of_card_eq_unbiasedSampleVariance
    (hcard_eq : Fintype.card ι₁ = Fintype.card ι₂) (h₁ : 1 < Fintype.card ι₁)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    pooledSampleVar x y = (unbiasedSampleVariance x + unbiasedSampleVariance y) / 2 := by
  rw [pooledSampleVar_of_card_eq hcard_eq h₁, unbiasedSampleVariance_def,
    unbiasedSampleVariance_def, sampleSumSqDev_def, sampleSumSqDev_def, hcard_eq]

/-- Equal-size specialization `twoSampleStdErrFactor (Fin n) (Fin n) = √(2 / n)` for `1 ≤ n`. -/
theorem twoSampleStdErrFactor_fin_eq {n : ℕ} (hn : 1 ≤ n) :
    twoSampleStdErrFactor (Fin n) (Fin n) = √(2 / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [twoSampleStdErrFactor_def]
  simp only [Fintype.card_fin]
  congr 1
  field_simp [hn0]
  ring

/-- Equal-size specialization of `ProbabilityTheory.twoSampleTStatisticSub` on `Fin n` (`2 ≤ n`).
-/
theorem twoSampleTStatisticSub_fin_eq {n : ℕ} (hn : 2 ≤ n) (θ₀ : ℝ) (x y : Fin n → ℝ) :
    twoSampleTStatisticSub θ₀ x y =
      √((n : ℝ) / 2) * (sampleMean x - sampleMean y - θ₀) /
        √((unbiasedSampleVariance x + unbiasedSampleVariance y) / 2) := by
  have hcard1 : 1 < Fintype.card (Fin n) := by simp; omega
  have hsqrt_inv : (√(2 / (n : ℝ)))⁻¹ = √((n : ℝ) / 2) := by
    rw [← Real.sqrt_inv, inv_div]
  rw [twoSampleTStatisticSub_def,
    pooledSampleVar_of_card_eq_unbiasedSampleVariance (ι₁ := Fin n) (ι₂ := Fin n) rfl hcard1,
    twoSampleStdErrFactor_fin_eq (by omega), div_mul_eq_div_div, div_eq_mul_inv _ √(2 / (n : ℝ)),
    mul_comm _ (√(2 / (n : ℝ)))⁻¹, hsqrt_inv, ← mul_div_assoc]

end ShiftedTwoSampleStatistic

section NoncentralTwoSampleLaw

/-- Product measure `(∏_{i : ι₁} N(μ₁, v)) ⊗ (∏_{j : ι₂} N(μ₂, v))` of two independent
homoscedastic Gaussian samples of sizes `Fintype.card ι₁` and `Fintype.card ι₂`. -/
def twoSampleGaussianMeasure (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂]
    (μ₁ μ₂ : ℝ) (v : ℝ≥0) : Measure ((ι₁ → ℝ) × (ι₂ → ℝ)) :=
  (Measure.pi fun _ : ι₁ ↦ gaussianReal μ₁ v).prod (Measure.pi fun _ : ι₂ ↦ gaussianReal μ₂ v)

/-- Definitional unfolding of `ProbabilityTheory.twoSampleGaussianMeasure`. -/
theorem twoSampleGaussianMeasure_def (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂]
    (μ₁ μ₂ : ℝ) (v : ℝ≥0) :
    twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ v =
      (Measure.pi fun _ : ι₁ ↦ gaussianReal μ₁ v).prod
        (Measure.pi fun _ : ι₂ ↦ gaussianReal μ₂ v) := rfl

/-- `ProbabilityTheory.twoSampleGaussianMeasure` is a probability measure for every choice of
parameters. -/
instance isProbabilityMeasure_twoSampleGaussianMeasure (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂]
    (μ₁ μ₂ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ v) := by
  rw [twoSampleGaussianMeasure_def]
  infer_instance

private lemma card_add_sub_two_pos {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) :
    (0 : ℝ) < (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2 := by
  have : (2 : ℝ) < (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ := by exact_mod_cast hcard
  linarith

private lemma map_prodProdProdComm {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (ν₁ : Measure β) (μ₂ : Measure γ) (ν₂ : Measure δ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod ν₁).prod (μ₂.prod ν₂)).map (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) =
      (μ₁.prod μ₂).prod (ν₁.prod ν₂) := by
  let f : (α × β) × (γ × δ) → (α × γ) × (β × δ) := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hf : Measurable f := by fun_prop
  rw [Measure.map_apply hf (hs.prod ht), Measure.prod_apply ((hs.prod ht).preimage hf)]
  have hslice (x : α × β) :
      (μ₂.prod ν₂) (Prod.mk x ⁻¹' (f ⁻¹' (s ×ˢ t))) =
        μ₂ (Prod.mk x.1 ⁻¹' s) * ν₂ (Prod.mk x.2 ⁻¹' t) := by
    have hpre : Prod.mk x ⁻¹' (f ⁻¹' (s ×ˢ t)) = (Prod.mk x.1 ⁻¹' s) ×ˢ (Prod.mk x.2 ⁻¹' t) := by
      ext y
      simp [f]
    rw [hpre, Measure.prod_prod]
  simp_rw [hslice]
  have hm_s : Measurable fun a : α ↦ μ₂ (Prod.mk a ⁻¹' s) := measurable_measure_prodMk_left hs
  have hm_t : Measurable fun b : β ↦ ν₂ (Prod.mk b ⁻¹' t) := measurable_measure_prodMk_left ht
  have hm_st : Measurable fun x : α × β ↦ μ₂ (Prod.mk x.1 ⁻¹' s) * ν₂ (Prod.mk x.2 ⁻¹' t) :=
    (hm_s.comp measurable_fst).mul (hm_t.comp measurable_snd)
  rw [lintegral_prod _ hm_st.aemeasurable]
  simp_rw [lintegral_const_mul _ hm_t]
  rw [lintegral_mul_const _ hm_s, ← Measure.prod_apply hs, ← Measure.prod_apply ht]

private lemma map_standardizedDiff_prod_gaussianReal {μ₁ μ₂ s : ℝ} (hs : 0 < s)
    {v₁ v₂ : ℝ≥0} (hv : (v₁ : ℝ) + v₂ = s ^ 2) :
    ((gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂)).map
        (fun m : ℝ × ℝ ↦ (m.1 - m.2 - (μ₁ - μ₂)) / s) =
      gaussianReal 0 1 := by
  have hsub : ((gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂)).map
      (Prod.map (fun x : ℝ ↦ x - μ₁) (fun y : ℝ ↦ μ₂ - y)) =
      (gaussianReal 0 v₁).prod (gaussianReal 0 v₂) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      gaussianReal_map_sub_const, gaussianReal_map_const_sub, sub_self, sub_self]
  have hadd : ((gaussianReal (0 : ℝ) v₁).prod (gaussianReal (0 : ℝ) v₂)).map
      (fun q : ℝ × ℝ ↦ q.1 + q.2) = gaussianReal 0 (v₁ + v₂) := by
    change gaussianReal (0 : ℝ) v₁ ∗ gaussianReal (0 : ℝ) v₂ = _
    rw [gaussianReal_conv_gaussianReal, add_zero]
  have hdiv : (gaussianReal (0 : ℝ) (v₁ + v₂)).map (fun u : ℝ ↦ u / s) = gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const, zero_div]
    congr 1
    apply NNReal.coe_injective
    change ((v₁ : ℝ) + v₂) / s ^ 2 = 1
    rw [hv, div_self (pow_ne_zero 2 hs.ne')]
  have hcomp : (fun m : ℝ × ℝ ↦ (m.1 - m.2 - (μ₁ - μ₂)) / s) =
      (fun u : ℝ ↦ u / s) ∘ (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘
        Prod.map (fun x : ℝ ↦ x - μ₁) (fun y : ℝ ↦ μ₂ - y) := by
    funext m
    dsimp only [Function.comp_apply, Prod.map]
    congr 1
    ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), hsub, hadd, hdiv]

private lemma map_standardizedPair_twoSampleGaussianMeasure
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun z ↦
          ((sampleMean z.1 - sampleMean z.2 - (μ₁ - μ₂)) / (σ * twoSampleStdErrFactor ι₁ ι₂),
            sampleSumSqDev z.1 / σ ^ 2 + sampleSumSqDev z.2 / σ ^ 2)) =
      (gaussianReal 0 1).prod
        (chiSquaredMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)) := by
  let n₁ : ℝ := Fintype.card ι₁
  let n₂ : ℝ := Fintype.card ι₂
  have hn₁ : 0 < n₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hn₂ : 0 < n₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hk₁ : 0 ≤ n₁ - 1 := by
    have h1 : (1 : ℝ) ≤ Fintype.card ι₁ := by exact_mod_cast Fintype.card_pos (α := ι₁)
    linarith
  have hk₂ : 0 ≤ n₂ - 1 := by
    have h1 : (1 : ℝ) ≤ Fintype.card ι₂ := by exact_mod_cast Fintype.card_pos (α := ι₂)
    linarith
  let v₁ : ℝ≥0 := ⟨σ ^ 2 / n₁, by positivity⟩
  let v₂ : ℝ≥0 := ⟨σ ^ 2 / n₂, by positivity⟩
  let _ := isProbabilityMeasure_chiSquaredMeasure hk₁
  let _ := isProbabilityMeasure_chiSquaredMeasure hk₂
  let f₁ : (ι₁ → ℝ) → ℝ × ℝ := fun x ↦ (sampleMean x, sampleSumSqDev x / σ ^ 2)
  let f₂ : (ι₂ → ℝ) → ℝ × ℝ := fun y ↦ (sampleMean y, sampleSumSqDev y / σ ^ 2)
  have hm_mean1 : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hm_mean2 : Measurable (sampleMean : (ι₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by fun_prop
  let _ : IsProbabilityMeasure (gaussianReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  have hcochran :
      (twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩).map (Prod.map f₁ f₂) =
        ((gaussianReal μ₁ v₁).prod (chiSquaredMeasure (n₁ - 1))).prod
          ((gaussianReal μ₂ v₂).prod (chiSquaredMeasure (n₂ - 1))) := by
    rw [twoSampleGaussianMeasure_def ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩,
      ← Measure.map_prod_map _ _ hf₁ hf₂,
      map_sampleMean_sampleSumSqDev_pi_gaussianReal μ₁ hσ,
      map_sampleMean_sampleSumSqDev_pi_gaussianReal μ₂ hσ]
  let swapInner : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  let s := σ * twoSampleStdErrFactor ι₁ ι₂
  have hs : 0 < s := mul_pos hσ (twoSampleStdErrFactor_pos Fintype.card_pos Fintype.card_pos)
  have hv_sum : (v₁ : ℝ) + v₂ = s ^ 2 := by
    change σ ^ 2 / n₁ + σ ^ 2 / n₂ = (σ * twoSampleStdErrFactor ι₁ ι₂) ^ 2
    rw [mul_pow, twoSampleStdErrFactor_def, Real.sq_sqrt (by positivity)]
    dsimp [n₁, n₂]
    ring
  let g_num : ℝ × ℝ → ℝ := fun m ↦ (m.1 - m.2 - (μ₁ - μ₂)) / s
  let g_den : ℝ × ℝ → ℝ := fun q ↦ q.1 + q.2
  have hchi :
      ((chiSquaredMeasure (n₁ - 1)).prod (chiSquaredMeasure (n₂ - 1))).map g_den =
        chiSquaredMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2) := by
    change chiSquaredMeasure (n₁ - 1) ∗ chiSquaredMeasure (n₂ - 1) = _
    rw [chiSquaredMeasure_conv_chiSquaredMeasure hk₁ hk₂]
    congr 1
    dsimp [n₁, n₂]
    ring
  have htarget :
      (fun z : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
          ((sampleMean z.1 - sampleMean z.2 - (μ₁ - μ₂)) / s,
            sampleSumSqDev z.1 / σ ^ 2 + sampleSumSqDev z.2 / σ ^ 2)) =
        Prod.map g_num g_den ∘ swapInner ∘ Prod.map f₁ f₂ := rfl
  rw [htarget, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), hcochran,
    map_prodProdProdComm, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    map_standardizedDiff_prod_gaussianReal hs hv_sum, hchi]

/-- **Exact finite-sample noncentral Student-$t$ law (`HasLaw` form)** of
`ProbabilityTheory.twoSampleTStatisticSub θ₀` under `twoSampleGaussianMeasure` (`0 < σ`,
`Nonempty ι₁`, `Nonempty ι₂`, `2 < Fintype.card ι₁ + Fintype.card ι₂`). -/
theorem hasLaw_twoSampleTStatisticSub_twoSampleGaussianMeasure
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) (μ₁ μ₂ θ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ twoSampleTStatisticSub θ₀ p.1 p.2)
      (noncentralTMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)
        ((μ₁ - μ₂ - θ₀) / (σ * twoSampleStdErrFactor ι₁ ι₂)))
      (twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  set ν := (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2
  have hν : 0 < ν := card_add_sub_two_pos hcard
  set s := σ * twoSampleStdErrFactor ι₁ ι₂
  have hs : 0 < s := mul_pos hσ (twoSampleStdErrFactor_pos Fintype.card_pos Fintype.card_pos)
  set δ := (μ₁ - μ₂ - θ₀) / s
  let _ := isProbabilityMeasure_chiSquaredMeasure hν.le
  have hm_mean1 : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hm_mean2 : Measurable (sampleMean : (ι₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hpair : HasLaw
      (fun z : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ((sampleMean z.1 - sampleMean z.2 - (μ₁ - μ₂)) / s,
          sampleSumSqDev z.1 / σ ^ 2 + sampleSumSqDev z.2 / σ ^ 2))
      ((gaussianReal 0 1).prod (chiSquaredMeasure ν))
      (twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    ⟨by fun_prop, map_standardizedPair_twoSampleGaussianMeasure μ₁ μ₂ hσ⟩
  have hratio : HasLaw (fun p : ℝ × ℝ ↦ (p.1 + δ) / √(p.2 / ν))
      (noncentralTMeasure ν δ) ((gaussianReal 0 1).prod (chiSquaredMeasure ν)) :=
    ⟨by fun_prop, (noncentralTMeasure_eq_map hν δ).symm⟩
  refine (hratio.fun_comp hpair).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [twoSampleTStatisticSub_def]
  have hnum :
      (sampleMean z.1 - sampleMean z.2 - (μ₁ - μ₂)) / s + δ =
        (sampleMean z.1 - sampleMean z.2 - θ₀) / s := by
    dsimp only [δ]
    rw [← add_div]
    congr 1
    ring
  have hden :
      √((sampleSumSqDev z.1 / σ ^ 2 + sampleSumSqDev z.2 / σ ^ 2) / ν) =
        √(pooledSampleVar z.1 z.2) / σ := by
    have hrew :
        (sampleSumSqDev z.1 / σ ^ 2 + sampleSumSqDev z.2 / σ ^ 2) / ν =
          pooledSampleVar z.1 z.2 / σ ^ 2 := by
      rw [pooledSampleVar_apply, ← add_div, div_right_comm]
    rw [hrew, Real.sqrt_div (pooledSampleVar_nonneg hcard z.1 z.2), Real.sqrt_sq hσ.le]
  rw [hnum, hden]
  dsimp only [s]
  set b := √(pooledSampleVar z.1 z.2)
  set f := twoSampleStdErrFactor ι₁ ι₂
  by_cases hb : b = 0
  · simp [hb]
  · have hf : f ≠ 0 := (twoSampleStdErrFactor_pos Fintype.card_pos Fintype.card_pos).ne'
    field_simp [hσ.ne', hb, hf]

/-- Pushforward measure form of
`ProbabilityTheory.hasLaw_twoSampleTStatisticSub_twoSampleGaussianMeasure`. -/
theorem map_twoSampleTStatisticSub_twoSampleGaussianMeasure
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) (μ₁ μ₂ θ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ twoSampleTStatisticSub θ₀ p.1 p.2) =
      noncentralTMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)
        ((μ₁ - μ₂ - θ₀) / (σ * twoSampleStdErrFactor ι₁ ι₂)) :=
  (hasLaw_twoSampleTStatisticSub_twoSampleGaussianMeasure hcard μ₁ μ₂ θ₀ hσ).map_eq

/-- Exact noncentral Student-$t$ law of `ProbabilityTheory.twoSampleTStatistic` (`θ₀ = 0`) under
`twoSampleGaussianMeasure`. -/
theorem hasLaw_twoSampleTStatistic_twoSampleGaussianMeasure
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ twoSampleTStatistic p.1 p.2)
      (noncentralTMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)
        ((μ₁ - μ₂) / (σ * twoSampleStdErrFactor ι₁ ι₂)))
      (twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  simpa using hasLaw_twoSampleTStatisticSub_twoSampleGaussianMeasure hcard μ₁ μ₂ 0 hσ

/-- Under the sharp null hypothesis `μ₁ - μ₂ = θ₀`, `ProbabilityTheory.twoSampleTStatisticSub θ₀`
has the central Student's $t$ distribution (`HasLaw` form). -/
theorem hasLaw_twoSampleTStatisticSub_twoSampleGaussianMeasure_of_sub_eq
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) {μ₁ μ₂ θ₀ : ℝ} (hnull : μ₁ - μ₂ = θ₀)
    {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ twoSampleTStatisticSub θ₀ p.1 p.2)
      (studentTMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2))
      (twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  simpa [hnull] using hasLaw_twoSampleTStatisticSub_twoSampleGaussianMeasure hcard μ₁ μ₂ θ₀ hσ

/-- Pushforward measure form of the central null distribution of
`ProbabilityTheory.twoSampleTStatisticSub θ₀` when `μ₁ - μ₂ = θ₀`. -/
theorem map_twoSampleTStatisticSub_twoSampleGaussianMeasure_of_sub_eq
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) {μ₁ μ₂ θ₀ : ℝ} (hnull : μ₁ - μ₂ = θ₀)
    {σ : ℝ} (hσ : 0 < σ) :
    (twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ twoSampleTStatisticSub θ₀ p.1 p.2) =
      studentTMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2) :=
  (hasLaw_twoSampleTStatisticSub_twoSampleGaussianMeasure_of_sub_eq hcard hnull hσ).map_eq

/-- Random-variable transfer form of
`ProbabilityTheory.hasLaw_twoSampleTStatisticSub_twoSampleGaussianMeasure`. -/
theorem hasLaw_twoSampleTStatisticSub_of_indepFun
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    {P : Measure Ω} {X : ι₁ → Ω → ℝ} {Y : ι₂ → Ω → ℝ}
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) {μ₁ μ₂ : ℝ} (θ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P)
    (hindXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : ∀ j, HasLaw (Y j) (gaussianReal μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ twoSampleTStatisticSub θ₀ (fun i ↦ X i ω) (fun j ↦ Y j ω))
      (noncentralTMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)
        ((μ₁ - μ₂ - θ₀) / (σ * twoSampleStdErrFactor ι₁ ι₂))) P := by
  let _ : IsProbabilityMeasure (gaussianReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure P := (hX (Classical.arbitrary ι₁)).isProbabilityMeasure
  have hjoint : HasLaw (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω))
      (twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    rw [twoSampleGaussianMeasure_def ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩]
    exact hindXY.hasLaw_prod (hindX.hasLaw_pi hX) (hindY.hasLaw_pi hY)
  exact (hasLaw_twoSampleTStatisticSub_twoSampleGaussianMeasure hcard μ₁ μ₂ θ₀ hσ).fun_comp hjoint

/-- Almost-sure positivity of `ProbabilityTheory.pooledSampleVar` under `twoSampleGaussianMeasure`
when `2 < Fintype.card ι₁ + Fintype.card ι₂` and `0 < σ`. -/
theorem ae_pos_pooledSampleVar_twoSampleGaussianMeasure
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ z ∂twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩,
      0 < pooledSampleVar z.1 z.2 := by
  set ν := (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2
  have hν : 0 < ν := card_add_sub_two_pos hcard
  let _ := isProbabilityMeasure_chiSquaredMeasure hν.le
  let V : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun z ↦
    sampleSumSqDev z.1 / σ ^ 2 + sampleSumSqDev z.2 / σ ^ 2
  have hV_law : HasLaw V (chiSquaredMeasure ν)
      (twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) := by
    have hm_mean1 : Measurable (sampleMean : (ι₁ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
    have hm_mean2 : Measurable (sampleMean : (ι₂ → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
    have hpair : HasLaw
        (fun z : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
          ((sampleMean z.1 - sampleMean z.2 - (μ₁ - μ₂)) /
              (σ * twoSampleStdErrFactor ι₁ ι₂), V z))
        ((gaussianReal 0 1).prod (chiSquaredMeasure ν))
        (twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) :=
      ⟨by fun_prop, map_standardizedPair_twoSampleGaussianMeasure μ₁ μ₂ hσ⟩
    exact MeasureTheory.measurePreserving_snd.hasLaw.fun_comp hpair
  have hae_chi : ∀ᵐ v ∂(twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩).map V,
      0 < v := by
    rw [hV_law.map_eq]
    exact ae_pos_chiSquaredMeasure hν
  have hae_V : ∀ᵐ z ∂twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩, 0 < V z :=
    (ae_map_iff hV_law.aemeasurable (measurableSet_Ioi (a := (0 : ℝ)))).mp hae_chi
  filter_upwards [hae_V] with z hz
  have hsum_pos : 0 < sampleSumSqDev z.1 + sampleSumSqDev z.2 := by
    have hV_eq : V z = (sampleSumSqDev z.1 + sampleSumSqDev z.2) / σ ^ 2 := by
      dsimp only [V]
      rw [add_div]
    rw [hV_eq] at hz
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hσ)).mp hz
  rw [pooledSampleVar_apply]
  exact div_pos hsum_pos hν

/-- Almost-sure positivity of the pooled standard error
`√(pooledSampleVar z.1 z.2) * twoSampleStdErrFactor ι₁ ι₂` under `twoSampleGaussianMeasure`. -/
theorem ae_pos_pooledStdErr_twoSampleGaussianMeasure
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ z ∂twoSampleGaussianMeasure ι₁ ι₂ μ₁ μ₂ ⟨σ ^ 2, sq_nonneg σ⟩,
      0 < √(pooledSampleVar z.1 z.2) * twoSampleStdErrFactor ι₁ ι₂ := by
  filter_upwards [ae_pos_pooledSampleVar_twoSampleGaussianMeasure hcard μ₁ μ₂ hσ] with z hz
  exact mul_pos (Real.sqrt_pos.mpr hz)
    (twoSampleStdErrFactor_pos Fintype.card_pos Fintype.card_pos)

/-- Strict antitonicity of the cumulative distribution function of `twoSampleTStatisticSub θ₀` in
the mean-difference parameter `θ = μ₁ - μ₂` (`μ₁ = μ₂ + θ`). -/
theorem strictAnti_cdf_map_twoSampleTStatisticSub
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) (μ₂ θ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    StrictAnti fun θ ↦
      cdf ((twoSampleGaussianMeasure ι₁ ι₂ (μ₂ + θ) μ₂ ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ twoSampleTStatisticSub θ₀ p.1 p.2)) t := by
  have hν : 0 < (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2 := card_add_sub_two_pos hcard
  have hs : 0 < σ * twoSampleStdErrFactor ι₁ ι₂ :=
    mul_pos hσ (twoSampleStdErrFactor_pos Fintype.card_pos Fintype.card_pos)
  have hshift : StrictMono fun θ : ℝ ↦ (μ₂ + θ - μ₂ - θ₀) / (σ * twoSampleStdErrFactor ι₁ ι₂) := by
    intro θ₁ θ₂ hθ
    exact div_lt_div_of_pos_right (by linarith) hs
  have heq :
      (fun θ ↦ cdf ((twoSampleGaussianMeasure ι₁ ι₂ (μ₂ + θ) μ₂ ⟨σ ^ 2, sq_nonneg σ⟩).map
          (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ twoSampleTStatisticSub θ₀ p.1 p.2)) t) =
        (fun δ ↦ cdf (noncentralTMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2) δ) t) ∘
          fun θ ↦ (μ₂ + θ - μ₂ - θ₀) / (σ * twoSampleStdErrFactor ι₁ ι₂) := by
    funext θ
    rw [Function.comp_apply,
      map_twoSampleTStatisticSub_twoSampleGaussianMeasure hcard (μ₂ + θ) μ₂ θ₀ hσ]
  rw [heq]
  exact (strictAnti_cdf_noncentralTMeasure hν t).comp_strictMono hshift

/-- Strict monotonicity of the upper-tail rejection probability of `twoSampleTStatisticSub θ₀` in
the mean-difference parameter `θ = μ₁ - μ₂` (`μ₁ = μ₂ + θ`). -/
theorem strictMono_measureReal_Ioi_map_twoSampleTStatisticSub
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) (μ₂ θ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    StrictMono fun θ ↦
      ((twoSampleGaussianMeasure ι₁ ι₂ (μ₂ + θ) μ₂ ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ twoSampleTStatisticSub θ₀ p.1 p.2)).real (Ioi t) := by
  have hν : 0 < (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2 := card_add_sub_two_pos hcard
  have hs : 0 < σ * twoSampleStdErrFactor ι₁ ι₂ :=
    mul_pos hσ (twoSampleStdErrFactor_pos Fintype.card_pos Fintype.card_pos)
  have hshift : StrictMono fun θ : ℝ ↦ (μ₂ + θ - μ₂ - θ₀) / (σ * twoSampleStdErrFactor ι₁ ι₂) := by
    intro θ₁ θ₂ hθ
    exact div_lt_div_of_pos_right (by linarith) hs
  have heq :
      (fun θ ↦ ((twoSampleGaussianMeasure ι₁ ι₂ (μ₂ + θ) μ₂ ⟨σ ^ 2, sq_nonneg σ⟩).map
          (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ twoSampleTStatisticSub θ₀ p.1 p.2)).real (Ioi t)) =
        (fun δ ↦ (noncentralTMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2) δ).real
          (Ioi t)) ∘
          fun θ ↦ (μ₂ + θ - μ₂ - θ₀) / (σ * twoSampleStdErrFactor ι₁ ι₂) := by
    funext θ
    rw [Function.comp_apply,
      map_twoSampleTStatisticSub_twoSampleGaussianMeasure hcard (μ₂ + θ) μ₂ θ₀ hσ]
  rw [heq]
  exact (strictMono_measureReal_Ioi_noncentralTMeasure hν t).comp hshift

end NoncentralTwoSampleLaw

section Witnesses

/-- Concrete balanced two-sample witness on `ι₁ = Fin 10`, `ι₂ = Fin 10` (`ν = 18`, `σ = 1`,
`θ₀ = 0`): the pooled degrees of freedom equal `18`, the null distribution is `studentTMeasure 18`,
the shifted alternative law at mean difference `θ` is `noncentralTMeasure 18 (√5 * θ)`, and its
cumulative distribution function is strictly decreasing in `θ`. -/
theorem map_twoSampleTStatistic_fin_ten_witness :
    (Fintype.card (Fin 10) : ℝ) + Fintype.card (Fin 10) - 2 = 18 ∧
      (twoSampleGaussianMeasure (Fin 10) (Fin 10) 0 0 1).map
          (fun p : (Fin 10 → ℝ) × (Fin 10 → ℝ) ↦ twoSampleTStatistic p.1 p.2) =
        studentTMeasure 18 ∧
      (∀ θ : ℝ,
        (twoSampleGaussianMeasure (Fin 10) (Fin 10) θ 0 1).map
            (fun p : (Fin 10 → ℝ) × (Fin 10 → ℝ) ↦ twoSampleTStatistic p.1 p.2) =
          noncentralTMeasure 18 (√5 * θ)) ∧
      ∀ t : ℝ, StrictAnti fun θ ↦
        cdf ((twoSampleGaussianMeasure (Fin 10) (Fin 10) θ 0 1).map
          (fun p : (Fin 10 → ℝ) × (Fin 10 → ℝ) ↦ twoSampleTStatistic p.1 p.2)) t := by
  have hcard : 2 < Fintype.card (Fin 10) + Fintype.card (Fin 10) := by decide
  have hdeg : (Fintype.card (Fin 10) : ℝ) + Fintype.card (Fin 10) - 2 = 18 := by norm_num
  have hvar : (⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = 1 := by
    apply Subtype.ext
    change (1 : ℝ) ^ 2 = 1
    norm_num
  have hnull :
      (twoSampleGaussianMeasure (Fin 10) (Fin 10) 0 0 1).map
          (fun p : (Fin 10 → ℝ) × (Fin 10 → ℝ) ↦ twoSampleTStatistic p.1 p.2) =
        studentTMeasure 18 := by
    have h := map_twoSampleTStatisticSub_twoSampleGaussianMeasure_of_sub_eq
      (ι₁ := Fin 10) (ι₂ := Fin 10) hcard (μ₁ := 0) (μ₂ := 0) (θ₀ := 0) (by ring)
      (σ := 1) one_pos
    simp only [twoSampleTStatisticSub_zero, hvar, hdeg] at h
    exact h
  have halt : ∀ θ : ℝ,
      (twoSampleGaussianMeasure (Fin 10) (Fin 10) θ 0 1).map
          (fun p : (Fin 10 → ℝ) × (Fin 10 → ℝ) ↦ twoSampleTStatistic p.1 p.2) =
        noncentralTMeasure 18 (√5 * θ) := by
    intro θ
    have h := map_twoSampleTStatisticSub_twoSampleGaussianMeasure
      (ι₁ := Fin 10) (ι₂ := Fin 10) hcard θ 0 0 (σ := 1) one_pos
    simp only [twoSampleTStatisticSub_zero, hvar, hdeg] at h
    have hse : twoSampleStdErrFactor (Fin 10) (Fin 10) = (√5)⁻¹ := by
      rw [twoSampleStdErrFactor_fin_eq (by decide : 1 ≤ 10)]
      have hdiv : (2 : ℝ) / (10 : ℕ) = 1 / 5 := by norm_num
      rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    have hδ : (θ - 0 - 0) / (1 * twoSampleStdErrFactor (Fin 10) (Fin 10)) = √5 * θ := by
      rw [hse, one_mul, div_eq_mul_inv, inv_inv]
      ring
    rwa [hδ] at h
  have hanti : ∀ t : ℝ, StrictAnti fun θ ↦
      cdf ((twoSampleGaussianMeasure (Fin 10) (Fin 10) θ 0 1).map
        (fun p : (Fin 10 → ℝ) × (Fin 10 → ℝ) ↦ twoSampleTStatistic p.1 p.2)) t := by
    intro t
    have h := strictAnti_cdf_map_twoSampleTStatisticSub
      (ι₁ := Fin 10) (ι₂ := Fin 10) hcard 0 0 (σ := 1) one_pos t
    have hfun :
        (fun θ ↦ cdf ((twoSampleGaussianMeasure (Fin 10) (Fin 10)
            (0 + θ) 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩).map
          (fun p : (Fin 10 → ℝ) × (Fin 10 → ℝ) ↦ twoSampleTStatisticSub 0 p.1 p.2)) t) =
          fun θ ↦ cdf ((twoSampleGaussianMeasure (Fin 10) (Fin 10) θ 0 1).map
            (fun p : (Fin 10 → ℝ) × (Fin 10 → ℝ) ↦ twoSampleTStatistic p.1 p.2)) t := by
      funext θ
      have hm : twoSampleGaussianMeasure (Fin 10) (Fin 10) (0 + θ) 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ =
          twoSampleGaussianMeasure (Fin 10) (Fin 10) θ 0 1 := by
        rw [zero_add]
        exact congrArg (twoSampleGaussianMeasure (Fin 10) (Fin 10) θ 0) hvar
      simp only [twoSampleTStatisticSub_zero]
      exact congrArg (fun ν ↦ cdf (ν.map (fun p : (Fin 10 → ℝ) × (Fin 10 → ℝ) ↦
        twoSampleTStatistic p.1 p.2)) t) hm
    rwa [hfun] at h
  exact ⟨hdeg, hnull, halt, hanti⟩

end Witnesses

end ProbabilityTheory
