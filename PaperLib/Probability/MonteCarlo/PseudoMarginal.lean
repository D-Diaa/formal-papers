module

public import PaperLib.Probability.MonteCarlo.DelayedAcceptance
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Variance

import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Pseudo-Marginal and Generalized Importance-Sampling Markov Chain Monte Carlo

When an unnormalized marginal target density
$\pi(\theta) = \int_{\mathrm{Aux}} \pi_{\mathrm{ext}}(\theta, a)\,\nu_{\mathrm{Aux}}(\mathrm{d}a)$
is intractable, Pseudo-Marginal and Generalized Importance-Sampling Metropolis–Hastings (GIMH)
algorithms replace $\pi(\theta)$ by an unbiased importance-sampling Monte Carlo estimate over $K$
auxiliary particles on an extended state space:

1. **Importance-sampling marginal likelihood estimator and $O(1/K)$ variance decay**:
   `ProbabilityTheory.importanceMarginalEstimator`, `ProbabilityTheory.auxSampleProductMeasure`,
   `ProbabilityTheory.integral_importanceMarginalEstimator_eq_setIntegral`,
   `ProbabilityTheory.integral_importanceMarginalEstimator_eq`,
   `ProbabilityTheory.variance_importanceMarginalEstimator_eq_div`, and
   `ProbabilityTheory.mse_importanceMarginalEstimator_eq_div`.
2. **Extended pseudo-marginal target density and Metropolis–Hastings ratio identity**:
   `ProbabilityTheory.pseudoMarginalDensity`,
   `ProbabilityTheory.pseudoMarginalDensity_eq_mul_prod`,
   `ProbabilityTheory.pseudoMarginalAcceptRatio_eq`,
   `ProbabilityTheory.integral_pseudoMarginalDensity_snd_eq`, and
   `ProbabilityTheory.map_fst_pseudoMarginalMeasure`.
3. **Pseudo-Marginal Metropolis–Hastings kernel and concrete witness**:
   `ProbabilityTheory.pseudoMarginalMHKernel`,
   `ProbabilityTheory.isMarkovKernel_pseudoMarginalMHKernel`,
   `ProbabilityTheory.isReversible_pseudoMarginalMHKernel`,
   `ProbabilityTheory.invariant_pseudoMarginalMHKernel`, and
   `ProbabilityTheory.pseudoMarginalMHKernel_bool_witness`.
4. **Generalized Importance-Sampling / Pseudo-Marginal Delayed-Acceptance (GIMH) kernel**:
   `ProbabilityTheory.gimhAuxKernel`, `ProbabilityTheory.gimhAuxKernel_def`,
   `ProbabilityTheory.gimhStageOneKernel`, `ProbabilityTheory.isMarkovKernel_gimhStageOneKernel`,
   `ProbabilityTheory.isReversible_gimhStageOneKernel`, `ProbabilityTheory.gimhStageOneDensity`,
   `ProbabilityTheory.gimhStageOneDensity_def`, `ProbabilityTheory.gimhTargetDensity`,
   `ProbabilityTheory.gimhTargetDensity_def`, `ProbabilityTheory.gimhKernel`,
   `ProbabilityTheory.isMarkovKernel_gimhKernel`, `ProbabilityTheory.isReversible_gimhKernel`,
   and `ProbabilityTheory.invariant_gimhKernel`.

## Formalization notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

section ImportanceMarginalEstimator

variable {Θ Aux : Type*}

/-- The $K$-particle *importance-sampling marginal likelihood estimator*
$\widehat{\pi}_K(\theta, x) = K^{-1} \sum_{k=1}^K \pi_{\mathrm{ext}}(\theta, x_k) /
q_{\mathrm{Aux}}(\theta, x_k)$. -/
@[expose] noncomputable def importanceMarginalEstimator (πExt qAux : Θ → Aux → ℝ) (K : ℕ)
    (θ : Θ) (x : Fin K → Aux) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, πExt θ (x k) / qAux θ (x k)

/-- Definitional unfolding of `ProbabilityTheory.importanceMarginalEstimator`. -/
theorem importanceMarginalEstimator_def (πExt qAux : Θ → Aux → ℝ) (K : ℕ) (θ : Θ)
    (x : Fin K → Aux) : importanceMarginalEstimator πExt qAux K θ x =
      (K : ℝ)⁻¹ * ∑ k : Fin K, πExt θ (x k) / qAux θ (x k) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.importanceMarginalEstimator`. -/
@[simp, grind =]
theorem importanceMarginalEstimator_apply (πExt qAux : Θ → Aux → ℝ) (K : ℕ) (θ : Θ)
    (x : Fin K → Aux) : importanceMarginalEstimator πExt qAux K θ x =
      (K : ℝ)⁻¹ * ∑ k : Fin K, πExt θ (x k) / qAux θ (x k) := rfl

/-- The $K$-fold i.i.d. auxiliary sampling law
$\bigotimes_{k : \mathrm{Fin}\,K} \nu_{\mathrm{Aux}}.\mathrm{withDensity}
(\mathrm{ofReal}(q_{\mathrm{Aux}}(\theta, \cdot)))$ on $\mathrm{Fin}\,K \to \mathrm{Aux}$. -/
@[expose] noncomputable def auxSampleProductMeasure [MeasurableSpace Aux] (νAux : Measure Aux)
    (qAux : Θ → Aux → ℝ) (K : ℕ) (θ : Θ) : Measure (Fin K → Aux) :=
  Measure.pi fun _ : Fin K ↦ νAux.withDensity fun x ↦ ENNReal.ofReal (qAux θ x)

/-- Definitional unfolding of `ProbabilityTheory.auxSampleProductMeasure`. -/
theorem auxSampleProductMeasure_def [MeasurableSpace Aux] (νAux : Measure Aux)
    (qAux : Θ → Aux → ℝ) (K : ℕ) (θ : Θ) : auxSampleProductMeasure νAux qAux K θ =
      Measure.pi fun _ : Fin K ↦ νAux.withDensity fun x ↦ ENNReal.ofReal (qAux θ x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.auxSampleProductMeasure`. -/
@[simp, grind =]
theorem auxSampleProductMeasure_apply [MeasurableSpace Aux] (νAux : Measure Aux)
    (qAux : Θ → Aux → ℝ) (K : ℕ) (θ : Θ) : auxSampleProductMeasure νAux qAux K θ =
      Measure.pi fun _ : Fin K ↦ νAux.withDensity fun x ↦ ENNReal.ofReal (qAux θ x) := rfl

/-- When the single-particle proposal is a probability measure,
`ProbabilityTheory.auxSampleProductMeasure` is a probability measure. -/
theorem isProbabilityMeasure_auxSampleProductMeasure [MeasurableSpace Aux] (νAux : Measure Aux)
    (qAux : Θ → Aux → ℝ) (K : ℕ) (θ : Θ)
    [IsProbabilityMeasure (νAux.withDensity fun x ↦ ENNReal.ofReal (qAux θ x))] :
    IsProbabilityMeasure (auxSampleProductMeasure νAux qAux K θ) := by
  rw [auxSampleProductMeasure_def]; infer_instance

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_cons _]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest := integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_cons _, Finset.sum_cons,
      integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma toReal_ofReal_mul_div_eq_indicator {π q : Aux → ℝ}
    (hq_nonneg : ∀ a, 0 ≤ q a) (a : Aux) :
    (ENNReal.ofReal (q a)).toReal * (π a / q a) = {a | 0 < q a}.indicator π a := by
  rw [ENNReal.toReal_ofReal (hq_nonneg a)]
  by_cases h0 : q a = 0
  · simp [h0]
  · rw [mul_div_cancel₀ _ h0, indicator_of_mem (lt_of_le_of_ne (hq_nonneg a) (Ne.symm h0))]

private lemma integrable_div_withDensity_ofReal [MeasurableSpace Aux] (νAux : Measure Aux)
    {π q : Aux → ℝ} (hq : Measurable q) (hq_nonneg : ∀ a, 0 ≤ q a) (hπInt : Integrable π νAux) :
    Integrable (fun a ↦ π a / q a) (νAux.withDensity fun x ↦ ENNReal.ofReal (q x)) := by
  rw [integrable_withDensity_iff (f := fun x ↦ ENNReal.ofReal (q x))
    (ENNReal.measurable_ofReal.comp hq) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact (hπInt.indicator (measurableSet_lt measurable_const hq)).congr (ae_of_all _ fun a ↦ by
    dsimp only; rw [mul_comm, ← toReal_ofReal_mul_div_eq_indicator hq_nonneg a])

/-- Support-truncation expectation identity for `ProbabilityTheory.importanceMarginalEstimator`. -/
theorem integral_importanceMarginalEstimator_eq_setIntegral [MeasurableSpace Aux]
    (νAux : Measure Aux) (πExt qAux : Θ → Aux → ℝ) {K : ℕ} (hK : 1 ≤ K) (θ : Θ)
    [IsProbabilityMeasure (νAux.withDensity fun x ↦ ENNReal.ofReal (qAux θ x))]
    (hπ : Measurable (πExt θ)) (hq : Measurable (qAux θ)) (hq_nonneg : ∀ x, 0 ≤ qAux θ x)
    (hπInt : Integrable (πExt θ) νAux) :
    ∫ x, importanceMarginalEstimator πExt qAux K θ x ∂(auxSampleProductMeasure νAux qAux K θ) =
      ∫ a in {a | 0 < qAux θ a}, πExt θ a ∂νAux := by
  let μ := νAux.withDensity fun x ↦ ENNReal.ofReal (qAux θ x)
  let f : Aux → ℝ := fun a ↦ πExt θ a / qAux θ a
  have hf_meas : AEStronglyMeasurable f μ := (hπ.div hq).aestronglyMeasurable
  have hf_int : Integrable f μ := integrable_div_withDensity_ofReal νAux hq hq_nonneg hπInt
  have hsingle : ∫ a, f a ∂μ = ∫ a in {a | 0 < qAux θ a}, πExt θ a ∂νAux := by
    dsimp only [μ, f]
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (qAux θ x))
      (ENNReal.measurable_ofReal.comp hq) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_indicator (measurableSet_lt measurable_const hq)]
    exact integral_congr_ae (ae_of_all _ fun a ↦ by
      dsimp only; rw [smul_eq_mul, toReal_ofReal_mul_div_eq_indicator hq_nonneg a])
  rw [auxSampleProductMeasure_def,
    show importanceMarginalEstimator πExt qAux K θ = fun x ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f (x k) from
      rfl, integral_const_mul,
        integral_finset_sum_fun Finset.univ fun k _ ↦ integrable_comp_eval hf_int,
    Finset.sum_congr rfl fun k _ ↦ (integral_comp_eval (μ := fun _ : Fin K ↦ μ) hf_meas).trans
      hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

/-- Exact unbiasedness of `ProbabilityTheory.importanceMarginalEstimator` under support
domination. -/
theorem integral_importanceMarginalEstimator_eq [MeasurableSpace Aux]
    (νAux : Measure Aux) (πExt qAux : Θ → Aux → ℝ) {K : ℕ} (hK : 1 ≤ K) (θ : Θ)
    [IsProbabilityMeasure (νAux.withDensity fun x ↦ ENNReal.ofReal (qAux θ x))]
    (hπ : Measurable (πExt θ)) (hq : Measurable (qAux θ)) (hq_nonneg : ∀ x, 0 ≤ qAux θ x)
    (hπInt : Integrable (πExt θ) νAux) (hsupp : ∀ᵐ a ∂νAux, πExt θ a ≠ 0 → 0 < qAux θ a) :
    ∫ x, importanceMarginalEstimator πExt qAux K θ x ∂(auxSampleProductMeasure νAux qAux K θ) =
      ∫ a, πExt θ a ∂νAux := by
  rw [integral_importanceMarginalEstimator_eq_setIntegral νAux πExt qAux hK θ hπ hq hq_nonneg
    hπInt, ← integral_indicator (measurableSet_lt measurable_const hq)]
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with a ha
  by_cases h0 : πExt θ a = 0 <;> simp_all

/-- Exact $O(1/K)$ variance decay of `ProbabilityTheory.importanceMarginalEstimator`. -/
theorem variance_importanceMarginalEstimator_eq_div [MeasurableSpace Aux]
    (νAux : Measure Aux) (πExt qAux : Θ → Aux → ℝ) {K : ℕ} (hK : 1 ≤ K) (θ : Θ)
    [IsProbabilityMeasure (νAux.withDensity fun x ↦ ENNReal.ofReal (qAux θ x))]
    (hw : MemLp (fun a ↦ πExt θ a / qAux θ a) 2
      (νAux.withDensity fun x ↦ ENNReal.ofReal (qAux θ x))) :
    variance (importanceMarginalEstimator πExt qAux K θ) (auxSampleProductMeasure νAux qAux K θ) =
      variance (fun a ↦ πExt θ a / qAux θ a)
        (νAux.withDensity fun x ↦ ENNReal.ofReal (qAux θ x)) / K := by
  have hsum_fn : (fun x : Fin K → Aux ↦ ∑ k : Fin K, πExt θ (x k) / qAux θ (x k)) =
      ∑ k : Fin K, fun x : Fin K → Aux ↦ πExt θ (x k) / qAux θ (x k) := by ext x; simp
  rw [auxSampleProductMeasure_def, show importanceMarginalEstimator πExt qAux K θ =
      fun x ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, πExt θ (x k) / qAux θ (x k) from rfl,
    variance_const_mul, hsum_fn, variance_sum_pi (fun _ ↦ hw)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hK0]

/-- Exact $O(1/K)$ mean squared error decay of the unbiased $K$-particle estimator. -/
theorem mse_importanceMarginalEstimator_eq_div [MeasurableSpace Aux]
    (νAux : Measure Aux) (πExt qAux : Θ → Aux → ℝ) {K : ℕ} (hK : 1 ≤ K) (θ : Θ)
    [IsProbabilityMeasure (νAux.withDensity fun x ↦ ENNReal.ofReal (qAux θ x))]
    (hπ : Measurable (πExt θ)) (hq : Measurable (qAux θ)) (hq_nonneg : ∀ x, 0 ≤ qAux θ x)
    (hπInt : Integrable (πExt θ) νAux) (hsupp : ∀ᵐ a ∂νAux, πExt θ a ≠ 0 → 0 < qAux θ a)
    (hw : MemLp (fun a ↦ πExt θ a / qAux θ a) 2
      (νAux.withDensity fun x ↦ ENNReal.ofReal (qAux θ x))) :
    ∫ x, (importanceMarginalEstimator πExt qAux K θ x - ∫ a, πExt θ a ∂νAux) ^ 2
        ∂(auxSampleProductMeasure νAux qAux K θ) =
      variance (fun a ↦ πExt θ a / qAux θ a)
        (νAux.withDensity fun x ↦ ENNReal.ofReal (qAux θ x)) / K := by
  have hmeas : AEMeasurable (importanceMarginalEstimator πExt qAux K θ)
      (auxSampleProductMeasure νAux qAux K θ) :=
    AEMeasurable.const_mul (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      ((hπ.div hq).comp (measurable_pi_apply k)).aemeasurable) _
  rw [← integral_importanceMarginalEstimator_eq νAux πExt qAux hK θ hπ hq hq_nonneg hπInt hsupp,
    ← variance_eq_integral hmeas,
    variance_importanceMarginalEstimator_eq_div νAux πExt qAux hK θ hw]

end ImportanceMarginalEstimator

section PseudoMarginalDensity

variable {Θ Aux : Type*}

/-- The *extended pseudo-marginal target density* on $\Theta \times (\mathrm{Fin}\,K \to
\mathrm{Aux})$: $\widetilde{\pi}_K(\theta, x) = K^{-1} \sum_{k=1}^K \pi_{\mathrm{ext}}(\theta,
x_k) \prod_{l \neq k} q_{\mathrm{Aux}}(\theta, x_l)$. -/
@[expose] noncomputable def pseudoMarginalDensity (πExt qAux : Θ → Aux → ℝ) (K : ℕ) (θ : Θ)
    (x : Fin K → Aux) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, πExt θ (x k) * ∏ l ∈ Finset.univ.erase k, qAux θ (x l)

/-- Definitional unfolding of `ProbabilityTheory.pseudoMarginalDensity`. -/
theorem pseudoMarginalDensity_def (πExt qAux : Θ → Aux → ℝ) (K : ℕ) (θ : Θ)
    (x : Fin K → Aux) : pseudoMarginalDensity πExt qAux K θ x =
      (K : ℝ)⁻¹ * ∑ k : Fin K, πExt θ (x k) * ∏ l ∈ Finset.univ.erase k, qAux θ (x l) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.pseudoMarginalDensity`. -/
@[simp, grind =]
theorem pseudoMarginalDensity_apply (πExt qAux : Θ → Aux → ℝ) (K : ℕ) (θ : Θ)
    (x : Fin K → Aux) : pseudoMarginalDensity πExt qAux K θ x =
      (K : ℝ)⁻¹ * ∑ k : Fin K, πExt θ (x k) * ∏ l ∈ Finset.univ.erase k, qAux θ (x l) := rfl

/-- Nonnegativity of `ProbabilityTheory.pseudoMarginalDensity`. -/
theorem pseudoMarginalDensity_nonneg {πExt qAux : Θ → Aux → ℝ} {K : ℕ} {θ : Θ}
    (hπ : ∀ a, 0 ≤ πExt θ a) (hq : ∀ a, 0 ≤ qAux θ a) (x : Fin K → Aux) :
    0 ≤ pseudoMarginalDensity πExt qAux K θ x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hπ (x k)) (Finset.prod_nonneg fun l _ ↦ hq (x l)))

/-- Measurability of `ProbabilityTheory.pseudoMarginalDensity` in $x$ at a fixed $\theta$. -/
theorem measurable_pseudoMarginalDensity [MeasurableSpace Aux] {πExt qAux : Θ → Aux → ℝ}
    {K : ℕ} {θ : Θ} (hπ : Measurable (πExt θ)) (hq : Measurable (qAux θ)) :
    Measurable (pseudoMarginalDensity πExt qAux K θ) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    (hπ.comp (measurable_pi_apply k)).mul
      (Finset.measurable_prod _ fun l _ ↦ hq.comp (measurable_pi_apply l)))

/-- Joint measurability of `ProbabilityTheory.pseudoMarginalDensity` on
$\Theta \times (\mathrm{Fin}\,K \to \mathrm{Aux})$. -/
theorem measurable_uncurry_pseudoMarginalDensity [MeasurableSpace Θ] [MeasurableSpace Aux]
    {πExt qAux : Θ → Aux → ℝ} (hπ : Measurable (Function.uncurry πExt))
    (hq : Measurable (Function.uncurry qAux)) (K : ℕ) :
    Measurable (fun p : Θ × (Fin K → Aux) ↦ pseudoMarginalDensity πExt qAux K p.1 p.2) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    (hπ.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))).mul
      (Finset.measurable_prod _ fun l _ ↦
        hq.comp (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd))))

/-- Product factorization of `ProbabilityTheory.pseudoMarginalDensity` when
$q_{\mathrm{Aux}}(\theta, x_k) \neq 0$. -/
theorem pseudoMarginalDensity_eq_mul_prod (πExt qAux : Θ → Aux → ℝ) (K : ℕ) {θ : Θ}
    {x : Fin K → Aux} (hq : ∀ k, qAux θ (x k) ≠ 0) :
    pseudoMarginalDensity πExt qAux K θ x =
      importanceMarginalEstimator πExt qAux K θ x * ∏ l : Fin K, qAux θ (x l) := by
  rw [pseudoMarginalDensity_def, importanceMarginalEstimator_def, mul_assoc, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ qAux θ (x l)) (Finset.mem_univ k),
    ← mul_assoc, div_mul_cancel₀ _ (hq k)]

/-- Exact cancellation of auxiliary proposal densities in the pseudo-marginal Metropolis–Hastings
acceptance ratio. -/
theorem pseudoMarginalAcceptRatio_eq (πExt qAux : Θ → Aux → ℝ) (q : Θ → Θ → ℝ) (K : ℕ)
    {θ θ' : Θ} {X X' : Fin K → Aux} (hX : ∀ k, qAux θ (X k) ≠ 0)
    (hX' : ∀ k, qAux θ' (X' k) ≠ 0) :
    min (1 : ℝ) ((importanceMarginalEstimator πExt qAux K θ' X' * q θ' θ) /
        (importanceMarginalEstimator πExt qAux K θ X * q θ θ')) =
      min 1 ((pseudoMarginalDensity πExt qAux K θ' X' * q θ' θ * ∏ k : Fin K, qAux θ (X k)) /
        (pseudoMarginalDensity πExt qAux K θ X * q θ θ' * ∏ k : Fin K, qAux θ' (X' k))) := by
  have hprod_ne : (∏ k : Fin K, qAux θ' (X' k)) * (∏ k : Fin K, qAux θ (X k)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hX' k)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hX k)
  congr 1
  rw [pseudoMarginalDensity_eq_mul_prod πExt qAux K hX',
    pseudoMarginalDensity_eq_mul_prod πExt qAux K hX, ← mul_div_mul_right _ _ hprod_ne]
  congr 1 <;> ring

private lemma pseudoMarginalTerm_eq_prod {πExt qAux : Θ → Aux → ℝ} {K : ℕ}
    (θ : Θ) (k : Fin K) (x : Fin K → Aux) :
    πExt θ (x k) * ∏ l ∈ Finset.univ.erase k, qAux θ (x l) =
      ∏ l : Fin K, if l = k then πExt θ (x l) else qAux θ (x l) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  exact congrArg _ (Finset.prod_congr rfl fun l hl ↦
    (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hl)).symm)

private lemma integrable_pseudoMarginalDensity [MeasurableSpace Aux] (νAux : Measure Aux)
    [SigmaFinite νAux] {πExt qAux : Θ → Aux → ℝ} (K : ℕ) (θ : Θ)
    (hqInt : Integrable (qAux θ) νAux) (hπInt : Integrable (πExt θ) νAux) :
    Integrable (pseudoMarginalDensity πExt qAux K θ) (Measure.pi fun _ : Fin K ↦ νAux) := by
  rw [show pseudoMarginalDensity πExt qAux K θ = fun x ↦
    (K : ℝ)⁻¹ * ∑ k : Fin K, πExt θ (x k) * ∏ l ∈ Finset.univ.erase k, qAux θ (x l) from rfl]
  refine Integrable.const_mul (integrable_finset_sum_fun Finset.univ fun k _ ↦ ?_) _
  rw [show (fun x : Fin K → Aux ↦ πExt θ (x k) * ∏ l ∈ Finset.univ.erase k, qAux θ (x l)) =
    fun x : Fin K → Aux ↦ ∏ l : Fin K, if l = k then πExt θ (x l) else qAux θ (x l) from
    funext (pseudoMarginalTerm_eq_prod θ k)]
  refine Integrable.fintype_prod (f := fun l a ↦ if l = k then πExt θ a else qAux θ a) fun l ↦ ?_
  by_cases hlk : l = k
  · subst hlk; simpa using hπInt
  · simpa [hlk] using hqInt

/-- Integrating `ProbabilityTheory.pseudoMarginalDensity` over $\nu_{\mathrm{Aux}}^{\otimes K}$
recovers $\int_{\mathrm{Aux}} \pi_{\mathrm{ext}}(\theta, a)\,\nu_{\mathrm{Aux}}(\mathrm{d}a)$ for
every $K \ge 1$. -/
theorem integral_pseudoMarginalDensity_snd_eq [MeasurableSpace Aux] (νAux : Measure Aux)
    [SigmaFinite νAux] (πExt qAux : Θ → Aux → ℝ) {K : ℕ} (hK : 1 ≤ K) (θ : Θ)
    (hqInt : Integrable (qAux θ) νAux) (hq1 : ∫ a, qAux θ a ∂νAux = 1)
    (hπInt : Integrable (πExt θ) νAux) :
    ∫ x : Fin K → Aux, pseudoMarginalDensity πExt qAux K θ x ∂(Measure.pi fun _ ↦ νAux) =
      ∫ a, πExt θ a ∂νAux := by
  let f : Fin K → Fin K → Aux → ℝ := fun k l a ↦ if l = k then πExt θ a else qAux θ a
  have hterm_int : ∀ k : Fin K, Integrable (fun x : Fin K → Aux ↦ ∏ l : Fin K, f k l (x l))
      (Measure.pi fun _ : Fin K ↦ νAux) := fun k ↦ by
    refine Integrable.fintype_prod (f := f k) fun l ↦ ?_
    by_cases hlk : l = k
    · subst hlk; simpa [f] using hπInt
    · simpa [f, hlk] using hqInt
  have hterm_val : ∀ k : Fin K, (∫ x : Fin K → Aux, ∏ l : Fin K, f k l (x l)
      ∂(Measure.pi fun _ ↦ νAux)) = ∫ a, πExt θ a ∂νAux := fun k ↦ by
    rw [integral_fintype_prod_eq_prod (f k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Finset.prod_eq_one fun l hl ↦ by
        have hne : l ≠ k := Finset.ne_of_mem_erase hl; simp [f, hne, hq1], mul_one]
    simp [f]
  rw [show pseudoMarginalDensity πExt qAux K θ = fun x ↦
    (K : ℝ)⁻¹ * ∑ k : Fin K, πExt θ (x k) * ∏ l ∈ Finset.univ.erase k, qAux θ (x l) from rfl]
  simp_rw [pseudoMarginalTerm_eq_prod]
  rw [integral_const_mul, integral_finset_sum_fun Finset.univ fun k _ ↦ hterm_int k]
  simp_rw [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

/-- Exact $\Theta$-marginal preservation along `Prod.fst`. -/
theorem map_fst_pseudoMarginalMeasure [MeasurableSpace Θ] [MeasurableSpace Aux]
    (νΘ : Measure Θ) [SFinite νΘ] (νAux : Measure Aux) [SigmaFinite νAux]
    {πExt qAux : Θ → Aux → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hπ : Measurable (Function.uncurry πExt)) (hq : Measurable (Function.uncurry qAux))
    (hπ_nonneg : ∀ θ a, 0 ≤ πExt θ a) (hq_nonneg : ∀ θ a, 0 ≤ qAux θ a)
    (hqInt : ∀ θ, Integrable (qAux θ) νAux) (hq1 : ∀ θ, ∫ a, qAux θ a ∂νAux = 1)
    (hπInt : ∀ θ, Integrable (πExt θ) νAux) :
    ((νΘ.prod (Measure.pi fun _ : Fin K ↦ νAux)).withDensity
        (fun p ↦ ENNReal.ofReal (pseudoMarginalDensity πExt qAux K p.1 p.2))).fst =
      νΘ.withDensity (fun θ ↦ ENNReal.ofReal (∫ a, πExt θ a ∂νAux)) := by
  have hw_meas : Measurable
      (fun p : Θ × (Fin K → Aux) ↦ ENNReal.ofReal (pseudoMarginalDensity πExt qAux K p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_uncurry_pseudoMarginalDensity hπ hq K)
  ext A hA
  rw [Measure.fst_apply hA, show Prod.fst ⁻¹' A = A ×ˢ (univ : Set (Fin K → Aux)) by ext; simp,
    withDensity_apply _ (hA.prod MeasurableSet.univ), withDensity_apply _ hA,
    ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hw_meas.aemeasurable]
  refine setLIntegral_congr_fun hA fun θ _ ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_pseudoMarginalDensity νAux K θ (hqInt θ) (hπInt θ))
    (ae_of_all _ fun x ↦ pseudoMarginalDensity_nonneg (hπ_nonneg θ) (hq_nonneg θ) x),
    integral_pseudoMarginalDensity_snd_eq νAux πExt qAux hK θ (hqInt θ) (hq1 θ) (hπInt θ)]

end PseudoMarginalDensity

section PseudoMarginalMHKernel

variable {Θ Aux : Type*} [MeasurableSpace Θ] [MeasurableSpace Aux]

/-- The *Pseudo-Marginal Metropolis–Hastings transition kernel* on
$\Theta \times (\mathrm{Fin}\,K \to \mathrm{Aux})$. -/
@[expose] noncomputable def pseudoMarginalMHKernel (νΘ : Measure Θ) [SFinite νΘ]
    (νAux : Measure Aux) [SigmaFinite νAux] (πExt qAux : Θ → Aux → ℝ) (q : Θ → Θ → ℝ≥0∞)
    (K : ℕ) : Kernel (Θ × (Fin K → Aux)) (Θ × (Fin K → Aux)) :=
  mhKernel (νΘ.prod (Measure.pi fun _ : Fin K ↦ νAux))
    (fun p ↦ ENNReal.ofReal (pseudoMarginalDensity πExt qAux K p.1 p.2))
    (fun p p' ↦ q p.1 p'.1 * ∏ k : Fin K, ENNReal.ofReal (qAux p'.1 (p'.2 k)))

/-- Definitional unfolding of `ProbabilityTheory.pseudoMarginalMHKernel`. -/
theorem pseudoMarginalMHKernel_def (νΘ : Measure Θ) [SFinite νΘ] (νAux : Measure Aux)
    [SigmaFinite νAux] (πExt qAux : Θ → Aux → ℝ) (q : Θ → Θ → ℝ≥0∞) (K : ℕ) :
    pseudoMarginalMHKernel νΘ νAux πExt qAux q K =
      mhKernel (νΘ.prod (Measure.pi fun _ : Fin K ↦ νAux))
        (fun p ↦ ENNReal.ofReal (pseudoMarginalDensity πExt qAux K p.1 p.2))
        (fun p p' ↦ q p.1 p'.1 * ∏ k : Fin K, ENNReal.ofReal (qAux p'.1 (p'.2 k))) := rfl

private lemma measurable_pseudoMarginalProposal {qAux : Θ → Aux → ℝ} {q : Θ → Θ → ℝ≥0∞}
    (hqAux : Measurable (Function.uncurry qAux)) (hq : Measurable (Function.uncurry q)) (K : ℕ) :
    Measurable (Function.uncurry fun (p p' : Θ × (Fin K → Aux)) ↦
      q p.1 p'.1 * ∏ k : Fin K, ENNReal.ofReal (qAux p'.1 (p'.2 k))) :=
  (hq.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
    (Finset.measurable_prod Finset.univ fun k _ ↦ ENNReal.measurable_ofReal.comp (hqAux.comp
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))))

/-- Markov conservation for `ProbabilityTheory.pseudoMarginalMHKernel`. -/
theorem isMarkovKernel_pseudoMarginalMHKernel (νΘ : Measure Θ) [SFinite νΘ]
    (νAux : Measure Aux) [SigmaFinite νAux] {πExt qAux : Θ → Aux → ℝ} {q : Θ → Θ → ℝ≥0∞}
    (hπ : Measurable (Function.uncurry πExt)) (hqAux : Measurable (Function.uncurry qAux))
    (hq : Measurable (Function.uncurry q)) (hqProb : ∀ θ, ∫⁻ θ', q θ θ' ∂νΘ = 1)
    (hqAuxProb : ∀ θ, ∫⁻ a, ENNReal.ofReal (qAux θ a) ∂νAux = 1) (K : ℕ) :
    IsMarkovKernel (pseudoMarginalMHKernel νΘ νAux πExt qAux q K) := by
  rw [pseudoMarginalMHKernel_def]
  refine isMarkovKernel_mhKernel _
    (ENNReal.measurable_ofReal.comp (measurable_uncurry_pseudoMarginalDensity hπ hqAux K))
    (measurable_pseudoMarginalProposal hqAux hq K) fun p ↦ ?_
  rw [lintegral_prod _
    ((measurable_pseudoMarginalProposal hqAux hq K).of_uncurry_left).aemeasurable]
  have hinner : ∀ θ' : Θ, (∫⁻ x' : Fin K → Aux,
      q p.1 θ' * ∏ k : Fin K, ENNReal.ofReal (qAux θ' (x' k)) ∂(Measure.pi fun _ ↦ νAux)) =
      q p.1 θ' := fun θ' ↦ by
    have hm_x : Measurable (fun x' : Fin K → Aux ↦ ∏ k : Fin K, ENNReal.ofReal (qAux θ' (x' k))) :=
      Finset.measurable_prod Finset.univ fun k _ ↦ ENNReal.measurable_ofReal.comp
        ((hqAux.comp measurable_prodMk_left).comp (measurable_pi_apply k))
    rw [lintegral_const_mul _ hm_x,
      TauCeti.lintegral_fintype_prod_eq_prod (f := fun _ a ↦ ENNReal.ofReal (qAux θ' a)) _
        fun _ ↦ ENNReal.measurable_ofReal.comp (hqAux.comp measurable_prodMk_left)]
    simp [hqAuxProb θ']
  simp_rw [hinner, hqProb p.1]

/-- Detailed balance (reversibility) of `ProbabilityTheory.pseudoMarginalMHKernel`. -/
theorem isReversible_pseudoMarginalMHKernel (νΘ : Measure Θ) [SigmaFinite νΘ]
    (νAux : Measure Aux) [SigmaFinite νAux] {πExt qAux : Θ → Aux → ℝ} {q : Θ → Θ → ℝ≥0∞}
    (hπ : Measurable (Function.uncurry πExt)) (hqAux : Measurable (Function.uncurry qAux))
    (hq : Measurable (Function.uncurry q)) (hq_top : ∀ θ θ', q θ θ' ≠ ⊤) (K : ℕ) :
    (pseudoMarginalMHKernel νΘ νAux πExt qAux q K).IsReversible
      ((νΘ.prod (Measure.pi fun _ : Fin K ↦ νAux)).withDensity
        (fun p ↦ ENNReal.ofReal (pseudoMarginalDensity πExt qAux K p.1 p.2))) := by
  rw [pseudoMarginalMHKernel_def]
  refine isReversible_mhKernel _
    (ENNReal.measurable_ofReal.comp (measurable_uncurry_pseudoMarginalDensity hπ hqAux K))
    (measurable_pseudoMarginalProposal hqAux hq K) (fun _ ↦ ENNReal.ofReal_ne_top) fun p p' ↦
    ENNReal.mul_ne_top (hq_top p.1 p'.1) (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of the extended target measure under
`ProbabilityTheory.pseudoMarginalMHKernel`. -/
theorem invariant_pseudoMarginalMHKernel (νΘ : Measure Θ) [SigmaFinite νΘ]
    (νAux : Measure Aux) [SigmaFinite νAux] {πExt qAux : Θ → Aux → ℝ} {q : Θ → Θ → ℝ≥0∞}
    (hπ : Measurable (Function.uncurry πExt)) (hqAux : Measurable (Function.uncurry qAux))
    (hq : Measurable (Function.uncurry q)) (hq_top : ∀ θ θ', q θ θ' ≠ ⊤)
    (hqProb : ∀ θ, ∫⁻ θ', q θ θ' ∂νΘ = 1)
    (hqAuxProb : ∀ θ, ∫⁻ a, ENNReal.ofReal (qAux θ a) ∂νAux = 1) (K : ℕ) :
    (pseudoMarginalMHKernel νΘ νAux πExt qAux q K).Invariant
      ((νΘ.prod (Measure.pi fun _ : Fin K ↦ νAux)).withDensity
        (fun p ↦ ENNReal.ofReal (pseudoMarginalDensity πExt qAux K p.1 p.2))) := by
  have : IsMarkovKernel (pseudoMarginalMHKernel νΘ νAux πExt qAux q K) :=
    isMarkovKernel_pseudoMarginalMHKernel νΘ νAux hπ hqAux hq hqProb hqAuxProb K
  exact (isReversible_pseudoMarginalMHKernel νΘ νAux hπ hqAux hq hq_top K).invariant

end PseudoMarginalMHKernel

section GeneralizedImportanceMHKernel

variable {Θ Y Aux : Type*} [MeasurableSpace Θ] [MeasurableSpace Y] [MeasurableSpace Aux]

/-- The $K$-particle auxiliary sampling kernel on $\Theta \times Y$. -/
@[expose] noncomputable def gimhAuxKernel (νAux : Measure Aux) [SigmaFinite νAux]
    (qAux : Θ → Aux → ℝ) (K : ℕ) : Kernel (Θ × Y) (Fin K → Aux) :=
  Kernel.withDensity (Kernel.const (Θ × Y) (Measure.pi fun _ : Fin K ↦ νAux))
    (fun (p : Θ × Y) (x : Fin K → Aux) ↦ ∏ k : Fin K, ENNReal.ofReal (qAux p.1 (x k)))

/-- Definitional unfolding of `ProbabilityTheory.gimhAuxKernel`. -/
theorem gimhAuxKernel_def (νAux : Measure Aux) [SigmaFinite νAux] (qAux : Θ → Aux → ℝ)
    (K : ℕ) :
    gimhAuxKernel (Y := Y) νAux qAux K =
      Kernel.withDensity (Kernel.const (Θ × Y) (Measure.pi fun _ : Fin K ↦ νAux))
        (fun (p : Θ × Y) (x : Fin K → Aux) ↦
          ∏ k : Fin K, ENNReal.ofReal (qAux p.1 (x k))) := rfl

private lemma measurable_gimhAuxProd {qAux : Θ → Aux → ℝ}
    (hqAux : Measurable (Function.uncurry qAux)) (K : ℕ) :
    Measurable (fun r : (Θ × Y) × (Fin K →
      Aux) ↦ ∏ k : Fin K, ENNReal.ofReal (qAux r.1.1 (r.2 k))) :=
  Finset.measurable_prod Finset.univ fun k _ ↦ ENNReal.measurable_ofReal.comp
    (hqAux.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)))

private lemma isProbabilityMeasure_withDensity_ofReal {ν : Measure Aux} {f : Aux → ℝ}
    (hf1 : ∫⁻ a, ENNReal.ofReal (f a) ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity fun a ↦ ENNReal.ofReal (f a)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf1]⟩

private lemma gimhAuxKernel_apply (νAux : Measure Aux) [SigmaFinite νAux] {qAux : Θ → Aux → ℝ}
    (hqAux : Measurable (Function.uncurry qAux))
    (hqAuxProb : ∀ θ, ∫⁻ a, ENNReal.ofReal (qAux θ a) ∂νAux = 1) (K : ℕ) (p : Θ × Y) :
    gimhAuxKernel (Y := Y) νAux qAux K p = auxSampleProductMeasure νAux qAux K p.1 := by
  have : IsProbabilityMeasure (νAux.withDensity fun a ↦ ENNReal.ofReal (qAux p.1 a)) :=
    isProbabilityMeasure_withDensity_ofReal (hqAuxProb p.1)
  rw [gimhAuxKernel, Kernel.withDensity_apply _ (measurable_gimhAuxProd hqAux K) p,
    Kernel.const_apply, auxSampleProductMeasure_def,
    TauCeti.pi_withDensity (f := fun _ a ↦ ENNReal.ofReal (qAux p.1 a)) _ fun _ ↦
      ENNReal.measurable_ofReal.comp (hqAux.comp measurable_prodMk_left)]

private lemma isMarkovKernel_gimhAuxKernel (νAux : Measure Aux) [SigmaFinite νAux]
    {qAux : Θ → Aux → ℝ} (hqAux : Measurable (Function.uncurry qAux))
    (hqAuxProb : ∀ θ, ∫⁻ a, ENNReal.ofReal (qAux θ a) ∂νAux = 1) (K : ℕ) :
    IsMarkovKernel (gimhAuxKernel (Y := Y) νAux qAux K) := by
  refine ⟨fun p ↦ ?_⟩
  rw [gimhAuxKernel_apply νAux hqAux hqAuxProb K p]
  have hprob : IsProbabilityMeasure (νAux.withDensity fun a ↦ ENNReal.ofReal (qAux p.1 a)) :=
    isProbabilityMeasure_withDensity_ofReal (hqAuxProb p.1)
  exact @isProbabilityMeasure_auxSampleProductMeasure Θ Aux _ νAux qAux K p.1 hprob

/-- The *extended Stage-1 GIMH transition kernel* on $(\Theta \times Y) \times (\mathrm{Fin}\,K
\to \mathrm{Aux})$. -/
@[expose] noncomputable def gimhStageOneKernel (K₁ : Kernel (Θ × Y) (Θ × Y))
    (νAux : Measure Aux) [SigmaFinite νAux] (qAux : Θ → Aux → ℝ) (K : ℕ) :
    Kernel ((Θ × Y) × (Fin K → Aux)) ((Θ × Y) × (Fin K → Aux)) :=
  Kernel.comap (K₁ ⊗ₖ Kernel.comap (gimhAuxKernel νAux qAux K) Prod.snd measurable_snd)
    Prod.fst measurable_fst

/-- Definitional unfolding of `ProbabilityTheory.gimhStageOneKernel`. -/
theorem gimhStageOneKernel_def (K₁ : Kernel (Θ × Y) (Θ × Y)) (νAux : Measure Aux)
    [SigmaFinite νAux] (qAux : Θ → Aux → ℝ) (K : ℕ) :
    gimhStageOneKernel K₁ νAux qAux K =
      Kernel.comap (K₁ ⊗ₖ Kernel.comap (gimhAuxKernel νAux qAux K) Prod.snd measurable_snd)
        Prod.fst measurable_fst := rfl

/-- Markov conservation for `ProbabilityTheory.gimhStageOneKernel`. -/
theorem isMarkovKernel_gimhStageOneKernel (K₁ : Kernel (Θ × Y) (Θ × Y)) [IsMarkovKernel K₁]
    (νAux : Measure Aux) [SigmaFinite νAux] {qAux : Θ → Aux → ℝ}
    (hqAux : Measurable (Function.uncurry qAux))
    (hqAuxProb : ∀ θ, ∫⁻ a, ENNReal.ofReal (qAux θ a) ∂νAux = 1) (K : ℕ) :
    IsMarkovKernel (gimhStageOneKernel K₁ νAux qAux K) := by
  have : IsMarkovKernel (gimhAuxKernel (Y := Y) νAux qAux K) :=
    isMarkovKernel_gimhAuxKernel νAux hqAux hqAuxProb K
  rw [gimhStageOneKernel_def]; infer_instance

/-- The extended Stage-1 surrogate density
$\widehat{\Pi}_{\mathrm{GIMH}}((\theta, y), x) = \widehat{\pi}(\theta)\,r(\theta, y)
\prod_{k=1}^K \mathrm{ofReal}(q_{\mathrm{Aux}}(\theta, x_k))$. -/
@[expose] noncomputable def gimhStageOneDensity (πHat : Θ → ℝ≥0∞) (r : Θ → Y → ℝ≥0∞)
    (qAux : Θ → Aux → ℝ) (K : ℕ) (z : (Θ × Y) × (Fin K → Aux)) : ℝ≥0∞ :=
  πHat z.1.1 * r z.1.1 z.1.2 * ∏ k : Fin K, ENNReal.ofReal (qAux z.1.1 (z.2 k))

omit [MeasurableSpace Θ] [MeasurableSpace Y] [MeasurableSpace Aux] in
/-- Definitional unfolding of `ProbabilityTheory.gimhStageOneDensity`. -/
theorem gimhStageOneDensity_def (πHat : Θ → ℝ≥0∞) (r : Θ → Y → ℝ≥0∞) (qAux : Θ → Aux → ℝ)
    (K : ℕ) (z : (Θ × Y) × (Fin K → Aux)) :
    gimhStageOneDensity πHat r qAux K z =
      πHat z.1.1 * r z.1.1 z.1.2 * ∏ k : Fin K, ENNReal.ofReal (qAux z.1.1 (z.2 k)) := rfl

/-- The extended Stage-2 target density
$\widetilde{\Pi}_{\mathrm{GIMH}}((\theta, y), x) = \mathrm{ofReal}(\widetilde{\pi}_K(\theta, x))
\,r(\theta, y)$. -/
@[expose] noncomputable def gimhTargetDensity (πExt qAux : Θ → Aux → ℝ) (r : Θ → Y → ℝ≥0∞)
    (K : ℕ) (z : (Θ × Y) × (Fin K → Aux)) : ℝ≥0∞ :=
  ENNReal.ofReal (pseudoMarginalDensity πExt qAux K z.1.1 z.2) * r z.1.1 z.1.2

omit [MeasurableSpace Θ] [MeasurableSpace Y] [MeasurableSpace Aux] in
/-- Definitional unfolding of `ProbabilityTheory.gimhTargetDensity`. -/
theorem gimhTargetDensity_def (πExt qAux : Θ → Aux → ℝ) (r : Θ → Y → ℝ≥0∞) (K : ℕ)
    (z : (Θ × Y) × (Fin K → Aux)) :
    gimhTargetDensity πExt qAux r K z =
      ENNReal.ofReal (pseudoMarginalDensity πExt qAux K z.1.1 z.2) * r z.1.1 z.1.2 := rfl

private lemma measurable_gimhStageOneDensity {πHat : Θ → ℝ≥0∞} {r : Θ → Y → ℝ≥0∞}
    {qAux : Θ → Aux → ℝ} (hHat : Measurable πHat) (hr : Measurable (Function.uncurry r))
    (hqAux : Measurable (Function.uncurry qAux)) (K : ℕ) :
    Measurable (gimhStageOneDensity πHat r qAux K) :=
  ((hHat.comp (measurable_fst.comp measurable_fst)).mul (hr.comp measurable_fst)).mul
    (measurable_gimhAuxProd hqAux K)

private lemma measurable_gimhTargetDensity {πExt qAux : Θ → Aux → ℝ} {r : Θ → Y → ℝ≥0∞}
    (hπ : Measurable (Function.uncurry πExt)) (hqAux : Measurable (Function.uncurry qAux))
    (hr : Measurable (Function.uncurry r)) (K : ℕ) :
    Measurable (gimhTargetDensity πExt qAux r K) :=
  (ENNReal.measurable_ofReal.comp ((measurable_uncurry_pseudoMarginalDensity hπ hqAux K).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
    (hr.comp measurable_fst)

private lemma gimhStageOneKernel_apply_prod (K₁ : Kernel (Θ × Y) (Θ × Y)) [IsSFiniteKernel K₁]
    (νAux : Measure Aux) [SigmaFinite νAux] {qAux : Θ → Aux → ℝ}
    (hqAux : Measurable (Function.uncurry qAux))
    (hqAuxProb : ∀ θ, ∫⁻ a, ENNReal.ofReal (qAux θ a) ∂νAux = 1) (K : ℕ)
    (z : (Θ × Y) × (Fin K → Aux)) {A : Set (Θ × Y)} {B : Set (Fin K → Aux)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    gimhStageOneKernel K₁ νAux qAux K z (A ×ˢ B) =
      ∫⁻ p' in A, gimhAuxKernel (Y := Y) νAux qAux K p' B ∂(K₁ z.1) := by
  have : IsMarkovKernel (gimhAuxKernel (Y := Y) νAux qAux K) :=
    isMarkovKernel_gimhAuxKernel νAux hqAux hqAuxProb K
  rw [gimhStageOneKernel_def, Kernel.comap_apply, Kernel.compProd_apply (hA.prod hB),
    ← lintegral_indicator hA]
  exact lintegral_congr fun p' ↦ by by_cases hp' : p' ∈ A <;> simp [Kernel.comap_apply, hp']

private lemma generateFrom_fourFold_prod_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] :
    MeasurableSpace.generateFrom (image2 (· ×ˢ ·)
      (image2 (· ×ˢ ·) {A : Set α | MeasurableSet A} {B : Set β | MeasurableSet B})
      (image2 (· ×ˢ ·) {A : Set α | MeasurableSet A} {B : Set β | MeasurableSet B})) =
      Prod.instMeasurableSpace := by
  let 𝒞₀ := image2 (· ×ˢ ·) {A : Set α | MeasurableSet A} {B : Set β | MeasurableSet B}
  refine le_antisymm (MeasurableSpace.generateFrom_le (by
    rintro _ ⟨_, ⟨A, hA, B, hB, rfl⟩, _, ⟨A', hA', B', hB', rfl⟩, rfl⟩
    exact (hA.prod hB).prod (hA'.prod hB'))) ?_
  have huniv₀ : (univ : Set (α × β)) ∈ 𝒞₀ := ⟨univ, Set.mem_ofPred.mpr MeasurableSet.univ,
    univ, Set.mem_ofPred.mpr MeasurableSet.univ, univ_prod_univ⟩
  have hleft : ∀ U, MeasurableSet U →
      MeasurableSet[MeasurableSpace.generateFrom (image2 (· ×ˢ ·) 𝒞₀ 𝒞₀)] (U ×ˢ univ) := by
    intro U hU; rw [← generateFrom_prod] at hU
    induction U, hU using MeasurableSpace.generateFrom_induction with
    | hC U hU₀ => exact MeasurableSpace.measurableSet_generateFrom ⟨U, hU₀, univ, huniv₀, rfl⟩
    | empty => simp
    | compl _ _ ih => convert ih.compl using 1; ext ⟨a, b⟩; simp
    | iUnion f _ ih => rw [iUnion_prod_const]; exact MeasurableSet.iUnion ih
  have hright : ∀ V, MeasurableSet V →
      MeasurableSet[MeasurableSpace.generateFrom (image2 (· ×ˢ ·) 𝒞₀ 𝒞₀)] (univ ×ˢ V) := by
    intro V hV; rw [← generateFrom_prod] at hV
    induction V, hV using MeasurableSpace.generateFrom_induction with
    | hC V hV₀ => exact MeasurableSpace.measurableSet_generateFrom ⟨univ, huniv₀, V, hV₀, rfl⟩
    | empty => simp
    | compl _ _ ih => convert ih.compl using 1; ext ⟨a, b⟩; simp
    | iUnion f _ ih => rw [prod_iUnion]; exact MeasurableSet.iUnion ih
  rw [← generateFrom_prod]
  refine MeasurableSpace.generateFrom_le (by
    rintro _ ⟨U, hU, V, hV, rfl⟩; dsimp only
    rw [show U ×ˢ V = (U ×ˢ univ) ∩ (univ ×ˢ V) by ext ⟨a, b⟩; simp]
    exact (hleft U hU).inter (hright V hV))

/-- Extended Stage-1 reversibility of `ProbabilityTheory.gimhStageOneKernel`. -/
theorem isReversible_gimhStageOneKernel (νΘ : Measure Θ) [SigmaFinite νΘ]
    (νY : Measure Y) [SigmaFinite νY] (νAux : Measure Aux) [SigmaFinite νAux]
    (K₁ : Kernel (Θ × Y) (Θ × Y)) [IsFiniteKernel K₁] {πHat : Θ → ℝ≥0∞}
    {r : Θ → Y → ℝ≥0∞} {qAux : Θ → Aux → ℝ} (hHat : Measurable πHat)
    (hr : Measurable (Function.uncurry r)) (hqAux : Measurable (Function.uncurry qAux))
    (hHat_top : ∀ θ, πHat θ ≠ ⊤) (hr_top : ∀ θ y, r θ y ≠ ⊤)
    (hrev₁ : K₁.IsReversible ((νΘ.prod νY).withDensity fun p ↦ πHat p.1 * r p.1 p.2))
    (hqAuxProb : ∀ θ, ∫⁻ a, ENNReal.ofReal (qAux θ a) ∂νAux = 1) (K : ℕ) :
    (gimhStageOneKernel K₁ νAux qAux K).IsReversible
      (((νΘ.prod νY).prod (Measure.pi fun _ : Fin K ↦ νAux)).withDensity
        (gimhStageOneDensity πHat r qAux K)) := by
  have : IsMarkovKernel (gimhAuxKernel (Y := Y) νAux qAux K) :=
    isMarkovKernel_gimhAuxKernel νAux hqAux hqAuxProb K
  have : IsSFiniteKernel (gimhStageOneKernel K₁ νAux qAux K) := by
    rw [gimhStageOneKernel_def]; infer_instance
  let μ₁ := (νΘ.prod νY).withDensity fun p ↦ πHat p.1 * r p.1 p.2
  have : SigmaFinite μ₁ :=
    SigmaFinite.withDensity_of_ne_top' fun p ↦ ENNReal.mul_ne_top (hHat_top p.1) (hr_top p.1 p.2)
  let Q := gimhAuxKernel (Y := Y) νAux qAux K
  let μExt := ((νΘ.prod νY).prod (Measure.pi fun _ : Fin K ↦ νAux)).withDensity
    (gimhStageOneDensity πHat r qAux K)
  have hm₁ : Measurable (fun p : Θ × Y ↦ πHat p.1 * r p.1 p.2) := (hHat.comp measurable_fst).mul hr
  have hmQ : Measurable (fun z : (Θ × Y) × (Fin K → Aux) ↦
      ∏ k : Fin K, ENNReal.ofReal (qAux z.1.1 (z.2 k))) := measurable_gimhAuxProd hqAux K
  have hμExt_eq : μExt = μ₁ ⊗ₘ Q := by
    have hF : μExt.FiniteSpanningSetsIn (image2 (· ×ˢ ·)
        {s : Set (Θ × Y) | MeasurableSet s} {t : Set (Fin K → Aux) | MeasurableSet t}) := by
      refine ⟨fun n ↦ spanningSets μ₁ n ×ˢ univ, fun n ↦ ⟨spanningSets μ₁ n,
        measurableSet_spanningSets μ₁ n, univ, Set.mem_ofPred.mpr MeasurableSet.univ, rfl⟩,
        fun n ↦ ?_, ?_⟩
      · rw [withDensity_apply _ ((measurableSet_spanningSets μ₁ n).prod MeasurableSet.univ),
          ← Measure.prod_restrict, Measure.restrict_univ,
          lintegral_prod _ (measurable_gimhStageOneDensity hHat hr hqAux K).aemeasurable]
        have hslice : ∀ p : Θ × Y, (∫⁻ x : Fin K → Aux, gimhStageOneDensity πHat r qAux K (p, x)
            ∂(Measure.pi fun _ ↦ νAux)) = πHat p.1 * r p.1 p.2 := fun p ↦ by
          have hmQp : Measurable (fun x : Fin K → Aux ↦
              ∏ k : Fin K, ENNReal.ofReal (qAux p.1 (x k))) := hmQ.comp measurable_prodMk_left
          have hQu : Q p univ = ((Measure.pi fun _ ↦ νAux).withDensity fun x ↦
              ∏ k : Fin K, ENNReal.ofReal (qAux p.1 (x k))) univ := by
            change (Kernel.withDensity (Kernel.const (Θ × Y) (Measure.pi fun _ ↦ νAux)) _) p
              univ = _; rw [Kernel.withDensity_apply _ hmQ p, Kernel.const_apply]
          change (∫⁻ x : Fin K → Aux, (πHat p.1 * r p.1 p.2) *
            ∏ k : Fin K, ENNReal.ofReal (qAux p.1 (x k)) ∂(Measure.pi fun _ ↦ νAux)) = _
          rw [lintegral_const_mul _ hmQp, ← setLIntegral_univ,
            ← withDensity_apply _ MeasurableSet.univ, ← hQu, measure_univ, mul_one]
        simp_rw [hslice, ← withDensity_apply _ (measurableSet_spanningSets μ₁ n)]
        exact measure_spanningSets_lt_top μ₁ n
      · ext ⟨p, x⟩; simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
        obtain ⟨n, hn⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets μ₁]; trivial : p ∈ _)
        exact ⟨n, hn⟩
    refine hF.ext generateFrom_prod.symm isPiSystem_prod ?_
    rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [Measure.compProd_apply_prod hA hB, withDensity_apply _ (hA.prod hB),
      ← Measure.prod_restrict,
      lintegral_prod _ (measurable_gimhStageOneDensity hHat hr hqAux K).aemeasurable,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hm₁ (Q.measurable_coe hB) hA]
    refine setLIntegral_congr_fun hA fun p _ ↦ ?_
    have hmQp : Measurable (fun x : Fin K → Aux ↦
        ∏ k : Fin K, ENNReal.ofReal (qAux p.1 (x k))) := hmQ.comp measurable_prodMk_left
    have hQB : Q p B = ∫⁻ x in B, ∏ k : Fin K, ENNReal.ofReal (qAux p.1 (x k))
        ∂(Measure.pi fun _ ↦ νAux) := by
      change (Kernel.withDensity (Kernel.const (Θ × Y) (Measure.pi fun _ ↦ νAux)) _) p B = _
      rw [Kernel.withDensity_apply _ hmQ p, withDensity_apply _ hB, Kernel.const_apply]
    change (∫⁻ x in B, (πHat p.1 * r p.1 p.2) *
        ∏ k : Fin K, ENNReal.ofReal (qAux p.1 (x k)) ∂(Measure.pi fun _ ↦ νAux)) =
      πHat p.1 * r p.1 p.2 * Q p B
    rw [lintegral_const_mul _ hmQp, hQB]
  change (gimhStageOneKernel K₁ νAux qAux K).IsReversible μExt; rw [hμExt_eq]
  have hswap₁ : (μ₁ ⊗ₘ K₁).map Prod.swap = μ₁ ⊗ₘ K₁ :=
    (isReversible_iff_map_swap_compProd (κ := K₁) (μ := μ₁)).mp hrev₁
  have hside : ∀ (S S' : Set (Θ × Y)) (T T' : Set (Fin K → Aux)),
      MeasurableSet S → MeasurableSet S' → MeasurableSet T → MeasurableSet T' →
      ((μ₁ ⊗ₘ Q) ⊗ₘ gimhStageOneKernel K₁ νAux qAux K) ((S ×ˢ T) ×ˢ (S' ×ˢ T')) =
        ∫⁻ q in S ×ˢ S', Q q.1 T * Q q.2 T' ∂(μ₁ ⊗ₘ K₁) := by
    intro S S' T T' hS hS' hT hT'
    have hm_inner : Measurable (fun p : Θ × Y ↦ ∫⁻ p' in S', Q p' T' ∂(K₁ p)) :=
      Measurable.setLIntegral_kernel_prod_right (f := fun (_ : Θ × Y) (p' : Θ × Y) ↦ Q p' T')
        ((Q.measurable_coe hT').comp measurable_snd) hS'
    rw [Measure.compProd_apply_prod (hS.prod hT) (hS'.prod hT')]
    simp_rw [gimhStageOneKernel_apply_prod K₁ νAux hqAux hqAuxProb K _ hS' hT']
    rw [Measure.setLIntegral_compProd
      (f := fun z : (Θ × Y) × (Fin K → Aux) ↦ ∫⁻ p' in S', Q p' T' ∂(K₁ z.1))
      (hm_inner.comp measurable_fst) hS hT]
    simp_rw [fun p : Θ × Y ↦ show (∫⁻ _ in T, (∫⁻ p' in S', Q p' T' ∂(K₁ p)) ∂(Q p)) =
      ∫⁻ p' in S', Q p T * Q p' T' ∂(K₁ p) by
        rw [setLIntegral_const, mul_comm, ← lintegral_const_mul _ (Q.measurable_coe hT')]]
    rw [← Measure.setLIntegral_compProd (f := fun q : (Θ × Y) × (Θ × Y) ↦ Q q.1 T * Q q.2 T')
      (((Q.measurable_coe hT).comp measurable_fst).mul ((Q.measurable_coe hT').comp measurable_snd))
      hS hS']
  refine isReversible_of_map_swap_compProd ?_
  let κ := gimhStageOneKernel K₁ νAux qAux K
  have : IsFiniteKernel κ := by dsimp only [κ]; rw [gimhStageOneKernel_def]; infer_instance
  let 𝒞₀ := image2 (· ×ˢ ·) {A : Set (Θ × Y) | MeasurableSet A}
    {B : Set (Fin K → Aux) | MeasurableSet B}
  have hpi : IsPiSystem (image2 (· ×ˢ ·) 𝒞₀ 𝒞₀) := by
    rintro _ ⟨_, ⟨A₁, hA₁, B₁, hB₁, rfl⟩, _, ⟨A'₁, hA'₁, B'₁, hB'₁, rfl⟩, rfl⟩
      _ ⟨_, ⟨A₂, hA₂, B₂, hB₂, rfl⟩, _, ⟨A'₂, hA'₂, B'₂, hB'₂, rfl⟩, rfl⟩ _
    rw [prod_inter_prod, prod_inter_prod, prod_inter_prod]
    exact ⟨(A₁ ∩ A₂) ×ˢ (B₁ ∩ B₂), ⟨A₁ ∩ A₂, Set.mem_ofPred.mpr (hA₁.inter hA₂), B₁ ∩ B₂,
      Set.mem_ofPred.mpr (hB₁.inter hB₂), rfl⟩, (A'₁ ∩ A'₂) ×ˢ (B'₁ ∩ B'₂), ⟨A'₁ ∩ A'₂,
      Set.mem_ofPred.mpr (hA'₁.inter hA'₂), B'₁ ∩ B'₂, Set.mem_ofPred.mpr (hB'₁.inter hB'₂), rfl⟩,
      rfl⟩
  have hF : ((μ₁ ⊗ₘ Q) ⊗ₘ κ).FiniteSpanningSetsIn (image2 (· ×ˢ ·) 𝒞₀ 𝒞₀) := by
    refine ⟨fun n ↦ (spanningSets μ₁ n ×ˢ univ) ×ˢ (spanningSets μ₁ n ×ˢ univ),
      fun n ↦ ⟨spanningSets μ₁ n ×ˢ univ, ⟨spanningSets μ₁ n, measurableSet_spanningSets μ₁ n,
        univ, Set.mem_ofPred.mpr MeasurableSet.univ, rfl⟩, spanningSets μ₁ n ×ˢ univ,
        ⟨spanningSets μ₁ n, measurableSet_spanningSets μ₁ n, univ,
          Set.mem_ofPred.mpr MeasurableSet.univ, rfl⟩, rfl⟩, fun n ↦ ?_, ?_⟩
    · rw [Measure.compProd_apply_prod ((measurableSet_spanningSets μ₁ n).prod MeasurableSet.univ)
        ((measurableSet_spanningSets μ₁ n).prod MeasurableSet.univ)]
      calc ∫⁻ z in spanningSets μ₁ n ×ˢ univ, κ z (spanningSets μ₁ n ×ˢ univ) ∂(μ₁ ⊗ₘ Q)
        _ ≤ ∫⁻ _ in spanningSets μ₁ n ×ˢ univ, κ.bound ∂(μ₁ ⊗ₘ Q) :=
          lintegral_mono fun z ↦
            (measure_mono (subset_univ _)).trans (Kernel.measure_le_bound _ _ _)
        _ = κ.bound * μ₁ (spanningSets μ₁ n) := by
          rw [setLIntegral_const, Measure.compProd_apply_prod (measurableSet_spanningSets μ₁ n)
            MeasurableSet.univ]; simp
        _ < ⊤ := ENNReal.mul_lt_top (Kernel.bound_lt_top κ) (measure_spanningSets_lt_top μ₁ n)
    · ext ⟨⟨p, x⟩, ⟨p', x'⟩⟩; simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
      obtain ⟨i, hi⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets μ₁]; trivial : p ∈ _)
      obtain ⟨j, hj⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets μ₁]; trivial : p' ∈ _)
      exact ⟨max i j, monotone_spanningSets μ₁ (le_max_left i j) hi,
        monotone_spanningSets μ₁ (le_max_right i j) hj⟩
  refine (hF.ext generateFrom_fourFold_prod_eq.symm hpi ?_).symm
  rintro _ ⟨_, ⟨A, hA, B, hB, rfl⟩, _, ⟨A', hA', B', hB', rfl⟩, rfl⟩
  rw [Measure.map_apply measurable_swap ((hA.prod hB).prod (hA'.prod hB')), preimage_swap_prod,
    hside A A' B B' hA hA' hB hB', hside A' A B' B hA' hA hB' hB]
  nth_rw 2 [← hswap₁]
  rw [setLIntegral_map (f := fun q : (Θ × Y) × (Θ × Y) ↦ Q q.1 B' * Q q.2 B) (hA'.prod hA)
    (((Q.measurable_coe hB').comp measurable_fst).mul ((Q.measurable_coe hB).comp measurable_snd))
    measurable_swap, preimage_swap_prod]
  exact setLIntegral_congr_fun (hA.prod hA') fun q _ ↦ by simp [mul_comm]

/-- The two-stage *Generalized Importance-Sampling / Pseudo-Marginal Delayed-Acceptance (GIMH)
kernel*. -/
@[expose] noncomputable def gimhKernel (K₁ : Kernel (Θ × Y) (Θ × Y)) (νAux : Measure Aux)
    [SigmaFinite νAux] (πHat : Θ → ℝ≥0∞) (r : Θ → Y → ℝ≥0∞) (πExt qAux : Θ → Aux → ℝ)
    (K : ℕ) : Kernel ((Θ × Y) × (Fin K → Aux)) ((Θ × Y) × (Fin K → Aux)) :=
  delayedAcceptanceKernel (gimhStageOneKernel K₁ νAux qAux K)
    (gimhStageOneDensity πHat r qAux K) (gimhTargetDensity πExt qAux r K)

/-- Definitional unfolding of `ProbabilityTheory.gimhKernel`. -/
theorem gimhKernel_def (K₁ : Kernel (Θ × Y) (Θ × Y)) (νAux : Measure Aux) [SigmaFinite νAux]
    (πHat : Θ → ℝ≥0∞) (r : Θ → Y → ℝ≥0∞) (πExt qAux : Θ → Aux → ℝ) (K : ℕ) :
    gimhKernel K₁ νAux πHat r πExt qAux K =
      delayedAcceptanceKernel (gimhStageOneKernel K₁ νAux qAux K)
        (gimhStageOneDensity πHat r qAux K) (gimhTargetDensity πExt qAux r K) := rfl

/-- Markov conservation for `ProbabilityTheory.gimhKernel`. -/
theorem isMarkovKernel_gimhKernel (K₁ : Kernel (Θ × Y) (Θ × Y)) [IsMarkovKernel K₁]
    (νAux : Measure Aux) [SigmaFinite νAux] {πHat : Θ → ℝ≥0∞} {r : Θ → Y → ℝ≥0∞}
    {πExt qAux : Θ → Aux → ℝ} (hHat : Measurable πHat) (hr : Measurable (Function.uncurry r))
    (hπ : Measurable (Function.uncurry πExt)) (hqAux : Measurable (Function.uncurry qAux))
    (hqAuxProb : ∀ θ, ∫⁻ a, ENNReal.ofReal (qAux θ a) ∂νAux = 1) (K : ℕ) :
    IsMarkovKernel (gimhKernel K₁ νAux πHat r πExt qAux K) := by
  have : IsMarkovKernel (gimhStageOneKernel K₁ νAux qAux K) :=
    isMarkovKernel_gimhStageOneKernel K₁ νAux hqAux hqAuxProb K
  rw [gimhKernel_def]
  exact isMarkovKernel_delayedAcceptanceKernel _ (measurable_gimhStageOneDensity hHat hr hqAux K)
    (measurable_gimhTargetDensity hπ hqAux hr K)

/-- Detailed balance (reversibility) of `ProbabilityTheory.gimhKernel`. -/
theorem isReversible_gimhKernel (νΘ : Measure Θ) [SigmaFinite νΘ]
    (νY : Measure Y) [SigmaFinite νY] (νAux : Measure Aux) [SigmaFinite νAux]
    (K₁ : Kernel (Θ × Y) (Θ × Y)) [IsFiniteKernel K₁] {πHat : Θ → ℝ≥0∞}
    {r : Θ → Y → ℝ≥0∞} {πExt qAux : Θ → Aux → ℝ} (hHat : Measurable πHat)
    (hr : Measurable (Function.uncurry r)) (hπ : Measurable (Function.uncurry πExt))
    (hqAux : Measurable (Function.uncurry qAux)) (hHat_top : ∀ θ, πHat θ ≠ ⊤)
    (hr_top : ∀ θ y, r θ y ≠ ⊤)
    (hrev₁ : K₁.IsReversible ((νΘ.prod νY).withDensity fun p ↦ πHat p.1 * r p.1 p.2))
    (hqAuxProb : ∀ θ, ∫⁻ a, ENNReal.ofReal (qAux θ a) ∂νAux = 1) (K : ℕ)
    (hdom : ∀ᵐ z ∂((νΘ.prod νY).prod (Measure.pi fun _ : Fin K ↦ νAux)),
      gimhStageOneDensity πHat r qAux K z = 0 → gimhTargetDensity πExt qAux r K z = 0) :
    (gimhKernel K₁ νAux πHat r πExt qAux K).IsReversible
      (((νΘ.prod νY).prod (Measure.pi fun _ : Fin K ↦ νAux)).withDensity
        (gimhTargetDensity πExt qAux r K)) := by
  have : IsMarkovKernel (gimhAuxKernel (Y := Y) νAux qAux K) :=
    isMarkovKernel_gimhAuxKernel νAux hqAux hqAuxProb K
  have : IsFiniteKernel (gimhStageOneKernel K₁ νAux qAux K) := by
    rw [gimhStageOneKernel_def]; infer_instance
  rw [gimhKernel_def]
  exact isReversible_delayedAcceptanceKernel _ _ (measurable_gimhStageOneDensity hHat hr hqAux K)
    (measurable_gimhTargetDensity hπ hqAux hr K)
    (fun z ↦ ENNReal.mul_ne_top (ENNReal.mul_ne_top (hHat_top z.1.1) (hr_top z.1.1 z.1.2))
      (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top))
    (fun z ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hr_top z.1.1 z.1.2))
    (isReversible_gimhStageOneKernel νΘ νY νAux K₁ hHat hr hqAux hHat_top hr_top hrev₁
      hqAuxProb K) hdom

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of the extended GIMH target measure under
`ProbabilityTheory.gimhKernel`. -/
theorem invariant_gimhKernel (νΘ : Measure Θ) [SigmaFinite νΘ]
    (νY : Measure Y) [SigmaFinite νY] (νAux : Measure Aux) [SigmaFinite νAux]
    (K₁ : Kernel (Θ × Y) (Θ × Y)) [IsMarkovKernel K₁] {πHat : Θ → ℝ≥0∞}
    {r : Θ → Y → ℝ≥0∞} {πExt qAux : Θ → Aux → ℝ} (hHat : Measurable πHat)
    (hr : Measurable (Function.uncurry r)) (hπ : Measurable (Function.uncurry πExt))
    (hqAux : Measurable (Function.uncurry qAux)) (hHat_top : ∀ θ, πHat θ ≠ ⊤)
    (hr_top : ∀ θ y, r θ y ≠ ⊤)
    (hrev₁ : K₁.IsReversible ((νΘ.prod νY).withDensity fun p ↦ πHat p.1 * r p.1 p.2))
    (hqAuxProb : ∀ θ, ∫⁻ a, ENNReal.ofReal (qAux θ a) ∂νAux = 1) (K : ℕ)
    (hdom : ∀ᵐ z ∂((νΘ.prod νY).prod (Measure.pi fun _ : Fin K ↦ νAux)),
      gimhStageOneDensity πHat r qAux K z = 0 → gimhTargetDensity πExt qAux r K z = 0) :
    (gimhKernel K₁ νAux πHat r πExt qAux K).Invariant
      (((νΘ.prod νY).prod (Measure.pi fun _ : Fin K ↦ νAux)).withDensity
        (gimhTargetDensity πExt qAux r K)) := by
  have : IsMarkovKernel (gimhKernel K₁ νAux πHat r πExt qAux K) :=
    isMarkovKernel_gimhKernel K₁ νAux hHat hr hπ hqAux hqAuxProb K
  exact (isReversible_gimhKernel νΘ νY νAux K₁ hHat hr hπ hqAux hHat_top hr_top hrev₁
    hqAuxProb K hdom).invariant

end GeneralizedImportanceMHKernel

section PseudoMarginalWitness

/-- Non-vacuity witness on `Bool` with counting measure and $K = 2$ auxiliary particles,
asymmetric parameter proposal $q$, and state-dependent auxiliary proposal $q_{\mathrm{Aux}}$:
`ProbabilityTheory.pseudoMarginalMHKernel` is simultaneously a Markov kernel, reversible, and
invariant with respect to the extended pseudo-marginal target measure, which is nonzero and
finite. -/
theorem pseudoMarginalMHKernel_bool_witness :
    let νΘ : Measure Bool := Measure.count
    let νAux : Measure Bool := Measure.count
    let πExt : Bool → Bool → ℝ :=
      fun θ a ↦ if θ then (if a then 2 else 1) else (if a then 1 else 1 / 2)
    let qAux : Bool → Bool → ℝ :=
      fun θ a ↦ if θ then (if a then 2 / 3 else 1 / 3) else 1 / 2
    let q : Bool → Bool → ℝ≥0∞ :=
      fun θ θ' ↦ ENNReal.ofReal (if θ then (if θ' then 1 / 3 else 2 / 3) else 1 / 2)
    let μ := (νΘ.prod (Measure.pi fun _ : Fin 2 ↦ νAux)).withDensity
      (fun p ↦ ENNReal.ofReal (pseudoMarginalDensity πExt qAux 2 p.1 p.2))
    let κ := pseudoMarginalMHKernel νΘ νAux πExt qAux q 2
    IsMarkovKernel κ ∧ κ.IsReversible μ ∧ κ.Invariant μ ∧ 0 < μ univ ∧ μ univ ≠ ⊤ := by
  intro νΘ νAux πExt qAux q μ κ
  have hπ : Measurable (Function.uncurry πExt) := Measurable.of_discrete
  have hqAux : Measurable (Function.uncurry qAux) := Measurable.of_discrete
  have hq : Measurable (Function.uncurry q) := Measurable.of_discrete
  have hq_top : ∀ θ θ', q θ θ' ≠ ⊤ := fun _ _ ↦ ENNReal.ofReal_ne_top
  have hqProb : ∀ θ, ∫⁻ θ', q θ θ' ∂νΘ = 1 := by
    intro θ
    rw [lintegral_count, tsum_fintype, Fintype.sum_bool]
    cases θ
    · simp only [q, Bool.false_eq_true, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · simp only [q, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  have hqAuxProb : ∀ θ, ∫⁻ a, ENNReal.ofReal (qAux θ a) ∂νAux = 1 := by
    intro θ
    rw [lintegral_count, tsum_fintype, Fintype.sum_bool]
    cases θ
    · simp only [qAux, Bool.false_eq_true, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · simp only [qAux, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  have hfst : μ.fst = νΘ.withDensity (fun θ ↦ ENNReal.ofReal (∫ a, πExt θ a ∂νAux)) := by
    refine map_fst_pseudoMarginalMeasure νΘ νAux (by omega : 1 ≤ 2) hπ hqAux
      (fun θ a ↦ by cases θ <;> cases a <;> norm_num [πExt])
      (fun θ a ↦ by cases θ <;> cases a <;> norm_num [qAux])
      (fun _ ↦ Integrable.of_finite)
      (fun θ ↦ by
        rw [integral_count, Fintype.sum_bool]
        cases θ <;> norm_num [qAux])
      (fun _ ↦ Integrable.of_finite)
  have hμ_univ : μ univ = ENNReal.ofReal (9 / 2 : ℝ) := by
    have huniv : (univ : Set (Bool × (Fin 2 → Bool))) = Prod.fst ⁻¹' univ := by ext; simp
    rw [huniv, ← Measure.fst_apply MeasurableSet.univ, hfst,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype, Fintype.sum_bool]
    have hsum : ∀ θ : Bool, (∫ a, πExt θ a ∂νAux) = if θ then 3 else 3 / 2 := fun θ ↦ by
      rw [integral_count, Fintype.sum_bool]
      cases θ <;> norm_num [πExt]
    rw [hsum true, hsum false]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ⟨isMarkovKernel_pseudoMarginalMHKernel νΘ νAux hπ hqAux hq hqProb hqAuxProb 2,
    isReversible_pseudoMarginalMHKernel νΘ νAux hπ hqAux hq hq_top 2,
    invariant_pseudoMarginalMHKernel νΘ νAux hπ hqAux hq hq_top hqProb hqAuxProb 2,
    ?_, ?_⟩
  · rw [hμ_univ]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  · rw [hμ_univ]; exact ENNReal.ofReal_ne_top

end PseudoMarginalWitness

end ProbabilityTheory
