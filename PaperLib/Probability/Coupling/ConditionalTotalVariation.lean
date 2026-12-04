module

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.Coupling.ProductTV
import PaperLib.Probability.Moments.TvCovariance
import TauCeti.Probability.ConditionalProbability

/-!
# Conditional Total-Variation Bounds and Kernel-Mixture Disintegration

Normalized and extended total-variation bounds for conditioned probability laws, Markov kernel
compositions with differing input distributions, and regular conditional distributions
`ProbabilityTheory.condDistrib`.

## Main declarations

* `ProbabilityTheory.probTvDist_cond_self`,
  `ProbabilityTheory.probTvDist_cond_self_eq_measureReal_compl`,
  `ProbabilityTheory.tendsto_probTvDist_cond`: exact normalized total-variation distance between
  a probability law conditioned on a positive-probability event and the unconditioned law, and its
  convergence to zero as the event mass approaches one.
* `ProbabilityTheory.etvDist_comp_le_add_lintegral`,
  `ProbabilityTheory.etvDist_comp_le_add_lintegral_right`: extended total-variation bounds for
  differing Markov kernels composed with differing input probability measures.
* `ProbabilityTheory.probTvDist_comp_le_of_ae_probTvDist_le`,
  `ProbabilityTheory.probTvDist_comp_le_integral`,
  `ProbabilityTheory.probTvDist_comp_const_le_integral`,
  `ProbabilityTheory.probTvDist_comp_le_add_of_ae_probTvDist_le`,
  `ProbabilityTheory.probTvDist_comp_le_add_integral`,
  `ProbabilityTheory.probTvDist_comp_le_add_integral_right`: normalized total-variation bounds for
  Markov kernel mixtures in almost-everywhere and Bochner-integral forms.
* `ProbabilityTheory.etvDist_comp_condDistrib_le`,
  `ProbabilityTheory.probTvDist_comp_condDistrib_le_of_ae`,
  `ProbabilityTheory.probTvDist_comp_condDistrib_le`: conditional total-variation bounds comparing
  marginal distributions `P.map X` and `P'.map X'` via conditioning on `Y` and `Y'`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Conditioning on Positive-Probability Events -/

section ConditioningTV

/-- Exact normalized total-variation distance between a probability measure `μ` conditioned on a
positive-probability event `A` and the original measure `μ`:
`probTvDist (cond μ A) μ = 1 - μ.real A`. -/
theorem probTvDist_cond_self {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hμA : μ A ≠ 0) :
    probTvDist (cond μ A) μ = 1 - μ.real A := by
  rw [probTvDist_def, μ.tvDist_cond_self hμA]
  ring

/-- For a measurable positive-probability event `A`, the normalized total-variation distance
between `cond μ A` and `μ` equals `μ.real Aᶜ`. -/
theorem probTvDist_cond_self_eq_measureReal_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    probTvDist (cond μ A) μ = μ.real Aᶜ := by
  rw [probTvDist_cond_self μ hμA, probReal_compl_eq_one_sub hA]

/-- Conditioning a probability law on events whose real masses converge to `1` converges to the
original law in normalized total-variation distance. -/
theorem tendsto_probTvDist_cond {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {l : Filter ι} {A : ι → Set Ω}
    (hmass : Tendsto (fun i ↦ μ.real (A i)) l (𝓝 1)) :
    Tendsto (fun i ↦ probTvDist (cond μ (A i)) μ) l (𝓝 0) := by
  simpa only [probTvDist_def, mul_zero] using (μ.tendsto_tvDist_cond hmass).const_mul (1 / 2 : ℝ)

end ConditioningTV

/-! ### Extended and Normalized Total-Variation Bounds for Markov Kernel Compositions -/

section KernelCompositionTV

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Extended total-variation triangle-mixture bound** for Markov kernels `κ, η : Kernel α β`
and probability measures `μ, ν : Measure α`:
`etvDist (κ ∘ₘ μ) (η ∘ₘ ν) ≤ etvDist μ ν + ∫⁻ x, etvDist (κ x) (η x) ∂μ`. -/
theorem etvDist_comp_le_add_lintegral (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist (κ ∘ₘ μ) (η ∘ₘ ν) ≤ etvDist μ ν + ∫⁻ x, etvDist (κ x) (η x) ∂μ := by
  calc
    etvDist (κ ∘ₘ μ) (η ∘ₘ ν)
        ≤ etvDist (κ ∘ₘ μ) (η ∘ₘ μ) + etvDist (η ∘ₘ μ) (η ∘ₘ ν) :=
      etvDist_triangle (κ ∘ₘ μ) (η ∘ₘ μ) (η ∘ₘ ν)
    _ ≤ (∫⁻ x, etvDist (κ x) (η x) ∂μ) + etvDist μ ν :=
      add_le_add (etvDist_comp_le_lintegral κ η μ) (etvDist_comp_le η (by simp))
    _ = etvDist μ ν + ∫⁻ x, etvDist (κ x) (η x) ∂μ := add_comm _ _

/-- **Right-measure variant of `etvDist_comp_le_add_lintegral`**: integrates the kernel
discrepancy `etvDist (κ x) (η x)` with respect to `ν`. -/
theorem etvDist_comp_le_add_lintegral_right
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist (κ ∘ₘ μ) (η ∘ₘ ν) ≤ etvDist μ ν + ∫⁻ x, etvDist (κ x) (η x) ∂ν := by
  rw [etvDist_comm (κ ∘ₘ μ) (η ∘ₘ ν), etvDist_comm μ ν]
  simp_rw [etvDist_comm (κ _) (η _)]
  exact etvDist_comp_le_add_lintegral η κ ν μ

/-- **Almost-everywhere normalized total-variation bound for Markov kernel mixtures**: if `0 ≤ δ`
and `probTvDist (κ x) (η x) ≤ δ` for `μ`-almost every `x`, then
`probTvDist (κ ∘ₘ μ) (η ∘ₘ μ) ≤ δ`. -/
theorem probTvDist_comp_le_of_ae_probTvDist_le
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ : Measure α) [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 ≤ δ)
    (htv : ∀ᵐ x ∂μ, probTvDist (κ x) (η x) ≤ δ) :
    probTvDist (κ ∘ₘ μ) (η ∘ₘ μ) ≤ δ := by
  have h2 : ∀ᵐ x ∂μ, tvDist (κ x) (η x) ≤ 2 * δ := by
    filter_upwards [htv] with x hx
    rw [probTvDist_def] at hx
    linarith
  have hle := tvDist_comp_le_of_ae_tvDist_le κ η μ (by linarith) h2
  rw [probTvDist_def]
  linarith

/-- **Bochner-integral normalized total-variation bound for Markov kernel mixtures**: if
`x ↦ probTvDist (κ x) (η x)` is `μ`-a.e. strongly measurable, then
`probTvDist (κ ∘ₘ μ) (η ∘ₘ μ) ≤ ∫ x, probTvDist (κ x) (η x) ∂μ`. -/
theorem probTvDist_comp_le_integral (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (hmeas : AEStronglyMeasurable (fun x ↦ probTvDist (κ x) (η x)) μ) :
    probTvDist (κ ∘ₘ μ) (η ∘ₘ μ) ≤ ∫ x, probTvDist (κ x) (η x) ∂μ := by
  have htv_eq : (fun x ↦ tvDist (κ x) (η x)) = fun x ↦ 2 * probTvDist (κ x) (η x) := by
    ext x
    rw [probTvDist_def]
    ring
  have htv_meas : AEStronglyMeasurable (fun x ↦ tvDist (κ x) (η x)) μ :=
    htv_eq ▸ hmeas.const_mul 2
  have hle := tvDist_comp_le_integral κ η μ htv_meas
  rw [probTvDist_def]
  calc
    (1 / 2 : ℝ) * tvDist (κ ∘ₘ μ) (η ∘ₘ μ)
        ≤ (1 / 2 : ℝ) * ∫ x, tvDist (κ x) (η x) ∂μ :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = ∫ x, (1 / 2 : ℝ) * tvDist (κ x) (η x) ∂μ := (integral_const_mul _ _).symm
    _ = ∫ x, probTvDist (κ x) (η x) ∂μ := by simp_rw [← probTvDist_def]

/-- **Bochner-integral normalized total-variation bound against a fixed probability law**: if
`x ↦ probTvDist (κ x) ν` is `μ`-a.e. strongly measurable, then
`probTvDist (κ ∘ₘ μ) ν ≤ ∫ x, probTvDist (κ x) ν ∂μ`. -/
theorem probTvDist_comp_const_le_integral
    (κ : Kernel α β) [IsMarkovKernel κ] (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure β) [IsProbabilityMeasure ν]
    (hmeas : AEStronglyMeasurable (fun x ↦ probTvDist (κ x) ν) μ) :
    probTvDist (κ ∘ₘ μ) ν ≤ ∫ x, probTvDist (κ x) ν ∂μ := by
  simpa using probTvDist_comp_le_integral κ (Kernel.const α ν) μ (by simpa using hmeas)

/-- **Two-measure almost-everywhere normalized total-variation bound**: if `0 ≤ δ` and
`probTvDist (κ x) (η x) ≤ δ` for `μ`-almost every `x`, then
`probTvDist (κ ∘ₘ μ) (η ∘ₘ ν) ≤ probTvDist μ ν + δ`. -/
theorem probTvDist_comp_le_add_of_ae_probTvDist_le
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 ≤ δ) (htv : ∀ᵐ x ∂μ, probTvDist (κ x) (η x) ≤ δ) :
    probTvDist (κ ∘ₘ μ) (η ∘ₘ ν) ≤ probTvDist μ ν + δ := by
  calc
    probTvDist (κ ∘ₘ μ) (η ∘ₘ ν)
        ≤ probTvDist (κ ∘ₘ μ) (η ∘ₘ μ) + probTvDist (η ∘ₘ μ) (η ∘ₘ ν) :=
      probTvDist_triangle (κ ∘ₘ μ) (η ∘ₘ μ) (η ∘ₘ ν)
    _ ≤ δ + probTvDist μ ν :=
      add_le_add (probTvDist_comp_le_of_ae_probTvDist_le κ η μ hδ htv) (probTvDist_comp_le η μ ν)
    _ = probTvDist μ ν + δ := add_comm _ _

/-- **Two-measure Bochner-integral normalized total-variation bound**: for Markov kernels `κ, η`
and probability measures `μ, ν` with `x ↦ probTvDist (κ x) (η x)` `μ`-a.e. strongly measurable,
`probTvDist (κ ∘ₘ μ) (η ∘ₘ ν) ≤ probTvDist μ ν + ∫ x, probTvDist (κ x) (η x) ∂μ`. -/
theorem probTvDist_comp_le_add_integral (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmeas : AEStronglyMeasurable (fun x ↦ probTvDist (κ x) (η x)) μ) :
    probTvDist (κ ∘ₘ μ) (η ∘ₘ ν) ≤ probTvDist μ ν + ∫ x, probTvDist (κ x) (η x) ∂μ := by
  calc
    probTvDist (κ ∘ₘ μ) (η ∘ₘ ν)
        ≤ probTvDist (κ ∘ₘ μ) (η ∘ₘ μ) + probTvDist (η ∘ₘ μ) (η ∘ₘ ν) :=
      probTvDist_triangle (κ ∘ₘ μ) (η ∘ₘ μ) (η ∘ₘ ν)
    _ ≤ (∫ x, probTvDist (κ x) (η x) ∂μ) + probTvDist μ ν :=
      add_le_add (probTvDist_comp_le_integral κ η μ hmeas) (probTvDist_comp_le η μ ν)
    _ = probTvDist μ ν + ∫ x, probTvDist (κ x) (η x) ∂μ := add_comm _ _

/-- **Right-measure variant of `probTvDist_comp_le_add_integral`**: integrates the kernel
discrepancy `probTvDist (κ x) (η x)` with respect to `ν`. -/
theorem probTvDist_comp_le_add_integral_right
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmeas : AEStronglyMeasurable (fun x ↦ probTvDist (κ x) (η x)) ν) :
    probTvDist (κ ∘ₘ μ) (η ∘ₘ ν) ≤ probTvDist μ ν + ∫ x, probTvDist (κ x) (η x) ∂ν := by
  have hmeas' : AEStronglyMeasurable (fun x ↦ probTvDist (η x) (κ x)) ν := by
    simpa only [probTvDist_comm] using hmeas
  rw [probTvDist_comm (κ ∘ₘ μ) (η ∘ₘ ν), probTvDist_comm μ ν]
  simp_rw [probTvDist_comm (κ _) (η _)]
  exact probTvDist_comp_le_add_integral η κ ν μ hmeas'

end KernelCompositionTV

/-! ### Conditional Total-Variation Bounds via Regular Conditional Distributions -/

section CondDistribTV

private lemma isProbabilityMeasure_map_of_ae {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β}
    (hY : AEMeasurable Y P) : IsProbabilityMeasure (P.map Y) :=
  (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance

/-- **Extended conditional total-variation bound via regular conditional distributions**: for
a.e. measurable pairs `(X, Y)` under `P` and `(X', Y')` under `P'` taking values in `(α, β)` with
`α` nonempty standard Borel,
`etvDist (P.map X) (P'.map X') ≤ etvDist (P.map Y) (P'.map Y') +`
`∫⁻ y, etvDist (condDistrib X Y P y) (condDistrib X' Y' P' y) ∂(P.map Y)`. -/
theorem etvDist_comp_condDistrib_le {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [Nonempty α]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → α} {Y : Ω → β} {X' : Ω' → α} {Y' : Ω' → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P') :
    etvDist (P.map X) (P'.map X') ≤
      etvDist (P.map Y) (P'.map Y') +
        ∫⁻ y, etvDist (condDistrib X Y P y) (condDistrib X' Y' P' y) ∂(P.map Y) := by
  have hP := isProbabilityMeasure_map_of_ae hY
  have hP' := isProbabilityMeasure_map_of_ae hY'
  rw [← condDistrib_comp_map hY hX, ← condDistrib_comp_map hY' hX']
  exact etvDist_comp_le_add_lintegral (condDistrib X Y P) (condDistrib X' Y' P')
    (P.map Y) (P'.map Y')

/-- **Almost-everywhere conditional total-variation bound via regular conditional distributions**:
if `0 ≤ δ`, `α` is nonempty standard Borel, `X, Y` (resp. `X', Y'`) are a.e. measurable, and
`probTvDist (condDistrib X Y P y) (condDistrib X' Y' P' y) ≤ δ` for `P.map Y`-almost every `y`, then
`probTvDist (P.map X) (P'.map X') ≤ probTvDist (P.map Y) (P'.map Y') + δ`. -/
theorem probTvDist_comp_condDistrib_le_of_ae {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [Nonempty α]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → α} {Y : Ω → β} {X' : Ω' → α} {Y' : Ω' → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P')
    {δ : ℝ} (hδ : 0 ≤ δ)
    (htv : ∀ᵐ y ∂(P.map Y), probTvDist (condDistrib X Y P y) (condDistrib X' Y' P' y) ≤ δ) :
    probTvDist (P.map X) (P'.map X') ≤ probTvDist (P.map Y) (P'.map Y') + δ := by
  have hP := isProbabilityMeasure_map_of_ae hY
  have hP' := isProbabilityMeasure_map_of_ae hY'
  rw [← condDistrib_comp_map hY hX, ← condDistrib_comp_map hY' hX']
  exact probTvDist_comp_le_add_of_ae_probTvDist_le (condDistrib X Y P) (condDistrib X' Y' P')
    (P.map Y) (P'.map Y') hδ htv

/-- **Conditional total-variation disintegration bound via regular conditional distributions**: for
a.e. measurable pairs `(X, Y)` under `P` and `(X', Y')` under `P'` taking values in `(α, β)` with
`α` nonempty standard Borel, if `y ↦ probTvDist (condDistrib X Y P y) (condDistrib X' Y' P' y)` is
`P.map Y`-a.e. strongly measurable, then
`probTvDist (P.map X) (P'.map X') ≤ probTvDist (P.map Y) (P'.map Y') +`
`∫ y, probTvDist (condDistrib X Y P y) (condDistrib X' Y' P' y) ∂(P.map Y)`. -/
theorem probTvDist_comp_condDistrib_le {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [Nonempty α]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → α} {Y : Ω → β} {X' : Ω' → α} {Y' : Ω' → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P')
    (hmeas : AEStronglyMeasurable
      (fun y ↦ probTvDist (condDistrib X Y P y) (condDistrib X' Y' P' y)) (P.map Y)) :
    probTvDist (P.map X) (P'.map X') ≤
      probTvDist (P.map Y) (P'.map Y') +
        ∫ y, probTvDist (condDistrib X Y P y) (condDistrib X' Y' P' y) ∂(P.map Y) := by
  have hP := isProbabilityMeasure_map_of_ae hY
  have hP' := isProbabilityMeasure_map_of_ae hY'
  rw [← condDistrib_comp_map hY hX, ← condDistrib_comp_map hY' hX']
  exact probTvDist_comp_le_add_integral (condDistrib X Y P) (condDistrib X' Y' P')
    (P.map Y) (P'.map Y') hmeas

end CondDistribTV

end ProbabilityTheory
