module

public import PaperLib.Statistics.Sequential.Ville
public import PaperLib.Statistics.Sequential.EProcess
public import PaperLib.Statistics.Sequential.PVariable
public import PaperLib.Statistics.Sequential.GrowthRateOptimality
public import PaperLib.Statistics.MultipleTesting.EValue

import TauCeti.Probability.Process.StoppedValue

/-!
# Ville's Maximal Inequality, Composite-Null E-Variables, E-to-P Calibration, and e-BH

This module unifies the foundational theorems of game-theoretic, anytime-valid hypothesis testing
and false discovery rate control under standard Lean axioms:

1. **Ville's maximal inequality and Fatou optional stopping**: infinite-horizon, finite-horizon,
   strict-threshold, extended-real (`ℝ≥0∞`), and unbounded optional-stopping bounds for
   nonnegative discrete-time supermartingales.
2. **Composite-null e-variables, e-processes, and Kelly/GRO likelihood ratios**: composite-null
   predicates `IsEVariable E ℋ` and `IsEProcess E ℱ ℋ` over arbitrary families `ℋ` of measures,
   their Type-I error and anytime-valid maximal guarantees, and growth-rate optimality (Kelly
   log-optimality) together with almost-sure uniqueness of the likelihood ratio `q / p₀` for
   simple-versus-simple testing via Gibbs' inequality.
3. **Closure algebra of e-variables and e-processes**: preservation under convex combinations,
   independent multiplication, adaptive sequential multiplication via running products of
   conditional e-variables, and optional stopping at arbitrary stopping times.
4. **Canonical e-to-p calibrator and admissibility**: the canonical calibrator
   `canonicalEToP e = if e ≤ 1 then 1 else 1 / e`, the universe-polymorphic predicate
   `IsEToPCalibrator.{u}`, the full admissibility characterization showing that every valid
   e-to-p calibrator pointwise dominates `canonicalEToP` on `[0, ∞)`, and unique admissibility of
   `canonicalEToP`.
5. **Wang–Ramdas e-BH false discovery rate control**: finite-sample FDR control at level
   `(#(trueNulls H μ) * α) / #ι ≤ α` under completely arbitrary dependence among measurable
   e-values, together with an anytime-valid corollary for arbitrarily stopped composite-null
   e-processes.
6. **Non-vacuity and sharpness witnesses**: concrete nontrivial probability models on `Bool` and
   `Fin 2` demonstrating tightness of Ville's inequality, positive Kelly log-growth, strict
   domination and non-calibrator sharpness for `canonicalEToP`, and exact FDR attainment under
   perfect dependence in e-BH.

## Main declarations

- `PaperLib.Statistics.Confidence.AnytimeValid.ville_maximal_supermartingale_le`: real-measure
  level-`α` Ville maximal inequality `P.real {ω | ∃ n, 1 / α ≤ M n ω} ≤ α * ∫ ω, M 0 ω ∂P`,
  paired with `ENNReal`, finite-horizon, strict-threshold, and optional-stopping forms.
- `PaperLib.Statistics.Confidence.AnytimeValid.IsEVariable`,
  `PaperLib.Statistics.Confidence.AnytimeValid.IsEProcess`: composite-null e-variable and
  e-process predicates with full definitional, monotonicity, singleton, and anytime-valid bound
  APIs.
- `PaperLib.Statistics.Confidence.AnytimeValid.isEVariable_likelihoodRatio`,
  `PaperLib.Statistics.Confidence.AnytimeValid.likelihoodRatio_isGROEVariable`,
  `PaperLib.Statistics.Confidence.AnytimeValid.likelihoodRatio_gro_ae_unique`: validity, Kelly/GRO
  log-optimality, and `Q`-almost-sure uniqueness of the likelihood ratio `q / p₀`.
- `PaperLib.Statistics.Confidence.AnytimeValid.eValue_convex_product_and_optionalStopping`:
  combined closure theorem under convex mixtures, independent and adaptive sequential products,
  and optional stopping.
- `PaperLib.Statistics.Confidence.AnytimeValid.canonicalEToP`,
  `PaperLib.Statistics.Confidence.AnytimeValid.IsEToPCalibrator`,
  `PaperLib.Statistics.Confidence.AnytimeValid.eToP_calibrator_admissibility`,
  `PaperLib.Statistics.Confidence.AnytimeValid.canonicalEToP_unique_admissible`: e-to-p
  calibration and admissibility characterization.
- `PaperLib.Statistics.Confidence.AnytimeValid.eBH_fdr_control_arbitraryDependence`,
  `PaperLib.Statistics.Confidence.AnytimeValid.eBH_fdr_control_of_compositeNull`,
  `PaperLib.Statistics.Confidence.AnytimeValid.eBH_fdr_control_stopped_eProcesses`: Wang–Ramdas
  e-BH FDR control under arbitrary dependence and arbitrary stopping.
-/

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Finset

namespace PaperLib.Statistics.Confidence.AnytimeValid

public section

/-! ### 1. Ville's maximal inequality and Fatou optional stopping -/

section VilleMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

/-- **Ville's maximal inequality (level-`α` real-measure form)**: for a nonnegative discrete-time
supermartingale `M` on a finite measure space and any `0 < α`,
`P.real {ω | ∃ n : ℕ, 1 / α ≤ M n ω} ≤ α * ∫ ω, M 0 ω ∂P`. -/
theorem ville_maximal_supermartingale_le [IsFiniteMeasure P]
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P) (hnn : ∀ n, 0 ≤ᵐ[P] M n)
    {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ n : ℕ, 1 / α ≤ M n ω} ≤ α * ∫ ω, M 0 ω ∂P := by
  have h := hM.measureReal_exists_ge_le_div hnn (one_div_pos.mpr hα)
  simpa only [one_div, div_inv_eq_mul, mul_comm] using h

/-- **Ville's maximal inequality (`ℝ≥0∞` form)**: for a nonnegative discrete-time supermartingale
`M` on a σ-finite filtration and any `0 < α`,
`ENNReal.ofReal (1 / α) * P {ω | ∃ n : ℕ, 1 / α ≤ M n ω} ≤ ENNReal.ofReal (∫ ω, M 0 ω ∂P)`. -/
theorem ville_maximal_supermartingale_ennreal [SigmaFiniteFiltration P ℱ]
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P) (hnn : ∀ n, 0 ≤ᵐ[P] M n)
    {α : ℝ} (hα : 0 < α) :
    ENNReal.ofReal (1 / α) * P {ω | ∃ n : ℕ, 1 / α ≤ M n ω} ≤
      ENNReal.ofReal (∫ ω, M 0 ω ∂P) := by
  let ε : ℝ≥0 := ⟨1 / α, (one_div_pos.mpr hα).le⟩
  have h := hM.mul_measure_exists_ge_le hnn ε
  rwa [← ENNReal.ofReal_coe_nnreal] at h

/-- **Ville's maximal inequality (finite-horizon form)**: for a nonnegative discrete-time
supermartingale `M` on a finite measure space, horizon `N : ℕ`, and `0 < α`,
`P.real {ω | ∃ k ≤ N, 1 / α ≤ M k ω} ≤ α * ∫ ω, M 0 ω ∂P`. -/
theorem ville_maximal_supermartingale_finiteHorizon [IsFiniteMeasure P]
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P) (hnn : ∀ n, 0 ≤ᵐ[P] M n)
    (N : ℕ) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ k ≤ N, 1 / α ≤ M k ω} ≤ α * ∫ ω, M 0 ω ∂P := by
  have hsub : {ω | ∃ k ≤ N, 1 / α ≤ M k ω} ⊆ {ω | ∃ n : ℕ, 1 / α ≤ M n ω} :=
    fun _ ⟨k, _, hk⟩ ↦ ⟨k, hk⟩
  exact (measureReal_mono hsub).trans (ville_maximal_supermartingale_le hM hnn hα)

/-- **Ville's maximal inequality (strict-threshold form)**: for a nonnegative discrete-time
supermartingale `M` on a finite measure space and `0 < α`,
`P.real {ω | ∃ n : ℕ, 1 / α < M n ω} ≤ α * ∫ ω, M 0 ω ∂P`. -/
theorem ville_maximal_supermartingale_strict [IsFiniteMeasure P]
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P) (hnn : ∀ n, 0 ≤ᵐ[P] M n)
    {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ n : ℕ, 1 / α < M n ω} ≤ α * ∫ ω, M 0 ω ∂P := by
  have hsub : {ω | ∃ n : ℕ, 1 / α < M n ω} ⊆ {ω | ∃ n : ℕ, 1 / α ≤ M n ω} :=
    fun _ ⟨n, hn⟩ ↦ ⟨n, hn.le⟩
  exact (measureReal_mono hsub).trans (ville_maximal_supermartingale_le hM hnn hα)

/-- **Fatou optional stopping (set-integral form)**: for a nonnegative discrete-time
supermartingale `M` on a σ-finite filtration and any stopping time `τ : Ω → WithTop ℕ`,
`∫ ω in {ω | τ ω ≠ ⊤}, stoppedValue M τ ω ∂P ≤ ∫ ω, M 0 ω ∂P`. -/
theorem ville_optionalStopping_setIntegral_le [SigmaFiniteFiltration P ℱ]
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P) (hnn : ∀ n, 0 ≤ᵐ[P] M n)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    ∫ ω in {ω | τ ω ≠ ⊤}, stoppedValue M τ ω ∂P ≤ ∫ ω, M 0 ω ∂P :=
  hM.setIntegral_stoppedValue_ne_top_le hnn hτ

/-- **Fatou optional stopping (almost-surely finite stopping time)**: if `τ` is almost surely
finite under `P`, then `∫ ω, stoppedValue M τ ω ∂P ≤ ∫ ω, M 0 ω ∂P`. -/
theorem ville_optionalStopping_integral_le_of_ae_ne_top [SigmaFiniteFiltration P ℱ]
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P) (hnn : ∀ n, 0 ≤ᵐ[P] M n)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∫ ω, stoppedValue M τ ω ∂P ≤ ∫ ω, M 0 ω ∂P :=
  hM.integral_stoppedValue_le_of_ae_ne_top hnn hτ hfin

end VilleMaximal

/-! ### 2. Composite-null e-variables, e-processes, and Kelly/GRO likelihood ratios -/

section CompositeEVariables

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A composite-null e-variable for a family `ℋ` of measures is a real random variable `E : Ω → ℝ`
that is an e-variable under every `P ∈ ℋ`. -/
def IsEVariable (E : Ω → ℝ) (ℋ : Set (Measure Ω)) : Prop :=
  ∀ P ∈ ℋ, ProbabilityTheory.IsEVariable E P

/-- Definitional equality for `IsEVariable`. -/
theorem isEVariable_def (E : Ω → ℝ) (ℋ : Set (Measure Ω)) :
    IsEVariable E ℋ = ∀ P ∈ ℋ, ProbabilityTheory.IsEVariable E P := by
  unfold IsEVariable
  rfl

/-- Characterization of composite-null e-variables. -/
theorem isEVariable_iff {E : Ω → ℝ} {ℋ : Set (Measure Ω)} :
    IsEVariable E ℋ ↔ ∀ P ∈ ℋ, ProbabilityTheory.IsEVariable E P := by
  unfold IsEVariable
  rfl

/-- On a singleton null hypothesis `{P}`, `IsEVariable E {P}` coincides with
`ProbabilityTheory.IsEVariable E P`. -/
@[simp]
theorem isEVariable_singleton_iff {E : Ω → ℝ} {P : Measure Ω} :
    IsEVariable E {P} ↔ ProbabilityTheory.IsEVariable E P := by
  simp [isEVariable_iff]

/-- Extracting the single-measure e-variable property at a member `P ∈ ℋ`. -/
theorem IsEVariable.apply {E : Ω → ℝ} {ℋ : Set (Measure Ω)} (hE : IsEVariable E ℋ)
    {P : Measure Ω} (hP : P ∈ ℋ) :
    ProbabilityTheory.IsEVariable E P :=
  isEVariable_iff.mp hE P hP

/-- Anti-monotonicity of `IsEVariable` in the composite null family `ℋ`. -/
theorem IsEVariable.mono_null {E : Ω → ℝ} {ℋ₁ ℋ₂ : Set (Measure Ω)}
    (hsub : ℋ₁ ⊆ ℋ₂) (hE : IsEVariable E ℋ₂) :
    IsEVariable E ℋ₁ :=
  isEVariable_iff.mpr fun _ hP ↦ hE.apply (hsub hP)

/-- The constant zero random variable is an e-variable for every family of measures. -/
@[simp]
theorem isEVariable_zero (ℋ : Set (Measure Ω)) : IsEVariable (0 : Ω → ℝ) ℋ :=
  isEVariable_iff.mpr fun P _ ↦ ProbabilityTheory.isEVariable_zero P

/-- The constant one random variable is an e-variable for every family of probability measures. -/
theorem isEVariable_one {ℋ : Set (Measure Ω)} (hProb : ∀ P ∈ ℋ, IsProbabilityMeasure P) :
    IsEVariable (1 : Ω → ℝ) ℋ :=
  isEVariable_iff.mpr fun P hP ↦ let _ := hProb P hP; ProbabilityTheory.isEVariable_one P

/-- Type-I error control (`ℝ≥0∞` form) for a composite-null e-variable at threshold `1 / α`. -/
theorem IsEVariable.measure_one_div_le {E : Ω → ℝ} {ℋ : Set (Measure Ω)}
    (hE : IsEVariable E ℋ) {P : Measure Ω} (hP : P ∈ ℋ) {α : ℝ} (hα : 0 < α) :
    P {ω | 1 / α ≤ E ω} ≤ ENNReal.ofReal α :=
  (hE.apply hP).measure_one_div_le hα

/-- Type-I error control (`P.real` form) for a composite-null e-variable at threshold `1 / α`. -/
theorem IsEVariable.measureReal_one_div_le {E : Ω → ℝ} {ℋ : Set (Measure Ω)}
    (hE : IsEVariable E ℋ) {P : Measure Ω} (hP : P ∈ ℋ) {α : ℝ} (hα : 0 < α) :
    P.real {ω | 1 / α ≤ E ω} ≤ α :=
  (hE.apply hP).measureReal_one_div_le hα

/-- A composite-null e-process with respect to filtration `ℱ` and null family `ℋ` is a process
`E : ℕ → Ω → ℝ` that is an e-process under every `P ∈ ℋ`. -/
def IsEProcess (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (ℋ : Set (Measure Ω)) : Prop :=
  ∀ P ∈ ℋ, ProbabilityTheory.IsEProcess E ℱ P

/-- Definitional equality for `IsEProcess`. -/
theorem isEProcess_def (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (ℋ : Set (Measure Ω)) :
    IsEProcess E ℱ ℋ = ∀ P ∈ ℋ, ProbabilityTheory.IsEProcess E ℱ P := by
  unfold IsEProcess
  rfl

/-- Characterization of composite-null e-processes. -/
theorem isEProcess_iff {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {ℋ : Set (Measure Ω)} :
    IsEProcess E ℱ ℋ ↔ ∀ P ∈ ℋ, ProbabilityTheory.IsEProcess E ℱ P := by
  unfold IsEProcess
  rfl

/-- On a singleton null hypothesis `{P}`, `IsEProcess E ℱ {P}` coincides with
`ProbabilityTheory.IsEProcess E ℱ P`. -/
@[simp]
theorem isEProcess_singleton_iff {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} :
    IsEProcess E ℱ {P} ↔ ProbabilityTheory.IsEProcess E ℱ P := by
  simp [isEProcess_iff]

/-- Extracting the single-measure e-process property at a member `P ∈ ℋ`. -/
theorem IsEProcess.apply {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {ℋ : Set (Measure Ω)}
    (hE : IsEProcess E ℱ ℋ) {P : Measure Ω} (hP : P ∈ ℋ) :
    ProbabilityTheory.IsEProcess E ℱ P :=
  isEProcess_iff.mp hE P hP

/-- Anti-monotonicity of `IsEProcess` in the composite null family `ℋ`. -/
theorem IsEProcess.mono_null {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {ℋ₁ ℋ₂ : Set (Measure Ω)}
    (hsub : ℋ₁ ⊆ ℋ₂) (hE : IsEProcess E ℱ ℋ₂) :
    IsEProcess E ℱ ℋ₁ :=
  isEProcess_iff.mpr fun _ hP ↦ hE.apply (hsub hP)

/-- The constant zero process is a composite-null e-process for every filtration and null family. -/
@[simp]
theorem isEProcess_zero (ℱ : Filtration ℕ mΩ) (ℋ : Set (Measure Ω)) :
    IsEProcess (0 : ℕ → Ω → ℝ) ℱ ℋ :=
  isEProcess_iff.mpr fun P _ ↦ ProbabilityTheory.isEProcess_zero ℱ P

/-- The constant one process is a composite-null e-process for every family of probability
measures. -/
theorem isEProcess_one (ℱ : Filtration ℕ mΩ) {ℋ : Set (Measure Ω)}
    (hProb : ∀ P ∈ ℋ, IsProbabilityMeasure P) :
    IsEProcess (1 : ℕ → Ω → ℝ) ℱ ℋ :=
  isEProcess_iff.mpr fun P hP ↦ let _ := hProb P hP; ProbabilityTheory.isEProcess_one ℱ P

/-- Every fixed-time evaluation `E n` of a composite-null e-process is a composite-null
e-variable. -/
theorem IsEProcess.isEVariable_apply {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {ℋ : Set (Measure Ω)} (hE : IsEProcess E ℱ ℋ) (n : ℕ) :
    IsEVariable (E n) ℋ :=
  isEVariable_iff.mpr fun _ hP ↦ (hE.apply hP).isEVariable_apply n

/-- Anytime-valid Type-I error control (`ℝ≥0∞` form) for a composite-null e-process. -/
theorem IsEProcess.measure_exists_one_div_le {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {ℋ : Set (Measure Ω)} (hE : IsEProcess E ℱ ℋ) {P : Measure Ω} (hP : P ∈ ℋ)
    {α : ℝ} (hα : 0 < α) :
    P {ω | ∃ n : ℕ, 1 / α ≤ E n ω} ≤ ENNReal.ofReal α :=
  (hE.apply hP).measure_exists_one_div_le hα

/-- Anytime-valid Type-I error control (`P.real` form) for a composite-null e-process. -/
theorem IsEProcess.measureReal_exists_one_div_le {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {ℋ : Set (Measure Ω)} (hE : IsEProcess E ℱ ℋ) {P : Measure Ω} (hP : P ∈ ℋ)
    {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ n : ℕ, 1 / α ≤ E n ω} ≤ α :=
  (hE.apply hP).measureReal_exists_one_div_le hα

/-- A process that is a test supermartingale under every probability measure `P ∈ ℋ` is a
composite-null e-process for `ℋ`. -/
theorem isEProcess_of_testSupermartingale {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {ℋ : Set (Measure Ω)} (hProb : ∀ P ∈ ℋ, IsProbabilityMeasure P)
    (hM : ∀ P ∈ ℋ, ProbabilityTheory.IsTestSupermartingale M ℱ P) :
    IsEProcess M ℱ ℋ :=
  isEProcess_iff.mpr fun P hP ↦ let _ := hProb P hP; (hM P hP).isEProcess

end CompositeEVariables

section LikelihoodRatioGRO

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- For probability measure `Q = q · μ` and measure `P₀ = p₀ · μ` with measurable nonnegative
densities `q, p₀ : Ω → ℝ`, the likelihood ratio `q / p₀` is an e-variable for `{P₀}` even without
assuming `Q ≪ P₀`. -/
theorem isEVariable_likelihoodRatio {μ Q P₀ : Measure Ω} [IsProbabilityMeasure Q]
    {q p₀ : Ω → ℝ} (hq_m : Measurable q) (hq_nn : 0 ≤ᵐ[μ] q)
    (hQ : Q = μ.withDensity (fun ω ↦ ENNReal.ofReal (q ω)))
    (hp₀_m : Measurable p₀) (hp₀_nn : 0 ≤ᵐ[μ] p₀)
    (hP₀ : P₀ = μ.withDensity (fun ω ↦ ENNReal.ofReal (p₀ ω))) :
    IsEVariable (fun ω ↦ q ω / p₀ ω) {P₀} := by
  rw [isEVariable_singleton_iff, ProbabilityTheory.isEVariable_iff]
  have hq_lint : ∫⁻ ω, ENNReal.ofReal (q ω) ∂μ = 1 := by
    have h1 : Q Set.univ = 1 := measure_univ
    rwa [hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hq_int : Integrable q μ := by
    refine ⟨hq_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hq_nn, hq_lint]
    exact ENNReal.one_lt_top
  have hq_eq_one : ∫ ω, q ω ∂μ = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hq_int hq_nn
    rw [hq_lint] at h
    exact ENNReal.ofReal_eq_one.mp h
  have hprod_nn : 0 ≤ᵐ[μ] fun ω ↦ p₀ ω * (q ω / p₀ ω) := by
    filter_upwards [hq_nn, hp₀_nn] with ω hqω hpω
    exact mul_nonneg hpω (div_nonneg hqω hpω)
  have hprod_le : (fun ω ↦ p₀ ω * (q ω / p₀ ω)) ≤ᵐ[μ] q := by
    filter_upwards [hq_nn] with ω hqω
    by_cases hp : p₀ ω = 0
    · simp only [hp, zero_mul]
      exact hqω
    · simp [mul_div_cancel₀ _ hp]
  have hprod_int : Integrable (fun ω ↦ p₀ ω * (q ω / p₀ ω)) μ := by
    refine hq_int.mono' (hp₀_m.mul (hq_m.div hp₀_m)).aestronglyMeasurable ?_
    filter_upwards [hprod_nn, hprod_le] with ω hnn hle
    rw [Real.norm_of_nonneg hnn]
    exact hle
  have hE_nn : 0 ≤ᵐ[P₀] fun ω ↦ q ω / p₀ ω := by
    change ∀ᵐ ω ∂P₀, 0 ≤ q ω / p₀ ω
    rw [hP₀, ae_withDensity_iff hp₀_m.ennreal_ofReal]
    filter_upwards [hq_nn, hp₀_nn] with ω hqω hpω _
    exact div_nonneg hqω hpω
  have hsmul_eq :
      (fun ω ↦ (ENNReal.ofReal (p₀ ω)).toReal • (q ω / p₀ ω)) =ᵐ[μ]
        fun ω ↦ p₀ ω * (q ω / p₀ ω) := by
    filter_upwards [hp₀_nn] with ω hpω
    simp [ENNReal.toReal_ofReal hpω]
  have hmul_eq :
      (fun ω ↦ (q ω / p₀ ω) * (ENNReal.ofReal (p₀ ω)).toReal) =ᵐ[μ]
        fun ω ↦ p₀ ω * (q ω / p₀ ω) := by
    filter_upwards [hp₀_nn] with ω hpω
    simp [ENNReal.toReal_ofReal hpω, mul_comm]
  have hE_int : Integrable (fun ω ↦ q ω / p₀ ω) P₀ := by
    rw [hP₀, integrable_withDensity_iff hp₀_m.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hprod_int.congr hmul_eq.symm
  have hE_le : ∫ ω, q ω / p₀ ω ∂P₀ ≤ 1 := by
    rw [hP₀, integral_withDensity_eq_integral_toReal_smul hp₀_m.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_congr_ae hsmul_eq]
    exact (integral_mono_ae hprod_int hq_int hprod_le).trans_eq hq_eq_one
  exact ⟨hE_int, hE_nn, hE_le⟩

/-- **Almost-sure uniqueness of the Kelly/GRO likelihood ratio via Gibbs' inequality**: if
`Q = q · μ` and `P₀ = p₀ · μ` satisfy `q ω ≠ 0 → p₀ ω ≠ 0` `μ`-a.e., then any competing
`{P₀}`-e-variable `E'` that is `Q`-almost surely positive with `Q`-integrable logarithm and
attains the same `Q`-expected log-growth as `E = q / p₀` agrees with `q / p₀` `Q`-almost
everywhere. -/
theorem likelihoodRatio_gro_ae_unique {μ Q P₀ : Measure Ω} [IsProbabilityMeasure Q]
    {q p₀ : Ω → ℝ} (hq_m : Measurable q) (hq_nn : 0 ≤ᵐ[μ] q)
    (hQ : Q = μ.withDensity (fun ω ↦ ENNReal.ofReal (q ω)))
    (hp₀_m : Measurable p₀) (hp₀_nn : 0 ≤ᵐ[μ] p₀)
    (hP₀ : P₀ = μ.withDensity (fun ω ↦ ENNReal.ofReal (p₀ ω)))
    (hac : ∀ᵐ ω ∂μ, q ω ≠ 0 → p₀ ω ≠ 0)
    (hint_log : Integrable (fun ω ↦ Real.log (q ω / p₀ ω)) Q)
    {E' : Ω → ℝ} (hE'_evar : IsEVariable E' {P₀}) (hE'_pos : ∀ᵐ ω ∂Q, 0 < E' ω)
    (hE'_log : Integrable (fun ω ↦ Real.log (E' ω)) Q)
    (hEq : ∫ ω, Real.log (E' ω) ∂Q = ∫ ω, Real.log (q ω / p₀ ω) ∂Q) :
    E' =ᵐ[Q] fun ω ↦ q ω / p₀ ω := by
  have hQ_pos : ∀ᵐ ω ∂Q, 0 < q ω := by
    rw [hQ, ae_withDensity_iff hq_m.ennreal_ofReal]
    filter_upwards [hq_nn] with ω hqω hne
    exact lt_of_le_of_ne hqω (Ne.symm fun h0 ↦ hne (by simp [h0]))
  have hp₀_pos_Q : ∀ᵐ ω ∂Q, 0 < p₀ ω := by
    rw [hQ, ae_withDensity_iff hq_m.ennreal_ofReal]
    filter_upwards [hp₀_nn, hac] with ω hpω hacω hne
    have hq0 : q ω ≠ 0 := fun h0 ↦ hne (by simp [h0])
    exact lt_of_le_of_ne hpω (Ne.symm (hacω hq0))
  have hE_pos : ∀ᵐ ω ∂Q, 0 < q ω / p₀ ω := by
    filter_upwards [hQ_pos, hp₀_pos_Q] with ω hqω hpω using div_pos hqω hpω
  have hE'P₀ : ProbabilityTheory.IsEVariable E' P₀ := isEVariable_singleton_iff.mp hE'_evar
  have hsmul_p₀ :
      (fun ω ↦ (ENNReal.ofReal (p₀ ω)).toReal • E' ω) =ᵐ[μ] fun ω ↦ p₀ ω * E' ω := by
    filter_upwards [hp₀_nn] with ω hpω
    simp [ENNReal.toReal_ofReal hpω]
  have hmul_p₀ :
      (fun ω ↦ E' ω * (ENNReal.ofReal (p₀ ω)).toReal) =ᵐ[μ] fun ω ↦ p₀ ω * E' ω := by
    filter_upwards [hp₀_nn] with ω hpω
    simp [ENNReal.toReal_ofReal hpω, mul_comm]
  have hE'p₀_int : Integrable (fun ω ↦ p₀ ω * E' ω) μ := by
    have h := hE'P₀.integrable
    rw [hP₀, integrable_withDensity_iff hp₀_m.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h
    exact h.congr hmul_p₀
  let S : Set Ω := {ω | q ω ≠ 0}
  have hS : MeasurableSet S := (measurableSet_eq_fun hq_m measurable_const).compl
  have hratio_smul :
      (fun ω ↦ (ENNReal.ofReal (q ω)).toReal • (E' ω / (q ω / p₀ ω))) =ᵐ[μ]
        S.indicator (fun ω ↦ p₀ ω * E' ω) := by
    filter_upwards [hq_nn, hac] with ω hqω hacω
    by_cases hq0 : q ω = 0
    · have hnot : ω ∉ S := fun h ↦ h hq0
      simp [hq0, Set.indicator_of_notMem hnot]
    · have hmem : ω ∈ S := hq0
      have hp0 : p₀ ω ≠ 0 := hacω hq0
      rw [Set.indicator_of_mem hmem]
      simp only [ENNReal.toReal_ofReal hqω, smul_eq_mul]
      field_simp [hq0, hp0]
  have hratio_mul :
      (fun ω ↦ (E' ω / (q ω / p₀ ω)) * (ENNReal.ofReal (q ω)).toReal) =ᵐ[μ]
        S.indicator (fun ω ↦ p₀ ω * E' ω) := by
    filter_upwards [hratio_smul] with ω hω
    simpa only [smul_eq_mul, mul_comm] using hω
  have hE'_nn_p₀ : ∀ᵐ ω ∂μ, 0 ≤ p₀ ω * E' ω := by
    have hnn : ∀ᵐ ω ∂P₀, 0 ≤ E' ω := hE'P₀.ae_nonneg
    rw [hP₀, ae_withDensity_iff hp₀_m.ennreal_ofReal] at hnn
    filter_upwards [hp₀_nn, hnn] with ω hpω hE'ω
    by_cases hp0 : p₀ ω = 0
    · simp [hp0]
    · have hp_pos : 0 < p₀ ω := lt_of_le_of_ne hpω (Ne.symm hp0)
      exact mul_nonneg hpω (hE'ω (ENNReal.ofReal_pos.mpr hp_pos).ne')
  have hind_int : Integrable (S.indicator (fun ω ↦ p₀ ω * E' ω)) μ :=
    hE'p₀_int.indicator hS
  have hratio_int : Integrable (fun ω ↦ E' ω / (q ω / p₀ ω)) Q := by
    rw [hQ, integrable_withDensity_iff hq_m.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hind_int.congr hratio_mul.symm
  have hratio_le_one : ∫ ω, E' ω / (q ω / p₀ ω) ∂Q ≤ 1 := by
    rw [hQ, integral_withDensity_eq_integral_toReal_smul hq_m.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_congr_ae hratio_smul]
    have hle : ∫ ω, S.indicator (fun ω ↦ p₀ ω * E' ω) ω ∂μ ≤ ∫ ω, p₀ ω * E' ω ∂μ := by
      refine integral_mono_ae hind_int hE'p₀_int ?_
      filter_upwards [hE'_nn_p₀] with ω hnn
      exact Set.indicator_le_self' (fun _ _ ↦ hnn) ω
    have hP₀_eq : ∫ ω, p₀ ω * E' ω ∂μ = ∫ ω, E' ω ∂P₀ := by
      rw [hP₀, integral_withDensity_eq_integral_toReal_smul hp₀_m.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        integral_congr_ae hsmul_p₀]
    exact hle.trans (hP₀_eq.le.trans hE'P₀.integral_le_one)
  let gap : Ω → ℝ := fun ω ↦ (E' ω / (q ω / p₀ ω) - 1) - Real.log (E' ω / (q ω / p₀ ω))
  have hlog_div :
      (fun ω ↦ Real.log (E' ω / (q ω / p₀ ω))) =ᵐ[Q]
        fun ω ↦ Real.log (E' ω) - Real.log (q ω / p₀ ω) := by
    filter_upwards [hE'_pos, hE_pos] with ω h1 h2
    exact Real.log_div h1.ne' h2.ne'
  have hgap_nn : 0 ≤ᵐ[Q] gap := by
    filter_upwards [hE'_pos, hE_pos] with ω h1 h2
    have hg := Real.log_le_sub_one_of_pos (div_pos h1 h2)
    dsimp [gap]; linarith
  have hgap_int : Integrable gap Q :=
    (hratio_int.sub (integrable_const 1)).sub ((hE'_log.sub hint_log).congr hlog_div.symm)
  have hgap_le : ∫ ω, gap ω ∂Q ≤ 0 := by
    have h1 : ∫ ω, (E' ω / (q ω / p₀ ω) - 1) ∂Q = (∫ ω, E' ω / (q ω / p₀ ω) ∂Q) - 1 := by
      rw [integral_sub hratio_int (integrable_const 1)]; simp
    have h2 : ∫ ω, Real.log (E' ω / (q ω / p₀ ω)) ∂Q = 0 := by
      rw [integral_congr_ae hlog_div, integral_sub hE'_log hint_log, hEq, sub_self]
    have hsub_eq : ∫ ω, gap ω ∂Q =
        (∫ ω, (E' ω / (q ω / p₀ ω) - 1) ∂Q) - ∫ ω, Real.log (E' ω / (q ω / p₀ ω)) ∂Q :=
      integral_sub (hratio_int.sub (integrable_const 1))
        ((hE'_log.sub hint_log).congr hlog_div.symm)
    rw [hsub_eq, h1, h2]
    linarith
  have hgap_zero : gap =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hgap_nn hgap_int).mp
      (le_antisymm hgap_le (integral_nonneg_of_ae hgap_nn))
  filter_upwards [hE'_pos, hE_pos, hgap_zero] with ω h1 h2 hg
  have hratio_eq : E' ω / (q ω / p₀ ω) = 1 := by
    by_contra hne
    have hstrict := Real.log_lt_sub_one_of_pos (div_pos h1 h2) hne
    dsimp [gap] at hg
    linarith
  exact (div_eq_one_iff_eq h2.ne').mp hratio_eq

/-- **Kelly / Growth-Rate Optimality (GRO) of the likelihood ratio**: for simple-versus-simple
testing of `P₀ = p₀ · μ` against `Q = q · μ` with `q ω ≠ 0 → p₀ ω ≠ 0` `μ`-a.e. and
`Q`-integrable log-likelihood ratio:
1. `q / p₀` is a composite-null e-variable for `{P₀}`,
2. `∫ ω, q ω / p₀ ω ∂P₀ = 1`,
3. `q / p₀` is `Q`-GRO over `{P₀}` (maximizes `∫ ω, Real.log (E ω) ∂Q`), and
4. any competing `{P₀}`-e-variable attaining the same `Q`-expected log-growth agrees with `q / p₀`
   `Q`-almost everywhere. -/
theorem likelihoodRatio_isGROEVariable {μ Q P₀ : Measure Ω} [IsProbabilityMeasure Q]
    {q p₀ : Ω → ℝ} (hq_m : Measurable q) (hq_nn : 0 ≤ᵐ[μ] q)
    (hQ : Q = μ.withDensity (fun ω ↦ ENNReal.ofReal (q ω)))
    (hp₀_m : Measurable p₀) (hp₀_nn : 0 ≤ᵐ[μ] p₀)
    (hP₀ : P₀ = μ.withDensity (fun ω ↦ ENNReal.ofReal (p₀ ω)))
    (hac : ∀ᵐ ω ∂μ, q ω ≠ 0 → p₀ ω ≠ 0)
    (hint_log : Integrable (fun ω ↦ Real.log (q ω / p₀ ω)) Q) :
    IsEVariable (fun ω ↦ q ω / p₀ ω) {P₀} ∧
      (∫ ω, q ω / p₀ ω ∂P₀ = 1) ∧
      ProbabilityTheory.IsGROEVariable (fun ω ↦ q ω / p₀ ω) {P₀} Q ∧
      ∀ E' : Ω → ℝ, IsEVariable E' {P₀} → (∀ᵐ ω ∂Q, 0 < E' ω) →
        Integrable (fun ω ↦ Real.log (E' ω)) Q →
        ∫ ω, Real.log (E' ω) ∂Q = ∫ ω, Real.log (q ω / p₀ ω) ∂Q →
        E' =ᵐ[Q] fun ω ↦ q ω / p₀ ω := by
  have hE_evar : IsEVariable (fun ω ↦ q ω / p₀ ω) {P₀} :=
    isEVariable_likelihoodRatio hq_m hq_nn hQ hp₀_m hp₀_nn hP₀
  have hres := ProbabilityTheory.isGROEVariable_of_likelihoodRatio_finset (ι := Unit)
    (s := {()}) (w := fun _ ↦ 1) (P := fun _ ↦ P₀) (p := fun _ ↦ p₀)
    hq_m hq_nn hQ (fun _ _ ↦ zero_lt_one) (by simp)
    (fun _ _ ↦ Set.mem_singleton P₀) (fun _ _ ↦ hp₀_m) (fun _ _ ↦ hp₀_nn) (fun _ _ ↦ hP₀)
    (by simpa [isEVariable_iff] using hE_evar) (by simpa using hac) (by simpa using hint_log)
  refine ⟨hE_evar, by simpa using hres.1 () (Finset.mem_singleton_self ()),
    by simpa using hres.2.1, fun E' hE' hpos hlog heq ↦ ?_⟩
  exact likelihoodRatio_gro_ae_unique hq_m hq_nn hQ hp₀_m hp₀_nn hP₀ hac hint_log hE' hpos hlog heq

end LikelihoodRatioGRO

/-! ### 3. Closure of composite-null e-variables and e-processes -/

section EValueClosure

universe u v

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {ℋ : Set (Measure Ω)}

/-- Sub-convex (in particular convex) combinations of composite-null e-variables are
composite-null e-variables. -/
theorem IsEVariable.convex_sum {ι : Type v} {s : Finset ι} {w : ι → ℝ} {E : ι → Ω → ℝ}
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hE : ∀ j ∈ s, IsEVariable (E j) ℋ) :
    IsEVariable (fun ω ↦ ∑ j ∈ s, w j * E j ω) ℋ :=
  isEVariable_iff.mpr fun _ hP ↦
    ProbabilityTheory.IsEVariable.sum_mul hw_nn hw_sum fun j hj ↦ (hE j hj).apply hP

/-- Sub-convex (in particular convex) combinations of composite-null e-processes are
composite-null e-processes. -/
theorem IsEProcess.convex_sum {ι : Type v} {s : Finset ι} {w : ι → ℝ} {E : ι → ℕ → Ω → ℝ}
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hE : ∀ j ∈ s, IsEProcess (E j) ℱ ℋ) :
    IsEProcess (fun n ω ↦ ∑ j ∈ s, w j * E j n ω) ℱ ℋ := by
  rw [isEProcess_iff]
  intro P hP
  rw [ProbabilityTheory.isEProcess_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact Finset.stronglyMeasurable_fun_sum s fun j hj ↦
      (((hE j hj).apply hP).stronglyAdapted n).const_mul (w j)
  · intro n
    have hall : ∀ j ∈ s, ∀ᵐ ω ∂P, 0 ≤ w j * E j n ω := fun j hj ↦ by
      filter_upwards [((hE j hj).apply hP).ae_nonneg n] with ω hω
      exact mul_nonneg (hw_nn j hj) hω
    rw [← eventually_all_finset s] at hall
    filter_upwards [hall] with ω hω
    exact Finset.sum_nonneg fun j hj ↦ hω j hj
  · intro τ hτ
    have hind : {ω | τ ω ≠ ⊤}.indicator
        (stoppedValue (fun n ω ↦ ∑ j ∈ s, w j * E j n ω) τ) =
        fun ω ↦ ∑ j ∈ s, w j * {ω | τ ω ≠ ⊤}.indicator (stoppedValue (E j) τ) ω := by
      ext ω
      by_cases hω : τ ω = ⊤
      · simp [hω]
      · have hmem : ω ∈ {x | τ x ≠ ⊤} := hω
        simp only [Set.indicator_of_mem hmem, stoppedValue]
    rw [hind]
    exact ProbabilityTheory.IsEVariable.sum_mul hw_nn hw_sum fun j hj ↦
      ((hE j hj).apply hP).isEVariable_stoppedValue_indicator hτ

/-- The product of two composite-null e-variables that are independent under every `P ∈ ℋ` is a
composite-null e-variable. -/
theorem IsEVariable.mul_of_indepFun {E₁ E₂ : Ω → ℝ} (hind : ∀ P ∈ ℋ, E₁ ⟂ᵢ[P] E₂)
    (h₁ : IsEVariable E₁ ℋ) (h₂ : IsEVariable E₂ ℋ) :
    IsEVariable (E₁ * E₂) ℋ :=
  isEVariable_iff.mpr fun P hP ↦ (h₁.apply hP).mul_of_indepFun (hind P hP) (h₂.apply hP)

/-- The running product of a composite-null conditional e-variable process is a composite-null
e-process. -/
theorem isEProcess_runningProductProcess {S : ℕ → Ω → ℝ}
    (hProb : ∀ P ∈ ℋ, IsProbabilityMeasure P)
    (hS : ProbabilityTheory.IsConditionalEVariableProcess S ℱ ℋ) :
    IsEProcess (ProbabilityTheory.runningProductProcess S) ℱ ℋ :=
  isEProcess_iff.mpr fun P hP ↦
    let _ := hProb P hP; ProbabilityTheory.isEProcess_runningProductProcess hS hP

/-- Each finite-horizon running product of a composite-null conditional e-variable process is a
composite-null e-variable. -/
theorem isEVariable_runningProductProcess {S : ℕ → Ω → ℝ}
    (hProb : ∀ P ∈ ℋ, IsProbabilityMeasure P)
    (hS : ProbabilityTheory.IsConditionalEVariableProcess S ℱ ℋ) (n : ℕ) :
    IsEVariable (ProbabilityTheory.runningProductProcess S n) ℋ :=
  (isEProcess_runningProductProcess hProb hS).isEVariable_apply n

/-- Stopping a composite-null e-process at an arbitrary stopping time `τ : Ω → WithTop ℕ` (masked
by `{τ ≠ ⊤}`) yields a composite-null e-variable. -/
theorem IsEProcess.isEVariable_stoppedValue_indicator {E : ℕ → Ω → ℝ}
    (hE : IsEProcess E ℱ ℋ) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    IsEVariable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ)) ℋ :=
  isEVariable_iff.mpr fun _ hP ↦ (hE.apply hP).isEVariable_stoppedValue_indicator hτ

/-- Stopping a composite-null e-process at a stopping time that is almost surely finite under every
`P ∈ ℋ` yields a composite-null e-variable. -/
theorem IsEProcess.isEVariable_stoppedValue_of_ae_ne_top {E : ℕ → Ω → ℝ}
    (hE : IsEProcess E ℱ ℋ) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (hfin : ∀ P ∈ ℋ, ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsEVariable (stoppedValue E τ) ℋ :=
  isEVariable_iff.mpr fun P hP ↦
    (hE.apply hP).isEVariable_stoppedValue_of_ae_ne_top hτ (hfin P hP)

/-- **Combined closure algebra for composite-null e-variables and e-processes**: over any family
`ℋ` of probability measures and filtration `ℱ`:
1. sub-convex combinations of e-variables and e-processes remain valid,
2. products of pairwise-independent e-variables remain valid,
3. running products of conditional e-variable processes form e-processes (and fixed-time
   e-variables), and
4. stopping any e-process at an arbitrary stopping time `τ` preserves e-variable validity (with
   the `{τ ≠ ⊤}` indicator in general, and directly when `τ` is `P`-a.s. finite for all `P ∈ ℋ`). -/
theorem eValue_convex_product_and_optionalStopping
    (hProb : ∀ P ∈ ℋ, IsProbabilityMeasure P) :
    (∀ {ι : Type v} {s : Finset ι} {w : ι → ℝ} {E : ι → Ω → ℝ},
      (∀ j ∈ s, 0 ≤ w j) → ∑ j ∈ s, w j ≤ 1 → (∀ j ∈ s, IsEVariable (E j) ℋ) →
      IsEVariable (fun ω ↦ ∑ j ∈ s, w j * E j ω) ℋ) ∧
    (∀ {ι : Type v} {s : Finset ι} {w : ι → ℝ} {E : ι → ℕ → Ω → ℝ},
      (∀ j ∈ s, 0 ≤ w j) → ∑ j ∈ s, w j ≤ 1 → (∀ j ∈ s, IsEProcess (E j) ℱ ℋ) →
      IsEProcess (fun n ω ↦ ∑ j ∈ s, w j * E j n ω) ℱ ℋ) ∧
    (∀ {E₁ E₂ : Ω → ℝ}, (∀ P ∈ ℋ, E₁ ⟂ᵢ[P] E₂) →
      IsEVariable E₁ ℋ → IsEVariable E₂ ℋ → IsEVariable (E₁ * E₂) ℋ) ∧
    (∀ {S : ℕ → Ω → ℝ}, ProbabilityTheory.IsConditionalEVariableProcess S ℱ ℋ →
      IsEProcess (ProbabilityTheory.runningProductProcess S) ℱ ℋ ∧
        ∀ n : ℕ, IsEVariable (ProbabilityTheory.runningProductProcess S n) ℋ) ∧
    (∀ {E : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}, IsEProcess E ℱ ℋ → IsStoppingTime ℱ τ →
      IsEVariable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ)) ℋ ∧
        ((∀ P ∈ ℋ, ∀ᵐ ω ∂P, τ ω ≠ ⊤) → IsEVariable (stoppedValue E τ) ℋ)) :=
  ⟨fun hw_nn hw_sum hE ↦ IsEVariable.convex_sum hw_nn hw_sum hE,
   fun hw_nn hw_sum hE ↦ IsEProcess.convex_sum hw_nn hw_sum hE,
   fun hind h₁ h₂ ↦ h₁.mul_of_indepFun hind h₂,
   fun hS ↦ ⟨isEProcess_runningProductProcess hProb hS,
     isEVariable_runningProductProcess hProb hS⟩,
   fun hE hτ ↦ ⟨hE.isEVariable_stoppedValue_indicator hτ,
     hE.isEVariable_stoppedValue_of_ae_ne_top hτ⟩⟩

end EValueClosure

/-! ### 4. Canonical e-to-p calibrator and admissibility -/

section EToPCalibrator

/-- The canonical e-to-p calibrator `e ↦ min(1, 1/e)` on `(0, ∞)`, extended by `1` on `(-∞, 1]`. -/
noncomputable def canonicalEToP (e : ℝ) : ℝ :=
  if e ≤ 1 then 1 else 1 / e

/-- Definitional equality for `canonicalEToP`. -/
theorem canonicalEToP_def : canonicalEToP = fun e ↦ if e ≤ 1 then 1 else 1 / e := by
  unfold canonicalEToP
  rfl

/-- Pointwise evaluation of `canonicalEToP`. -/
theorem canonicalEToP_apply (e : ℝ) : canonicalEToP e = if e ≤ 1 then 1 else 1 / e := by
  unfold canonicalEToP
  rfl

/-- `canonicalEToP e = 1` whenever `e ≤ 1`. -/
@[simp]
theorem canonicalEToP_of_le_one {e : ℝ} (he : e ≤ 1) : canonicalEToP e = 1 := by
  rw [canonicalEToP_apply]
  exact ite_eq_left_iff.mpr fun h ↦ (h he).elim

/-- `canonicalEToP e = 1 / e` whenever `1 < e`. -/
theorem canonicalEToP_of_one_lt {e : ℝ} (he : 1 < e) : canonicalEToP e = 1 / e := by
  rw [canonicalEToP_apply]
  exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr he h).elim

/-- `canonicalEToP e = 1 / e` whenever `1 ≤ e`. -/
theorem canonicalEToP_of_one_le {e : ℝ} (he : 1 ≤ e) : canonicalEToP e = 1 / e := by
  by_cases h : e ≤ 1
  · have h1 : e = 1 := le_antisymm h he
    simp [h1]
  · exact canonicalEToP_of_one_lt (not_le.mp h)

/-- Closed-form expression `canonicalEToP e = (max 1 e)⁻¹` valid for all `e : ℝ`. -/
theorem canonicalEToP_eq_inv_max (e : ℝ) : canonicalEToP e = (max 1 e)⁻¹ := by
  by_cases he : e ≤ 1
  · simp [he]
  · rw [canonicalEToP_of_one_lt (not_le.mp he), max_eq_right (le_of_not_ge he), one_div]

/-- For every `e > 0`, `canonicalEToP e = min 1 (1 / e)`. -/
theorem canonicalEToP_eq_min_inv {e : ℝ} (he : 0 < e) :
    canonicalEToP e = min 1 (1 / e) := by
  by_cases h : e ≤ 1
  · rw [canonicalEToP_of_le_one h, min_eq_left ((one_le_div he).mpr h)]
  · have h1 : 1 < e := not_le.mp h
    rw [canonicalEToP_of_one_lt h1, min_eq_right ((div_le_one he).mpr h1.le)]

/-- `canonicalEToP` is strictly positive everywhere. -/
theorem canonicalEToP_pos (e : ℝ) : 0 < canonicalEToP e := by
  rw [canonicalEToP_eq_inv_max]
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 e))

/-- `canonicalEToP` is at most `1` everywhere. -/
theorem canonicalEToP_le_one (e : ℝ) : canonicalEToP e ≤ 1 := by
  rw [canonicalEToP_eq_inv_max]
  exact inv_le_one_of_one_le₀ (le_max_left 1 e)

/-- `canonicalEToP` takes values in `[0, 1]`. -/
theorem canonicalEToP_mem_Icc (e : ℝ) : canonicalEToP e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(canonicalEToP_pos e).le, canonicalEToP_le_one e⟩

/-- `canonicalEToP` is antitone on `ℝ`. -/
theorem canonicalEToP_antitone : Antitone canonicalEToP := by
  intro a b hab
  rw [canonicalEToP_eq_inv_max, canonicalEToP_eq_inv_max]
  exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 a)) (max_le_max_left 1 hab)

/-- `canonicalEToP` is antitone on `[0, ∞)`. -/
theorem canonicalEToP_antitoneOn : AntitoneOn canonicalEToP (Set.Ici 0) :=
  canonicalEToP_antitone.antitoneOn _

/-- `canonicalEToP` is continuous on `ℝ`. -/
theorem continuous_canonicalEToP : Continuous canonicalEToP := by
  have heq : canonicalEToP = fun e ↦ (max 1 e)⁻¹ := funext canonicalEToP_eq_inv_max
  rw [heq]
  exact (continuous_const.max continuous_id).inv₀ fun e ↦
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 e)).ne'

/-- `canonicalEToP` is Borel measurable. -/
theorem measurable_canonicalEToP : Measurable canonicalEToP :=
  continuous_canonicalEToP.measurable

/-- Threshold equivalence for `canonicalEToP` at any level `α ∈ (0, 1)`. -/
theorem canonicalEToP_le_iff {e α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    canonicalEToP e ≤ α ↔ 1 / α ≤ e := by
  constructor
  · intro h
    by_cases he : e ≤ 1
    · rw [canonicalEToP_of_le_one he] at h
      linarith
    · have h1 : 1 < e := not_le.mp he
      rw [canonicalEToP_of_one_lt h1] at h
      exact (div_le_iff₀ hα₀).mpr (by
        have h' := (div_le_iff₀ (zero_lt_one.trans h1)).mp h
        linarith)
  · intro h
    have h1 : 1 < 1 / α := (one_lt_div hα₀).mpr hα₁
    have he : 1 < e := h1.trans_le h
    rw [canonicalEToP_of_one_lt he]
    exact (div_le_iff₀ (zero_lt_one.trans he)).mpr (by
      have h' := (div_le_iff₀ hα₀).mp h
      linarith)

/-- Composing any e-variable with `canonicalEToP` produces a valid p-variable. -/
theorem isPVariable_canonicalEToP_comp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → ℝ}
    (hE : ProbabilityTheory.IsEVariable E P) :
    PaperLib.ProbabilityTheory.IsPVariable (fun ω ↦ canonicalEToP (E ω)) P := by
  rw [PaperLib.ProbabilityTheory.isPVariable_iff]
  refine ⟨measurable_canonicalEToP.comp_aemeasurable hE.integrable.aemeasurable,
    Eventually.of_forall fun ω ↦ (canonicalEToP_pos (E ω)).le,
    Eventually.of_forall fun ω ↦ canonicalEToP_le_one (E ω), ?_⟩
  intro α hα
  by_cases hα₀ : α = 0
  · subst hα₀
    have hempty : {ω | canonicalEToP (E ω) ≤ 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact (canonicalEToP_pos (E ω)).not_ge
    rw [hempty]
    simp
  · have hpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm hα₀)
    by_cases hα₁ : α = 1
    · subst hα₁
      calc P {ω | canonicalEToP (E ω) ≤ 1}
          ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
    · have hlt : α < 1 := lt_of_le_of_ne hα.2 hα₁
      have hset : {ω | canonicalEToP (E ω) ≤ α} = {ω | 1 / α ≤ E ω} := by
        ext ω
        exact canonicalEToP_le_iff hpos hlt
      rw [hset]
      exact hE.measure_one_div_le hpos

/-- Composite-null version: composing a composite-null e-variable `E` with `canonicalEToP` yields
a valid p-variable under every `P ∈ ℋ`. -/
theorem IsEVariable.isPVariable_canonicalEToP_comp {Ω : Type*} [MeasurableSpace Ω]
    {ℋ : Set (Measure Ω)} (hProb : ∀ P ∈ ℋ, IsProbabilityMeasure P)
    {E : Ω → ℝ} (hE : IsEVariable E ℋ) {P : Measure Ω} (hP : P ∈ ℋ) :
    PaperLib.ProbabilityTheory.IsPVariable (fun ω ↦ canonicalEToP (E ω)) P :=
  let _ := hProb P hP
  AnytimeValid.isPVariable_canonicalEToP_comp (hE.apply hP)

/-- An **e-to-p calibrator** (at universe level `u`) is a decreasing function `f : ℝ → ℝ` mapping
`[0, ∞)` into `[0, 1]` that sends every e-variable on any probability space `(Ω : Type u, P)` to
a valid p-variable under `P`. -/
def IsEToPCalibrator.{u} (f : ℝ → ℝ) : Prop :=
  (∀ e ≥ 0, f e ∈ Set.Icc (0 : ℝ) 1) ∧
    AntitoneOn f (Set.Ici 0) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (E : Ω → ℝ), ProbabilityTheory.IsEVariable E P →
      PaperLib.ProbabilityTheory.IsPVariable (fun ω ↦ f (E ω)) P

/-- Definitional equality for `IsEToPCalibrator`. -/
theorem isEToPCalibrator_def.{u} (f : ℝ → ℝ) :
    IsEToPCalibrator.{u} f =
      ((∀ e ≥ 0, f e ∈ Set.Icc (0 : ℝ) 1) ∧
        AntitoneOn f (Set.Ici 0) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (E : Ω → ℝ), ProbabilityTheory.IsEVariable E P →
          PaperLib.ProbabilityTheory.IsPVariable (fun ω ↦ f (E ω)) P) := by
  unfold IsEToPCalibrator
  rfl

/-- Characterization of `IsEToPCalibrator`. -/
theorem isEToPCalibrator_iff.{u} {f : ℝ → ℝ} :
    IsEToPCalibrator.{u} f ↔
      (∀ e ≥ 0, f e ∈ Set.Icc (0 : ℝ) 1) ∧
        AntitoneOn f (Set.Ici 0) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (E : Ω → ℝ), ProbabilityTheory.IsEVariable E P →
          PaperLib.ProbabilityTheory.IsPVariable (fun ω ↦ f (E ω)) P := by
  unfold IsEToPCalibrator
  rfl

/-- The canonical calibrator `canonicalEToP` is a valid e-to-p calibrator in every universe. -/
theorem isEToPCalibrator_canonicalEToP.{u} : IsEToPCalibrator.{u} canonicalEToP :=
  isEToPCalibrator_iff.mpr ⟨fun e _ ↦ canonicalEToP_mem_Icc e, canonicalEToP_antitoneOn,
   fun _ _ _ _ _ hE ↦ isPVariable_canonicalEToP_comp hE⟩

private lemma aemeasurable_comp_of_antitoneOn_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Ω → ℝ} {f : ℝ → ℝ}
    (hE_m : AEMeasurable E P) (hE_nn : 0 ≤ᵐ[P] E) (hf : AntitoneOn f (Set.Ici 0)) :
    AEMeasurable (fun ω ↦ f (E ω)) P := by
  let f' : ℝ → ℝ := fun x ↦ f (max x 0)
  have hf'_anti : Antitone f' := fun x y hxy ↦
    hf (le_max_right x 0) (le_max_right y 0) (max_le_max_right 0 hxy)
  have heq : (fun ω ↦ f' (E ω)) =ᵐ[P] fun ω ↦ f (E ω) := by
    filter_upwards [hE_nn] with ω hω
    have h0 : 0 ≤ E ω := hω
    simp only [f', max_eq_left h0]
  exact (hf'_anti.measurable.comp_aemeasurable hE_m).congr heq

/-- **Admissibility characterization of e-to-p calibrators** (Vovk–Wang): a function `f : ℝ → ℝ`
is an e-to-p calibrator if and only if it maps `[0, ∞)` into `[0, 1]`, is antitone on `[0, ∞)`,
and pointwise dominates `canonicalEToP` on `[0, ∞)`. -/
theorem eToP_calibrator_admissibility.{u} {f : ℝ → ℝ} :
    IsEToPCalibrator.{u} f ↔
      (∀ e ≥ 0, f e ∈ Set.Icc (0 : ℝ) 1) ∧
        AntitoneOn f (Set.Ici 0) ∧
        ∀ e ≥ 0, canonicalEToP e ≤ f e := by
  rw [isEToPCalibrator_iff]
  constructor
  · rintro ⟨hrange, hanti, hcal⟩
    refine ⟨hrange, hanti, fun e he ↦ ?_⟩
    let _ : MeasurableSpace (ULift.{u} Bool) := ⊤
    by_cases h1 : e ≤ 1
    · rw [canonicalEToP_of_le_one h1]
      let P : Measure (ULift.{u} Bool) := Measure.dirac (ULift.up true)
      have hE : ProbabilityTheory.IsEVariable (fun _ : ULift.{u} Bool ↦ e) P := by
        rw [ProbabilityTheory.isEVariable_iff]
        exact ⟨integrable_const e, Eventually.of_forall fun _ ↦ he, by simp [P, h1]⟩
      have hp := hcal (ULift.{u} Bool) P (fun _ ↦ e) hE
      have hle := hp.measureReal_le (hrange e he)
      simpa [P] using hle
    · have he1 : 1 < e := not_le.mp h1
      have he_pos : 0 < e := zero_lt_one.trans he1
      have hinv_pos : 0 < 1 / e := one_div_pos.mpr he_pos
      have hinv_le : 1 / e ≤ 1 := (div_le_one he_pos).mpr he1.le
      rw [canonicalEToP_of_one_lt he1]
      let p : ℝ≥0∞ := ENNReal.ofReal (1 / e)
      let q : ℝ≥0∞ := ENNReal.ofReal (1 - 1 / e)
      let P : Measure (ULift.{u} Bool) :=
        p • Measure.dirac (ULift.up true) + q • Measure.dirac (ULift.up false)
      have hP_prob : IsProbabilityMeasure P := by
        constructor
        simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
          Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
          smul_eq_mul, mul_one, p, q]
        rw [← ENNReal.ofReal_add hinv_pos.le (sub_nonneg.mpr hinv_le)]
        norm_num
      let E : ULift.{u} Bool → ℝ := fun b ↦ if b.down then e else 0
      have hE_meas : Measurable E := fun _ _ ↦ trivial
      have hE_bdd : ∀ b, ‖E b‖ ≤ e := fun b ↦ by
        cases b with
        | up d => cases d <;> simp [E, Real.norm_of_nonneg he, he]
      have hE_int : Integrable E P := Integrable.of_bound hE_meas.aestronglyMeasurable e
        (Eventually.of_forall hE_bdd)
      have hE_int_eq : ∫ b, E b ∂P = 1 := by
        have h1_int : Integrable E (p • Measure.dirac (ULift.up true)) :=
          (integrable_dirac (by simp [E])).smul_measure ENNReal.ofReal_ne_top
        have h2_int : Integrable E (q • Measure.dirac (ULift.up false)) :=
          (integrable_dirac (by simp [E])).smul_measure ENNReal.ofReal_ne_top
        simp only [P]
        rw [integral_add_measure h1_int h2_int, integral_smul_measure, integral_smul_measure,
          integral_dirac, integral_dirac]
        simp only [E, smul_eq_mul, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, p,
          ENNReal.toReal_ofReal hinv_pos.le]
        exact one_div_mul_cancel he_pos.ne'
      have hE : ProbabilityTheory.IsEVariable E P := by
        rw [ProbabilityTheory.isEVariable_iff]
        refine ⟨hE_int, Eventually.of_forall fun b ↦ ?_, hE_int_eq.le⟩
        cases b with
        | up d => cases d <;> simp [E, he]
      have hp := hcal (ULift.{u} Bool) P E hE
      have hle := hp.measureReal_le (hrange e he)
      have hsub : ({ULift.up true} : Set (ULift.{u} Bool)) ⊆ {b | f (E b) ≤ f e} := by
        intro b hb
        simp only [Set.mem_singleton_iff] at hb
        subst hb
        simp [E]
      have hpt : P.real {ULift.up true} = 1 / e := by
        have hmeas_pt : MeasurableSet ({ULift.up true} : Set (ULift.{u} Bool)) := trivial
        have hne : ULift.up.{u} false ≠ ULift.up.{u} true := by decide
        rw [measureReal_def]
        simp only [P, p, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
          Measure.dirac_apply' _ hmeas_pt, Set.indicator_singleton, Pi.single_eq_same,
          Pi.single_eq_of_ne hne, Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero,
          ENNReal.toReal_ofReal hinv_pos.le]
      calc 1 / e = P.real {ULift.up true} := hpt.symm
        _ ≤ P.real {b | f (E b) ≤ f e} := measureReal_mono hsub
        _ ≤ f e := hle
  · rintro ⟨hrange, hanti, hdom⟩
    refine ⟨hrange, hanti, fun Ω _ P _ E hE ↦ ?_⟩
    rw [PaperLib.ProbabilityTheory.isPVariable_iff]
    refine ⟨aemeasurable_comp_of_antitoneOn_Ici hE.integrable.aemeasurable hE.ae_nonneg hanti,
      ?_, ?_, ?_⟩
    · filter_upwards [hE.ae_nonneg] with ω hω using (hrange (E ω) hω).1
    · filter_upwards [hE.ae_nonneg] with ω hω using (hrange (E ω) hω).2
    · intro α hα
      have hsub_ae : ({ω | f (E ω) ≤ α} : Set Ω) ≤ᵐ[P] {ω | canonicalEToP (E ω) ≤ α} := by
        filter_upwards [hE.ae_nonneg] with ω hω
        change (ω ∈ {x | f (E x) ≤ α}) → (ω ∈ {x | canonicalEToP (E x) ≤ α})
        intro hfα
        exact (hdom (E ω) hω).trans hfα
      have hmeas_le : P {ω | f (E ω) ≤ α} ≤ P {ω | canonicalEToP (E ω) ≤ α} :=
        measure_mono_ae hsub_ae
      exact hmeas_le.trans ((isPVariable_canonicalEToP_comp hE).measure_le_of_mem_Icc hα)

/-- **Unique admissibility of `canonicalEToP`**: `canonicalEToP` is the pointwise smallest
e-to-p calibrator on `[0, ∞)`; any e-to-p calibrator `f` satisfying `f e ≤ canonicalEToP e` for
all `e ≥ 0` agrees with `canonicalEToP` on `[0, ∞)`. -/
theorem canonicalEToP_unique_admissible.{u} {f : ℝ → ℝ}
    (hf : IsEToPCalibrator.{u} f) (hle : ∀ e ≥ 0, f e ≤ canonicalEToP e) :
    ∀ e ≥ 0, f e = canonicalEToP e := by
  have hdom := (eToP_calibrator_admissibility.{u}.mp hf).2.2
  exact fun e he ↦ le_antisymm (hle e he) (hdom e he)

end EToPCalibrator

/-! ### 5. Wang–Ramdas e-BH FDR control under arbitrary dependence and arbitrary stopping -/

section EBHControl

/-- **Wang–Ramdas e-BH false discovery rate control under arbitrary dependence**: for any finite
family of measurable e-values `E : ι → 𝒳 → ℝ` whose true-null coordinates are `{μ}`-e-variables,
the e-BH procedure at level `α > 0` controls the false discovery rate at
`(#(trueNulls H μ) * α) / #ι ≤ α` without any independence or PRDS assumption. -/
theorem eBH_fdr_control_arbitraryDependence {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {E : ι → 𝒳 → ℝ} (hE_meas : ∀ i, Measurable (E i))
    (hE_null : ∀ i ∈ PaperLib.Statistics.trueNulls H μ, IsEVariable (E i) {μ}) :
    Statistics.fdr H μ (fun x ↦ Statistics.ebhRejectionSet α (fun i ↦ E i x)) ≤
      (#(PaperLib.Statistics.trueNulls H μ) : ℝ) * α / (Fintype.card ι : ℝ) ∧
    (#(PaperLib.Statistics.trueNulls H μ) : ℝ) * α / (Fintype.card ι : ℝ) ≤ α := by
  refine ⟨Statistics.fdr_ebhRejectionSet_le H hα hE_meas
    (fun i hi ↦ isEVariable_singleton_iff.mp (hE_null i hi)), ?_⟩
  by_cases hcard : Fintype.card ι = 0
  · simp [hcard, hα.le]
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    rw [div_le_iff₀ hpos]
    have hle : (#(PaperLib.Statistics.trueNulls H μ) : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Finset.card_le_univ (PaperLib.Statistics.trueNulls H μ)
    nlinarith

/-- Composite-null e-BH FDR control: if each `E i` is a composite-null e-variable for hypothesis
`H i`, then e-BH controls the FDR under every probability measure `μ`. -/
theorem eBH_fdr_control_of_compositeNull {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {E : ι → 𝒳 → ℝ} (hE_meas : ∀ i, Measurable (E i))
    (hE : ∀ i, IsEVariable (E i) (H i)) :
    Statistics.fdr H μ (fun x ↦ Statistics.ebhRejectionSet α (fun i ↦ E i x)) ≤
      (#(PaperLib.Statistics.trueNulls H μ) : ℝ) * α / (Fintype.card ι : ℝ) ∧
    (#(PaperLib.Statistics.trueNulls H μ) : ℝ) * α / (Fintype.card ι : ℝ) ≤ α := by
  refine eBH_fdr_control_arbitraryDependence H hα hE_meas fun i hi ↦ ?_
  rw [isEVariable_singleton_iff]
  exact (hE i).apply ((PaperLib.Statistics.mem_trueNulls_iff H μ i).mp hi)

/-- **Anytime-valid stopped e-BH FDR control**: given a finite family of adapted processes
`E : ι → ℕ → Ω → ℝ` such that each `E i` is a composite-null e-process for `H i`, and arbitrary
(possibly distinct, data-dependent, arbitrarily coupled) stopping times `τ : ι → Ω → WithTop ℕ`,
applying e-BH to the stopped e-values `{τ i ≠ ⊤}.indicator (stoppedValue (E i) (τ i))` controls
the FDR at `(#(trueNulls H μ) * α) / #ι ≤ α` under every probability measure `μ`. -/
theorem eBH_fdr_control_stopped_eProcesses {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (H : ι → Set (Measure Ω)) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {E : ι → ℕ → Ω → ℝ}
    (hE_adp : ∀ i, StronglyAdapted ℱ (E i))
    (hE_proc : ∀ i, IsEProcess (E i) ℱ (H i))
    {τ : ι → Ω → WithTop ℕ} (hτ : ∀ i, IsStoppingTime ℱ (τ i)) :
    let Eτ : ι → Ω → ℝ := fun i ↦ {ω | τ i ω ≠ ⊤}.indicator (stoppedValue (E i) (τ i))
    Statistics.fdr H μ (fun ω ↦ Statistics.ebhRejectionSet α (fun i ↦ Eτ i ω)) ≤
      (#(PaperLib.Statistics.trueNulls H μ) : ℝ) * α / (Fintype.card ι : ℝ) ∧
    (#(PaperLib.Statistics.trueNulls H μ) : ℝ) * α / (Fintype.card ι : ℝ) ≤ α := by
  intro Eτ
  have hEτ_meas : ∀ i, Measurable (Eτ i) := fun i ↦ by
    have hstop : Measurable (stoppedValue (E i) (τ i)) :=
      measurable_stoppedValue_of_countable
        (fun n ↦ (hE_adp i n).measurable.mono (ℱ.le n) le_rfl) (hτ i).measurable'
    exact hstop.indicator (hτ i).measurableSet_eq_top.compl
  have hEτ_evar : ∀ i, IsEVariable (Eτ i) (H i) :=
    fun i ↦ (hE_proc i).isEVariable_stoppedValue_indicator (hτ i)
  exact eBH_fdr_control_of_compositeNull H hα hEτ_meas hEτ_evar

/-- Anytime-valid stopped e-BH FDR control when every stopping time `τ i` is `μ`-almost surely
finite, stated directly on `stoppedValue (E i) (τ i)` without indicator masking. -/
theorem eBH_fdr_control_stopped_eProcesses_of_ae_ne_top {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (H : ι → Set (Measure Ω)) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {E : ι → ℕ → Ω → ℝ}
    (hE_adp : ∀ i, StronglyAdapted ℱ (E i))
    (hE_proc : ∀ i, IsEProcess (E i) ℱ (H i))
    {τ : ι → Ω → WithTop ℕ} (hτ : ∀ i, IsStoppingTime ℱ (τ i))
    (hfin : ∀ i ∈ PaperLib.Statistics.trueNulls H μ, ∀ᵐ ω ∂μ, τ i ω ≠ ⊤) :
    Statistics.fdr H μ (fun ω ↦ Statistics.ebhRejectionSet α (fun i ↦ stoppedValue (E i) (τ i) ω)) ≤
      (#(PaperLib.Statistics.trueNulls H μ) : ℝ) * α / (Fintype.card ι : ℝ) ∧
    (#(PaperLib.Statistics.trueNulls H μ) : ℝ) * α / (Fintype.card ι : ℝ) ≤ α := by
  have hstop_meas : ∀ i, Measurable (stoppedValue (E i) (τ i)) := fun i ↦
    measurable_stoppedValue_of_countable
      (fun n ↦ (hE_adp i n).measurable.mono (ℱ.le n) le_rfl) (hτ i).measurable'
  refine eBH_fdr_control_arbitraryDependence H hα hstop_meas fun i hi ↦ ?_
  rw [isEVariable_singleton_iff]
  exact ((hE_proc i).apply
    ((PaperLib.Statistics.mem_trueNulls_iff H μ i).mp hi)).isEVariable_stoppedValue_of_ae_ne_top
    (hτ i) (hfin i hi)

end EBHControl

/-! ### 6. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  (ENNReal.ofReal (1 / 2)) • Measure.dirac true + (ENNReal.ofReal (1 / 2)) • Measure.dirac false

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  constructor
  simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma integral_fairBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairBoolMeasure = (f true + f false) / 2 := by
  have h1 : Integrable f ((ENNReal.ofReal (1 / 2)) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f ((ENNReal.ofReal (1 / 2)) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  simp only [fairBoolMeasure]
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  ring

private noncomputable def boolCountMeasure : Measure Bool :=
  Measure.dirac true + Measure.dirac false

private lemma integral_boolCountMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂boolCountMeasure = f true + f false := by
  have h1 : Integrable f (Measure.dirac true) := integrable_dirac (by simp)
  have h2 : Integrable f (Measure.dirac false) := integrable_dirac (by simp)
  simp only [boolCountMeasure]
  rw [integral_add_measure h1 h2, integral_dirac, integral_dirac]

private lemma lintegral_boolCountMeasure (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂boolCountMeasure = f true + f false := by
  simp only [boolCountMeasure, lintegral_add_measure, lintegral_dirac]

/-- **Non-vacuity and tightness witness for Ville, composite-null e-processes, and Kelly GRO**:
on `Bool`, there exist probability measures `P₀` and `Q`, a filtration `ℱ`, a nonnegative
supermartingale / e-process `M` achieving equality in Ville's inequality at `α = 1 / 2`, and a
non-constant likelihood-ratio e-variable `E` that is `Q`-GRO over `{P₀}` with strictly positive
`Q`-expected log-growth. -/
private theorem exists_nontrivial_ville_eProcess_gro_witness :
    Nontrivial Bool ∧
      ∃ (P₀ Q : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (M : ℕ → Bool → ℝ) (E : Bool → ℝ),
        IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure Q ∧
        Supermartingale M ℱ P₀ ∧ (∀ n, 0 ≤ᵐ[P₀] M n) ∧
        IsEProcess M ℱ {P₀} ∧
        P₀.real {b | ∃ n : ℕ, 1 / (1 / 2 : ℝ) ≤ M n b} = (1 / 2 : ℝ) * ∫ b, M 0 b ∂P₀ ∧
        E true ≠ E false ∧
        IsEVariable E {P₀} ∧
        ProbabilityTheory.IsGROEVariable E {P₀} Q ∧
        0 < ∫ b, Real.log (E b) ∂Q := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let ℱ₀ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        by_cases hi : i = 0
        · simp [hi]
        · have hj : j ≠ 0 := by omega
          simp [hi, hj]
      le' := fun n ↦ by split_ifs <;> [exact bot_le; exact le_rfl] }
  let M₀ : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then 1 else if b then 2 else 0
  have hM₀_adp : StronglyAdapted ℱ₀ M₀ := by
    intro n
    by_cases hn : n = 0
    · simp only [M₀, hn, ↓reduceIte]
      exact stronglyMeasurable_const
    · have hℱ : ℱ₀ n = ⊤ := ite_eq_right_iff.mpr fun h ↦ (hn h).elim
      have hmeas : Measurable[ℱ₀ n] (M₀ n) := by
        rw [hℱ]
        intro _ _
        trivial
      exact hmeas.stronglyMeasurable
  have hM₀_int : ∀ n, Integrable (M₀ n) fairBoolMeasure := fun n ↦
    Integrable.of_bound ((hM₀_adp n).mono (ℱ₀.le n)).aestronglyMeasurable 2
      (Eventually.of_forall fun b ↦ by
        by_cases hn : n = 0
        · simp [M₀, hn]
        · cases b <;> simp [M₀, hn])
  have hM₀_mart : Martingale M₀ ℱ₀ fairBoolMeasure := by
    rw [hM₀_adp.martingale_iff_setIntegral_eq hM₀_int]
    intro i j hij s hs
    by_cases hi : i = 0
    · subst hi
      have hs' : s = ∅ ∨ s = Set.univ := by
        change MeasurableSet[⊥] s at hs
        exact MeasurableSpace.measurableSet_bot_iff.mp hs
      rcases hs' with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, integral_fairBoolMeasure]
        by_cases hj : j = 0 <;> simp [M₀, hj]
    · have hj : j ≠ 0 := by omega
      have heq : M₀ j = M₀ i := by ext b; simp [M₀, hi, hj]
      rw [heq]
  have hM₀_nn : ∀ n, 0 ≤ᵐ[fairBoolMeasure] M₀ n := fun n ↦
    Eventually.of_forall fun b ↦ by
      by_cases hn : n = 0
      · simp [M₀, hn]
      · cases b <;> simp [M₀, hn]
  have hM₀_tM : ProbabilityTheory.IsTestMartingale M₀ ℱ₀ fairBoolMeasure := by
    rw [ProbabilityTheory.isTestMartingale_iff]
    refine ⟨hM₀_mart, hM₀_nn, ?_⟩
    rw [integral_fairBoolMeasure]
    simp [M₀]
  have hM₀_ep : IsEProcess M₀ ℱ₀ {fairBoolMeasure} := by
    rw [isEProcess_singleton_iff]
    exact hM₀_tM.isEProcess
  have hVille_eq :
      fairBoolMeasure.real {b | ∃ n : ℕ, 1 / (1 / 2 : ℝ) ≤ M₀ n b} =
        (1 / 2 : ℝ) * ∫ b, M₀ 0 b ∂fairBoolMeasure := by
    have hset : {b : Bool | ∃ n : ℕ, 1 / (1 / 2 : ℝ) ≤ M₀ n b} = {true} := by
      ext b
      cases b
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false,
          not_exists, not_le]
        intro n
        by_cases hn : n = 0 <;> simp [M₀, hn]
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
        exact ⟨1, by simp [M₀]⟩
    rw [hset, measureReal_def]
    have h0 : ∫ b, M₀ 0 b ∂fairBoolMeasure = 1 := by
      rw [integral_fairBoolMeasure]
      simp [M₀]
    rw [h0, mul_one]
    have hne : (false : Bool) ≠ true := by decide
    simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator_singleton,
      Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.one_apply, smul_eq_mul, mul_one, mul_zero,
      add_zero, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  let q : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
  let p₀ : Bool → ℝ := fun _ ↦ 1 / 2
  let Q₀ : Measure Bool := boolCountMeasure.withDensity (fun b ↦ ENNReal.ofReal (q b))
  have hP₀_eq : fairBoolMeasure = boolCountMeasure.withDensity (fun b ↦ ENNReal.ofReal (p₀ b)) := by
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_boolCountMeasure]
    simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ hs, smul_eq_mul, p₀]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf]
  have hQ₀_prob : IsProbabilityMeasure Q₀ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_boolCountMeasure]
    simp only [q, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hlog_int : Integrable (fun b ↦ Real.log (q b / p₀ b)) Q₀ :=
    Integrable.of_finite
  have hGRO := likelihoodRatio_isGROEVariable
    (μ := boolCountMeasure) (Q := Q₀) (P₀ := fairBoolMeasure)
    Measurable.of_discrete (Eventually.of_forall fun b ↦ by cases b <;> norm_num [q]) rfl
    Measurable.of_discrete (Eventually.of_forall fun _ ↦ by norm_num [p₀]) hP₀_eq
    (Eventually.of_forall fun _ _ ↦ by norm_num [p₀]) hlog_int
  have hE_ne : (fun b ↦ q b / p₀ b) true ≠ (fun b ↦ q b / p₀ b) false := by
    norm_num [q, p₀]
  have hlog_pos : 0 < ∫ b, Real.log (q b / p₀ b) ∂Q₀ := by
    rw [integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_boolCountMeasure]
    have hsum :
        (ENNReal.ofReal (q true)).toReal • Real.log (q true / p₀ true) +
          (ENNReal.ofReal (q false)).toReal • Real.log (q false / p₀ false) =
          (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) := by
      simp only [q, p₀, ↓reduceIte, Bool.false_eq_true, smul_eq_mul,
        ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 3 / 4 by norm_num),
        ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
      norm_num
    rw [hsum]
    have h1 : (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) =
        (1 / 4 : ℝ) * Real.log (27 / 16) := by
      have h3 : (3 : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ (3 : ℕ)) := by
        rw [Real.log_pow]; norm_num
      have hmul : Real.log ((3 / 2 : ℝ) ^ (3 : ℕ)) + Real.log (1 / 2) = Real.log (27 / 16) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        norm_num
      linarith
    rw [h1]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact ⟨inferInstance, fairBoolMeasure, Q₀, ℱ₀, M₀, fun b ↦ q b / p₀ b,
    inferInstance, hQ₀_prob, hM₀_mart.supermartingale, hM₀_nn, hM₀_ep,
    hVille_eq, hE_ne, hGRO.1, hGRO.2.2.1, hlog_pos⟩

/-- **Non-vacuity and sharpness witness for `IsEToPCalibrator`**: in every universe `u`,
1. `canonicalEToP` is a valid e-to-p calibrator,
2. `e ↦ if e ≤ 0 then 1 else min 1 (2 / e)` is a valid e-to-p calibrator that is strictly
   dominated by `canonicalEToP` on `(1, ∞)`, and
3. `e ↦ if e ≤ 0 then 1 else min 1 (1 / (2 * e))` maps `[0, ∞)` into `[0, 1]` and is antitone on
   `[0, ∞)` yet is NOT an e-to-p calibrator. -/
private theorem exists_nontrivial_eToP_calibrator_witness.{u} :
    IsEToPCalibrator.{u} canonicalEToP ∧
      let fDom : ℝ → ℝ := fun e ↦ if e ≤ 0 then 1 else min 1 (2 / e)
      let fBad : ℝ → ℝ := fun e ↦ if e ≤ 0 then 1 else min 1 (1 / (2 * e))
      IsEToPCalibrator.{u} fDom ∧
        (∀ e ≥ 0, canonicalEToP e ≤ fDom e) ∧
        (∀ e > 1, canonicalEToP e < fDom e) ∧
        (∀ e ≥ 0, fBad e ∈ Set.Icc (0 : ℝ) 1) ∧
        AntitoneOn fBad (Set.Ici 0) ∧
        ¬ IsEToPCalibrator.{u} fBad := by
  refine ⟨isEToPCalibrator_canonicalEToP.{u}, ?_⟩
  intro fDom fBad
  have hfDom_range : ∀ e ≥ 0, fDom e ∈ Set.Icc (0 : ℝ) 1 := fun e _ ↦ by
    by_cases h0 : e ≤ 0
    · simp [fDom, h0]
    · have hpos : 0 < e := not_le.mp h0
      simp only [fDom, h0, ↓reduceIte, Set.mem_Icc]
      exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hfDom_anti : AntitoneOn fDom (Set.Ici 0) := by
    intro a _ b hb hab
    by_cases ha0 : a ≤ 0
    · simp only [fDom, ha0, ↓reduceIte]
      exact (hfDom_range b hb).2
    · have hap : 0 < a := not_le.mp ha0
      have hb0 : ¬ b ≤ 0 := not_le.mpr (hap.trans_le hab)
      simp only [fDom, ha0, hb0, ↓reduceIte]
      exact min_le_min_left 1 (div_le_div_of_nonneg_left (by norm_num) hap hab)
  have hfDom_dom : ∀ e ≥ 0, canonicalEToP e ≤ fDom e := fun e _ ↦ by
    by_cases h0 : e ≤ 0
    · simp [fDom, h0, canonicalEToP_le_one]
    · have hpos : 0 < e := not_le.mp h0
      rw [canonicalEToP_eq_min_inv hpos]
      simp only [fDom, h0, ↓reduceIte]
      exact min_le_min_left 1 (div_le_div_of_nonneg_right (by norm_num) hpos.le)
  have hfDom_strict : ∀ e > 1, canonicalEToP e < fDom e := fun e he ↦ by
    have hpos : 0 < e := zero_lt_one.trans he
    have h0 : ¬ e ≤ 0 := not_le.mpr hpos
    rw [canonicalEToP_of_one_lt he]
    simp only [fDom, h0, ↓reduceIte, lt_min_iff]
    exact ⟨(div_lt_one hpos).mpr he, div_lt_div_of_pos_right (by norm_num) hpos⟩
  have hfBad_range : ∀ e ≥ 0, fBad e ∈ Set.Icc (0 : ℝ) 1 := fun e _ ↦ by
    by_cases h0 : e ≤ 0
    · simp [fBad, h0]
    · have hpos : 0 < e := not_le.mp h0
      simp only [fBad, h0, ↓reduceIte, Set.mem_Icc]
      exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hfBad_anti : AntitoneOn fBad (Set.Ici 0) := by
    intro a _ b hb hab
    by_cases ha0 : a ≤ 0
    · simp only [fBad, ha0, ↓reduceIte]
      exact (hfBad_range b hb).2
    · have hap : 0 < a := not_le.mp ha0
      have hb0 : ¬ b ≤ 0 := not_le.mpr (hap.trans_le hab)
      simp only [fBad, ha0, hb0, ↓reduceIte]
      exact min_le_min_left 1
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have hfBad_not : ¬ IsEToPCalibrator.{u} fBad := by
    intro hcal
    have h1 := (eToP_calibrator_admissibility.{u}.mp hcal).2.2 1 zero_le_one
    have hval : fBad 1 = 1 / 2 := by
      simp [fBad]; norm_num
    rw [canonicalEToP_of_le_one le_rfl, hval] at h1
    linarith
  exact ⟨eToP_calibrator_admissibility.{u}.mpr ⟨hfDom_range, hfDom_anti, hfDom_dom⟩,
    hfDom_dom, hfDom_strict, hfBad_range, hfBad_anti, hfBad_not⟩

/-- **Non-vacuity and sharpness witness for Wang–Ramdas e-BH**: for two identical (perfectly
dependent) non-constant e-values on `Bool` under the fair coin measure `P` with both hypotheses
true null and level `α = 1 / 2`, the e-BH false discovery rate achieves exact equality
`fdr = (#(trueNulls H P) * α) / #ι = 1 / 2`. -/
private theorem exists_nontrivial_eBH_witness :
    ∃ (P : Measure Bool) (H : Fin 2 → Set (Measure Bool)) (E : Fin 2 → Bool → ℝ),
      IsProbabilityMeasure P ∧
      E 0 = E 1 ∧ E 0 true ≠ E 0 false ∧
      (∀ i, Measurable (E i)) ∧
      (∀ i, IsEVariable (E i) (H i)) ∧
      Statistics.fdr H P (fun b ↦ Statistics.ebhRejectionSet (1 / 2) (fun i ↦ E i b)) =
        (#(PaperLib.Statistics.trueNulls H P) : ℝ) * (1 / 2) / (Fintype.card (Fin 2) : ℝ) ∧
      Statistics.fdr H P (fun b ↦ Statistics.ebhRejectionSet (1 / 2) (fun i ↦ E i b)) = 1 / 2 := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let H : Fin 2 → Set (Measure Bool) := fun _ ↦ {fairBoolMeasure}
  let E : Fin 2 → Bool → ℝ := fun _ b ↦ if b then 2 else 0
  have hE_meas : ∀ i, Measurable (E i) := fun _ ↦ Measurable.of_discrete
  have hE_evar : ∀ i, IsEVariable (E i) (H i) := fun _ ↦ by
    simp only [H, isEVariable_singleton_iff, ProbabilityTheory.isEVariable_iff]
    refine ⟨Integrable.of_finite,
      Eventually.of_forall fun b ↦ by cases b <;> norm_num [E], ?_⟩
    rw [integral_fairBoolMeasure]
    norm_num [E]
  have hnulls : PaperLib.Statistics.trueNulls H fairBoolMeasure = Finset.univ := by
    ext i
    simp [PaperLib.Statistics.mem_trueNulls_iff, H]
  have hR_true :
      Statistics.ebhRejectionSet (1 / 2) (fun i ↦ E i true) = Finset.univ := by
    rw [Statistics.ebhRejectionSet_fin_two_eq_univ_iff (by norm_num)]
    norm_num [E]
  have hR_false :
      Statistics.ebhRejectionSet (1 / 2) (fun i ↦ E i false) = ∅ := by
    rw [← Finset.not_nonempty_iff_eq_empty,
      Statistics.ebhRejectionSet_fin_two_nonempty_iff (by norm_num)]
    norm_num [E]
  have hfdr :
      Statistics.fdr H fairBoolMeasure
        (fun b ↦ Statistics.ebhRejectionSet (1 / 2) (fun i ↦ E i b)) = 1 / 2 := by
    rw [Statistics.fdr_def, integral_fairBoolMeasure, hR_true, hR_false]
    simp [Statistics.fdp_def, PaperLib.Statistics.falseDiscoveries_def, hnulls]
  refine ⟨fairBoolMeasure, H, E, inferInstance, rfl, by norm_num [E], hE_meas, hE_evar, ?_, hfdr⟩
  rw [hfdr, hnulls]
  norm_num

end Witnesses

end

end PaperLib.Statistics.Confidence.AnytimeValid
