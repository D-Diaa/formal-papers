module

public import PaperLib.InformationTheory.RateDistortion.EntropyDistortion.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.IdentDistrib
import TauCeti.Probability.ConditionalProbability

/-!
# Fiber Conditioning, Pythagorean Decomposition, and Weak Duality

Measure-theoretic and Hilbert-space foundations for one-shot entropy-distortion theory:

1. **Countable-fiber conditional expectation**: for any measurable map $g : \Omega \to \beta$ into
   a countable measurable space $\beta$ with measurable singletons and any Bochner-integrable
   random variable $X : \Omega \to \mathcal{M}$, the conditional expectation
   $\mathbb{E}_P[X \mid \sigma(g)]$ agrees $P$-almost everywhere with the fiberwise conditional
   mean $\omega \mapsto \int x \, dP(\cdot \mid g^{-1}(\{g(\omega)\}))$
   (`PaperLib.MeasureTheory.condExp_comap_countable_ae_eq`).
2. **Hilbert-space Pythagorean decomposition**: when $\mathcal{M}$ is a real Hilbert space and
   $X \in L^2(P; \mathcal{M})$, the fiber-mean energy series
   $\sum_{i \in \mathbb{N}} P(f(X) = i) \|\mathbb{E}_P[X \mid f(X) = i]\|^2$ is summable
   (`PaperLib.InformationTheory.summable_fiber_prob_mul_norm_condExp_sq`), and encoder distortion
   decomposes both as
   $D(X, f) = \mathbb{E}_P[\|X\|^2] - \sum_{i \in \mathbb{N}} P(f(X) = i)
   \|\mathbb{E}_P[X \mid f(X) = i]\|^2$
   (`PaperLib.InformationTheory.encoderDistortion_eq_sub_tsum_fiber`)
   and as the probability-weighted sum of within-fiber conditional variances
   (`PaperLib.InformationTheory.encoderDistortion_eq_tsum_fiber`).
3. **Law invariance**: whenever $X : \Omega_1 \to \mathcal{M}$ and $Y : \Omega_2 \to \mathcal{M}$
   have identical pushforward laws $P \circ X^{-1} = Q \circ Y^{-1}$ on a Banach space
   $\mathcal{M}$, encoder entropy, encoder distortion, and the one-shot entropy-distortion
   function coincide (`PaperLib.InformationTheory.encoderEntropy_eq_of_map_eq`,
   `PaperLib.InformationTheory.encoderDistortion_eq_of_map_eq`,
   `PaperLib.InformationTheory.entropyDistortion_eq_of_map_eq`,
   `PaperLib.InformationTheory.entropyDistortionReal_eq_of_map_eq`).
4. **Lagrangian weak-duality lower bound**: any cellwise distortion-versus-probability profile
   $d : (0, 1] \to [0, \infty)$ yields a variational lower bound on $H_D(X)$ and
   $H_{D,\mathbb{R}}(X)$ via scalar minimization over $t \in (0, 1]$
   (`PaperLib.InformationTheory.bddBelow_lagrangian_Ioc`,
   `PaperLib.InformationTheory.entropyDistortion_weak_duality_of_bound`,
   `PaperLib.InformationTheory.entropyDistortionReal_weak_duality_of_bound`).

## Main results

- `PaperLib.MeasureTheory.condExp_comap_countable_ae_eq`.
- `PaperLib.InformationTheory.summable_fiber_prob_mul_norm_condExp_sq`,
  `PaperLib.InformationTheory.encoderDistortion_eq_sub_tsum_fiber`,
  `PaperLib.InformationTheory.encoderDistortion_eq_tsum_fiber`,
  `PaperLib.InformationTheory.encoderDistortion_le_integral_norm_sq`.
- `PaperLib.InformationTheory.encoderEntropy_eq_of_map_eq`,
  `PaperLib.InformationTheory.encoderEntropyReal_eq_of_map_eq`,
  `PaperLib.InformationTheory.encoderDistortion_eq_of_map_eq`,
  `PaperLib.InformationTheory.entropyDistortion_eq_of_map_eq`,
  `PaperLib.InformationTheory.entropyDistortionReal_eq_of_map_eq`.
- `PaperLib.InformationTheory.bddBelow_lagrangian_Ioc`,
  `PaperLib.InformationTheory.entropyDistortion_weak_duality_of_bound`,
  `PaperLib.InformationTheory.entropyDistortionReal_weak_duality_of_bound`,
  `PaperLib.InformationTheory.entropyDistortionReal_sup_dual_le`.

## References

- Edward C. Posner and Eugene R. Rodemich, *Epsilon Entropy and Data Compression*,
  Ann. Math. Statist. **42** (1971), 2079–2125, DOI: `10.1214/aoms/1177693077`.
- Allen Gersho and Robert M. Gray, *Vector Quantization and Signal Compression*,
  Kluwer Academic Publishers, Boston, 1992, ISBN: `978-0-7923-9181-4`.
- Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, 2006, DOI: `10.1002/047174882x`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.MeasureTheory

private lemma stronglyMeasurable_of_countable {β 𝓜 : Type*} [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] [TopologicalSpace 𝓜] (φ : β → 𝓜) :
    StronglyMeasurable φ :=
  (stronglyMeasurable_uncurry_of_countable (ι := β) (α := Unit) (β := 𝓜)
    (u := fun b _ ↦ φ b) fun _ ↦ stronglyMeasurable_const).comp_measurable
    (measurable_id.prodMk (measurable_const (a := ())))

private lemma cond_eq_zero_of_measure_zero' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {s : Set Ω} (hs : P s = 0) : P[|s] = 0 := by
  rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hs, smul_zero]

private lemma ae_mem_cond_of_measurableSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∀ᵐ ω ∂(P[|s]), ω ∈ s := by
  rw [ae_iff]
  change P[|s] sᶜ = 0
  rw [ProbabilityTheory.cond_apply hs, Set.inter_compl_self, measure_empty, mul_zero]

/-- For a measurable map `g : Ω → β` into a countable space with measurable singletons and a
Bochner-integrable `X : Ω → 𝓜`, the conditional expectation `P[X | comap g]` agrees `P`-almost
everywhere with the fiberwise conditional expectation `ω ↦ ∫ x, X x ∂(P[|g ⁻¹' {g ω}])`. -/
theorem condExp_comap_countable_ae_eq {Ω β 𝓜 : Type*} [MeasurableSpace Ω] [Countable β]
    [MeasurableSpace β] [MeasurableSingletonClass β] [NormedAddCommGroup 𝓜]
    [NormedSpace ℝ 𝓜] [CompleteSpace 𝓜] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : Ω → β} (hg : Measurable g) {X : Ω → 𝓜} (hX : Integrable X P) :
    P[X | MeasurableSpace.comap g inferInstance] =ᵐ[P] fun ω ↦ ∫ x, X x ∂(P[|g ⁻¹' {g ω}]) := by
  classical
  let A : β → Set Ω := fun b ↦ g ⁻¹' {b}
  have hA : ∀ b, MeasurableSet (A b) := fun b ↦ hg (measurableSet_singleton b)
  let φ : β → 𝓜 := fun b ↦ ∫ x, X x ∂(P[|A b])
  let Y : Ω → 𝓜 := fun ω ↦ φ (g ω)
  let ν : β → Measure Ω := fun b ↦ P (A b) • P[|A b]
  have hsum : Measure.sum ν = P :=
    ProbabilityTheory.sum_meas_smul_cond_fiber_of_countable hg P
  have hY_sm : StronglyMeasurable[MeasurableSpace.comap g inferInstance] Y :=
    (stronglyMeasurable_of_countable φ).comp_measurable (Measurable.of_comap_le le_rfl)
  have hY_ae_fiber : ∀ b, Y =ᵐ[P[|A b]] fun _ ↦ φ b := by
    intro b
    by_cases hPb : P (A b) = 0
    · rw [cond_eq_zero_of_measure_zero' P hPb, Filter.EventuallyEq, ae_zero]
      exact Filter.eventually_bot
    · filter_upwards [ae_mem_cond_of_measurableSet P (hA b)] with ω hω
      have hgb : g ω = b := Set.mem_singleton_iff.mp hω
      simp [Y, hgb]
  have hY_int : Integrable Y P := by
    rw [← hsum]
    refine integrable_sum_measure (fun b ↦ ?_) ?_
    · by_cases hPb : P (A b) = 0
      · simp [ν, hPb]
      · exact ((integrable_const (φ b)).congr (hY_ae_fiber b).symm).smul_measure
          (measure_ne_top P (A b))
    · refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun b ↦ ?_) (hsum ▸ hX).summable_integral
      by_cases hPb : P (A b) = 0
      · simp [ν, hPb]
      · have hprob : IsProbabilityMeasure (P[|A b]) :=
          ProbabilityTheory.cond_isProbabilityMeasure hPb
        have hY_norm : ∫ ω, ‖Y ω‖ ∂(P[|A b]) = ‖φ b‖ := by
          rw [integral_congr_ae ((hY_ae_fiber b).mono fun _ h ↦ congrArg norm h),
            integral_const, probReal_univ, one_smul]
        simp only [ν, integral_smul_measure, smul_eq_mul, hY_norm]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm X) ENNReal.toReal_nonneg
  have h_setInt : ∀ s : Set Ω, MeasurableSet[MeasurableSpace.comap g inferInstance] s →
      ∫ ω in s, Y ω ∂P = ∫ ω in s, X ω ∂P := by
    intro s hs
    obtain ⟨S, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have hsΩ : MeasurableSet (g ⁻¹' S) := hg.comap_le _ hs
    rw [← integral_indicator hsΩ, ← integral_indicator hsΩ, ← hsum,
      integral_sum_measure (hsum.symm ▸ hY_int.indicator hsΩ),
      integral_sum_measure (hsum.symm ▸ hX.indicator hsΩ)]
    refine tsum_congr fun b ↦ ?_
    by_cases hPb : P (A b) = 0
    · simp [ν, hPb]
    · have hprob : IsProbabilityMeasure (P[|A b]) :=
        ProbabilityTheory.cond_isProbabilityMeasure hPb
      simp only [ν, integral_smul_measure]
      congr 1
      by_cases hbS : b ∈ S
      · have hY_ind : (g ⁻¹' S).indicator Y =ᵐ[P[|A b]] fun _ ↦ φ b := by
          filter_upwards [ae_mem_cond_of_measurableSet P (hA b)] with ω hω
          have hgb : g ω = b := Set.mem_singleton_iff.mp hω
          rw [Set.indicator_of_mem (by simp [hgb, hbS])]
          simp [Y, hgb]
        have hX_ind : (g ⁻¹' S).indicator X =ᵐ[P[|A b]] X := by
          filter_upwards [ae_mem_cond_of_measurableSet P (hA b)] with ω hω
          have hgb : g ω = b := Set.mem_singleton_iff.mp hω
          exact Set.indicator_of_mem (by simp [hgb, hbS]) X
        rw [integral_congr_ae hY_ind, integral_congr_ae hX_ind, integral_const,
          probReal_univ, one_smul]
      · have hY_ind : (g ⁻¹' S).indicator Y =ᵐ[P[|A b]] 0 := by
          filter_upwards [ae_mem_cond_of_measurableSet P (hA b)] with ω hω
          have hgb : g ω = b := Set.mem_singleton_iff.mp hω
          exact Set.indicator_of_notMem (by simp [hgb, hbS]) Y
        have hX_ind : (g ⁻¹' S).indicator X =ᵐ[P[|A b]] 0 := by
          filter_upwards [ae_mem_cond_of_measurableSet P (hA b)] with ω hω
          have hgb : g ω = b := Set.mem_singleton_iff.mp hω
          exact Set.indicator_of_notMem (by simp [hgb, hbS]) X
        rw [integral_congr_ae hY_ind, integral_congr_ae hX_ind]
  exact (ae_eq_condExp_of_forall_setIntegral_eq hg.comap_le hX
    (fun s _ _ ↦ hY_int.integrableOn) (fun s hs _ ↦ h_setInt s hs)
    hY_sm.aestronglyMeasurable).symm

end PaperLib.MeasureTheory

namespace PaperLib.InformationTheory

/-! ### Hilbert-space Pythagorean decomposition -/

section Pythagorean

private lemma integral_norm_norm_sq {Ω 𝓜 : Type*} [MeasurableSpace Ω] [NormedAddCommGroup 𝓜]
    (X : Ω → 𝓜) (Q : Measure Ω) :
    ∫ ω, ‖‖X ω‖ ^ 2‖ ∂Q = ∫ ω, ‖X ω‖ ^ 2 ∂Q :=
  integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))

private lemma memLp_two_cond {Ω 𝓜 : Type*} [MeasurableSpace Ω] [NormedAddCommGroup 𝓜]
    {P : Measure Ω} {X : Ω → 𝓜} (hX2 : MemLp X 2 P) {s : Set Ω} (hs : P s ≠ 0) :
    MemLp X 2 (P[|s]) :=
  (hX2.restrict s).smul_measure (ENNReal.inv_ne_top.mpr hs)

private lemma integral_norm_sub_integral_sq {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup 𝓜] [InnerProductSpace ℝ 𝓜] [CompleteSpace 𝓜]
    (Q : Measure Ω) [IsProbabilityMeasure Q] {X : Ω → 𝓜} (hX2 : MemLp X 2 Q) :
    ∫ ω, ‖X ω - ∫ x, X x ∂Q‖ ^ 2 ∂Q = (∫ ω, ‖X ω‖ ^ 2 ∂Q) - ‖∫ x, X x ∂Q‖ ^ 2 := by
  have hX_int : Integrable X Q := memLp_one_iff_integrable.mp (hX2.mono_exponent one_le_two)
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) Q :=
    (memLp_two_iff_integrable_sq_norm hX2.aestronglyMeasurable).mp hX2
  set μ : 𝓜 := ∫ x, X x ∂Q
  have h_in : Integrable (fun ω ↦ 2 * inner ℝ μ (X ω)) Q :=
    (hX_int.const_inner μ).const_mul 2
  have h1 : Integrable (fun ω ↦ ‖X ω‖ ^ 2 - 2 * inner ℝ μ (X ω)) Q := hX_sq.sub h_in
  have h_const_int : Integrable (fun _ : Ω ↦ ‖μ‖ ^ 2) Q := integrable_const (‖μ‖ ^ 2)
  calc ∫ ω, ‖X ω - μ‖ ^ 2 ∂Q
      = ∫ ω, (‖X ω‖ ^ 2 - 2 * inner ℝ μ (X ω) + ‖μ‖ ^ 2) ∂Q := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [norm_sub_sq_real, real_inner_comm]
    _ = (∫ ω, ‖X ω‖ ^ 2 ∂Q) - 2 * (∫ ω, inner ℝ μ (X ω) ∂Q) + ∫ _ : Ω, ‖μ‖ ^ 2 ∂Q := by
        rw [integral_add (f := fun ω ↦ ‖X ω‖ ^ 2 - 2 * inner ℝ μ (X ω))
            (g := fun _ ↦ ‖μ‖ ^ 2) h1 h_const_int,
          integral_sub (f := fun ω ↦ ‖X ω‖ ^ 2) (g := fun ω ↦ 2 * inner ℝ μ (X ω)) hX_sq h_in,
          integral_const_mul]
    _ = (∫ ω, ‖X ω‖ ^ 2 ∂Q) - 2 * inner ℝ μ μ + ‖μ‖ ^ 2 := by
        rw [integral_inner hX_int μ, integral_const, probReal_univ, one_smul]
    _ = (∫ ω, ‖X ω‖ ^ 2 ∂Q) - ‖μ‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq]
        ring

private lemma norm_integral_sq_le_integral_norm_sq {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup 𝓜] [InnerProductSpace ℝ 𝓜] [CompleteSpace 𝓜]
    (Q : Measure Ω) [IsProbabilityMeasure Q] {X : Ω → 𝓜} (hX2 : MemLp X 2 Q) :
    ‖∫ x, X x ∂Q‖ ^ 2 ≤ ∫ ω, ‖X ω‖ ^ 2 ∂Q := by
  have h0 : 0 ≤ ∫ ω, ‖X ω - ∫ x, X x ∂Q‖ ^ 2 ∂Q := integral_nonneg fun _ ↦ sq_nonneg _
  linarith [integral_norm_sub_integral_sq Q hX2]

/-- In a real Hilbert space, the fiber-probability-weighted squared norm of the conditional
expectation `P.real ((f ∘ X) ⁻¹' {i}) * ‖∫ ω, X ω ∂(P[|(f ∘ X) ⁻¹' {i}])‖ ^ 2` is summable over
`i : ℕ` whenever `X ∈ L²(P)`. -/
theorem summable_fiber_prob_mul_norm_condExp_sq {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup 𝓜] [InnerProductSpace ℝ 𝓜] [CompleteSpace 𝓜] [MeasurableSpace 𝓜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝓜} (hX : Measurable X)
    (hX2 : MemLp X 2 P) {f : 𝓜 → ℕ} (hf : Measurable f) :
    Summable (fun i : ℕ ↦ P.real ((f ∘ X) ⁻¹' {i}) * ‖∫ ω, X ω ∂(P[|(f ∘ X) ⁻¹' {i}])‖ ^ 2) := by
  let g : Ω → ℕ := f ∘ X
  have hg : Measurable g := hf.comp hX
  let A : ℕ → Set Ω := fun i ↦ g ⁻¹' {i}
  let ν : ℕ → Measure Ω := fun i ↦ P (A i) • P[|A i]
  have hsum : Measure.sum ν = P :=
    ProbabilityTheory.sum_meas_smul_cond_fiber_of_countable hg P
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hX2.aestronglyMeasurable).mp hX2
  have hsum_sq : Summable (fun i ↦ ∫ ω, ‖X ω‖ ^ 2 ∂(ν i)) :=
    (hsum ▸ hX_sq).summable_integral.congr fun i ↦ integral_norm_norm_sq X (ν i)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
    (fun i ↦ ?_) hsum_sq
  by_cases hPi : P (A i) = 0
  · simp [A, g, ν, measureReal_def, hPi]
  · have hprob : IsProbabilityMeasure (P[|A i]) := ProbabilityTheory.cond_isProbabilityMeasure hPi
    simp only [A, g, ν, integral_smul_measure, smul_eq_mul, ← measureReal_def]
    exact mul_le_mul_of_nonneg_left
      (norm_integral_sq_le_integral_norm_sq (P[|A i]) (memLp_two_cond hX2 hPi)) measureReal_nonneg

/-- Pythagorean decomposition of encoder distortion in a real Hilbert space:
`encoderDistortion X P f = (∫ ω, ‖X ω‖ ^ 2 ∂P) - ∑' i, P.real ((f ∘ X) ⁻¹' {i}) * ‖μ_i‖ ^ 2`. -/
theorem encoderDistortion_eq_sub_tsum_fiber {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup 𝓜] [InnerProductSpace ℝ 𝓜] [CompleteSpace 𝓜] [MeasurableSpace 𝓜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝓜} (hX : Measurable X)
    (hX2 : MemLp X 2 P) {f : 𝓜 → ℕ} (hf : Measurable f) :
    encoderDistortion X P f =
      (∫ ω, ‖X ω‖ ^ 2 ∂P) -
        ∑' i : ℕ, P.real ((f ∘ X) ⁻¹' {i}) * ‖∫ ω, X ω ∂(P[|(f ∘ X) ⁻¹' {i}])‖ ^ 2 := by
  let g : Ω → ℕ := f ∘ X
  have hg : Measurable g := hf.comp hX
  let A : ℕ → Set Ω := fun i ↦ g ⁻¹' {i}
  let μ : ℕ → 𝓜 := fun i ↦ ∫ ω, X ω ∂(P[|A i])
  let Y : Ω → 𝓜 := fun ω ↦ μ (g ω)
  let ν : ℕ → Measure Ω := fun i ↦ P (A i) • P[|A i]
  have hsum : Measure.sum ν = P :=
    ProbabilityTheory.sum_meas_smul_cond_fiber_of_countable hg P
  have hX_int : Integrable X P := memLp_one_iff_integrable.mp (hX2.mono_exponent one_le_two)
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hX2.aestronglyMeasurable).mp hX2
  have hsum_sq : Summable (fun i ↦ ∫ ω, ‖X ω‖ ^ 2 ∂(ν i)) :=
    (hsum ▸ hX_sq).summable_integral.congr fun i ↦ integral_norm_norm_sq X (ν i)
  have hY_ae : ∀ i, Y =ᵐ[P[|A i]] fun _ ↦ μ i := by
    intro i
    by_cases hPi : P (A i) = 0
    · rw [PaperLib.MeasureTheory.cond_eq_zero_of_measure_zero' P hPi, Filter.EventuallyEq, ae_zero]
      exact Filter.eventually_bot
    · filter_upwards
        [PaperLib.MeasureTheory.ae_mem_cond_of_measurableSet P (hg (measurableSet_singleton i))]
        with ω hω
      have hgi : g ω = i := Set.mem_singleton_iff.mp hω
      simp [Y, hgi]
  have hfib : ∀ i,
      ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂(ν i) =
        (∫ ω, ‖X ω‖ ^ 2 ∂(ν i)) - P.real (A i) * ‖μ i‖ ^ 2 := by
    intro i
    by_cases hPi : P (A i) = 0
    · simp [ν, measureReal_def, hPi]
    · have hprob : IsProbabilityMeasure (P[|A i]) :=
        ProbabilityTheory.cond_isProbabilityMeasure hPi
      have h_congr : ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂(P[|A i]) = ∫ ω, ‖X ω - μ i‖ ^ 2 ∂(P[|A i]) :=
        integral_congr_ae ((hY_ae i).mono fun ω hω ↦ by simp [hω])
      simp only [ν, integral_smul_measure, smul_eq_mul, ← measureReal_def, h_congr]
      rw [integral_norm_sub_integral_sq (P[|A i]) (memLp_two_cond hX2 hPi)]
      ring
  have hdiff_int : Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) P := by
    rw [← hsum]
    refine integrable_sum_measure (fun i ↦ ?_) ?_
    · by_cases hPi : P (A i) = 0
      · simp [ν, hPi]
      · have h_sub : MemLp (fun ω ↦ X ω - μ i) 2 (P[|A i]) :=
          (memLp_two_cond hX2 hPi).sub (memLp_const (μ i))
        have h_sq : Integrable (fun ω ↦ ‖X ω - μ i‖ ^ 2) (P[|A i]) :=
          (memLp_two_iff_integrable_sq_norm h_sub.aestronglyMeasurable).mp h_sub
        exact (h_sq.congr ((hY_ae i).mono fun ω hω ↦ by simp [hω])).smul_measure
          (measure_ne_top P (A i))
    · refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun i ↦ ?_) hsum_sq
      have h_nn : ∫ ω, ‖‖X ω - Y ω‖ ^ 2‖ ∂(ν i) = ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂(ν i) :=
        integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
      rw [h_nn, hfib i]
      exact sub_le_self _ (mul_nonneg measureReal_nonneg (sq_nonneg _))
  have hce := PaperLib.MeasureTheory.condExp_comap_countable_ae_eq P hg hX_int
  have hdist : encoderDistortion X P f = ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P := by
    rw [encoderDistortion_def]
    refine integral_congr_ae (hce.mono fun ω hω ↦ ?_)
    dsimp only [Y, g]
    rw [hω]
  have h_int_diff : ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P = ∑' i, ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂(ν i) := by
    conv_lhs => rw [← hsum]
    exact integral_sum_measure (hsum ▸ hdiff_int)
  have h_int_sq : ∫ ω, ‖X ω‖ ^ 2 ∂P = ∑' i, ∫ ω, ‖X ω‖ ^ 2 ∂(ν i) := by
    conv_lhs => rw [← hsum]
    exact integral_sum_measure (hsum ▸ hX_sq)
  rw [hdist, h_int_diff, h_int_sq]
  simp_rw [hfib]
  exact hsum_sq.tsum_sub (summable_fiber_prob_mul_norm_condExp_sq P hX hX2 hf)

/-- Within-fiber conditional-variance expansion of encoder distortion in a real Hilbert space:
`encoderDistortion X P f` equals
`∑' i, P.real ((f ∘ X) ⁻¹' {i}) * ∫ ω, ‖X ω - μ_i‖ ^ 2 ∂(P[|(f ∘ X) ⁻¹' {i}])`. -/
theorem encoderDistortion_eq_tsum_fiber {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup 𝓜] [InnerProductSpace ℝ 𝓜] [CompleteSpace 𝓜] [MeasurableSpace 𝓜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝓜} (hX : Measurable X)
    (hX2 : MemLp X 2 P) {f : 𝓜 → ℕ} (hf : Measurable f) :
    encoderDistortion X P f =
      ∑' i : ℕ, P.real ((f ∘ X) ⁻¹' {i}) *
        ∫ ω, ‖X ω - ∫ x, X x ∂(P[|(f ∘ X) ⁻¹' {i}])‖ ^ 2 ∂(P[|(f ∘ X) ⁻¹' {i}]) := by
  let g : Ω → ℕ := f ∘ X
  have hg : Measurable g := hf.comp hX
  let A : ℕ → Set Ω := fun i ↦ g ⁻¹' {i}
  let ν : ℕ → Measure Ω := fun i ↦ P (A i) • P[|A i]
  have hsum : Measure.sum ν = P :=
    ProbabilityTheory.sum_meas_smul_cond_fiber_of_countable hg P
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hX2.aestronglyMeasurable).mp hX2
  have hsum_sq : Summable (fun i ↦ ∫ ω, ‖X ω‖ ^ 2 ∂(ν i)) :=
    (hsum ▸ hX_sq).summable_integral.congr fun i ↦ integral_norm_norm_sq X (ν i)
  have h_int_sq : ∫ ω, ‖X ω‖ ^ 2 ∂P = ∑' i, ∫ ω, ‖X ω‖ ^ 2 ∂(ν i) := by
    conv_lhs => rw [← hsum]
    exact integral_sum_measure (hsum ▸ hX_sq)
  rw [encoderDistortion_eq_sub_tsum_fiber P hX hX2 hf, h_int_sq,
    ← hsum_sq.tsum_sub (summable_fiber_prob_mul_norm_condExp_sq P hX hX2 hf)]
  refine tsum_congr fun i ↦ ?_
  by_cases hPi : P (A i) = 0
  · simp [A, g, ν, measureReal_def, hPi]
  · have hprob : IsProbabilityMeasure (P[|A i]) := ProbabilityTheory.cond_isProbabilityMeasure hPi
    simp only [A, g, ν, integral_smul_measure, smul_eq_mul, ← measureReal_def,
      integral_norm_sub_integral_sq (P[|A i]) (memLp_two_cond hX2 hPi)]
    ring

/-- Encoder distortion is bounded above by the second moment `∫ ω, ‖X ω‖ ^ 2 ∂P`. -/
theorem encoderDistortion_le_integral_norm_sq {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup 𝓜] [InnerProductSpace ℝ 𝓜] [CompleteSpace 𝓜] [MeasurableSpace 𝓜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝓜} (hX : Measurable X)
    (hX2 : MemLp X 2 P) {f : 𝓜 → ℕ} (hf : Measurable f) :
    encoderDistortion X P f ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  rw [encoderDistortion_eq_sub_tsum_fiber P hX hX2 hf]
  exact sub_le_self _ (tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))

end Pythagorean

/-! ### Law invariance under pushforward equality -/

section LawInvariance

private lemma stronglyMeasurable_of_isSeparable {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    [TopologicalSpace 𝓜] [TopologicalSpace.PseudoMetrizableSpace 𝓜] [MeasurableSpace 𝓜]
    [OpensMeasurableSpace 𝓜] {f : Ω → 𝓜} (hf : Measurable f) {S : Set 𝓜}
    (hS_sep : TopologicalSpace.IsSeparable S) (hfS : ∀ ω, f ω ∈ S) : StronglyMeasurable f := by
  have h2 : SecondCountableTopology S := hS_sep.secondCountableTopology
  let fS : Ω → S := fun ω ↦ ⟨f ω, hfS ω⟩
  have hfS_meas : Measurable fS := hf.subtype_mk
  exact continuous_subtype_val.comp_stronglyMeasurable hfS_meas.stronglyMeasurable

private lemma aestronglyMeasurable_of_map_eq {Ω₁ Ω₂ 𝓜 : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [NormedAddCommGroup 𝓜] [MeasurableSpace 𝓜] [OpensMeasurableSpace 𝓜]
    {P : Measure Ω₁} [IsProbabilityMeasure P] {Q : Measure Ω₂}
    {X : Ω₁ → 𝓜} (hX : Measurable X) {Y : Ω₂ → 𝓜} (hY : Measurable Y)
    (hX_sm : AEStronglyMeasurable X P) (hmap : P.map X = Q.map Y) :
    AEStronglyMeasurable Y Q := by
  classical
  let X' : Ω₁ → 𝓜 := hX_sm.mk X
  have hX'_sm : StronglyMeasurable X' := hX_sm.stronglyMeasurable_mk
  have hXX' : X =ᵐ[P] X' := hX_sm.ae_eq_mk
  let S : Set 𝓜 := closure (Set.range X')
  have hS_meas : MeasurableSet S := isClosed_closure.measurableSet
  have hS_sep : TopologicalSpace.IsSeparable S := hX'_sm.isSeparable_range.closure
  have hP_null : P (X ⁻¹' Sᶜ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hXX'] with ω hω
    simp [S, hω, subset_closure (Set.mem_range_self ω)]
  have hQ_null : Q (Y ⁻¹' Sᶜ) = 0 := by
    rw [← Measure.map_apply hY hS_meas.compl, ← hmap, Measure.map_apply hX hS_meas.compl, hP_null]
  have hΩ₁_ne : Nonempty Ω₁ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : P Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty Set.univ]
    exact one_ne_zero (measure_univ.symm.trans this)
  obtain ⟨ω₁⟩ := hΩ₁_ne
  let Y' : Ω₂ → 𝓜 := fun ω ↦ if Y ω ∈ S then Y ω else X' ω₁
  have hY'_meas : Measurable Y' := Measurable.ite (hY hS_meas) hY measurable_const
  have hY'_mem : ∀ ω, Y' ω ∈ S := by
    intro ω
    dsimp only [Y']
    split_ifs with hωS
    · exact hωS
    · exact subset_closure (Set.mem_range_self ω₁)
  refine ⟨Y', stronglyMeasurable_of_isSeparable hY'_meas hS_sep hY'_mem, ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hQ_null
  rw [Set.mem_ofPred_eq] at hω
  simp only [Set.mem_preimage, Set.mem_compl_iff]
  intro hωS
  exact hω (by simp [Y', hωS])

private lemma memLp_two_of_map_eq {Ω₁ Ω₂ 𝓜 : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup 𝓜] [MeasurableSpace 𝓜] [OpensMeasurableSpace 𝓜]
    {P : Measure Ω₁} [IsProbabilityMeasure P] {Q : Measure Ω₂}
    {X : Ω₁ → 𝓜} (hX : Measurable X) {Y : Ω₂ → 𝓜} (hY : Measurable Y)
    (hX2 : MemLp X 2 P) (hmap : P.map X = Q.map Y) :
    MemLp Y 2 Q := by
  have hY_sm : AEStronglyMeasurable Y Q :=
    aestronglyMeasurable_of_map_eq hX hY hX2.aestronglyMeasurable hmap
  rw [MemLp, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hY_sm,
    eLpNorm'_eq_lintegral_eNorm]
  have h_enorm : Measurable (fun x : 𝓜 ↦ ‖x‖ₑ ^ (2 : ℝ≥0∞).toReal) :=
    continuous_eNorm.measurable.pow_const _
  have h_lint :
      ∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂Q = ∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂P := by
    rw [← lintegral_map h_enorm hY, ← hmap, lintegral_map h_enorm hX]
  rw [h_lint, ← eLpNorm'_eq_lintegral_eNorm,
    ← eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hX2.aestronglyMeasurable]
  exact hX2

private lemma integral_eq_of_map_eq {Ω₁ Ω₂ 𝓜 : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup 𝓜] [NormedSpace ℝ 𝓜] [CompleteSpace 𝓜]
    [MeasurableSpace 𝓜] [OpensMeasurableSpace 𝓜]
    {P : Measure Ω₁} {Q : Measure Ω₂}
    {X : Ω₁ → 𝓜} (hX : Measurable X) {Y : Ω₂ → 𝓜} (hY : Measurable Y)
    (hX_int : Integrable X P) (hY_int : Integrable Y Q) (hmap : P.map X = Q.map Y) :
    ∫ ω, X ω ∂P = ∫ ω, Y ω ∂Q := by
  obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector'' ℝ ((∫ ω, X ω ∂P) - (∫ ω, Y ω ∂Q))
  have h_dual : ℓ (∫ ω, X ω ∂P) = ℓ (∫ ω, Y ω ∂Q) := by
    rw [← ℓ.integral_comp_comm hX_int, ← ℓ.integral_comp_comm hY_int]
    have hℓ_meas : Measurable (ℓ : 𝓜 → ℝ) := ℓ.continuous.measurable
    have hId : ProbabilityTheory.IdentDistrib (ℓ ∘ X) (ℓ ∘ Y) P Q :=
      ⟨(hℓ_meas.comp hX).aemeasurable, (hℓ_meas.comp hY).aemeasurable, by
        rw [← Measure.map_map hℓ_meas hX, hmap, Measure.map_map hℓ_meas hY]⟩
    exact hId.integral_eq
  rw [map_sub, h_dual, sub_self] at hℓ
  exact sub_eq_zero.mp (norm_eq_zero.mp hℓ.symm)

/-- Extended encoder Shannon entropy is invariant under equality of pushforward distributions. -/
theorem encoderEntropy_eq_of_map_eq {Ω₁ Ω₂ 𝓜 : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace 𝓜] {X : Ω₁ → 𝓜} (hX : Measurable X)
    {Y : Ω₂ → 𝓜} (hY : Measurable Y) {P : Measure Ω₁} {Q : Measure Ω₂}
    (hmap : P.map X = Q.map Y) {f : 𝓜 → ℕ} (hf : Measurable f) :
    encoderEntropy X P f = encoderEntropy Y Q f := by
  rw [encoderEntropy_def, encoderEntropy_def, ← Measure.map_map hf hX, hmap,
    Measure.map_map hf hY]

/-- Real-valued encoder Shannon entropy is invariant under equality of pushforward
distributions. -/
theorem encoderEntropyReal_eq_of_map_eq {Ω₁ Ω₂ 𝓜 : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace 𝓜] {X : Ω₁ → 𝓜} (hX : Measurable X)
    {Y : Ω₂ → 𝓜} (hY : Measurable Y) {P : Measure Ω₁} {Q : Measure Ω₂}
    (hmap : P.map X = Q.map Y) {f : 𝓜 → ℕ} (hf : Measurable f) :
    encoderEntropyReal X P f = encoderEntropyReal Y Q f := by
  rw [encoderEntropyReal_def, encoderEntropyReal_def,
    encoderEntropy_eq_of_map_eq hX hY hmap hf]

/-- Squared-error encoder distortion is invariant under equality of pushforward distributions. -/
theorem encoderDistortion_eq_of_map_eq {Ω₁ Ω₂ 𝓜 : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [NormedAddCommGroup 𝓜] [NormedSpace ℝ 𝓜] [CompleteSpace 𝓜]
    [MeasurableSpace 𝓜] [OpensMeasurableSpace 𝓜] {P : Measure Ω₁} {Q : Measure Ω₂}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω₁ → 𝓜} (hX : Measurable X)
    {Y : Ω₂ → 𝓜} (hY : Measurable Y) (hX2 : MemLp X 2 P) (hmap : P.map X = Q.map Y)
    {f : 𝓜 → ℕ} (hf : Measurable f) :
    encoderDistortion X P f = encoderDistortion Y Q f := by
  have hY2 : MemLp Y 2 Q := memLp_two_of_map_eq hX hY hX2 hmap
  have hX_int : Integrable X P := memLp_one_iff_integrable.mp (hX2.mono_exponent one_le_two)
  have hY_int : Integrable Y Q := memLp_one_iff_integrable.mp (hY2.mono_exponent one_le_two)
  let μ : ℕ → 𝓜 := fun i ↦ ∫ ω, X ω ∂(P[|(f ∘ X) ⁻¹' {i}])
  let μ' : ℕ → 𝓜 := fun i ↦ ∫ ω, Y ω ∂(Q[|(f ∘ Y) ⁻¹' {i}])
  have hμ_eq : ∀ i : ℕ, μ i = μ' i := by
    intro i
    let B : Set 𝓜 := f ⁻¹' {i}
    have hB : MeasurableSet B := hf (measurableSet_singleton i)
    have hPreX : (f ∘ X) ⁻¹' {i} = X ⁻¹' B := rfl
    have hPreY : (f ∘ Y) ⁻¹' {i} = Y ⁻¹' B := rfl
    have hmass : P (X ⁻¹' B) = Q (Y ⁻¹' B) := by
      rw [← Measure.map_apply hX hB, hmap, Measure.map_apply hY hB]
    by_cases hP0 : P (X ⁻¹' B) = 0
    · have hQ0 : Q (Y ⁻¹' B) = 0 := hmass.symm.trans hP0
      dsimp only [μ, μ']
      rw [hPreX, hPreY, PaperLib.MeasureTheory.cond_eq_zero_of_measure_zero' P hP0,
        PaperLib.MeasureTheory.cond_eq_zero_of_measure_zero' Q hQ0]
      simp
    · have hQ0 : Q (Y ⁻¹' B) ≠ 0 := fun h ↦ hP0 (hmass.trans h)
      have hX_i : Integrable X (P[|X ⁻¹' B]) :=
        hX_int.restrict.smul_measure (ENNReal.inv_ne_top.mpr hP0)
      have hY_i : Integrable Y (Q[|Y ⁻¹' B]) :=
        hY_int.restrict.smul_measure (ENNReal.inv_ne_top.mpr hQ0)
      have hmap_i : (P[|X ⁻¹' B]).map X = (Q[|Y ⁻¹' B]).map Y := by
        ext s hs
        rw [Measure.map_apply hX hs, Measure.map_apply hY hs,
          ProbabilityTheory.cond_apply (hX hB), ProbabilityTheory.cond_apply (hY hB),
          ← Set.preimage_inter, ← Set.preimage_inter, hmass,
          ← Measure.map_apply hX (hB.inter hs), hmap, Measure.map_apply hY (hB.inter hs)]
      dsimp only [μ, μ']
      rw [hPreX, hPreY]
      exact integral_eq_of_map_eq hX hY hX_i hY_i hmap_i
  let φ : 𝓜 → ℝ := fun x ↦ ‖x - μ (f x)‖ ^ 2
  have hφ : Measurable φ := by
    let g : ℕ → 𝓜 → ℝ := fun i x ↦ (f ⁻¹' {i}).indicator (fun z ↦ ‖z - μ i‖ ^ 2) x
    have hg_meas : ∀ i, Measurable (g i) := fun i ↦
      ((continuous_id.sub continuous_const).norm.pow 2).measurable.indicator
        (hf (measurableSet_singleton i))
    have hg_sum : ∀ x, HasSum (fun i ↦ g i x) (φ x) := by
      intro x
      have hs := hasSum_single (f x) fun i (hi : i ≠ f x) ↦
        Set.indicator_of_notMem (f := fun z ↦ ‖z - μ i‖ ^ 2) (s := f ⁻¹' {i}) hi.symm
      convert hs using 1
      simp [φ]
    exact measurable_of_tendsto_metrizable
      (fun n ↦ Finset.measurable_sum _ fun i _ ↦ hg_meas i)
      (tendsto_pi_nhds.mpr fun x ↦ (hg_sum x).tendsto_sum_nat)
  have hceX := PaperLib.MeasureTheory.condExp_comap_countable_ae_eq P (hf.comp hX) hX_int
  have hceY := PaperLib.MeasureTheory.condExp_comap_countable_ae_eq Q (hf.comp hY) hY_int
  have hdistX : encoderDistortion X P f = ∫ ω, (φ ∘ X) ω ∂P := by
    rw [encoderDistortion_def]
    exact integral_congr_ae (hceX.mono fun ω hω ↦ by simp [φ, μ, hω])
  have hdistY : encoderDistortion Y Q f = ∫ ω, (φ ∘ Y) ω ∂Q := by
    rw [encoderDistortion_def]
    exact integral_congr_ae (hceY.mono fun ω hω ↦ by simp [φ, μ', hω, hμ_eq])
  rw [hdistX, hdistY]
  have hId_φ : ProbabilityTheory.IdentDistrib (φ ∘ X) (φ ∘ Y) P Q :=
    ⟨(hφ.comp hX).aemeasurable, (hφ.comp hY).aemeasurable, by
      rw [← Measure.map_map hφ hX, hmap, Measure.map_map hφ hY]⟩
  exact hId_φ.integral_eq

/-- The extended one-shot entropy-distortion function is invariant under equality of pushforward
distributions. -/
theorem entropyDistortion_eq_of_map_eq {Ω₁ Ω₂ 𝓜 : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [NormedAddCommGroup 𝓜] [NormedSpace ℝ 𝓜] [CompleteSpace 𝓜]
    [MeasurableSpace 𝓜] [OpensMeasurableSpace 𝓜] {P : Measure Ω₁} {Q : Measure Ω₂}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω₁ → 𝓜} (hX : Measurable X)
    {Y : Ω₂ → 𝓜} (hY : Measurable Y) (hX2 : MemLp X 2 P) (hmap : P.map X = Q.map Y)
    (D : ℝ) :
    entropyDistortion X P D = entropyDistortion Y Q D := by
  rw [entropyDistortion_def, entropyDistortion_def]
  refine iInf_congr fun f ↦ iInf_congr fun hf ↦ ?_
  rw [encoderDistortion_eq_of_map_eq hX hY hX2 hmap hf,
    encoderEntropy_eq_of_map_eq hX hY hmap hf]

/-- The real-valued one-shot entropy-distortion function is invariant under equality of pushforward
distributions. -/
theorem entropyDistortionReal_eq_of_map_eq {Ω₁ Ω₂ 𝓜 : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [NormedAddCommGroup 𝓜] [NormedSpace ℝ 𝓜] [CompleteSpace 𝓜]
    [MeasurableSpace 𝓜] [OpensMeasurableSpace 𝓜] {P : Measure Ω₁} {Q : Measure Ω₂}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω₁ → 𝓜} (hX : Measurable X)
    {Y : Ω₂ → 𝓜} (hY : Measurable Y) (hX2 : MemLp X 2 P) (hmap : P.map X = Q.map Y)
    (D : ℝ) :
    entropyDistortionReal X P D = entropyDistortionReal Y Q D := by
  rw [entropyDistortionReal_def, entropyDistortionReal_def,
    entropyDistortion_eq_of_map_eq hX hY hX2 hmap D]

end LawInvariance

/-! ### Lagrangian weak-duality lower bound -/

section WeakDuality

/-- For any distortion profile `d : ℝ → ℝ` nonnegative on `(0, 1]` and any `lam ≥ 0`, the
Lagrangian objective `t ↦ -Real.log t + lam * d t - lam * D` is bounded below on `(0, 1]`. -/
theorem bddBelow_lagrangian_Ioc {d : ℝ → ℝ} (hd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ d t)
    (D : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    BddBelow ((fun t : ℝ ↦ -Real.log t + lam * d t - lam * D) '' Set.Ioc 0 1) := by
  refine ⟨-(lam * D), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2
  have hd_t : 0 ≤ lam * d t := mul_nonneg hlam (hd t ht)
  linarith

/-- Lagrangian weak-duality lower bound for the extended one-shot entropy-distortion function
`entropyDistortion`. -/
theorem entropyDistortion_weak_duality_of_bound {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup 𝓜] [NormedSpace ℝ 𝓜] [MeasurableSpace 𝓜]
    {X : Ω → 𝓜} {P : Measure Ω} {D : ℝ} {d : ℝ → ℝ} {lam : ℝ}
    (hd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ d t) (hlam : 0 ≤ lam)
    (hbound : ∀ f : 𝓜 → ℕ, Measurable f → encoderDistortion X P f ≤ D →
      ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i) ∧ Summable p ∧ (∑' i, p i = 1) ∧
        (∑' i, ENNReal.ofReal (Real.negMulLog (p i))) ≤ encoderEntropy X P f ∧
        Summable (fun i ↦ p i * d (p i)) ∧ (∑' i, p i * d (p i)) ≤ D) :
    ENNReal.ofReal
      (sInf ((fun t : ℝ ↦ -Real.log t + lam * d t - lam * D) '' Set.Ioc 0 1)) ≤
        entropyDistortion X P D := by
  set L : ℝ := sInf ((fun t : ℝ ↦ -Real.log t + lam * d t - lam * D) '' Set.Ioc 0 1)
  have hbdd : BddBelow ((fun t : ℝ ↦ -Real.log t + lam * d t - lam * D) '' Set.Ioc 0 1) :=
    bddBelow_lagrangian_Ioc hd D hlam
  rw [entropyDistortion_def]
  refine le_iInf fun f ↦ le_iInf fun hf ↦ le_iInf fun hfD ↦ ?_
  by_cases hfin : encoderEntropy X P f = ⊤
  · rw [hfin]
    exact le_top
  · obtain ⟨p, hp0, hp_sum, hp_one, hp_ent, hpd_sum, hpd_le⟩ := hbound f hf hfD
    have hp_le_one : ∀ i, p i ≤ 1 := fun i ↦
      (hp_sum.le_tsum i fun j _ ↦ hp0 j).trans_eq hp_one
    have hneg_nn : ∀ i, 0 ≤ Real.negMulLog (p i) := fun i ↦
      Real.negMulLog_nonneg (hp0 i) (hp_le_one i)
    have h_ent_ne_top : ∑' i, ENNReal.ofReal (Real.negMulLog (p i)) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin hp_ent
    have h_ent_sum : Summable (fun i ↦ Real.negMulLog (p i)) := by
      have hp' : ∀ i, ∃ q : ℝ≥0, (q : ℝ) = Real.negMulLog (p i) := fun i ↦
        ⟨⟨Real.negMulLog (p i), hneg_nn i⟩, rfl⟩
      choose q hq using hp'
      have hq_ne_top : ∑' i, (q i : ℝ≥0∞) ≠ ⊤ := by
        simpa only [← hq, ENNReal.ofReal_coe_nnreal] using h_ent_ne_top
      have hq_sum : Summable q := ENNReal.tsum_coe_ne_top_iff_summable.mp hq_ne_top
      simpa only [hq] using NNReal.summable_coe.mpr hq_sum
    have h_ent_real : ∑' i, Real.negMulLog (p i) ≤ (encoderEntropy X P f).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_tsum_of_nonneg hneg_nn h_ent_sum]
      exact hp_ent
    have h_term : ∀ i,
        p i * L ≤ Real.negMulLog (p i) + lam * (p i * d (p i)) - lam * D * p i := by
      intro i
      by_cases hpi : p i = 0
      · simp [hpi]
      · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpi)
        have hL_le : L ≤ -Real.log (p i) + lam * d (p i) - lam * D :=
          csInf_le hbdd ⟨p i, ⟨hpi_pos, hp_le_one i⟩, rfl⟩
        calc p i * L
            ≤ p i * (-Real.log (p i) + lam * d (p i) - lam * D) :=
              mul_le_mul_of_nonneg_left hL_le (hp0 i)
          _ = Real.negMulLog (p i) + lam * (p i * d (p i)) - lam * D * p i := by
              rw [Real.negMulLog]
              ring
    have h_rhs_sum :
        Summable (fun i ↦ Real.negMulLog (p i) + lam * (p i * d (p i)) - lam * D * p i) :=
      (h_ent_sum.add (hpd_sum.mul_left lam)).sub (hp_sum.mul_left (lam * D))
    have hL_le_real : L ≤ (encoderEntropy X P f).toReal := by
      calc L
          = (∑' i, p i) * L := by rw [hp_one, one_mul]
        _ = ∑' i, p i * L := tsum_mul_right.symm
        _ ≤ ∑' i, (Real.negMulLog (p i) + lam * (p i * d (p i)) - lam * D * p i) :=
            (hp_sum.mul_right L).tsum_le_tsum h_term h_rhs_sum
        _ = (∑' i, Real.negMulLog (p i)) + lam * (∑' i, p i * d (p i)) -
              lam * D * (∑' i, p i) := by
            rw [(h_ent_sum.add (hpd_sum.mul_left lam)).tsum_sub (hp_sum.mul_left (lam * D)),
              h_ent_sum.tsum_add (hpd_sum.mul_left lam), tsum_mul_left, tsum_mul_left]
        _ ≤ (encoderEntropy X P f).toReal + lam * D - lam * D := by
            rw [hp_one, mul_one]
            exact sub_le_sub_right
              (add_le_add h_ent_real (mul_le_mul_of_nonneg_left hpd_le hlam)) (lam * D)
        _ = (encoderEntropy X P f).toReal := add_sub_cancel_right _ _
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mpr hL_le_real

/-- Lagrangian weak-duality lower bound for the real-valued one-shot entropy-distortion function
`entropyDistortionReal` in the finite-entropy regime `entropyDistortion X P D ≠ ⊤`. -/
theorem entropyDistortionReal_weak_duality_of_bound {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup 𝓜] [NormedSpace ℝ 𝓜] [MeasurableSpace 𝓜]
    {X : Ω → 𝓜} {P : Measure Ω} {D : ℝ} {d : ℝ → ℝ} {lam : ℝ}
    (hd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ d t) (hlam : 0 ≤ lam)
    (hbound : ∀ f : 𝓜 → ℕ, Measurable f → encoderDistortion X P f ≤ D →
      ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i) ∧ Summable p ∧ (∑' i, p i = 1) ∧
        (∑' i, ENNReal.ofReal (Real.negMulLog (p i))) ≤ encoderEntropy X P f ∧
        Summable (fun i ↦ p i * d (p i)) ∧ (∑' i, p i * d (p i)) ≤ D)
    (hfin : entropyDistortion X P D ≠ ⊤) :
    sInf ((fun t : ℝ ↦ -Real.log t + lam * d t - lam * D) '' Set.Ioc 0 1) ≤
      entropyDistortionReal X P D := by
  rw [entropyDistortionReal_def, ← ENNReal.ofReal_le_iff_le_toReal hfin]
  exact entropyDistortion_weak_duality_of_bound hd hlam hbound

/-- Taking the supremum over all Lagrange multipliers `lam ≥ 0` in the weak-duality bound
yields the dual lower bound on `entropyDistortionReal X P D`. -/
theorem entropyDistortionReal_sup_dual_le {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup 𝓜] [NormedSpace ℝ 𝓜] [MeasurableSpace 𝓜]
    {X : Ω → 𝓜} {P : Measure Ω} {D : ℝ} {d : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ d t)
    (hbound : ∀ f : 𝓜 → ℕ, Measurable f → encoderDistortion X P f ≤ D →
      ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i) ∧ Summable p ∧ (∑' i, p i = 1) ∧
        (∑' i, ENNReal.ofReal (Real.negMulLog (p i))) ≤ encoderEntropy X P f ∧
        Summable (fun i ↦ p i * d (p i)) ∧ (∑' i, p i * d (p i)) ≤ D)
    (hfin : entropyDistortion X P D ≠ ⊤) :
    sSup ((fun lam : ℝ ↦
      sInf ((fun t : ℝ ↦ -Real.log t + lam * d t - lam * D) '' Set.Ioc 0 1)) '' Set.Ici 0) ≤
      entropyDistortionReal X P D := by
  refine csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact entropyDistortionReal_weak_duality_of_bound hd hlam hbound hfin

end WeakDuality

end PaperLib.InformationTheory

end
