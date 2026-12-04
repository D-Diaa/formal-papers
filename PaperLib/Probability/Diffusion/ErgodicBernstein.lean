module

public import PaperLib.Probability.Diffusion.ErgodicPathLaw
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
import PaperLib.Probability.Diffusion.ReversibleBernstein

/-!
# Bernstein Concentration for Stationary Additive Functionals of Ergodic 1D Diffusions

This module proves the existence of a reversible continuous-path diffusion realization and
additive-functional Bernstein deviation inequalities for stationary reversible one-dimensional
diffusions with ergodic coefficients (`IsErgodicDiffusionCoeff`), together with non-strict
deviation corollaries, centered-observable specializations, and unconditional zero-observable and
Ornstein–Uhlenbeck checks, all under standard Lean axioms:

1. **Reversible realization and Bernstein concentration**:
   `ProbabilityTheory.exists_isReversibleDiffusionPathFamily_bernstein` (Aeckerle-Willems–Strauch
   2021 *Ann. Inst. Henri Poincaré Probab. Stat.* 57(4), 1857–1887; Loukianov–Loukianova–Song
   2011 *Ann. Inst. Henri Poincaré Probab. Stat.* 47(3), 679–698; Gao–Guillin–Wu 2014 *Theory
   Probab. Appl.* 58(3), 358–382, Theorem 1.1) shows that every ergodic diffusion coefficient pair
   `(b, σ)` admits a reversible diffusion path family `P` satisfying both the Poincaré-variance
   and asymptotic-variance finite-time Bernstein inequalities under `stationaryDiffusionPathLaw`.
2. **Corollaries**:
   `ProbabilityTheory.exists_isReversibleDiffusionPathFamily`,
   `ProbabilityTheory.exists_isReversibleDiffusionPathFamily_bernstein_nonneg` (extending to
   `u ≥ 0`), and `ProbabilityTheory.exists_isReversibleDiffusionPathFamily_bernstein_centeredObs`
   (direct specialization to `diffusionTimeAvg` of bounded measurable observables).
3. **Witnesses and checks**:
   `ProbabilityTheory.diffusionTimeAvg_bernstein_zero_obs`,
   `ProbabilityTheory.diffusionTimeAvg_asympVar_bernstein_zero_obs` (unconditional Bernstein
   bounds for the zero observable), and
   `ProbabilityTheory.isReversible_ornsteinUhlenbeckKernel_and_not_ergodic_zero_drift` (Ornstein–
   Uhlenbeck kernel reversibility with respect to `diffusionInvariantMeasure` and Brownian
   non-ergodicity).

## Main declarations

* `ProbabilityTheory.exists_isReversibleDiffusionPathFamily_bernstein`: reversible realization and
  Poincaré/asymptotic-variance finite-time Bernstein concentration theorem.
* `ProbabilityTheory.exists_isReversibleDiffusionPathFamily`,
  `ProbabilityTheory.exists_isReversibleDiffusionPathFamily_bernstein_nonneg`,
  `ProbabilityTheory.exists_isReversibleDiffusionPathFamily_bernstein_centeredObs`:
  direct corollaries.
* `ProbabilityTheory.diffusionTimeAvg_bernstein_zero_obs`,
  `ProbabilityTheory.diffusionTimeAvg_asympVar_bernstein_zero_obs`,
  `ProbabilityTheory.isReversible_ornsteinUhlenbeckKernel_and_not_ergodic_zero_drift`:
  zero-observable and Ornstein–Uhlenbeck checks.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Reversible realization, Bernstein concentration theorem, and corollaries -/

section BernsteinTheorem

/-- **Reversible realization and additive-functional Bernstein concentration** (Aeckerle-Willems–
Strauch 2021 *Ann. Inst. Henri Poincaré Probab. Stat.* 57(4), 1857–1887; Loukianov–Loukianova–Song
2011 *Ann. Inst. Henri Poincaré Probab. Stat.* 47(3), 679–698; Gao–Guillin–Wu 2014 *Theory
Probab. Appl.* 58(3), 358–382, Theorem 1.1): every pair of ergodic one-dimensional diffusion
coefficients `(b, σ)` admits a reversible continuous-path diffusion law family `P` whose stationary
law satisfies finite-time additive-functional Bernstein deviation bounds in both Poincaré-variance
and asymptotic-variance forms. -/
theorem exists_isReversibleDiffusionPathFamily_bernstein
    {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ P : ℝ → Measure C(ℝ≥0, ℝ),
      IsReversibleDiffusionPathFamily b σ P ∧
        (∀ (g : ℝ → ℝ) (M : ℝ), Measurable g → (∀ x, |g x| ≤ M) →
          (∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0) →
          ∀ t u : ℝ, 0 < t → 0 < u →
            (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P).real
              {ω : C(ℝ≥0, ℝ) |
                2 * Real.sqrt (diffusionPoincareConst b (fun y ↦ σ y ^ 2)) *
                    Real.sqrt
                      (∫ x, g x ^ 2 ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) *
                    Real.sqrt u +
                  diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * u / Real.sqrt t <
                |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} ≤
              2 * Real.exp (-u)) ∧
        (∀ (g : ℝ → ℝ) (M σ_sq : ℝ), Measurable g → (∀ x, |g x| ≤ M) →
          (∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0) → 0 ≤ σ_sq →
          Tendsto (fun s : ℝ ↦ s⁻¹ *
            variance (fun ω : C(ℝ≥0, ℝ) ↦ ∫ r in (0 : ℝ)..s, g (ω r.toNNReal))
              (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P)) atTop (𝓝 σ_sq) →
          ∀ t u : ℝ, 0 < t → 0 < u →
            (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P).real
              {ω : C(ℝ≥0, ℝ) |
                Real.sqrt σ_sq * Real.sqrt (2 * u) +
                  diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * u / Real.sqrt t <
                |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} ≤
              2 * Real.exp (-u)) :=
  ⟨PaperLib.ProbabilityTheory.ergodicDiffusionPathLaw b σ,
    PaperLib.ProbabilityTheory.ergodicDiffusionPathLaw_bernstein h⟩

/-- Every pair of ergodic one-dimensional diffusion coefficients `(b, σ)` admits a reversible
continuous-path diffusion law family `P`. -/
theorem exists_isReversibleDiffusionPathFamily
    {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ P : ℝ → Measure C(ℝ≥0, ℝ), IsReversibleDiffusionPathFamily b σ P := by
  obtain ⟨P, hP, _⟩ := exists_isReversibleDiffusionPathFamily_bernstein h
  exact ⟨P, hP⟩

/-- Extension of `ProbabilityTheory.exists_isReversibleDiffusionPathFamily_bernstein` to
all nonnegative deviation levels `0 ≤ u` (at `u = 0`, `2 * Real.exp 0 = 2 ≥ 1`). -/
theorem exists_isReversibleDiffusionPathFamily_bernstein_nonneg
    {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ P : ℝ → Measure C(ℝ≥0, ℝ),
      IsReversibleDiffusionPathFamily b σ P ∧
        (∀ (g : ℝ → ℝ) (M : ℝ), Measurable g → (∀ x, |g x| ≤ M) →
          (∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0) →
          ∀ t u : ℝ, 0 < t → 0 ≤ u →
            (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P).real
              {ω : C(ℝ≥0, ℝ) |
                2 * Real.sqrt (diffusionPoincareConst b (fun y ↦ σ y ^ 2)) *
                    Real.sqrt
                      (∫ x, g x ^ 2 ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) *
                    Real.sqrt u +
                  diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * u / Real.sqrt t <
                |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} ≤
              2 * Real.exp (-u)) ∧
        (∀ (g : ℝ → ℝ) (M σ_sq : ℝ), Measurable g → (∀ x, |g x| ≤ M) →
          (∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0) → 0 ≤ σ_sq →
          Tendsto (fun s : ℝ ↦ s⁻¹ *
            variance (fun ω : C(ℝ≥0, ℝ) ↦ ∫ r in (0 : ℝ)..s, g (ω r.toNNReal))
              (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P)) atTop (𝓝 σ_sq) →
          ∀ t u : ℝ, 0 < t → 0 ≤ u →
            (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P).real
              {ω : C(ℝ≥0, ℝ) |
                Real.sqrt σ_sq * Real.sqrt (2 * u) +
                  diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * u / Real.sqrt t <
                |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} ≤
              2 * Real.exp (-u)) := by
  obtain ⟨P, hP, hB1, hB2⟩ := exists_isReversibleDiffusionPathFamily_bernstein h
  have := hP.isProbabilityMeasure_stationaryDiffusionPathLaw h
  refine ⟨P, hP, ?_, ?_⟩
  · intro g M hg hM hmean t u ht hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simpa using (measureReal_le_one).trans (by norm_num)
    · exact hB1 g M hg hM hmean t u ht hu_pos
  · intro g M σ_sq hg hM hmean hσ_sq hlim t u ht hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simpa using (measureReal_le_one).trans (by norm_num)
    · exact hB2 g M σ_sq hg hM hmean hσ_sq hlim t u ht hu_pos

/-- Centered-observable specialization of
`ProbabilityTheory.exists_isReversibleDiffusionPathFamily_bernstein_nonneg` expressed directly in
terms of `ProbabilityTheory.diffusionTimeAvg` and `ProbabilityTheory.diffusionCenteredObs`. -/
theorem exists_isReversibleDiffusionPathFamily_bernstein_centeredObs
    {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ P : ℝ → Measure C(ℝ≥0, ℝ),
      IsReversibleDiffusionPathFamily b σ P ∧
        ∀ (f : ℝ → ℝ) (M : ℝ), IsBoundedMeasurable f →
          (∀ x, |diffusionCenteredObs b (fun y ↦ σ y ^ 2) f x| ≤ M) →
          ∀ t u : ℝ, 0 < t → 0 ≤ u →
            (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P).real
              {ω : C(ℝ≥0, ℝ) |
                2 * Real.sqrt (diffusionPoincareConst b (fun y ↦ σ y ^ 2)) *
                    Real.sqrt
                      (∫ x, diffusionCenteredObs b (fun y ↦ σ y ^ 2) f x ^ 2
                        ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) *
                    Real.sqrt u +
                  diffusionPoincareConst b (fun y ↦ σ y ^ 2) * M * u / Real.sqrt t <
                |diffusionTimeAvg b (fun y ↦ σ y ^ 2) f t ω|} ≤
              2 * Real.exp (-u) := by
  obtain ⟨P, hP, hB1, _⟩ := exists_isReversibleDiffusionPathFamily_bernstein_nonneg h
  refine ⟨P, hP, fun f M hf hM t u ht hu ↦ ?_⟩
  have hbm := isBoundedMeasurable_diffusionCenteredObs b (fun y ↦ σ y ^ 2) hf
  have hmean : ∫ x, diffusionCenteredObs b (fun y ↦ σ y ^ 2) f x
      ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) = 0 := by
    rw [integral_diffusionInvariantMeasure_eq h _]
    exact integral_diffusionCenteredObs_eq_zero h hf
  simpa [diffusionTimeAvg_apply] using hB1 _ M hbm.measurable hM hmean t u ht hu

end BernsteinTheorem

/-! ### 2. Under standard Lean axioms zero-observable and Ornstein–Uhlenbeck checks -/

section StandardWitnesses

/-- **Zero-observable Poincaré Bernstein check (standard Lean axioms)**: for any vanishing
observable `g` (`∀ x, g x = 0`), any `b`, `a`, `P`, `0 ≤ M`, `0 < t`, and `0 ≤ u`, the tail
deviation event is empty and its probability `0` satisfies the Bernstein inequality
unconditionally. -/
theorem diffusionTimeAvg_bernstein_zero_obs (b a : ℝ → ℝ) (P : ℝ → Measure C(ℝ≥0, ℝ))
    {g : ℝ → ℝ} (hg : ∀ x, g x = 0) {M t u : ℝ} (hM : 0 ≤ M) (ht : 0 < t) (hu : 0 ≤ u) :
    (stationaryDiffusionPathLaw b a P).real
      {ω : C(ℝ≥0, ℝ) |
        2 * Real.sqrt (diffusionPoincareConst b a) *
            Real.sqrt (∫ x, g x ^ 2 ∂(diffusionInvariantMeasure b a)) *
            Real.sqrt u +
          diffusionPoincareConst b a * M * u / Real.sqrt t <
        |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} ≤
      2 * Real.exp (-u) := by
  have hnonneg : 0 ≤ diffusionPoincareConst b a * M * u / Real.sqrt t :=
    div_nonneg (mul_nonneg (mul_nonneg (diffusionPoincareConst_nonneg b a) hM) hu)
      (Real.sqrt_pos.mpr ht).le
  have hempty :
      {ω : C(ℝ≥0, ℝ) |
        2 * Real.sqrt (diffusionPoincareConst b a) *
            Real.sqrt (∫ x, g x ^ 2 ∂(diffusionInvariantMeasure b a)) *
            Real.sqrt u +
          diffusionPoincareConst b a * M * u / Real.sqrt t <
        |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} = ∅ := by
    ext ω
    simp only [hg, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, zero_pow two_ne_zero,
      integral_zero, Real.sqrt_zero, mul_zero, zero_mul, zero_add, intervalIntegral.integral_zero,
      abs_zero]
    exact hnonneg
  rw [hempty, measureReal_empty]
  positivity

/-- **Zero-observable asymptotic-variance Bernstein check (standard Lean axioms)**: for any
vanishing observable `g` (`∀ x, g x = 0`), any `σ_sq : ℝ`, `0 ≤ M`, `0 < t`, and `0 ≤ u`, the
asymptotic-variance deviation event is empty. -/
theorem diffusionTimeAvg_asympVar_bernstein_zero_obs (b a : ℝ → ℝ) (P : ℝ → Measure C(ℝ≥0, ℝ))
    {g : ℝ → ℝ} (hg : ∀ x, g x = 0) (σ_sq : ℝ) {M t u : ℝ}
    (hM : 0 ≤ M) (ht : 0 < t) (hu : 0 ≤ u) :
    (stationaryDiffusionPathLaw b a P).real
      {ω : C(ℝ≥0, ℝ) |
        Real.sqrt σ_sq * Real.sqrt (2 * u) +
          diffusionPoincareConst b a * M * u / Real.sqrt t <
        |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} ≤
      2 * Real.exp (-u) := by
  have hnonneg :
      0 ≤ Real.sqrt σ_sq * Real.sqrt (2 * u) +
        diffusionPoincareConst b a * M * u / Real.sqrt t :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg σ_sq) (Real.sqrt_nonneg (2 * u)))
      (div_nonneg (mul_nonneg (mul_nonneg (diffusionPoincareConst_nonneg b a) hM) hu)
        (Real.sqrt_pos.mpr ht).le)
  have hempty :
      {ω : C(ℝ≥0, ℝ) |
        Real.sqrt σ_sq * Real.sqrt (2 * u) +
          diffusionPoincareConst b a * M * u / Real.sqrt t <
        |(Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, g (ω s.toNNReal)|} = ∅ := by
    ext ω
    simp only [hg, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt,
      intervalIntegral.integral_zero, mul_zero, abs_zero]
    exact hnonneg
  rw [hempty, measureReal_empty]
  positivity

/-- **Concrete benchmark and separation witness (standard Lean axioms)**: the standard
one-dimensional Ornstein–Uhlenbeck coefficients `b x = -x`, `σ x = √2` are ergodic and their
explicit Gaussian transition kernels `ornsteinUhlenbeckKernel 1 0 (√2) t` (`t ≥ 0`) are reversible
with respect to `diffusionInvariantMeasure`, whereas zero-drift unit-volatility Brownian
coefficients `(0, 1)` are not ergodic. -/
theorem isReversible_ornsteinUhlenbeckKernel_and_not_ergodic_zero_drift :
    IsErgodicDiffusionCoeff (fun x : ℝ ↦ -x) (fun _ : ℝ ↦ Real.sqrt 2) ∧
      (∀ t ≥ 0, (ornsteinUhlenbeckKernel 1 0 (Real.sqrt 2) t).IsReversible
        (diffusionInvariantMeasure (fun x : ℝ ↦ -x) (fun _ : ℝ ↦ Real.sqrt 2 ^ 2))) ∧
      ¬ IsErgodicDiffusionCoeff (0 : ℝ → ℝ) (fun _ : ℝ ↦ 1) := by
  refine ⟨isErgodicDiffusionCoeff_ou, fun t ht ↦ ?_, not_isErgodicDiffusionCoeff_zero_drift⟩
  have hstat : ornsteinUhlenbeckStationaryMeasure 1 0 (Real.sqrt 2) =
      diffusionInvariantMeasure (fun x : ℝ ↦ -x) (fun _ : ℝ ↦ Real.sqrt 2 ^ 2) := by
    rw [ornsteinUhlenbeckStationaryMeasure_def, diffusionInvariantMeasure_ou_eq_gaussianReal]
    congr 1
    rw [Real.sq_sqrt zero_le_two]
    norm_num
  rw [← hstat]
  exact isReversible_ornsteinUhlenbeckKernel zero_lt_one ht 0 (Real.sqrt 2)

end StandardWitnesses

end ProbabilityTheory
