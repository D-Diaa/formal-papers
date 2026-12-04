module

public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Doeblin Total-Variation Exponential Ergodicity and Continuous-Time $L^2$ Ergodic Averaging

This module develops unweighted total-variation exponential ergodicity for continuous-time Markov
semigroups under global Doeblin minorization and proves continuous-time $L^2$ and in-probability
ergodic averaging bounds for Markov two-time processes with exponentially decaying transition
kernels:

1. **Unweighted Doeblin exponential ergodicity**: specializing the weighted Harris semigroup theorem
   (`ProbabilityTheory.existsUnique_invariant_exponential_ergodic_of_semigroup_drift_minorization`)
   to the constant unit weight `V ≡ 1` yields existence, uniqueness, and uniform exponential
   total-variation decay `tvDist (P t x) π ≤ Γ * exp(-γ * t)` under global Doeblin minorization
   `IsDoeblinMinorized (P T) α ν` at a skeleton step `T > 0`.
2. **Observable expectation bounds**: for finite measures `μ, ν` and a bounded measurable
   observable `|f| ≤ M`, `|∫ f ∂μ - ∫ f ∂ν| ≤ M * tvDist μ ν`, yielding exponential decay of
   expectations of mean-zero bounded observables.
3. **Markov two-time processes and $L^2$ / in-measure ergodic averaging**: for a jointly measurable
   process `Z : ℝ → Ω → S` satisfying the two-time Markov disintegration identity
   (`ProbabilityTheory.IsMarkovTwoTimeProcess`), Fubini's theorem and the two-time exponential
   correlation bound yield
   `∫ ω, (∫ s in Set.Icc 0 t, F (Z (c * s) ω)) ^ 2 ∂ℙ ≤ 2 * Γ * M ^ 2 * t / (γ * c)`,
   implying $L^2$ convergence and convergence in probability (`MeasureTheory.TendstoInMeasure`) of
   fast-scale time averages `∫ s in [0, t], F n (Z (n * s) ω)` to `0`.
4. **Concrete witnesses on `Bool`**: positive and negative witnesses illustrating uniform
   total-variation exponential ergodicity (`resetSemigroup (Measure.dirac false)`), valid
   two-time Markov processes (`fun _ ↦ Kernel.id`), and failure of the two-time Markov identity for
   a mismatched constant trajectory under `resetSemigroup (Measure.dirac false)`.

## Main declarations

* `ProbabilityTheory.existsUnique_invariant_tvDist_exponential_ergodic_of_doeblin`: existence,
  uniqueness, and uniform exponential total-variation decay under global Doeblin minorization.
* `ProbabilityTheory.abs_integral_sub_le_mul_tvDist`,
  `ProbabilityTheory.abs_integral_le_of_tvDist_exp_decay`: observable expectation bounds from
  total-variation distance and exponential decay.
* `ProbabilityTheory.IsMarkovTwoTimeProcess`, `ProbabilityTheory.isMarkovTwoTimeProcess_def`,
  `ProbabilityTheory.isMarkovTwoTimeProcess_iff`,
  `ProbabilityTheory.IsMarkovTwoTimeProcess.isProbabilityMeasure`,
  `ProbabilityTheory.IsMarkovTwoTimeProcess.measurable_uncurry`,
  `ProbabilityTheory.IsMarkovTwoTimeProcess.measurable_at`,
  `ProbabilityTheory.IsMarkovTwoTimeProcess.two_time_integral`: two-time Markov process predicate
  and API.
* `ProbabilityTheory.integral_sq_timeAvg_le_of_tvDist_exp_decay`,
  `ProbabilityTheory.tendsto_integral_sq_timeAvg_zero_of_tvDist_exp_decay`,
  `ProbabilityTheory.tendstoInMeasure_timeAvg_zero_of_tvDist_exp_decay`: continuous-time $L^2$
  ergodic averaging bound, $L^2$ convergence, and convergence in measure.
* `ProbabilityTheory.exists_isMarkovSemigroup_tvDist_exponential_ergodic_bool`,
  `ProbabilityTheory.exists_isMarkovTwoTimeProcess_const_bool`,
  `ProbabilityTheory.not_isMarkovTwoTimeProcess_const_dirac_bool`: concrete positive and negative
  witnesses on `Bool`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Doeblin Total-Variation Exponential Ergodicity and Observable Bounds -/

section DoeblinAndObservableBounds

variable {S : Type*} [MeasurableSpace S]

/-- **Continuous-time total-variation exponential ergodicity under global Doeblin minorization**:
if a continuous-time Markov semigroup `P` on a nonempty measurable space `S` satisfies global
Doeblin minorization `IsDoeblinMinorized (P T) α ν` at some step `T > 0` with `α > 0`, then `P`
admits a unique invariant probability measure `π` and constants `Γ > 0`, `γ > 0` such that
`tvDist (P t x) π ≤ Γ * Real.exp (-γ * t)` for all `t ≥ 0` and `x : S`. -/
theorem existsUnique_invariant_tvDist_exponential_ergodic_of_doeblin [Nonempty S]
    {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P) {T α : ℝ} {ν : Measure S}
    (hT : 0 < T) (hα : 0 < α) (hmin : IsDoeblinMinorized (P T) α ν) :
    ∃ π : Measure S,
      (IsProbabilityMeasure π ∧ ∀ t ≥ 0, (P t).Invariant π) ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → (∀ t ≥ 0, (P t).Invariant π') → π' = π) ∧
      ∃ Γ > 0, ∃ γ > 0, ∀ t ≥ 0, ∀ x : S, tvDist (P t x) π ≤ Γ * Real.exp (-γ * t) := by
  let R : ℝ := 2 / (1 - Real.exp (-T)) + 1
  have hR : 2 * ((1 : ℝ) / 1) / (1 - Real.exp (-(1 : ℝ) * T)) < R := by
    simp only [R, div_one, neg_mul, one_mul, mul_one]
    exact lt_add_one (2 / (1 - Real.exp (-T)))
  have hdrift : ∀ t ≥ 0, ∀ x : S,
      Integrable (fun _ : S ↦ (1 : ℝ)) (P t x) ∧
        ∫ _ : S, (1 : ℝ) ∂(P t x) ≤ Real.exp (-(1 : ℝ) * t) * 1 + 1 / 1 := by
    intro t ht x
    have : IsMarkovKernel (P t) := hP.isMarkovKernel ht
    refine ⟨integrable_const 1, ?_⟩
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    linarith [Real.exp_pos (-(1 : ℝ) * t)]
  obtain ⟨π, ⟨hπ_prob, hπ_inv⟩, hπ_uniq, -, -, Γ, hΓ, γ, hγ, hdecay⟩ :=
    existsUnique_invariant_exponential_ergodic_of_semigroup_drift_minorization
      hP (V := fun _ : S ↦ (1 : ℝ)) measurable_const (fun _ ↦ le_rfl)
      zero_lt_one zero_le_one hT hα hR hdrift
      (hmin.isSmallSetDoeblinMinorized {x : S | (1 : ℝ) ≤ R})
  refine ⟨π, ⟨hπ_prob, hπ_inv⟩, hπ_uniq, Γ, hΓ, γ, hγ, fun t ht x ↦ ?_⟩
  have : IsMarkovKernel (P t) := hP.isMarkovKernel ht
  simpa only [weightedTVDist_one, mul_one] using hdecay t ht x

/-- For finite measures `μ, ν` and a measurable observable `f : S → ℝ` uniformly bounded by
`M ≥ 0`, `|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ M * tvDist μ ν`. -/
theorem abs_integral_sub_le_mul_tvDist {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : S → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : Measurable f) (hbdd : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ M * tvDist μ ν := by
  have h1 := abs_integral_sub_le_weightedTVDist (W := fun _ : S ↦ M * (1 : ℝ)) (μ := μ) (ν := ν)
    (integrable_const _) (integrable_const _) hf (fun x ↦ by simpa only [mul_one] using hbdd x)
  rwa [weightedTVDist_const_mul hM (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ)),
    weightedTVDist_one] at h1

/-- If `tvDist μ π ≤ Γ * Real.exp (-γ * t)` for finite measures `μ, π`, and `f : S → ℝ` is a
measurable observable with `|f| ≤ M` (`M ≥ 0`) and `∫ x, f x ∂π = 0`, then
`|∫ y, f y ∂μ| ≤ Γ * M * Real.exp (-γ * t)`. -/
theorem abs_integral_le_of_tvDist_exp_decay {μ π : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure π] {Γ γ t : ℝ}
    (htv : tvDist μ π ≤ Γ * Real.exp (-γ * t))
    {f : S → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x, |f x| ≤ M)
    (hmean : ∫ x, f x ∂π = 0) :
    |∫ y, f y ∂μ| ≤ Γ * M * Real.exp (-γ * t) := by
  calc |∫ y, f y ∂μ|
      = |∫ y, f y ∂μ - ∫ y, f y ∂π| := by rw [hmean, sub_zero]
    _ ≤ M * tvDist μ π := abs_integral_sub_le_mul_tvDist hM hf hbdd
    _ ≤ M * (Γ * Real.exp (-γ * t)) := mul_le_mul_of_nonneg_left htv hM
    _ = Γ * M * Real.exp (-γ * t) := by ring

end DoeblinAndObservableBounds

/-! ### 2. Markov Two-Time Processes and Continuous-Time $L^2$ Ergodic Averaging -/

section MarkovTwoTimeAndAveraging

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- **Markov two-time process**: a jointly measurable stochastic process `Z : ℝ → Ω → S` on a
probability space `(Ω, ℙ)` whose two-time expectations for bounded measurable observables `F, G`
and `0 ≤ u ≤ v` disintegrate via the transition semigroup `P`:
`∫ ω, F (Z u ω) * G (Z v ω) ∂ℙ = ∫ ω, F (Z u ω) * (∫ y, G y ∂(P (v - u) (Z u ω))) ∂ℙ`. -/
def IsMarkovTwoTimeProcess (ℙ : Measure Ω) (P : ℝ → Kernel S S) (Z : ℝ → Ω → S) : Prop :=
  IsProbabilityMeasure ℙ ∧
    Measurable (Function.uncurry Z) ∧
    ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v →
      ∀ ⦃F G : S → ℝ⦄, Measurable F → (∃ M, ∀ x, |F x| ≤ M) →
        Measurable G → (∃ M, ∀ x, |G x| ≤ M) →
        ∫ ω, F (Z u ω) * G (Z v ω) ∂ℙ =
          ∫ ω, F (Z u ω) * (∫ y, G y ∂(P (v - u) (Z u ω))) ∂ℙ

/-- Definitional unfolding of `ProbabilityTheory.IsMarkovTwoTimeProcess`. -/
theorem isMarkovTwoTimeProcess_def (ℙ : Measure Ω) (P : ℝ → Kernel S S) (Z : ℝ → Ω → S) :
    IsMarkovTwoTimeProcess ℙ P Z =
      (IsProbabilityMeasure ℙ ∧
        Measurable (Function.uncurry Z) ∧
        ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v →
          ∀ ⦃F G : S → ℝ⦄, Measurable F → (∃ M, ∀ x, |F x| ≤ M) →
            Measurable G → (∃ M, ∀ x, |G x| ≤ M) →
            ∫ ω, F (Z u ω) * G (Z v ω) ∂ℙ =
              ∫ ω, F (Z u ω) * (∫ y, G y ∂(P (v - u) (Z u ω))) ∂ℙ) := rfl

/-- Defining characterization of `ProbabilityTheory.IsMarkovTwoTimeProcess`. -/
@[simp, grind =]
theorem isMarkovTwoTimeProcess_iff {ℙ : Measure Ω} {P : ℝ → Kernel S S} {Z : ℝ → Ω → S} :
    IsMarkovTwoTimeProcess ℙ P Z ↔
      IsProbabilityMeasure ℙ ∧
        Measurable (Function.uncurry Z) ∧
        ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v →
          ∀ ⦃F G : S → ℝ⦄, Measurable F → (∃ M, ∀ x, |F x| ≤ M) →
            Measurable G → (∃ M, ∀ x, |G x| ≤ M) →
            ∫ ω, F (Z u ω) * G (Z v ω) ∂ℙ =
              ∫ ω, F (Z u ω) * (∫ y, G y ∂(P (v - u) (Z u ω))) ∂ℙ := Iff.rfl

section TwoTimeProjections

variable {ℙ : Measure Ω} {P : ℝ → Kernel S S} {Z : ℝ → Ω → S}

/-- The underlying measure `ℙ` of a Markov two-time process is a probability measure. -/
theorem IsMarkovTwoTimeProcess.isProbabilityMeasure (hZ : IsMarkovTwoTimeProcess ℙ P Z) :
    IsProbabilityMeasure ℙ := hZ.1

/-- The uncurried trajectory map `Function.uncurry Z : ℝ × Ω → S` is jointly measurable. -/
theorem IsMarkovTwoTimeProcess.measurable_uncurry (hZ : IsMarkovTwoTimeProcess ℙ P Z) :
    Measurable (Function.uncurry Z) := hZ.2.1

/-- At every fixed time `t : ℝ`, the coordinate map `Z t : Ω → S` is measurable. -/
theorem IsMarkovTwoTimeProcess.measurable_at (hZ : IsMarkovTwoTimeProcess ℙ P Z) (t : ℝ) :
    Measurable (Z t) :=
  hZ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

/-- Two-time Markov disintegration identity for bounded measurable observables `F, G` and
`0 ≤ u ≤ v`. -/
theorem IsMarkovTwoTimeProcess.two_time_integral (hZ : IsMarkovTwoTimeProcess ℙ P Z)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    {F G : S → ℝ} (hF : Measurable F) (hFbdd : ∃ M, ∀ x, |F x| ≤ M)
    (hG : Measurable G) (hGbdd : ∃ M, ∀ x, |G x| ≤ M) :
    ∫ ω, F (Z u ω) * G (Z v ω) ∂ℙ =
      ∫ ω, F (Z u ω) * (∫ y, G y ∂(P (v - u) (Z u ω))) ∂ℙ :=
  hZ.2.2 hu huv hF hFbdd hG hGbdd

end TwoTimeProjections

private lemma integral_Icc_exp_neg_abs_le {lam t s : ℝ} (hlam : 0 < lam)
    (hs0 : 0 ≤ s) (hst : s ≤ t) :
    ∫ u in Icc (0 : ℝ) t, Real.exp (-lam * |u - s|) ≤ 2 / lam := by
  have ht : 0 ≤ t := hs0.trans hst
  have hcont : Continuous fun u : ℝ ↦ Real.exp (-lam * |u - s|) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const).abs)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s t)]
  have h1 : ∫ u in (0 : ℝ)..s, Real.exp (-lam * |u - s|) ≤ 1 / lam := by
    have hcongr : ∫ u in (0 : ℝ)..s, Real.exp (-lam * |u - s|) =
        ∫ u in (0 : ℝ)..s, Real.exp (lam * (u - s)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hs0] at hu
      have habs : |u - s| = s - u := by rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]; ring
      rw [habs]; congr 1; ring
    rw [hcongr]
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun x ↦ Real.exp (lam * (x - s)) / lam) (Real.exp (lam * (u - s))) u := by
      intro u _
      have hsub : HasDerivAt (fun x : ℝ ↦ lam * (x - s)) lam u := by
        simpa only [mul_one] using ((hasDerivAt_id' u).sub_const s).const_mul lam
      have hexp := hsub.exp.div_const lam
      simpa [hlam.ne'] using hexp
    have hint : IntervalIntegrable (fun u ↦ Real.exp (lam * (u - s))) volume 0 s :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const))).intervalIntegrable 0 s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_self, mul_zero,
      Real.exp_zero, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (lam * (0 - s))]) hlam.le
  have h2 : ∫ u in s..t, Real.exp (-lam * |u - s|) ≤ 1 / lam := by
    have hcongr : ∫ u in s..t, Real.exp (-lam * |u - s|) =
        ∫ u in s..t, Real.exp (-lam * (u - s)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hst] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    rw [hcongr]
    have hderiv : ∀ u ∈ uIcc s t,
        HasDerivAt (fun x ↦ -Real.exp (-lam * (x - s)) / lam) (Real.exp (-lam * (u - s))) u := by
      intro u _
      have hsub : HasDerivAt (fun x : ℝ ↦ -lam * (x - s)) (-lam) u := by
        simpa only [mul_one] using ((hasDerivAt_id' u).sub_const s).const_mul (-lam)
      have hexp := (hsub.exp.neg).div_const lam
      convert hexp using 1
      field_simp [hlam.ne']
    have hint : IntervalIntegrable (fun u ↦ Real.exp (-lam * (u - s))) volume s t :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const))).intervalIntegrable s t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_self, mul_zero,
      Real.exp_zero, neg_div, neg_div, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam * (t - s))]) hlam.le
  have hsum : 1 / lam + 1 / lam = 2 / lam := by ring
  linarith

private lemma two_time_corr_le_of_tvDist_exp_decay
    {ℙ : Measure Ω} {P : ℝ → Kernel S S} {π : Measure S} {Z : ℝ → Ω → S}
    (hP : IsMarkovSemigroup P) [IsProbabilityMeasure π]
    {Γ γ : ℝ} (hdecay : ∀ t ≥ 0, ∀ x : S, tvDist (P t x) π ≤ Γ * Real.exp (-γ * t))
    (hZ : IsMarkovTwoTimeProcess ℙ P Z)
    {F : S → ℝ} (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M) (hFbdd : ∀ x, |F x| ≤ M)
    (hFmean : ∫ x, F x ∂π = 0)
    {c s u : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    ∫ ω, F (Z (c * s) ω) * F (Z (c * u) ω) ∂ℙ ≤
      Γ * M ^ 2 * Real.exp (-γ * c * |u - s|) := by
  have : IsProbabilityMeasure ℙ := hZ.isProbabilityMeasure
  wlog hsu : s ≤ u generalizing s u
  · have hcomm : (fun ω ↦ F (Z (c * s) ω) * F (Z (c * u) ω)) =
        fun ω ↦ F (Z (c * u) ω) * F (Z (c * s) ω) := funext fun ω ↦ mul_comm _ _
    rw [hcomm, abs_sub_comm]
    exact this hu hs (le_of_not_ge hsu)
  have hcs0 : 0 ≤ c * s := mul_nonneg hc.le hs
  have hcs_le : c * s ≤ c * u := mul_le_mul_of_nonneg_left hsu hc.le
  have hdiff0 : 0 ≤ c * u - c * s := sub_nonneg.mpr hcs_le
  have : IsMarkovKernel (P (c * u - c * s)) := hP.isMarkovKernel hdiff0
  rw [hZ.two_time_integral hcs0 hcs_le hF ⟨M, hFbdd⟩ hF ⟨M, hFbdd⟩]
  have habs : |u - s| = u - s := abs_of_nonneg (sub_nonneg.mpr hsu)
  have hpt : ∀ ω : Ω,
      ‖F (Z (c * s) ω) * ∫ y, F y ∂(P (c * u - c * s) (Z (c * s) ω))‖ ≤
        Γ * M ^ 2 * Real.exp (-γ * c * |u - s|) := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hinner := abs_integral_le_of_tvDist_exp_decay
      (hdecay (c * u - c * s) hdiff0 (Z (c * s) ω)) hF hM hFbdd hFmean
    have hexp_eq : Real.exp (-γ * (c * u - c * s)) = Real.exp (-γ * c * |u - s|) := by
      rw [habs]; congr 1; ring
    rw [hexp_eq] at hinner
    calc |F (Z (c * s) ω)| * |∫ y, F y ∂(P (c * u - c * s) (Z (c * s) ω))|
        ≤ M * (Γ * M * Real.exp (-γ * c * |u - s|)) :=
          mul_le_mul (hFbdd _) hinner (abs_nonneg _) hM
      _ = Γ * M ^ 2 * Real.exp (-γ * c * |u - s|) := by ring
  have hnorm := norm_integral_le_of_norm_le_const (ae_of_all ℙ hpt)
  rw [Measure.real, measure_univ, ENNReal.toReal_one, mul_one, Real.norm_eq_abs] at hnorm
  exact (le_abs_self _).trans hnorm

/-- **Continuous-time $L^2$ ergodic averaging bound**: for a Markov two-time process `Z` whose
semigroup `P` converges exponentially in total variation to a probability measure `π` at rate
`tvDist (P t x) π ≤ Γ * exp(-γ * t)`, every mean-zero bounded measurable observable `F` (`|F| ≤ M`)
satisfies `∫ ω, (∫ s in [0, t], F (Z (c * s) ω)) ^ 2 ∂ℙ ≤ 2 * Γ * M ^ 2 * t / (γ * c)` for all
`t ≥ 0` and `c > 0`. -/
theorem integral_sq_timeAvg_le_of_tvDist_exp_decay
    {ℙ : Measure Ω} {P : ℝ → Kernel S S} {π : Measure S} {Z : ℝ → Ω → S}
    (hP : IsMarkovSemigroup P) [IsProbabilityMeasure π]
    {Γ γ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ)
    (hdecay : ∀ t ≥ 0, ∀ x : S, tvDist (P t x) π ≤ Γ * Real.exp (-γ * t))
    (hZ : IsMarkovTwoTimeProcess ℙ P Z)
    {F : S → ℝ} (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M) (hFbdd : ∀ x, |F x| ≤ M)
    (hFmean : ∫ x, F x ∂π = 0)
    {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) :
    ∫ ω, (∫ s in Icc (0 : ℝ) t, F (Z (c * s) ω)) ^ 2 ∂ℙ ≤
      2 * Γ * M ^ 2 * t / (γ * c) := by
  have : IsProbabilityMeasure ℙ := hZ.isProbabilityMeasure
  set μI : Measure ℝ := volume.restrict (Icc (0 : ℝ) t)
  have : IsFiniteMeasure μI := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hsq : ∀ ω : Ω, (∫ s, F (Z (c * s) ω) ∂μI) ^ 2 =
      ∫ p : ℝ × ℝ, F (Z (c * p.1) ω) * F (Z (c * p.2) ω) ∂(μI.prod μI) := fun ω ↦ by
    rw [sq, ← integral_prod_mul]
  simp_rw [hsq]
  have hK_meas : Measurable (fun q : Ω × (ℝ × ℝ) ↦
      F (Z (c * q.2.1) q.1) * F (Z (c * q.2.2) q.1)) :=
    (hF.comp (hZ.measurable_uncurry.comp
      ((measurable_const.mul (measurable_fst.comp measurable_snd)).prodMk measurable_fst))).mul
    (hF.comp (hZ.measurable_uncurry.comp
      ((measurable_const.mul (measurable_snd.comp measurable_snd)).prodMk measurable_fst)))
  have hK_int : Integrable (fun q : Ω × (ℝ × ℝ) ↦
      F (Z (c * q.2.1) q.1) * F (Z (c * q.2.2) q.1)) (ℙ.prod (μI.prod μI)) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable (M ^ 2) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hFbdd _) (hFbdd _) (abs_nonneg _) hM
  rw [integral_integral_swap hK_int]
  set lam : ℝ := γ * c
  have hlam : 0 < lam := mul_pos hγ hc
  have hC0 : 0 ≤ Γ * M ^ 2 := mul_nonneg hΓ.le (sq_nonneg M)
  have hG_cont : Continuous (fun p : ℝ × ℝ ↦ Γ * M ^ 2 * Real.exp (-lam * |p.2 - p.1|)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_snd.sub continuous_fst).abs))
  have hG_int : Integrable (fun p : ℝ × ℝ ↦ Γ * M ^ 2 * Real.exp (-lam * |p.2 - p.1|))
      (μI.prod μI) := by
    refine Integrable.of_bound hG_cont.aestronglyMeasurable (Γ * M ^ 2) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC0 (Real.exp_pos _).le)]
    have hexp1 : Real.exp (-lam * |p.2 - p.1|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
        (abs_nonneg _))
    exact mul_le_of_le_one_right hC0 hexp1
  have hinner_int : Integrable (fun p : ℝ × ℝ ↦ ∫ ω, F (Z (c * p.1) ω) * F (Z (c * p.2) ω) ∂ℙ)
      (μI.prod μI) :=
    hK_int.integral_prod_right
  have hae_corr : ∀ᵐ p ∂(μI.prod μI),
      ∫ ω, F (Z (c * p.1) ω) * F (Z (c * p.2) ω) ∂ℙ ≤
        Γ * M ^ 2 * Real.exp (-lam * |p.2 - p.1|) := by
    have hmem : ∀ᵐ p ∂(μI.prod μI), p.1 ∈ Icc (0 : ℝ) t ∧ p.2 ∈ Icc (0 : ℝ) t := by
      have h1 : ∀ᵐ s ∂μI, s ∈ Icc (0 : ℝ) t := ae_restrict_mem measurableSet_Icc
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
        (h1.mono fun s hs ↦ h1.mono fun u hu ↦ ⟨hs, hu⟩)
    filter_upwards [hmem] with p ⟨hp1, hp2⟩
    simpa only [lam, neg_mul] using
      two_time_corr_le_of_tvDist_exp_decay hP hdecay hZ hF hM hFbdd hFmean hc hp1.1 hp2.1
  have hstep1 : ∫ p, (∫ ω, F (Z (c * p.1) ω) * F (Z (c * p.2) ω) ∂ℙ) ∂(μI.prod μI) ≤
      ∫ p, (Γ * M ^ 2 * Real.exp (-lam * |p.2 - p.1|)) ∂(μI.prod μI) :=
    integral_mono_ae hinner_int hG_int hae_corr
  have hstep2 : ∫ p, (Γ * M ^ 2 * Real.exp (-lam * |p.2 - p.1|)) ∂(μI.prod μI) ≤
      2 * Γ * M ^ 2 * t / (γ * c) := by
    rw [integral_prod _ hG_int]
    have houter : ∫ s, (∫ u, Γ * M ^ 2 * Real.exp (-lam * |u - s|) ∂μI) ∂μI ≤
        ∫ _ : ℝ, (Γ * M ^ 2 * (2 / lam)) ∂μI := by
      refine integral_mono_ae hG_int.integral_prod_left (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_Icc_exp_neg_abs_le hlam hs.1 hs.2) hC0
    have hconst : ∫ _ : ℝ, (Γ * M ^ 2 * (2 / lam)) ∂μI = 2 * Γ * M ^ 2 * t / (γ * c) := by
      rw [integral_const, smul_eq_mul, Measure.real,
        Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht]
      dsimp only [lam]
      ring
    exact houter.trans_eq hconst
  exact hstep1.trans hstep2

/-- **$L^2$ ergodic averaging convergence to `0`**: for a uniformly bounded sequence of mean-zero
measurable observables `F : ℕ → S → ℝ` (`|F n x| ≤ M`, `∫ F n ∂π = 0`), the mean square of the
accelerated time average `∫ s in [0, t], F n (Z (n * s) ω)` tends to `0` as `n → ∞`. -/
theorem tendsto_integral_sq_timeAvg_zero_of_tvDist_exp_decay
    {ℙ : Measure Ω} {P : ℝ → Kernel S S} {π : Measure S} {Z : ℝ → Ω → S}
    (hP : IsMarkovSemigroup P) [IsProbabilityMeasure π]
    {Γ γ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ)
    (hdecay : ∀ t ≥ 0, ∀ x : S, tvDist (P t x) π ≤ Γ * Real.exp (-γ * t))
    (hZ : IsMarkovTwoTimeProcess ℙ P Z)
    {F : ℕ → S → ℝ} (hF : ∀ n, Measurable (F n)) {M : ℝ} (hM : 0 ≤ M)
    (hFbdd : ∀ n x, |F n x| ≤ M) (hFmean : ∀ n, ∫ x, F n x ∂π = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (∫ s in Icc (0 : ℝ) t, F n (Z ((n : ℝ) * s) ω)) ^ 2 ∂ℙ)
      atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ ↦ (2 * Γ * M ^ 2 * t / γ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hle := integral_sq_timeAvg_le_of_tvDist_exp_decay hP hΓ hγ hdecay hZ
    (hF n) hM (hFbdd n) (hFmean n) ht hn_pos
  rwa [div_mul_eq_div_div] at hle

/-- **Ergodic averaging convergence in measure (`TendstoInMeasure`)**: under the hypotheses of
`tendsto_integral_sq_timeAvg_zero_of_tvDist_exp_decay`, the accelerated time averages
`fun n ω ↦ ∫ s in [0, t], F n (Z (n * s) ω)` converge to `0` in `ℙ`-measure as `n → ∞`. -/
theorem tendstoInMeasure_timeAvg_zero_of_tvDist_exp_decay
    {ℙ : Measure Ω} {P : ℝ → Kernel S S} {π : Measure S} {Z : ℝ → Ω → S}
    (hP : IsMarkovSemigroup P) [IsProbabilityMeasure π]
    {Γ γ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ)
    (hdecay : ∀ t ≥ 0, ∀ x : S, tvDist (P t x) π ≤ Γ * Real.exp (-γ * t))
    (hZ : IsMarkovTwoTimeProcess ℙ P Z)
    {F : ℕ → S → ℝ} (hF : ∀ n, Measurable (F n)) {M : ℝ} (hM : 0 ≤ M)
    (hFbdd : ∀ n x, |F n x| ≤ M) (hFmean : ∀ n, ∫ x, F n x ∂π = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    TendstoInMeasure ℙ (fun n ω ↦ ∫ s in Icc (0 : ℝ) t, F n (Z ((n : ℝ) * s) ω)) atTop 0 := by
  have : IsProbabilityMeasure ℙ := hZ.isProbabilityMeasure
  have hL2 := tendsto_integral_sq_timeAvg_zero_of_tvDist_exp_decay hP hΓ hγ hdecay hZ
    hF hM hFbdd hFmean ht
  set μI : Measure ℝ := volume.restrict (Icc (0 : ℝ) t)
  have : IsFiniteMeasure μI := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [zero_div] using hL2.div_const (ε ^ 2))
  let X : Ω → ℝ := fun ω ↦ ∫ s, F n (Z ((n : ℝ) * s) ω) ∂μI
  have hX_meas : StronglyMeasurable X := by
    have hjoint : StronglyMeasurable (fun q : Ω × ℝ ↦ F n (Z ((n : ℝ) * q.2) q.1)) :=
      ((hF n).comp (hZ.measurable_uncurry.comp
        ((measurable_const.mul measurable_snd).prodMk measurable_fst))).stronglyMeasurable
    exact hjoint.integral_prod_right
  have hX_bdd : ∀ ω : Ω, |X ω| ≤ M * t := fun ω ↦ by
    have hnorm := norm_integral_le_of_norm_le_const (μ := μI)
      (f := fun s ↦ F n (Z ((n : ℝ) * s) ω)) (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs]; exact hFbdd n _)
    rw [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal ht] at hnorm
    exact hnorm
  have hXsq_int : Integrable (fun ω ↦ (X ω) ^ 2) ℙ := by
    refine Integrable.of_bound (hX_meas.pow 2).aestronglyMeasurable ((M * t) ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hM ht)]; exact hX_bdd ω)
  let A : Set Ω := {ω | ε ≤ ‖X ω - (0 : Ω → ℝ) ω‖}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (hX_meas.measurable.sub measurable_const).norm
  have hcheb : ε ^ 2 * ℙ.real A ≤ ∫ ω, (X ω) ^ 2 ∂ℙ := by
    calc ε ^ 2 * ℙ.real A
        = ∫ _ in A, ε ^ 2 ∂ℙ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in A, (X ω) ^ 2 ∂ℙ := by
        refine setIntegral_mono_on (integrable_const _).integrableOn hXsq_int.integrableOn
          hA_meas fun ω hω ↦ ?_
        have hle : ε ≤ |X ω| := by
          simpa only [A, mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] using hω
        exact sq_le_sq.mpr (by rwa [abs_of_pos hε])
      _ ≤ ∫ ω, (X ω) ^ 2 ∂ℙ :=
        setIntegral_le_integral hXsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  exact (le_div_iff₀ hε2).mpr (by rw [mul_comm]; exact hcheb)

end MarkovTwoTimeAndAveraging

/-! ### 3. Concrete Positive and Negative Witnesses on `Bool` -/

section Witnesses

/-- **Positive witness on `Bool` (Doeblin total-variation exponential ergodicity)**: the rate-`1`
continuous-time reset semigroup toward `Measure.dirac false` admits a unique invariant probability
measure and converges to it uniformly exponentially in `MeasureTheory.tvDist`. -/
theorem exists_isMarkovSemigroup_tvDist_exponential_ergodic_bool :
    ∃ (P : ℝ → Kernel Bool Bool) (π : Measure Bool),
      IsMarkovSemigroup P ∧
      IsProbabilityMeasure π ∧ (∀ t ≥ 0, (P t).Invariant π) ∧
      (∀ π' : Measure Bool, IsProbabilityMeasure π' → (∀ t ≥ 0, (P t).Invariant π') → π' = π) ∧
      ∃ Γ > 0, ∃ γ > 0, ∀ t ≥ 0, ∀ x : Bool, tvDist (P t x) π ≤ Γ * Real.exp (-γ * t) := by
  let ν : Measure Bool := Measure.dirac false
  let P : ℝ → Kernel Bool Bool := resetSemigroup ν
  have hP : IsMarkovSemigroup P := isMarkovSemigroup_resetSemigroup ν
  have hα : 0 < 1 - Real.exp (-1 : ℝ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hmin : IsDoeblinMinorized (P 1) (1 - Real.exp (-1)) ν :=
    isDoeblinMinorized_resetMixtureKernel hα.le ν
  obtain ⟨π, ⟨hπ_prob, hπ_inv⟩, hπ_uniq, Γ, hΓ, γ, hγ, hdecay⟩ :=
    existsUnique_invariant_tvDist_exponential_ergodic_of_doeblin hP zero_lt_one hα hmin
  exact ⟨P, π, hP, hπ_prob, hπ_inv, hπ_uniq, Γ, hΓ, γ, hγ, hdecay⟩

/-- **Positive witness on `Bool` (`IsMarkovTwoTimeProcess`)**: on `(Bool, Measure.dirac false)`,
the time-constant coordinate process `Z t ω = ω` is a Markov two-time process for the identity
Markov semigroup `fun _ ↦ Kernel.id`. -/
theorem exists_isMarkovTwoTimeProcess_const_bool :
    ∃ (ℙ : Measure Bool) (P : ℝ → Kernel Bool Bool) (Z : ℝ → Bool → Bool),
      IsMarkovSemigroup P ∧ IsMarkovTwoTimeProcess ℙ P Z := by
  refine ⟨Measure.dirac false, fun _ ↦ Kernel.id, fun _ ω ↦ ω,
    isMarkovSemigroup_const_id, inferInstance, measurable_snd, fun u v _ _ F G _ _ hG _ ↦ ?_⟩
  simp only [Kernel.id_apply, integral_dirac' _ _ hG.stronglyMeasurable]

/-- **Negative witness on `Bool` (`¬ IsMarkovTwoTimeProcess`)**: on `(Bool, Measure.dirac true)`,
the time-constant process `Z t ω = ω` fails `IsMarkovTwoTimeProcess` for the Markov semigroup
`resetSemigroup (Measure.dirac false)`, because the reset semigroup moves mass from `true` to
`false` at positive lag while the constant trajectory stays at `true`. -/
theorem not_isMarkovTwoTimeProcess_const_dirac_bool :
    ¬ IsMarkovTwoTimeProcess (Measure.dirac true)
      (resetSemigroup (Measure.dirac false)) (fun (_ : ℝ) (ω : Bool) ↦ ω) := by
  intro hZ
  let F : Bool → ℝ := fun _ ↦ 1
  let G : Bool → ℝ := fun b ↦ if b then 1 else 0
  have htwo := hZ.two_time_integral (u := 0) (v := 1) (F := F) (G := G) le_rfl zero_le_one
    measurable_const ⟨1, fun _ ↦ by norm_num [F]⟩
    Measurable.of_discrete ⟨1, fun b ↦ by cases b <;> norm_num [G]⟩
  have h1 : 0 ≤ 1 - Real.exp (-1 : ℝ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have : IsFiniteMeasure (ENNReal.ofReal (Real.exp (-1 : ℝ)) • Measure.dirac true) :=
    ⟨by rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (ENNReal.ofReal (1 - Real.exp (-1 : ℝ)) • Measure.dirac false) :=
    ⟨by rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  have hGint1 : Integrable G (ENNReal.ofReal (Real.exp (-1 : ℝ)) • Measure.dirac true) :=
    Integrable.of_finite
  have hGint2 : Integrable G (ENNReal.ofReal (1 - Real.exp (-1 : ℝ)) • Measure.dirac false) :=
    Integrable.of_finite
  rw [sub_zero] at htwo
  simp only [F, one_mul, integral_dirac, resetSemigroup_apply,
    integral_add_measure hGint1 hGint2, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_pos (-1 : ℝ)).le, ENNReal.toReal_ofReal h1,
    smul_eq_mul, G, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero] at htwo
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end Witnesses

end ProbabilityTheory
